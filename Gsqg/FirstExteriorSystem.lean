module

public import Gsqg.FirstGraphPotential
public import Gsqg.FirstGraphTime
public import Gsqg.FirstExteriorParity
public import Gsqg.FirstNonlinearOperator

@[expose] public section

/-!
# The exterior term on the actual first-strip source ball

The wave and the admissible correction are combined before composition.
The full lattice is retained until after the potential has been evaluated.
This gives time continuity, reality and the central reflection law needed
by the source assembly of Proposition 5.13.
-/

noncomputable section
open Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.FirstExteriorSystem

open Weighted (Front both)
open FirstNonlinear (System values)
open FirstNonlinearExterior (Ball Operator mass)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible)
open FirstParity (Input Output)
open Mixed (firstGrid)
open ExteriorRescaling (CellSource)
open FirstExteriorParity (symmetric)
open ExteriorComposition (Scale)

variable {α L l D B : ℝ} {F : Front} {N : ℕ} {hN : 0 < N}
  {P : GraphLinear.Data (both F)} (s : System hN P L l D B)
  {x : Family F} {q : Times L → CellSource} {A : ℝ≥0∞}
  {G H : System.Field F hN L l}

include s in
theorem radius (i : Times L) : R L l i ∈ Icc 0 (l/16) :=
  ⟨s.radius i,(FirstAnalytic.bounds s.positive
    (by have h := s.hL; exact pow_pos (by linarith) _) i.property).2⟩

theorem ball_grid (hx : Admissible L l N x) (j : ℤ) (t : Times L) :
    (s.ball x hx).val t (firstGrid N hN j) =
      values s.w t (firstGrid N hN j) + x j t := by
  change s.total x t _ = _
  rw [System.total,FirstNonlinear.values_add,Pi.add_apply,Pi.add_apply,
    Mixed.firstGrid_apply]
  exact congrArg (fun u => values s.w t ((j:ℝ)/N) + u) (s.grid x hx t j)

theorem ball_input (hx : Admissible L l N x) (hw : Input hN (values s.w)) :
    Input hN (s.ball x hx).val := by
  have h : Input hN (values (s.u x)) := FirstParity.admissible hN hx (s.grid x hx)
  exact hw.add h

theorem ball_continuous (hx : Admissible L l N x)
    (hw : ∀ j, Continuous (fun i => values s.w i (firstGrid N hN j))) (j : ℤ) :
    Continuous (fun i => (s.ball x hx).val i (firstGrid N hN j)) := by
  simp_rw [ball_grid s hx]
  exact (hw j).add (continuousOn_iff_continuous_domRestrict.mp (hx.cont j))

theorem at_zero (G : System.Field F hN L l) (hx : Admissible L l N x) (t : Times L) :
    s.exterior G x t 0 = 0 := by
  rw [s.exterior_eq G hx]
  simp

theorem at_mode (G : System.Field F hN L l) (hx : Admissible L l N x)
    {j : ℤ} (hj : j ≠ 0) (t : Times L) :
    s.exterior G x t (firstGrid N hN j) = G (s.ball x hx) t (firstGrid N hN j) := by
  have hne : firstGrid N hN j ≠ 0 := div_ne_zero (by exact_mod_cast hj) (by positivity)
  rw [s.exterior_eq G hx]
  exact indicator_of_mem (mem_compl_singleton_iff.mpr hne) _

/-- The same ball element realizes both the wave-plus-correction trace
on the whole grid and the unprojected value on every nonzero frequency. -/
theorem witness (G : System.Field F hN L l) (hx : Admissible L l N x) :
    ∃ X : Ball (both F) hN (R L l),
      (∀ j : ℤ, ∀ t : Times L, X.val t ((j:ℝ)/N) = values s.w t ((j:ℝ)/N) + x j t) ∧
      ∀ j : ℤ, j ≠ 0 → ∀ t : Times L, s.exterior G x t ((j:ℝ)/N) = G X t ((j:ℝ)/N) :=
  ⟨s.ball x hx,ball_grid s hx,fun _ hj => at_mode s G hx hj⟩

theorem time (τ : Scale α l N) (hf : F.ε ≤ 1/10) (hq : Continuous q)
    (ho : Operator τ (both F) q (R L l) G H A)
    (hw : ∀ j, Continuous (fun i => values s.w i (firstGrid N hN j)))
    (hx : Admissible L l N x) (j : ℤ) :
    Continuous (fun i => s.exterior G x i (firstGrid N hN j)) := by
  rw [s.exterior_eq G hx]
  have h := FirstExteriorContinuous.time τ F hf hq s.radius ho (s.ball x hx)
    (ball_continuous s hx hw)
  exact FirstExteriorParity.project_continuous (U:=G (s.ball x hx)) (fun n => (h n).1) j

theorem output (τ : Scale α l N) (hf : F.ε ≤ 1/10) (hq : Continuous q)
    (he : ∀ i, symmetric (q i)) (ho : Operator τ (both F) q (R L l) G H A)
    (hw : Input hN (values s.w))
    (hc : ∀ j, Continuous (fun i => values s.w i (firstGrid N hN j)))
    (hx : Admissible L l N x) :
    Output hN (s.exterior G x) := by
  rw [s.exterior_eq G hx]
  exact FirstExteriorParity.project (FirstExteriorParity.output τ hf hq he s.radius ho
    (ball_input s hx hw) (ball_continuous s hx hc))

theorem data (τ : Scale α l N) (hf : F.ε ≤ 1/10)
    (q q' : C(Times L,CellSource)) {G' H' : System.Field F hN L l} {A' : ℝ≥0∞}
    (ho : Operator τ (both F) q (R L l) G H A)
    (ho' : Operator τ (both F) q' (R L l) G' H' A') (hx : Admissible L l N x) :
    mass N (R L l) (s.exterior G x - s.exterior G' x) ≤
      ENNReal.ofReal (FirstExteriorContinuous.cost τ * dist q q') := by
  have : Nonempty (Times L) := ⟨⟨0,by constructor <;> simp [show 0 ≤ L^40 by positivity]⟩⟩
  have h := (FirstExteriorContinuous.data τ F hf q q' (radius s) ho ho' (s.ball x hx)).1
  rw [s.exterior_eq G hx,s.exterior_eq G' hx]
  change mass N (R L l) (fun t => ({0}:Set ℝ)ᶜ.indicator (G (s.ball x hx) t) -
      ({0}:Set ℝ)ᶜ.indicator (G' (s.ball x hx) t)) ≤ _
  simpa only [Pi.sub_apply,Set.indicator_sub'] using
    (FirstNonlinearExterior.mass_project hN (R L l)
      (G (s.ball x hx) - G' (s.ball x hx))).trans h

open FirstLinear (freq)
open StarProduct (synth)
open Mixed (first)

/-- Splitting out exactly the atom lost in the projection to the nonzero
source. Its contribution to the physical primitive is independent of x. -/
theorem synth_project {U : FirstParity.Coeff F}
    (hu : Integrable U (first N hN)) (x : ℝ) :
    synth (first N hN) (({0}:Set ℝ)ᶜ.indicator U) x =
      synth (first N hN) U x - U 0 := by
  let W := fun k => Complex.exp (↑(k*x) * Complex.I) • U k
  have hw : Integrable W (first N hN) :=
    Push.integrable_phase (S:=fun k => k) hu measurable_id x
  have he : synth (first N hN) (({0}:Set ℝ)ᶜ.indicator U) x =
      ∫ k, (W k - ({0}:Set ℝ).indicator W k) ∂first N hN := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    by_cases hk : k = 0 <;> simp [W,hk]
  rw [he,integral_sub hw (hw.indicator (measurableSet_singleton _)),
    integral_indicator (measurableSet_singleton _), integral_singleton,Measure.real,Mixed.first_zero]
  simp [W,synth]

theorem integrable (τ : Scale α l N) (ho : Operator τ (both F) q (R L l) G H A)
    (hx : Admissible L l N x) (t : Times L) :
    Integrable (s.exterior G x t) (first N hN) := by
  rw [s.exterior_eq G hx]
  exact ((ho.integrable (s.ball x hx)).1 t).indicator (measurableSet_singleton _).compl

section Scale

variable {b : FirstRemainder.Scale} {V : Family F}
  (m : System b.grid P b.L b.l D B) (τ : Scale α b.l b.m)
  {U U' : System.Field F b.grid b.L b.l}
  {θ : C(b.I,CellSource)} {x : Family F}

/-- A forcing assembled by adding the external term after all other
terms satisfies the criterion used in the data dependence argument. -/
theorem exterior {J : Family F → Family F} {M : Family F → Family F}
    (ho : Operator τ (both F) θ (R b.L b.l) U U' A)
    (hv : ∀ j t, values m.w t (freq b.m j) = V j t)
    (hm : ∀ z, Admissible b.L b.l b.m z → ∀ j : ℤ, j ≠ 0 → ∀ t : b.I,
      M z j t = J z j t + m.exterior U z t (freq b.m j)) :
    FirstGraphTime.Exterior b τ θ V J M := by
  refine ⟨U,U',A,ho,?_⟩
  intro z hz
  obtain ⟨X,hX,hU⟩ := witness m U hz
  refine ⟨X,?_,?_⟩
  · intro j t
    rw [freq,hX]
    exact congrArg (fun u => u + z j t) (hv j t)
  intro j hj t
  rw [hm z hz j hj t]
  exact congrArg (fun u => J z j t + u) (hU j hj t)

/-- The physical argument lies strictly inside a complex disc, for
either interval of the actual front. -/
theorem inside (hf : F.ε ≤ 1/10) {I : Type*} {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) (Z : Ball (both F) τ.count r) (i : I) (ξ : ℝ) (y : both F) :
    (y:ℂ) + FirstNonlinearExterior.value τ.count Z.val i ξ y ∈ ExteriorJets.discs := by
  have h (E : Set ℝ) [CompactSpace E] (he : E = ModeLeibniz.profile F.ε)
      (X : Ball E τ.count r) (z : E) :
      (z:ℂ) + FirstNonlinearExterior.value τ.count X.val i ξ z ∈ ExteriorJets.discs := by
    subst E
    exact interior_subset (FirstExteriorContinuous.graph_inside τ hf hr X i ξ z)
  exact h _ (KernelProfile.both_eq F) Z y

/-- Same stream as in the rotated velocity identity, with physical
horizontal coordinate X=x/l. -/
def stream (τ : Scale α l N) (p : CellSource) (z : Point) :=
  ExteriorPeriodic.stream α (ExteriorImages.period l N)
    (ExteriorRescaling.rescale τ.delta_pos p) z.1 z.2

/-- The exterior correction in FirstGraphPotential.Correction. Its
additive constant is the real part of the discarded average, with the
same graph height as in the retained modes. -/
theorem correction (hf : F.ε ≤ 1/10)
    (ho : Operator τ (both F) θ (R b.L b.l) U U' A)
    (hw : Input b.grid (values m.w)) (hx : Admissible b.L b.l b.m x)
    {u : Family F} (t : b.I)
    (hu : ∀ j, m.total x t (freq b.m j) = u j t) :
    FirstGraphPotential.Correction b u t (m.exterior U x t) (stream τ (θ t)) := by
  let Z := m.ball x hx
  have hz : Input b.grid Z.val := ball_input m hx hw
  have hv := (ho.integrable Z).1 t
  intro y
  refine ⟨(VerticalJet.coordCLM (both F) 1 0 y (U Z t 0)).re,?_⟩
  intro ξ
  let Y := (y:ℝ) + FirstGraphEquation.Z b u ((t,ξ),y)
  have hY : (Y:ℂ) = (y:ℂ) + FirstNonlinearExterior.value τ.count Z.val t ξ y := by
    have h := hz.field_sign t (Z.property.1 t) ξ y
    rw [FirstExteriorParity.field_eq] at h
    unfold Y FirstGraphEquation.Z
    rw [Complex.ofReal_add,FirstGraphPotential.eval_coord,
      ← FirstGraphPotential.graph_synth (s:=b) (X:=Z.val t) (Z.property.1 t) hu]
    exact congrArg (fun z : ℂ => (y:ℂ) + z) (Complex.conj_eq_iff_re.mp h)
  have hy : (Y:ℂ) ∈ ExteriorJets.discs := hY.symm ▸ inside τ hf m.radius Z t ξ y
  have hstream := ho.stream Z t ξ y
  rw [← hY,τ.value_stream _ _ hy] at hstream
  rw [m.exterior_eq U hx,synth_project hv,map_sub,Complex.sub_re,sub_add_cancel]
  exact (congrArg Complex.re hstream).symm

end Scale
end Gsqg.FirstExteriorSystem
