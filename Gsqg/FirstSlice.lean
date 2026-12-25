module

public import Gsqg.FirstGraphPhysical
public import Gsqg.FirstWaveSource
public import Gsqg.FirstAdmissible
public import Gsqg.FirstSourceProjection
public import Gsqg.FirstSourceRealization
public import Gsqg.FirstGraphSolve
public import Gsqg.FirstCutParity
public import Gsqg.FirstNonlinearClosing
public import Gsqg.FirstExteriorSystem
public import Gsqg.FirstResidualIdentity

@[expose] public section

/-!
# The first-strip source in the physical graph equation (st:levper)

The solutions of the nonlinear estimates are representatives on a lattice.
Their synthesized zeroth coordinates determine the entire jet at every atom.
The finite Taylor output is chosen from the kernel series and matched to the
actual nonlinear source at all atoms. No assertion about representatives
away from the grid is needed.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstSlice

open Weighted (Front both)
open VerticalJet (coord coordCLM component domain Jet)
open FirstRemainder (Scale J)
open FirstMass (Family Admissible)
open FirstLinear (freq)
open FirstNonlinear (System Coeff Vector Curve Represents values)
open FirstSourceControl (Times Matches)
open FirstGraphPotential (grid raw Output Slice)
open FirstGraphEquation (graph)
open GraphLinear (Data)
open GraphRemainder (residualTerm)
open AnalyticGraph (mass)
open StarProduct (synth)
open GraphFront (signed)
open GevreyBump (ρ)
open SlowProjection (front)
open FirstNonlinearImage (weights Image)

variable {F : Front} {s : Scale} {P : Data (both F)} {p B D : ℝ}

section Internal

theorem profile (u : J F) :
    GraphIncrement.profile (front F 1 u) = Compactness.rep (component (both F) 1 0 u) := by
  rw [VerticalJet.component_eq _ _ (Nat.zero_le 1)]
  exact SlowProjection.reindex_rep (SlowProjection.both_eq F) u 0

theorem diagonal (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    (hl : P.L = s.l) (hχ : P.χ = fun r => ρ (r/(p/8)))
    (u : Coeff s.grid P) (x : ℝ) (y : both F) (q : ℕ) :
    residualTerm P 0 u 0 q x y =
      KernelExpansion.form (grid s) P.α (HeatKernel.coefficient P.α)
        (fun r => ρ (r/(p/8))) (signed F) s.l x y (raw F u.val) q := by
  rw [FirstResidualIdentity.origin,GraphDirectional.diagonal,GraphLinearJet.form_eq]
  simp only [ModeIntegral.Family.form,ModeIntegral.Family.term,GraphLinearJet.family,
    Fintype.card_fin,Pi.zero_apply,iteratedDeriv_zero,KernelExpansion.form,
    KernelTaylor.modeTerm,raw,profile,hp,hc,hl,hχ]
  rfl

theorem internal (he : F.ε ≤ 1/10) (hp : P.p = Weighted.p F)
    (hc : P.c = HeatKernel.coefficient P.α)
    (hl : P.L = s.l) (hχ : P.χ = fun r => ρ (r/(p/8))) (hP : 64 ≤ p)
    {I : Type*} {z : I → Coeff s.grid P} {Q : I → ℝ → J F}
    (hQ : Represents s.grid P 0 z 0 Q) (t : I)
    (hs : mass (grid s) 1 0 s.l (z t).val ≤ ENNReal.ofReal (1/32)) :
    ∃ W, Output s P.α (p/8) (z t).val W ∧ ∀ j, Q t (freq s.m j) = W (freq s.m j) := by
  obtain ⟨W,hw⟩ := FirstGraphPotential.output he P.small P.upper
    (FirstNonlinearCut.eighth hP) hs
  have hm : GraphFrequency.StripMeasure (grid s) := Or.inr ⟨s.m,s.grid,rfl⟩
  have h : Q t =ᵐ[grid s] W := by
    refine FirstResidualIdentity.identify P hm (hQ.integrable t) hw.integrable
      (fun x y => hQ.series t x y) ?_
    intro x y
    obtain ⟨T,hT,_⟩ := hw.modes
    have ht := hT.mode_sum le_rfl x ⟨y,(SlowProjection.both_eq F).le y.property⟩
    rw [FirstGraphPotential.output_eval hw x y T hT,FirstGraphPotential.eval_coord] at ht
    simp only [Pi.zero_apply,diagonal hp hc hl hχ]
    rw [VerticalJet.component_eq _ _ (Nat.zero_le 1)]
    exact ht
  exact ⟨W,hw,Mixed.ae_atoms_iff.mp h⟩

end Internal

section Grid

variable (m : System s.grid P s.L s.l D B) {x w : Family F}

/-- The budget is charged only once. In particular no loss depending
on the mesh size enters the small-graph hypothesis. -/
theorem small (hx : Admissible s.L s.l s.m x) (t : s.I) :
    mass (grid s) 1 0 s.l (m.total x t) ≤ ENNReal.ofReal (1/32) := by
  have hup : s.l ≤ D := m.ref ▸ m.upper
  refine (FirstNonlinear.actual_size s.grid m.radius (m.total x) t s.l).trans
    ((FirstNonlinear.jets_plain s.weight.le m.one hup _).trans ((m.small hx).trans ?_))
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem modes (hw : ∀ t j, (m.w t).val (freq s.m j) = w j t)
    (hx : Admissible s.L s.l s.m x) (t : s.I) (j : ℤ) :
    m.total x t (freq s.m j) = (w+x) j t := by
  exact (FirstExteriorSystem.ball_grid m hx j t).trans
    (congrArg (fun v => v + x j t) (hw t j))

theorem real (hw : FirstParity.Input s.grid (values m.w))
    (hx : Admissible s.L s.l s.m x) (t : s.I) {u : Family F}
    (hu : ∀ j, m.total x t (freq s.m j) = u j t)
    (ξ : ℝ) (y : both F) :
    (coordCLM (both F) 1 0 y (graph s 0 u t ξ)).im = 0 := by
  have h := (FirstExteriorSystem.ball_input m hx hw).field_sign t (m.valid x t) ξ y
  rw [FirstParity.field,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property] at h
  rw [← FirstGraphPotential.graph_synth (m.valid x t) hu]
  exact (congrArg Complex.im (Complex.conj_eq_iff_re.mp h)).symm

end Grid

open FirstNonlinear.System (Internal Compatible FieldData)
open FirstGraphSolve (assembled wave waveSource Prescribed)
open ExteriorRescaling (CellSource)

variable {m : System s.grid P s.L s.l D B}
  {x : Family F} {hP : 64 ≤ p} {A C K : ℝ} {E : ℝ → ℝ → ℝ}
  {h : FirstPrimitive.Data p P.α A C E}
  {U V : System.Field F s.grid s.L s.l}
  {τ : ExteriorComposition.Scale P.α s.l s.m} {θ : ℝ → CellSource} {J₀ : ℝ≥0∞}

def correction (hP : 64 ≤ p) (a : Internal m (weights h.trace))
    (U : System.Field F s.grid s.L s.l) (x : Family F) :=
  assembled (FirstParity.projected s.grid (m.raw hP a.Q a.W a.Y U x))
    (FirstCutParity.projected s.grid (m.scalar p (fun r => E r 0) x))

theorem cancel (a : Internal m (weights h.trace)) {v : Family F}
    (t : s.I) {W : ℝ → J F}
    (hw : ∀ j, a.W t (freq s.m j) = v j t)
    (hq : ∀ j, a.Q x t (freq s.m j) = W (freq s.m j))
    (j : ℤ) (hj : j ≠ 0) :
    (v + correction hP a U x) j t =
      FirstGraphPotential.split s P.small P.upper hP (fun r => E r 0) (m.total x t)
        (freq s.m j) + W (freq s.m j) +
        (a.Y x t + m.exterior U x t) (freq s.m j) := by
  rw [Pi.add_apply,Pi.add_apply,correction,assembled,ite_eq_right hj,
    FirstParity.projected_apply hj t, FirstCutParity.projected_apply hj t]
  simp only [System.raw,Pi.add_apply,Pi.sub_apply,
    show Mixed.firstGrid s.m s.grid j = freq s.m j by rfl,hq j,hw j]
  unfold FirstGraphPotential.split System.linear System.scalar
    FirstNonlinearCut.regular FirstNonlinearCut.rank
  dsimp only
  abel

variable {Ξ : ℝ → Point → ℝ} {η : C(s.I,CellSource)}

theorem slices (a : Internal m (weights h.trace)) (hP : 64 ≤ p)
    (hc : P.c = HeatKernel.coefficient P.α) (hχ : P.χ = fun r => ρ (r/(p/8)))
    (hs : Compatible m (weights h.trace) K)
    (hd : FieldData τ η J₀ U V)
    (hΞ : ∀ t : s.I, Ξ t = FirstExteriorSystem.stream τ (η t))
    (hx : Admissible s.L s.l s.m x)
    {w v : Family F}
    (hw : ∀ t j, (m.w t).val (freq s.m j) = w j t)
    (hv : ∀ t : s.I, ∀ j, a.W t (freq s.m j) = v j t)
    (t : ℝ) (ht : t ∈ s.I) :
    ∃ X W Y H, Slice s P.small P.upper hP h (w+x) (v + correction hP a U x)
      Ξ t X W Y H := by
  let i : s.I := ⟨t,ht⟩
  have hm := modes m hw hx i
  have hz := small m hx i
  obtain ⟨W,hW,hq⟩ := internal hs.small m.profile hc m.ref hχ hP (a.graph x hx) i hz
  refine ⟨m.total x i,W,a.Y x i,m.exterior U x i,
    hz,hm,real m hs.input hx i hm,hW,a.image x hx i,
    FirstExteriorSystem.integrable m τ hd.operator hx i,?_,cancel a i (hv i) hq⟩
  rw [show Ξ t = FirstExteriorSystem.stream τ (η i) from hΞ i]
  exact FirstExteriorSystem.correction m τ hs.small hd.operator hs.input hx i hm

open FirstGraphSolve (Dynamics)
open FirstGraphEquation (Z)
open FirstGraphPotential (stream)

theorem equation (a : Internal m (weights h.trace)) (hP : 64 ≤ p)
    (hc : P.c = HeatKernel.coefficient P.α) (hχ : P.χ = fun r => ρ (r/(p/8)))
    (hs : Compatible m (weights h.trace) K)
    (hd : FieldData τ η J₀ U V)
    (hΞ : ∀ t : s.I, Ξ t = FirstExteriorSystem.stream τ (η t))
    (hx : Admissible s.L s.l s.m x)
    {w v : Family F}
    (hw : ∀ t j, (m.w t).val (freq s.m j) = w j t)
    (hv : ∀ t : s.I, ∀ j, a.W t (freq s.m j) = v j t)
    (hb : FirstPrimitive.Regime p A C)
    (hy : Dynamics s P.small P.upper (w+x) (v + correction hP a U x)) :
    ∀ t ∈ s.I, ∀ ξ, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => Z s (w+x) ((r,ξ),y))
        (s.l * deriv (LevelGraph.bracket (LevelVelocity.Gd ρ P.α (p/8))
          (Weighted.p F) (fun _ => s.l) (Z s (w+x)) 1 0
            (stream s (w+x) p E Ξ t) t y) ξ) s.I t :=
  FirstGraphPotential.equation hs.small hb (fun _ ht => hy.velocity.atTime ht)
    (hy.regular.time 0) (slices a hP hc hχ hs hd hΞ hx hw hv)


open FirstAdmissible (actual actual_eq)
open LevelVelocity (Gd)
open LevelGraph (bracket)
open FirstGraphSolve (Solution)

variable {R : ℝ} {A₀ : WaveCoefficients.Coeff (J F)}
  {hf : CriticalBand.Thin P.α F} {he : F.ε ≤ 1/10}

/-- The stream in physical time. Here the correction is computed with the
same graph that enters the transport equation, and the exterior data are
evaluated at physical time. -/
def physical {α : ℝ} (s : Scale) (u : Family F) (p : ℝ) (E : ℝ → ℝ → ℝ)
    (τ : ExteriorComposition.Scale α s.l s.m) (q : ℝ → CellSource) (t : ℝ) :=
  FirstPhysical.potential F p s.l E (fun x y => actual s u ((t,x),y)) +
    FirstExteriorSystem.stream τ (q t)

theorem physical_eq {α : ℝ} (u : Family F) (p : ℝ) (E : ℝ → ℝ → ℝ)
    (τ : ExteriorComposition.Scale α s.l s.m) (q : ℝ → CellSource) (t : ℝ) :
    physical s u p E τ q t =
      FirstGraphSolve.shifted s u p E (fun r => FirstExteriorSystem.stream τ (q (r+s.T))) t := by
  simp only [physical,FirstGraphSolve.shifted,stream,actual_eq,sub_add_cancel]
  rfl

/-- The selected solution, with the actual projected source, satisfies
the physical level equation on the closed time interval. -/
theorem fixed (a : Internal m (weights h.trace)) (hP : 64 ≤ p)
    (hc : P.c = HeatKernel.coefficient P.α) (hχ : P.χ = fun r => ρ (r/(p/8)))
    (hs : Compatible m (weights h.trace) K)
    (hd : FieldData τ η J₀ U V) {q : ℝ → CellSource}
    (hq : ∀ t : s.I, q (t+s.T) = η t)
    (hb : FirstPrimitive.Regime p A C)
    (pr : Prescribed s he P.small P.upper R A₀)
    (hw : ∀ t j, (m.w t).val (freq s.m j) = wave s A₀ j t)
    (sol : Solution s he P.small P.upper hf A₀
      (a.vector hP U) (m.scalarPart p (fun r => E r 0)) x) :
    ∀ t ∈ Icc 0 s.T, ∀ ξ, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => actual s (wave s A₀+x) ((r,ξ),y))
        (s.l * deriv (bracket (Gd ρ P.α (p/8)) (Weighted.p F) (fun _ => s.l)
          (actual s (wave s A₀+x)) 1 0 (physical s (wave s A₀+x) p E τ q t) t y) ξ)
            (Icc 0 s.T) t := by
  let Ψ := fun t => FirstExteriorSystem.stream τ (q (t+s.T))
  have hΨ : ∀ t : s.I, Ψ t = FirstExteriorSystem.stream τ (η t) :=
    fun t => congrArg (FirstExteriorSystem.stream τ) (hq t)
  have hv := FirstWaveSource.identify pr m.profile hc rfl m.ref hw a.wave
  have hS := slices a hP hc hχ hs hd hΨ sol.adm hw hv
  intro t ht ξ y hy
  rw [physical_eq]
  exact sol.dynamics.equation hs.small hb hS t ht ξ y hy

/-- The negative-clock form needed by the periodic sheet construction. -/
theorem fixed_grid (a : Internal m (weights h.trace)) (hP : 64 ≤ p)
    (hc : P.c = HeatKernel.coefficient P.α) (hχ : P.χ = fun r => ρ (r/(p/8)))
    (hs : Compatible m (weights h.trace) K)
    (hd : FieldData τ η J₀ U V)
    (hΞ : ∀ t : s.I, Ξ t = FirstExteriorSystem.stream τ (η t))
    (hb : FirstPrimitive.Regime p A C)
    (pr : Prescribed s he P.small P.upper R A₀)
    (hw : ∀ t j, (m.w t).val (freq s.m j) = wave s A₀ j t)
    (sol : Solution s he P.small P.upper hf A₀
      (a.vector hP U) (m.scalarPart p (fun r => E r 0)) x) :
    ∀ t ∈ s.I, ∀ ξ, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => Z s (wave s A₀+x) ((r,ξ),y))
        (s.l * deriv (bracket (Gd ρ P.α (p/8)) (Weighted.p F) (fun _ => s.l)
          (Z s (wave s A₀+x)) 1 0 (stream s (wave s A₀+x) p E Ξ t) t y) ξ) s.I t := by
  have hv := FirstWaveSource.identify pr m.profile hc rfl m.ref hw a.wave
  exact equation a hP hc hχ hs hd hΞ sol.adm hw hv hb sol.dynamics

end Gsqg.FirstSlice
