module

public import Gsqg.LateSourcePhysical
public import Gsqg.SourceCouplingInputs
public import Gsqg.LateSourceScale
public import Gsqg.LateSourceSymmetry
public import Gsqg.SourceTailSynthesis

@[expose] public section

/-!
# Realizing the three nonlinear strip terms in the source assembly

Suppress the zero Fourier output after forming the potential. This
subtracts one horizontal constant at each vertical coordinate. In the
difference from the value at x = 0 the constant cancels.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.SourceCouplingRealizes

open Weighted (Front both)
open GraphLinear (Data)
open VerticalJet (Jet component)
open StarProduct (synth)
open Mixed (mixed)
open LateSourceParts (value)
open LateSourceScale (Realizes First Initial Change)
open LateSpace (Params Space)
open SourceCoupling (Q Represents)
open SourceCouplingInputs (Stage Slice Packet FieldPath packet size)
open SourceCouplingPrice (Rates bound)
open SourceCouplingWindows (Background)
open SourceCouplingWindows.Background.Both (MixedPath rhs)
open SourceQuadraticWindows (Interval Coeff Physical residual source)
open LateContraction (ball)
open StripTimes (nextScale)

set_option maxHeartbeats 600000
set_option maxRecDepth 5500

variable {F : Front} {p : Params} {P : Data (both F)} {b : Coeff F p}
    {d : Background p P} {f Λ c₀ : ℝ} {lam shear : ℝ → ℝ}

def wave (d : Background p P) : LateSourceScale.Field F p := fun s x y =>
  Q (d.K s) (d.pair.z s) x y

def quadratic (d : Background p P) (frozen : LateSourceScale.Field F p) (z : Space F p) : LateSourceScale.Field F p :=
  fun s x y => Q (d.K s) (d.pair.x s + d.pair.z s + (d.tangent z).z s) x y -
    Q (d.K s) (d.pair.x s) x y - frozen s x y

def cross (d : Background p P) : LateSourceScale.Field F p := fun s x y =>
  Q (d.K s) (d.pair.x s + d.pair.z s) x y -
    Q (d.K s) (d.pair.x s) x y - Q (d.K s) (d.pair.z s) x y

def linear (d : Background p P) (g : Space F p) : LateSourceScale.Field F p :=
  fun s x y => ∑' i, (d.tangent g).diff s x y i

def remainder (w : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam shear)
    (P : Data (both F)) (x : SourceQuadraticWindows.Background F p lam)
    (g j : Space F p) : LateSourceScale.Field F p :=
  fun s a y => ∑' i, residual w P x g j s a y i

theorem source_eq (b : Coeff F p) (s : Interval p) :
    (fun k => source b k s) = Mixed.nonzero (fun k => b k s) := by
  funext k
  by_cases hk : k = 0
  · simp [hk,source]
  simp only [source,ite_eq_right hk,SourceQuadraticWindows.restrictTime_eq s.property,
    Mixed.nonzero_apply _ hk]

theorem project {A : LateSourceScale.Field F p} (hi : ∀ s, Integrable (fun k => b k s) mixed)
    (he : ∀ s x y, component (both F) 1 0
      (synth mixed (fun k => b k s) x) y = A s x y) :
    Realizes p (source b) A := by
  have hm (s : Interval p) : Integrable (fun k => source b k s) mixed := by
    rw [source_eq b s]
    exact (hi s).indicator (measurableSet_singleton _).compl
  refine ⟨LateSourceSymmetry.joint (fun t ht => (hm ⟨t,ht⟩).aestronglyMeasurable)
    (Eventually.of_forall fun k => (SourceQuadraticWindows.continuous_source b k).continuousOn),
    hm,?_⟩
  intro s x y
  have hval (x : ℝ) : value (source b) s x y =
      A s x y - component (both F) 1 0 (b 0 s) y := by
    rw [value,source_eq b s,SourceTailSynthesis.synth_nonzero _ (hi s),map_sub,← he s x y]
    rfl
  rw [hval,hval]
  abel

theorem mixed_path (h : MixedPath d b) : Realizes p (rhs b) (cross d) :=
  project (b := b) h.slices h.inverse

theorem series {H : Interval p → ℝ → both F → ℕ → ℂ} (h : Represents mixed H b) :
    Realizes p (source b) (fun s x y => ∑' i, H s x y i) :=
  project h.slices (fun s x y => (h.sum s x y).tsum_eq.symm)

section Diagonal

open GraphLinearJet (space form)
open GraphDirectional (diagonal first summable_diag summable_first)
open GraphRemainder (residualTerm density_add envelopeInput)
open Multilinear (frequencies spectral mode)

theorem form_congr {i : ℕ} {u v : Fin (i+2) → space mixed P.L (both F)}
    (h : ∀ j, (u j).val =ᵐ[mixed] (v j).val) (x : ℝ) (y : both F) :
    form P mixed i x y u = form P mixed i x y v := by
  have hq : ∀ᵐ k ∂frequencies (Fin (i+2)) mixed, ∀ j,
      (u j).val (k j) = (v j).val (k j) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (i+2) => mixed) j).ae (h j)
  rw [GraphLinearJet.form_eq,GraphLinearJet.form_eq]
  apply integral_congr_ae
  filter_upwards [hq] with k hk
  simp only [ModeIntegral.Family.term,GraphLinearJet.family,spectral,mode,hk]

theorem linear_congr (x : space mixed P.L (both F)) {u v : space mixed P.L (both F)}
    (h : u.val =ᵐ[mixed] v.val) (a : ℝ) (y : both F) (i : ℕ) :
    first P x u a y i = first P x v a y i := by
  rw [first,first,← GraphCouplingNorm.input_form,← GraphCouplingNorm.input_form]
  apply congrArg
  apply form_congr
  intro j
  by_cases hj : j = 0
  · simpa only [GraphCouplingNorm.input,ite_eq_left hj] using h
  simp [GraphCouplingNorm.input,hj]

theorem residual_eq (x u v : space mixed P.L (both F)) (a : ℝ) (y : both F) (i : ℕ) :
    residualTerm P x u v i a y =
      diagonal P (x+u) a y i - diagonal P (x+v) a y i - first P x (u-v) a y i := by
  have he : Function.update (fun _ : Fin (i+2) => x) 0 (u-v) =
      GraphCouplingNorm.input P x (u-v) i := by
    funext j
    by_cases hj : j = 0 <;> simp [GraphCouplingNorm.input,hj]
  simp only [residualTerm,TameNorm.initial,GraphDirectional.diagonal,first]
  rw [he,GraphCouplingNorm.input_form,← Nat.cast_smul_eq_nsmul ℝ]
  norm_cast

theorem recombine (x u v w : space mixed P.L (both F))
    (he : w.val =ᵐ[mixed] (u-v).val)
    (hx : GraphDirectional.size P x ≤ 1/32)
    (hu : GraphDirectional.size P (x+u) ≤ 1/32)
    (hv : GraphDirectional.size P (x+v) ≤ 1/32)
    (a : ℝ) (y : both F) :
    Q P (x+u) a y - Q P (x+v) a y =
      (∑' i, first P x w a y i) + ∑' i, residualTerm P x u v i a y := by
  have hl := summable_first P x w (Or.inl rfl) hx a y
  have h₁ := summable_diag P (x+u) (Or.inl rfl) hu a y
  have h₂ := summable_diag P (x+v) (Or.inl rfl) hv a y
  have eq (i : ℕ) : residualTerm P x u v i a y =
      diagonal P (x+u) a y i - diagonal P (x+v) a y i - first P x w a y i := by
    rw [residual_eq,linear_congr x he]
  simp_rw [eq]
  rw [(h₁.sub h₂).tsum_sub hl,h₁.tsum_sub h₂,Q,Q]
  abel

open SourceQuadraticWindows (toSpace toSpace_ae)

theorem direction_eq (g j : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    (toSpace (g-j) L hL s).val =ᵐ[mixed] (toSpace g L hL s - toSpace j L hL s).val := by
  filter_upwards [LateSpace.raw_sub g j,toSpace_ae g,toSpace_ae j,toSpace_ae (g-j)]
    with k hh hx hy hz
  rw [Submodule.coe_sub,Pi.sub_apply,hx,hy,hz,hh]

theorem zero (d : Background p P) (frozen : LateSourceScale.Field F p) :
    quadratic d frozen 0 = cross d + (wave d - frozen) := by
  funext s a y
  have hz : ((d.tangent 0).z s).val =ᵐ[mixed] 0 := by
    have h := direction_eq (0 : Space F p) 0 (d.l s) (d.pair.nonneg s) s
    rw [sub_zero,sub_self] at h
    exact h
  have he : Q (d.K s) (d.pair.x s + d.pair.z s + (d.tangent 0).z s) a y =
      Q (d.K s) (d.pair.x s + d.pair.z s) a y := by
    refine tsum_congr fun i => form_congr (P := d.K s) (i := i) ?_ a y
    intro j
    filter_upwards [hz] with k hk
    simp only [Submodule.coe_add,Pi.add_apply,hk,Pi.zero_apply,add_zero]
  simp only [quadratic,Pi.add_apply,Pi.sub_apply,cross,wave,he]
  abel

theorem small {x u v z : space mixed P.L (both F)} {ρ : ℝ} (hr : 0 ≤ ρ)
    (hb : Wiener.bracket mixed ρ (envelopeInput P x u v) ≤ 1/32)
    (hz : ∀ k, KernelSeries.density P.L z.val k ≤ envelopeInput P x u v k) :
    GraphDirectional.size P z ≤ 1/32 := by
  refine (AnalyticGraph.mass_mono le_rfl hr mixed P.L z.val).trans (le_trans ?_ hb)
  rw [← KernelSeries.bracket_density z.property.1.aestronglyMeasurable,
    Wiener.bracket_eq (KernelSeries.measurable_density z.property.1 _),
    Wiener.bracket_eq (GraphRemainder.measurable_input P x u v)]
  exact lintegral_mono fun k => mul_le_mul_left (hz k) _

theorem identity {x u v w : space mixed P.L (both F)} {ρ : ℝ} (hr : 0 ≤ ρ)
    (hb : Wiener.bracket mixed ρ (envelopeInput P x u v) ≤ 1/32)
    (he : w.val =ᵐ[mixed] (u-v).val) (a : ℝ) (y : both F) :
    Q P (x+u) a y - Q P (x+v) a y =
      (∑' i, first P x w a y i) + ∑' i, residualTerm P x u v i a y := by
  refine recombine x u v w he (small hr hb ?_) (small hr hb ?_) (small hr hb ?_) a y
  · intro k
    simp only [envelopeInput,Pi.add_apply]
    exact le_self_add.trans le_self_add
  · intro k
    simp only [envelopeInput,Pi.add_apply]
    exact (density_add P.L x.val u.val k).trans le_self_add
  · intro k
    refine (density_add P.L x.val v.val k).trans ?_
    simp only [envelopeInput,Pi.add_apply]
    exact add_le_add le_self_add le_rfl

end Diagonal

open SourceQuadraticWindows (toSpace cap positive)
open LateSourcePhysical (Potential)

variable {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
  {M U V N B : ℝ}

set_option maxHeartbeats 1300000 in
theorem difference (x : Packet p lam u z Z f M U V N)
    (w : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam shear)
    (P : Data (both F)) (r : Rates p Λ (size M U V N) 0)
    (hf : f ≤ B) (g j : Space F p)
    (ha : cap B p.L * (‖g‖+‖j‖) ≤ 1/64) (frozen : LateSourceScale.Field F p) :
    quadratic (x.background P) frozen g - quadratic (x.background P) frozen j =
      linear (x.background P) (g-j) + remainder w P (x.quadratic P w.join r) g j := by
  let h := x.quadratic P w.join r
  obtain ⟨A,hA,hb⟩ := SourceQuadraticWindows.full_envelope w r.good hf P h g j ha
  funext s a y
  simp only [Pi.sub_apply,Pi.add_apply,quadratic,sub_sub_sub_cancel_right]
  exact identity (P := SourceQuadraticWindows.profile w P s) (x := h.x s)
    (u := toSpace g (lam s) (positive w s).le s) (v := toSpace j (lam s) (positive w s).le s)
    (w := toSpace (g-j) (lam s) (positive w s).le s) (Background.Both.radius_nonneg p s)
    ((SourceQuadratic.same_time (hb s)).trans hA)
    (direction_eq g j (lam s) (positive w s).le s) a y

/-- The only remaining pure wave term is r₅, with the same graph and
the factor λ_f/λ contained in the frozen term. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
        {v : Slice F} {C : ℝ} (h : Stage p lam u z Z v f M U V C N Λ l),
        let d := (packet hL y h).background P
        ∀ (frozen : LateSourceScale.Field F p) (t : Potential F p),
        t.quadratic = quadratic d frozen → Initial p lam (wave d - frozen) →
        Potential.Quadratic p lam (2*bound P₀ (size M U V N)) t := by
  filter_upwards [SourceCouplingInputs.actual hc hlo n₆ n₇ Λ B P₀ hp M U V N,
    SourceQuadraticWindows.budget B (K := 0) le_rfl] with l hq hB
  intro p hL f hf lam shear y P hα hc' hε hP u z Z v C h d frozen t he h₅
  obtain ⟨⟨b,hb,h₄⟩,h₁,r,h₃⟩ := hq hL hf y P hα hc' hε hP h
  constructor
  · exact ⟨cross d,wave d - frozen,by rw [he,zero],⟨_,mixed_path hb,h₄⟩,h₅⟩
  intro g j hg hj
  obtain ⟨c,hc₁,hc₂⟩ := h₁ g j hg hj
  obtain ⟨e,he₁,he₂⟩ := h₃ g j hg hj
  have ha : cap B p.L * (‖g‖+‖j‖) ≤ 1/64 := by
    rw [hL]
    refine (hB (by positivity) ?_).small
    rw [two_mul,show StripTimes.q l = p.Q by rw [y.scale,hL]; rfl]
    exact add_le_add hg hj
  refine ⟨linear d (g-j),remainder y.slab P ((packet hL y h).quadratic P y.slab.join r) g j,
    ?_,⟨_,series hc₁,hc₂⟩,⟨_,series he₁,he₂⟩⟩
  rw [he]
  exact difference (packet hL y h) y.slab P r hf.2 g j ha frozen

end Gsqg.SourceCouplingRealizes
