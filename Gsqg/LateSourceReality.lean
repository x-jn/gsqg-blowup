module

public import Gsqg.LateSourceRealizes
public import Gsqg.LateQuadraticReality
public import Gsqg.LateSourceAssembly
public import Gsqg.LateExteriorSpectrum
public import Gsqg.LateLinearPotential

@[expose] public section

/-!
# Reality and central symmetry of the late source

The correction has both reflection laws for a common full-measure
set in frequency. On the two faces, odd graph shifts preserve the
central reflection of the exterior fields. The shear and symbol
terms use the very same extended inputs.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.LateSourceReality

open Weighted (Front both)
open LateSpace (Params Space J)
open LateLinearPotential (Odd)
open LateSourceSymmetry (mirror reflect)
open LateExteriorLimit (eval)
open WaveSymmetry (sigma)
open GraphNegative (jet)
open VerticalJet (coordCLM)
open StarProduct (synth)
open Mixed (mixed)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params} {I : Set ℝ} [CompactSpace I]
  {u v : LateSymbolLimit.Space I (J F)}

theorem odd_add (hu : Odd u) (hv : Odd v) : Odd (u+v) := by
  filter_upwards [hu,hv,Lp.coeFn_add u v,LateSpace.ae_neg (Lp.coeFn_add u v)]
    with k hx hy h h'
  intro s
  rw [h,h']
  simp only [Pi.add_apply,add_apply,map_add,(hx s).1,(hx s).2,(hy s).1,(hy s).2]
  exact ⟨trivial,trivial⟩

theorem odd_eval (hu : Odd u) (x : ℝ) (t : I) (y : both F) :
    conj (eval x t y u) = eval x t y u ∧ eval (-x) t (reflect y) u = -eval x t y u := by
  let b (k : ℝ) := u k t
  have hb : Integrable b mixed := SourceShear.eval_int (L1.integrable_coeFn u) t
  have hr : jet (both F) 1 (synth mixed b x) = synth mixed b x := by
    rw [← LateSourceSymmetry.synth_jet hb]
    apply integral_congr_ae
    filter_upwards [hu] with k hk
    rw [show jet (both F) 1 (b (-k)) = b k from (hk t).1]
  have hm : mirror F (synth mixed b (-x)) = synth mixed b x := by
    rw [← LateSourceSymmetry.synth_flip,← StarProduct.synth_map _ (LateSourceSymmetry.flip_integrable hb)]
    apply integral_congr_ae
    filter_upwards [hu] with k hk
    rw [show mirror F (b (-k)) = b k from (hk t).2]
  have hr' := WaveSymmetry.jet_apply F 1 (synth mixed b x) y.val
  have hm' := WaveSymmetry.sigma_apply F 1 (synth mixed b (-x)) y.val
  change sigma F 1 (synth mixed b (-x)) = _ at hm
  rw [hr,WaveKernel.value,Compactness.rep_of_mem _ y.property] at hr'
  rw [hm,WaveKernel.value,WaveKernel.value,Compactness.rep_of_mem _ y.property,
    Compactness.rep_of_mem _ ((WaveSymmetry.face F).mpr y.property)] at hm'
  have he (w : ℝ) (z : both F) :
      eval w t z u = coordCLM _ 1 0 z (synth mixed b w) := by
    rw [LateExteriorLimit.eval_eq]
    unfold CompositionFirst.part
    rw [StarProduct.synth_map _ hb]
    rfl
  rw [he,he]
  refine ⟨hr'.symm,?_⟩
  exact (congrArg Neg.neg hm').trans (neg_neg _) |>.symm

theorem shear (B b : C(I,ℝ)) {w z : LateSymbolLimit.Space I (J F)}
    (hu : Odd u) (hv : Odd v) (hw : Odd w) (hz : Odd z)
    (x : ℝ) (s : I) (y : both F) :
    let A := LateShearLimit.joinedValue B b u v w z
    conj (A x s y) = A x s y ∧ A (-x) s (reflect y) = A x s y := by
  obtain ⟨hr,he⟩ := odd_eval hu x s y
  obtain ⟨hr',he'⟩ := odd_eval hv x s y
  obtain ⟨hr'',he''⟩ := odd_eval hz x s y
  have hrw := (odd_eval hw x s y).1
  obtain ⟨_,he₁⟩ := odd_eval (odd_add (odd_add (odd_add hu hv) hw) hz) x s y
  intro A
  unfold A LateShearLimit.joinedValue
  constructor
  · simp only [map_add,map_sub,map_mul,map_div₀,map_pow,map_ofNat,Complex.conj_ofReal,
      hr,hr',hr'',hrw]
  rw [he,he',he'',he₁]
  simp only [reflect,Complex.ofReal_neg]
  ring

open ExteriorJets (discs)
open scoped Gsqg.CompositionCauchy

/-- Only real ordinates belonging to one of the two complex neighborhoods
are used in taking the symmetry of the physical compositions. -/
def EvenPath (P : LateExteriorLimit.Path I) : Prop :=
  ∀ (t : I) (x y : ℝ), (y:ℂ) ∈ discs → (-(y:ℂ)) ∈ discs →
    conj ((P.field t).value mixed x y) = (P.field t).value mixed x y ∧
    (P.field t).value mixed (-x) (-(y:ℂ)) = (P.field t).value mixed x y

theorem on_graph (he : F.ε ≤ 1/10) {P : LateExteriorLimit.Path I}
    (hp : EvenPath P) (hu : Odd u) (hs : ‖u‖ ≤ 1/32)
    (x : ℝ) (t : I) (y : both F) :
    let A := fun (x : ℝ) (y : both F) => (P.field t).value mixed x ((y:ℂ) + eval x t y u)
    conj (A x y) = A x y ∧ A (-x) (reflect y) = A x y := by
  intro A
  obtain ⟨hr,h₁⟩ := odd_eval hu x t y
  let z := y.val + (eval x t y u).re
  have hv : (y:ℂ) + eval x t y u = (z:ℂ) := by
    unfold z
    rw [Complex.ofReal_add,Complex.conj_eq_iff_re.mp hr]
  have hv' : ((reflect y).val:ℂ) + eval (-x) t (reflect y) u = -(z:ℂ) := by
    rw [← hv,h₁,show (reflect y).val = -y.val from rfl,Complex.ofReal_neg,neg_add]
  have h₂ := LateExteriorLimit.shifted_mem he u hs x t y
  have h₃ := LateExteriorLimit.shifted_mem he u hs (-x) t (reflect y)
  rw [hv] at h₂
  rw [hv'] at h₃
  unfold A
  rw [hv,hv']
  exact hp t x z h₂ h₃

theorem exterior (he : F.ε ≤ 1/10) {P R : LateExteriorLimit.Path I}
    (hp : EvenPath P) (hr : EvenPath R) (hu : Odd u) (hv : Odd v)
    (hs : ‖u‖ ≤ 1/32) (hb : ‖v‖ ≤ 1/32) (x : ℝ) (t : I) (y : both F) :
    let A := LateExteriorLimit.physical P R u v
    conj (A x t y) = A x t y ∧ A (-x) t (reflect y) = A x t y := by
  intro A
  obtain ⟨h₁,h₂⟩ := on_graph he hr hu hs x t y
  obtain ⟨h₃,h₄⟩ := on_graph he hp hv hb x t y
  unfold A LateExteriorLimit.physical
  rw [map_sub]
  exact ⟨congrArg₂ (·-·) h₁ h₃,congrArg₂ (·-·) h₂ h₄⟩

section Model
open LateExteriorSpectrum (Model)
open ExteriorSmooth (sharp)
open ExteriorJets (potential)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {α : ℝ} {D : Model X Y α}

/-- Symmetry is tested on the actual smoothed jets and the actual L¹
exterior datum. No reflection law at individual complex points is needed. -/
structure Balanced (D : Model X Y α) : Prop where
  smooth : ∀ w x (y : ℝ), conj (sharp D.N D.χ (D.U w) x y) = sharp D.N D.χ (D.U w) x y ∧
    sharp D.N D.χ (D.U w) (-x) (-y) = sharp D.N D.χ (D.U w) x y
  rough : ∀ w, ∀ᵐ z ∂volume, D.θ w (-z) = D.θ w z

theorem Balanced.background (hd : Balanced D) : Balanced D.smooth := by
  refine ⟨hd.smooth,fun w => ?_⟩
  have hz := Lp.coeFn_zero ℝ 1 (volume : Measure Point)
  filter_upwards [hz,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hz]
    with z h₁ h₂
  change (0 : ExteriorGaussian.Source) (-z) = (0 : ExteriorGaussian.Source) z
  exact h₂.trans h₁.symm

theorem Balanced.path [FirstCountableTopology X] [FirstCountableTopology Y] [Nonempty I]
    {a b c : ℝ} (hd : Balanced D) (τ : X × I → Y) (hτ : Continuous τ)
    (L : ClockCoefficients.Scale X I a b c) (u : X) :
    EvenPath (D.path τ hτ L u) := by
  intro t x y hy hy'
  rw [← Complex.ofReal_neg] at hy' ⊢
  rw [D.synthesis τ hτ L u t x hy,D.synthesis τ hτ L u t (-x) hy',neg_div]
  obtain ⟨hr,he⟩ := hd.smooth (u,τ (u,t)) (x/L.a (u,t)) y
  have hp := ExteriorJets.potential_even α (hd.rough (u,τ (u,t))) (x/L.a (u,t),y)
  simp only [Prod.neg_mk] at hp
  simp only [Complex.ofReal_neg] at he ⊢
  rw [he,hp]
  simp only [Complex.real_smul,map_mul,map_add,Complex.conj_ofReal,hr]
  exact ⟨trivial,trivial⟩

end Model

open LateQuadraticLimit (backward)
open LateSourceLimit (Background input graph frozenGraph Wave SmallAt AnalyticAt)
open LateSourceAssembly (Symmetric)
open LateSourceRealizes (potential)
open LateSymbolLimit (background clock)
open LateSpectralLimit (Disc)

theorem input_odd (z : Space F p) : Odd (backward (I := p.I) F (input z)) := by
  have h : ∀ᵐ k ∂mixed, ∀ t : p.I, backward (I := p.I) F (input z) k t = LateSpace.rep z k t := by
    filter_upwards [LateQuadraticLimit.backward_ae (I := p.I) F (input z),
      (LateSynthesis.integrable z).coeFn_toL1] with k hb he
    intro t
    rw [hb,input,he]
    exact (SlowProjection.front F 1).symm_apply_apply _
  filter_upwards [h,LateSpace.ae_neg h] with k h₁ h₂
  intro s
  rw [h₂,h₁]
  exact ⟨(LateSpace.rep_valid z k).real s,(LateSpace.rep_valid z k).odd s⟩

variable {Q T Λ l α d C ρ : ℝ}

structure Laws (h : Background Q F) : Prop where
  slow : Odd (backward (I := EarlySpectral.Scale Q) F h.slow)
  ell : Odd (backward (I := EarlySpectral.Scale Q) F h.ell)
  tail : Odd (backward (I := EarlySpectral.Scale Q) F h.tail)
  first : Odd (backward (I := EarlySpectral.Scale Q) F h.first)
  P : EvenPath h.P
  R : EvenPath h.R

theorem Laws.total {h : Background p.Q F} (b : Laws h) (z : Space F p) :
    Odd (backward (I := p.I) F (graph h (input z))) := by
  rw [graph,map_add,map_add,map_add]
  exact odd_add (odd_add (odd_add b.slow b.ell) b.tail) (input_odd z)

theorem Laws.frozen {h : Background Q F} (b : Laws h) :
    Odd (backward (I := EarlySpectral.Scale Q) F (frozenGraph h)) := by
  rw [frozenGraph,map_add]
  exact odd_add b.first b.tail

theorem symmetric (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (w : Wave T p.Q Λ l) {h : Background p.Q F}
    (b : Laws h) (u : Disc F p) (hr : LateSynthesis.radiusOK p ρ)
    (ah : AnalyticAt ρ C h) (hs : SmallAt w h (input u.val)) :
    Symmetric p ((potential p ha h1 hd w h).total u.val) := by
  have hp (t : p.I) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have au := LateSourceLimit.input_analytic u hr
  have hg := LateSourceLimit.backward_small (F := F) hp hr.1 (ah.graph au) hs.graph
  have hb := LateSourceLimit.backward_small (F := F) hp hr.1 ah.slow hs.slow
  let U := potential p ha h1 hd w h
  have Hl : Symmetric p U.linear := fun t x y =>
    LateLinearPotential.linear_symmetry ha h1 hd w.data.frequency le_rfl p (clock w)
      b.ell b.tail t x y
  have Hq : Symmetric p (U.quadratic u.val) := fun t x y =>
    LateQuadraticReality.symmetry α d w (b.total u.val) b.slow b.frozen x (p.clamp t) y
  have Hs : Symmetric p (U.shear u.val) := fun t x y =>
    shear (background w) h.bhat b.slow b.ell b.tail (input_odd u.val) x (p.clamp t) y
  have He : Symmetric p (U.exterior u.val) := fun t x y =>
    exterior he b.P b.R (b.total u.val) b.slow (hg.trans (by norm_num))
      (hb.trans (by norm_num)) x (p.clamp t) y
  exact ((Hl.add Hq).add Hs).add He

end Gsqg.LateSourceReality
