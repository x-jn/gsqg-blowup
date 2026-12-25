module

public import Gsqg.FirstKernel
public import Gsqg.FirstPrimitive
public import Gsqg.FirstParity

@[expose] public section

/-!
# Reality, central parity and measurability of the first-strip image

For each term in (st:E1), simultaneous reflection changes the signs of
both the profile p and the odd power of the height. The reflected
integral includes all frequencies, in particular its constant mode.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront Topology

namespace Gsqg.FirstImageParity

open Weighted (Front both)
open FirstPolynomial (height)
open FirstNonlinearImage (Image term weights)
open FirstIntegral (R J)
open Mixed (first)
open FirstParity (Input Output Coeff Regular field)

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] FirstIntegral.finiteFaces FirstIntegral.finitePeriod

variable {I : Type*} [MeasurableSpace I] {P l : ℝ} {N : ℕ} {hN : 0 < N}
    {F : Front} {U V G : I → Coeff F} {w : ℕ → C(R P,ℂ)}

def mirror (r : R P) : R P :=
  ⟨-r.val,abs_le.mp (by rw [abs_neg]; exact abs_le.mpr r.property)⟩

structure Symmetric (w : ℕ → C(R P,ℂ)) : Prop where
  real : ∀ q r, conj (w q r) = w q r
  even : ∀ q r, w q (mirror r) = w q r

theorem weights_symmetric {d : ℕ → C(R P,ℂ)}
    (hr : ∀ n r, (d n r).im = 0) (he : ∀ n r, d n (mirror r) = d n r) :
    Symmetric (weights d) where
  real q r := by
    simp only [weights,smul_apply,smul_eq_mul,map_mul,map_neg,map_inv₀,map_natCast]
    rw [Complex.conj_eq_iff_im.mpr (hr _ _)]
  even q r := by simp only [weights,smul_apply,he]

private theorem reflect {E : Set ℝ} (hE : MeasurableSet E)
    (ρ : E → E) (hρ : ∀ r, (ρ r).val = -r.val) (f : E → ℂ) :
    (∫ r, f (ρ r)) = ∫ r, f r := by
  classical
  have hn : Neg.neg ⁻¹' E = E := by
    ext r
    simp only [mem_preimage]
    constructor
    · intro h
      simpa [hρ] using (ρ ⟨-r,h⟩).property
    · intro h
      simpa [hρ] using (ρ ⟨r,h⟩).property
  let g : ℝ → ℂ := fun r => if hr : r ∈ E then f ⟨r,hr⟩ else 0
  have hg (r : E) : g r = f r := by simp [g]
  have hm : (volume.restrict E).map Neg.neg = volume.restrict E := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
      measurableEmbedding_neg.restrict_map,hn]
  have he := measurableEmbedding_neg.integral_map (μ := volume.restrict E) g
  rw [hm,← integral_subtype hE g,← integral_subtype hE (fun r => g (-r))] at he
  simp_rw [← hg, hρ]
  exact he.symm

theorem height_field (U : Coeff F) (l x : ℝ) (r : R P) (t y : both F) :
    height (first N hN) U l x (r,t) y =
      (y.val:ℂ) - (t.val:ℂ) + (field hN U x y - field hN U (x-l*r) t) := by
  simp only [height,field,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property,
    Compactness.rep_of_mem _ t.property,VerticalJet.coordCLM_apply]

theorem real_height (hu : Input hN U) (s : I) (hi : Integrable (U s) (first N hN))
    (l x : ℝ) (r : R P) (t y : both F) :
    conj (height (first N hN) (U s) l x (r,t) y) = height (first N hN) (U s) l x (r,t) y := by
  rw [height_field]
  simp only [map_add,map_sub,Complex.conj_ofReal,hu.field_sign s hi]

theorem odd_height (hu : Input hN U) (s : I) (hi : Integrable (U s) (first N hN))
    (l x : ℝ) (r : R P) (t y : both F) :
    height (first N hN) (U s) l (-x) (mirror r,FirstParity.flip t) (FirstParity.flip y) =
      -height (first N hN) (U s) l x (r,t) y := by
  simp only [height_field,FirstParity.flip,mirror,Complex.ofReal_neg,
    show -x - l * -r.val = -(x-l*r.val) by ring,hu.field_odd s hi]
  ring

set_option maxHeartbeats 600000 in
theorem measurable_height {Z : Type*} [MeasurableSpace Z] (hu : Input hN U)
    (hi : ∀ s, Integrable (U s) (first N hN))
    {s : Z → I} {x : Z → ℝ} {r : Z → R P} {t : Z → both F}
    (hs : Measurable s) (hx : Measurable x) (hr : Measurable r) (ht : Measurable t)
    (l : ℝ) (y : both F) :
    Measurable (fun z => height (first N hN) (U (s z)) l (x z) (r z,t z) y) := by
  simp_rw [height_field]
  have h := hu.field_measurable hi
  have ha : Measurable (fun z => field hN (U (s z)) (x z) y) := by
    have hc : Measurable (fun z => (s z,x z,y.val)) :=
      hs.prodMk (hx.prodMk measurable_const)
    simpa only [Function.comp_def] using h.comp hc
  have hb : Measurable (fun z => field hN (U (s z)) (x z-l*r z) (t z)) := by
    have hc : Measurable (fun z => (s z,x z-l*r z,(t z).val)) :=
      hs.prodMk ((hx.sub ((measurable_subtypeVal.comp hr).const_mul l)).prodMk
        (measurable_subtypeVal.comp ht))
    simpa only [Function.comp_def] using h.comp hc
  exact (measurable_const.fun_sub
    (Complex.continuous_ofReal.measurable.comp (measurable_subtypeVal.comp ht))).fun_add (ha.fun_sub hb)

theorem regular_term (hw : Symmetric w) (hu : Input hN U) (hv : Input hN V)
    (ha : ∀ s, Integrable (U s) (first N hN)) (hb : ∀ s, Integrable (V s) (first N hN))
    (l : ℝ) (q : ℕ) :
    Regular (fun s x y => term hN l (U s) (V s) w q x y) := by
  constructor
  · intro y
    unfold term
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    let Z := ((I × ℝ) × R P) × both F
    have hs : Measurable (fun z : Z => z.1.1.1) := measurable_fst.fst.fst
    have hx : Measurable (fun z : Z => z.1.1.2) := measurable_fst.fst.snd
    have hr : Measurable (fun z : Z => z.1.2) := measurable_fst.snd
    have ht : Measurable (fun z : Z => z.2) := measurable_snd
    exact (((GraphFront.smooth_signed F).continuous.measurable.comp
        (measurable_subtypeVal.comp ht)).mul ((w q).continuous.measurable.comp hr)).mul
      (((measurable_height hu ha hs hx hr ht l y).pow_const _).sub
        ((measurable_height hv hb hs hx hr ht l y).pow_const _))
  · intro s x y
    rw [term,← integral_conj]
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    dsimp only
    rw [← integral_conj]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [map_mul,map_sub,map_pow,GraphFront.signed,Complex.conj_ofReal,hw.real,
      real_height hu s (ha s),real_height hv s (hb s)]
  · intro s x y
    rw [term,term]
    conv_lhs => rw [← reflect measurableSet_Icc mirror (fun _ => rfl)]
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    dsimp only
    conv_lhs => rw [← reflect (GraphFront.both_compact F).measurableSet
      FirstParity.flip (fun _ => rfl)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only
    have hodd : Odd (2*q+2+1) := ⟨q+1,by omega⟩
    have hsign : GraphFront.signed F (FirstParity.flip t) = -GraphFront.signed F t := by
      simp [GraphFront.signed,FirstParity.flip,Weighted.p_odd]
    rw [hsign,hw.even,odd_height hu s (ha s),odd_height hv s (hb s),
      hodd.neg_pow,hodd.neg_pow]
    ring

theorem difference (hw : Symmetric w) (hu : Input hN U) (hv : Input hN V)
    (ha : ∀ s, Integrable (U s) (first N hN)) (hb : ∀ s, Integrable (V s) (first N hN))
    (hi : ∀ s, Image hN l (U s) (V s) w (G s)) :
    Output hN G := by
  have h := Regular.sum (regular_term hw hu hv ha hb l)
  exact h.output (fun s => (hi s).integrable) (fun s x y => ((hi s).formula x y).tsum_eq)

theorem output (hw : Symmetric w) (hu : Input hN U)
    (ha : ∀ s, Integrable (U s) (first N hN))
    (hi : ∀ s, Image hN l (U s) 0 w (G s)) : Output hN G :=
  difference hw hu FirstParity.input_zero ha (fun _ => integrable_zero _ _ _) hi


theorem trace_symmetric {A C α : ℝ} {E : ℝ → ℝ → ℝ}
    (h : FirstPrimitive.Data P α A C E)
    (he : ∀ r ∈ R P, ∀ v : ℝ, |v| ≤ 4 → E (-r) v = E r v) :
    Symmetric (weights h.trace) := by
  apply weights_symmetric
  · intro n r
    exact Complex.ofReal_im _
  intro n r
  have hu : E (-r.val) =ᶠ[𝓝 0] E r.val := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-4 : ℝ) < 0) (by norm_num : (0:ℝ) < 4)]
      with v hv
    exact he _ r.property v (abs_le.mpr hv)
  exact congrArg Complex.ofReal (hu.iteratedDeriv_eq n)

theorem kernel {A C α : ℝ} {ρ : ℝ → ℝ}
    (h : FirstPrimitive.Data P α A C (FirstKernel.E ρ α P))
    (ha : 0 < α) (h1 : α < 1) (he : ∀ x, ρ (-x) = ρ x) (hp : 64 ≤ P) :
    Symmetric (weights h.trace) :=
  trace_symmetric h (fun _ hr _ hv => FirstKernel.horizontal_even ha h1 he hp hr hv)

end Gsqg.FirstImageParity
