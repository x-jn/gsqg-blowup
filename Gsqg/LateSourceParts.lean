module

public import Gsqg.LateSourceAggregate
public import Gsqg.SourceShearWindows
public import Gsqg.SourceQuadraticWindows

@[expose] public section

/-!
# Inserting the actual sources into Lemma 5.8

The varying linear wave, the two frozen-wave residuals and the cutoff
error use a common clock. Horizontal constants disappear only in the
comparison of the completed sources at nonzero output frequency.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateSourceParts
open Weighted (Front both)
open StripTimes (epsilon nextScale q)
open LateSourceAggregate
open LateSpace (Params Space J raw)
open Mixed (mixed)
open SourceCutoffPrice (Matching Priced Reserve)
open SourceCutoff (Mass)
open StripLinearLow (tiny)
open StarProduct (synth)

set_option maxRecDepth 6500
set_option maxHeartbeats 750000

variable {F : Front} {p : Params} {f g : Source F} {lam : ℝ → ℝ}
    {l a α d R S D : ℝ}

/-- The allowance for the common early terms of the seven residuals,
with the unreduced exponent of Lemma 5.8(i). -/
theorem initial (r : Reserve p l) (hL : p.L = nextScale l) : epsilon l ≤ baseI p := by
  unfold baseI early
  rw [hL]
  change epsilon l ≤ epsilon l ^ (2/3:ℝ) / 8
  exact r.initial.trans (div_le_div_of_nonneg_left
    (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num) (by norm_num))

theorem common_residual (r : Reserve p l) (hL : p.L = nextScale l)
    (hd : D ≤ epsilon l) (h : Priced p lam f 0 D) : Residual p lam f := by
  obtain ⟨v,hv,hb⟩ := h
  have hm := raise hv (hd.trans r.late)
  exact price_regular hb hm hm hm (raise hv (hd.trans (initial r hL)))

theorem common_difference (r : Reserve p l) (ha : 0 ≤ a) (hd : D ≤ epsilon l * a)
    (h : Priced p lam f 0 D) : Remainder p lam f a := by
  obtain ⟨v,hv,hb⟩ := h
  have hL := zero_lt_one.trans_le p.hL
  have hr : D ≤ subJ p a := hd.trans (mul_le_mul_of_nonneg_right
    (r.energy.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))) ha)
  have hs : D ≤ subI p a := hd.trans (mul_le_mul_of_nonneg_right
    (r.early.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num))) ha)
  exact price_regular hb (raise hv hr) (raise hv hr) (raise hv hr) (raise hv hs)

/-- Linear cutoff term T₂ with the scalar restored in the original source.
Difference and recombination commute before applying frequency selection. -/
def discrepancy (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ)
    (x : Space F p) : Source F :=
  fun k t => SourceCutoff.discrepancy ha h1 hd F (lam t*k) (raw x k t)

theorem T₂ (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (r : Reserve p l)
    (x y : Space F p)
    (h : Priced p lam
      (SourceCutoffPrice.regular ha h1 hd lam x - SourceCutoffPrice.regular ha h1 hd lam y)
      (SourceCutoffPrice.scalar α d lam x - SourceCutoffPrice.scalar α d lam y)
      (epsilon l * ‖x-y‖)) :
    Remainder p lam (discrepancy ha h1 hd lam x - discrepancy ha h1 hd lam y) ‖x-y‖ := by
  obtain ⟨v,hv,hb⟩ := h
  have hL := zero_lt_one.trans_le p.hL
  have hr : epsilon l * ‖x-y‖ ≤ subJ p ‖x-y‖ := mul_le_mul_of_nonneg_right
    (r.energy.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)))
    (norm_nonneg _)
  have hs : epsilon l * ‖x-y‖ ≤ subI p ‖x-y‖ := mul_le_mul_of_nonneg_right
    (r.early.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)))
    (norm_nonneg _)
  refine (price_common hb hv hr hs).congr (Eventually.of_forall fun k _ =>
    Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply,discrepancy,map_sub]
  rw [← SourceCutoffPrice.recombine ha h1 hd lam x k t,
    ← SourceCutoffPrice.recombine ha h1 hd lam y k t]
  abel

theorem wave_residual {f₀ : ℝ} {x : ℝ → ℤ → J F}
    (r : Reserve p l) (m : Matching p l f₀)
    (h : SourceTailWindows.Ready l p.T p.ω p.a f₀ p.n₇ lam x) :
    Residual p lam (SourceTailWindows.mixed x) := by
  obtain ⟨u,v,hb,hw⟩ := h
  have hv : Mass v (baseJ p) := by
    apply raise hb.late
    unfold baseJ SourceTailWindows.budget
    rw [m.Q]
    exact le_of_eq (by ring)
  refine price_regular ?_ hv hv hv (raise hb.early (initial r m.L))
  filter_upwards with k
  intro _
  rw [m.Q,m.L,m.speed,m.growth,m.height,m.radius]
  exact (hw k).2

section Synthesis

def Same (p : Params) (f g : Source F) : Prop :=
  ∀ t ∈ Icc p.a 0,
    Integrable (fun k => f k t) mixed ∧ Integrable (fun k => g k t) mixed ∧
    ∃ u : J F, ∀ x : ℝ, synth mixed (fun k => f k t) x =
      synth mixed (fun k => g k t) x + u

theorem Same.at_time (h : Same p f g) {t : ℝ} (ht : t ∈ Icc p.a 0) :
    ∀ᵐ k ∂mixed, k ≠ 0 → f k t = g k t := by
  obtain ⟨hf,hg,u,he⟩ := h t ht
  exact SourceMeasurable.synth_eq_off_zero hf hg u he

open TopologicalSpace

/-- A common exceptional set suffices for the whole closed time interval
when the representatives are continuous there. -/
theorem Same.every_time (h : Same p f g)
    (hf : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (f k) (Icc p.a 0))
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → EqOn (f k) (g k) (Icc p.a 0) := by
  let I := Icc p.a (0:ℝ)
  let _ : Nonempty I := ⟨⟨p.a,le_rfl,p.ha.2⟩⟩
  have hh : ∀ᵐ k ∂mixed, ∀ n : ℕ, k ≠ 0 → f k (denseSeq I n) = g k (denseSeq I n) :=
    ae_all_iff.mpr fun n => h.at_time (denseSeq I n).property
  filter_upwards [hf,hg,hh] with k hk hk' ht
  intro he t hmem
  have h₀ : I.domRestrict (f k) = I.domRestrict (g k) :=
    (denseRange_denseSeq I).equalizer
      (continuousOn_iff_continuous_domRestrict.mp (hk he))
      (continuousOn_iff_continuous_domRestrict.mp (hk' he))
      (funext fun n => ht n he)
  exact congrFun h₀ ⟨t,hmem⟩

theorem agrees (h : ∀ᵐ k ∂mixed, k ≠ 0 → EqOn (f k) (g k) (Icc p.a 0)) :
    Agrees p f g := by
  filter_upwards [h] with k hk
  intro he
  exact ae_restrict_of_forall_mem measurableSet_Icc fun _ ht => hk he ht

/-- The measurable variant needs neither continuity in time nor
a single exceptional set chosen a priori. -/
theorem Same.measurable (h : Same p f g)
    (hm : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1 q.2 - g q.1 q.2)
      (mixed.prod (volume.restrict (Icc p.a 0)))) : Agrees p f g := by
  let ν := volume.restrict (Icc p.a (0:ℝ))
  let d := fun q : ℝ × ℝ => f q.1 q.2 - g q.1 q.2
  have he : ∀ᵐ q ∂mixed.prod ν, d q = hm.mk d q := hm.ae_eq_mk
  have hs : ∀ᵐ t ∂ν, ∀ᵐ k ∂mixed, d (k,t) = hm.mk d (k,t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := mixed)).quasiMeasurePreserving.ae he)
  have hz : ∀ᵐ t ∂ν, ∀ᵐ k ∂mixed, k = 0 ∨ ‖hm.mk d (k,t)‖ = 0 := by
    filter_upwards [hs,ae_restrict_mem measurableSet_Icc] with t ht ht'
    filter_upwards [ht,h.at_time ht'] with k hk hk'
    by_cases he : k = 0
    · exact Or.inl he
    exact Or.inr (by rw [← hk]; simp [d,hk' he])
  have hset : MeasurableSet {q : ℝ × ℝ | q.1 = 0 ∨ ‖hm.mk d q‖ = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_eq_fun hm.stronglyMeasurable_mk.norm.measurable measurable_const)
  have hf : ∀ᵐ k ∂mixed, ∀ᵐ t ∂ν, k = 0 ∨ ‖hm.mk d (k,t)‖ = 0 :=
    (Measure.ae_ae_comm (p := fun k t => k = 0 ∨ ‖hm.mk d (k,t)‖ = 0) hset).mpr hz
  filter_upwards [hf,Measure.ae_ae_of_ae_prod he] with k hk he'
  intro hne
  filter_upwards [hk,he'] with t ht ht'
  exact sub_eq_zero.mp (ht'.trans (norm_eq_zero.mp (ht.resolve_left hne)))

end Synthesis

section Shear

open SourceShearWindows (Profile row Whole Channels Delivery resid diff)
open LateContraction (ball)

theorem joined {B h : Profile F} {v j : Cost} (ht : -p.T ∈ Icc p.a 0)
    (hw : Whole p h B v j) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (row B k) (Icc p.a 0) := by
  filter_upwards [hw.2.2] with k hk
  intro hne
  have he : row B k = fun t => B t k :=
    funext fun t => Mixed.nonzero_apply (B t) hne
  rw [he,← Icc_union_Icc_eq_Icc ht.1 ht.2]
  exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr hk.2.2

theorem shear {h B : Profile F} {v j : Cost}
    (hd : p.δ = tiny p.L) (hc : Channels p h B v j S R) (lam : ℝ → ℝ) :
    Price p lam (row B) R S := by
  obtain ⟨hv,hg,hj,_,_,hb⟩ := hc
  refine price_regular ?_ hv hg hg hj
  filter_upwards [hb lam] with k hk
  intro _
  rw [← hd]
  exact hk

theorem shear_delivery {b e : ℝ → ℝ} {u z Z : Profile F}
    (hd : p.δ = tiny p.L) (h : Delivery p e b u z Z) (lam : ℝ → ℝ) :
    (∃ B v j, Whole p (resid F b u z Z) B v j ∧ Residual p lam (row B)) ∧
    ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ B v j,
      Whole p (diff e b u z Z x y) B v j ∧ Remainder p lam (row B) ‖x-y‖ := by
  constructor
  · obtain ⟨B,v,j,H,_⟩ := h.1
    exact ⟨B,v,j,H.2.2.2.1,shear hd H lam⟩
  intro x y hx hy
  obtain ⟨B,v,j,H,_⟩ := h.2 x y hx hy
  exact ⟨B,v,j,H.2.2.2.1,shear hd H lam⟩

end Shear

section Quadratic

open SourceQuadraticWindows (Background Valid Budget cap cap_large Coeff Output
  source residual whole_path output Physical)
open LateContraction (ball)
open GraphLinear (Data)
open SourceCoupling (Represents)

/-- Keep the stronger charge for the two derivative slots. The explicit
output of the quadratic estimate uses half the energy envelope in each
slot, before relaxing to the derivative budget of Proposition 5.9. -/
theorem T₃ {u v : Space F p} {z : Coeff F p} {g j e : Cost}
    (hd : p.δ = tiny p.L)
    (h : Output p lam z ‖u-v‖ g j e) (he : ∀ k, 2 * j k = g k) :
    Remainder p lam (source z) ‖u-v‖ := by
  have hL := zero_lt_one.trans_le p.hL
  have hr : (p.L^70)⁻¹ * ‖u-v‖ / 16 ≤ subJ p ‖u-v‖ := by
    unfold subJ
    linarith only [show 0 ≤ (p.L^70)⁻¹ * ‖u-v‖ by positivity]
  have hs : tiny p.L * ‖u-v‖ / 16 ≤ subI p ‖u-v‖ := by
    unfold subI
    linarith only [show 0 ≤ tiny p.L * ‖u-v‖ by unfold tiny; positivity]
  have hj : Mass j (subJ p ‖u-v‖) := by
    have heq : j = fun k => (1/2:ℝ) * g k := funext fun k => by linarith only [he k]
    rw [heq]
    apply raise (h.energy.scale (by norm_num))
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hr
  refine price_regular ?_ (raise h.energy hr) hj hj (raise h.early hs)
  filter_upwards [h.raw] with k hk
  intro hne
  rw [← hd]
  exact hk hne

open SourceQuadraticWindows (valid budget whole_path same_price)

theorem uniform_quadratic {c₀ : ℝ} (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ : ℝ) (P₀ : Data (both F))
    {lo : ℝ} (hlo : 0 < lo) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ (y : Physical p c₀ f Λ n₆ n₇ lam shear),
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.p = P₀.p →
      ∀ (x : Background F p lam) (u v : Space F p),
      ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
      ∃ z : Coeff F p, Represents mixed (residual y.slab P x u v) z ∧
        Remainder p lam (source z) ‖u-v‖ := by
  let D := 1+lo⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (valid hc n₆ n₇ Λ),
    budget B (K := SourceQuadraticWindows.price P₀ D) ENNReal.toReal_nonneg] with l hg hbudget
  intro p hp f hf lam shear y P hα hc' hP x u v hu hv
  have hy := hg hp y
  have h₁ : 1 ≤ D * f :=
    (inv_mul_cancel₀ hlo.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) hf.1 hlo.le (zero_le_one.trans hD))
  have pay : Budget B p.L (SourceQuadraticWindows.price P D) (‖u‖+‖v‖) := by
    rw [same_price P P₀ hα hc' hP,hp]
    apply hbudget (by positivity)
    rw [two_mul,show q l = p.Q by rw [y.scale,hp]; rfl]
    exact add_le_add hu hv
  obtain ⟨z,hz,g,hg',hb⟩ := whole_path y.slab hy hf.2 P x u v hD h₁ pay
  have h := output y.slab hy hf.2 pay (norm_nonneg (u-v)) g hg' hb
  exact ⟨z,hz,T₃ hy.root h (fun _ => (mul_assoc _ _ _).symm)⟩

end Quadratic

section Cutoff
open SourceCutoffPrice (fundamental)
open EvolutionPhysical (Slab)

/-- The same truncation and wave graph give the linear wave error and
the linearized source on arbitrary graph differences. -/
theorem uniform_cutoff {lo : ℝ} (ha : 0 < α) (h1 : α < 1)
    (F : Front) (M U V : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ C : ℝ} {lam B Bhat : ℝ → ℝ}, Matching p l f →
      p.n₇ = n → Slab p.a p.T p.Q Λ f lam B →
      (∀ s ∈ Icc p.a 0, |Bhat s - B s| ≤ epsilon l ^ 2) →
      ContinuousOn Bhat (Icc p.a 0) →
      ∀ {x v : J F} {X : ℝ → Weighted.Pair F} {z : ℝ → J F},
      WaveVarying.Graph F ha h1 C (q l) (nextScale l) p.T p.a f lam B x v X z →
      C + 1/5 ≤ p.n₆ → lo ≤ f → f ≤ U → ‖v‖ ≤ V →
      Residual p lam (fundamental ha h1 hd lam B Bhat z) ∧
      ∀ u y : Space F p, Remainder p lam
        (discrepancy ha h1 hd lam u - discrepancy ha h1 hd lam y) ‖u-y‖ := by
  filter_upwards [SourceCutoffPrice.reserve,SourceCutoffPrice.T₂ ha h1 F M hlo n,
    SourceCutoffPrice.r₁ ha h1 F M U V hlo] with l hr h₂ h₁
  obtain ⟨hd,h₂⟩ := h₂
  obtain ⟨_,h₁⟩ := h₁
  refine ⟨hd,?_⟩
  intro p f Λ C lam B Bhat hp hn sl hB hc x v X z hg hN hf hU hv
  have r := hr p hp.Q hp.L
  exact ⟨common_residual r hp.L le_rfl (h₁ hp sl hB hc hg hN hf hU hv),
    fun u y => T₂ ha h1 hd r u y (h₂ hp hn sl hf u y)⟩

end Cutoff

section Physical

open VerticalJet (coord coordCLM)

/-- Physical values suffice. The horizontal constant is evaluated by
subtracting at zero, so no separate derivative of it is assumed. -/
def value (f : Source F) (t x : ℝ) (y : both F) : ℂ :=
  coordCLM _ _ 0 y (synth mixed (fun k => f k t) x)

theorem Same.of_values
    (hf : ∀ t ∈ Icc p.a 0, Integrable (fun k => f k t) mixed)
    (hg : ∀ t ∈ Icc p.a 0, Integrable (fun k => g k t) mixed)
    (h : ∀ t ∈ Icc p.a 0, ∀ x y, value f t x y - value f t 0 y =
      value g t x y - value g t 0 y) : Same p f g := by
  intro t ht
  refine ⟨hf t ht,hg t ht,synth mixed (fun k => f k t) 0 -
    synth mixed (fun k => g k t) 0,?_⟩
  intro x
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F)
    (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [map_add,map_sub,add_apply,sub_apply]
  change value f t x y = value g t x y + (value f t 0 y - value g t 0 y)
  linear_combination h t ht x y

def Joint (p : Params) (f : Source F) :=
  AEStronglyMeasurable (Function.uncurry f) (mixed.prod (volume.restrict (Ioc p.a 0)))

theorem Joint.add (hf : Joint p f) (hg : Joint p g) : Joint p (f+g) :=
  AEStronglyMeasurable.add hf hg

theorem Joint.sub (hf : Joint p f) (hg : Joint p g) : Joint p (f-g) :=
  AEStronglyMeasurable.sub hf hg

theorem Same.joint (h : Same p f g) (hf : Joint p f) (hg : Joint p g) :
    Agrees p f g := by
  apply h.measurable
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hf.sub hg

end Physical

end Gsqg.LateSourceParts
