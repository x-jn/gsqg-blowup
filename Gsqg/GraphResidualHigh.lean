module

public import Gsqg.GraphTameHigh

@[expose] public section

/-!
# The high-order nonlinear remainder in §3, Proposition 3.13(b)

Extend the joint integral construction in GraphLinearJet to jets of
arbitrary order. Use the double telescoping identity of Proposition 3.11
to distinguish two perturbation slots, instead of charging all binary
choices separately. This retains the base 8 in the arity estimates.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphResidualHigh
open GraphTameHigh GraphFrequency GraphSlots VerticalJet AnalyticGraph ModeIntegral
open Multilinear (raw delta frequencies spectral)
open Compactness (rep)
open ModeCount (highOrder lowOrder supports mem_supports)
open Wiener (star starPow sandwich bracket envelope)
open GraphCoupling (conv)

section Forms

variable {μ : Measure ℝ} {L : ℝ} {E : Set ℝ} [CompactSpace E] {q m : ℕ}

/-- Actual function representatives of the order-m graph space. -/
def space (μ : Measure ℝ) (L : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Submodule ℝ (ℝ → Jet E m) where
  carrier := {v | StronglyMeasurable v ∧ Integrable v μ ∧ Integrable (dX L v) μ}
  zero_mem' := by
    refine ⟨stronglyMeasurable_zero,integrable_zero _ _ _,?_⟩
    rw [show dX L (0 : ℝ → Jet E m) = 0 by funext k; simp [dX]]
    exact integrable_zero _ _ _
  add_mem' := by
    rintro f g ⟨hf,hf',hf''⟩ ⟨hg,hg',hg''⟩
    refine ⟨hf.add hg,hf'.add hg',?_⟩
    exact (hf''.add hg'').congr (ae_of_all _ fun k => by simp [dX,smul_add])
  smul_mem' := by
    rintro c f ⟨hf,hf',hf''⟩
    refine ⟨stronglyMeasurable_const.smul hf,hf'.smul c,?_⟩
    exact (hf''.smul c).congr (ae_of_all _ fun k => by
      simp only [Pi.smul_apply,dX]; exact smul_comm _ _ _)

theorem space_graph (hL : 0 ≤ L) (f : space μ L E m) :
    IsGraph μ 1 0 L (f : ℝ → Jet E m) := by
  have h : StronglyMeasurable f.val ∧ Integrable f.val μ ∧ Integrable (dX L f.val) μ := f.property
  refine ⟨h.1.aestronglyMeasurable,?_⟩
  rw [mass_succ h.1.aestronglyMeasurable hL,mass_zero,mass_zero]
  exact ENNReal.add_lt_top.mpr ⟨hasFiniteIntegral_iff_eNorm.mp h.2.1.2,
    hasFiniteIntegral_iff_eNorm.mp h.2.2.2⟩

def ofGraph {f : ℝ → Jet E m} {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (h : IsGraph μ 1 ρ L f) (hf : StronglyMeasurable f) : space μ L E m :=
  ⟨f,hf,h.integrable hρ,(h.dx hL).1.integrable hρ⟩

variable (P : Profile E m) (v : Fin (q+2) → space μ P.L E m)

def family : Family (Fin (q+2)) E m :=
  P.family (A := fun i => (v i).val) (fun i => (v i).property.1)

def profiles (i : Fin (q+2)) (t : ℝ) := rep (component E m 0 ((v i).val t))

def kernel (P : Profile E m) (q : ℕ) :=
  CauchyKernel.coefficient (Fintype.card (Fin (q+2))-1) P.α P.c P.χ P.w

def jointTerm (x : ℝ) (y : E) := raw (kernel P q) P.L x (profiles P v) y

variable [SigmaFinite μ]

theorem joint_integrable (x : ℝ) (y : E) :
    Integrable (jointTerm P v x y) (Multilinear.joint (Fin (q+2)) μ) := by
  let F := family P v
  have hd := vertical_domain F (μ := μ) (a := 0) (le_refl 0)
    (fun i => of_full (space_graph P.scale (v i))) (by simp)
  obtain ⟨s,hcard,hord,hf,hw⟩ := hd
  have geom : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.small P.bound rfl rfl P.shape
  have : Nonempty E := ⟨y⟩
  have h := (KernelFubini.term_inversion (m := fun _ => m) F.A (fun _ => 0)
    x geom hcard hord P.scale F.measurable hf hw P.positive P.upper P.nonneg P.cutoff
    P.cutoff_bound F.regular.continuous F.support).1 y y.property
  have he : KernelFubini.scalar (m := fun _ => m) F.A (fun _ => 0) = profiles P v := by
    funext i t
    exact ext_eq_rep _
  rw [he] at h
  exact h

theorem joint_formula (x : ℝ) (y : E) :
    (∫ t, jointTerm P v x y t ∂Multilinear.joint (Fin (q+2)) μ) =
      (family P v).form μ 0 x y := by
  rw [jointTerm,Multilinear.joint_eq x (joint_integrable P v x y)]
  simp only [Family.form, Family.term, Pi.zero_apply, iteratedDeriv_zero]
  rfl

omit [SigmaFinite μ] in
theorem profiles_update (i : Fin (q+2)) (f : space μ P.L E m) (x : ℝ) (y : E)
    (t : (Fin (q+2) → ℝ) × ℝ × ℝ) :
    jointTerm P (Function.update v i f) x y t =
      kernel P q y t.2 *
        (delta P.L x y (fun k => rep (component E m 0 (f.val k))) (t.1 i) t.2 *
          ∏ j ∈ Finset.univ \ {i}, delta P.L x y (profiles P v j) (t.1 j) t.2) := by
  let b := fun j => delta P.L x y (profiles P v j) (t.1 j) t.2
  let u := delta P.L x y (fun k => rep (component E m 0 (f.val k))) (t.1 i) t.2
  have he : (fun j => delta P.L x y (profiles P (Function.update v i f) j) (t.1 j) t.2) =
      Function.update b i u := by
    funext j
    by_cases hj : j = i
    · subst j; simp [profiles,u,delta]
    · simp [profiles,b,hj,delta]
  change _ * (∏ j, delta _ _ _ (profiles P (Function.update v i f) j) (t.1 j) t.2) = _
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i)]

public def canonical (n : ℕ) : DecidableEq (Fin n) := inferInstance

/-- The form in physical variables as an actual symmetric multilinear map. -/
def form (P : Profile E m) (μ : Measure ℝ) [SigmaFinite μ] (q : ℕ) (x : ℝ) (y : E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (q+2) => space μ P.L E m) ℂ where
  toFun v := ∫ t, jointTerm P v x y t ∂Multilinear.joint (Fin (q+2)) μ
  map_update_add' := by
    intro inst v i f g
    have he : inst = canonical (q+2) := Subsingleton.elim _ _
    subst inst
    unfold canonical
    rw [← integral_add (joint_integrable P _ x y) (joint_integrable P _ x y)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [Pi.add_apply, profiles_update, Submodule.coe_add, map_add, rep_add, delta]
    ring
  map_update_smul' := by
    intro inst v i c f
    have he : inst = canonical (q+2) := Subsingleton.elim _ _
    subst inst
    unfold canonical
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [profiles_update, Submodule.coe_smul_of_tower, Pi.smul_apply, delta,
      RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,rep_smul,smul_eq_mul]
    ring

theorem form_eq (x : ℝ) (y : E) : form P μ q x y v = (family P v).form μ 0 x y :=
  joint_formula P v x y

theorem form_symmetric (x : ℝ) (y : E) (e : Equiv.Perm (Fin (q+2))) :
    form P μ q x y (v ∘ e) = form P μ q x y v := by
  rw [form_eq,form_eq]
  simp only [Family.form,Family.term,Pi.zero_apply,iteratedDeriv_zero]
  exact KernelFubini.form_permute μ e (kernel P q y) P.L y x (profiles P v)

end Forms

variable {μ : Measure ℝ} [SigmaFinite μ] {m r : ℕ}
variable {E : Set ℝ} [CompactSpace E]

section Bounds

open Finset (univ)
variable {h g z Z b : ℝ → ℝ≥0∞} {f : Fin (r+2) → ℝ → ℝ≥0∞}

/-- Splitting a single slot is valid before taking the RN derivative
and therefore also on all the discrete atoms. -/
theorem split_slot (hm : StripMeasure μ) (i : Fin (r+2))
    (hmeas : ∀ j, Measurable (f j)) (hZ : Measurable Z) (hf : ∀ k, f i k ≤ Z k + h k) :
    Push.star μ f ≤ᵐ[μ] Push.star μ (Function.update f i Z) +
      Push.star μ (Function.update f i h) := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
  intro s hs _
  rw [Pi.add_def,lintegral_add_left (GraphCoupling.measurable_push _),
    hm.frequency.setLIntegral_star f hs,hm.frequency.setLIntegral_star _ hs,
    hm.frequency.setLIntegral_star _ hs]
  have hmz (j) : Measurable (Function.update f i Z j) := by
    by_cases hj : j = i
    · simpa [hj] using hZ
    · rw [Function.update_of_ne hj]
      exact hmeas j
  have hp : Measurable (fun k : Fin (r+2) → ℝ =>
      ∏ j, Function.update f i Z j (k j)) :=
    Finset.measurable_fun_prod _ fun j _ => (hmz j).comp (measurable_pi_apply j)
  rw [← lintegral_add_left hp]
  exact lintegral_mono
      (fun k => by
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase univ (fun j => Function.update f i Z j (k j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase univ (fun j => Function.update f i h j (k j)) (Finset.mem_univ i),
          Function.update_self,Function.update_self]
        have he (u : ℝ → ℝ≥0∞) : (∏ j ∈ univ.erase i, Function.update f i u j (k j)) =
            ∏ j ∈ univ.erase i, f j (k j) :=
          Finset.prod_congr rfl fun _ hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [he,he,← add_mul]
        exact mul_le_mul_left (hf _) _)

def pair (r : ℕ) (z : ℝ → ℝ≥0∞) (S : Finset (Fin r)) (h g : ℝ → ℝ≥0∞) :=
  Fin.cons (α := fun _ : Fin (r+2) => ℝ → ℝ≥0∞) z
    (Fin.cons (α := fun _ : Fin (r+1) => ℝ → ℝ≥0∞) z (GraphTameHigh.partition S h g))

theorem pair_eq (hm : StripMeasure μ) (hz : Measurable z) (hh : Measurable h)
    (hg : Measurable g) (S : Finset (Fin r)) :
    Push.star μ (pair r z S h g) =ᵐ[μ]
      sandwich μ (starPow μ h S.card) (starPow μ g (r-S.card)) (star μ z z) := by
  have hp (i : Fin (r+2)) : Measurable (pair r z S h g i) := by
    cases i using Fin.cases with
    | zero => exact hz
    | succ i =>
      cases i using Fin.cases
      · exact hz
      · simp only [pair,Fin.cons_succ,GraphTameHigh.partition]
        split <;> assumption
  apply (withDensity_eq_iff_of_sigmaFinite (GraphCoupling.measurable_push _).aemeasurable
    (Wiener.measurable_sandwich ..).aemeasurable).mp
  rw [hm.frequency.star_cons hp,hm.frequency.star_cons (fun i => hp i.succ),
    Wiener.sandwich_spec (conv hm),Wiener.star_spec (conv hm)]
  simp only [pair,Fin.cons_succ,Fin.cons_zero]
  rw [partition_measure hm hh hg,← Measure.conv_assoc (μ.withDensity z) (μ.withDensity z),
    Measure.conv_comm]

theorem lower_N (hm : StripMeasure μ) (hz : Measurable z) (hh : Measurable h)
    (hg : Measurable g) (S : Finset (Fin (r+2))) (hs : S.card ≤ m)
    (h₀ : ∀ k, f 0 k ≤ z k) (h₁ : ∀ k, f 1 k ≤ z k)
    (hb : ∀ i, i ≠ 0 → i ≠ 1 → ∀ k, f i k ≤ GraphTameHigh.partition S h g i k) :
    ∀ᵐ k ∂μ, Push.star μ f k ≤
      offset m r (slice μ (Finset.range (m+1)) h g (star μ z z) r k) := by
  let T := tail (tail S)
  have hT : T.card ≤ m := (card_tail_le _).trans ((card_tail_le _).trans hs)
  have hr : T.card ≤ r := by simpa using Finset.card_le_univ T
  have hf (i : Fin (r+2)) (k : ℝ) : f i k ≤ pair r z T h g i k := by
    cases i using Fin.cases with
    | zero => exact h₀ _
    | succ i =>
      cases i using Fin.cases with
      | zero => exact h₁ _
      | succ i =>
        have hn : i.succ.succ ≠ (1:Fin (r+2)) :=
          fun he => i.succ_ne_zero (Fin.succ_injective _
            (show i.succ.succ = (0:Fin (r+1)).succ from he))
        simpa only [pair,Fin.cons_succ,GraphTameHigh.partition,T,mem_tail]
          using hb i.succ.succ i.succ.succ_ne_zero hn k
  filter_upwards [ModeCount.star_mono hm.frequency hf,pair_eq hm hz hh hg T] with k hk he
  rw [he] at hk
  exact offset_iff.mpr ((mul_le_mul_right hk _).trans
    (slice_dom (Finset.mem_range.mpr (Nat.lt_succ_of_le hT)) hT hr k))

theorem flip (hm : StripMeasure μ) (z g h : ℝ → ℝ≥0∞) :
    sandwich μ h g z =ᵐ[μ] sandwich μ z g h := by
  apply (withDensity_eq_iff_of_sigmaFinite (Wiener.measurable_sandwich ..).aemeasurable
    (Wiener.measurable_sandwich ..).aemeasurable).mp
  rw [Wiener.sandwich_spec (conv hm),Wiener.sandwich_spec (conv hm),
    Measure.conv_comm (μ.withDensity h),Measure.conv_assoc,
    Measure.conv_comm (μ.withDensity h),← Measure.conv_assoc,Measure.conv_comm (μ.withDensity g)]

/-- A highest derivative in an untagged input may come from either
summand. Splitting that slot keeps the derivative of the perturbation
linear and charges the derivative of the background to the lower term. -/
theorem top_N (hm : StripMeasure μ) (ho : 1 ≤ m)
    (hz : Measurable z) (hh : Measurable h) (hg : Measurable g)
    (hb : Measurable b) (hZ : Measurable Z) (hbg : b ≤ g) (hbz : b ≤ z)
    (i : Fin (r+2)) (hf : ∀ j, Measurable (f j))
    (h₀ : ∀ k, f 0 k ≤ (if i = 0 then Z else b) k)
    (h₁ : ∀ k, f 1 k ≤ (if i = 1 then Z else b) k)
    (hr : ∀ j, j ≠ 0 → j ≠ 1 → ∀ k, f j k ≤ (if j = i then Z + h else g) k) :
    ∀ᵐ k ∂μ, Push.star μ f k ≤ sandwich μ b (starPow μ g r) Z k +
      offset m r (slice μ (Finset.range (m+1)) h g (star μ z z) r k) := by
  by_cases h0 : i = 0
  · subst i
    simp only [↓reduceIte,zero_ne_one] at h₀ h₁
    have h' (j : Fin (r+2)) (hj : j ≠ 0) (hj' : j ≠ 1) (k) : f j k ≤ g k := by
      simpa only [hj,↓reduceIte] using hr j hj hj' k
    filter_upwards [GraphCoupling.sandwich_bound hm hZ hb hg (by simp : (1:Fin (r+2)) ≠ 0)
      h₀ h₁ h'] with k hk
    exact le_add_right hk
  rw [ite_eq_right h0] at h₀
  by_cases h1 : i = 1
  · subst i
    rw [ite_eq_left rfl] at h₁
    have h' (j : Fin (r+2)) (hj : j ≠ 0) (hj' : j ≠ 1) (k) : f j k ≤ g k := by
      simpa only [hj',↓reduceIte] using hr j hj hj' k
    filter_upwards [GraphCoupling.sandwich_bound hm hb hZ hg (by simp : (1:Fin (r+2)) ≠ 0)
      h₀ h₁ h',flip hm Z (starPow μ g r) b] with k hk he
    rw [he]
    exact le_add_right hk
  rw [ite_eq_right h1] at h₁
  have hsplit := split_slot hm i hf hZ (h := h) (fun k => by
    simpa only [↓reduceIte,Pi.add_apply] using hr i h0 h1 k)
  have ht := GraphCoupling.sandwich_bound hm hb hZ hg h0 (f := Function.update f i Z)
    (fun k => by rw [Function.update_of_ne (Ne.symm h0)]; exact h₀ k)
    (fun k => by rw [Function.update_self])
    (fun j hj hji k => by
      rw [Function.update_of_ne hji]
      by_cases hj' : j = 1
      · subst j
        exact (h₁ k).trans (hbg k)
      · simpa only [hji,↓reduceIte] using hr j hj hj' k)
  have hl := lower_N hm hz hh hg (f := Function.update f i h) {i} (by simpa using ho)
    (fun k => by rw [Function.update_of_ne (Ne.symm h0)]; exact (h₀ k).trans (hbz k))
    (fun k => by rw [Function.update_of_ne (Ne.symm h1)]; exact (h₁ k).trans (hbz k))
    (fun j hj hj' k => by
      by_cases he : j = i
      · subst j
        simp [GraphTameHigh.partition]
      · simpa only [GraphTameHigh.partition,Function.update_of_ne he,Finset.mem_singleton,he,
          ↓reduceIte] using hr j hj hj' k)
  filter_upwards [hsplit,ht,hl,flip hm Z (starPow μ g r) b] with k hk hk' hk'' he
  rw [he]
  exact hk.trans (add_le_add hk' hk'')

end Bounds

section Coefficients

variable {L : ℝ} {x y u : ℝ → Jet E m}

/-- The high slot is measured without any horizontal moment in the
vertical estimate and with the full graph norm in the mixed one. -/
def high (mixed : Bool) (L : ℝ) (u : ℝ → Jet E m) : ℝ → ℝ≥0∞ :=
  if mixed then weight L m u else single m u

theorem high_measurable (mixed : Bool) (L : ℝ) (hu : StronglyMeasurable u) :
    Measurable (high mixed L u) := by
  unfold high
  split
  · exact weight_measurable hu _ _
  · exact measurable_single hu _

theorem high_le (mixed : Bool) (hL : 0 ≤ L) (u : ℝ → Jet E m) (k : ℝ) :
    high mixed L u k ≤ weight L m u k := by
  unfold high
  split
  · exact le_rfl
  · rw [weight_top hL,KernelSeries.density,single]
    exact (eNorm_le_iff_norm_le.mpr (norm_component_le ..)).trans
      (le_mul_of_one_le_right' (le_add_right le_rfl))

theorem high_add (mixed : Bool) (hL : 0 ≤ L) (x u : ℝ → Jet E m) (k : ℝ) :
    high mixed L (x+u) k ≤ high mixed L x k + high mixed L u k := by
  unfold high
  split
  · simp only [weight_top hL,KernelSeries.density,Pi.add_apply,← add_mul]
    exact mul_le_mul_left (eNorm_add_le ..) _
  · simp only [single,Pi.add_apply,map_add]
    exact eNorm_add_le ..

theorem weight_add (hL : 0 ≤ L) (j : ℕ) (x u : ℝ → Jet E m) (k : ℝ) :
    weight L j (x+u) k ≤ weight L j x k + weight L j u k := by
  unfold weight
  simp only [Pi.add_apply,map_add]
  refine le_trans ?_ (ENNReal.ofReal_add_le ..)
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_add,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => norm_add_le ..) (by positivity)

def small (L : ℝ) (x u : ℝ → Jet E m) := weight L 1 x + weight L 1 u

def prev (L : ℝ) (u : ℝ → Jet E m) := weight L (max 1 (m-1)) u

def large (L : ℝ) (x u : ℝ → Jet E m) := weight L m x + prev L u

theorem small_measurable (L : ℝ) (hx : StronglyMeasurable x) (hu : StronglyMeasurable u) :
    Measurable (small L x u) :=
  (weight_measurable hx _ _).add (weight_measurable hu _ _)

theorem large_measurable (L : ℝ) (hx : StronglyMeasurable x) (hu : StronglyMeasurable u) :
    Measurable (large L x u) :=
  (weight_measurable hx _ _).add (weight_measurable hu _ _)

theorem low_le (hL : 0 ≤ L) (ho : 1 ≤ m) (h : y = x+u ∨ y = x)
    (j : ℕ) (hj : j ≤ max 1 (m-1)) (k : ℝ) : weight L j y k ≤ large L x u k := by
  have hl := weight_mono hL (by omega : j ≤ m) x k
  rcases h with rfl|rfl
  · exact (weight_add hL j x u k).trans (add_le_add hl (weight_mono hL hj u k))
  · exact le_add_right hl

theorem small_le (hL : 0 ≤ L) (h : y = x+u ∨ y = x) (k : ℝ) :
    weight L 1 y k ≤ small L x u k := by
  rcases h with rfl|rfl
  · exact weight_add hL _ _ _ _
  · exact le_add_right (le_refl (weight L 1 _ k))

theorem large_le (mixed : Bool) (hL : 0 ≤ L) (h : y = x+u ∨ y = x) (k : ℝ) :
    high mixed L y k ≤ (high mixed L u + large L x u) k := by
  have hl : high mixed L x k ≤ large L x u k := le_add_right (high_le _ hL _ _)
  rcases h with rfl|rfl
  · exact (high_add mixed hL x u k).trans (by rw [add_comm]; exact add_le_add le_rfl hl)
  · exact le_add_left hl

theorem marked_high (mixed : Bool) (h : y = u ∨ y = 0) (k : ℝ) :
    high mixed L y k ≤ high mixed L u k := by
  rcases h with rfl|rfl
  · exact le_rfl
  · cases mixed <;> simp [high,single,weight]

theorem marked_weight (h : y = u ∨ y = 0) (j : ℕ) (k : ℝ) :
    weight L j y k ≤ weight L j u k := by
  rcases h with rfl|rfl
  · exact le_rfl
  · simp [weight]

end Coefficients

section Inputs

variable (P : Profile E m) (x u : space μ P.L E m)

/-- A permutation puts both visible perturbations first. The second may
vanish in the telescoping representation. -/
def inputs (i : Fin (r+2)) (j : Fin (r+1)) :=
  TameNorm.remainderInputs x u 0 i j ∘ Equiv.swap (1:Fin (r+2)) j.succ

variable (i : Fin (r+2)) (j : Fin (r+1))

omit [SigmaFinite μ] in
theorem front : inputs P x u i j 0 = u := by
  have he : Equiv.swap (1:Fin (r+2)) j.succ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm j.succ_ne_zero)
  simp [inputs,he]

omit [SigmaFinite μ] in
theorem second : inputs P x u i j 1 = u ∨ inputs P x u i j 1 = 0 := by
  simp only [inputs,Function.comp_apply,Equiv.swap_apply_left]
  exact TameNorm.remainder_perturbation _ _ _ _ _

omit [SigmaFinite μ] in
theorem rest {k : Fin (r+2)} (h₀ : k ≠ 0) (h₁ : k ≠ 1) :
    inputs P x u i j k = x+u ∨ inputs P x u i j k = x := by
  let e := Equiv.swap (1:Fin (r+2)) j.succ
  have he : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm j.succ_ne_zero)
  have he' : e 1 = j.succ := Equiv.swap_apply_left _ _
  have hk₀ : e k ≠ 0 := fun h => h₀ (e.injective (h.trans he.symm))
  have hk₁ : e k ≠ j.succ := fun h => h₁ (e.injective (h.trans he'.symm))
  simpa only [inputs,Function.comp_apply,e,add_zero,or_self] using TameNorm.remainder_other x u 0 i j hk₀ hk₁

def A (k : Fin (r+2)) := (inputs P x u i j k).val

omit [SigmaFinite μ] in
theorem marked {k : Fin (r+2)} (hk : k = 0 ∨ k = 1) :
    A P x u i j k = u.val ∨ A P x u i j k = 0 := by
  rcases hk with rfl|rfl
  · exact .inl (congrArg Subtype.val (front P x u i j))
  · exact (second P x u i j).imp (congrArg Subtype.val) (congrArg Subtype.val)

omit [SigmaFinite μ] in
theorem ordinary {k : Fin (r+2)} (h₀ : k ≠ 0) (h₁ : k ≠ 1) :
    A P x u i j k = x.val + u.val ∨ A P x u i j k = x.val :=
  (rest P x u i j h₀ h₁).imp (congrArg Subtype.val) (congrArg Subtype.val)

omit [SigmaFinite μ] in
theorem measurable_A (k) : StronglyMeasurable (A P x u i j k) := (inputs P x u i j k).property.1

omit [SigmaFinite μ] in
theorem full_A (k) : IsGraph μ 1 0 P.L (A P x u i j k) :=
  space_graph P.scale (inputs P x u i j k)

def main (mixed : Bool) (r : ℕ) :=
  sandwich μ (weight P.L 1 u.val) (starPow μ (small P.L x.val u.val) r) (high mixed P.L u.val)

def low (r : ℕ) := slice μ (Finset.range (m+1)) (large P.L x.val u.val)
  (small P.L x.val u.val) (star μ (prev P.L u.val) (prev P.L u.val)) r

theorem lower_term (hm : StripMeasure μ) (S : Finset (Fin (r+2)))
    (hs : S ∈ supports (Fin (r+2)) m) :
    ∀ᵐ k ∂μ, ModeCount.product μ (A P x u i j) P.L (lowOrder m S) k ≤
      offset m r (low P x u r k) := by
  have h₀ (l : Fin (r+2)) (hl : l = 0 ∨ l = 1) (k : ℝ) :
      weight P.L (lowOrder m S l) (A P x u i j l) k ≤ prev P.L u.val k := by
    refine (marked_weight (marked P x u i j hl) _ _).trans (weight_mono P.scale ?_ u.val k)
    unfold lowOrder
    split <;> omega
  refine lower_N (f := fun l => weight P.L (lowOrder m S l) (A P x u i j l)) hm
    (weight_measurable u.property.1 ..) (large_measurable P.L x.property.1 u.property.1)
    (small_measurable P.L x.property.1 u.property.1) S (mem_supports.mp hs)
    (h₀ 0 (.inl rfl)) (h₀ 1 (.inr rfl)) ?_
  intro l hl hl' k
  have hy := ordinary P x u i j hl hl'
  unfold GraphTameHigh.partition lowOrder
  split
  · exact low_le P.scale P.order hy _ le_rfl k
  · exact small_le P.scale hy k

def top (mixed : Bool) (l t : Fin (r+2)) :=
  if t = l then high mixed P.L (A P x u i j t) else weight P.L 1 (A P x u i j t)

theorem top_term (hm : StripMeasure μ) (mixed : Bool) (l : Fin (r+2)) :
    ∀ᵐ k ∂μ, Push.star μ (top P x u i j mixed l) k ≤
      main P x u mixed r k + offset m r (low P x u r k) := by
  have ht (t) : Measurable (top P x u i j mixed l t) := by
    unfold top
    split
    · exact high_measurable _ _ (measurable_A ..)
    · exact weight_measurable (measurable_A ..) _ _
  have hb (t : Fin (r+2)) (h : t = 0 ∨ t = 1) (k : ℝ) :
      top P x u i j mixed l t k ≤ (if l = t then high mixed P.L u.val else weight P.L 1 u.val) k := by
    unfold top
    by_cases he : l = t
    · rw [ite_eq_left he,ite_eq_left he.symm]
      exact marked_high mixed (marked P x u i j h) k
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
      exact marked_weight (marked P x u i j h) _ k
  refine top_N hm P.order (weight_measurable u.property.1 ..)
    (large_measurable P.L x.property.1 u.property.1)
    (small_measurable P.L x.property.1 u.property.1)
    (weight_measurable u.property.1 ..) (high_measurable mixed P.L u.property.1)
    (fun k => le_add_left (le_refl (weight P.L 1 u.val k)))
    (weight_mono P.scale (le_max_left 1 (m-1)) u.val) l ht
    (hb 0 (.inl rfl)) (hb 1 (.inr rfl)) ?_
  intro t ht₀ ht₁ k
  unfold top
  split
  · exact large_le mixed P.scale (ordinary P x u i j ht₀ ht₁) k
  · exact small_le P.scale (ordinary P x u i j ht₀ ht₁) k

end Inputs

section Children

open StarProduct (synth)
variable (P : Profile E m) (x u : space μ P.L E m)
variable (i : Fin (r+2)) (j : Fin (r+1))

theorem child_graph (hm : StripMeasure μ) (ho : 2 ≤ m) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y =
        (family P (inputs P x u i j)).form μ 0 t y) ∧
      ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2)^2 * KernelSeries.density P.L G k ≤
        P.top*((r:ℝ≥0∞)+2)^5 * 8^(r+2) * main P x u true r k + P.rest * low P x u r k := by
  refine graph P hm ho (measurable_A P x u i j) (full_A P x u i j) ?_
    (lower_term P x u i j hm)
  intro l
  have he : ModeCount.product μ (A P x u i j) P.L (highOrder m l) =
      Push.star μ (top P x u i j true l) := by
    unfold ModeCount.product
    congr 1
    funext t k
    unfold top highOrder
    split <;> rfl
  rw [he]
  exact top_term P x u i j hm true l

theorem child_vertical (hm : StripMeasure μ) :
    ∃ G : ℝ → C(E,ℂ), Integrable G μ ∧
      (∀ t (y : E), synth μ G t y =
        iteratedDerivWithin m ((family P (inputs P x u i j)).form μ 0 t) E y) ∧
      ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2)^2 * ‖G k‖ₑ ≤
        P.top*((r:ℝ≥0∞)+2)^5 * 8^(r+2) * main P x u false r k + P.rest * low P x u r k := by
  let F := family P (inputs P x u i j)
  obtain ⟨G,hG,hinv,hb⟩ := GraphTame.exists_tame_b F hm le_rfl
    (fun l => GraphSlots.of_full (full_A P x u i j l))
  refine ⟨G,hG,hinv,?_⟩
  have he (l : Fin (r+2)) :
      ModeCount.verticalTop μ F.A F.lambda l = Push.star μ (top P x u i j false l) := by
    unfold ModeCount.verticalTop
    congr 1
    funext t k
    unfold top
    split_ifs with h
    · subst t
      exact ofReal_norm _
    · rfl
  filter_upwards [hb,ae_all_iff.mpr (top_term P x u i j hm false),
    (eventually_all_finset _).mpr (lower_term P x u i j hm)] with k hk ht hl
  refine aggregate ?_ ht hl
  simp_rw [he,GraphTame.constant_eq,GraphTame.lower_eq] at hk
  refine hk.trans ?_
  have hn : 1 ≤ (r:ℝ≥0∞)+2 := le_add_left (by norm_num)
  have hc : 1 ≤ (m:ℝ≥0∞)+1 := le_add_left le_rfl
  have h₀ : 1 ≤ (4:ℝ≥0∞) * ((r:ℝ≥0∞)+2)^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn)
  have h₁ : 1 ≤ (2:ℝ≥0∞) * ((m:ℝ≥0∞)+1) * ((r:ℝ≥0∞)+2) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hn
  apply add_le_add
  · refine (le_mul_of_one_le_left' h₀).trans_eq ?_
    simp only [F,family,Profile.family,Profile.top]
    ring
  · refine (le_mul_of_one_le_left' h₁).trans_eq ?_
    unfold A
    simp only [F,family,Profile.family,Profile.low]
    push_cast
    ring

end Children

section Blocks

open Finset (univ)
open StarProduct (synth)
variable {X : Type*} [NormedAddCommGroup X]

abbrev Terms (r : ℕ) (X : Type*) := Fin (r+2) → Fin (r+1) → ℝ → X

def block (F : Terms r X) (k : ℝ) := ∑ i, ∑ j, F i j k

theorem block_bound {F : Terms r X} {k : ℝ} {R w : ℝ≥0∞}
    (hb : ∀ i j, ((r:ℝ≥0∞)+2)^2 * (‖F i j k‖ₑ*w) ≤ R) :
    ‖block F k‖ₑ*w ≤ R := by
  have h₀ : ((r:ℝ≥0∞)+2)^2 ≠ 0 := by positivity
  have h₁ : ((r:ℝ≥0∞)+2)^2 ≠ ⊤ := by finiteness
  calc
    _ ≤ (∑ i, ∑ j, ‖F i j k‖ₑ) * w :=
      mul_le_mul_left ((eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => eNorm_sum_le _ _)) _
    _ ≤ ∑ _ : Fin (r+2), ∑ _ : Fin (r+1), R / ((r:ℝ≥0∞)+2)^2 := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.le_div_iff_mul_le (.inl h₀) (.inl h₁),mul_comm]
      exact hb i j
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Finset.card_univ,
        Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      push_cast
      refine (mul_le_mul_right (mul_le_mul_left
        (add_le_add_right (by norm_num : (1:ℝ≥0∞) ≤ 2) (r:ℝ≥0∞)) _) _).trans_eq ?_
      rw [← mul_assoc,← sq,mul_comm,ENNReal.div_mul_cancel h₀ h₁]

omit [SigmaFinite μ] in
theorem block_integrable {F : Terms r X} (hi : ∀ i j, Integrable (F i j) μ) :
    Integrable (block F) μ :=
  integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => hi i j

variable [NormedSpace ℂ X]

omit [SigmaFinite μ] in
theorem synth_sum {n : ℕ} (H : Fin n → ℝ → X)
    (h : ∀ i, Integrable (H i) μ) (t : ℝ) :
    synth μ (fun k => ∑ i, H i k) t = ∑ i, synth μ (H i) t := by
  have hb := synth_lc univ (fun _ => 1) H (fun i _ => h i) t
  unfold linearCombination at hb
  simpa only [one_smul] using hb

omit [SigmaFinite μ] in
theorem block_synth {F : Terms r X} (hi : ∀ i j, Integrable (F i j) μ) (t : ℝ) :
    synth μ (block F) t = ∑ i, ∑ j, synth μ (F i j) t := by
  have h (i : Fin (r+2)) : Integrable (fun k => ∑ j, F i j k) μ :=
    integrable_finsetSum univ fun j _ => hi i j
  unfold block
  rw [synth_sum (fun i k => ∑ j, F i j k) h]
  exact Finset.sum_congr rfl fun i _ => synth_sum _ (hi i) t

variable (P : Profile E m) (x u : space μ P.L E m)

/-- The actual homogeneous residual of order r+2, without an undetermined
linear correction. -/
def residual (r : ℕ) (t y : ℝ) :=
  (family P (q := r) (fun _ => x+u)).form μ 0 t y -
  (family P (q := r) (fun _ => x)).form μ 0 t y -
  (r+2) • (family P (q := r) (TameNorm.initial x u)).form μ 0 t y

theorem expand (r : ℕ) (t : ℝ) (y : E) :
    residual P x u r t y = ∑ i : Fin (r+2), ∑ j : Fin (r+1),
      (family P (inputs P x u i j)).form μ 0 t y := by
  have hd := TameNorm.difference x u 0 (form P μ r t y) (fun v e => form_symmetric P v t y e)
  simp only [add_zero,sub_zero] at hd
  rw [residual,← form_eq,← form_eq,← form_eq,hd]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ((form_symmetric P _ t y (Equiv.swap 1 j.succ)).symm.trans (form_eq P _ t y))

theorem expand_vertical (r : ℕ) (t : ℝ) (y : E) :
    iteratedDerivWithin m (residual P x u r t) E y = ∑ i : Fin (r+2), ∑ j : Fin (r+1),
      iteratedDerivWithin m ((family P (inputs P x u i j)).form μ 0 t) E y := by
  let F := fun i j => (family P (inputs (r := r) P x u i j)).form μ 0 t
  have he : EqOn (residual P x u r t) (∑ i, ∑ j, F i j) E := by
    intro a ha
    simp only [Finset.sum_apply]
    exact expand P x u r t ⟨a,ha⟩
  have hf (i j) : ContDiffWithinAt ℝ m (F i j) E y :=
    (vertical_graph (family P (inputs P x u i j)) le_rfl
      (fun l => of_full (full_A P x u i j l)) t (r := m) le_rfl).1 y y.property
  have hu := (family P (q := r) (fun _ => x)).unique
  have hd (i) : ContDiffWithinAt ℝ m (∑ j, F i j) E y := by
    rw [Finset.sum_fn]
    exact ContDiffWithinAt.sum (f := F i) (s := univ) (fun j _ => hf i j)
  rw [iteratedDerivWithin_congr he y.property,iteratedDerivWithin_sum
    (f := fun i => ∑ j, F i j) (I := univ) y.property hu (fun i _ => hd i)]
  exact Finset.sum_congr rfl fun i _ =>
    iteratedDerivWithin_sum (f := F i) (I := univ) y.property hu (fun j _ => hf i j)

end Blocks

section Sum

variable (P : Profile E m) (x u : space μ P.L E m)

def lowerDensity :=
  star μ (GraphTameHigh.q μ P.rest m (large P.L x.val u.val) (small P.L x.val u.val))
    (star μ (prev P.L u.val) (prev P.L u.val))

def majorant (mixed : Bool) (k : ℝ) :=
  P.top * poly 5 * sandwich μ (weight P.L 1 u.val)
    (envelope μ (small P.L x.val u.val)) (high mixed P.L u.val) k +
    lowerDensity P x u k

theorem collected (hm : StripMeasure μ) {mixed : Bool}
    {X : Type*} [NormedAddCommGroup X] {F : ∀ r, Terms r X}
    (w : ℝ → ℝ≥0∞)
    (hb : ∀ (r : ℕ) i j, ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2)^2 * (‖F r i j k‖ₑ*w k) ≤
      P.top*((r:ℝ≥0∞)+2)^5 * 8^(r+2) * main P x u mixed r k + P.rest * low P x u r k) :
    ∀ᵐ k ∂μ, ∑' r, ‖block (F r) k‖ₑ*w k ≤ majorant P x u mixed k := by
  refine series_bound (F := fun r k => ‖block (F r) k‖ₑ*w k) (a := 5) (b := 0) (S := Finset.range (m+1))
    (A := P.top) (B := P.rest) (σ := weight P.L 1 u.val) (Z := high mixed P.L u.val)
    (h := large P.L x.val u.val) (g := small P.L x.val u.val)
    (z := star μ (prev P.L u.val) (prev P.L u.val)) hm ?_
  intro r
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hb r i))] with k hk
  exact block_bound (F := F r) (k := k) (w := w k) hk

omit [SigmaFinite μ] in
theorem smallness (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    bracket μ 0 (small P.L x.val u.val) ≤ 1/32 := by
  rw [small,TameNorm.bracket_add (weight_measurable x.property.1 ..).aemeasurable
    (weight_measurable u.property.1 ..).aemeasurable]
  exact hs

theorem q_ne_top (hm : StripMeasure μ) (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    bracket μ 0 (GraphTameHigh.q μ P.rest m (large P.L x.val u.val)
      (small P.L x.val u.val)) ≠ ⊤ := by
  have hx := (space_graph P.scale x).finite
  have ho := P.order
  have hu : cut μ 0 P.L (max 1 (m-1)) u.val ≠ ⊤ :=
    cut_finite P.scale (space_graph P.scale u) (by omega)
  have hC := P.rest_ne_top
  exact ((q_norm (C := P.rest) hm le_rfl P.scale x.property.1 u.property.1 hs).trans_lt
    (by finiteness)).ne

theorem pair_ne_top (hm : StripMeasure μ) :
    bracket μ 0 (star μ (prev P.L u.val) (prev P.L u.val)) ≠ ⊤ := by
  have ho := P.order
  have hp : bracket μ 0 (prev P.L u.val) ≠ ⊤ :=
    cut_finite P.scale (space_graph P.scale u) (by omega)
  exact ((Wiener.bracket_star (conv hm) le_rfl _ _).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hp hp))).ne

/-- The weighted remainder coefficient is finite whenever the previous
vertical order of the perturbation is finite at the same radius. -/
theorem weighted_lower (hm : StripMeasure μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : cut μ ρ P.L 1 x.val + cut μ ρ P.L 1 u.val ≤ 1/32) :
    bracket μ ρ (lowerDensity P x u) ≤
      2*P.rest*(m+1)*(1+mass μ 1 ρ P.L x.val + cut μ ρ P.L (max 1 (m-1)) u.val)^m *
        (cut μ ρ P.L (max 1 (m-1)) u.val)^2 := by
  rw [sq]
  exact (Wiener.bracket_star (conv hm) hρ _ _).trans (mul_le_mul'
    (q_norm hm hρ P.scale x.property.1 u.property.1 hs)
    (Wiener.bracket_star (conv hm) hρ _ _))

end Sum

section Conclusion

open StarProduct (synth)
variable (P : Profile E m) (x u : space μ P.L E m)

/-- Proposition 3.13(b), vertical derivative. For m = 1 the quadratic
term still involves the first derivative of u, as seen in prev. -/
theorem nl_N3b (hm : StripMeasure μ)
    (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    ∃ F : ℕ → ℝ → C(E,ℂ), Wiener.Absolute μ (Wiener.analytic 0) F ∧
      (∀ r t (y : E), synth μ (F r) t y =
        iteratedDerivWithin m (residual P x u r t) E y) ∧
      ∀ᵐ k ∂μ, ‖∑' r, F r k‖ₑ ≤ majorant P x u false k := by
  choose F hF hi hb using fun (r : ℕ) (i : Fin (r+2)) (j : Fin (r+1)) =>
    child_vertical P x u i j hm
  have H : ∀ᵐ k ∂μ, ∑' r, ‖block (F r) k‖ₑ ≤ majorant P x u false k := by
    have hw := collected P x u hm (mixed := false) (F := F) (fun _ => 1)
      (fun r i j => by simpa only [mul_one] using hb r i j)
    simpa only [mul_one] using hw
  refine ⟨fun r => block (F r),?_,?_,H.mono fun _ hk => eNorm_tsum_le_tsum_eNorm.trans hk⟩
  · exact series_absolute hm (smallness P x u hs)
      (cut_finite P.scale (space_graph P.scale u) P.order)
      (single_finite u.property.1 (space_graph P.scale u |>.integrable le_rfl) m)
      (q_ne_top P x u hm hs) (pair_ne_top P u hm) (ENNReal.mul_ne_top P.top_ne_top (poly_lt 5).ne)
      (fun r => (block_integrable (hF r)).aestronglyMeasurable) H
  · intro r t y
    rw [block_synth (hF r),expand_vertical]
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hi r i j t y

/-- Full graph estimate of Proposition 3.13(b), with no derivative of
order m on the lower-order term. -/
theorem nl_N3b_graph (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    ∃ F : ℕ → ℝ → Jet E m, Wiener.Absolute μ (Wiener.joint 1 0 P.L) F ∧
      (∀ r t (y : E), component E m 0 (synth μ (F r) t) y = residual P x u r t y) ∧
      ∀ᵐ k ∂μ, KernelSeries.density P.L (fun t => ∑' r, F r t) k ≤ majorant P x u true k := by
  choose F hF hi hb using fun (r : ℕ) (i : Fin (r+2)) (j : Fin (r+1)) =>
    child_graph P x u i j hm ho
  have H := collected P x u hm (mixed := true) (F := F)
    (fun k => 1 + Wiener.horizontal P.L k) hb
  refine ⟨fun r => block (F r),?_,?_,?_⟩
  · exact graph_absolute hm (smallness P x u hs)
      (cut_finite P.scale (space_graph P.scale u) P.order)
      (cut_finite P.scale (space_graph P.scale u) le_rfl)
      (q_ne_top P x u hm hs) (pair_ne_top P u hm) (ENNReal.mul_ne_top P.top_ne_top (poly_lt 5).ne)
      (fun r => (block_integrable (hF r)).aestronglyMeasurable) H
  · intro r t y
    rw [block_synth (hF r),expand]
    simp only [map_sum,sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hi r i j t y
  · filter_upwards [H] with k hk
    rw [ENNReal.tsum_mul_right] at hk
    exact (mul_le_mul_left eNorm_tsum_le_tsum_eNorm _).trans hk

end Conclusion

section Norm

variable (P : Profile E m) (x u : space μ P.L E m)

/-- Integrating the actual two-term bound. The coefficient of the
top norm involves only the order-one perturbation, independent of m.
When m = 1 the last term may involve the top norm too. -/
theorem norm_bound (hm : StripMeasure μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : cut μ ρ P.L 1 x.val + cut μ ρ P.L 1 u.val ≤ 1/32)
    {mixed : Bool} {H : ℝ → ℝ≥0∞} (hb : H ≤ᵐ[μ] majorant P x u mixed) :
    bracket μ ρ H ≤
      2 * (P.top * poly 5) * cut μ ρ P.L 1 u.val * bracket μ ρ (high mixed P.L u.val) +
      2*P.rest*(m+1)*(1+mass μ 1 ρ P.L x.val + cut μ ρ P.L (max 1 (m-1)) u.val)^m *
        (cut μ ρ P.L (max 1 (m-1)) u.val)^2 := by
  have hg : bracket μ ρ (small P.L x.val u.val) ≤ 1/32 := by
    rw [small,TameNorm.bracket_add (weight_measurable x.property.1 ..).aemeasurable
      (weight_measurable u.property.1 ..).aemeasurable]
    exact hs
  have ht := tame_norm (C := P.top*poly 5) (σ := weight P.L 1 u.val)
    (Z := high mixed P.L u.val)
    (D := GraphTameHigh.q μ P.rest m (large P.L x.val u.val) (small P.L x.val u.val))
    (z := star μ (prev P.L u.val) (prev P.L u.val)) hm hρ hg hb
  refine ht.trans (add_le_add le_rfl ?_)
  rw [sq]
  exact mul_le_mul' (q_norm hm hρ P.scale x.property.1 u.property.1 hs)
    (Wiener.bracket_star (conv hm) hρ _ _)

end Norm


end Gsqg.GraphResidualHigh
