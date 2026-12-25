module

public import Gsqg.TameNorm
public import Gsqg.WaveMarked

@[expose] public section

/-!
# High-order bounds for graph operators, Proposition 3.13

All majorants below use the actual reference measure (including atoms).
The coefficient of the highest derivative only involves the lowest
profile norms. The lower coefficient is kept separate even at m = 1.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Gsqg.GraphTameHigh

open GraphFrequency ModeCount ModeIntegral VerticalJet StarProduct AnalyticGraph
open Wiener (bracket star starPow envelope sandwich)
open GraphTame (profileSize base)
open GraphCoupling (conv zero)

variable {μ : Measure ℝ} {ρ L : ℝ} {n m : ℕ} {E : Set ℝ} [CompactSpace E]

/-- Truncated vertical norm with one horizontal weight. -/
def weight (L : ℝ) (r : ℕ) (f : ℝ → Jet E m) (k : ℝ) :=
  ENNReal.ofReal ((1+L*|k|) * ∑ j ∈ range (r+1), ‖component E m j (f k)‖)

def cut (μ : Measure ℝ) (ρ L : ℝ) (r : ℕ) (f : ℝ → Jet E m) :=
  bracket μ ρ (weight L r f)

theorem weight_measurable {f : ℝ → Jet E m} (hf : StronglyMeasurable f) (L : ℝ) (r : ℕ) :
    Measurable (weight L r f) :=
  TameNorm.measurable_slot (A := fun _ : Fin 1 => f) (L := L) (fun _ => hf) (fun _ => r) 0

theorem weight_mono (hL : 0 ≤ L) {r s : ℕ} (hrs : r ≤ s) (f : ℝ → Jet E m) (k : ℝ) :
    weight L r f k ≤ weight L s f k :=
  ENNReal.ofReal_le_ofReal (ell_mono (fun _ : Fin 1 => f) L hL 0 hrs k)

theorem weight_top (hL : 0 ≤ L) (f : ℝ → Jet E m) :
    weight L m f = KernelSeries.density L f :=
  funext fun k => GraphTame.ell_eq (fun _ : Fin 1 => f) hL 0 k

theorem cut_top (hL : 0 ≤ L) {f : ℝ → Jet E m} (hf : AEStronglyMeasurable f μ) :
    cut μ ρ L m f = mass μ 1 ρ L f := by
  rw [cut,weight_top hL,KernelSeries.bracket_density hf]

theorem cut_mono (hL : 0 ≤ L) {r s : ℕ} (hrs : r ≤ s) (f : ℝ → Jet E m) :
    cut μ ρ L r f ≤ cut μ ρ L s f :=
  Wiener.bracket_mono (Eventually.of_forall (weight_mono hL hrs f)) _

variable {C : ℝ≥0∞} {g h z : ℝ → ℝ≥0∞}

/-- The coefficients pₘ and qₘ differ by the permitted exponents. -/
def coefficient (μ : Measure ℝ) (C : ℝ≥0∞) (s : Finset ℕ) (h g : ℝ → ℝ≥0∞) (k : ℝ) :=
  C * ∑ j ∈ s, star μ (starPow μ h j) (envelope μ g) k

def p (μ : Measure ℝ) (C : ℝ≥0∞) (m : ℕ) (h g : ℝ → ℝ≥0∞) :=
  coefficient μ C (Icc 1 m) h g

def q (μ : Measure ℝ) (C : ℝ≥0∞) (m : ℕ) (h g : ℝ → ℝ≥0∞) :=
  coefficient μ C (range (m+1)) h g

theorem measurable_coefficient (μ : Measure ℝ) (C : ℝ≥0∞) (s : Finset ℕ)
    (h g : ℝ → ℝ≥0∞) : Measurable (coefficient μ C s h g) :=
  measurable_const.fun_mul (Finset.measurable_fun_sum s (fun _ _ => Wiener.measurable_star ..))

variable [SigmaFinite μ]

theorem bracket_coefficient (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (s : Finset ℕ)
    (hg : bracket μ ρ g ≤ 1/32) :
    bracket μ ρ (coefficient μ C s h g) ≤ C * ∑ j ∈ s, (bracket μ ρ h)^j * 2 := by
  let F := fun j => star μ (starPow μ h j) (envelope μ g)
  have hf (j : ℕ) : Measurable (F j) := Wiener.measurable_star ..
  unfold coefficient
  rw [Wiener.bracket_smul (Finset.measurable_fun_sum s (fun j _ => hf j)),
    TameNorm.bracket_sum s hf]
  exact mul_le_mul_right (sum_le_sum fun j _ => (Wiener.bracket_star (conv hm) hρ _ _).trans
    (mul_le_mul' (Wiener.bracket_starPow (conv hm) (zero hm) hρ h j)
      (Wiener.bracket_envelope (conv hm) (zero hm) hρ hg))) _

theorem bracket_p (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hg : bracket μ ρ g ≤ 1/32) :
    bracket μ ρ (p μ C m h g) ≤
      2*C*m * bracket μ ρ h * (1+bracket μ ρ h)^(m-1) := by
  let A := bracket μ ρ h
  refine (bracket_coefficient hm hρ (Icc 1 m) hg).trans ?_
  have ha (i : ℕ) (hi : i ∈ Icc 1 m) : A^i * 2 ≤ A*(1+A)^(m-1)*2 := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    rw [show A^i = A*A^(i-1) by rw [← pow_succ',Nat.sub_add_cancel h1]]
    exact mul_le_mul_left (mul_le_mul_right ((pow_le_pow_left (le_add_left le_rfl)
      (i-1)).trans (pow_le_pow_right₀ (le_add_right le_rfl) (Nat.sub_le_sub_right h2 1))) _) _
  refine (mul_le_mul_right (sum_le_sum ha) C).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel]
  unfold A
  ac_rfl

theorem bracket_q (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hg : bracket μ ρ g ≤ 1/32) :
    bracket μ ρ (q μ C m h g) ≤ 2*C*(m+1) * (1+bracket μ ρ h)^m := by
  let A := bracket μ ρ h
  have ha (i : ℕ) (hi : i ∈ range (m+1)) : A^i * 2 ≤ (1+A)^m*2 :=
    mul_le_mul_left ((pow_le_pow_left (le_add_left le_rfl) i).trans
      (pow_le_pow_right₀ (le_add_right le_rfl) (Nat.le_of_lt_succ (mem_range.mp hi)))) _
  refine (bracket_coefficient hm hρ (range (m+1)) hg).trans
    ((mul_le_mul_right (sum_le_sum ha) C).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  unfold A
  ac_rfl


/-- The pₘ bound with the full background norm A. -/
theorem p_norm (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    {f : ℝ → Jet E m} (hf : StronglyMeasurable f) (hs : cut μ ρ L 1 f ≤ 1/32) :
    bracket μ ρ (p μ C m (weight L m f) (weight L 1 f)) ≤
      2*C*m * mass μ 1 ρ L f * (1+mass μ 1 ρ L f)^(m-1) := by
  rw [← cut_top hL hf.aestronglyMeasurable]
  exact bracket_p hm hρ hs

/-- The qₘ bound. No artificial assumption of finiteness at positive
radius is imposed on the perturbation. In particular take ρ = 0 to get
a finite bound from the unweighted hypotheses alone. -/
theorem q_norm (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    {f u : ℝ → Jet E m} (hf : StronglyMeasurable f) (hu : StronglyMeasurable u)
    (hs : cut μ ρ L 1 f + cut μ ρ L 1 u ≤ 1/32) :
    bracket μ ρ (q μ C m (weight L m f + weight L (max 1 (m-1)) u)
        (weight L 1 f + weight L 1 u)) ≤
      2*C*(m+1) * (1 + mass μ 1 ρ L f + cut μ ρ L (max 1 (m-1)) u)^m := by
  have hg : bracket μ ρ (weight L 1 f + weight L 1 u) ≤ 1/32 := by
    rw [TameNorm.bracket_add (weight_measurable hf L 1).aemeasurable
      (weight_measurable hu L 1).aemeasurable]
    exact hs
  refine (bracket_q hm hρ hg).trans_eq ?_
  rw [TameNorm.bracket_add (weight_measurable hf L m).aemeasurable
    (weight_measurable hu L _).aemeasurable, ← cut_top hL hf.aestronglyMeasurable, add_assoc 1]
  rfl

/-- Integrating the two terms of (a) or (b). Z is the top density,
and z is the lower density (or the convolution of two lower densities).
In particular the leading coefficient has no dependence on m. -/
theorem tame_norm (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hg : bracket μ ρ g ≤ 1/32)
    {σ Z D F : ℝ → ℝ≥0∞}
    (hb : ∀ᵐ k ∂μ, F k ≤ C * sandwich μ σ (envelope μ g) Z k + star μ D z k) :
    bracket μ ρ F ≤ 2*C * bracket μ ρ σ * bracket μ ρ Z + bracket μ ρ D * bracket μ ρ z := by
  let H := fun k => C * sandwich μ σ (envelope μ g) Z k
  have hh : Measurable H := measurable_const.fun_mul (Wiener.measurable_sandwich ..)
  have ha : bracket μ ρ F ≤ bracket μ ρ (H + star μ D z) := Wiener.bracket_mono hb ρ
  rw [TameNorm.bracket_add hh.aemeasurable (Wiener.measurable_star ..).aemeasurable] at ha
  exact ha.trans (add_le_add (TameNorm.remainder_norm hm hρ hg (Eventually.of_forall
    fun k => le_rfl)) (Wiener.bracket_star (conv hm) hρ D z))

/-- The coefficient of the first derivative difference must be handled by
the first-order Lipschitz estimate rather than an alleged lower-order
quadratic term. -/
theorem first_order (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hg : bracket μ ρ g ≤ 1/32)
    {u v Z F : ℝ → Jet E 1}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hZ : AEStronglyMeasurable Z μ) (hF : AEStronglyMeasurable F μ)
    (hb : ∀ᵐ k ∂μ, KernelSeries.density L F k ≤ C * sandwich μ
      (KernelSeries.density L u + KernelSeries.density L v)
      (envelope μ g) (KernelSeries.density L Z) k) :
    mass μ 1 ρ L F ≤ 2*C * (mass μ 1 ρ L u + mass μ 1 ρ L v) * mass μ 1 ρ L Z :=
  TameNorm.graph_lip hm hρ hg hu hv hZ hF hb


section Grouping

/-- Exactly the contribution with s marked background factors among r slots.
Outside factors have already been set aside. -/
def slice (μ : Measure ℝ) (S : Finset ℕ) (h g z : ℝ → ℝ≥0∞) (r : ℕ) (k : ℝ) :=
  ∑ s ∈ S, if s ≤ r then 16^(r-s) *
    sandwich μ (starPow μ h s) (starPow μ g (r-s)) z k else 0

theorem star_sum (hm : StripMeasure μ) {F : ℕ → ℝ → ℝ≥0∞} (hF : ∀ i, Measurable (F i))
    (S : Finset ℕ) (z : ℝ → ℝ≥0∞) :
    star μ (fun k => ∑ i ∈ S, F i k) z =ᵐ[μ] fun k => ∑ i ∈ S, star μ (F i) z k := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    apply (withDensity_eq_iff_of_sigmaFinite (Wiener.measurable_star ..).aemeasurable
      measurable_const.aemeasurable).mp
    rw [Wiener.star_spec (conv hm)]
    simp
  | @insert i S hi ih =>
    let G := fun k => ∑ j ∈ S, F j k
    simp only [sum_insert hi]
    refine EventuallyEq.trans (g := fun k => star μ (F i) z k + star μ G z k) ?_
      ((EventuallyEq.refl (ae μ) (star μ (F i) z)).add ih)
    apply (withDensity_eq_iff_of_sigmaFinite (Wiener.measurable_star ..).aemeasurable
      ((Wiener.measurable_star ..).add (Wiener.measurable_star ..)).aemeasurable).mp
    change μ.withDensity (star μ (F i + G) z) = _
    rw [Wiener.star_spec (conv hm),withDensity_add_left (hF i),
      withDensity_add_left (Wiener.measurable_star ..),Wiener.star_spec (conv hm),
      Wiener.star_spec (conv hm), Measure.add_conv]

theorem star_scale (hm : StripMeasure μ) (hg : Measurable g) (z : ℝ → ℝ≥0∞)
    (C : ℝ≥0∞) :
    star μ (fun k => C*g k) z =ᵐ[μ] fun k => C*star μ g z k := by
  apply (withDensity_eq_iff_of_sigmaFinite (Wiener.measurable_star ..).aemeasurable
    (measurable_const.fun_mul (Wiener.measurable_star ..)).aemeasurable).mp
  change μ.withDensity (star μ (C • g) z) = μ.withDensity (C • star μ g z)
  rw [Wiener.star_spec (conv hm),withDensity_smul C hg,withDensity_smul C
    (Wiener.measurable_star ..),Wiener.star_spec (conv hm),Measure.conv_smul_left]

theorem shifted_tsum (s : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' r : ℕ, if s ≤ r then f (r-s) else 0) = ∑' t, f t := by
  let F := fun r : ℕ => if s ≤ r then f (r-s) else 0
  have hsum : Summable (fun r : ℕ => F (r+s)) := CompleteLattice.summable
  have h₀ : ∑ r ∈ range s, F r = 0 :=
    sum_eq_zero fun r hr => ite_eq_right (Nat.not_le.mpr (mem_range.mp hr))
  change ∑' r, F r = _
  rw [← Summable.sum_add_tsum_nat_add' (f := F) (k := s) hsum,h₀,zero_add]
  apply tsum_congr
  intro t
  unfold F
  rw [ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel]

/-- Summing over the number of slots leaves precisely the exponential
Wiener envelope. No inverse horizontal weights occur. -/
theorem slice_sum (hm : StripMeasure μ) (S : Finset ℕ) (h g z : ℝ → ℝ≥0∞) (C : ℝ≥0∞) :
    (fun k => C * ∑' r, slice μ S h g z r k) =ᵐ[μ]
      star μ (coefficient μ C S h g) z := by
  let H := fun s => star μ (starPow μ h s) (envelope μ g)
  have hh (s : ℕ) : Measurable (H s) := Wiener.measurable_star ..
  have hs (s : ℕ) := Wiener.sandwich_series (conv hm) (starPow μ h s)
    z (Wiener.measurable_starPow μ g) (fun t => 16^t)
  filter_upwards [ae_all_iff.mpr hs,star_sum hm hh S z,
    star_scale hm (Finset.measurable_fun_sum S (fun j _ => hh j)) z C] with k hk hk' hk''
  rw [show coefficient μ C S h g = (fun t => C * ∑ j ∈ S, H j t) from rfl,hk'',hk']
  congr 1
  unfold slice
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (shifted_tsum s (fun t => 16^t *
    sandwich μ (starPow μ h s) (starPow μ g t) z k)).trans (hk s)

omit [SigmaFinite μ] in
/-- A single term has normalizing coefficient 16^(r-s). Reserving up to
m powers of 16 suffices to restore the full geometric gain. -/
theorem slice_dom {S : Finset ℕ} {s r : ℕ} (hs : s ∈ S) (hsm : s ≤ m) (hsr : s ≤ r)
    (k : ℝ) : 16^r * sandwich μ (starPow μ h s) (starPow μ g (r-s)) z k ≤
      16^m * slice μ S h g z r k := by
  have hle : 16^(r-s) * sandwich μ (starPow μ h s) (starPow μ g (r-s)) z k ≤
      slice μ S h g z r k := by
    unfold slice
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) hs)
    rw [ite_eq_left hsr]
  refine (le_trans ?_ (mul_le_mul_right hle (16^m)))
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (by omega)) _

end Grouping


section Marked

/-- A binary marking of the slots, with no ordering convention. -/
def partition (S : Finset (Fin n)) (h g : ℝ → ℝ≥0∞) (i : Fin n) :=
  if i ∈ S then h else g

def tail (S : Finset (Fin (n+1))) := (univ : Finset (Fin n)).filter fun i => i.succ ∈ S

@[simp] theorem mem_tail (S : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ tail S ↔ i.succ ∈ S := by simp [tail]

theorem card_tail (S : Finset (Fin (n+1))) :
    S.card = (if 0 ∈ S then 1 else 0) + (tail S).card := by
  calc
    _ = ∑ i : Fin (n+1), if i ∈ S then 1 else 0 := by simp
    _ = _ := by rw [Fin.sum_univ_succ]; simp [tail]

theorem card_tail_le (S : Finset (Fin (n+1))) : (tail S).card ≤ S.card :=
  (Nat.le_add_left _ _).trans_eq (card_tail S).symm

theorem partition_measure (hm : StripMeasure μ) (hh : Measurable h) (hg : Measurable g)
    (S : Finset (Fin n)) :
    μ.withDensity (Push.star μ (partition S h g)) =
      μ.withDensity (starPow μ h S.card) ∗ μ.withDensity (starPow μ g (n-S.card)) := by
  induction n with
  | zero =>
    have ht : S.card = 0 := by simpa using card_le_univ S
    rw [hm.frequency.star_empty,ht,← GraphCoupling.star_constant hm hh,
      ← GraphCoupling.star_constant hm hg,hm.frequency.star_empty,hm.frequency.star_empty,
      Measure.conv_dirac_zero]
  | succ n ih =>
    have hp (i : Fin (n+1)) : Measurable (partition S h g i) := by
      unfold partition
      split <;> assumption
    have he : (fun i : Fin n => partition S h g i.succ) = partition (tail S) h g :=
      funext fun i => by simp [partition]
    have hs : (tail S).card ≤ n := by simpa using card_le_univ (tail S)
    rw [hm.frequency.star_cons hp,he,ih,card_tail]
    by_cases h₀ : 0 ∈ S
    · rw [show partition S h g 0 = h from ite_eq_left h₀,ite_eq_left h₀,
        Nat.add_comm 1, Nat.add_sub_add_right, starPow,Wiener.star_spec (conv hm),
        ← Measure.conv_assoc, Measure.conv_comm (μ.withDensity h)]
    · rw [show partition S h g 0 = g from ite_eq_right h₀,ite_eq_right h₀,zero_add,
        show n+1-(tail S).card = n-(tail S).card+1 by omega,
        starPow,Wiener.star_spec (conv hm),Measure.conv_comm (μ.withDensity g),
        Measure.conv_assoc]

/-- Pull out the direction slot, and collect a set of marked inputs
by their cardinality only. -/
theorem partition_bound (hm : StripMeasure μ) (hz : Measurable z)
    (hh : Measurable h) (hg : Measurable g) (S : Finset (Fin n))
    {f : Fin (n+1) → ℝ → ℝ≥0∞} (h₀ : ∀ t, f 0 t ≤ z t)
    (hr : ∀ i : Fin n, ∀ t, f i.succ t ≤ partition S h g i t) :
    Push.star μ f ≤ᵐ[μ] sandwich μ (starPow μ h S.card) (starPow μ g (n-S.card)) z := by
  let F := Fin.cons (α := fun _ : Fin (n+1) => ℝ → ℝ≥0∞) z (partition S h g)
  have hp (i : Fin (n+1)) : Measurable (F i) := by
    cases i using Fin.cases
    · exact hz
    · simp only [F,Fin.cons_succ,partition]
      split <;> assumption
  have he : Push.star μ F =ᵐ[μ] sandwich μ (starPow μ h S.card) (starPow μ g (n-S.card)) z := by
    apply (withDensity_eq_iff_of_sigmaFinite (GraphCoupling.measurable_push _).aemeasurable
      (Wiener.measurable_sandwich ..).aemeasurable).mp
    rw [hm.frequency.star_cons hp,Wiener.sandwich_spec (conv hm)]
    simp only [F,Fin.cons_succ,Fin.cons_zero]
    rw [partition_measure hm hh hg,Measure.conv_comm]
  refine EventuallyLE.trans (star_mono (g := F) hm.frequency ?_) he.le
  intro i t
  cases i using Fin.cases
  · exact h₀ t
  · simpa only [F,Fin.cons_succ] using hr _ t

end Marked


section T

open GraphSlots GraphInputs GraphCoupling
variable {r : ℕ} {P : Family (Fin (r+2)) E m}

theorem lower_T (hm : StripMeasure μ) (ho : 1 ≤ m)
    (hz : Measurable z) (hh : Measurable h) (hg : Measurable g) (hle : g ≤ h)
    {f : Fin (r+2) → ℝ → ℝ≥0∞} (h₀ : ∀ t, f 0 t ≤ z t)
    (S : Finset (Fin (r+1))) (hs : S.card ≤ m)
    (hb : ∀ i : Fin (r+1), ∀ t, f i.succ t ≤ partition S h g i t) :
    ∀ᵐ k ∂μ, 16^r * Push.star μ f k ≤
      16^m * slice μ (Icc 1 m) h g z (r+1) k := by
  have hm' : ∃ T : Finset (Fin (r+1)), S ⊆ T ∧ T.card ∈ Icc 1 m := by
    by_cases he : S = ∅
    · exact ⟨{0},by simp [he],by simpa using ho⟩
    · exact ⟨S,subset_refl _,mem_Icc.mpr ⟨card_pos.mpr (ne_empty_iff_nonempty.mp he),hs⟩⟩
  obtain ⟨T,hT,ht⟩ := hm'
  have ht' (i : Fin (r+1)) (t) : f i.succ t ≤ partition T h g i t := by
    refine (hb i t).trans ?_
    unfold partition
    split_ifs with hi hi' <;> first | exact le_rfl | exact hle t | exact absurd (hT hi) hi'
  have hc : T.card ≤ r+1 := by simpa using card_le_univ T
  filter_upwards [partition_bound hm hz hh hg T h₀ ht'] with k hk
  exact (mul_le_mul' (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)) hk).trans
    (slice_dom ht (mem_Icc.mp ht).2 hc k)

/-- The direction is always free, so it needs no horizontal moment. -/
structure LinearData (P : Family (Fin (r+2)) E m) (μ : Measure ℝ)
    (x u : ℝ → Jet E m) : Prop where
  direction : P.A 0 = u
  background : ∀ j, j ≠ 0 → P.A j = x
  weighted : IsGraph μ 1 0 P.lambda x
  plain : IsGraph μ 0 0 P.lambda u

variable {a : Index (Fin (r+2))} {s : Finset (Fin (r+2))} {x u : ℝ → Jet E m}

omit [SigmaFinite μ] in
theorem LinearData.meas_x (H : LinearData P μ x u) : StronglyMeasurable x :=
  H.background 1 (by simp) ▸ P.measurable 1

omit [SigmaFinite μ] in
theorem LinearData.meas_u (H : LinearData P μ x u) : StronglyMeasurable u :=
  H.direction ▸ P.measurable 0

omit [SigmaFinite μ] in
theorem LinearData.fits (H : LinearData P μ x u) (hs : Selected m a (some 0) s) :
    Fits P μ a s := by
  refine ⟨hs.1,hs.positive P.order,fun j _ => ?_,fun j hj => ?_⟩
  · by_cases h : j = 0
    · rw [h,H.direction]
      exact ((graph_component H.plain _).integrable le_rfl).norm
    · rw [H.background _ h]
      exact ((graph_component H.weighted _).integrable le_rfl).norm
  · have hj' : j ≠ 0 := fun he => hs.free j hj (by rw [he])
    rw [H.background j hj']
    exact weighted_component H.weighted le_rfl P.scale _

omit [SigmaFinite μ] in
theorem LinearData.domain (H : LinearData P μ x u) (ha : (∑ j, a j) ≤ m) :
    P.Domain μ a := by
  obtain ⟨s,hs⟩ := exists_selected P.card (mem_through.mpr ha) (some 0)
  exact (fits_iff P).mpr ⟨s,H.fits hs⟩

/-- Unweighted kth coefficient, and sum of all coefficients through k. -/
def single (j : ℕ) (u : ℝ → Jet E m) (k : ℝ) := ‖component E m j (u k)‖ₑ

def plain (j : ℕ) (u : ℝ → Jet E m) (k : ℝ) := ∑ t ∈ range (j+1), single t u k

theorem measurable_single (hu : StronglyMeasurable u) (j : ℕ) : Measurable (single j u) :=
  ((component E m j).continuous.comp_stronglyMeasurable hu).eNorm

theorem measurable_plain (hu : StronglyMeasurable u) (j : ℕ) : Measurable (plain j u) :=
  Finset.measurable_fun_sum _ (fun t _ => measurable_single hu t)

omit [SigmaFinite μ] in
theorem free_zero (H : LinearData P μ x u) (hs : Selected m a (some 0) s) (k : ℝ) :
    ENNReal.ofReal (factor P.A P.lambda a none s 0 k) = single (a (some 0)) u k := by
  rw [factor_free P.A P.lambda a (fun h => hs.free 0 h rfl) (by simp),value,H.direction,
    ofReal_norm]
  rfl

omit [SigmaFinite μ] in
theorem paid (H : LinearData P μ x u) (hs : Selected m a (some 0) s) (j : Fin (r+2))
    (hj : j ≠ 0) (d : ℕ) (hd : need a s j ≤ d) (k : ℝ) :
    ENNReal.ofReal (factor P.A P.lambda a none s j k) ≤ weight P.lambda d x k := by
  have he : factor P.A P.lambda a none s j k = factor P.A P.lambda a (some 0) s j k := by
    simp only [factor,Multilinear.weight,KernelFubini.size,KernelFubini.slope,
      KernelFubini.amplitude,input_other P.A P.lambda (by simp [hj.symm] : some 0 ≠ some j),
      input_other P.A P.lambda (by simp : none ≠ some j)]
  rw [he,← H.background j hj]
  exact ENNReal.ofReal_le_ofReal (factor_bound P.A P.lambda P.scale hs hd k)


/-- The leading term leaves both vertical factors unweighted. -/
theorem leading (hm : StripMeasure μ) (H : LinearData P μ x u)
    (ha : a ∈ through (Fin (r+2)) m) (ha₀ : a (some 0) = m)
    (hs : Selected m a (some 0) s) :
    raw μ P.A P.lambda a none s ≤ᵐ[μ]
      sandwich μ (single 0 x) (starPow μ (weight P.lambda 1 x) r) (single m u) := by
  have he := (single_case ha ha₀).1
  obtain ⟨i,hi,hsi,_⟩ := hs.2
  refine sandwich_bound hm (measurable_single H.meas_u _) (measurable_single H.meas_x _)
    (weight_measurable H.meas_x ..) hi ?_ ?_ ?_
  · intro t
    rw [free_zero H hs,ha₀]
  · intro t
    have hi' : i ∉ s := by simp [hsi]
    have hz : a (some i) = 0 := by simp [he,topIndex,hi]
    rw [factor_free P.A P.lambda a hi' (by simp),value,H.background i hi,hz,ofReal_norm]
    exact le_rfl
  · intro j hj _ t
    apply paid H hs j hj 1 _ t
    simpa only [highOrder,hj,↓reduceIte] using (hs.top P.order ha ha₀).2.2.2 j

/-- For all other Leibniz terms use the free slot corresponding to the
direction and the most differentiated background. -/
theorem lower (hm : StripMeasure μ) (H : LinearData P μ x u)
    (ha : a ∈ through (Fin (r+2)) m) (ha₀ : a (some 0) ≠ m)
    (hs : Selected m a (some 0) s) :
    ∀ᵐ k ∂μ, 16^r * raw μ P.A P.lambda a none s k ≤
      16^m * slice μ (Icc 1 m) (weight P.lambda m x) (weight P.lambda 1 x)
        (plain (m-1) u) (r+1) k := by
  have hd := mem_through.mp ha
  refine lower_T hm P.order (measurable_plain H.meas_u _)
    (weight_measurable H.meas_x ..) (weight_measurable H.meas_x ..)
    (weight_mono P.scale P.order x) ?_ (tail (slots a))
    ((card_tail_le _).trans ((slots_card a).trans hd)) ?_
  · intro t
    rw [free_zero H hs]
    have := (ModeLeibniz.degree_le a (some 0)).trans hd
    exact single_le_sum (f := fun j => single j u t) (fun _ _ => zero_le)
      (mem_range.mpr (by omega))
  · intro i t
    have hc := (ModeLeibniz.degree_le a (some i.succ)).trans hd
    simp only [partition,mem_tail,mem_slots]
    split_ifs with hi
    · apply paid H hs _ i.succ_ne_zero _ _ t
      unfold need
      split_ifs with hj
      · exact hs.positive P.order _ hj
      · exact hc
    · apply paid H hs _ i.succ_ne_zero _ _ t
      unfold need
      split <;> omega

/-- A polynomial loss for the lower-order coefficient leaves a uniform
geometric gain. -/
def poly (d : ℕ) : ℝ≥0∞ := (Wiener.coefficient_bound d).choose

theorem poly_lt (d : ℕ) : poly d < ⊤ := (Wiener.coefficient_bound d).choose_spec.1

theorem poly_le (d r : ℕ) :
    ((r:ℝ≥0∞)+2)^d * 8^(r+2) ≤ poly d * 16^r :=
  (Wiener.coefficient_bound d).choose_spec.2 r

def cost (α c : ℝ) (w : ℝ → ℂ) (m : ℕ) :=
  lowerConstant (base α c (profileSize w)) m * 2^m * poly (m+1) * 16^m

theorem cost_ne_top (α c : ℝ) (w : ℝ → ℂ) (m : ℕ) : cost α c w m ≠ ⊤ := by
  have hb := GraphTame.lower_finite α c (profileSize w) m
  have hp := (poly_lt (m+1)).ne
  unfold cost
  finiteness

theorem cost_le (α c : ℝ) (w : ℝ → ℂ) (m r : ℕ) {R F : ℝ≥0∞}
    (hf : 16^r * F ≤ 16^m * R) :
    ((r:ℝ≥0∞)+2) * ((↑((r+2+1)^m : ℕ) : ℝ≥0∞) *
      (lowerConstant (base α c (profileSize w)) m * 8^(r+2) * F)) ≤ cost α c w m * R := by
  have hn : (r:ℝ≥0∞)+2+1 ≤ 2*((r:ℝ≥0∞)+2) := by
    rw [two_mul]
    exact add_le_add_right (by exact le_add_left (by norm_num)) _
  let D := lowerConstant (base α c (profileSize w)) m
  push_cast
  calc
    _ ≤ ((r:ℝ≥0∞)+2) * ((2*((r:ℝ≥0∞)+2))^m * (D*8^(r+2)*F)) :=
      mul_le_mul_right (mul_le_mul_left (pow_le_pow_left hn _) _) _
    _ = D * 2^m * (((r:ℝ≥0∞)+2)^(m+1) * 8^(r+2)) * F := by rw [mul_pow]; ring
    _ ≤ D * 2^m * (poly (m+1) * 16^r) * F :=
      mul_le_mul_left (mul_le_mul_right (poly_le (m+1) r) _) _
    _ = D * 2^m * poly (m+1) * (16^r * F) := by ac_rfl
    _ ≤ D * 2^m * poly (m+1) * (16^m * R) := mul_le_mul_right hf _
    _ = _ := by unfold cost D; ac_rfl

theorem one_term (hm : StripMeasure μ) (H : LinearData P μ x u)
    (ha : a ∈ degree (Fin (r+2)) m) {D : ℝ → C(E,ℂ)} (hD : Density P μ a D) :
    ∀ᵐ k ∂μ, (multiplicity a : ℝ≥0∞) * ‖D k‖ₑ ≤
      (if a = topIndex m 0 then GraphTame.constant P (profileSize P.q) 0 *
        sandwich μ (single 0 x) (starPow μ (weight P.lambda 1 x) r) (single m u) k else 0) +
      (multiplicity a : ℝ≥0∞) * (lowerConstant (GraphTame.constant P (profileSize P.q)) m *
        ((16^m * slice μ (Icc 1 m) (weight P.lambda m x) (weight P.lambda 1 x)
          (plain (m-1) u) (r+1) k) / 16^r)) := by
  have hd := (mem_degree.mp ha).le
  have ht := mem_through.mpr hd
  obtain ⟨s,hs⟩ := exists_selected P.card ht (some 0)
  have hb := all_bounds P hm hd hD (H.fits hs)
    (GraphTame.profile_bound P _ ((ModeLeibniz.degree_le a none).trans hd))
  have hq : ∀ᵐ k ∂μ, ‖D k‖ₑ ≤ GraphTame.constant P (profileSize P.q) (a none) *
      raw μ P.A P.lambda a none s k := by
    simpa only [ofReal_norm] using! hb.sup
  by_cases he : a (some 0) = m
  · obtain ⟨he',h0,h1⟩ := single_case ht he
    filter_upwards [hq,leading hm H ht he hs] with k hk hl
    rw [h0] at hk
    rw [ite_eq_left he',h1,Nat.cast_one,one_mul]
    exact le_add_right (hk.trans (mul_le_mul_right hl _))
  · filter_upwards [hq,lower hm H ht he hs] with k hk hl
    refine le_add_left (mul_le_mul_right (hk.trans (mul_le_mul' (lowerConstant_le ht _) ?_)) _)
    apply (ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness))).mpr
    rwa [mul_comm]



/-- Part (a), the actual r+2-linear term. The derivative of order m
is the Fourier inversion of the density constructed here. -/
theorem linear_vertical (hm : StripMeasure μ) (H : LinearData P μ x u) :
    ∃ F : ℝ → C(E,ℂ), Integrable F μ ∧
      (∀ t (y : E), synth μ F t y = iteratedDerivWithin m (P.form μ 0 t) E y) ∧
      ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2) * ‖F k‖ₑ ≤
        base P.α P.c (profileSize P.q) 0 * ((r:ℝ≥0∞)+2)^1 * 8^(r+2) *
          sandwich μ (single 0 x) (starPow μ (weight P.lambda 1 x) r) (single m u) k +
        cost P.α P.c P.q m *
          slice μ (Icc 1 m) (weight P.lambda m x) (weight P.lambda 1 x) (plain (m-1) u) (r+1) k := by
  choose! D hd using fun a (ha : a ∈ degree (Fin (r+2)) m) =>
    density_exists P hm (mem_degree.mp ha).le (H.domain (mem_degree.mp ha).le)
  have hi := fun a ha => (hd a ha).integrable
  refine ⟨vertical m D,integrable_lc _ _ _ hi,?_,?_⟩
  · intro t y
    have he := vertical_exchange P le_rfl (P.coefficientJet_integrable t (H.domain (by simp))
      (fun _ ha => H.domain ha.le)) (fun _ ha => P.term_integrable t ha.le (H.domain ha.le))
    unfold degree at hi
    rw [vertical,synth_lc _ _ _ hi,sum_apply,he.2 y y.property]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_apply,smul_eq_mul,(hd a ha).inverse]
  · filter_upwards [(eventually_all_finset (degree (Fin (r+2)) m)).mpr
      (fun a ha => one_term hm H ha (hd a ha))] with k hk
    refine (mul_le_mul_right ((GraphTame.term_vertical D m k).trans (sum_le_sum hk)) _).trans ?_
    rw [sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum,degree_mass,Fintype.card_fin,
      GraphTame.constant_eq,GraphTame.lower_eq,mul_add]
    apply add_le_add
    · refine (mul_le_mul_right (sum_pin ..) _).trans_eq ?_
      rw [pow_one]
      ac_rfl
    refine cost_le _ _ _ _ _ ?_
    rw [mul_comm,ENNReal.div_mul_cancel (by positivity) (by finiteness)]

end T



section Summation

variable {σ Z : ℝ → ℝ≥0∞} {A B : ℝ≥0∞} {S : Finset ℕ} {a b : ℕ}

/-- Summation common to the two estimates, with the shift b = 1
for the linearization and b = 0 for the nonlinear remainder.
The highest-order coefficient A poly(a) remains independent of m. -/
theorem series_bound (hm : StripMeasure μ) {F : ℕ → ℝ → ℝ≥0∞}
    (H : ∀ r : ℕ, ∀ᵐ k ∂μ, F r k ≤
      A * ((r:ℝ≥0∞)+2)^a * 8^(r+2) * sandwich μ σ (starPow μ g r) Z k +
      B * slice μ S h g z (r+b) k) :
    ∀ᵐ k ∂μ, ∑' r, F r k ≤
      A * poly a * sandwich μ σ (envelope μ g) Z k +
      star μ (coefficient μ B S h g) z k := by
  filter_upwards [ae_all_iff.mpr H, slice_sum hm S h g z B,
    Wiener.sandwich_series (conv hm) σ Z (Wiener.measurable_starPow μ g)
      (fun r => 16^r)] with k hk hslice henv
  change _ = sandwich μ σ (envelope μ g) Z k at henv
  refine (tsum_le_tsum (hk)).trans ?_
  rw [tsum_add,← hslice,← henv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine add_le_add (tsum_le_tsum fun r => ?_) ?_
  · rw [← mul_assoc (A*poly a)]
    apply mul_le_mul_left
    rw [mul_assoc A,mul_assoc A]
    exact mul_le_mul_right (poly_le a r) _
  · exact tsum_comp_le_tsum_of_injective (f := fun r => r+b)
      (fun _ _ h => Nat.add_right_cancel h) (fun r => B * slice μ S h g z r k)

/-- In particular the pointwise series norm is bounded even if the
individual coefficients are only defined almost everywhere. -/
theorem norm_series {X : Type*} [NormedAddCommGroup X] {F : ℕ → ℝ → X}
    (k : ℝ) : ‖∑' r, F r k‖ₑ ≤ ∑' r, ‖F r k‖ₑ := by
  exact eNorm_tsum_le_tsum_eNorm

end Summation



section Absolute

variable {σ Z D : ℝ → ℝ≥0∞} {A B : ℝ≥0∞} {S : Finset ℕ} {a b : ℕ}

theorem finite_majorant (hm : StripMeasure μ)
    (hg : bracket μ 0 g ≤ 1/32) (hσ : bracket μ 0 σ ≠ ⊤) (hZ : bracket μ 0 Z ≠ ⊤)
    (hd : bracket μ 0 D ≠ ⊤) (hz : bracket μ 0 z ≠ ⊤) (ha : A ≠ ⊤) :
    bracket μ 0 (fun k => A * sandwich μ σ (envelope μ g) Z k +
      star μ D z k) < ⊤ :=
  (tame_norm hm le_rfl hg (σ := σ) (Z := Z) (C := A) (D := D) (z := z)
    (Eventually.of_forall fun _ => le_rfl)).trans_lt (by finiteness)

theorem series_absolute (hm : StripMeasure μ)
    (hg : bracket μ 0 g ≤ 1/32) (hσ : bracket μ 0 σ ≠ ⊤) (hZ : bracket μ 0 Z ≠ ⊤)
    (hd : bracket μ 0 D ≠ ⊤) (hz : bracket μ 0 z ≠ ⊤) (ha : A ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] {F : ℕ → ℝ → X}
    (hF : ∀ r, AEStronglyMeasurable (F r) μ)
    (hb : ∀ᵐ k ∂μ, ∑' r, ‖F r k‖ₑ ≤
      A * sandwich μ σ (envelope μ g) Z k + star μ D z k) :
    Wiener.Absolute μ (Wiener.analytic 0) F := by
  refine Wiener.absolute_of_bound hF (Wiener.measurable_analytic _) ?_ hb
  rw [← Wiener.bracket_eq ((measurable_const.fun_mul
    (Wiener.measurable_sandwich ..)).fun_add (Wiener.measurable_star ..))]
  exact finite_majorant hm hg hσ hZ hd hz ha

theorem graph_absolute (hm : StripMeasure μ)
    (hg : bracket μ 0 g ≤ 1/32) (hσ : bracket μ 0 σ ≠ ⊤) (hZ : bracket μ 0 Z ≠ ⊤)
    (hd : bracket μ 0 D ≠ ⊤) (hz : bracket μ 0 z ≠ ⊤) (ha : A ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] {F : ℕ → ℝ → X}
    (hF : ∀ r, AEStronglyMeasurable (F r) μ)
    (hb : ∀ᵐ k ∂μ, ∑' r, KernelSeries.density L (F r) k ≤
      A * sandwich μ σ (envelope μ g) Z k + star μ D z k) :
    Wiener.Absolute μ (Wiener.joint 1 0 L) F := by
  refine ⟨hF,?_⟩
  have he : (∑' r, mass μ 1 0 L (F r)) = bracket μ 0
      (fun k => ∑' r, KernelSeries.density L (F r) k) := by
    have hh (r : ℕ) : AEMeasurable (KernelSeries.density L (F r)) μ :=
      (hF r).eNorm.fun_mul (measurable_const.add (Wiener.measurable_horizontal L)).aemeasurable
    rw [TameNorm.bracket_ae (AEMeasurable.tsum hh)]
    simp_rw [← KernelSeries.bracket_density (hF _),TameNorm.bracket_ae (hh _),
      ← ENNReal.tsum_mul_right]
    rw [lintegral_tsum (fun r => (hh r).fun_mul (Wiener.measurable_analytic _).aemeasurable)]
  exact he.trans_lt ((Wiener.bracket_mono hb 0).trans_lt (finite_majorant hm hg hσ hZ hd hz ha))

omit [SigmaFinite μ] in
theorem single_finite {u : ℝ → Jet E m} (hu : StronglyMeasurable u) (hi : Integrable u μ)
    (j : ℕ) : bracket μ 0 (single j u) ≠ ⊤ := by
  rw [Wiener.bracket_eq (measurable_single hu j)]
  simp only [Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  exact (hasFiniteIntegral_iff_eNorm.mp ((component E m j).integrable_comp hi).2).ne

omit [SigmaFinite μ] in
theorem plain_finite {u : ℝ → Jet E m} (hu : StronglyMeasurable u) (hi : Integrable u μ)
    (j : ℕ) : bracket μ 0 (plain j u) ≠ ⊤ := by
  unfold plain
  rw [TameNorm.bracket_sum (range (j+1)) (measurable_single hu)]
  exact ENNReal.sum_ne_top.mpr fun i _ => single_finite hu hi i

omit [SigmaFinite μ] in
theorem cut_finite (hL : 0 ≤ L) {u : ℝ → Jet E m} (hu : IsGraph μ 1 ρ L u)
    {j : ℕ} (hj : j ≤ m) : bracket μ ρ (weight L j u) ≠ ⊤ := by
  have h := cut_mono (μ := μ) (ρ := ρ) hL hj u
  rw [cut_top hL hu.measurable] at h
  exact (h.trans_lt hu.finite).ne

end Absolute

section Linear

/-- A common kernel of all arities, with the regularity used at order m. -/
structure Profile (E : Set ℝ) (m : ℕ) where
  α : ℝ
  c : ℝ
  ε : ℝ
  L : ℝ
  χ : ℝ → ℝ
  w : ℝ → ℂ
  positive : 0 < α
  upper : α < 1
  scale : 0 ≤ L
  small : 0 < ε
  bound : ε ≤ 1/10
  shape : E = ModeLeibniz.profile ε
  nonneg : 0 ≤ c
  order : 1 ≤ m
  cutoff : Measurable χ
  cutoff_bound : ∀ r, |χ r| ≤ 1
  regular : ContDiff ℝ m w
  support : ∀ t ∉ E, w t = 0

variable (P : Profile E m) {x u : ℝ → Jet E m}

def Profile.family {r : ℕ} {A : Fin (r+2) → ℝ → Jet E m}
    (hA : ∀ i, StronglyMeasurable (A i)) : Family (Fin (r+2)) E m :=
  ⟨P.α,P.c,P.ε,P.L,P.χ,P.w,A,P.positive,P.upper,P.scale,P.small,P.bound,P.shape,
    P.nonneg,by simp,P.order,P.cutoff,P.cutoff_bound,P.regular,P.support,hA⟩

def Profile.linear (hx : StronglyMeasurable x) (hu : StronglyMeasurable u) (r : ℕ) :=
  P.family (r := r) (A := fun i => if i = 0 then u else x)
    (fun i => by split <;> assumption)

def Profile.leading (a : ℕ) := base P.α P.c (profileSize P.w) 0 * poly a

omit [CompactSpace E] in
theorem Profile.leading_finite (a : ℕ) : P.leading a ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (poly_lt a).ne

def Profile.lower := cost P.α P.c P.w m

omit [CompactSpace E] in
theorem Profile.lower_finite : P.lower ≠ ⊤ := cost_ne_top P.α P.c P.w m

/-- Multiplicity r+2 in the linearization. -/
def scaled {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : ℕ → ℝ → X)
    (r : ℕ) (k : ℝ) := ((r:ℝ)+2) • F r k

theorem scaled_eNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℕ → ℝ → X) (r : ℕ) (k : ℝ) :
    ‖scaled F r k‖ₑ = ((r:ℝ≥0∞)+2) * ‖F r k‖ₑ := by
  rw [scaled,eNorm_smul,← ofReal_norm ((r:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

theorem Profile.finite_p (hm : StripMeasure μ) (hx : StronglyMeasurable x)
    (hX : IsGraph μ 1 0 P.L x) (hs : cut μ 0 P.L 1 x ≤ 1/32) (hc : C ≠ ⊤) :
    bracket μ 0 (p μ C m (weight P.L m x) (weight P.L 1 x)) ≠ ⊤ := by
  have h := hX.finite
  exact ((p_norm (C := C) hm le_rfl P.scale hx hs).trans_lt (by finiteness)).ne

/-- The first inequality in 3.13(a), including m = 1. There is no
assumption of a horizontal moment on the direction. Each inverse Fourier
transform is the actual mth derivative of the corresponding integral. -/
theorem nl_N3a (hm : StripMeasure μ) (hx : StronglyMeasurable x)
    (hu : StronglyMeasurable u) (hX : IsGraph μ 1 0 P.L x) (hU : IsGraph μ 0 0 P.L u)
    (hs : cut μ 0 P.L 1 x ≤ 1/32) :
    ∃ F : ℕ → ℝ → C(E,ℂ), Wiener.Absolute μ (Wiener.analytic 0) (scaled F) ∧
      (∀ r t (y : E), synth μ (F r) t y =
        iteratedDerivWithin m ((P.linear hx hu r).form μ 0 t) E y) ∧
      ∀ᵐ k ∂μ, ‖∑' r, scaled F r k‖ₑ ≤
        P.leading 1 * sandwich μ (single 0 x) (envelope μ (weight P.L 1 x)) (single m u) k +
        star μ (p μ P.lower m (weight P.L m x) (weight P.L 1 x)) (plain (m-1) u) k := by
  have h (r : ℕ) : LinearData (P.linear hx hu r) μ x u :=
    ⟨by simp [Profile.linear,Profile.family],fun i hi => by simp [Profile.linear,Profile.family,hi],hX,hU⟩
  choose F hF hi hb using fun r => linear_vertical hm (h r)
  have H := series_bound (F := fun r k => ‖scaled F r k‖ₑ) (a := 1) (b := 1)
    (A := base P.α P.c (profileSize P.w) 0) (B := P.lower) (S := Icc 1 m)
    (σ := single 0 x) (Z := single m u) (h := weight P.L m x) (g := weight P.L 1 x)
    (z := plain (m-1) u) hm (fun r => by simp only [scaled_eNorm]; exact hb r)
  refine ⟨F,?_,hi,H.mono (fun _ hk => eNorm_tsum_le_tsum_eNorm.trans hk)⟩
  exact series_absolute hm hs (single_finite hx (hX.integrable le_rfl) 0)
    (single_finite hu (hU.integrable le_rfl) m) (P.finite_p hm hx hX hs P.lower_finite)
    (plain_finite hu (hU.integrable le_rfl) _) (P.leading_finite 1)
    (fun r => ((hF r).smul ((r:ℝ)+2)).aestronglyMeasurable) H

end Linear



section Aggregate

/-- The lower-order coefficient after summation is allowed to depend on m.
The power 5 pays for two distinguished positions, the quadratic cost of
the high graph estimate, and the sum over the highest input position. -/
def lowerCost (A B : ℝ≥0∞) (m : ℕ) :=
  (A+B*(m+1)) * poly (m+5) * 16^m

def offset (m r : ℕ) (R : ℝ≥0∞) : ℝ≥0∞ := (16^m * R) / 16^r

theorem offset_iff {r : ℕ} {F R : ℝ≥0∞} :
    F ≤ offset m r R ↔ 16^r * F ≤ 16^m * R := by
  rw [offset,ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)),mul_comm]

theorem lowerCost_ne_top {A B : ℝ≥0∞} (ha : A ≠ ⊤) (hb : B ≠ ⊤) (m : ℕ) :
    lowerCost A B m ≠ ⊤ := by
  have h := (poly_lt (m+5)).ne
  unfold lowerCost
  finiteness

theorem pay_lower {r : ℕ} (A B T R : ℝ≥0∞) (m : ℕ) :
    ((r:ℝ≥0∞)+2)^2 * (A * ((r:ℝ≥0∞)+2)^2 * 8^(r+2) *
      (((r:ℝ≥0∞)+2) * (T + offset m r R)) +
      B * ((r:ℝ≥0∞)+2) * 8^(r+2) * (((m:ℝ≥0∞)+1) * ((r:ℝ≥0∞)+2)^m * offset m r R)) ≤
    A * ((r:ℝ≥0∞)+2)^5 * 8^(r+2) * T + lowerCost A B m * R := by
  let N := (r:ℝ≥0∞)+2
  have hn : 1 ≤ N := le_add_left (by norm_num)
  have h₁ : N^5 ≤ N^(m+5) := pow_le_pow_right₀ hn (by omega)
  have h₂ : N^(m+3) ≤ N^(m+5) := pow_le_pow_right₀ hn (by omega)
  calc
    _ = A*N^5*8^(r+2)*T + (A*N^5 + B*(m+1)*N^(m+3))*8^(r+2) * offset m r R := by
      unfold N
      ring
    _ ≤ A*N^5*8^(r+2)*T + (A*N^(m+5) + B*(m+1)*N^(m+5))*8^(r+2) * offset m r R :=
      add_le_add_right (mul_le_mul_left (mul_le_mul_left (add_le_add
        (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)) _) _) _
    _ = A*N^5*8^(r+2)*T + (A+B*(m+1)) * (N^(m+5)*8^(r+2)) * offset m r R := by ring
    _ ≤ A*N^5*8^(r+2)*T + (A+B*(m+1)) * (poly (m+5)*16^r) * offset m r R :=
      add_le_add_right (mul_le_mul_left (mul_le_mul_right (poly_le _ _) _) _) _
    _ = _ := by
      rw [← mul_assoc (A+_),mul_assoc _ (16^r),offset,mul_comm (16^r),
        ENNReal.div_mul_cancel (by positivity) (by finiteness)]
      unfold lowerCost N
      rw [mul_assoc _ (16^m)]

theorem aggregate {r : ℕ} {A B T R F : ℝ≥0∞} {H : Fin (r+2) → ℝ≥0∞}
    {D : Finset (Fin (r+2)) → ℝ≥0∞}
    (hf : F ≤ A * ((r:ℝ≥0∞)+2)^2 * 8^(r+2) * (∑ i, H i) +
      B * ((r:ℝ≥0∞)+2) * 8^(r+2) * (∑ S ∈ supports (Fin (r+2)) m, D S))
    (ht : ∀ i, H i ≤ T + offset m r R)
    (hl : ∀ S ∈ supports (Fin (r+2)) m, D S ≤ offset m r R) :
    ((r:ℝ≥0∞)+2)^2 * F ≤ A*((r:ℝ≥0∞)+2)^5 * 8^(r+2) * T + lowerCost A B m * R := by
  have h₁ : ∑ i, H i ≤ ((r:ℝ≥0∞)+2) * (T+offset m r R) := by
    refine (sum_le_sum fun i _ => ht i).trans_eq ?_
    simp [nsmul_eq_mul,mul_add]
  have h₂ : ∑ S ∈ supports (Fin (r+2)) m, D S ≤
      ((m:ℝ≥0∞)+1) * ((r:ℝ≥0∞)+2)^m * offset m r R := by
    refine (sum_le_sum hl).trans ?_
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_left
    exact_mod_cast WaveMarked.count (i := r+2) (by omega) m
  exact (mul_le_mul_right (hf.trans (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)))
    _).trans (pay_lower ..)

def Profile.top (P : Profile E m) := 4 * base P.α P.c (profileSize P.w) 0
def Profile.low (P : Profile E m) :=
  2 * ((m:ℝ≥0∞)+1)^(m+1) * lowerConstant (base P.α P.c (profileSize P.w)) m
def Profile.rest (P : Profile E m) := lowerCost P.top P.low m

omit [CompactSpace E] in
theorem Profile.top_ne_top (P : Profile E m) : P.top ≠ ⊤ :=
  ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top

omit [CompactSpace E] in
theorem Profile.low_ne_top (P : Profile E m) : P.low ≠ ⊤ :=
  ENNReal.mul_ne_top (by finiteness) (GraphTame.lower_finite _ _ _ _)

omit [CompactSpace E] in
theorem Profile.rest_ne_top (P : Profile E m) : P.rest ≠ ⊤ :=
  lowerCost_ne_top P.top_ne_top P.low_ne_top m

end Aggregate


section Horizontal

variable (P : Profile E m) {r : ℕ} {x u : ℝ → Jet E m} {A : Fin (r+2) → ℝ → Jet E m}
    {T R : ℝ → ℝ≥0∞}

theorem graph (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hA : ∀ i, StronglyMeasurable (A i)) (hi : ∀ i, IsGraph μ 1 0 P.L (A i))
    (ht : ∀ i, ∀ᵐ k ∂μ, ModeCount.product μ A P.L (highOrder m i) k ≤
      T k + offset m r (R k))
    (hl : ∀ S ∈ supports (Fin (r+2)) m, ∀ᵐ k ∂μ,
      ModeCount.product μ A P.L (lowOrder m S) k ≤ offset m r (R k)) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = (P.family hA).form μ 0 t y) ∧
      ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2)^2 * KernelSeries.density P.L G k ≤
        P.top*((r:ℝ≥0∞)+2)^5 * 8^(r+2) * T k + P.rest * R k := by
  obtain ⟨G,hG,_,hinv,hb⟩ := GraphTame.exists_tame_c (P.family hA) hm le_rfl ho hi
  refine ⟨G,hG,hinv,?_⟩
  filter_upwards [hb,ae_all_iff.mpr ht,(eventually_all_finset _).mpr hl] with k hk ht' hl'
  refine aggregate ?_ ht' hl'
  refine hk.trans_eq ?_
  simp only [Profile.family,Profile.top,Profile.low]
  push_cast
  ring

/-- A lower-order product of (nl:tame)(c) with one perturbation. -/
theorem linear_product (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u) {d : Fin (r+2) → ℕ}
    (hd : d 0 ≤ m-1) {S : Finset (Fin (r+2))} (hs : S.card ≤ m)
    (hb : ∀ j, j ≠ 0 → d j ≤ if j ∈ S then m else 1) :
    ∀ᵐ k ∂μ, ModeCount.product μ (P.linear hx hu r).A P.L d k ≤
      offset m r (slice μ (Icc 1 m) (weight P.L m x) (weight P.L 1 x)
        (weight P.L (m-1) u) (r+1) k) := by
  have h₀ : (P.linear hx hu r).A 0 = u := by simp [Profile.linear,Profile.family]
  have h₁ (i : Fin (r+1)) : (P.linear hx hu r).A i.succ = x := by
    simp [Profile.linear,Profile.family]
  let f := fun i => weight P.L (d i) ((P.linear hx hu r).A i)
  have h₀' (t : ℝ) : f 0 t ≤ weight P.L (m-1) u t := by
    unfold f
    rw [h₀]
    exact weight_mono P.scale hd u _
  have h₁' (i : Fin (r+1)) (t : ℝ) :
      f i.succ t ≤ partition (tail S) (weight P.L m x) (weight P.L 1 x) i t := by
    unfold f
    rw [h₁]
    have h := hb i.succ i.succ_ne_zero
    simp only [partition,mem_tail]
    split_ifs with hi
    · rw [ite_eq_left hi] at h
      exact weight_mono P.scale h x _
    · rw [ite_eq_right hi] at h
      exact weight_mono P.scale h x _
  filter_upwards [lower_T hm (by omega : 1 ≤ m) (weight_measurable hu ..)
    (weight_measurable hx ..) (weight_measurable hx ..) (weight_mono P.scale P.order x)
    h₀' (tail S) ((card_tail_le _).trans hs) h₁'] with k hk
  exact offset_iff.mpr hk

theorem linear_top (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u) (i : Fin (r+2)) :
    ∀ᵐ k ∂μ, ModeCount.product μ (P.linear hx hu r).A P.L (highOrder m i) k ≤
      sandwich μ (weight P.L 1 x) (starPow μ (weight P.L 1 x) r) (weight P.L m u) k +
      offset m r (slice μ (Icc 1 m) (weight P.L m x) (weight P.L 1 x)
        (weight P.L (m-1) u) (r+1) k) := by
  by_cases hi : i = 0
  · subst i
    let f := fun j => weight P.L (highOrder m 0 j) ((P.linear hx hu r).A j)
    have hz (t) : f 0 t ≤ weight P.L m u t := by
      simp [f,highOrder,Profile.linear,Profile.family]
    have h₁ (j : Fin (r+2)) (hj : j ≠ 0) (t) : f j t ≤ weight P.L 1 x t := by
      simp [f,highOrder,hj,Profile.linear,Profile.family]
    filter_upwards [GraphCoupling.sandwich_bound hm (weight_measurable hu ..)
      (weight_measurable hx ..) (weight_measurable hx ..) (by simp : (1:Fin (r+2)) ≠ 0)
      hz (h₁ 1 (by simp)) (fun j hj _ => h₁ j hj)] with k hk
    exact le_add_right hk
  · have h₀ : highOrder m i 0 ≤ m-1 := by simp [highOrder,Ne.symm hi]; omega
    have h₁ (j : Fin (r+2)) (_ : j ≠ 0) : highOrder m i j ≤ if j ∈ ({i} : Finset _) then m else 1 := by
      simp [highOrder]
    filter_upwards [linear_product P hm ho hx hu h₀ (by simp;omega) h₁] with k hk
    exact le_add_left hk

theorem linear_graph (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u)
    (hX : IsGraph μ 1 0 P.L x) (hU : IsGraph μ 1 0 P.L u) (r : ℕ) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = (P.linear hx hu r).form μ 0 t y) ∧
      ∀ᵐ k ∂μ, ((r:ℝ≥0∞)+2) * KernelSeries.density P.L G k ≤
        P.top*((r:ℝ≥0∞)+2)^5 * 8^(r+2) *
          sandwich μ (weight P.L 1 x) (starPow μ (weight P.L 1 x) r) (weight P.L m u) k +
        P.rest * slice μ (Icc 1 m) (weight P.L m x) (weight P.L 1 x)
          (weight P.L (m-1) u) (r+1) k := by
  have hi (j) : IsGraph μ 1 0 P.L ((P.linear hx hu r).A j) := by
    simp only [Profile.linear,Profile.family]
    split <;> assumption
  have h₀ (S : Finset (Fin (r+2))) : lowOrder m S 0 ≤ m-1 := by
    unfold lowOrder
    split <;> omega
  have h₁ (S : Finset (Fin (r+2))) (j : Fin (r+2)) (_ : j ≠ 0) :
      lowOrder m S j ≤ if j ∈ S then m else 1 := by
    unfold lowOrder
    split <;> omega
  obtain ⟨G,hG,hi',hb⟩ := graph P hm ho (P.linear hx hu r).measurable hi
    (linear_top P hm ho hx hu)
    (fun S hS => linear_product P hm ho hx hu (h₀ S) (mem_supports.mp hS) (h₁ S))
  refine ⟨G,hG,hi',hb.mono fun _ hk => le_trans (mul_le_mul_left ?_ _) hk⟩
  exact le_self_pow₀ (le_add_left (by norm_num)) (by norm_num)

end Horizontal


section FullLinear

variable (P : Profile E m) {x u : ℝ → Jet E m}

/-- The mixed estimate of 3.13(a). The lower term costs only m-1
derivatives of the direction. The restriction m ≥ 2 is essential here. -/
theorem nl_N3a_graph (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u)
    (hX : IsGraph μ 1 0 P.L x) (hU : IsGraph μ 1 0 P.L u)
    (hs : cut μ 0 P.L 1 x ≤ 1/32) :
    ∃ G : ℕ → ℝ → Jet E m, Wiener.Absolute μ (Wiener.joint 1 0 P.L) (scaled G) ∧
      (∀ r t (y : E), component E m 0 (synth μ (G r) t) y =
        (P.linear hx hu r).form μ 0 t y) ∧
      ∀ᵐ k ∂μ, KernelSeries.density P.L (fun t => ∑' r, scaled G r t) k ≤
        P.top * poly 5 * sandwich μ (weight P.L 1 x) (envelope μ (weight P.L 1 x))
          (weight P.L m u) k +
        star μ (p μ P.rest m (weight P.L m x) (weight P.L 1 x)) (weight P.L (m-1) u) k := by
  choose G hG hi hb using linear_graph P hm ho hx hu hX hU
  have H := series_bound (F := fun r => KernelSeries.density P.L (scaled G r)) (a := 5) (b := 1)
    (A := P.top) (B := P.rest) (S := Icc 1 m)
    (σ := weight P.L 1 x) (Z := weight P.L m u) (h := weight P.L m x) (g := weight P.L 1 x)
    (z := weight P.L (m-1) u) hm (fun r => by
      simpa only [KernelSeries.density,scaled_eNorm,mul_assoc] using hb r)
  refine ⟨G,?_,hi,?_⟩
  · exact graph_absolute hm hs (cut_finite P.scale hX P.order)
      (cut_finite P.scale hU le_rfl) (P.finite_p hm hx hX hs P.rest_ne_top)
      (cut_finite P.scale hU (Nat.sub_le ..)) (ENNReal.mul_ne_top P.top_ne_top (poly_lt 5).ne)
      (fun r => ((hG r).smul ((r:ℝ)+2)).aestronglyMeasurable) H
  · filter_upwards [H] with k hk
    refine le_trans ?_ hk
    unfold KernelSeries.density
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

end FullLinear

end Gsqg.GraphTameHigh
