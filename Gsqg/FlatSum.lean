module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.CompactOpen

@[expose] public section

/-!
# The smooth, flat sum of the strips

This is the derivative argument in Lemma 6.10(ii) (`ou:X`) and the last proof of §7.
The index starts at zero. In the estimates on the tail, `L j` is the scale preceding
strip `j`. The first strip and all exceptional orders are paid for by separate bounds.
Functions are lifted to the whole plane, so no boundary regularity is needed.
-/

open Filter Topology
open scoped ContDiff

namespace Gsqg.FlatSum

/-- The gain in amplitude beats the derivative cost at every *fixed* order.
Only eventual linear growth of the preceding scale is needed here. -/
theorem summable_scale {c : ℝ} (hc : 0 < c) {L : ℕ → ℝ}
    (hL : ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ L j) (k : ℕ) :
    Summable fun j => Real.exp (-c * L j + k * Real.sqrt (L j)) := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_exp_nat_mul_iff.mpr (show -c / 2 < 0 by linarith)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hL, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2 * k / c) ^ 2))] with j hj hlarge
  have hpos : 0 ≤ L j := (Nat.cast_nonneg j).trans hj
  have h₁ : 2 * k ≤ Real.sqrt (L j) * c :=
    (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le (hlarge.trans hj))
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (L j))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  linarith only [h₂, mul_le_mul_of_nonneg_left hj hc.le,
    congrArg (fun x => c * x) (Real.sq_sqrt hpos)]

/-- For any family of spatial functions, a summable bound on the tail can be
patched with arbitrary uniform bounds for the finitely many exceptional strips. -/
theorem summable_bound {X : Type*} {g : ℕ → X → ℝ}
    (hfinite : ∀ j, ∃ b : ℝ, ∀ x, g j x ≤ b)
    {v : ℕ → ℝ} (hv : Summable v)
    (htail : ∀ᶠ j in atTop, ∀ x, g j x ≤ v j) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ j x, g j x ≤ b j := by
  choose B hB using hfinite
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  refine ⟨fun j => if N ≤ j then v j else B j, hv.congr_atTop ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with j hj
    simp [hj]
  · intro j x
    dsimp only
    split
    · exact hN j ‹N ≤ j› x
    · exact hB j x

/-- The exact width `exp (-√L)` in `ou:Cbounds` and the amplitude bound
yield the exponential majorant of the proof of Lemma 6.10(ii). -/
theorem strip_bound {a c L C d : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (ha' : a ≤ Real.exp (-c * L))
    (hC : 0 ≤ C) (hd : Real.exp (-Real.sqrt L) ^ k * d ≤ C) :
    a * d ≤ C * Real.exp (-c * L + k * Real.sqrt L) := by
  rw [← Real.exp_natCast_mul, mul_neg, Real.exp_neg, inv_mul_le_iff₀
    (Real.exp_pos _)] at hd
  calc
    _ ≤ Real.exp (-c * L) * (Real.exp (k * Real.sqrt L) * C) :=
      mul_le_mul_of_nonneg_left hd ha |>.trans
        (mul_le_mul_of_nonneg_right ha' (mul_nonneg (Real.exp_pos _).le hC))
    _ = _ := by rw [Real.exp_add]; ac_rfl

variable {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ}

/-- Construct all the majorants required to differentiate the sum. The low
orders are bounded uniformly for each fixed order once the strip is thin enough.
No growth control on the exceptional bounds is used. -/
theorem uniform_strip_majorants {X : Type*}
    {A : X → ℕ → ℝ} {Q : X → ℕ → ℝ × ℝ → ℝ}
    (hq : ∀ x j, ContDiff ℝ ∞ (Q x j))
    (hfixed : ∀ k j, ∃ b : ℝ, ∀ x z, |A x j| * ‖iteratedFDeriv ℝ k (Q x j) z‖ ≤ b)
    {c : ℝ} (hc : 0 < c) {L : ℕ → ℝ} (hL : ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ L j)
    (ha : ∀ᶠ j in atTop, ∀ x, 0 ≤ A x j ∧ A x j ≤ Real.exp (-c * L j))
    (hscale : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ x z,
      Real.exp (-Real.sqrt (L j)) ^ k * ‖iteratedFDeriv ℝ k (Q x j) z‖ ≤ C) :
    ∃ v : ℕ → ℕ → ℝ, (∀ k, Summable (v k)) ∧ ∀ k j x z,
      ‖iteratedFDeriv ℝ k (fun y => A x j * Q x j y) z‖ ≤ v k j := by
  have hmul (k j : ℕ) (x : X) (z : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ k (fun y => A x j * Q x j y) z‖ =
      |A x j| * ‖iteratedFDeriv ℝ k (Q x j) z‖ := by
    change ‖iteratedFDeriv ℝ k (fun y => A x j • Q x j y) z‖ = _
    rw [iteratedFDeriv_const_smul_apply' ((hq x j).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
  have hex (k : ℕ) : ∃ v : ℕ → ℝ, Summable v ∧
      ∀ j (p : X × ℝ × ℝ),
        ‖iteratedFDeriv ℝ k (fun y => A p.1 j * Q p.1 j y) p.2‖ ≤ v j := by
    obtain ⟨C, hC, htail⟩ := hscale k
    refine summable_bound ?_ ((summable_scale hc hL k).mul_left C) ?_
    · intro j
      obtain ⟨b, hb⟩ := hfixed k j
      exact ⟨b, fun p => (hmul _ _ _ _).trans_le (hb p.1 p.2)⟩
    · filter_upwards [ha, htail] with j hj hj' p
      rw [hmul, abs_of_nonneg (hj p.1).1]
      exact strip_bound (hj p.1).1 (hj p.1).2 hC (hj' p.1 p.2)
  choose v hv hv' using hex
  exact ⟨v, hv, fun k j x z => hv' k j (x, z)⟩

/-- Single-datum form of the common bound, allowing any fixed finite amplitude
for strip zero. -/
theorem strip_majorants
    (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hfixed : ∀ k j, ∃ b : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (q j) z‖ ≤ b)
    {c : ℝ} (hc : 0 < c) {L : ℕ → ℝ} (hL : ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ L j)
    (ha : ∀ᶠ j in atTop, 0 ≤ a j ∧ a j ≤ Real.exp (-c * L j))
    (hscale : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ z,
      Real.exp (-Real.sqrt (L j)) ^ k * ‖iteratedFDeriv ℝ k (q j) z‖ ≤ C) :
    ∃ v : ℕ → ℕ → ℝ, (∀ k, Summable (v k)) ∧ ∀ k j z,
      ‖iteratedFDeriv ℝ k (fun y => a j * q j y) z‖ ≤ v k j := by
  obtain ⟨v, hv, hv'⟩ := uniform_strip_majorants
    (A := fun _ : Unit => a) (Q := fun _ : Unit => q) (fun _ => hq)
    (fun k j => (hfixed k j).elim fun b hb =>
      ⟨|a j| * b, fun _ z => mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)⟩)
    hc hL (ha.mono fun _ h _ => h)
    (fun k => (hscale k).elim fun C hC => ⟨C, hC.1, hC.2.mono fun _ h _ => h⟩)
  exact ⟨v, hv, fun k j => hv' k j ()⟩

/-- A plateau on a rectangle gives a locally constant germ. For strip zero
the horizontal half-width may be any positive number within the period cell. -/
theorem rectangle_plateau {g : ℝ × ℝ → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hp : ∀ z : ℝ × ℝ, |z.1| ≤ r → |z.2| ≤ s → g z = 1) :
    g =ᶠ[𝓝 0] fun _ => 1 := by
  have h₁ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < r :=
    continuous_fst.abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  have h₂ : ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.2| < s :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using hs))
  filter_upwards [h₁, h₂] with z h k
  exact hp z h.le k.le

/-- §7. The sum is smooth and all its positive-order derivatives vanish at the
origin, also after subtraction of a constant (in particular, its spatial mean).
The plateau neighborhoods may shrink to zero with no common radius. -/
theorem smooth_flat_sub
    (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hp : ∀ j, q j =ᶠ[𝓝 0] fun _ => 1)
    {v : ℕ → ℕ → ℝ} (hv : ∀ k, Summable (v k))
    (hb : ∀ k j z, ‖iteratedFDeriv ℝ k (fun y => a j * q j y) z‖ ≤ v k j)
    (m : ℝ) :
    ContDiff ℝ ∞ (fun z => (∑' j, a j * q j z) - m) ∧
    ∀ k : ℕ, 0 < k →
      iteratedFDeriv ℝ k (fun z => (∑' j, a j * q j z) - m) 0 = 0 := by
  have hf (j : ℕ) : ContDiff ℝ ∞ (fun y => a j * q j y) :=
    (hq j).const_smul (a j)
  constructor
  · exact (contDiff_tsum hf (fun k _ => hv k) (fun k j z _ => hb k j z)).sub contDiff_const
  · intro k hk
    rw [iteratedFDeriv_sub_const_apply hk,
      iteratedFDeriv_tsum_apply hf (fun i _ => hv i) (fun i j z _ => hb i j z) le_top]
    refine (tsum_congr ?_).trans tsum_zero
    intro j
    have heq : (fun y => a j * q j y) =ᶠ[𝓝 0] fun _ => a j := by
      filter_upwards [hp j] with y hy
      exact (congrArg (a j * ·) hy).trans (mul_one _)
    rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk.ne']
    rfl

section Family

variable {X ι : Type*} {f : X → ι → ℝ × ℝ → ℝ} {v : ℕ → ι → ℝ}

/-- Lemma 6.10(ii), uniform convergence of every derivative of the finite sums.
The parameter and the spatial point vary simultaneously. Taking the index type
to be a subtype gives the same result for each tail. -/
theorem uniform_derivatives
    (hf : ∀ x j, ContDiff ℝ ∞ (f x j))
    (hv : ∀ k, Summable (v k)) (hb : ∀ k j x z, ‖iteratedFDeriv ℝ k (f x j) z‖ ≤ v k j)
    (k : ℕ) :
    TendstoUniformly (fun (s : Finset ι) (p : X × ℝ × ℝ) =>
        iteratedFDeriv ℝ k (fun y => ∑ j ∈ s, f p.1 j y) p.2)
      (fun p => iteratedFDeriv ℝ k (fun y => ∑' j, f p.1 j y) p.2) atTop := by
  have hfin (s : Finset ι) (p : X × ℝ × ℝ) :
      iteratedFDeriv ℝ k (fun y => ∑ j ∈ s, f p.1 j y) p.2 =
        ∑ j ∈ s, iteratedFDeriv ℝ k (f p.1 j) p.2 :=
    iteratedFDeriv_fun_sum_apply fun j _ => ((hf p.1 j).of_le (by simp)).contDiffAt
  have hinf (p : X × ℝ × ℝ) :
      iteratedFDeriv ℝ k (fun y => ∑' j, f p.1 j y) p.2 =
        ∑' j, iteratedFDeriv ℝ k (f p.1 j) p.2 :=
    iteratedFDeriv_tsum_apply (hf p.1) (fun i _ => hv i)
      (fun i j z _ => hb i j p.1 z) le_top _
  simp_rw [hfin, hinf]
  exact tendstoUniformly_tsum (hv k) fun j p => hb k j p.1 p.2

/-- The bound in the final contradiction of §6 applies to the **partial sums**
uniformly in both the truncation and the choice of datum. -/
theorem partial_bound
    (hf : ∀ x j, ContDiff ℝ ∞ (f x j))
    (hv : ∀ k, Summable (v k)) (hb : ∀ k j x z, ‖iteratedFDeriv ℝ k (f x j) z‖ ≤ v k j)
    (k : ℕ) (s : Finset ι) (x : X) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => ∑ j ∈ s, f x j y) z‖ ≤ ∑' j, v k j := by
  rw [iteratedFDeriv_fun_sum_apply (f := f x)
    (fun j _ => ((hf x j).of_le (by simp)).contDiffAt)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb k j x z).trans
    ((hv k).sum_le_tsum s fun j _ => (norm_nonneg _).trans (hb k j x z)))

/-- Continuous dependence in each derivative order in the compact-open topology,
which on a compact period cell controls that derivative uniformly. -/
theorem continuous_derivatives [TopologicalSpace X]
    (hf : ∀ x j, ContDiff ℝ ∞ (f x j))
    (hv : ∀ k, Summable (v k)) (hb : ∀ k j x z, ‖iteratedFDeriv ℝ k (f x j) z‖ ≤ v k j)
    (k : ℕ) (hcont : ∀ j, Continuous (fun p : X × ℝ × ℝ =>
      iteratedFDeriv ℝ k (f p.1 j) p.2)) :
    ∃ F : C(X, C(ℝ × ℝ, (ℝ × ℝ) [×k]→L[ℝ] ℝ)),
      ∀ x z, F x z = iteratedFDeriv ℝ k (fun y => ∑' j, f x j y) z := by
  let G : C(X × ℝ × ℝ, (ℝ × ℝ) [×k]→L[ℝ] ℝ) :=
    ⟨_, continuous_tsum hcont (hv k) fun j p => hb k j p.1 p.2⟩
  refine ⟨G.curry, fun x z => ?_⟩
  exact (iteratedFDeriv_tsum_apply (hf x) (fun i _ => hv i)
    (fun i j y _ => hb i j x y) (k := k) le_top z).symm

end Family

/-- The index `m_j` of §6, for the one-based strip number `j` and current scale
`scale`. The supremum is attained when order zero is admissible. -/
noncomputable def orderCap (threshold : ℕ → ℝ) (j : ℕ) (scale : ℝ) : ℕ :=
  ((Finset.range (j + 1)).filter (fun i => threshold i ≤ scale)).sup id

theorem le_orderCap {threshold : ℕ → ℝ} {j k : ℕ} {scale : ℝ}
    (hk : k ≤ j) (hscale : threshold k ≤ scale) :
    k ≤ orderCap threshold j scale :=
  Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hscale⟩)

theorem orderCap_spec {threshold : ℕ → ℝ} (j : ℕ) {scale : ℝ}
    (hzero : threshold 0 ≤ scale) :
    orderCap threshold j scale ≤ j ∧ threshold (orderCap threshold j scale) ≤ scale := by
  let s := (Finset.range (j + 1)).filter (fun i => threshold i ≤ scale)
  have hn : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), hzero⟩⟩
  have hm : orderCap threshold j scale ∈ s := by
    simpa [s, orderCap] using (Finset.sup_mem_of_nonempty (f := id) hn)
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1),
    (Finset.mem_filter.mp hm).2⟩

/-- With zero-based sequence indices, strip `j+1` has scale `L j`. For every
fixed order the common derivative estimate eventually applies. -/
theorem orderCap_tendsto (threshold : ℕ → ℝ) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun j => orderCap threshold (j+1) (L j)) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k,
    hL.eventually (eventually_ge_atTop (threshold k))] with j hj hscale
  exact le_orderCap (Nat.le_succ_of_le hj) hscale

end Gsqg.FlatSum
