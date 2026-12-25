module

public import Gsqg.SourceCutoff
public import Gsqg.WaveVarying
public import Gsqg.StripLinearJets

@[expose] public section

/-!
# Common envelopes for the two time windows in st:src

The exponential and the horizontal multiplier are evaluated together at
each time. A single mixed-frequency density then bounds all the controls
of the linear solver, on the closed early and late intervals.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real Gsqg.GraphFront
namespace Gsqg.SourceCutoff
open GraphExistence GraphFront VerticalJet
open Weighted (Front both)
variable {α d : ℝ} (ha : 0 < α) (h1 : α < 1)
section Prices

open StripTimes StripLinearLow StripLinearSplit EvolutionFrozen
open GraphBounds (weightedNorm)
variable {l μ T h r₀ ω a s k : ℝ}
  {n₆ n₇ n : ℕ} {lam ρ : ℝ → ℝ} {F : Front}

def power (n₇ : ℕ) := 5 + 2*n₇

/-- The only loss on a graph difference is polynomial in Q. The price
uses the same sides at the moving endpoint as the linear solver. -/
structure Prices (l μ T h r₀ ω : ℝ) (n₆ n₇ : ℕ) : Prop where
  ht : 0 ≤ T
  large : 0 ≤ l
  rate : μ ≤ 1
  rate_inv : μ⁻¹ ≤ q l
  weights : Weights (q l) μ T h r₀ ω (tiny (nextScale l)) n₆ n₇

variable (p : Prices l μ T h r₀ ω n₆ n₇)
namespace Prices
include p

theorem slot_price {i : ℕ} (hi : i ≤ 1) (hs : -T ≤ s) :
    slot (q l) μ T h r₀ n₇ i s ∈ Icc 1 (2 * q l ^ power n₇) := by
  have hw := p.weights
  have hm := hw.pos
  have hi' : 1 ≤ μ⁻¹ := one_le_inv₀ hm |>.mpr p.rate
  have he := radius_pos hw.amp h (-T)
  have hr := radius_pos hw.amp h s
  have hq := q_pos l
  have h₁ : (μ^(3+2*i))⁻¹ ≤ q l ^ power n₇ := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (by positivity) p.rate_inv _).trans
      (pow_le_pow_right₀ hw.large (by unfold power; omega))
  have h₂ : q l^((1+i)*n₇) * radius h r₀ (-T) / radius h r₀ s ≤ q l ^ power n₇ := by
    apply (div_le_iff₀ hr).mpr
    have hn : (1+i)*n₇ ≤ power n₇ :=
      (Nat.mul_le_mul_right n₇ (by omega : 1+i ≤ 2)).trans (Nat.le_add_left _ _)
    exact mul_le_mul (pow_le_pow_right₀ hw.large hn) (hw.rad hs) he.le (by positivity)
  rw [slot,mem_Icc]
  exact ⟨(show 1 ≤ (μ^(3+2*i))⁻¹ by rw [← inv_pow]; exact one_le_pow₀ hi').trans
    (le_add_of_nonneg_right (by positivity)),by linarith⟩

theorem price {i : ℕ} (hi : i ≤ 1) (s : ℝ) :
    denom (q l) μ T h r₀ ω n₇ i s ≤
      2 * q l ^ power n₇ * weight T h r₀ ω s := by
  rw [denom,mul_comm (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (p.weights.omega.le.trans (p.weights.low _))
  split
  · have hn : (1+i)*n₇ ≤ power n₇ :=
      (Nat.mul_le_mul_right n₇ (by omega : 1+i ≤ 2)).trans (Nat.le_add_left _ _)
    have hq := q_pos l
    exact (pow_le_pow_right₀ p.weights.large hn).trans (by linarith [pow_pos hq (power n₇)])
  next h => exact (p.slot_price hi (not_lt.mp h)).2

end Prices

/-- A single time-independent frequency envelope with exponential weight.
In particular, bounds here control the integral of the time supremum. -/
def Envelope (l T h r₀ ω a k : ℝ) (n : ℕ) (ρ : ℝ → ℝ) (u : ℝ → J F) (g : ℝ) : Prop :=
  ∀ s ∈ Icc a 0, Real.exp (ρ s * |k|) * ‖u s‖ ≤
    2 * q l ^ n * weight T h r₀ ω s * g

include p in
theorem of_difference {u : ℝ → J F} {b₀ b₁ : ℝ}
    (h₀ : 0 ≤ b₀) (h₁ : 0 ≤ b₁)
    (hzero : ∀ s ∈ Icc a 0, Real.exp (ρ s * |k|) * val 0 (u s) ≤
      denom (q l) μ T h r₀ ω n₇ 0 s * b₀)
    (hone : ∀ s ∈ Icc a 0, Real.exp (ρ s * |k|) * val 1 (u s) ≤
      denom (q l) μ T h r₀ ω n₇ 1 s * b₁) :
    Envelope l T h r₀ ω a k (power n₇) ρ u (b₀+b₁) := by
  intro s hs
  rw [norm_eq_sum, Fin.sum_univ_two,mul_add,mul_add]
  exact add_le_add ((hzero s hs).trans (mul_le_mul_of_nonneg_right
    (p.price zero_le_one s) h₀)) ((hone s hs).trans
    (mul_le_mul_of_nonneg_right (p.price le_rfl s) h₁))

include p in
theorem of_fundamental {u : ℝ → J F} {g : ℝ} (hg : 0 ≤ g)
    (hz : ∀ s ∈ Icc a (-T), Real.exp (ρ s * |k|) * ‖u s‖ ≤ ω * g)
    (hf : ∀ s ∈ Icc (-T) 0, Real.exp (ρ s * |k|) * ‖u s‖ ≤ weight T h r₀ ω s * g) :
    Envelope l T h r₀ ω a k 0 ρ u g := by
  intro s hs
  rw [pow_zero,mul_one]
  have hw := p.weights.omega.trans_le (p.weights.low s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show weight T h r₀ ω s ≤ 2 * weight T h r₀ ω s by linarith) hg)
  rcases le_total s (-T) with he | he
  · exact (hz s ⟨hs.1,he⟩).trans (mul_le_mul_of_nonneg_right (p.weights.low s) hg)
  exact hf s ⟨he,hs.2⟩

/-- All four controls of st:lin with a common upper envelope. -/
structure Output (l μ T h r₀ ω a k : ℝ) (n₇ : ℕ) (lam ρ : ℝ → ℝ)
    (N : ℝ → J F) (z : ℝ → ℂ) (g : ℝ) : Prop where
  pos : 0 ≤ g
  early : ∀ s ∈ Icc a (-T),
    Real.exp (ρ s * |k|) * (‖N s‖ + lam s * |k| * ‖z s‖) ≤ ω * g
  late : ∀ s ∈ Icc (-T) 0,
    Real.exp (ρ s * |k|) * (weightedNorm (phi F) (N s) + min 1 |k| * ‖z s‖) ≤
      second T h r₀ ω (tiny (nextScale l)) s * g
  zero : ∀ s ∈ Icc (-T) 0,
    Real.exp (ρ s * |k|) * (val 0 (N s) + min 1 |k| * ‖z s‖) ≤
      second T h r₀ ω (tiny (nextScale l)) s * slot (q l) μ T h r₀ n₇ 0 s * g
  one : ∀ s ∈ Icc (-T) 0,
    Real.exp (ρ s * |k|) * val 1 (N s) ≤
      second T h r₀ ω (tiny (nextScale l)) s * slot (q l) μ T h r₀ n₇ 1 s * g

theorem Output.raw {N : ℝ → J F} {z : ℝ → ℂ} {g : ℝ}
    (H : Output l μ T h r₀ ω a k n₇ lam ρ N z g)
    (hN : AEStronglyMeasurable N (volume.restrict (Icc a 0)))
    (hz : AEStronglyMeasurable z (volume.restrict (Icc a 0))) :
    Raw (q l) μ a T h r₀ ω (tiny (nextScale l)) |k| g g lam ρ N z :=
  ⟨H.pos,H.pos,hN,hz,H.early,H.late,n₇,g,g,fun t ht => ⟨H.zero t ht,H.one t ht⟩⟩

theorem weighted_le (u : J F) : weightedNorm (phi F) u ≤ 2 * ‖u‖ := by
  rw [GraphEnergy.norm_embed]
  exact (GraphEnergy.norm_le F _ _).trans (mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) (norm_nonneg _))

include p in
theorem criteria {N : ℝ → J F} {z : ℝ → ℂ} {g : ℝ}
    (hg : 0 ≤ g) (ht : a ≤ -T)
    (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s)
    (he : ∀ s ∈ Icc a 0,
      Real.exp (ρ s * |k|) * (2 * ‖N s‖ + (min 1 |k| + lam s * |k|) * ‖z s‖) ≤
      (tiny (nextScale l) * weight T h r₀ ω s / 2) * g) :
    Output l μ T h r₀ ω a k n₇ lam ρ N z g := by
  have H : ∀ s ∈ Icc (-T) 0, ∀ b : ℝ, b ≤ 2 * ‖N s‖ + min 1 |k| * ‖z s‖ →
      Real.exp (ρ s * |k|) * b ≤ second T h r₀ ω (tiny (nextScale l)) s * g := by
    intro s hs b hb
    have hm : s ∈ Icc a 0 := ⟨ht.trans hs.1,hs.2⟩
    have hw := p.weights.omega.trans_le (p.weights.low s)
    have hδ := tiny_pos l
    refine le_trans ?_ ((he s hm).trans ?_)
    · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (hlam s hm) (abs_nonneg k))) (norm_nonneg _)))
    refine mul_le_mul_of_nonneg_right ?_ hg
    rw [second]
    exact (half_le_self (by positivity)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hd (i : ℕ) (hi : i ≤ 1) (s : ℝ) (hs : s ∈ Icc (-T) 0) :
      second T h r₀ ω (tiny (nextScale l)) s * g ≤
      second T h r₀ ω (tiny (nextScale l)) s * slot (q l) μ T h r₀ n₇ i s * g := by
    have hw := p.weights.omega.trans_le (p.weights.low s)
    have hδ := tiny_pos l
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by unfold second; positivity)
      (p.slot_price hi hs.1).1) hg
  refine ⟨hg,?_,?_,?_,?_⟩
  · intro s hs
    have hm : s ∈ Icc a 0 := ⟨hs.1,hs.2.trans (neg_nonpos.mpr p.ht)⟩
    refine le_trans ?_ ((he s hm).trans ?_)
    · refine mul_le_mul_of_nonneg_left (add_le_add ?_
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (le_min zero_le_one (abs_nonneg k))) (norm_nonneg _))) (Real.exp_pos _).le
      linarith [norm_nonneg (N s)]
    apply mul_le_mul_of_nonneg_right _ hg
    have hw := p.weights.omega.trans_le (p.weights.low s)
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((mul_le_of_le_one_left hw.le (tiny_le l p.large)).trans
        ((p.weights.high hs.2).trans_eq (mul_comm _ _)))
  · exact fun s hs => H s hs _ (add_le_add (weighted_le _) le_rfl)
  · intro s hs
    exact (H s hs _ (add_le_add ((norm_coord_le _ _ 0 (N s)).trans
      (by linarith [norm_nonneg (N s)])) le_rfl)).trans (hd 0 zero_le_one s hs)
  intro s hs
  refine le_trans (H s hs _ ?_) (hd 1 le_rfl s hs)
  exact (norm_coord_le _ _ 1 (N s)).trans (le_trans (by linarith [norm_nonneg (N s)] :
    ‖N s‖ ≤ 2 * ‖N s‖) (le_add_of_nonneg_right
      (mul_nonneg (le_min zero_le_one (abs_nonneg _)) (norm_nonneg _))))

include p in
theorem transfer {N u : ℝ → J F} {z : ℝ → ℂ} {g K : ℝ}
    (hg : 0 ≤ g) (ht : a ≤ -T)
    (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s)
    (hsize : Envelope l T h r₀ ω a k n ρ u g)
    (hK : 0 ≤ K)
    (he : 8*K*q l^n ≤ epsilon l * tiny (nextScale l))
    (bound : ∀ s ∈ Icc a 0,
      ‖N s‖ + (min 1 |k| + lam s * |k|) * ‖z s‖ ≤ K * ‖u s‖) :
    Output l μ T h r₀ ω a k n₇ lam ρ N z (epsilon l * g) := by
  have ep : 0 < epsilon l := Real.exp_pos _
  apply criteria p (by positivity) ht hlam
  intro s hs
  have hw := p.weights.omega.trans_le (p.weights.low s)
  have hn := hlam s hs
  calc
    _ ≤ Real.exp (ρ s * |k|) * (2 * (K * ‖u s‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith only [bound s hs, show 0 ≤ (min 1 |k| + lam s * |k|) * ‖z s‖ by positivity]
    _ = 2*K*(Real.exp (ρ s * |k|) * ‖u s‖) := by ring
    _ ≤ 2*K*(2*q l ^ n * weight T h r₀ ω s * g) :=
      mul_le_mul_of_nonneg_left (hsize s hs) (by positivity)
    _ = (8*K*q l^n) * (weight T h r₀ ω s * g / 2) := by ring
    _ ≤ (epsilon l * tiny (nextScale l)) * (weight T h r₀ ω s * g / 2) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

variable {lo M : ℝ}

/-- A scalar inequality valid for all late frequencies and the entire
early interval, including its right endpoint. -/
theorem second_source (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ length α M l,
      ∀ {μ T h r₀ ω a : ℝ} {n₆ n₇ : ℕ}, Prices l μ T h r₀ ω n₆ n₇ →
      a ≤ -T → ∀ {lam ρ : ℝ → ℝ}, (∀ s ∈ Icc a 0, lo ≤ lam s) →
      ∀ {k g : ℝ} {u : ℝ → J F}, 0 ≤ g → Envelope l T h r₀ ω a k n ρ u g →
        Output l μ T h r₀ ω a k n₇ lam ρ
          (fun s => remainder ha h1 hd F (lam s * k) (u s))
          (fun s => rank F (lam s * k) (u s) (α := α) (d := length α M l)) (epsilon l * g) := by
  obtain ⟨K,hK,hbound⟩ := all_frequencies ha h1 F hlo
  filter_upwards [high_window ha M hlo, absorb ha
    (show 0 ≤ 8*K by positivity) n M] with l hwindow hcost
  refine ⟨hwindow.1,?_⟩
  intro μ T h r₀ ω a n₆ n₇ p ht lam ρ hl k g u hg hu
  have hd := length_pos α M l
  let C := K * (length α M l ^ (-α) + epsilon l ^ 2)
  have hs : 8*C*q l ^ n ≤ epsilon l * tiny (nextScale l) := by
    simpa only [C, mul_assoc] using hcost
  apply transfer p hg ht (fun s h => hlo.le.trans (hl s h)) hu
    (show 0 ≤ C by unfold C; positivity) hs
  intro s h
  exact (hbound _ hwindow.1 _ k (hl s h) (u s)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hK.le) (norm_nonneg _))

/-- r₁, on the two physical harmonics of the linear wave, with the
rescaled shear error from the original exterior data. -/
theorem first_source (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ length α M l,
      ∀ {μ T h r₀ ω a : ℝ} {n₆ n₇ : ℕ}, Prices l μ T h r₀ ω n₆ n₇ →
      a ≤ -T → ∀ {lam ρ B Bhat : ℝ → ℝ},
      (∀ s ∈ Icc a 0, lo ≤ lam s) → (∀ s ∈ Icc a 0, |Bhat s-B s| ≤ epsilon l ^ 2) →
      ∀ {k g : ℝ} {u : ℝ → J F}, 0 ≤ g →
      (∀ s ∈ Icc a 0, |k| ≠ 1 → u s = 0) → Envelope l T h r₀ ω a k n ρ u g →
        Output l μ T h r₀ ω a k n₇ lam ρ
          (fun s => first ha h1 hd F (lam s * k) (B s) (Bhat s) (u s))
          (fun _ => 0) (epsilon l * g) := by
  obtain ⟨K,hK,hbound⟩ := first_bound ha h1 F
  filter_upwards [high_window ha M hlo, absorb ha
    (show 0 ≤ 8*K by positivity) n M] with l hwindow hcost
  refine ⟨hwindow.1,?_⟩
  intro μ T h r₀ ω a n₆ n₇ p ht lam ρ B Bhat hl hB k g u hg hu hsize
  have hd := length_pos α M l
  let C := K * (length α M l ^ (-α) + epsilon l ^ 2)
  have hs : 8*C*q l ^ n ≤ epsilon l * tiny (nextScale l) := by
    simpa only [C, mul_assoc] using hcost
  apply transfer p hg ht (fun s h => hlo.le.trans (hl s h)) hsize
    (show 0 ≤ C by unfold C; positivity) hs
  intro s hs
  simp only [norm_zero,mul_zero,add_zero]
  by_cases hk : |k| = 1
  · have hκ : lo ≤ |lam s*k| := by
      rw [abs_mul, abs_of_pos (hlo.trans_le (hl s hs)), hk, mul_one]
      exact hl s hs
    exact (hbound _ hwindow.1 _ (hwindow.2 _ hκ) _ _ (u s)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (Real.rpow_le_rpow_of_exponent_le (by linarith [hwindow.1] :
          1 ≤ length α M l) (by linarith)) (hB s hs)) hK.le) (norm_nonneg _))
  simp [hu s hs hk, first]

theorem physical_data {a T C l S f : ℝ} {g b bstar v : ℝ → ℝ}
    (D : TimeChange.Late a T α C l (q l) S f g b bstar v) (hf : lo ≤ f) :
    let inv := TimeChange.physical a T v
    let lam := TimeChange.freq f T g ∘ inv
    let B := (fun t => b t / v t) ∘ inv
    let Bhat := (fun t => bstar t / v t) ∘ inv
    (∀ s ∈ TimeChange.span a T v, lo ≤ lam s) ∧
      (∀ s ∈ TimeChange.span a T v, |Bhat s-B s| ≤ epsilon l ^ 2) := by
  refine ⟨?_,fun s hs => (D.control s hs).1⟩
  intro s hs
  refine hf.trans ?_
  exact D.coefficients.final.ge.trans
    (D.coefficients.monotone.1 hs D.rescale.zero_mem hs.2)

theorem Output.jets {N : ℝ → J F} {z : ℝ → ℂ} {g : ℝ}
    (H : Output l μ T h r₀ ω a k n₇ lam ρ N z g) :
    SourceJets (q l) μ T h r₀ ω (tiny (nextScale l)) |k| g g n₇ ρ N z :=
  ⟨H.pos,H.pos,H.zero,H.one⟩

set_option maxRecDepth 4096 in
theorem actual_prices {F : Front} {α c₀ f Z C A b CΛ : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (s : Ready ha h1 hf Z C A c₀ (nextScale l) f n₆)
    (hx : Large F ha h1 A b (nextScale l)) (hl : 0 ≤ l) (hf' : 0 < f)
    (hc : 0 < c₀) (hn : required α CΛ n₆ ≤ n₇) :
    let L := nextScale l
    let Q := q l
    let μ := (L^40)⁻¹
    let h := f*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    Prices l μ T h r₀ ω n₆ n₇ := by
  intro L Q μ h T r₀ ω
  have hQ : 1 ≤ Q := q_ge_one l
  have hL : 1 ≤ L := hx.one
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hm : 0 < μ := inv_pos.mpr (pow_pos hLp 40)
  have hh := mul_pos hf' hm
  have hscale : 1 ≤ μ^2*Q := by
    unfold μ
    rw [inv_pow,← pow_mul,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hx.gap
  have hsep : 1 + Q^n₆ ≤ 2 * μ^2 * Q^n₇ := by
    have hpow := pow_le_pow_right₀ hQ (show n₆+1 ≤ n₇ by unfold required at hn; omega)
    have hmul := mul_le_mul_of_nonneg_right hscale (show 0 ≤ Q^n₆ from
      zero_le_one.trans (one_le_pow₀ hQ))
    have hsmall := mul_le_mul_of_nonneg_left hpow (sq_nonneg μ)
    rw [pow_succ Q n₆] at hsmall
    nlinarith only [hmul,hsmall,show 1 ≤ Q^n₆ from one_le_pow₀ hQ]
  refine ⟨(div_pos (mul_pos hc hLp) hh).le, hl,
    inv_le_one_of_one_le₀ (one_le_pow₀ hL), ?_, hQ, hm, hh.le,
    (inv_pos.mpr (pow_pos hLp 78)),rfl,hsep,s.square h hh⟩
  rw [show μ⁻¹ = L^40 by unfold μ; rw [inv_inv]]
  exact (pow_le_pow_right₀ hL (by decide : 40 ≤ (80 : ℕ))).trans hx.gap

end Prices

section Mass

open Mixed StripTimes
variable {F : Front} {l μ T h r₀ ω a M lo : ℝ}
  {n₆ n₇ n : ℕ} {lam ρ : ℝ → ℝ}

def massCost (g : ℝ → ℝ) (k : ℝ) := (1 + |k|) * g k

structure Mass (g : ℝ → ℝ) (R : ℝ) : Prop where
  pos : ∀ k, 0 ≤ g k
  zero : g 0 = 0
  summable : Integrable (massCost g) mixed
  price : (∫ k, massCost g k ∂mixed) ≤ R

theorem Mass.scale {g : ℝ → ℝ} {R c : ℝ} (h : Mass g R) (hc : 0 ≤ c) :
    Mass (fun k => c * g k) (c * R) := by
  have hm : massCost (fun k => c*g k) = fun k => c*massCost g k := by
    funext k
    exact mul_left_comm _ _ _
  refine ⟨fun k => mul_nonneg hc (h.pos k),by rw [h.zero,mul_zero],?_,?_⟩
  · rw [hm]; exact h.summable.const_mul _
  rw [hm,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.price hc

/-- The common density is supported precisely on both unit atoms.
Each contributes 1/2 to the (1+|k|) weighted integral. -/
def fundamental (k : ℝ) := if |k| = 1 then (1/4:ℝ) else 0

def atom (j : ℤ) := ({(j:ℝ)} : Set ℝ).indicator fun _ => (1/2:ℝ)

lemma atom_mass (j : ℤ) :
    Integrable (atom j) mixed ∧ (∫ k, atom j k ∂mixed) = 1/2 := by
  constructor
  · exact IntegrableOn.integrable_indicator (integrableOn_singleton
      (by simp) (by simp)) (measurableSet_singleton _)
  rw [atom,integral_indicator (measurableSet_singleton _),integral_singleton]
  simp [measureReal_def]

theorem fundamental_mass : Mass fundamental 1 := by
  have e : massCost fundamental = fun k => atom 1 k + atom (-1) k := by
    funext k
    by_cases h : |k| = 1
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl | rfl <;>
        norm_num [massCost,fundamental,atom,Set.indicator]
    have h₁ : k ≠ 1 := by intro e; simp [e] at h
    have h₂ : k ≠ -1 := by intro e; simp [e] at h
    simp [massCost,fundamental,atom,Set.indicator,h,h₁,h₂]
  refine ⟨?_,by norm_num [fundamental],?_,?_⟩
  · intro k; unfold fundamental; split <;> norm_num
  · rw [e]; exact (atom_mass 1).1.add (atom_mass (-1)).1
  rw [e,integral_add (atom_mass 1).1 (atom_mass (-1)).1,
    (atom_mass 1).2,(atom_mass (-1)).2]
  norm_num


open StripLinearSplit StripLinearLow
open scoped ENNReal

/-- No interchange of the time supremum and frequency integral is used.
A time-independent density bounds even the upper integral. -/
theorem Mass.dominated {g : ℝ → ℝ} {R : ℝ} (h : Mass g R)
    (b : ℝ → ℝ → ℝ) (I : Set ℝ)
    (hb : ∀ᵐ k ∂mixed, ∀ t ∈ I, b k t ≤ g k) :
    (∫⁻ k, ⨆ t, ⨆ _ : t ∈ I, ENNReal.ofReal ((1+|k|) * b k t) ∂mixed) ≤
      ENNReal.ofReal R := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h.price)
  rw [ofReal_integral_eq_lintegral_ofReal h.summable (Eventually.of_forall fun k =>
    mul_nonneg (by positivity) (h.pos k))]
  refine lintegral_mono_ae ?_
  filter_upwards [hb] with k hk
  exact iSup_le fun t => iSup_le fun ht =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk t ht) (by positivity))

/-- The two price components can always be retained from the norm
including the nonnegative energy component. -/
theorem Mass.drop {g b : ℝ → ℝ} {R : ℝ} (h : Mass g R)
    (hb : ∀ k, 0 ≤ b k) (hbg : ∀ k, b k ≤ g k)
    (hm : AEStronglyMeasurable b mixed) : Mass b R := by
  have hn (k : ℝ) : 0 ≤ massCost b k := mul_nonneg (by positivity) (hb k)
  have hd (k : ℝ) : massCost b k ≤ massCost g k :=
    mul_le_mul_of_nonneg_left (hbg k) (by positivity)
  have hi : Integrable (massCost b) mixed := by
    refine h.summable.mono' ((show Continuous (fun k : ℝ => 1+|k|) by fun_prop
      ).aestronglyMeasurable.mul hm) ?_
    exact Eventually.of_forall fun k => by rw [Real.norm_of_nonneg (hn k)]; exact hd k
  exact ⟨hb,le_antisymm ((hbg 0).trans_eq h.zero) (hb 0),hi,
    (integral_mono hi h.summable hd).trans h.price⟩

/-- T₂. The exponential weights are taken at the same time as the
coefficients. This gains ε times just the two jet components, with no
loss in the energy part of the norm. The control at k = 0 is zero. -/
theorem T₂ (F : Front) (M : ℝ) (hlo : 0 < lo) (n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ length α M l,
      ∀ {μ T h r₀ ω a : ℝ} {n₆ : ℕ}, Prices l μ T h r₀ ω n₆ n₇ →
      a ≤ -T → ∀ {lam ρ : ℝ → ℝ}, (∀ s ∈ Icc a 0, lo ≤ lam s) →
      ∀ {b₀ b₁ : ℝ → ℝ} {R : ℝ} {u : ℝ → ℝ → J F},
      Mass (fun k => b₀ k + b₁ k) R →
      (∀ᵐ k ∂mixed, k ≠ 0 → 0 ≤ b₀ k ∧ 0 ≤ b₁ k ∧
        (∀ s ∈ Icc a 0, Real.exp (ρ s * |k|) * val 0 (u k s) ≤
          denom (q l) μ T h r₀ ω n₇ 0 s * b₀ k) ∧
        (∀ s ∈ Icc a 0, Real.exp (ρ s * |k|) * val 1 (u k s) ≤
          denom (q l) μ T h r₀ ω n₇ 1 s * b₁ k)) →
      ∃ g, Mass g (epsilon l * R) ∧
      ∀ᵐ k ∂mixed, k ≠ 0 →
        Output l μ T h r₀ ω a k n₇ lam ρ
          (fun s => remainder ha h1 hd F (lam s * k) (u k s))
          (fun s => rank F (lam s * k) (u k s) (α := α) (d := length α M l)) (g k) := by
  filter_upwards [second_source ha h1 F M hlo (power n₇)] with l hh
  obtain ⟨hd,hs⟩ := hh
  refine ⟨hd,?_⟩
  intro μ T h r₀ ω a n₆ p ht lam ρ hl b₀ b₁ R u hm hb
  refine ⟨_,hm.scale (show 0 ≤ epsilon l from (Real.exp_pos _).le),?_⟩
  filter_upwards [hb] with k hk
  intro hne
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk hne
  exact hs p ht hl (hm.pos k) (of_difference p h₀ h₁ h₂ h₃)


open WaveVarying (Graph modes)
open StripLinearHigh (analytic)
open StripWave (amplitude terminal)

theorem modes_off (z : ℝ → J F) (s k : ℝ) (h : |k| ≠ 1) : modes z s k = 0 := by
  have h₁ : k ≠ 1 := by intro e; simp [e] at h
  have h₂ : k ≠ -1 := by intro e; simp [e] at h
  simp [modes,h₁,h₂]

theorem modes_unit (z : ℝ → J F) (s k : ℝ) (h : |k| = 1) : ‖modes z s k‖ = ‖z s‖ := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl | rfl
  · rw [modes,ite_eq_left rfl]
  rw [modes,ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num),ite_eq_left rfl,GraphNegative.jet_norm]

section Wave
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {C Λ f U V : ℝ} {x v : J F} {X : ℝ → Weighted.Pair F}
  {z : ℝ → J F} {B Bhat : ℝ → ℝ}

/-- Use the estimates on the varying graph itself. In particular this
does not assume the estimate on the positive wave coefficient on the
negative atom. -/
theorem modes_envelope
    (p : Prices l (StripWave.mu (nextScale l)) T (f * StripWave.mu (nextScale l))
      (terminal (nextScale l)) ω n₆ n₇)
    (w : EvolutionPhysical.Slab a T (q l) Λ f lam B)
    (u : Graph F ha h1 C (q l) (nextScale l) T a f lam B x v X z)
    (hT : 0 < T) (hL : 0 < nextScale l) (hC : C + 1/5 ≤ n₆)
    (hf : f ≤ U) (hv : ‖v‖ ≤ V) (hQ : 2*Real.exp U*(1+V) ≤ q l) (k : ℝ) :
    Envelope l T (f * StripWave.mu (nextScale l)) (terminal (nextScale l)) ω a k 1
      (analytic (q l) T f) (fun t => modes z t k) (fundamental k) := by
  intro t ht
  by_cases hk : |k| = 1
  · rw [modes_unit _ _ _ hk, fundamental, ite_eq_left hk, hk, mul_one, pow_one]
    have hρ := ((StripLinearHigh.analytic_strip w (q_pos _) hT hf).bounds t
      ⟨(abs_le.mp w.duration).1.trans ht.1,ht.2⟩).2
    have hV := (norm_nonneg _).trans hv
    have hq := q_ge_one l
    have hw := p.weights.omega.trans_le (p.weights.low t)
    let r := f * StripWave.mu (nextScale l)
    let r₀ := terminal (nextScale l)
    have hg : FirstScale.growth f (nextScale l) = r := div_eq_mul_inv _ _
    have hb : WaveVarying.base (q l) n₆ (nextScale l) f T = ω := by
      rw [WaveVarying.base,Real.rpow_natCast,amplitude,hg]
      exact p.weights.endpoint.symm
    have hz : ‖z t‖ ≤ (1+V) * weight T r r₀ ω t := by
      rcases le_total t (-T) with he | he
      · have hE : q l^C * amplitude (nextScale l) f (-T) ≤ ω := by
          rw [← hb,WaveVarying.base]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
            (StripWave.amplitude_pos hL _ _).le
        exact (u.early _ ⟨ht.1,he⟩).trans ((hE.trans (p.weights.low t)).trans
          (le_mul_of_one_le_left hw.le (le_add_of_nonneg_right hV)))
      simpa only [WaveVarying.lateWeight,hg,hb] using
        u.late_size hL hq hC hv t ⟨he,ht.2⟩
    refine (mul_le_mul (Real.exp_le_exp.mpr hρ) hz (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      (show Real.exp U*(1+V) ≤ q l/2 by linarith only [hQ]) hw.le) ?_
    exact le_of_eq (by ring)
  simp [fundamental,hk,modes_off z t k hk]

/-- r₁ on both closed windows for the actual Fourier coefficients of
the varying wave. The four integrated bounds use a single density,
with integral at most ε and zero output at the origin. -/
theorem r₁ (F : Front) (M U V : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ length α M l,
      ∀ {T f ω a C Λ : ℝ} {n₆ n₇ : ℕ} {lam B Bhat : ℝ → ℝ},
      Prices l (StripWave.mu (nextScale l)) T (f * StripWave.mu (nextScale l))
        (terminal (nextScale l)) ω n₆ n₇ →
      EvolutionPhysical.Slab a T (q l) Λ f lam B →
      (∀ s ∈ Icc a 0, |Bhat s - B s| ≤ epsilon l ^ 2) →
      ∀ {x v : J F} {X : ℝ → Weighted.Pair F} {z : ℝ → J F},
      Graph F ha h1 C (q l) (nextScale l) T a f lam B x v X z →
      0 < T → C + 1/5 ≤ n₆ → lo ≤ f → f ≤ U → ‖v‖ ≤ V →
      ∃ g, Mass g (epsilon l) ∧ ∀ k,
        Output l (StripWave.mu (nextScale l)) T (f * StripWave.mu (nextScale l))
          (terminal (nextScale l)) ω a k n₇ lam (analytic (q l) T f)
          (fun s => first ha h1 hd F (lam s * k) (B s) (Bhat s) (modes z s k))
          (fun _ => 0) (g k) := by
  filter_upwards [first_source ha h1 F M hlo 1,
    tendsto_q.eventually_ge_atTop (2*Real.exp U*(1+V)),eventually_gt_atTop 0]
      with l hh hQ hl
  obtain ⟨hd,hs⟩ := hh
  refine ⟨hd,?_⟩
  intro T f ω a C Λ n₆ n₇ lam B Bhat p w hb x v X z u hT hC hlf hf hv
  have hp := fundamental_mass.scale (show 0 ≤ epsilon l from (Real.exp_pos _).le)
  rw [mul_one] at hp
  refine ⟨_,hp,?_⟩
  intro k
  have hLam : ∀ t ∈ Icc a 0, lo ≤ lam t := by
    intro t ht
    exact hlf.trans (w.final.ge.trans (w.anti ht ⟨w.start_neg.le,le_rfl⟩ ht.2))
  exact hs p w.join.1 hLam hb (fundamental_mass.pos k)
    (fun s _ => modes_off z s k)
    (modes_envelope ha h1 p w u hT (Real.rpow_pos_of_pos hl _) hC hf hv hQ k)

end Wave

end Mass

section Continuity
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open GraphDuhamel (constant constant_norm)
open StripLinearLow (Raw tiny)
open StripTimes (q nextScale)

variable (hd : 8 ≤ d) {F : Front} {a k : ℝ}
  {lam B Bhat : ℝ → ℝ} {u : ℝ → J F}

theorem continuous_mean (F : Front) : Continuous (mean F) := by
  have hc : Isometry (constant F) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,constant_norm]
  rw [← hc.comp_continuous_iff]
  simp only [Function.comp_def,mean_eq]
  exact ContinuousLinearMap.continuous _

theorem discrepancy_continuous
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hk : k ≠ 0) :
    ContinuousOn (fun s => discrepancy ha h1 hd F (lam s * k)) (Icc a 0) := by
  have hc : ContinuousOn (fun s => lam s * k) (Icc a 0) := hLam.mul continuousOn_const
  have hx : ∀ s ∈ Icc a 0, 0 < |lam s * k| :=
    fun s hs => abs_pos.mpr (mul_ne_zero (hp s hs).ne' hk)
  exact ((SlowSymbol.symbol ha h1 hd F 1).continuous.comp_continuousOn hc).sub
    (((SlowSymbol.convolution F 1).continuous.comp_continuousOn
      (GraphFront.kernel_continuousOn ha h1 hx hc.abs)).sub continuousOn_const)

def origin : Window := ⟨0,by norm_num [Window]⟩

theorem singular_eval (κ : ℝ) :
    (singular α d κ : ℂ) =
      (SlowSymbol.kernel ha h1 hd κ - (kernel ha h1 |κ|).restrict Window) origin := by
  change (singular α d κ : ℂ) =
    (TruncatedFrequency.gamma α d κ : ℂ) - kernel ha h1 |κ| 0
  rw [singular, Complex.ofReal_sub, kernel_apply ha h1 (abs_nonneg _)]

include ha h1 hd in
theorem singular_continuous
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hk : k ≠ 0) :
    ContinuousOn (fun s => (singular α d (lam s * k) : ℂ)) (Icc a 0) := by
  have hc : ContinuousOn (fun s => lam s * k) (Icc a 0) := hLam.mul continuousOn_const
  have hx : ∀ s ∈ Icc a 0, 0 < |lam s * k| :=
    fun s hs => abs_pos.mpr (mul_ne_zero (hp s hs).ne' hk)
  have hc' := (SlowSymbol.kernel ha h1 hd).continuous.comp_continuousOn hc
  have hu := GraphFront.kernel_continuousOn ha h1 hx hc.abs
  have he : Continuous (fun K : C(Window,ℂ) => K origin) := continuous_eval_const _
  exact (he.comp_continuousOn (hc'.sub hu)).congr fun s _ => singular_eval ha h1 hd _

include ha h1 hd in
theorem rank_continuous
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hk : k ≠ 0) (hu : ContinuousOn u (Icc a 0)) :
    ContinuousOn (fun s => rank F (lam s * k) (u s) (α := α) (d := d)) (Icc a 0) :=
  (singular_continuous ha h1 hd hLam hp hk).mul ((continuous_mean F).comp_continuousOn hu)

theorem remainder_continuous
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hk : k ≠ 0) (hu : ContinuousOn u (Icc a 0)) :
    ContinuousOn (fun s => remainder ha h1 hd F (lam s * k) (u s)) (Icc a 0) := by
  refine ContinuousOn.congr (((discrepancy_continuous ha h1 hd hLam hp hk).clm_apply hu).sub
    ((constant F).continuous.comp_continuousOn (rank_continuous ha h1 hd hLam hp hk hu))) ?_
  intro s _
  change _ = discrepancy ha h1 hd F (lam s * k) (u s) - constant F _
  rw [split,add_sub_cancel_right]

theorem first_continuous
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hB : ContinuousOn B (Icc a 0)) (hhat : ContinuousOn Bhat (Icc a 0))
    (hk : k ≠ 0) (hu : ContinuousOn u (Icc a 0)) :
    ContinuousOn (fun s => first ha h1 hd F (lam s * k) (B s) (Bhat s) (u s))
      (Icc a 0) :=
  ((discrepancy_continuous ha h1 hd hLam hp hk).clm_apply hu).add
    ((Complex.continuous_ofReal.comp_continuousOn (hB.sub hhat)).smul
      ((prodCLM (both F) 1 (axis F 1)).continuous.comp_continuousOn hu))


variable {l μ T h r₀ ω g : ℝ} {n₇ : ℕ} {ρ : ℝ → ℝ}

theorem Output.T₂_raw
    (H : Output l μ T h r₀ ω a k n₇ lam ρ
      (fun s => remainder ha h1 hd F (lam s * k) (u s))
      (fun s => rank F (lam s * k) (u s) (α := α) (d := d)) g)
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hk : k ≠ 0) (hu : ContinuousOn u (Icc a 0)) :
    Raw (q l) μ a T h r₀ ω (tiny (nextScale l)) |k| g g lam ρ
      (fun s => remainder ha h1 hd F (lam s * k) (u s))
      (fun s => rank F (lam s * k) (u s) (α := α) (d := d)) :=
  H.raw ((remainder_continuous ha h1 hd hLam hp hk hu).aestronglyMeasurable measurableSet_Icc)
    ((rank_continuous ha h1 hd hLam hp hk hu).aestronglyMeasurable measurableSet_Icc)

theorem Output.r₁_raw
    (H : Output l μ T h r₀ ω a k n₇ lam ρ
      (fun s => first ha h1 hd F (lam s * k) (B s) (Bhat s) (u s)) (fun _ => 0) g)
    (hLam : ContinuousOn lam (Icc a 0)) (hp : ∀ s ∈ Icc a 0, 0 < lam s)
    (hB : ContinuousOn B (Icc a 0)) (hhat : ContinuousOn Bhat (Icc a 0))
    (hk : k ≠ 0) (hu : ContinuousOn u (Icc a 0)) :
    Raw (q l) μ a T h r₀ ω (tiny (nextScale l)) |k| g g lam ρ
      (fun s => first ha h1 hd F (lam s * k) (B s) (Bhat s) (u s)) (fun _ => 0) :=
  H.raw ((first_continuous ha h1 hd hLam hp hB hhat hk hu).aestronglyMeasurable measurableSet_Icc)
    aestronglyMeasurable_const

/-- In the exterior problem b* is continuous by the moving-frame
formula and v is the continuous speed. This quotient uses b* itself,
not the Lipschitz approximant. -/
theorem physical_hat_continuous {t T : ℝ} {v bstar : ℝ → ℝ}
    (D : TimeChange.Change t T v) (hv : ContinuousOn v (Icc t T))
    (hb : ContinuousOn bstar (Icc t T)) :
    ContinuousOn ((fun r => bstar r / v r) ∘ TimeChange.physical t T v)
      (TimeChange.span t T v) :=
  (hb.div hv (fun r hr => (D.pos r hr).ne')).comp D.lipschitz.choose_spec.continuousOn D.back

theorem modes_continuous (hu : ContinuousOn u (Icc a 0)) (k : ℝ) :
    ContinuousOn (fun s => WaveVarying.modes u s k) (Icc a 0) := by
  by_cases h₁ : k = 1
  · simp only [WaveVarying.modes,ite_eq_left h₁]
    exact hu
  by_cases h₂ : k = -1
  · simp only [WaveVarying.modes,ite_eq_right h₁,ite_eq_left h₂]
    exact (GraphNegative.jet (both F) 1).continuous.comp_continuousOn hu
  simp only [WaveVarying.modes,ite_eq_right h₁,ite_eq_right h₂]
  exact continuousOn_const

end Continuity

end Gsqg.SourceCutoff
