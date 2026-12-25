module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute radius of the nonlinear wave (nl:N6b)

A and B are nonnegative projected norms, starting at degree two.
The truncation with N terms therefore ends at degree N+1. The constant
in the radius depends on the first-order estimates and the coefficient
of the top derivative only. Lower-order terms can have arbitrary costs
depending on derivative order.
-/

noncomputable section
namespace Gsqg.WaveRadius

open Filter Finset

/-- Absolute norm of the tail through degree N+1. -/
def trunc (u : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, r ^ (n+2) * u n

def total (a : ℝ) (A B : ℕ → ℝ) (r : ℝ) (N : ℕ) :=
  a*r + trunc A r N + trunc B r N

/-- Both inequalities in (nl:N6b), including summability. The degree-two
term of the resonant sum vanishes by the quadratic selection rule. -/
structure Bound (A B : ℕ → ℝ) (μ r C : ℝ) : Prop where
  resonant : Summable (fun n : ℕ => r^(n+2) * A n) ∧
    (∑' n : ℕ, r^(n+2) * A n) ≤ C * (μ ^ 2)⁻¹ * r^3
  outer : Summable (fun n : ℕ => r^(n+2) * B n) ∧
    (∑' n : ℕ, r^(n+2) * B n) ≤ C * r^2

section First

variable {μ r a C K D X : ℝ} {A B : ℕ → ℝ}

/-- Uniform arity majorant for any fixed polynomial loss. -/
def arityCost (k d : ℕ) :=
  (32 : ℝ)^d * ∑' i : ℕ, (i : ℝ)^k * (1/4 : ℝ)^i

theorem arityCost_nonneg (k d : ℕ) : 0 ≤ arityCost k d :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

theorem arity (k d N : ℕ) (h0 : 0 ≤ X) (h1 : X ≤ 1/32) :
    (∑ i ∈ Finset.Icc d N, (i:ℝ)^k * 8^i * X^i) ≤ arityCost k d * X^d := by
  have hs : Summable (fun i : ℕ => (i : ℝ)^k * (1/4 : ℝ)^i) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  unfold arityCost
  have hu := hs.sum_le_tsum (Finset.Icc d N) (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num : (0:ℝ) ≤ 32) d))
    (pow_nonneg h0 d))
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hi).1
  have hj := pow_le_pow_left₀ h0 h1 j
  rw [pow_add X]
  calc
    _ ≤ ((d+j : ℕ) : ℝ)^k * 8^(d+j) * (X^d * (1/32 : ℝ)^j) := by gcongr
    _ = _ := by
      rw [pow_add (8:ℝ),pow_add (1/4 : ℝ)]
      have h8 : (8:ℝ)^d = 32^d * (1/4 : ℝ)^d := by rw [← mul_pow]; norm_num
      have h4 : (1/4 : ℝ)^j = 8^j * (1/32 : ℝ)^j := by rw [← mul_pow]; norm_num
      rw [h8,h4]
      ring

@[simp] theorem trunc_zero (A : ℕ → ℝ) (r : ℝ) : trunc A r 0 = 0 := by
  simp [trunc]

theorem trunc_nonneg (ha : ∀ n, 0 ≤ A n) (hr : 0 ≤ r) (N : ℕ) : 0 ≤ trunc A r N :=
  Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hr _) (ha i)

theorem total_nonneg (ha : 0 ≤ a) (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
    (hr : 0 ≤ r) (N : ℕ) : 0 ≤ total a A B r N :=
  add_nonneg (add_nonneg (mul_nonneg ha hr) (trunc_nonneg hA hr N)) (trunc_nonneg hB hr N)

theorem trunc_add (A B : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    trunc (fun n => A n + B n) r N = trunc A r N + trunc B r N := by
  simp [trunc,mul_add,Finset.sum_add_distrib]

theorem series_of_trunc (hr : 0 ≤ r) (hA : ∀ n, 0 ≤ A n) (h : ∀ N, trunc A r N ≤ K) :
    Summable (fun n : ℕ => r^(n+2) * A n) ∧ (∑' n : ℕ, r^(n+2) * A n) ≤ K := by
  have hs : Summable (fun n : ℕ => r^(n+2) * A n) :=
    summable_of_sum_range_le (fun n => mul_nonneg (pow_nonneg hr _) (hA n)) h
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (.of_forall h)⟩

theorem of_trunc (hr : 0 ≤ r) (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
    (h : ∀ N, trunc A r N ≤ C * (μ ^ 2)⁻¹ * r^3 ∧ trunc B r N ≤ C * r^2) :
    Bound A B μ r C :=
  ⟨series_of_trunc hr hA fun N => (h N).1,series_of_trunc hr hB fun N => (h N).2⟩

theorem sum_of_total (h : Bound A B μ r C) (hk : ∀ N, total a A B r N ≤ K) :
    a*r + (∑' n : ℕ, r^(n+2) * A n) + (∑' n : ℕ, r^(n+2) * B n) ≤ K :=
  le_of_tendsto ((tendsto_const_nhds.add h.resonant.1.hasSum.tendsto_sum_nat).add
    h.outer.1.hasSum.tendsto_sum_nat) (.of_forall hk)

/-- Finite first-order inequalities obtained by the two arity estimates.
The product X·β includes both the mixed and the outer quadratic term.
There is no quadratic first-harmonic self-interaction. -/
structure Low (a μ r D : ℝ) (A B : ℕ → ℝ) : Prop where
  first : a ∈ Set.Icc 1 D
  nonnegA : ∀ n, 0 ≤ A n
  nonnegB : ∀ n, 0 ≤ B n
  stepB : ∀ N, total a A B r N ≤ 1/32 →
    trunc B r (N+1) ≤ D * (total a A B r N)^2
  stepA : ∀ N, total a A B r N ≤ 1/32 →
    trunc A r (N+1) ≤ D * (μ^2)⁻¹ * (total a A B r N * trunc B r N + (total a A B r N)^3)

def outerCost (D : ℝ) := D * (3 * D)^2

def resonantCost (D : ℝ) := D * (3 * D * outerCost D + (3 * D)^3)

/-- A single radius for every derivative order. -/
def radius (D : ℝ) :=
  (1 + outerCost D + resonantCost D + 96 * D + 2 * D^2)⁻¹

theorem outerCost_nonneg (hD : 0 ≤ D) : 0 ≤ outerCost D := by
  unfold outerCost
  positivity

theorem resonantCost_nonneg (hD : 0 ≤ D) : 0 ≤ resonantCost D := by
  unfold resonantCost outerCost
  positivity

theorem radius_mem (hD : 0 ≤ D) : radius D ∈ Set.Ioc 0 1 := by
  have hb := outerCost_nonneg hD
  have ha := resonantCost_nonneg hD
  constructor
  · unfold radius
    positivity
  · apply inv_le_one_of_one_le₀
    nlinarith

/-- Consequences of r ≤ c_* μ used in both inductions. -/
structure Small (D μ r : ℝ) : Prop where
  nonneg : 0 ≤ r
  pos : 0 < μ
  r_le : r ≤ μ
  unit : r ≤ 1
  quadratic : outerCost D * r ≤ 1
  cubic : resonantCost D * r ≤ μ
  size : 3 * D * r ≤ 1/32
  absorb : D^2 * r ≤ 1/2

theorem small (hD : 0 ≤ D) (hμ : μ ∈ Set.Ioc 0 1) (hr : r ∈ Set.Icc 0 (radius D * μ)) :
    Small D μ r := by
  have hb := outerCost_nonneg hD
  have ha := resonantCost_nonneg hD
  have hp : 0 < 1 + outerCost D + resonantCost D + 96 * D + 2 * D^2 := by positivity
  have h := (le_inv_mul_iff₀ hp).mp hr.2
  have h₀ := hr.1
  have h₁ := hμ.2
  have h₂ := mul_nonneg hb h₀
  have h₃ := mul_nonneg ha h₀
  have h₄ := mul_nonneg hD h₀
  have h₅ := mul_nonneg (sq_nonneg D) h₀
  exact ⟨h₀,hμ.1,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem Small.scale (h : Small D μ r) (he : K * r ≤ μ) :
    K * (μ^2)⁻¹ * r^3 ≤ r := by
  rw [show K * (μ^2)⁻¹ * r^3 = (K*r) * r * r / μ^2 by ring]
  have hm := h.pos
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ μ * μ * r := mul_le_mul_of_nonneg_right
      (mul_le_mul he h.r_le h.nonneg h.pos.le) h.nonneg
    _ = _ := by ring

theorem Small.cubic_le (h : Small D μ r) : (μ^2)⁻¹ * r^3 ≤ r := by
  simpa only [one_mul] using h.scale (K := 1) (by simpa using h.r_le)

theorem Small.square_le (h : Small D μ r) : r^2 ≤ r := by
  rw [sq]
  exact mul_le_of_le_one_left h.nonneg h.unit

theorem Low.total_of_bounds (h : Low a μ r D A B) (hs : Small D μ r)
    {N : ℕ} (hA : trunc A r N ≤ resonantCost D * (μ^2)⁻¹ * r^3)
    (hB : trunc B r N ≤ outerCost D * r^2) :
    total a A B r N ≤ 3*a*r ∧ 3*a*r ≤ 3*D*r ∧ 3*D*r ≤ 1/32 := by
  have ha := hA.trans (hs.scale hs.cubic)
  have hb : trunc B r N ≤ r := by
    rw [sq,← mul_assoc] at hB
    exact hB.trans (mul_le_of_le_one_left hs.nonneg hs.quadratic)
  refine ⟨?_,?_,hs.size⟩
  · unfold total
    linarith [mul_le_mul_of_nonneg_right h.first.1 hs.nonneg]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.first.2 (by norm_num)) hs.nonneg

/-- Simultaneous induction, retaining the cubic estimate even before
the infinite sum has been shown to exist. -/
theorem Low.claim (h : Low a μ r D A B) (hs : Small D μ r) (N : ℕ) :
    trunc A r N ≤ resonantCost D * (μ^2)⁻¹ * r^3 ∧
    trunc B r N ≤ outerCost D * r^2 := by
  have hD := zero_le_one.trans (h.first.1.trans h.first.2)
  have hB := outerCost_nonneg hD
  have hA := resonantCost_nonneg hD
  have hr := hs.nonneg
  induction N with
  | zero =>
    rw [trunc_zero,trunc_zero]
    constructor <;> positivity
  | succ N ih =>
    obtain ⟨hx,hm,hn⟩ := h.total_of_bounds hs ih.1 ih.2
    have h0 := total_nonneg (zero_le_one.trans h.first.1) h.nonnegA h.nonnegB hr N
    have h1 := trunc_nonneg h.nonnegB hr N
    have hX := hx.trans hm
    have hsmall := hX.trans hn
    constructor
    · refine (h.stepA N hsmall).trans ?_
      calc
        _ ≤ D * (μ^2)⁻¹ * (3*D*r * (outerCost D * r^2) + (3*D*r)^3) := by
          have hβ := ih.2
          gcongr
        _ = _ := by unfold resonantCost; ring
    · refine (h.stepB N hsmall).trans ?_
      calc
        _ ≤ D * (3*D*r)^2 := by gcongr
        _ = _ := by unfold outerCost; ring

def lowCost (D : ℝ) := max (resonantCost D) (outerCost D)

theorem Low.bound (h : Low a μ r D A B) (hs : Small D μ r) :
    Bound A B μ r (lowCost D) := by
  apply of_trunc hs.nonneg h.nonnegA h.nonnegB
  intro N
  obtain ⟨ha,hb⟩ := h.claim hs N
  have hr := hs.nonneg
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)),
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem Low.size (h : Low a μ r D A B) (hs : Small D μ r) (N : ℕ) :
    total a A B r N ≤ 3*a*r ∧ total a A B r N ≤ 1/32 := by
  obtain ⟨ha,hb⟩ := h.claim hs N
  obtain ⟨hx,hm,hn⟩ := h.total_of_bounds hs ha hb
  exact ⟨hx,hx.trans (hm.trans hn)⟩

theorem Low.converges (h : Low a μ r D A B) (hμ : μ ∈ Set.Ioc 0 1)
    (hr : r ∈ Set.Icc 0 (radius D * μ)) :
    Bound A B μ r (lowCost D) ∧
    a*r + (∑' n : ℕ, r^(n+2) * A n) + (∑' n : ℕ, r^(n+2) * B n) ≤ 3*a*r ∧
    3*a*r ≤ 1/32 := by
  have hs := small (zero_le_one.trans (h.first.1.trans h.first.2)) hμ hr
  have hb := h.bound hs
  exact ⟨hb,sum_of_total hb (fun N => (h.size hs N).1),
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.first.2 (by norm_num)) hr.1).trans
      hs.size⟩

end First

/-! ## Higher derivatives

Order m denotes the norm with m+1 derivatives. The arrays P m N and Q m N
are the projected and full nonlinear source norms obtained using only
degrees ≤ N+1 of the input. C m K is allowed to depend on the order m
and the lower-order bound K. D in the two leading terms is independent of
both. All inequalities refer to finite truncations.
-/

section Higher

variable {μ r D K : ℝ} {a : ℕ → ℝ} {A B P Q : ℕ → ℕ → ℝ} {C : ℕ → ℝ → ℝ}

structure Estimates (a : ℕ → ℝ) (A B P Q : ℕ → ℕ → ℝ) (μ r D : ℝ)
    (C : ℕ → ℝ → ℝ) : Prop where
  low : Low (a 0) μ r D (A 0) (B 0)
  nonnegA : ∀ m n, 0 ≤ A m n
  nonnegB : ∀ m n, 0 ≤ B m n
  first : ∀ m, a (m+1) ≤ C (m+1) 0
  quad : ∀ N, total (a 0) (A 0) (B 0) r N ≤ 1/32 →
    Q 0 N ≤ D * (total (a 0) (A 0) (B 0) r N)^2
  tame : ∀ m K N, 0 ≤ K → total (a 0) (A 0) (B 0) r N ≤ 1/32 →
    total (a m) (A m) (B m) r N ≤ K*r →
    Q (m+1) N ≤ D*r * total (a (m+1)) (A (m+1)) (B (m+1)) r N + C (m+1) K * r^2
  cubic : ∀ m K N, 0 ≤ K → total (a 0) (A 0) (B 0) r N ≤ 1/32 →
    total (a m) (A m) (B m) r N ≤ K*r → trunc (B m) r N ≤ K*r^2 →
    P m N ≤ C m K * r^3
  resolvent : ∀ m N, total (a (m+1)) (A (m+1)) (B (m+1)) r (N+1) ≤
    a (m+1)*r + D * Q (m+1) N + C (m+1) 0 * (Q m N + (μ^2)⁻¹ * P m N)
  outer : ∀ m N, trunc (B (m+1)) r (N+1) ≤ C (m+1) 0 * Q (m+1) N
  resonant : ∀ m N, trunc (A (m+1)) r (N+1) ≤ C (m+1) 0 * (μ^2)⁻¹ * P (m+1) N

/-- Simultaneous bounds maintained by induction on the number of derivatives. -/
structure Level (a : ℕ → ℝ) (A B Q : ℕ → ℕ → ℝ) (μ r : ℝ) (m : ℕ) (K : ℝ) : Prop where
  size : ∀ N, total (a m) (A m) (B m) r N ≤ K*r
  source : ∀ N, Q m N ≤ K*r^2
  outer : ∀ N, trunc (B m) r N ≤ K*r^2
  resonant : ∀ N, trunc (A m) r N ≤ K*(μ^2)⁻¹*r^3

def baseCost (D : ℝ) := 3*D + outerCost D + resonantCost D

theorem Estimates.zero (h : Estimates a A B P Q μ r D C) (hs : Small D μ r) :
    Level a A B Q μ r 0 (baseCost D) := by
  have hD := zero_le_one.trans (h.low.first.1.trans h.low.first.2)
  have hB := outerCost_nonneg hD
  have hA := resonantCost_nonneg hD
  have hr := hs.nonneg
  have h₁ : 3*D ≤ baseCost D := by unfold baseCost; linarith
  have h₂ : outerCost D ≤ baseCost D := by unfold baseCost; linarith
  have h₃ : resonantCost D ≤ baseCost D := by unfold baseCost; linarith
  have h₄ (N : ℕ) : total (a 0) (A 0) (B 0) r N ≤ 3*D*r :=
    (h.low.size hs N).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.low.first.2 (by norm_num)) hr)
  constructor
  · exact fun N => (h₄ N).trans (mul_le_mul_of_nonneg_right h₁ hr)
  · intro N
    have hX := total_nonneg (zero_le_one.trans h.low.first.1)
      h.low.nonnegA h.low.nonnegB hr N
    apply (h.quad N (h.low.size hs N).2).trans
    calc
      _ ≤ D * (3*D*r)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX (h₄ N) _) hD
      _ = outerCost D * r^2 := by unfold outerCost; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
  · exact fun N => (h.low.claim hs N).2.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · exact fun N => (h.low.claim hs N).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity))

/-- This is where uniformity of the radius in m matters. The
coefficient D²r is absorbed before any higher-order cost is used. -/
private theorem absorb_step {Y F G H : ℝ} (hs : Small D μ r)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hF : 0 ≤ F) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hY : 0 ≤ Y) (hy : F + D*G + F*(K+H) ≤ Y / 2) :
    F*r + D*(D*r*(Y*r) + G*r^2) + F*(K*r^2 + (μ^2)⁻¹ * (H*r^3)) ≤ Y*r := by
  have hr := hs.nonneg
  calc
    _ = D^2*r*(Y*r) + F*r + D*G*r^2 + F*K*r^2 + F*H*((μ^2)⁻¹*r^3) := by ring
    _ ≤ (1/2)*(Y*r) + F*r + D*G*r + F*K*r + F*H*r := by
      have hc := hs.cubic_le
      have hq := hs.square_le
      have ha := hs.absorb
      gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hy hr]

variable (h : Estimates a A B P Q μ r D C) (hs : Small D μ r)
    (hC : ∀ m k, 0 ≤ k → 0 ≤ C m k)
    {m : ℕ} (hK : 0 ≤ K) (level : Level a A B Q μ r m K)

include h hs hC hK level in
theorem next_total {Y : ℝ} (hY : 0 ≤ Y)
    (hy : C (m+1) 0 + D*C (m+1) K + C (m+1) 0 * (K+C m K) ≤ Y/2) (N : ℕ) :
    total (a (m+1)) (A (m+1)) (B (m+1)) r N ≤ Y*r := by
  have hD := zero_le_one.trans (h.low.first.1.trans h.low.first.2)
  have hF := hC (m+1) 0 le_rfl
  have hG := hC (m+1) K hK
  have hH := hC m K hK
  have hr := hs.nonneg
  induction N with
  | zero =>
    simp only [total,trunc_zero,add_zero]
    refine mul_le_mul_of_nonneg_right ((h.first m).trans ?_) hr
    linarith [mul_nonneg hD hG, mul_nonneg hF (add_nonneg hK hH)]
  | succ N ih =>
    have h0 := (h.low.size hs N).2
    have hP := h.cubic m K N hK h0 (level.size N) (level.outer N)
    have hQ := h.tame m K N hK h0 (level.size N)
    apply (h.resolvent m N).trans
    apply le_trans _ (absorb_step hs hD hK hF hG hH hY hy)
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (h.first m) hr)
      (mul_le_mul_of_nonneg_left (hQ.trans ?_) hD))
      (mul_le_mul_of_nonneg_left (add_le_add (level.source N)
        (mul_le_mul_of_nonneg_left hP (by positivity))) hF)
    exact add_le_add (mul_le_mul_of_nonneg_left ih (mul_nonneg hD hr)) le_rfl

include h hs hC hK level in
theorem next_level {Y Z : ℝ} (hY : 0 ≤ Y)
    (hy : C (m+1) 0 + D*C (m+1) K + C (m+1) 0 * (K+C m K) ≤ Y/2)
    (hz : Y + (D*Y+C (m+1) K) + C (m+1) 0*(D*Y+C (m+1) K) ≤ Z) :
    Level a A B Q μ r (m+1) (Z + C (m+1) 0 * C (m+1) Z) := by
  have hD := zero_le_one.trans (h.low.first.1.trans h.low.first.2)
  have hF := hC (m+1) 0 le_rfl
  have hG := hC (m+1) K hK
  have hr := hs.nonneg
  have hE : 0 ≤ D*Y+C (m+1) K := by positivity
  have hFE := mul_nonneg hF hE
  have hZ : 0 ≤ Z := by linarith
  have hcost := mul_nonneg hF (hC (m+1) Z hZ)
  have ht := next_total h hs hC hK level hY hy
  have hq (N : ℕ) : Q (m+1) N ≤ (D*Y+C (m+1) K)*r^2 := by
    apply (h.tame m K N hK (h.low.size hs N).2 (level.size N)).trans
    calc
      _ ≤ D*r*(Y*r) + C (m+1) K * r^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (ht N) (mul_nonneg hD hr)) le_rfl
      _ = _ := by ring
  have hb (N : ℕ) : trunc (B (m+1)) r N ≤ Z*r^2 := by
    cases N with
    | zero => rw [trunc_zero]; positivity
    | succ N =>
      apply (h.outer m N).trans
      apply (mul_le_mul_of_nonneg_left (hq N) hF).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  constructor
  · exact fun N => (ht N).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  · exact fun N => (hq N).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · exact fun N => (hb N).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · intro N
    cases N with
    | zero => rw [trunc_zero]; positivity
    | succ N =>
      have hp := h.cubic (m+1) Z N hZ (h.low.size hs N).2
        ((ht N).trans (mul_le_mul_of_nonneg_right (by linarith) hr)) (hb N)
      apply (h.resonant m N).trans
      apply (mul_le_mul_of_nonneg_left hp (mul_nonneg hF (by positivity))).trans
      have hn : 0 ≤ Z*(μ^2)⁻¹*r^3 := by positivity
      linarith

/-- The constants are chosen before μ, r, the eigenvector and all the
wave coefficients. In particular there is just one radius for every m. -/
theorem uniform_level (hD : 0 ≤ D) (hc : ∀ m k, 0 ≤ k → 0 ≤ C m k) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a A B P Q μ r}, Estimates a A B P Q μ r D C →
      Small D μ r → Level a A B Q μ r m K := by
  induction m with
  | zero =>
    have hB := outerCost_nonneg hD
    have hA := resonantCost_nonneg hD
    exact ⟨baseCost D, by unfold baseCost; positivity,fun h hs => h.zero hs⟩
  | succ m ih =>
    obtain ⟨K,hK,hI⟩ := ih
    let Y := 2*(C (m+1) 0 + D*C (m+1) K + C (m+1) 0*(K+C m K))
    let Z := Y + (D*Y+C (m+1) K) + C (m+1) 0*(D*Y+C (m+1) K)
    have hF := hc (m+1) 0 le_rfl
    have hG := hc (m+1) K hK
    have hH := hc m K hK
    have hY : 0 ≤ Y := by unfold Y; positivity
    have hZ : 0 ≤ Z := by unfold Z; positivity
    have hJ := hc (m+1) Z hZ
    refine ⟨Z + C (m+1) 0 * C (m+1) Z,by positivity,?_⟩
    intro a A B P Q μ r h hs
    exact next_level h hs hc hK (hI h hs) hY (by unfold Y; linarith) le_rfl

/-- Proposition 3.18(b), from finite tame and resolvent inequalities. -/
theorem nl_N6b (hD : 0 ≤ D) (hc : ∀ m k, 0 ≤ k → 0 ≤ C m k) :
    radius D ∈ Set.Ioc 0 1 ∧ ∀ m, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a A B P Q μ r}, Estimates a A B P Q μ r D C → μ ∈ Set.Ioc 0 1 →
      r ∈ Set.Icc 0 (radius D * μ) → Bound (A m) (B m) μ r K := by
  refine ⟨radius_mem hD,fun m => ?_⟩
  obtain ⟨K,hK,hI⟩ := uniform_level hD hc m
  refine ⟨K,hK,?_⟩
  intro a A B P Q μ r h hm hr
  have hh := hI h (small hD hm hr)
  exact of_trunc hr.1 (h.nonnegA m) (h.nonnegB m) fun N => ⟨hh.resonant N,hh.outer N⟩

end Higher


section Tame

/-- A fixed number of missing small factors costs a constant, even
when the arity is less than that number. -/
theorem lost_arity (k d : ℕ) (I : Finset ℕ) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1/32) :
    (∑ i ∈ I, (i:ℝ)^k * 8^i * X^(i-d)) ≤ arityCost k d := by
  have hs : Summable (fun i : ℕ => (i : ℝ)^k * (1/4 : ℝ)^i) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)
  have hu := hs.sum_le_tsum I (fun _ _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num : (0:ℝ) ≤ 32) d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw : X^(i-d) ≤ 32^d * (1/32 : ℝ)^i := by
    calc
      _ ≤ (1/32 : ℝ)^(i-d) := pow_le_pow_left₀ h0 h1 _
      _ = 32^d * (1/32 : ℝ)^(d+(i-d)) := by
        rw [pow_add,← mul_assoc,← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  calc
    _ ≤ (i:ℝ)^k * 8^i * (32^d * (1/32 : ℝ)^i) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by rw [show (1/4 : ℝ) = 8*(1/32) by norm_num,mul_pow]; ring

/-- The coefficient of the highest derivative in (nl:Qm) contains
no derivative-order constant. For that application take k = 3. -/
theorem derivative_arity (k N : ℕ) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1/32) :
    (∑ i ∈ Finset.Icc 2 N, (i:ℝ)^k * 8^i * X^(i-1)) ≤ arityCost k 2 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lost_arity k 2 (Finset.Icc 2 N) h0 h1) h0)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Finset.mem_Icc.mp hi).1
  rw [mul_assoc ((i:ℝ)^k * 8^i),← pow_succ,show i-2+1 = i-1 by omega]

/-- At least d factors are charged at size Y, while the possible m
marked factors cost at most (1+Y)^m. This works also for d = 3 in
the cubic first-mode bound. -/
theorem mixed_power {i s d m : ℕ} (hi : d ≤ i) (hs : s ≤ min m i)
    {X Y : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) (hy : X ≤ Y) :
    Y^s * X^(i-s) ≤ (1+Y)^m * Y^d * X^(i-(d+m)) := by
  have hY := h0.trans hy
  have hm := le_trans hs (min_le_left _ _)
  have hv := le_trans hs (min_le_right _ _)
  rcases le_total s d with hsd | hds
  · calc
      _ = Y^s * X^(d-s) * X^(i-d) := by
        rw [mul_assoc,← pow_add,show d-s+(i-d) = i-s by omega]
      _ ≤ Y^s * Y^(d-s) * X^(i-(d+m)) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hy _) (by positivity))
        (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_add, Nat.add_sub_of_le hsd]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) (by positivity)
  · have he : Y^(s-d) ≤ (1+Y)^m :=
      (pow_le_pow_left₀ hY (by linarith : Y ≤ 1+Y) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    rw [show Y^s = Y^(s-d) * Y^d by rw [← pow_add, Nat.sub_add_cancel hds]]
    exact mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity))
      (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity) (by positivity)

/-- Summing the lower-order factors in the tame estimate after bounding
the subset counts by a fixed polynomial in i. -/
theorem mixed_arity (k d m N : ℕ) (s : ℕ → ℕ) (hs : ∀ i, s i ≤ min m i)
    {X Y : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1/32) (hYX : X ≤ Y) :
    (∑ i ∈ Finset.Icc d N, (i:ℝ)^k * 8^i * (Y^(s i) * X^(i-s i))) ≤
    arityCost k (d+m) * (1+Y)^m * Y^d := by
  have hY := h0.trans hYX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (lost_arity k (d+m) (Finset.Icc d N) h0 h1) (by positivity))
    (by positivity))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hm := mixed_power (Finset.mem_Icc.mp hi).1 (hs i) h0 (by linarith) hYX
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (i:ℝ)^k * 8^i)).trans_eq (by ring)

end Tame

end Gsqg.WaveRadius
