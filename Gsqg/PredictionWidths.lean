module

public import Gsqg.PredictionTest
public import Gsqg.OldWidths

@[expose] public section

/-!
# The auxiliary radii in the induction test

A preceding matrix test records a plateau up to the mask radius. In the
moment estimate use half that radius for the older strips and the full mask
radius for the new strip. This is achieved by taking γ/2 and doubling the
last width only inside that estimate. No physical strip parameter is changed.
-/

noncomputable section
namespace Gsqg.PredictionWidths
open Set Real Filter StripSource StripSpace StripSpace.Parameters OldWidths
open MovingFrame StripMatrix StripMap Outer
open scoped NNReal

variable {a : Parameters} {T γ : ℝ} {x : a.space} {v : Family a T}
  {n : ℕ} {δ : Icc 0 T → ℕ → ℝ}

/-- Inputs at their physical widths. The factor two in separation follows
from the exponential width comparison and γ ≤ 1/2. -/
structure Physical (a : Parameters) (x : a.space) (γ : ℝ) (δ : Icc 0 T → ℕ → ℝ) : Prop where
  positive : ∀ t i, 0 < δ t i
  first : ∀ t, γ * δ t 0 ≤ 1
  separated : ∀ t i, 2 * δ t (i+1) ≤ δ t i
  rate : ∀ t i, a.amplitude x i * (δ t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i

def adjusted (δ : Icc 0 T → ℕ → ℝ) (n : ℕ) (t : Icc 0 T) (i : ℕ) : ℝ :=
  if i ≤ n then δ t i else 2*δ t i

theorem adjusted_old (t : Icc 0 T) {i : ℕ} (hi : i ≤ n) :
    adjusted δ n t i = δ t i := ite_eq_left hi

theorem adjusted_new (t : Icc 0 T) :
    γ/2 * adjusted δ n t (n+1) = γ * δ t (n+1) := by
  rw [adjusted,ite_eq_right (by omega : ¬ n+1 ≤ n)]
  ring

theorem adjusted_positive (h : Physical a x γ δ) (t : Icc 0 T) (i : ℕ) :
    0 < adjusted δ n t i := by
  have hpos := h.positive t i
  unfold adjusted
  split <;> positivity

theorem adjusted_first (h : Physical a x γ δ) (t : Icc 0 T) :
    γ/2 * adjusted δ n t 0 < π/2 := by
  rw [adjusted_old t (Nat.zero_le _)]
  linarith [h.first t,Real.two_le_pi]

theorem adjusted_mono (h : Physical a x γ δ) (t : Icc 0 T) (i : ℕ) (hi : i < n+1) :
    adjusted δ n t (i+1) ≤ adjusted δ n t i := by
  rw [adjusted_old t (Nat.le_of_lt_succ hi),adjusted]
  split
  · linarith [h.separated t i,h.positive t (i+1)]
  · exact h.separated t i

theorem adjusted_rate (hα : 0 < a.α) (hd : StripData.Conclusions a)
    (h : Physical a x γ δ) (t : Icc 0 T) (i : ℕ) :
    a.amplitude x i * (adjusted δ n t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i := by
  have hle : δ t i ≤ adjusted δ n t i := by
    unfold adjusted
    split
    · exact le_rfl
    · linarith [h.positive t i]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (h.positive t i) hle
    (neg_nonpos.mpr hα.le)) (hd.amplitudes x i).le).trans (h.rate t i)

theorem adjusted_plateau (P : ℕ → Prediction a T) {ha : 0 < a.α} {h1 : a.α < 1}
    {hd : StripData.Conclusions a}
    (hR : ∀ i ≤ n, ∀ t, (P i).radius.val (x,t) = γ * δ t i)
    (hold : ∀ i ≤ n, (P i).Tests v i ha h1 hd x)
    (hnew : ∀ t z, Kernel.radius z < 2*(γ*δ t (n+1)) → v.strip (n+1) (x,t) z = 1) :
    ∀ t i, i ≤ n+1 → ∀ z, Kernel.radius z < 2*(γ/2*adjusted δ n t i) →
      v.strip i (x,t) z = 1 := by
  intro t i hi z hz
  rcases Nat.eq_or_lt_of_le hi with he|he
  · subst i
    rw [adjusted_new] at hz
    exact hnew t z hz
  · have hm := Nat.le_of_lt_succ he
    rw [adjusted_old t hm] at hz
    exact test_plateau (hold i hm) t (hR i hm t) hz

/-- Obtain all numerical premises for the auxiliary widths from the real
projected frame lengths and the fixed datum. -/
theorem physical {α d C c : ℝ} (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (hd : 0 < d) (hC : 1 ≤ C) (CN : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ {o : Outputs a c C} (_ : Ready a c C) {x : a.enlarge.space}, Matches o x →
    ∀ {M : ℕ → ℝ → Mat} (F : ∀ i, Frame (b^40) (M i)),
    (∀ i, M1 c C b i (F i)) →
    (∀ i t, t ∈ Icc 0 (b^40) → (F i).g t / 2 ≤ (F (i+1)).g t) →
    (∀ i, o.stretch x i = (F i).g (b^40)) → γ * a.δ ≤ 1 →
    Physical a.enlarge x γ (fun t : Icc 0 (b^40) ↦ physicalWidth F a.δ t) := by
  filter_upwards [OldWidths.widths hα h1 hγ (by linarith) hd hC CN] with b hw
  intro a he hL N lam hN hN' hlam hδ o hr x hx M F hF hstep hstretch hsmall
  subst α
  have hδ₀ := div_pos (hd.trans_le hlam) hN
  have hg := hw hN hN' hlam hF hstep
  have hp (t : Icc 0 (b^40)) (i : ℕ) : 0 < physicalWidth F a.δ t i := by
    rw [hδ]
    cases i with
    | zero => exact hδ₀
    | succ i => exact (exp_pos _).trans_le (hg i _ t.property).1
  refine ⟨hp, fun _ ↦ hsmall,?_,?_⟩
  · intro t i
    have he := (hg i _ t.property).2.2.1
    rw [← hδ] at he
    have hpow : exp (-(9/10)*√(Scales.L b i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _))
    have hle := he.trans (mul_le_of_le_one_left (mul_pos hγ (hp t i)).le hpow)
    linarith [mul_le_mul_of_nonneg_right hγ' (hp t i).le]
  · intro t i
    change a.amplitude x i * (physicalWidth F a.δ t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i
    rw [hδ,physicalWidth,SpreadPhysical.fixed_rate o hr (fixed_of_matches hr hx) hL hδ hδ₀
      (fun j ↦ (F j).g) hstretch t (fun j ↦ (F j).positive _ t.property),hL]
    cases i with
    | zero => norm_num [Scales.L,Scales.H]
    | succ i => exact (hg i _ t.property).2.2.2.2.2

/-- The left endpoint of the physical window, with its bounds obtained
from the logarithmic scale sequence. -/
def start (b τ : ℝ) (hlog : 8 ≤ log b) (hb : 0 < b)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (i : ℕ) : Icc (0:ℝ) (b^40) :=
  ⟨b^40-τ*(Scales.L b i)^40/Scales.H b i, by
    obtain ⟨h,h'⟩ := Scales.window_le_final hlog hb hτ hτ' i
    exact ⟨sub_nonneg.mpr (h.trans h'),sub_le_self _ (div_nonneg
      (mul_nonneg hτ (by positivity)) (Scales.H_pos b i).le)⟩⟩

def tolerance (b : ℝ) (i : ℕ) := ((1/2:ℝ)*exp (-(Scales.L b i ^ (1/10 : ℝ)))).toNNReal

def budget (b : ℝ) (i : ℕ) := ((Scales.H b i)^2 * Scales.L b i).toNNReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- One later induction step using the parameter order of the paper.
The width assumptions and the older plateaux are consequences of the
frame comparison, the fixed-point identities and the inherited tests.
The three strip-specific estimates are the new plateau, its amplitude
comparison, and the physical variation of the new prediction. -/
theorem later {α d C c B τ : ℝ} (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (hd : 0 < d) (hC : 1 ≤ C) (CN : ℝ) (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ (hlog : 8 ≤ log b) (hb : 0 < b)
      {a : Parameters}, a.α = α → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ {o : Outputs a c C} (_ : Ready a c C) {x : a.enlarge.space}, Matches o x →
    ∀ {v : Family a.enlarge (b^40)} (P : ℕ → Prediction a.enlarge (b^40))
      (ha : 0 < a.α) (h₁ : a.α < 1) (hdata : StripData.Conclusions a.enlarge) (hT : 0 ≤ b^40),
    let F := fun i ↦ (P i).frame v i ha h₁ hdata hT x
    (∀ i, M1 c C b i (F i)) →
    (∀ i t, t ∈ Icc 0 (b^40) → (F i).g t / 2 ≤ (F (i+1)).g t) →
    (∀ i, o.stretch x i = (F i).g (b^40)) →
    ∀ n : ℕ, (∀ i ≤ n, ∀ t : Icc (0:ℝ) (b^40),
      (P i).radius.val (x,t) = γ * physicalWidth F a.δ t i) →
    (∀ i ≤ n, (P i).Tests v i ha h₁ hdata x) →
    ∀ (A : C(a.enlarge.space × Icc (0:ℝ) (b^40),Mat)) (hA : ∀ z, traceless (A z))
      (r : Radius a.enlarge (b^40)) (U : ℝ → Mat),
    let H := Scales.H b (n+1)
    let L := Scales.L b (n+1)
    let Q := PredictionRate.predicted (F n) (TimeChange.speed a.α H (b^40) (F n).g) U
    P (n+1) = (P n).successor v n ha h₁ hdata hT H A hA r (start b τ hlog hb hτ hτ' (n+1))
      (tolerance b (n+1)) (budget b (n+1)) →
    (∀ t : Icc (0:ℝ) (b^40), U t = A (x,t)) →
    (∀ t : Icc (0:ℝ) (b^40), r.val (x,t) = γ * (F n).δ (a.width n) t) →
    (∀ t : Icc (0:ℝ) (b^40), ∀ z, Kernel.radius z < 2*(γ*(F n).δ (a.width n) t) →
      v.strip (n+1) (x,t) z = 1) →
    (∀ s ∈ Scales.window b τ (n+1), ∀ t ∈ Scales.window b τ (n+1),
      ‖Q s-Q t‖ ≤ B*H^2*(L⁻¹)^78*|s-t|) →
    (∀ i k t, |entry (StripMatrix.matrix v (n+1) r (x,t)) i k -
      entry (ComparisonDerivative.predicted
        (fderiv ℝ (Synthesis.velocity a.α (v.centeredSum n (x,t))) 0)
        ((F n).e t) (a.amplitude x (n+1) * ((F n).δ (a.width n) t)^(-a.α))
        (A (x,t))) i k| ≤ 2 * exp (-(α^2 / 200) * Scales.L b n ^ (1/2 : ℝ))) →
    (P (n+1)).Tests v (n+1) ha h₁ hdata x := by
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1
    (PredictionTest.successor_tests hα h1 (half_pos hγ) hB)
  filter_upwards [physical (c := c) hα h1 hγ hγ' hd hC CN,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop b₀] with b hw hb₁ hb₂
  intro hlog hb a he hL N lam hN hN' hlam hδ o hr x hx v P ha h₁ hdata hT F
    hM hstep hstretch n hR hold A hA r U H L Q hnext hU hr' hnew hdiff hamp
  let tinit : Icc (0:ℝ) (b^40) := ⟨0,le_rfl,hT⟩
  have hsmall : γ*a.δ ≤ 1 := by
    have h := (P 0).radius.upper (x,tinit)
    rw [hR 0 (Nat.zero_le _) tinit] at h
    exact h
  let δ := fun t : Icc (0:ℝ) (b^40) ↦ physicalWidth F a.δ t
  have hphys : Physical a.enlarge x γ δ := hw he hL hN hN' hlam hδ hr hx F hM hstep hstretch hsmall
  have hlast (t : Icc (0:ℝ) (b^40)) : δ t (n+1) = (F n).δ (a.width n) t := by
    rw [width,hL]
    rfl
  have hpl : ∀ t z, Kernel.radius z < 2*(γ*δ t (n+1)) → v.strip (n+1) (x,t) z = 1 :=
    fun t z hz ↦ hnew t z (by rwa [← hlast t])
  have hbase : a.enlarge.L 0 = b := by change a.L 0 = b; rw [hL]; rfl
  have hfixed : a.enlarge.amplitude x (n+1) =
      imageAmplitude a.enlarge n ((P n).stretch v n ha h₁ hdata hT x) := by
    have h := hx.2.2 n
    rw [hstretch n] at h
    exact h
  have hh : Scales.H (a.enlarge.L 0) (n+1) = H := by rw [hbase]
  have htest := hb₀ (Scales.L b n) (hb₂.trans (Scales.initial_le_L hb₁ n))
    (a := a.enlarge) he hdata (by rwa [hbase]) (by rwa [hbase]) (P n) v n hT A hA r
    (start b τ hlog hb hτ hτ' (n+1)) (tolerance b (n+1)) (budget b (n+1)) x U
    (adjusted δ n) (hold n le_rfl) hfixed hU
    (fun t ↦ (adjusted_new t).trans (by rw [hlast t,hr']))
    (fun t i _ ↦ adjusted_positive hphys t i) (adjusted_first hphys)
    (adjusted_mono hphys) (fun t i _ ↦ adjusted_rate (a := a.enlarge) ha hdata hphys t i)
    (adjusted_plateau P hR hold hpl)
  rw [hnext]
  have hlip : H^2 * Scales.L b n ^ (5/4:ℝ) ≤ (budget b (n+1):ℝ) := Real.le_coe_toNNReal _
  have htol : (1/2:ℝ)*exp (-((Scales.L b n ^ (5/4:ℝ)) ^ (1/10:ℝ))) ≤ (tolerance b (n+1):ℝ) :=
    Real.le_coe_toNNReal _
  rw [hh] at htest
  exact htest hlip htol hdiff hamp

end Gsqg.PredictionWidths
