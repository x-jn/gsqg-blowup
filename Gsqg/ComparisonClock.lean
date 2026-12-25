module

public import Gsqg.ComparisonGeneral
public import Gsqg.ClockCoefficients
public import Gsqg.RealizedStages

@[expose] public section

/-!
# Joint clocks for the actual family in the outer induction

The same scalar τ₀(x) is used for the terminal value in early transport
and for the initial point of the late inverse clock. In particular the
continuity assertions use the projected axis for both b and b*, with
the uncorrected matrix for b alone.
-/

noncomputable section
namespace Gsqg.ComparisonClock

open Set Filter Real StripSpace StripSource Outer Scales FirstStretch
open TimeChange (freq speed transverse)
open scoped Topology

set_option maxRecDepth 12000

variable {α c C τ c₀ f lo hi : ℝ} {a : Parameters}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {v : Family a.enlarge (time (a.L 0))} {n : ℕ}

def reference (s : Stage (a := a) v ha hu hd c C τ n) (x : a.enlarge.space) :=
  b₀ (s.p.base x) (s.frame x)

variable {s : Stage (a := a) v ha hu hd c C τ n}

def start (b τ : ℝ) (n : ℕ) := time b - τ * L b n ^ 40 / H b n

/-- The H1/H2 inputs for this strip are evaluated at the real scale
of its predecessor. -/
theorem data (s : Stage (a := a) v ha hu hd c C τ n) (hb : 2 ≤ a.L 0)
    (hlog : 8 ≤ log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (x : a.enlarge.space) :
    TimeChange.Data (time (a.L 0)) (H (a.L 0) n) c C τ (L (a.L 0) n) (L (a.L 0) (n+1))
      (Q (a.L 0) (n+1)) (s.frame x) (reference s x) := by
  have h₁ : 1 ≤ a.L 0 := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  obtain ⟨hP,_,hQ,hT⟩ := interface_bounds h₁ n
  obtain ⟨hw,ht⟩ := window_le_final hlog h₀ hτ hτ' n
  exact (s.valid x).data hP hQ hT (hw.trans ht)
    ((p_bound hlog h₀ n).trans (hb.trans (initial_le_L h₁ n)))

structure Clock (s : Stage (a := a) v ha hu hd c C τ n) (c₀ lo hi f : ℝ) where
  joining : a.enlarge.space → ℝ
  frequency : f ∈ Icc lo hi
  estimates : ∀ x, TimeChange.Estimates (time (a.L 0)) (H (a.L 0) n) a.α c C τ
    (L (a.L 0) n) (Q (a.L 0) (n+1)) (FirstScale.duration c₀ f (L (a.L 0) (n+1)))
    lo hi f (s.frame x) (reference s x)
  interval : ∀ x, joining x ∈ Ioo (start (a.L 0) τ n) (time (a.L 0))
  unique : ∀ x u, u ∈ Icc (start (a.L 0) τ n) (time (a.L 0)) →
    freq f (time (a.L 0)) (s.frame x).g u = Q (a.L 0) (n+1) ^ StripTimes.exponent a.α →
    u = joining x
  join : ∀ x, ComparisonGeneral.Join (s.frame x) (H (a.L 0) n) a.α C (L (a.L 0) n)
    (FirstScale.duration c₀ f (L (a.L 0) (n+1))) f (joining x) (reference s x)
    (ComparisonGeneral.peakConstant C lo hi)
  coefficients : ClockContinuity.Coefficients a.α (H (a.L 0) (n+1)) f
    (Q (a.L 0) (n+1)) s.frame (reference s) joining
  lower : ∀ x, ∀ r ∈ Icc 0 (time (a.L 0)),
    H (a.L 0) (n+1) * (1 / (L (a.L 0) n * exp (C*L (a.L 0) n))) ^ a.α ≤
      ComparisonResidual.weight (s.frame x) a.α n r

theorem Clock.continuous (u : Clock s c₀ lo hi f) : Continuous u.joining :=
  u.coefficients.change.start

theorem Clock.limits (u : Clock s c₀ lo hi f) (hlo : 0 < lo)
    {ι : Type*} {p : Filter ι} {w : ι → a.enlarge.space} {x : a.enlarge.space}
    (hx : Tendsto w p (𝓝 x)) :
    ClockContinuity.Limits a.α (H (a.L 0) (n+1)) f (Q (a.L 0) (n+1))
      s.frame (reference s) u.joining w x p :=
  u.coefficients.limits (hlo.trans_le u.frequency.1)
    (fun y => ⟨(u.join y).start.le,(u.join y).stop.le⟩) hx

open ClockCoefficients (Input Converges physicalScale lateSpectrum both_intervals)

/-- Uniform convergence in the two frequency integrals for the actual
join. In the second integral the coefficient is read at inverse time. -/
theorem Clock.spectra (u : Clock s c₀ lo hi f) (hlo : 0 < lo)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {Ξ U V : ℝ} (D : Input a.enlarge.space (Icc 0 (time (a.L 0))) Y a.α Ξ U V)
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {w : ι → a.enlarge.space}
    {x : a.enlarge.space} (hx : Tendsto w p (𝓝 x)) :
    Converges (D.spectrum (physicalScale u.coefficients.physical u.estimates) ha hu) w p x ∧
    Converges (lateSpectrum D ha hu u.coefficients (hlo.trans_le u.frequency.1)
      (fun y => (u.join y).start.le) (fun y => (u.join y).boundary)
      (fun y => (u.join y).late)) w p x :=
  both_intervals D ha hu u.coefficients (hlo.trans_le u.frequency.1)
    (fun y => (u.join y).start.le) (fun y => (u.join y).boundary)
    (fun y => (u.join y).late) u.estimates hx

theorem restrict {X : Type*} [TopologicalSpace X] {u : X → ℝ → ℝ}
    {r T : ℝ} (h : Continuous fun z : X × Icc 0 T => u z.1 z.2) (hr : 0 ≤ r) :
    Continuous fun z : X × Icc r T => u z.1 z.2 := by
  have hsub : Icc r T ⊆ Icc 0 T := Icc_subset_Icc hr le_rfl
  let w : X × Icc r T → X × Icc 0 T := fun z => (z.1,inclusion hsub z.2)
  have hw : Continuous w := continuous_fst.prodMk ((continuous_inclusion hsub).comp continuous_snd)
  exact h.comp hw

set_option maxHeartbeats 550000 in
theorem reference_cont (s : Stage (a := a) v ha hu hd c C τ n)
    (hstart : 0 ≤ start (a.L 0) τ n) :
    Continuous fun z : a.enlarge.space × Icc (start (a.L 0) τ n) (time (a.L 0)) =>
      reference s z.1 z.2 := by
  apply restrict (u := reference s) _ hstart
  unfold reference Stage.frame
  exact AssignedStretch.joint_reference s.p v n ha hu hd (Prediction.nonnegative _)

set_option maxHeartbeats 650000 in
theorem coefficients (s : Stage (a := a) v ha hu hd c C τ n)
    (hstart : 0 ≤ start (a.L 0) τ n)
    (t : a.enlarge.space → ℝ)
    (htj : ∀ x, t x ∈ Ioo (start (a.L 0) τ n) (time (a.L 0)))
    (hj : ∀ x, ComparisonGeneral.Join (s.frame x) (H (a.L 0) n) a.α C (L (a.L 0) n)
      (FirstScale.duration c₀ f (L (a.L 0) (n+1))) f (t x) (reference s x)
      (ComparisonGeneral.peakConstant C lo hi))
    (hu' : ∀ x u, u ∈ Icc (start (a.L 0) τ n) (time (a.L 0)) →
      freq f (time (a.L 0)) (s.frame x).g u = Q (a.L 0) (n+1) ^ StripTimes.exponent a.α →
      u = t x) :
    ClockContinuity.Coefficients a.α (H (a.L 0) (n+1)) f
      (Q (a.L 0) (n+1)) s.frame (reference s) t :=
  ClockContinuity.coefficients
    (target := Q (a.L 0) (n+1) ^ StripTimes.exponent a.α)
    hstart (Prediction.nonnegative _) (s.p.joint v n ha hu hd) (reference_cont s hstart)
    (fun x => Ioo_subset_Icc_self (htj x)) (fun x => (hj x).boundary) hu'
    (fun x => (hj x).late.rescale)

set_option maxHeartbeats 950000 in
/-- One lower threshold for all indices, frequencies and points of the
compact domain. This precedes the choice of a fixed point. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hc₀ : 0 < c₀) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b →
    ∀ {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
      {v : Family a.enlarge (time (a.L 0))} {n : ℕ}
      (s : Stage (a := a) v ha hu hd c C τ n), ∀ f ∈ Icc lo hi, Nonempty (Clock s c₀ lo hi f) := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (TimeChange.st_t hα h1 hc hC hlo hlh hτ hc₀)
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop (4*C),
    eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 8] with b hb hC' h₂ hlog
  intro a he eb ha hu hd v n s f hf
  subst α b
  have h₁ : 1 ≤ a.L 0 := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  obtain ⟨hw,ht⟩ := window_le_final hlog h₀ hτ.le hτ' n
  have hstart : 0 ≤ start (a.L 0) τ n := sub_nonneg.mpr (hw.trans ht)
  have hD := data s h₂ hlog hτ.le hτ'
  have hE (x : a.enlarge.space) := hl _ (hb.trans (initial_le_L h₁ n)) f hf
    (time (a.L 0)) (H (a.L 0) n) (s.frame x) (reference s x) (hD x)
  have hQ := AssignedStretch.early_threshold hlog h₀ hC' (n+1)
  choose t htj hj hu' using fun x => ComparisonGeneral.join ha hQ (s.valid x).cont
    (fun r hr => EarlyStretch.box_of_norm ((s.valid x).size r hr)) (hD x) (hE x)
  refine ⟨⟨t,hf,hE,htj,hu',hj,coefficients (lo := lo) (hi := hi) (c₀ := c₀)
    s hstart t htj hj hu',?_⟩⟩
  exact ClockContinuity.common_lower ha (L_pos h₀ n) (Q_pos (a.L 0) (n+1)) hD

end Gsqg.ComparisonClock
