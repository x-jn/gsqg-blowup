module

public import Gsqg.GeneralWindows
public import Gsqg.Plane.RealStrip.GeneralWindowsBounds
public import Gsqg.Plane.RealStrip.ComparisonLift

@[expose] public section

/-!
# Both time windows and the joining trace without graph parity

The clock and stretching frequency below are arbitrary functions
with the stated identities on the closed late interval. No outer
trajectory, choice of matrix or compact parameter space is used.
The two estimates share the same tower, positive mode and correction.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralWindows

open Weighted (Front)
open GraphContinuity (Space)
open StripTimes (q q_pos nextScale epsilon)
open StripWave (amplitude amplitude_pos amplitude_le amplitude_mono mu)
open ComparisonLateOn (Λ)
open FirstScale (duration)
open Gsqg.ComparisonSourceScale (Data)
open Gsqg.ComparisonTerminalAssembly (rates)
open LevelComparison (errorWeight)
open Gsqg.ComparisonProfiles (Windows Terminal)
open Gsqg.ComparisonWindows (Cost selected mode_identity sumCost)
open Gsqg.Plane.RealStrip.ComparisonWindows (assembled)
export Gsqg.GeneralWindows (Trace selector Alignment Slow params numbers)
open ComparisonLeft (scale discount)
open LevelGraph (bands)
open WaveVarying (ell)
open StripWaveTail (zeta)
open WaveAssembly (seed)
open TimeChange (clock)
open LateContraction (ball)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {α c₀ c C τ f l D U V N R Z₀ C' lo B M K G a T : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1} {hf : CriticalBand.Thin α F}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}
  {ν lam : ℝ → ℝ} {Y : LevelGraph.Point → ℝ}

variable (h : Data ha hu hf he l f c₀ c C τ U D V N R Z₀ C' lo B M n₆ n₇ m)
  {w : Trace α l c₀ f} {hp : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu (nextScale l)) K G (WaveAssembly.pair F ha hu f)}
  {W : WaveHigh.Series F he ha hu f (mu (nextScale l)) hp (seed g 0)}
  {v : ℝ → Space F 1}

def sum {p : LateSpace.Params}
    (W : WaveHigh.Series F he ha hu f (mu (nextScale l)) hp (seed g 0))
    (v : ℝ → Space F 1) (z : RealStrip.Correction.Space F p)
    (Y : LevelGraph.Point → ℝ) (T : ℝ) (ν : ℝ → ℝ)
    (u : LevelGraph.Point) : ℝ :=
  let t := clock T ν u.1.1
  Y u + (ell v t u.1.2 u.2).re + (zeta W (nextScale l) t u.1.2 u.2).re +
    LateTime.ordinate z t u.1.2 u.2

variable (hw : Alignment w a T ν lam) (hs : Slow F l a T lam Y)
  (htower : StripWaveAssembly.Frozen W N) (hm : EarlyModes.Positive g D w v)
  {z : RealStrip.Correction.Space F (params h w)} (hz : ‖z‖ ≤ ball (q l))

include hw hs htower hm hz

/-- Retain the cost before using the extra reserve for separate suprema. -/
theorem left_cost (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (clock T ν a) (-duration c₀ f (nextScale l)))
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    Cost (lam t) (q l ^ Λ α * sumCost l c₀ f 1 D N n₆ n₇
        (amplitude (nextScale l) f (clock T ν t))) (fun u => sum W v z Y T ν ((t,u),y)) x := by
  let u := clock T ν t
  have hu : u ∈ Icc w.start 0 :=
    ⟨hw.join.trans_le hr.1,hr.2.trans w.data.join.2⟩
  let H := q l ^ Λ α
  have hH : 1 ≤ H := Real.one_le_rpow (StripTimes.q_ge_one _)
    ((by norm_num : (0:ℝ) ≤ 3).trans w.data.large)
  have hpos := zero_lt_one.trans_le hH
  have hl : |lam t/H| ≤ 1 := by
    rw [← hw.frame t ht,abs_div,abs_of_nonneg hpos.le,
      abs_of_nonneg (show 0 ≤ w.κ u from w.data.frequency.le.trans (w.scene.strip.stretch_bounds hu).1),
      div_le_iff₀ hpos,one_mul]
    exact (w.scene.strip.stretch_bounds hu).2
  have hx := assembled h.left.1 (numbers h w) rfl
    (h.prepared.radius_lower (selector w)) hz htower.tail hm hu
    (discount (hs t ht x y hy) hH) hy hl false (fun _ => hr.2) (by simp)
  have h' := scale hx hH
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hpos.ne'] at h'
  exact h'

theorem left (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (clock T ν a) (-duration c₀ f (nextScale l)))
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    Cost (lam t) (epsilon l ^ 2) (fun u => sum W v z Y T ν ((t,u),y)) x := by
  have h' := left_cost h hw hs htower hm hz t ht hr x y hy
  have hL := h.prepared.ready.scale
  exact h'.mono (h.left.2 f w.data.frequency _ (amplitude_pos hL _ _).le
    (amplitude_mono hL w.data.frequency hr.2) (amplitude_le hL w.data.frequency (hr.2.trans w.data.join.2)))

/-- The right window uses the phase of the same frozen wave. -/
theorem right_cost (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (-duration c₀ f (nextScale l)) 0)
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    let r := amplitude (nextScale l) f (clock T ν t)
    let E := fun u => sum W v z Y T ν ((t,u),y) - r * WavePhase.first F (seed g 0) u y
    Cost (lam t) (sumCost l c₀ f (1+U) D N n₆ n₇ r) E x := by
  intro r E
  let u := clock T ν t
  have hu : u ∈ Icc w.start 0 := ⟨w.data.join.1.trans hr.1,hr.2⟩
  have hκ := w.data.late u (w.data.join_late hr)
  have hk : |w.κ u - f| ≤ 1 :=
    ((le_add_of_nonneg_right (w.data.nonnegative _ hu)).trans hκ).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (StripTimes.q_ge_one _) (by norm_num))
  have hl : |lam t| ≤ 1 + U := by
    have he : w.κ u = lam t := hw.frame t ht
    rw [← he,← sub_add_cancel (w.κ u) f]
    exact (abs_add_le _ _).trans
      (add_le_add hk ((abs_of_pos w.data.frequency).trans_le h.frequency.2))
  have hx := assembled h.budget (numbers h w) rfl
    (h.prepared.radius_lower (selector w)) hz htower.tail hm hu
    (hs t ht x y hy) hy hl true (by simp) (fun _ => hr.1)
  have he : E = (fun v' => Y ((t,v'),y) +
      (ell (selected l f v (seed g 1) true) u v' y).re +
      (zeta W (nextScale l) u v' y).re + LateTime.ordinate z u v' y) := by
    funext v'
    have hr' : r = amplitude (nextScale l) f u := rfl
    dsimp only [E,sum]
    rw [mode_identity g v u v' y,hr']
    exact (show ∀ a b c d r : ℝ, a+b+c+d-r = a+(b-r)+c+d by intros; ring)
      _ _ _ _ _
  rw [he]
  exact hx

theorem right :
    Gsqg.StripMatrixLate.Right F (seed g 0) l f (duration c₀ f (nextScale l)) a T ν lam
      (sum W v z Y T ν) := by
  intro t ht hr x y hy
  have hx := right_cost h hw hs htower hm hz t ht hr x y hy
  dsimp only at hx ⊢
  rw [← StripWave.amplitude_eq]
  have hL := h.prepared.ready.scale
  refine hx.pay.trans ((h.budget.total w.data.frequency (amplitude_pos hL _ _).le
    (amplitude_le hL w.data.frequency hr.2)).trans ?_)
  rw [Gsqg.ComparisonWindows.small,← inv_pow]
  exact add_le_add le_rfl (half_le_self (sq_nonneg _))

theorem windows :
    Windows F l f (duration c₀ f (nextScale l)) a T ν (sum W v z Y T ν) := by
  refine ⟨fun t ht hr x y hy => (left h hw hs htower hm hz t ht hr x y hy).value,
    seed g 0,htower.normalized,?_⟩
  intro t ht hr x y hy
  have hx := right h hw hs htower hm hz t ht hr x y hy
  simp only [StripWave.amplitude_eq,← inv_pow]
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hx

omit hs in
/-- Every derivative in (st:Zs0) is taken on the joining trace.
Only the chosen endpoint of the correction is lifted to order m. -/
theorem terminal {c₁ : ℝ} (hc₁ : 0 < c₁) (hC : 1 ≤ C)
    {source : LateSelection.Source F} (hr : RealStrip.Correction.Regular (params h w) source)
    (heq : RealStrip.Correction.rep z =ᵐ[Mixed.mixed] (h.prepared.problem (selector w)).result source) :
    Terminal F (rates hc₁ h.prepared.time.1 hC h.prepared.low
      (h.frequency.1.trans h.frequency.2)) m l a (sum W v z Y T ν) Y := by
  let r := rates hc₁ h.prepared.time.1 hC h.prepared.low (h.frequency.1.trans h.frequency.2)
  have ht : r.perturbation ≤ c₀/2 := min_le_left _ _
  have hl := h.terminal
  have h₁ := ComparisonLeading.leading (l := l) (c₀ := c₀) hm hl.order hl.control
    h.prepared.ready.scale 0
  have h₂ := hl.tail W htower.symmetry htower.tail.major h.prepared.time.1.le
    (le_refl 0) w.data.join.1
  have h₃ := ComparisonLift.correction (h.prepared.scale (selector w)) (l := l)
    rfl hl.large hl.next he hl.order hl.control hr hz heq 0
  have h₁' := h₁.transfer (fun _ _ => rfl) (hl.leading _ ht)
  have h₂' := h₂.transfer (fun _ _ => rfl) (hl.nonlinear _ ht)
  have h₃' := h₃.transfer (fun _ _ => rfl) (hl.correction _ ht)
  have hse : errorWeight r.perturbation 0 l =
      q l ^ (0:ℝ) * errorWeight r.perturbation 0 l := by rw [Real.rpow_zero,one_mul]
  rw [hse] at h₁' h₂' h₃'
  refine ComparisonTerminal.combine (D₁ := 0) (D₂ := 0) (D₃ := 0) he
    (by linarith [hl.large]) (by norm_num [rates]) h₁' h₂' h₃' ?_
  intro u y _
  simp only [sum,← hw.join]
  rfl

end Gsqg.Plane.RealStrip.GeneralWindows
