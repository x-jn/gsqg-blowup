module

public import Gsqg.GeneralWindowsTraces
public import Gsqg.GeneralScale

@[expose] public section

/-!
# The exact norms in (st:Zbd) and the unreduced rate in (st:Zs0)

The supremum of a value and the supremum of its horizontal
derivative can occur at different points. First reserve a factor of
two in both windows. The terminal comparison below retains the
polynomial loss explicitly at the original exponential rate.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.GeneralWindowsNorm

open Weighted (Front)
open StripTimes (q q_pos nextScale epsilon)
open StripWave (amplitude amplitude_pos amplitude_le amplitude_mono mu)
open ComparisonLateOn (Λ)
open FirstScale (duration)
open ComparisonSourceScale (Data)
open LevelComparison (errorWeight)
open ComparisonWindows (Cost assembled selected mode_identity sumCost Budget small)
open ComparisonLeft (scale discount)
open LevelGraph (bands)
open WaveVarying (ell)
open StripWaveTail (zeta)
open WaveAssembly (seed)
open TimeChange (clock freq)
open LateContraction (ball)
open GeneralWindows (Trace selector Alignment Slow sum numbers)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {α c₀ c C τ f l D U V N R Z₀ C' lo B M K G a T : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1} {hf : CriticalBand.Thin α F}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}
  {ν lam : ℝ → ℝ} {Y : LevelGraph.Point → ℝ}

def C₀ (F : Front) (u : ℝ → ℝ → ℝ) :=
  ⨆ z : ℝ × ↥(bands F.ε), |u z.1 z.2|

def total (F : Front) (stretch : ℝ) (u : ℝ → ℝ → ℝ) :=
  C₀ F u + C₀ F (fun x y => stretch * deriv (fun t => u t y) x)

theorem total_le {stretch C : ℝ} {u : ℝ → ℝ → ℝ}
    (h : ∀ x, ∀ y ∈ bands F.ε, Cost stretch (C/2) (fun t => u t y) x) :
    total F stretch u ≤ C := by
  have he := F.small.1
  have : Nonempty (ℝ × ↥(bands F.ε)) :=
    ⟨(0,⟨1,Or.inl ⟨sub_le_self _ he.le, le_add_of_nonneg_right he.le⟩⟩)⟩
  refine (add_le_add (b := C/2) (d := C/2) ?_ ?_).trans_eq (add_halves C)
  · exact ciSup_le fun z => (h z.1 z.2 z.2.property).value
  exact ciSup_le fun z =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (h z.1 z.2 z.2.property).pay

structure Reserve (α c₀ U D N : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop where
  left : ComparisonLeft.Small l c₀ (Λ α + 1) D N n₆ n₇
  right : Budget l c₀ (1+2*(1+U)) D N n₆ n₇

theorem reserve (hc : 0 < c₀) (hU : 0 ≤ U) (hN : 0 ≤ N) (α D : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Reserve α c₀ U D N n₆ n₇ l := by
  filter_upwards [ComparisonLeft.uniform hc hN (Λ α + 1) D n₆ n₇,
    ComparisonWindows.budgets hc (by positivity : 0 ≤ 1+2*(1+U)) hN D n₆ n₇]
    with _ h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Reserve.pay (hr : Reserve α c₀ U D N n₆ n₇ l)
    (hf : 0 < f) {r : ℝ} (hp : 0 ≤ r) (hb : r ≤ StripWave.terminal (nextScale l)) :
    sumCost l c₀ f (1+U) D N n₆ n₇ r ≤ (small l * r + epsilon l ^ 2) / 2 := by
  have h : 2 * sumCost l c₀ f (1+U) D N n₆ n₇ r =
      sumCost l c₀ f (1+2*(1+U)) D N n₆ n₇ r + 2 * epsilon l ^ 3 := by
    unfold sumCost
    ring
  linarith only [h,hr.right.slow,hr.right.total hf hp hb,sq_nonneg (epsilon l)]

section Raw

variable (h : Data ha hu hf he l f c₀ c C τ U D V N R Z₀ C' lo B M n₆ n₇ m)
  {w : Trace α l c₀ f} {hp : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu (nextScale l)) K G (WaveAssembly.pair F ha hu f)}
  {W : WaveHigh.Series F he ha hu f (mu (nextScale l)) hp (seed g 0)}
  {v : ℝ → GraphContinuity.Space F 1}

variable (hw : Alignment w a T ν lam) (hs : Slow F l a T lam Y)
  (htower : StripWaveAssembly.Frozen W N) (hm : EarlyModes.Positive g D w v)
  {z : LateSpace.Space F (GeneralWindows.params h w)} (hz : ‖z‖ ≤ ball (q l))

variable (hR : Reserve α c₀ U D N n₆ n₇ l)

include hw hs htower hm hz hR

theorem left (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (clock T ν a) (-duration c₀ f (nextScale l)))
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    Cost (lam t) (epsilon l ^ 2 / 2) (fun u => sum W v z Y T ν ((t,u),y)) x := by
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
  have hL := h.prepared.ready.scale
  have hd := hR.left.2 f w.data.frequency _ (amplitude_pos hL _ _).le
    (amplitude_mono hL w.data.frequency hr.2) (amplitude_le hL w.data.frequency hu.2)
  rw [Real.rpow_add_one (q_pos l).ne',mul_right_comm] at hd
  have hp := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h'.pay
  have hq : 2 ≤ q l := (by norm_num : (2:ℝ) ≤ 4).trans h.terminal.large
  apply h'.mono
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (mul_le_mul_of_nonneg_left hq hp).trans hd

theorem right (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (-duration c₀ f (nextScale l)) 0)
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    let r := amplitude (nextScale l) f (clock T ν t)
    let E := fun u => sum W v z Y T ν ((t,u),y) - r * WavePhase.first F (seed g 0) u y
    Cost (lam t) ((small l * r + epsilon l ^ 2)/2) E x := by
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
  have hL := h.prepared.ready.scale
  exact hx.mono (hR.pay w.data.frequency (amplitude_pos hL _ _).le
    (amplitude_le hL w.data.frequency hr.2))

end Raw

section Family

open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves strip Correction graph start)
open GeneralSlowPath (Family)
open GeneralWindowsTraces (Selected spectral)
open GeneralWindowsFamily (alignment)
open ComparisonProfiles (Rates Terminal)

variable {s : Params} {Z : ℝ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ m)
  (y : Family F m K b Y)
  (z : Correction A.prepared w)

include y in
/-- The sum of two independent suprema on each closed window,
with the actual coefficient of the leading wave. -/
theorem st_Zbd (hR : Reserve s.α s.c₀ U D N n₆ n₇ s.l) (hz : Selected A w z)
    (i : GeneralInputs.Datum s) (t : ℝ) (ht : t ∈ Icc (b.joining i) s.T) :
    let S := duration s.c₀ f s.L
    let u := clock s.T (rate i) t
    let r := amplitude s.L f u
    let stretch := freq f s.T i.frame.g t
    let Z₀ := fun x j => graph w Y z i ((t,x),j)
    (u ∈ Icc (start b i) (-S) → total F stretch Z₀ ≤ epsilon s.l ^ 2) ∧
    (u ∈ Icc (-S) 0 → total F stretch
      (fun x j => Z₀ x j - r * WavePhase.first F (seed w.g 0) x j) ≤
      (s.L ^ 75)⁻¹ * r + epsilon s.l ^ 2) := by
  intro S u r stretch Z₀
  have hs := (spectral y).on_interval b i
  exact ⟨fun hr => total_le (left A (alignment b i) hs w.frozen (w.mode i)
    (hz i).1 hR t ht hr), fun hr => total_le (right A (alignment b i) hs w.frozen
    (w.mode i) (hz i).1 hR t ht hr)⟩

def exponent (α : ℝ) (n₆ m : ℕ) : ℝ :=
  max (max (ComparisonLeading.exponent α n₆ m) 0)
    (ComparisonLift.exponent α (Λ α) n₆ m n₆) + 1

def full (b : Clock s lo U f) (n₆ m : ℕ) :
    Rates s.c₁ s.C lo U where
  perturbation := s.c₀
  C₆ := n₆
  Dg := exponent s.α n₆ m
  constant := b.valid.hC
  positive := b.positive
  range := b.frequency.1.trans b.frequency.2
  decay := b.valid.hc₀
  small := b.valid.hc₀'

/-- The original c₀ is retained, with C₆ equal to the actual n₆ of
the selected correction. No loss in the exponential rate is needed. -/
theorem terminal (hz : Selected A w z) (i : GeneralInputs.Datum s) :
    Terminal F (full b n₆ m) m s.l (b.joining i) (graph w Y z i) (Y i) := by
  let j := strip b i
  obtain ⟨hball,source,hr,hrep⟩ := hz i
  have h := A.terminal
  have h₁ := ComparisonLeading.leading (l := s.l) (c₀ := s.c₀) (w.mode i) h.order
    h.control w.large n₆
  have h₂ := h.tail w.tower w.frozen.symmetry w.frozen.tail.major w.coeff_pos.le
    (Nat.cast_nonneg n₆) j.data.join.1
  have h₃ := ComparisonLift.correction (A.prepared.scale (w.trace i)) (l := s.l)
    rfl h.large h.next he h.order h.control hr hball hrep n₆
  have heq : errorWeight s.c₀ n₆ s.l =
      s.Q ^ (0:ℝ) * errorWeight s.c₀ n₆ s.l := by rw [Real.rpow_zero,one_mul]
  rw [heq] at h₂
  refine ComparisonTerminal.combine (D₁ := ComparisonLeading.exponent s.α n₆ m) (D₂ := 0)
    (D₃ := ComparisonLift.exponent s.α (Λ s.α) n₆ m n₆)
    he (by linarith [h.large]) le_rfl h₁ h₂ h₃ ?_
  intro x j _
  rfl

theorem st_Zs0 (hz : Selected A w z) (i : GeneralInputs.Datum s) :
    let G := fun p : Point => graph w Y z i ((b.joining i,p.1),p.2) -
      Y i ((b.joining i,p.1),p.2)
    ∀ a c : ℕ, a+c ≤ m → ∀ p ∈ interior (LevelComparison.domain F.ε),
      |Partials.mixed a c G p| ≤ s.Q ^ exponent s.α n₆ m * errorWeight s.c₀ n₆ s.l := by
  intro G
  have eq : G = LevelComparison.rescale (graph w Y z i) (b.joining i) 1 -
      LevelComparison.rescale (Y i) (b.joining i) 1 := by
    funext p
    simp only [G,Pi.sub_apply,LevelComparison.rescale,one_mul]
  rw [eq]
  exact (terminal (Y := Y) A z hz i).size

end Family


section Selection

variable {k r p a₀ C₂ ψ t : ℝ}

/-- One threshold for both the contraction and the full norm
comparison. The extra reserve has no effect on the exponents. -/
theorem uniform (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → ∀ hf : CriticalBand.Thin α F,
    ∃ he : F.ε ≤ 1/10, ∀ {c C τ c₀ c₁ CV CM : ℝ},
    0 < c → 1 ≤ C → 0 < τ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ → c₀ ≤ c₁/16 →
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, ∀ m : ℕ, 1 ≤ m →
    ∀ᶠ l : ℝ in atTop, Reserve α c₀ U D N n₆ n₇ l ∧ ∃ f : ℝ,
      GeneralScale.Data ha hu hf he l f c₀ c C τ U D V N R Z C' (3/4*t) c₁ CV CM n₆ n₇ m := by
  obtain ⟨d,hd,h⟩ := GeneralScale.uniform S
  refine ⟨d,hd,?_⟩
  intro F hF hf
  obtain ⟨he,h⟩ := h F hF hf
  refine ⟨he,?_⟩
  intro c C τ c₀ c₁ CV CM hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,h⟩ := h hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨_,_,A⟩ := (h 1 le_rfl).exists
  have hU := A.scale.prepared.low.trans_le (A.scale.frequency.1.trans A.scale.frequency.2)
  refine ⟨R,Z,C',D,V,N,n₆,n₇,?_⟩
  intro m hm'
  exact (reserve h₀ hU.le A.scale.nonneg α D n₆ n₇).and (h m hm')

end Selection

end Gsqg.GeneralWindowsNorm
