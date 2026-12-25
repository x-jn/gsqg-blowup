module

public import Gsqg.EarlyWave
public import Gsqg.ComparisonTerminal

@[expose] public section

/-!
# High-order trace of the nonlinear wave at the joining time

Use the same formal solution at every jet level. The exponential
moment at the fixed terminal radius pays every horizontal derivative.
The degree-two factor then absorbs all order-dependent constants at
the earlier endpoint in (st:Zs0).
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Gsqg.GraphFront
namespace Gsqg.ComparisonTail

open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveHigh (Series)
open StripWave
open StripWaveTail (Estimate weighted upper coeff zeta)
open StripTimes (q nextScale)
open Mixed (mixed)
open ComparisonTerminal (Trace Moments field mass)
open LevelComparison (errorWeight)
open SlowProjection (front)
open WaveBootstrap (shift)

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {α f L C K D H lo l N t : ℝ} {ha : 0 < α} {h1 : α < 1}
    {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
    {M : ℕ → ℝ} {m : ℕ}

section Tower

variable (s : Series F he ha h1 f (mu L) hl e)

/-- Degree two is the first term, for every vertical order. -/
def row (m n : ℕ) := s.Z m (n+2)

theorem estimate (m : ℕ) (b : Bounds F ha h1 f (mu L) C M)
    (hL : 1 ≤ L) (hlo : 0 < lo) (hf : f ∈ Icc lo H)
    (hD : 0 ≤ D) (hK : AnalyticFactor H 2 K)
    (hb : WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) (mu L)
      (2 * exp (f/16) * terminal L) D) :
    Estimate L f (tailConstant lo H (8*K*D)) (row s m) := by
  have hz : Modes (row s m) :=
    formal_modes (s.formal m) (WaveSpectrum.invertible_tail F ha h1 b (m+1))
      (WaveKernel.adds F he ha h1 f hl (m+1) (by omega))
  have ha' : shift (s.A m) = resonant f (row s m) :=
    funext fun n => (hz.finite_projections f n).1.symm
  have hb' : shift (s.B m) = outer f (row s m) :=
    funext fun n => (hz.finite_projections f n).2.symm
  rw [ha',hb'] at hb
  exact StripWaveTail.estimate hL hlo hf (by have := hK.1; positivity)
    (fun n => (s.formal m).mean (n+2))
    (frozen_of_projections hz ⟨hl,hf.2⟩ (zero_lt_one.trans_le hL) hD hK hb.resonant hb.outer)

/-- Restricting any of the actual series to the first jet commutes
with summation. The identity also holds at the zero atom. -/
theorem restrict (b : Bounds F ha h1 f (mu L) C M)
    (h : Estimate L f D (row s m)) (ht : t ≤ 0) (k : ℝ) :
    GraphFront.lower F (show 1 ≤ m+1 by omega) (waveMode (row s m) (amplitude L f t) k) =
      waveMode (row s 0) (amplitude L f t) k := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,waveMode,Mixed.assemble_int,tail]
    rw [(GraphFront.lower F (show 1 ≤ m+1 by omega)).map_tsum (h.absolute t ht j).of_norm]
    apply tsum_congr
    intro n
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact congrArg (amplitude L f t ^ (n+2) • ·)
      (WaveKernel.lower_solution F he ha h1 f hl (by omega : 1 ≤ m+1) le_rfl
        (by omega : 1 ≤ m+1) b (s.lift m) (s.lift 0) (s.formal m) (s.formal 0) (n+2) j)
  simp only [waveMode,Mixed.assemble,dite_eq_right hk,Pi.zero_apply,map_zero]

/-- Fourier density with the vertical coordinate represented on the
closed bands used by the physical graph. -/
def high (m : ℕ) (t k : ℝ) :=
  front F (m+1) (waveMode (row s m) (amplitude L f t) k)

theorem lower_front {j : ℕ} (hj : 1 ≤ j) (u : Space F j) :
    SlowProjection.lower hj (front F j u) = front F 1 (GraphFront.lower F hj u) := by
  have h {A B : Set ℝ} [CompactSpace A] [CompactSpace B] (heq : A = B)
      (v : VerticalJet.Jet A j) :
      SlowProjection.lower hj (SlowProjection.reindex heq j v) =
        SlowProjection.reindex heq 1 (SlowProjection.lower hj v) := by
    subst B
    rfl
  exact h (SlowProjection.both_eq F) u

theorem lower_high (b : Bounds F ha h1 f (mu L) C M)
    (h : Estimate L f D (row s m)) (h₂ : Estimate L f N (coeff s))
    (ht : t ≤ 0) (k : ℝ) :
    SlowProjection.lower (show 1 ≤ m+1 by omega) (high s m t k) =
      EarlyWave.entry L f (coeff s) t k := by
  rw [high,lower_front,restrict s b h ht k,EarlyWave.entry,StripWaveAssembly.mode]
  exact congrArg (front F 1) (restrict s b (m := 1) h₂ ht k).symm

end Tower

section Moments

variable (s : Series F he ha h1 f (mu L) hl e)

def cost (lo : ℝ) (i : ℕ) := ((lo/16)^i)⁻¹ * (i.factorial:ℝ)

theorem moment_le (hlo : 0 < lo) (hf : lo ≤ f) (i : ℕ) (k : ℝ) :
    |k|^i ≤ cost lo i * ((1+|k|)^2 * exp (f/16*|k|)) := by
  rw [cost,mul_assoc,le_inv_mul_iff₀ (by positivity),← mul_pow]
  have hu : 0 < (i.factorial:ℝ) := by positivity
  rw [mul_comm (i.factorial:ℝ),← div_le_iff₀ hu]
  exact (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ lo/16*|k|) i).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : lo/16 ≤ f/16)
      (abs_nonneg _))).trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))

theorem moment (hL : 0 < L) (hlo : 0 < lo) (hf : lo ≤ f)
    (h : Estimate L f D (row s m)) (ht : t ≤ 0) (i : ℕ) (k : ℝ) :
    |k|^i * ‖high s m t k‖ ≤
      cost lo i * amplitude L f t ^ 2 * upper (f/16) (terminal L) (row s m) k := by
  have hc : 0 ≤ cost lo i := by unfold cost; positivity
  have ha' := amplitude_pos hL f t
  have hw := h.dominates t ht k
  rw [weighted,mul_left_comm,inv_mul_le_iff₀ (pow_pos ha' 2)] at hw
  rw [high,LinearIsometryEquiv.norm_map]
  refine (mul_le_mul_of_nonneg_right (moment_le hlo hf i k) (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc (cost lo i)]
  exact mul_le_mul_of_nonneg_left hw hc

theorem high_integrable (hL : 0 < L) (hlo : 0 < lo) (hf : lo ≤ f)
    (h : Estimate L f D (row s m)) (ht : t ≤ 0) :
    Integrable (high s m t) mixed := by
  rw [Mixed.integrable_mixed_iff]
  constructor
  · apply (integrable_zero _ _ _).congr
    filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
    simp only [high,waveMode,Mixed.assemble,dite_eq_right hk,Pi.zero_apply,map_zero]
  have hj := (Mixed.integrable_mixed_iff.mp
    (h.major_integrable.const_mul (cost lo 0 * amplitude L f t^2))).2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hj
  intro j
  have hb := moment s hL hlo hf h ht 0 j
  rw [pow_zero,one_mul] at hb
  exact hb.trans (le_abs_self _)

/-- All horizontal moments are finite. The numerical bound is needed
only through order m+1. -/
theorem moments (hL : 0 < L) (hlo : 0 < lo) (hf : lo ≤ f)
    (h : Estimate L f D (row s m)) (ht : t ≤ 0)
    (hb : ∀ i ≤ m+1, cost lo i * amplitude L f t ^ 2 * (D * L^2) ≤ K) :
    Moments mixed K (high s m t) := by
  have hv := (high_integrable s hL hlo hf h ht).1
  have hi (i : ℕ) : Integrable (mass (high s m t) i) mixed := by
    refine (h.major_integrable.const_mul (cost lo i * amplitude L f t^2)).mono'
      ((continuous_id.abs.pow i).aestronglyMeasurable.mul hv.norm)
      (Eventually.of_forall fun k => ?_)
    rw [mass,Real.norm_of_nonneg (by positivity)]
    exact moment s hL hlo hf h ht i k
  refine ⟨hv,hi,?_⟩
  intro i him
  have h' := integral_mono (hi i) (h.major_integrable.const_mul
    (cost lo i * amplitude L f t^2)) (moment s hL hlo hf h ht i)
  rw [integral_const_mul] at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left h.major_cost
    (by unfold cost; positivity)).trans (hb i him))

theorem trace (hL : 0 < L) (hlo : 0 < lo) (hf : lo ≤ f)
    (b : Bounds F ha h1 f (mu L) C M)
    (h : Estimate L f D (row s m)) (h₂ : Estimate L f N (coeff s))
    (ht : t ≤ 0)
    (hb : ∀ i ≤ m+1, cost lo i * amplitude L f t ^ 2 * (D * L^2) ≤ K) :
    Trace F (m+1) K (fun z => (zeta s L t z.1 z.2).re) := by
  have hw := (moments s hL hlo hf h ht hb).first (by omega : 1 ≤ m+1)
    (v := EarlyWave.entry L f (coeff s) t)
    (Eventually.of_forall (lower_high s b h h₂ ht))
  refine hw.transfer ?_ le_rfl
  intro z hz
  let a : Unit → ℝ := fun _ => t
  let τ : EarlySpectral.Scale (√(-t)) :=
    ⟨t,by rw [Real.sq_sqrt (by linarith : 0 ≤ -t),neg_neg],ht⟩
  have hs := EarlyWave.synthesis (√(-t)) h₂ hL (hlo.trans_le hf)
    (a := a) (fun _ => ht) () τ z.1 z.2 hz.2
  simpa only [a,τ,EarlySpectral.ordinate,EarlyWave.wave,ContinuousMap.coe_mk,
    max_self,field,zeta] using hs.symm

end Moments

/-- At the joining time the entire nonlinear tail fits in the terminal
weight, without a further polynomial loss. -/
def Ready (ha : 0 < α) (h1 : α < 1) (F : Front) (m : ℕ) (l f : ℝ) : Prop :=
  ∀ {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0} {N : ℝ}
    (s : Series F he ha h1 f (mu (nextScale l)) hl e),
    WavePhase.Symmetric F e → Estimate (nextScale l) f N (coeff s) →
      ∀ {c₀ C₆ t : ℝ}, 0 ≤ c₀ → 0 ≤ C₆ →
      t ≤ -FirstScale.duration c₀ f (nextScale l) →
      Trace F m (errorWeight c₀ C₆ l)
        (fun z => (zeta s (nextScale l) t z.1 z.2).re)

theorem absorb {c₀ C₆ : ℝ} (hL : 1 ≤ nextScale l) (hf : 0 < f)
    (hc₀ : 0 ≤ c₀) (hC₆ : 0 ≤ C₆) (ht : t ≤ -FirstScale.duration c₀ f (nextScale l))
    {A : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hAD : A * D ≤ nextScale l) :
    A * amplitude (nextScale l) f t ^ 2 * (D * nextScale l ^ 2) ≤
      errorWeight c₀ C₆ l := by
  let L := nextScale l
  let r := amplitude L f t
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hr : 0 < r := amplitude_pos hp _ _
  have ht' : t ≤ 0 := ht.trans (neg_nonpos.mpr (by
    change 0 ≤ FirstScale.duration c₀ f L
    unfold FirstScale.duration FirstScale.growth
    positivity))
  have hsmall : A * D * L^2 ≤ L^78 := by
    calc
      _ ≤ L * L^2 := mul_le_mul_of_nonneg_right hAD (sq_nonneg _)
      _ = L^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hL (by norm_num)
  have hc : r * (A * D * L^2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (amplitude_le hp hf ht') (by positivity)).trans ?_
    rw [terminal,inv_mul_le_iff₀ (pow_pos hp 78),mul_one]
    exact hsmall
  calc
    _ = r * (r * (A * D * L^2)) := by change A * r^2 * (D * L^2) = _; ring
    _ ≤ r := mul_le_of_le_one_right hr.le hc
    _ ≤ amplitude L f (-FirstScale.duration c₀ f L) := amplitude_mono hp hf ht
    _ ≤ _ := by
      rw [amplitude_at_join hp hf,errorWeight,neg_mul]
      exact le_mul_of_one_le_left (by unfold terminal; positivity)
        (Real.one_le_rpow (StripTimes.q_ge_one l) hC₆)

theorem ready_eventually (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hlo : 0 < lo) (hH : 0 ≤ H) (hC : 0 ≤ C) (hM : ∀ j, 0 ≤ M j) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo H,
      Bounds F ha h1 f (mu (nextScale l)) C M → Ready ha h1 F (m+1) l f := by
  obtain ⟨hr,hu⟩ := WaveHigh.common F ha h1 hH hC hM
  obtain ⟨B,hB,hb⟩ := hu m
  obtain ⟨A,hA⟩ := analytic_factor hH (show (0:ℝ) ≤ 2 by norm_num)
  let D := tailConstant lo H (8*A*B)
  have hD : 0 ≤ D := by
    have := hA.1
    unfold D tailConstant
    positivity
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hcost : ∀ᶠ l : ℝ in atTop, ∀ i ∈ Finset.range (m+2), cost lo i * D ≤ nextScale l :=
    (eventually_all_finset _).mpr fun i _ => hn.eventually_ge_atTop _
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually (wave_radius hr.1 H),hcost]
    with l hL hr' hc
  intro f hf b he hl e N s hs h₂ c₀ C₆ t hc₀ hC₆ ht
  have hp := hlo.trans_le hf.1
  have hL' := zero_lt_one.trans_le hL
  have hμ : mu (nextScale l) ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have hproj := hb (he := he) (hl := hl) b hp hf.2 s.leading hs (s.lift m)
    (s.formal m) hμ ⟨by unfold terminal; positivity,(hr' f hp hf.2).1⟩
  have h : Estimate (nextScale l) f D (row s m) := estimate s m b hL hlo hf hB hA hproj
  have ht' : t ≤ 0 := ht.trans (neg_nonpos.mpr (by
    unfold FirstScale.duration FirstScale.growth
    positivity))
  exact trace s hL' hlo hf.1 b h h₂ ht' fun i hi =>
    absorb hL hp hc₀ hC₆ ht (by unfold cost; positivity) hD
      (hc i (Finset.mem_range.mpr (by omega)))

/-- The constants of the resolvent estimates and the final frequency
are obtained from the same selected branch as in the strip construction.
No scale threshold is required to be uniform in the jet order. -/
theorem uniform {k r b a A ψ t U : ℝ} (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
      ∀ m : ℕ, 1 ≤ m → ∀ᶠ l : ℝ in atTop,
        let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
        Ready ha h1 F m l f := by
  obtain ⟨η,hη,hη',hu⟩ := StripWaveTail.strip S
  refine ⟨η,hη,hη',?_⟩
  intro F hF hf m hm
  cases m with
  | zero => omega
  | succ j =>
    let H := CriticalWindow.critical ha h1 hf 0
    have hH : 0 < H := (CriticalWindow.critical_spec ha h1 hf le_rfl).pos
    obtain ⟨_,_,C,_,M,_,_,h⟩ := hu F hF hf
    obtain ⟨_,_,_,_,_,_,_,_,_,hb,_⟩ := h.exists
    have h' := ready_eventually F ha h1 (by positivity : 0 < 3/4*H) hH.le hb.pos.le
      (fun i => (hb.pos_m i).le) j
    filter_upwards [h,h'] with l hl hr
    obtain ⟨hfreq,_,_,_,_,_,_,_,hres,_⟩ := hl
    exact hr _ ⟨hfreq.1,hfreq.2.le⟩ hres

end Gsqg.ComparisonTail
