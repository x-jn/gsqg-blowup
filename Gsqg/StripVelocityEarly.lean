module

public import Gsqg.StripVelocityJets
public import Gsqg.ComparisonGeneral

@[expose] public section

/-!
# The pre-wave matrix estimate in (S4)

Both parts of the closed interval before s_e are included. On the
physical early interval use the difference produced by the transport
theorem, and between the joining clock and s_e use the uniform bound
on displacement. The scale threshold works simultaneously at all
orders of inverse powers of Q.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace Gsqg.StripVelocityEarly

open StripTimes (q q_pos q_ge_one epsilon nextScale)
open EarlyNumerics (target)
open StripVelocityCore (background beta)
open LevelVelocity (Kd slice)
open ComparisonResidual (joined Profile slab)

variable {l c α M : ℝ}

/-- The same cutoff length as in the general strip. -/
def length (α M l : ℝ) := exp (α/100 * √l) / (100 * q l ^ M)

theorem length_pos (α M l : ℝ) : 0 < length α M l := by
  have := q_pos l
  unfold length
  positivity

theorem length_large (hα : 0 < α) (M : ℝ) :
    ∀ᶠ l : ℝ in atTop, 8 ≤ length α M l := by
  have h := StripTimes.log_losses (log 8 + log 100) M 0
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by positivity : 0 < α/100)
  filter_upwards [h] with l h
  have hq := q_pos l
  rw [length,le_div_iff₀ (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num : (8:ℝ) ≠ 0) (by positivity),
    log_mul (by norm_num : (100:ℝ) ≠ 0) (by positivity),log_rpow hq,log_exp,Real.sqrt_eq_rpow]
  linarith

theorem sizes (hα : 0 < α) (hc : 0 < c) (M : ℝ) :
    ∀ᶠ l : ℝ in atTop, 1 ≤ l ∧ 8 ≤ length α M l ∧
      target l c ≤ epsilon l ^ 2 ∧ length α M l ^ (-1-α) ≤ epsilon l ^ 2 := by
  have ht := StripTimes.log_losses 0 0 2
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/12 < 5/4) (half_pos hc)
  filter_upwards [eventually_ge_atTop 1,length_large hα M,ht,
    StripTimes.strip_comparisons hα hc 0 M] with l hl hd ht hs
  have h := hs.2.1
  rw [rpow_zero,one_mul] at h
  refine ⟨hl,hd,?_,?_⟩
  · rw [target,StripTimes.epsilon_eq (zero_lt_one.trans_le hl),← exp_natCast_mul,
      exp_le_exp,nextScale]
    norm_num
    linarith
  · refine (rpow_le_rpow_of_exponent_le (show 1 ≤ length α M l by linarith)
      (by linarith : -1-α ≤ -α)).trans ?_
    exact (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
      (exp_pos _).le).trans h

theorem q_mono {L : ℝ} (hl : 1 ≤ l) (hL : l ≤ L) : q l ≤ q L := by
  have hp := zero_lt_one.trans_le hl
  rw [← log_le_log_iff (q_pos _) (q_pos _),StripTimes.log_q hp,
    StripTimes.log_q (hp.trans_le hL)]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (log_nonneg hl))
    (mul_le_mul_of_nonneg_left (log_le_log hp hL) (by norm_num)) 2

/-- Move the order-dependent lower cutoff into the constant. This
quantifier order allows every n at any single sufficiently large l. -/
theorem rapid :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ l : ℝ, 1 ≤ l → ∀ n : ℕ,
      epsilon l ^ 2 ≤ C n * (q l)⁻¹ ^ n := by
  have hh (n : ℕ) : ∃ L : ℝ, ∀ l : ℝ, L ≤ l → epsilon l ≤ (q l)⁻¹ ^ n := by
    obtain ⟨L,hL⟩ := eventually_atTop.1 (StripTimes.strip_comparisons zero_lt_one zero_lt_one n 1)
    refine ⟨L,?_⟩
    intro l hl
    have hb := (hL l hl).2.2.1
    rwa [rpow_neg (q_pos _).le,rpow_natCast,← inv_pow] at hb
  choose L hL using hh
  refine ⟨fun n => q (L n) ^ n,fun n => pow_pos (q_pos _) _,?_⟩
  intro l hl n
  have hq := q_pos l
  have hl' := zero_lt_one.trans_le hl
  have he : epsilon l ≤ 1 := by
    rw [epsilon,exp_le_one_iff]
    unfold nextScale
    exact neg_nonpos.mpr (by positivity)
  have he' : epsilon l ^ 2 ≤ epsilon l := by
    rw [sq]
    exact mul_le_of_le_one_left (exp_pos _).le he
  apply he'.trans
  rcases le_total (L n) l with h|h
  · exact (hL n l h).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (q_ge_one _)))
  · rw [inv_pow,← div_eq_mul_inv]
    exact he.trans ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hq.le (q_mono hl h) n))

section Profile

variable {P : Weighted.Front} {τ T f S A : ℝ} {ν lam : ℝ → ℝ}
    {Z : LevelGraph.Point → ℝ} {Z₁ : ℝ → ℝ → ℝ} {w : EarlyKernel.Domain τ → ℝ}

theorem zero_graph (p : ℝ → ℝ) (z : Point) :
    LevelComparison.scalar p 0 z = background p z := by
  rw [LevelComparison.scalar,LevelGraph.levels,background,LevelGraph.tail,
    ← integral_indicator measurableSet_Ioi]
  simp only [LevelComparison.displacement,Pi.zero_apply,sub_zero]
  rfl

/-- Supremum control up to the onset of the wave, including the
physical joining time. The sign-changing density is bounded on the
entire real line. -/
theorem before_wave {B : ℝ} (hb : ∀ y, |Weighted.p P y| ≤ B)
    (he : target l c ≤ epsilon l ^ 2)
    (hw : ∀ (t : Icc 0 τ) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
      target l c + epsilon l ^ 2)
    (hc : TimeChange.Change τ T ν)
    (ha : LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z)
    (hz : ComparisonLate.Windows l f S τ T A P.ε ν Z Z₁)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hs : TimeChange.clock T ν t ≤ -S) (x : Point) :
    |joined w (LevelGraph.W (Weighted.p P) lam Z) t x - background (Weighted.p P) x| ≤
      max 2 (2 * B) * epsilon l ^ 2 := by
  by_cases h : t ≤ τ
  · let v : Icc 0 τ := ⟨t,ht.1,h⟩
    have h' := hw v x
    rw [zero_graph] at h'
    rw [show joined w (LevelGraph.W (Weighted.p P) lam Z) t = fun z => w (v,z)
      from ComparisonResidual.joined_before w _ v]
    exact (h'.trans (by linarith : target l c + epsilon l ^ 2 ≤ 2 * epsilon l ^ 2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have ht' : t ∈ Icc τ T := ⟨le_of_not_ge h,ht.2⟩
  have hs' := hc.strict.monotoneOn (left_mem_Icc.mpr hc.start) ht' ht'.1
  rw [joined,ComparisonResidual.splice,ite_eq_right h]
  exact (ComparisonLate.profile_bound ha ht' hb (sq_nonneg _) x
    (hz.left t ht' ⟨hs',hs⟩ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Profile

/-- Pre-wave assertion in (S4). The inputs here are precisely the
early pointwise estimate of EarlyGraph.of_graphs, the graph and clock
on the late interval and the profile and regularity of the joined
scalar from (S1). Neither the constants nor the threshold depend
on any one of the assigned data. -/
theorem st_S4_early (P : Weighted.Front) (he : P.ε ≤ 1/10)
    {ρ : ℝ → ℝ} {Cρ : ℝ}
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hχ : TruncatedDrift.Window ρ)
    (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (M : ℝ) :
    0 < beta α P.ε (Weighted.p P) ∧
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {τ T f S A Q : ℝ} {ν lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
        {Z₁ : ℝ → ℝ → ℝ} {w : EarlyKernel.Domain τ → ℝ},
      (∀ (t : Icc 0 τ) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
        target l c + epsilon l ^ 2) →
      TimeChange.Change τ T ν →
      LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z →
      ComparisonLate.Windows l f S τ T A P.ε ν Z Z₁ →
      let U := joined w (LevelGraph.W (Weighted.p P) lam Z)
      ContinuousOn U.uncurry (slab (Icc 0 T)) → Profile (Icc 0 T) Q U →
      ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ≤ -S → ∀ n : ℕ,
        ‖fderiv ℝ (Kd ρ α (length α M l) (U t)) 0 -
          EarlyStretch.base (beta α P.ε (Weighted.p P))‖ ≤ C n * (q l)⁻¹ ^ n := by
  have hp := KernelProfile.Signed.front P he
  obtain ⟨B,hB⟩ := LevelVelocity.front_bound P
  have hb (y) : |Weighted.p P y| ≤ (B:ℝ) := by simpa [Real.norm_eq_abs] using hB y
  obtain ⟨K,hK,hk⟩ := StripVelocityJets.matrix_error hρ hα h1 hχ hp
  obtain ⟨C,hC,hrapid⟩ := rapid
  let R := max 2 (2 * (B:ℝ))
  let E := TruncatedDrift.errorConst α (Weighted.p P) 1
  have hR : 0 < R := lt_max_of_lt_left (by norm_num)
  have hpos := add_pos_of_pos_of_nonneg (mul_pos hK hR) (abs_nonneg E)
  refine ⟨StripVelocityCore.beta_pos hα h1 hp,
    fun n => (K * R + |E|) * C n,fun n => mul_pos hpos (hC n),?_⟩
  filter_upwards [sizes hα hc M] with l h
  intro τ T f S A Q ν lam Z Z₁ w hw hclock ha hz U hu hprof t ht hs n
  have hm : Continuous (U t) :=
    hu.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht,trivial⟩)
  have hdiff : ∀ z, |U t z - background (Weighted.p P) z| ≤ R * epsilon l ^ 2 :=
    before_wave hb h.2.2.1 hw hclock ha hz t ht hs
  refine (hk h.2.1 hm.aestronglyMeasurable (hprof.range t ht) (hprof.plateau t ht)
    (hprof.support t ht) hdiff).trans ?_
  have hd : 0 ≤ length α M l ^ (-1-α) := rpow_nonneg (length_pos _ _ _).le _
  calc
    _ ≤ K * (R * epsilon l ^ 2) + |E| * epsilon l ^ 2 :=
      add_le_add le_rfl (mul_le_mul (le_abs_self E) h.2.2.2 hd (abs_nonneg _))
    _ = (K*R + |E|) * epsilon l ^ 2 := by ring
    _ ≤ (K*R + |E|) * (C n * (q l)⁻¹ ^ n) :=
      mul_le_mul_of_nonneg_left (hrapid l h.1 n) hpos.le
    _ = _ := by ring

section Assigned
open StripSpace StripSource Scales ComparisonAssembly MovingFrame
open ComparisonResidual (weight)
open ComparisonGeneral (Constants Output scalar Data)
open EarlyKernel (Domain)

theorem length_eq (α b Cw : ℝ) (j : ℕ) :
    length α (Cw+6) (L b j) = cutoffLength α b Cw j := rfl

def matrix (α d : ℝ) (U : Path) (t : ℝ) : Mat :=
  fderiv ℝ (Kd GevreyBump.ρ α d (U t)) 0

theorem continuous_trace {T Q d : ℝ} {U : Path} (h1 : α < 1) (hd : 0 < d)
    (hu : ContinuousOn U.uncurry (slab (Icc 0 T))) (hp : Profile (Icc 0 T) Q U) :
    ContinuousOn (matrix α d U) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, traceless (matrix α d U t) := by
  have hc : Continuous (fun q : Icc 0 T × Point => U q.1 q.2) :=
    hu.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun q => ⟨q.1.property,trivial⟩)
  have h := MatrixContinuity.strip_gradient (W := fun t : Icc 0 T => U t)
    (GevreyBump.cutoff.smooth.of_le (by simp)) GevreyBump.cutoff.support
    (HeatKernel.coefficient α) h1 hd hc (fun t => hp.range t t.property)
    (fun t z hz => hp.plateau t t.property z (by linarith))
  unfold matrix
  simp only [LevelVelocity.Kd_matrix,LevelVelocity.Gd]
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr h.1,fun t ht => h.2 ⟨t,ht⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
/-- Preserve the actual early solution selected by the comparison
construction and the assigned kernel and clock in the conclusion. -/
theorem uniform {γ Cw : ℝ} (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : Constants) (hα : 0 < α) (h1 : α < 1) :
    0 < beta α P.ε (Weighted.p P) ∧
    ∃ K : ℕ → ℝ, (∀ m, 0 < K m) ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {m : ℕ} {a : Parameters} {b C CV : ℝ} {j : ℕ} {N : a.space → ℝ → Mat}
        {F : ∀ x, Frame (b^40) (N x)} {G : AssignedExterior.Geometry F j C γ}
        {v : Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
        {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
      a.α = α → L b j = l → Data P k m E x τ S f b₀ Z Y V₀ V₁ →
      ∀ w : Domain τ → ℝ, Output P he k m E x τ f Z Y V₀ V₁ w →
      let U := joined w (scalar P (F x) f Z)
      let A := matrix α (cutoffLength α b Cw j) U
      ContinuousOn A (Icc 0 (b^40)) ∧ (∀ t ∈ Icc 0 (b^40), traceless (A t)) ∧
      ∀ t ∈ Icc 0 (b^40), TimeChange.clock (b^40) (weight (F x) α j) t ≤ -S →
        ∀ m : ℕ, ‖A t - EarlyStretch.base (beta α P.ε (Weighted.p P))‖ ≤
          K m * (Q b (j+1))⁻¹ ^ m := by
  obtain ⟨hp,K,hK,hb⟩ := st_S4_early P he GevreyBump.cutoff TruncatedDrift.gevrey_window
    hα h1 k.perturbation (Cw+6)
  refine ⟨hp,K,hK,?_⟩
  filter_upwards [hb,ComparisonGeneral.graph P he]
    with l hbound hgraph
  intro m a b C CV j N F G v E x τ S f b₀ Z Y V₀ V₁ heq hL h w ho
  subst α l
  have hd : 0 < cutoffLength a.α b Cw j := length_pos a.α (Cw+6) (L b j)
  have hs := hgraph hα h1 hd (k.lo_pos.trans_le h.frequency) h.join.start h.join.stop
    (ComparisonGeneral.matrix_cont G x) h.graph
  obtain ⟨Z₁,hz⟩ := h.windows
  have hc := ho.comparison.smooth.continuousOn
  have hr := ho.comparison.profile
  obtain ⟨hm,ht⟩ := continuous_trace h1 hd hc hr
  exact ⟨hm,ht,hbound ho.bound h.join.late.rescale hs.admissible hz hc hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
/-- The estimate needed by AssignedStretch.Entries.of_S4, with
the order-500 constant absorbed once for every assigned strip. -/
theorem uniform_500 {γ Cw : ℝ} (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : Constants) (hα : 0 < α) (h1 : α < 1) :
    0 < beta α P.ε (Weighted.p P) ∧
    ∀ᶠ l : ℝ in atTop,
      ∀ {m : ℕ} {a : Parameters} {b C CV : ℝ} {j : ℕ} {N : a.space → ℝ → Mat}
        {F : ∀ x, Frame (b^40) (N x)} {G : AssignedExterior.Geometry F j C γ}
        {v : Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
        {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
      a.α = α → L b j = l → Data P k m E x τ S f b₀ Z Y V₀ V₁ →
      ∀ w : Domain τ → ℝ, Output P he k m E x τ f Z Y V₀ V₁ w →
      let U := joined w (scalar P (F x) f Z)
      let A := matrix α (cutoffLength α b Cw j) U
      ContinuousOn A (Icc 0 (b^40)) ∧ (∀ t ∈ Icc 0 (b^40), traceless (A t)) ∧
      ∀ t ∈ Icc 0 (b^40), TimeChange.clock (b^40) (weight (F x) α j) t ≤ -S →
        ‖A t - EarlyStretch.base (beta α P.ε (Weighted.p P))‖ ≤
          Q b (j+1) * (Q b (j+1))⁻¹ ^ 500 := by
  obtain ⟨hp,K,_,h⟩ := uniform (γ := γ) (Cw := Cw) P he k hα h1
  refine ⟨hp,?_⟩
  filter_upwards [h,StripTimes.tendsto_q.eventually_ge_atTop (K 500)] with l h hq
  intro m a b C CV j N F G v E x τ S f b₀ Z Y V₀ V₁ heq hL hx w ho
  obtain ⟨hc,ht,hb⟩ := h heq hL hx w ho
  refine ⟨hc,ht,?_⟩
  intro t hT hs
  subst l
  have hq' : K 500 ≤ Q b (j+1) := hq
  have hQ := Scales.Q_pos b (j+1)
  exact (hb t hT hs 500).trans (mul_le_mul_of_nonneg_right hq' (by positivity))

end Assigned

end Gsqg.StripVelocityEarly
