module

public import Gsqg.EarlyFinal
public import Gsqg.EarlyTrace

@[expose] public section

/-!
# Early and terminal graph inputs to Lemma 5.10

The slow graph and the selected late graph live on different time
intervals. Only the latter's physical value at the join is passed
to the backwards transport construction.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.EarlyGraph
open EarlyKernel (Domain)
open EarlyTensor EarlyHigher EarlyFinal EarlyNumerics EarlyVertical
open EarlyTrace (onTime)
open LevelVelocity (slice transport)
open LevelGraph (W cylinder bands Admissible)
open LevelComparison (domain rescale)
open Partials (mixed)
open StripTimes

variable {m n : ℕ} {P : Weighted.Front} {α κ l C H D E C₆ c c₁ T B : ℝ}
  {I : Set ℝ} {lam ν χ r : ℝ → ℝ} {g : Point → Point}
  {η : Point → ℝ} {V F : Domain T → Point}
  {Z Y : LevelGraph.Point → ℝ} {ρ : ℝ → ℝ}

/-- The reference scalar is exactly the zero graph at the initial
time. No condition on the values of a graph outside the bands is used. -/
theorem initial_slice (ha : Admissible P.ε I (Weighted.p P) Y)
    (h : ∀ x, ∀ y ∈ bands P.ε, Y ((0,x),y) = 0)
    (x : Point) : slice (W (Weighted.p P) lam Y) 0 x =
      LevelComparison.scalar (Weighted.p P) 0 x := by
  rw [← LevelComparison.scalar_eq]
  unfold LevelComparison.scalar LevelGraph.levels
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ bands P.ε
  · have he : rescale Y 0 (lam 0) (LevelComparison.projection (x,y)) = 0 :=
      h _ y hy
    simp [Set.indicator,LevelComparison.displacement,he]
  · simp [Set.indicator,ha.support_bands hy]

/-- Uniform hypotheses on the slow graph. Its spatial bounds suffice
for the joint jet estimate, using one more bounded spatial order. -/
structure Slow (m : ℕ) (P : Weighted.Front) (l H : ℝ) (I : Set ℝ)
    (Y : LevelGraph.Point → ℝ) (lam ν χ r : ℝ → ℝ)
    (g : Point → Point) (V : Domain T → Point) : Prop where
  sub : Icc 0 T ⊆ I
  regular : UniqueDiffOn ℝ I
  admissible : Admissible P.ε I (Weighted.p P) Y
  odd : ∀ t : Time T, ∀ x, ∀ y ∈ bands P.ε, Y ((t,-x),-y) = -Y ((t,x),y)
  initial : ∀ x, ∀ y ∈ bands P.ε, Y ((0,x),y) = 0
  slices : ∀ t : Time T, ContDiffOn ℝ (m+2:ℕ) (rescale Y t (lam t)) (domain P.ε)
  size : ∀ t : Time T, ∀ i j : ℕ, i+j ≤ m+2 → ∀ z ∈ interior (domain P.ε),
    |mixed i j (rescale Y t (lam t)) z| ≤ H*epsilon l^3
  smooth : ContDiffOn ℝ 1 (W (Weighted.p P) lam Y) (cylinder I)
  equation : ∀ t : Time T, ∀ x : Point,
    let w := W (Weighted.p P) lam Y
    transport I w (χ t) (r t)
      (ν t • Kernel.convolve g (slice w t) x + V (t,x)) t x.1 x.2 = 0

theorem Slow.profile (h : Slow m P l H I Y lam ν χ r g V) (t : Time T) :
    Profile (onTime (W (Weighted.p P) lam Y)) t (85/100) (115/100) := by
  intro x
  obtain ⟨hr,h₁,h₀⟩ := EarlyTrace.end_profile (lam := lam) h.admissible h.regular
    (h.sub t.property) (h.odd t) x
  exact ⟨hr,fun hx => h₁ (by linarith),fun hx => h₀ (by linarith)⟩

/-- Terminal perturbation in unscaled horizontal coordinates. -/
structure Late (m : ℕ) (P : Weighted.Front) (l T D C₆ c : ℝ) (I : Set ℝ)
    (Z Y : LevelGraph.Point → ℝ) : Prop where
  mem : T ∈ I
  regular : UniqueDiffOn ℝ I
  admissible : Admissible P.ε I (Weighted.p P) Z
  odd : ∀ x, ∀ y ∈ bands P.ε, Z ((T,-x),-y) = -Z ((T,x),y)
  smooth : ContDiffOn ℝ m (rescale Z T 1 - rescale Y T 1) (domain P.ε)
  size : ∀ i j : ℕ, i+j ≤ m → ∀ z ∈ interior (domain P.ε),
    |mixed i j (rescale Z T 1 - rescale Y T 1) z| ≤ q l ^ D * LevelComparison.errorWeight c C₆ l

/-- Only the two exterior fields, after multiplying by the fixed
vertical cutoff. The oddness conditions can also be stated for
their sum, as a consequence of parity in Lemma 5.4. -/
structure Exterior (m : ℕ) (α l E c₁ : ℝ) (η : Point → ℝ)
    (V F : Domain T → Point) : Prop where
  cutoff : ∀ x : Point, |x.2| ∈ Icc (7/10:ℝ) (13/10) → η x = 1
  exterior : BddJet m (epsilon l) (cut η V + cut η F)
  perturbation : BddJet m
    (E * (Real.exp (α/100*Real.sqrt l)*q l^1000) * Real.exp (-(c₁*nextScale l))) (cut η F)
  odd : ∀ (t : Time T) x, (cut η V + cut η F) (t,-x) = -(cut η V + cut η F) (t,x)


/-- Early transport for the selected graph at the join, including the
mollified initial datum. The constants controlling each derivative of
the mollified datum depend only on the reference front and the order. -/
theorem of_graphs (P : Weighted.Front) (he : P.ε ≤ 1/10) (n : ℕ)
    (hα : 0 < α) (h1 : α < 1) (κ : ℝ) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ x, 1 < |x| → ρ x = 0) (hρe : ∀ x, ρ (-x) = ρ x)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (D E C₆ : ℝ) (hc : 0 < c) (hcc : c ≤ c₁/16) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ l : ℝ in atTop, ∀ (T d : ℝ), 0 < d →
      ∀ (ν χ r lam : ℝ → ℝ) (h : Frame l C T ν χ r lam), lam T = q l ^ exponent α →
      ∀ (η : Point → ℝ) (V F : Domain T → Point), Exterior (n+2) α l E c₁ η V F →
      ∀ (I I' : Set ℝ) (Y Z : LevelGraph.Point → ℝ),
      let g := Kernel.velocity (Kernel.potential α κ ρ d⁻¹)
      Slow (n+2) P l H I Y lam ν χ r g V →
      Late (n+2) P l T D C₆ c I' Z Y →
      let b := onTime (T := T) (W (Weighted.p P) lam Y)
      let f := slice (W (Weighted.p P) lam Z) T
      let t₀ : Time T := ⟨0,left_mem_Icc.mpr h.time⟩
      BddJet (n+3) B b ∧
      ∃ w, Solution (n+2) l c g ν χ r η V F b f w ∧
        (∀ (t : Time T) x, w (t,-x) = w (t,x)) ∧
        (∀ (t : Time T) x, gradSize (fun y => w (t,y)) x ≤ q l) ∧
        (∀ (t : Time T) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
          target l c + epsilon l ^ 2) ∧
        ∀ R w₀ Cₘ : ℝ, 1 ≤ R → 0 < w₀ → 1 ≤ Cₘ →
          let w' := fun x => w (t₀,x)
          StripMollify.S3 R w₀ (q l^Cₘ) (n+2) (referenceBound P he) w'
            (StripMollify.initial R (Real.exp (-4*q l^Cₘ)) w₀ w') := by
  obtain ⟨B,hB,hb⟩ := EarlyTrace.background_mixed P he (n+3) H hH
  have ha : 0 ≤ exponent α := by unfold exponent; positivity
  obtain ⟨J,hj⟩ := EarlyTrace.eventual_terminal P he (n+1) (exponent α) D H C₆ c ha hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,hj,st_early n hα h1 κ hρ hs hB hC E J hc hcc,
    eventually_ge_atTop 0,tendsto_q.eventually_ge_atTop (2*(4+B))]
    with l hb hj hsol hl hq
  intro T d hd ν χ r lam h hlam η V F hV I I' Y Z g hY hZ b f t₀
  let t₁ : Time T := ⟨T,right_mem_Icc.mpr h.time⟩
  obtain ⟨hwB,hwB'⟩ := hb hY.sub Y lam hY.slices hY.size hY.smooth.continuousOn
  have hsY : ContDiffOn ℝ (n+3:ℕ) (rescale Y T (lam T)) (domain P.ε) :=
    (hY.slices t₁).of_le (by exact_mod_cast (show n+3 ≤ n+4 by omega))
  obtain ⟨hprof,herr,hf⟩ := hj T Z Y lam hlam hsY hZ.smooth
    (fun i j hij => hY.size t₁ i j (by omega)) hZ.size I'
    hZ.admissible hZ.regular hZ.mem hZ.odd b B h.time hwB (fun _ => rfl)
  have hin : Inputs (n+2) α l B E J c c₁ g ν χ r η V F b f :=
    ⟨hV.cutoff,hV.exterior,hV.perturbation,hwB,
      EarlyTrace.original hY.sub hY.regular hY.smooth hY.equation,
      hY.profile,hf,hprof,herr⟩
  obtain ⟨w,hw⟩ := hsol T d hd ν χ r lam h η V F b f hin
  have hm : 2 ≤ n+2 := by omega
  have hf' (x : Point) : f (-x) = f x :=
    hZ.admissible.W_even (lam := lam) hZ.regular hZ.mem x.1 x.2 hZ.odd
  have heven := hw.even (by omega) (Kernel.velocity_odd α κ hρe d⁻¹) hV.odd hf'
  have hb' := EarlySmooth.restrict_order (Nat.le_succ (n+2)) hwB
  refine ⟨hwB,w,hw,heven,fun t x => (hw.gradient hl hc hm hb' t x).trans hq,?_,?_⟩
  · intro t x
    exact (abs_sub_le _ (b (t,x)) _).trans
      (add_le_add (hw.estimate t 0 0 (by omega) x) (hwB' t 0 0 (by omega) x))
  · intro R w₀ Cₘ hR hw₀ hCₘ
    exact hw.initial_s3 hl hc hm hb' he t₀
      (initial_slice hY.admissible hY.initial) (heven t₀) hR hw₀ hCₘ hq

/-- Early contribution to (S2), uniform on the whole plane. -/
theorem early_vertical {b w : Domain T → ℝ} {f : Point → ℝ}
    (hf : Frame l C T ν χ r lam)
    (hw : Solution m l c g ν χ r η V F b f w)
    (hD : 0 ≤ D) (hg : EarlyVelocity.Strip (5/4) D g) :
    IntervalIntegrable (fun t => ν t * D) volume 0 T ∧
    (∫ t in (0:ℝ)..T, ν t * D) ≤ mass (q l)*D ∧
    ∀ (t : Time T) (x : Point),
      |(ν t • Kernel.convolve g (fun y => w (t,y)) x).2| ≤ ν t * D := by
  refine ⟨(hf.nu.mul continuousOn_const).intervalIntegrable_of_Icc hf.time,?_,?_⟩
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right hf.integral hD
  intro t x
  have hh := hg (fun y => w (t,y)) 1 zero_le_one
    (fun y => by rw [abs_of_nonneg (hw.profile t y).1.1]; exact (hw.profile t y).1.2)
    (fun y hy => (hw.profile t y).2.2 ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hy.le)) x
  rw [mul_one] at hh
  rw [← Real.norm_eq_abs]
  apply (norm_snd_le _).trans
  rw [norm_smul,Real.norm_of_nonneg (hf.nonneg t t.property)]
  exact mul_le_mul_of_nonneg_left hh (hf.nonneg t t.property)


section Exterior
open scoped ContDiff
open Metric

/-- We use a slightly smaller closed support than the two available
bands to avoid requiring a jet of the rough field across their edges. -/
def region : Set Point := {x | |x.2| ∈ Ioo (1/2:ℝ) (3/2)}

theorem region_open : IsOpen region := isOpen_Ioo.preimage continuous_snd.abs

def bump : ContDiffBump (1 : ℝ) := ⟨3/10,2/5,by norm_num,by norm_num⟩
def factor (s : ℝ) := bump s + bump (-s)
def cutoff (x : Point) := factor x.2

theorem factor_even (s : ℝ) : factor (-s) = factor s := by
  simp [factor,add_comm]

theorem factor_support (s : ℝ) (h : |s| ≤ 3/5 ∨ 7/5 ≤ |s|) : factor s = 0 := by
  have hh : ∀ y : ℝ, |y| = |s| → bump y = 0 := by
    intro y hy
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    change 2/5 ≤ |y-1|
    have h₁ := abs_sub_abs_le_abs_sub y 1
    have h₂ := abs_sub_abs_le_abs_sub (1:ℝ) y
    rw [abs_one] at h₁
    rw [abs_one,abs_sub_comm] at h₂
    rcases h with h|h <;> linarith
  rw [factor,hh s rfl,hh (-s) (abs_neg s),add_zero]

theorem cutoff_one (x : Point) (h : |x.2| ∈ Icc (7/10:ℝ) (13/10)) :
    cutoff x = 1 := by
  have h₁ : bump |x.2| = 1 := by
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq]
    change abs (abs x.2 - 1) ≤ 3/10
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have h₂ : bump (-|x.2|) = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq]
    change 2/5 ≤ abs (-abs x.2 - 1)
    linarith [neg_le_abs (-|x.2| - 1),abs_nonneg x.2]
  have hh : factor |x.2| = 1 := by rw [factor,h₁,h₂,add_zero]
  rcases le_total 0 x.2 with h|h
  · rwa [abs_of_nonneg h] at hh
  · rwa [abs_of_nonpos h,factor_even] at hh

theorem cutoff_off (x : Point) (hx : x ∉ region) :
    cutoff =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
  by_cases h : |x.2| < 3/5
  · filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact factor_support y.2 (.inl (le_of_lt hy))
  · have h' : 7/5 < |x.2| := by
      by_contra! h'
      exact hx ⟨by linarith,by linarith⟩
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h')] with y hy
    exact factor_support y.2 (.inr (le_of_lt hy))

theorem factor_smooth : ContDiff ℝ ∞ factor :=
  bump.contDiff.add (bump.contDiff.comp contDiff_id.neg)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := factor_smooth.comp contDiff_snd

theorem cutoff_bounds (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i cutoff x‖ ≤ A := by
  have hc : HasCompactSupport factor := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-2) 2) isCompact_Icc ?_
    intro y hy
    by_contra hn
    exact hy (factor_support y (.inr (by
      by_contra! h
      exact hn (abs_le.mp (h.le.trans (by norm_num : (7/5:ℝ) ≤ 2))))))
  obtain ⟨A,hA,hh⟩ := hc.exists_bound_iteratedFDeriv factor_smooth m
  refine ⟨A,hA,?_⟩
  intro i hi x
  let P := ContinuousLinearMap.snd ℝ ℝ ℝ
  change ‖iteratedFDeriv ℝ i (factor ∘ P) x‖ ≤ A
  rw [P.iteratedFDeriv_comp_right (n := ∞) factor_smooth x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hh i hi (P x))
  have hp : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  simpa using (show ‖P‖^i ≤ 1 from pow_le_one₀ (norm_nonneg _) hp)

/-- Local estimates on the open vertical bands supplied by the exterior
field construction. Only the values are required to be jointly continuous. -/
structure BandField (m : ℕ) (K : ℝ) (V : Domain T → Point) : Prop where
  cont : ContinuousOn V {p | p.2 ∈ region}
  odd : ∀ t : Time T, ∀ x ∈ region, V (t,-x) = -V (t,x)
  bounds : ∀ t : Time T, LevelComparison.Bounded region (m+1) K (fun x => V (t,x))

variable {A K : ℝ}

theorem cut_off (V : Domain T → Point) (t : Time T) (x : Point) (hx : x ∉ region) :
    (fun y => cut cutoff V (t,y)) =ᶠ[𝓝 x] (fun _ => (0:Point)) := by
  filter_upwards [cutoff_off x hx] with y hy
  change cutoff y • V (t,y) = 0
  rw [show cutoff y = 0 from hy,zero_smul]

theorem BandField.parity (h : BandField m K V) (t : Time T) (x : Point) :
    cut cutoff V (t,-x) = -cut cutoff V (t,x) := by
  unfold cut cutoff
  simp only [Prod.snd_neg,factor_even]
  by_cases hx : x ∈ region
  · rw [h.odd t x hx,smul_neg]
  · have hh : factor x.2 = 0 := (cutoff_off x hx).eq_of_nhds
    simp [hh]

theorem BandField.joint (h : BandField m K V) : Continuous (cut cutoff V) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 ∈ region
  · have hv := h.cont.continuousAt
      ((region_open.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' region from hp))
    exact (cutoff_smooth.continuous.comp continuous_snd).continuousAt.smul hv
  · refine continuousAt_const.congr (f := fun _ => (0:Point)) ?_
    filter_upwards [(continuous_snd.tendsto p).eventually (cutoff_off p.2 hp)] with q hq
    change 0 = cutoff q.2 • V q
    rw [show cutoff q.2 = 0 from hq,zero_smul]

theorem BandField.slice (h : BandField m K V) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hbound : ∀ i ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ i cutoff x‖ ≤ A)
    (t : Time T) :
    LevelComparison.Bounded univ (m+1) (2^(m+1)*A*K) (fun y => cut cutoff V (t,y)) := by
  have hc : ContDiffOn ℝ (m+1:ℕ) cutoff region := (cutoff_smooth.of_le (by simp)).contDiffOn
  have hh := hc.smul (h.bounds t).reg
  refine ⟨?_,?_⟩
  · apply ContDiff.contDiffOn
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ region
    · exact hh.contDiffAt (region_open.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (cut_off V t x hx)
  · intro k hk x _
    rw [iteratedFDerivWithin_univ]
    by_cases hx : x ∈ region
    · have hi := norm_iteratedFDerivWithin_smul_le hc (h.bounds t).reg
        region_open.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
      rw [iteratedFDerivWithin_of_isOpen _ region_open hx] at hi
      refine hi.trans (le_trans (b := 2^k*A*K) ?_ ?_)
      · rw [show (2:ℝ)^k = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) by
          rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat],
          Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [iteratedFDerivWithin_of_isOpen _ region_open hx]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hbound i (by omega) x) (by positivity))
          ((h.bounds t).bound (k-i) (by omega) x hx) (norm_nonneg _) (by positivity)
      · gcongr; norm_num
    · rw [((cut_off V t x hx).iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
      | succ k => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

theorem BandField.jet (h : BandField m K V) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hbound : ∀ i ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ i cutoff x‖ ≤ A) :
    BddJet m (2^(m+1)*A*K) (cut cutoff V) :=
  EarlyTrace.joint_jet h.joint (by positivity)
    (fun t => (h.slice hK hA hbound t).early T)

open Real

def coarse (α l C D : ℝ) := C * q l ^ D * exp (α/100*√l) ^ (-α/2)
def rough (α l E c₁ : ℝ) := E * (exp (α/100*√l) * q l ^ 1000) * exp (-(c₁*nextScale l))

theorem cost (hα : 0 < α) (hc : 0 < c₁) (C D E : ℝ) :
    ∀ᶠ l : ℝ in atTop, coarse α l C D + rough α l E c₁ ≤ epsilon l := by
  have h₁ := log_losses (log (max 1 (2*C))) D 1
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/12 < 1/2)
    (by positivity : 0 < α^2 / 200)
  have h₂ := log_losses 0 0 1
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/12 < 5/4) (half_pos hc)
  filter_upwards [h₁,h₂,exterior_loss α hc (2*E),eventually_gt_atTop 0] with l h₁ h₂ h₃ hl
  have hq := q_pos l
  have hp : 0 < max 1 (2*C) := zero_lt_one.trans_le (le_max_left _ _)
  have ha : 2*coarse α l C D ≤ epsilon l := by
    unfold coarse
    rw [← mul_assoc,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right (1:ℝ) (2*C)) (by positivity)) (by positivity)) ?_
    rw [epsilon_eq hl,← log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),
      log_rpow hq,log_rpow (exp_pos _),log_exp,log_exp,Real.sqrt_eq_rpow]
    linarith
  have hb : outer l c₁ ≤ epsilon l := by
    rw [outer,epsilon_eq hl,Real.exp_le_exp,nextScale]
    linarith
  unfold rough
  linarith only [ha,hb,h₃]

/-- From the separated derivative estimates of Lemma 5.4 to the
global cutoff fields of Lemma 5.10. The rough component is never
evaluated close to the source, even when differentiating the cutoff. -/
theorem of_bands (m : ℕ) (hα : 0 < α) (hc : 0 < c₁)
    (hC : 0 ≤ C) (D : ℝ) (hE : 0 ≤ E) :
    ∃ E' : ℝ, 0 ≤ E' ∧ ∀ᶠ l : ℝ in atTop, ∀ {T : ℝ} (V F : Domain T → Point),
      BandField m (coarse α l C D) V → BandField m (rough α l E c₁) F →
      Exterior m α l E' c₁ cutoff V F := by
  obtain ⟨A,hA,hb⟩ := cutoff_bounds (m+1)
  let K := 2^(m+1)*A
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K*E,mul_nonneg hK hE,?_⟩
  filter_upwards [cost hα hc (K*C) D (K*E)] with l hl
  intro T V F hV hF
  have hq := q_pos l
  have hv := hV.jet (by unfold coarse; positivity) hA hb
  have hf := hF.jet (by unfold rough; positivity) hA hb
  have h₁ : K*coarse α l C D = coarse α l (K*C) D := by unfold coarse; ring
  have h₂ : K*rough α l E c₁ = rough α l (K*E) c₁ := by unfold rough; ring
  change BddJet m (K*coarse α l C D) (cut cutoff V) at hv
  change BddJet m (K*rough α l E c₁) (cut cutoff F) at hf
  rw [h₁] at hv
  rw [h₂] at hf
  refine ⟨cutoff_one,EarlyBounds.jet_mono (hv.add hf) hl,hf,?_⟩
  intro t x
  rw [Pi.add_apply,Pi.add_apply,hV.parity,hF.parity]
  abel

end Exterior
end Gsqg.EarlyGraph
