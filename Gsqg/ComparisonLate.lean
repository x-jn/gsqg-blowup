module

public import Gsqg.ComparisonResidual
public import Gsqg.EarlyGraph
public import Gsqg.Stretch

@[expose] public section

/-!
# The vertical velocity budget of a late graph

The flat profile contributes no vertical velocity. Compare the signed
level indicators with this profile before integrating over the kernel.
The resulting estimate is uniform over the whole horizontal line. In
physical time integrate a primitive of the wave evaluated at the actual
clock, retaining its small terminal amplitude.
-/

noncomputable section
namespace Gsqg.ComparisonLate

open Set Real Filter MeasureTheory Metric
open LevelVelocity (slice Kd Gd)
open LevelGraph (bands tail)
open TimeChange StripTimes
open scoped Topology ContDiff

variable {I : Set ℝ} {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
  {e t d α P Cρ D A δ : ℝ} {ρ : ℝ → ℝ}

def flat (p : ℝ → ℝ) : Field := fun z => tail p z.2

theorem primitive (hp : Integrable p) (hc : Continuous p) :
    ContDiff ℝ 1 (tail p) := by
  have h : deriv (tail p) = fun y => -p y :=
    funext fun y => (LevelGraph.tail_deriv hp hc y).deriv
  rw [contDiff_one_iff_deriv,h]
  exact ⟨fun y => (LevelGraph.tail_deriv hp hc y).differentiableAt,hc.neg⟩

theorem flat_support (h : LevelGraph.Admissible e I p Z)
    (z : Point) (hz : 5/4 < |z.2|) : flat p z = 0 := by
  have hb (y : ℝ) (hy : y ∈ bands e) : |y| ≤ 11/10 := by
    rcases hy with hy|hy <;> rw [abs_le]
    · have hu : y ∈ Icc (1-e) (1+e) := hy
      constructor <;> linarith [h.narrow,hu.1,hu.2]
    · have hu : y ∈ Icc (-1-e) (-1+e) := hy
      constructor <;> linarith [h.narrow,hu.1,hu.2]
  unfold flat tail
  rcases lt_abs.mp hz with ha|ha
  · refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => h.support_bands ?_
    intro h'
    linarith [(abs_le.mp (hb _ h')).2,show z.2 < y from hy]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero,h.zero]
    intro y hy
    apply h.support_bands
    intro h'
    have h₀ : y ≤ z.2 := le_of_not_gt hy
    linarith [(abs_le.mp (hb _ h')).1]

/-- For the comparison with the zero graph the exceptional vertical
interval has length at most twice the displacement at the chosen X.
The graph is only needed on its two bands. -/
theorem profile_bound (h : LevelGraph.Admissible e I p Z) (ht : t ∈ I)
    (hP : ∀ y, |p y| ≤ P) (hd : 0 ≤ δ) (z : Point)
    (hs : ∀ y ∈ bands e, |Z ((t,lam t * z.1),y)| ≤ δ) :
    |slice (LevelGraph.W p lam Z) t z - flat p z| ≤ 2 * P * δ := by
  let X := lam t * z.1
  let S := {y : ℝ | z.2 < y + Z ((t,X),y)}
  let f := S.indicator p
  let g := (Ioi z.2).indicator p
  have hi : Integrable f := h.integrable_levels ht X z.2
  have hj : Integrable g := h.integrable.indicator measurableSet_Ioi
  have he : ∀ y ∈ (Icc (z.2-δ) (z.2+δ))ᶜ, f y - g y = 0 := by
    intro y hy
    by_cases hb : y ∈ bands e
    · have hp : |Z ((t,X),y)| ≤ δ := hs y hb
      have hm : y ∈ S ↔ y ∈ Ioi z.2 := by
        change z.2 < y + Z ((t,X),y) ↔ z.2 < y
        rcases lt_or_ge y (z.2-δ) with hl|hl
        · exact iff_of_false (not_lt.mpr (by linarith [(abs_le.mp hp).2]))
            (not_lt.mpr (by linarith))
        · have hu : z.2+δ < y := lt_of_not_ge (fun h' => hy ⟨hl,h'⟩)
          exact iff_of_true (by linarith [(abs_le.mp hp).1]) (by linarith)
      simp only [f,g,indicator,hm,sub_self]
    · simp [f,g,indicator,h.support_bands hb]
  have hb (y : ℝ) : ‖f y - g y‖ ≤ P := by
    simp only [f,g,indicator,Real.norm_eq_abs]
    split <;> split <;> simp only [sub_self,zero_sub,sub_zero,abs_neg,abs_zero]
      <;> first | exact hP y | exact (abs_nonneg _).trans (hP y)
  rw [slice,LevelGraph.W_eq_profile,MovingJoin.profile,flat,tail,
    ← integral_indicator measurableSet_Ioi]
  change |(∫ y, f y) - ∫ y, g y| ≤ _
  rw [← integral_sub hi hj,← setIntegral_eq_integral_of_forall_compl_eq_zero he,
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
    (fun y _ => hb y)).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

theorem flat_vertical (hp : Integrable p) (hc : Continuous p)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (x : Point) :
    (Kd ρ α d (flat p) x).2 = 0 := by
  let w := fun q : LevelGraph.Point => tail p q.2
  have hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder univ) :=
    ((primitive hp hc).comp contDiff_snd).contDiffOn
  have he := LevelVelocity.Kd_gradient hρ hα h1 hd hw (t := 0) (mem_univ _)
  change (Kd ρ α d (slice w 0) x).2 = 0
  rw [← he]
  let H := LevelGraph.potential (Gd ρ α d) w 0
  change fderiv ℝ H x (1,0) = 0
  by_cases hh : DifferentiableAt ℝ H x
  · have hu : HasDerivAt (fun _ : ℝ => H x) (fderiv ℝ H x (1,0)) x.1 := by
      exact hh.hasFDerivAt.comp_hasDerivAt x.1
        ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
    exact hu.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hh]
    rfl

theorem cutoff_compact (hρ : HeatCutoff.Cutoff ρ Cρ) (hd : 0 < d) (α : ℝ) :
    HasCompactSupport (VelocityPhysical.cutoff α ρ d) := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall 0 d,isCompact_closedBall _ _,?_⟩
  intro z hz
  have he : d < ‖z‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)
  exact (Kernel.velocity_support α (HeatKernel.coefficient α) (ρ := ρ)
    (fun t ht => hρ.support t ht.le) d⁻¹ z (by
      rw [lt_inv_mul_iff₀ hd, mul_one]; exact he)).eq_of_nhds

/-- The second component is bounded by the size of the deviation
from the unperturbed profile, uniformly in the cutoff length. -/
theorem vertical_difference (h : LevelGraph.Admissible e I p Z)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (hk : EarlyVelocity.Strip (5/4) D (VelocityPhysical.cutoff α ρ d))
    {u : Field} (hu : Continuous u) (hs : ∀ z : Point, 5/4 < |z.2| → u z = 0)
    (hB : 0 ≤ A) (hb : ∀ z, |u z - flat p z| ≤ A) (x : Point) :
    |(Kd ρ α d u x).2| ≤ D * A := by
  let k := VelocityPhysical.cutoff α ρ d
  have hi : Integrable k :=
    Kernel.velocity_integrable α _ hα h1 (hρ.smooth.of_le (by simp))
      (fun t ht => hρ.support t ht.le) (inv_pos.mpr hd)
  have hf : Continuous (flat p) := (primitive h.integrable h.density).continuous.comp continuous_snd
  have hc := cutoff_compact hρ hd α
  have he : Kernel.convolve k (u - flat p) x = Kd ρ α d u x - Kd ρ α d (flat p) x := by
    rw [Kernel.convolve]
    simp only [Pi.sub_apply,sub_smul]
    exact integral_sub (LevelVelocity.smul_left hi hc hu x) (LevelVelocity.smul_left hi hc hf x)
  have hb' := (norm_snd_le _).trans (hk (u-flat p) A hB hb
    (fun z hz => by rw [Pi.sub_apply,hs z hz,flat_support h z hz,sub_zero]) x)
  rwa [he,Prod.snd_sub,flat_vertical h.integrable h.density hρ hα h1 hd,
    sub_zero,Real.norm_eq_abs] at hb'

section Clock
variable {l f T τ lo : ℝ} {ν : ℝ → ℝ}

def perturbation (l f s : ℝ) :=
  epsilon l ^ 2 + Stretch.wave (nextScale l)⁻¹ f s

theorem perturbation_nonneg (l f s : ℝ) : 0 ≤ perturbation l f s := by
  unfold perturbation Stretch.wave
  positivity

def rate (T l f : ℝ) (ν : ℝ → ℝ) (t : ℝ) :=
  ν t * perturbation l f (clock T ν t)

def gain (l f : ℝ) := (nextScale l)⁻¹ ^ 38 / f

def antiderivative (l f s : ℝ) :=
  epsilon l ^ 2 * s + gain l f * exp (f*(nextScale l)⁻¹^40*s)

theorem antiderivative_deriv (hl : 0 < l) (hf : 0 < f) (s : ℝ) :
    HasDerivAt (antiderivative l f) (perturbation l f s) s := by
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  refine (((hasDerivAt_id' s).const_mul (epsilon l ^ 2)).add
    ((((hasDerivAt_id' s).const_mul (f*(nextScale l)⁻¹^40)).exp).const_mul (gain l f))
    ).congr_deriv ?_
  unfold perturbation Stretch.wave gain
  field_simp

def cost (l lo : ℝ) := q l ^ 2 * epsilon l ^ 2 + gain l lo

/-- Integrate the late bound directly in physical time. The wave costs
at most L^(-78)/(f L^(-40)) and the constant term uses the entire
clock length, not just the final window. -/
theorem clock_budget (hl : 0 < l) (hlo : 0 < lo) (hf : lo ≤ f)
    (h : Change τ T ν) (hv : ContinuousOn ν (Icc τ T))
    (hs : |clock T ν τ| ≤ q l ^ 2) :
    IntervalIntegrable (rate T l f ν) volume τ T ∧
    (∫ t in τ..T, rate T l f ν t) ≤ cost l lo := by
  have hp := hlo.trans_le hf
  have hd (t) (ht : t ∈ Icc τ T) :
      HasDerivWithinAt (antiderivative l f ∘ clock T ν) (rate T l f ν t) (Icc τ T) t :=
    ((antiderivative_deriv hl hp _).comp_hasDerivWithinAt t (h.derivative t ht)).congr_deriv
      (mul_comm _ _)
  have hclock : ContinuousOn (clock T ν) (Icc τ T) :=
    fun _ ht => (h.derivative _ ht).continuousWithinAt
  have hrate : ContinuousOn (rate T l f ν) (Icc τ T) :=
    hv.mul ((continuousOn_const (c := epsilon l ^ 2)).add
      ((continuousOn_const (c := (nextScale l)⁻¹ ^ 78)).mul
        ((continuousOn_const (c := f*(nextScale l)⁻¹^40)).mul hclock).rexp))
  have hi : IntervalIntegrable (rate T l f ν) volume τ T :=
    hrate.intervalIntegrable_of_Icc h.start
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.start
    (fun _ ht => (hd _ ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi]
  have he : gain l f ≤ gain l lo := by
    unfold gain
    exact div_le_div_of_nonneg_left (by positivity) hlo hf
  have hg : 0 ≤ gain l f * exp (f*(nextScale l)⁻¹^40*clock T ν τ) := by
    unfold gain
    positivity
  simp only [Function.comp_apply,clock_final,antiderivative,mul_zero,exp_zero,
    zero_add,mul_one,cost]
  linarith only [hg,he,mul_le_mul_of_nonneg_right (abs_le.mp hs).1 (sq_nonneg (epsilon l))]

def factor (D P A : ℝ) := D * (2 * P * A)

theorem late (h : LevelGraph.Admissible e (Icc τ T) p Z)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (hD : 0 ≤ D) (hk : EarlyVelocity.Strip (5/4) D (VelocityPhysical.cutoff α ρ d))
    (hl : 0 < l) (hlo : 0 < lo) (hf : lo ≤ f) (hP : ∀ y, |p y| ≤ P) (hA : 0 ≤ A)
    (hc : Change τ T ν) (hv : ContinuousOn ν (Icc τ T))
    (hs : |clock T ν τ| ≤ q l ^ 2)
    (hw : ContDiffOn ℝ 1 (LevelGraph.W p lam Z) (LevelGraph.cylinder (Icc τ T)))
    (hz : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands e,
      |Z ((t,x),y)| ≤ A * perturbation l f (clock T ν t))
    {Q : ℝ} (hp : ComparisonResidual.Profile (Icc τ T) Q (slice (LevelGraph.W p lam Z))) :
    ComparisonResidual.Vertical τ T (VelocityPhysical.cutoff α ρ d) ν
      (slice (LevelGraph.W p lam Z)) (fun t => factor D P A * rate T l f ν t)
      (factor D P A * cost l lo) := by
  obtain ⟨hi,hc'⟩ := clock_budget hl hlo hf hc hv hs
  have hP₀ : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have he : 0 ≤ factor D P A := by unfold factor; positivity
  refine ⟨hi.const_mul _,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc' he
  intro t ht z _
  have hq := perturbation_nonneg l f (clock T ν t)
  have hsize := vertical_difference h hρ hα h1 hd hk
    (LevelVelocity.slice_smooth hw ht).continuous
    (fun y hy => hp.support t ht y ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hy.le))
    (by positivity : 0 ≤ 2 * P * (A * perturbation l f (clock T ν t)))
    (fun y => profile_bound h ht hP (mul_nonneg hA hq) y (hz t ht _)) z
  change |ν t * (Kd ρ α d (slice (LevelGraph.W p lam Z) t) z).2| ≤ _
  rw [abs_mul,abs_of_pos (hc.pos t ht)]
  refine (mul_le_mul_of_nonneg_left hsize (hc.pos t ht).le).trans_eq ?_
  unfold factor rate
  ring

end Clock

section Scales
variable {l lo B γ : ℝ}

theorem remainder (hq : 1 ≤ q l) (he : epsilon l ≤ (q l ^ 7)⁻¹) :
    q l ^ 2 * epsilon l ^ 2 ≤ (q l)⁻¹ := by
  have hq' := q_pos l
  have h : epsilon l ≤ (q l ^ 2)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq (by norm_num)))
  have hε : 0 < epsilon l := exp_pos _
  calc
    _ ≤ q l ^ 2 * ((q l ^ 2)⁻¹)^2 := by gcongr
    _ = (q l^2)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ hq' (le_self_pow₀ hq (by norm_num))

theorem simplify (hl : 0 < l) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (he : epsilon l ≤ (q l ^ 7)⁻¹)
    (hQ : (D+B) * nextScale l ^ 38 ≤ q l)
    (hL : 1 + B / lo ≤ nextScale l) :
    EarlyNumerics.mass (q l) * D + B * cost l lo ≤ (nextScale l)⁻¹ ^ 37 := by
  have hq := q_ge_one l
  have hp := q_pos l
  have ht : 0 < nextScale l := by unfold nextScale; positivity
  have hm : EarlyNumerics.mass (q l) ≤ (q l)⁻¹ :=
    (EarlyNumerics.mass_le hq).trans (inv_anti₀ hp (le_self_pow₀ hq (by norm_num)))
  have ha : (D+B) * (q l)⁻¹ ≤ (nextScale l)⁻¹ ^ 38 := by
    rw [← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ hp (by positivity),one_mul]
    exact hQ
  calc
    _ ≤ (q l)⁻¹ * D + B * ((q l)⁻¹ + gain l lo) :=
      add_le_add (mul_le_mul_of_nonneg_right hm hD)
        (mul_le_mul_of_nonneg_left (add_le_add (remainder hq he) le_rfl) hB)
    _ = (D+B) * (q l)⁻¹ + B / lo * (nextScale l)⁻¹ ^ 38 := by unfold gain; ring
    _ ≤ (1 + B / lo) * (nextScale l)⁻¹ ^ 38 := by rw [add_mul 1,one_mul]; gcongr
    _ ≤ nextScale l * (nextScale l)⁻¹ ^ 38 :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by field_simp

/-- Uniform threshold for the two halves together. The upper time
bound in S2 is L^(-37), chosen after the kernel and graph constants. -/
theorem budget (hlo : 0 < lo) (hD : 0 ≤ D) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop,
      EarlyNumerics.mass (q l) * D + B * cost l lo ≤ (nextScale l)⁻¹ ^ 37 ∧
      (nextScale l)⁻¹ ^ 37 ≤ γ/8 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [EarlyNumerics.epsilon_small,power_absorbed (D+B) (5/4*38) zero_lt_one,
    hL.eventually_ge_atTop (1+B/lo),hL.eventually_ge_atTop (8/γ),eventually_gt_atTop 0]
    with l he hq hb hg hl
  have hp : 0 < nextScale l := by unfold nextScale; positivity
  have hu : 1 ≤ nextScale l := (le_add_of_nonneg_right (by positivity)).trans hb
  refine ⟨simplify hl hD hB he ?_ hb,?_⟩
  · rw [nextScale, ← Real.rpow_mul_natCast hl.le]
    simpa using hq
  · rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
      mul_comm,← div_le_iff₀ hγ]
    exact hg.trans (le_self_pow₀ hu (by norm_num))

end Scales

section Inputs
open EarlyKernel
open EarlyTransport (read)
open ComparisonResidual (Vertical Profile)
variable {l lo f S τ T γ : ℝ} {ν : ℝ → ℝ} {Z₁ : ℝ → ℝ → ℝ}

/-- Zeroth-order terms of the two estimates in (st:Zbd), keeping
the leading wave in the final window. -/
structure Windows (l f S τ T A e : ℝ) (ν : ℝ → ℝ) (Z : LevelGraph.Point → ℝ)
    (Z₁ : ℝ → ℝ → ℝ) : Prop where
  mode : ∀ x, ∀ y ∈ bands e, |Z₁ x y| ≤ A
  left : ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (clock T ν τ) (-S) →
    ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ epsilon l ^ 2
  right : ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (-S) 0 →
    ∀ x, ∀ y ∈ bands e, let r := Stretch.wave (nextScale l)⁻¹ f (clock T ν t)
      |Z ((t,x),y) - r * Z₁ x y| ≤ (nextScale l)⁻¹ ^ 75 * r + epsilon l ^ 2

theorem Windows.displacement (h : Windows l f S τ T A e ν Z Z₁) (hc : Change τ T ν)
    (hl : 1 ≤ nextScale l) (hA : 0 ≤ A) (t : ℝ) (ht : t ∈ Icc τ T) (x y : ℝ)
    (hy : y ∈ bands e) :
    |Z ((t,x),y)| ≤ (A+1) * perturbation l f (clock T ν t) := by
  have hs : clock T ν t ∈ span τ T ν := by rw [← hc.onto]; exact mem_image_of_mem _ ht
  let r := Stretch.wave (nextScale l)⁻¹ f (clock T ν t)
  have hr : 0 ≤ r := by unfold r Stretch.wave; positivity
  change _ ≤ (A+1) * (epsilon l ^ 2 + r)
  rcases le_total (clock T ν t) (-S) with he|he
  · exact (h.left t ht ⟨hs.1,he⟩ x y hy).trans
      ((le_add_of_nonneg_right hr).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hsmall : (nextScale l)⁻¹ ^ 75 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  calc
    _ ≤ |Z ((t,x),y) - r * Z₁ x y| + |r * Z₁ x y| := by
      linarith only [abs_sub_abs_le_abs_sub (Z ((t,x),y)) (r * Z₁ x y)]
    _ ≤ (nextScale l)⁻¹ ^ 75 * r + epsilon l ^ 2 + r * A := by
      refine add_le_add (h.right t ht ⟨he,hs.2⟩ x y hy) ?_
      rw [abs_mul,abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_left (h.mode x y hy) hr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall hr,
                               mul_nonneg hA (sq_nonneg (epsilon l))]

/-- Both integrable majorants for (S2) at a single, data-independent
threshold. The same kernel constant works for the early transported
profile and for the signed difference from the flat profile. -/
theorem both (P : Weighted.Front) (hα : 0 < α) (h1 : α < 1)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hlo : 0 < lo) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {τ T C C' c d f S Q : ℝ} {m : ℕ} {g b bstar ν χ r lam : ℝ → ℝ}
      {η : Point → ℝ} {V F : Domain τ → Point} {bg w : Domain τ → ℝ}
      {Z : LevelGraph.Point → ℝ} {Z₁ : ℝ → ℝ → ℝ},
      0 < d → lo ≤ f → EarlyFinal.Frame l C τ ν χ r lam →
      EarlyFinal.Solution m l c (VelocityPhysical.cutoff α ρ d) ν χ r η V F bg
        (slice (LevelGraph.W (Weighted.p P) lam Z) τ) w →
      Late τ T α C' l (q l) S f g b bstar ν → ContinuousOn ν (Icc τ T) →
      LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z →
      ContDiffOn ℝ 1 (LevelGraph.W (Weighted.p P) lam Z) (LevelGraph.cylinder (Icc τ T)) →
      Profile (Icc τ T) Q (slice (LevelGraph.W (Weighted.p P) lam Z)) →
      Windows l f S τ T A P.ε ν Z Z₁ →
      ∃ u₀ u₁ B₀ B₁,
        Vertical 0 τ (VelocityPhysical.cutoff α ρ d) ν (read w) u₀ B₀ ∧
        Vertical τ T (VelocityPhysical.cutoff α ρ d) ν
          (slice (LevelGraph.W (Weighted.p P) lam Z)) u₁ B₁ ∧
        B₀ + B₁ ≤ (nextScale l)⁻¹ ^ 37 ∧ (nextScale l)⁻¹ ^ 37 ≤ γ/8 := by
  obtain ⟨D,hD,hk⟩ := EarlyVelocity.strip_gsqg hα h1
    (show (0:ℝ) < 5/4 by norm_num) (HeatKernel.coefficient α)
    (hρ.smooth.of_le (by simp)) (fun x hx => hρ.support x hx.le)
  obtain ⟨M,hM⟩ := LevelVelocity.front_bound P
  have hm (y) : |Weighted.p P y| ≤ (M:ℝ) := by simpa [Real.norm_eq_abs] using hM y
  have hb := budget hlo hD.le (show 0 ≤ factor D M (A+1) by unfold factor; positivity) hγ
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hb,hL.eventually_ge_atTop 1,eventually_gt_atTop 0] with l hcost hL' hl
  intro τ T C C' c d f S Q m g b bstar ν χ r lam η V F bg w Z Z₁
    hd hf hframe hearly hc hv ha hw hp hz
  have hstrip : EarlyVelocity.Strip (5/4) D (VelocityPhysical.cutoff α ρ d) :=
    hk d⁻¹ (inv_pos.mpr hd).le
  have h₀ := Vertical.of_early (EarlyGraph.early_vertical hframe hearly hD.le hstrip)
  have h₁ := late ha hρ hα h1 hd hD.le hstrip hl hlo hf hm (by positivity : 0 ≤ A+1)
    hc.rescale hv hc.coefficients.length hw (hz.displacement hc.rescale hL' hA) hp
  exact ⟨_,_,_,_,h₀,h₁,hcost⟩

end Inputs

end Gsqg.ComparisonLate
