module

public import Gsqg.ExteriorPotential
public import Gsqg.SlowProduct
public import Gsqg.VerticalSmooth

@[expose] public section

/-!
# The exterior terms of the slow graph equation

The horizontal derivative is a forcing term. The vertical derivative
generates the Taylor coefficients of the feedback. Both belong to the
same space of weighted continuous paths over Lebesgue frequency.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped Topology

namespace Gsqg.SlowExternal
open ExteriorSmooth SlowStrip.Scales VerticalJet
open SlowSynthesis (synthesis)

structure Coefficients (p : SlowStrip.Scales) (E : Set ℝ) [CompactSpace E]
    (m N : ℕ) (χ : ℝ → ℝ) (F : p.I → Jets) (A : ℝ) where
  P : ℕ → p.Fourier E m
  g : p.Fourier E m
  bound : ∀ q, ‖P q‖ ≤ A * ((q+m).factorial:ℝ) * (4/3:ℝ)^q
  drive : ‖g‖ ≤ A * m.factorial
  Y_eq : ∀ q (t : p.I) (x : ℝ) (y : E), coord E m 0 (synthesis 0 (P q) t x) y =
    iteratedDeriv (q+1) (sharp N χ (F t) (x/p.scale t)) (y:ℂ)
  X_eq : ∀ (t : p.I) (x : ℝ) (y : E), coord E m 0 (synthesis 0 g t x) y =
    deriv (fun r : ℝ => sharp N χ (F t) r (y:ℂ)) (x/p.scale t)
  taylor : ∀ (t : p.I) (x : ℝ) (y : E) (z : ℂ), ‖z‖ < 3/4 →
    HasSum (fun q : ℕ => (((q+1).factorial:ℂ)⁻¹ *
      coord E m 0 (synthesis 0 (P q) t x) y * z^(q+1)))
      (sharp N χ (F t) (x/p.scale t) ((y:ℂ)+z) - sharp N χ (F t) (x/p.scale t) y)

variable {p : SlowStrip.Scales} {E : Set ℝ} [CompactSpace E]
    {N n m q : ℕ} {χ : ℝ → ℝ} {F : p.I → Jets} {A B C d R Ξ : ℝ}

theorem series_empty (a : ℕ → ℂ) : series 0 a = fun _ => 0 := by funext; simp [series]

theorem series_holo (n : ℕ) (a : ℕ → ℂ) : Differentiable ℂ (series n a) := by
  cases n with
  | zero => simp [series_empty]
  | succ n => exact fun z => (series_deriv n a z).differentiableAt

theorem series_shift (n j : ℕ) (a : ℕ → ℂ) :
    iteratedDeriv j (series n a) = series (n-j) (fun i => a (i+j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,← Nat.sub_sub]
    cases h : n-j with
    | zero => simp [series_empty]
    | succ u =>
      funext z
      simpa only [Nat.add_right_comm _ 1 j,Nat.add_assoc,Nat.succ_sub_one] using
        (series_deriv u (fun i => a (i+j)) z).deriv

theorem series_tail (n : ℕ) (a : ℕ → ℂ) (y z : ℂ) (hz : ‖z‖ < 3/4) :
    HasSum (fun q : ℕ => (((q+1).factorial:ℂ)⁻¹ *
      iteratedDeriv (q+1) (series n a) y * z^(q+1)))
      (series n a (y+z) - series n a y) := by
  have ht : y+z ∈ ball y (3/4) := by rw [mem_ball_iff_norm,add_sub_cancel_left]; exact hz
  have hs : HasSum (fun q : ℕ => (q.factorial:ℂ)⁻¹ *
      iteratedDeriv q (series n a) y * z^q) (series n a (y+z)) := by
    convert! Complex.hasSum_taylorSeries_on_ball (series_holo n a).differentiableOn ht using 1
    funext q
    simp only [add_sub_cancel_left,smul_eq_mul]
    ring
  simpa using (hasSum_nat_add_iff' 1).mpr hs

/-- A finite polynomial in the vertical argument, with Fourier densities
for the coefficients. The majorant already includes the time weight,
the dilation and the restriction to the effective horizontal support. -/
structure PolynomialData (p : SlowStrip.Scales) (n : ℕ) (b : ℝ → ℝ) where
  coeff : p.I → ℕ → ℝ → ℂ
  joint : ∀ i < n, Continuous (fun z : p.I × ℝ => coeff z.1 i z.2)
  integrable : ∀ t, ∀ i < n, Integrable (coeff t i)
  bound : ∀ (t : p.I) (k : ℝ) (z : ℂ), ‖z‖ ≤ 2 →
    p.weight k t * p.scale t * ‖series n (fun j => coeff t j (p.scale t*k)) z‖ ≤ b k

theorem positive (t : p.I) : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ t.property)

namespace PolynomialData
variable {b : ℝ → ℝ} (P : PolynomialData p n b)

def poly (t : p.I) (k : ℝ) := series n (fun j => P.coeff t j (p.scale t*k))

theorem joint_deriv (i : ℕ) :
    Continuous fun u : (ℝ × p.I) × ℂ => iteratedDeriv i (P.poly u.1.2 u.1.1) u.2 := by
  simp only [poly,series_shift,series]
  apply continuous_finsetSum
  intro j hj
  have h : j+i < n := by have := Finset.mem_range.mp hj; omega
  have h₀ : Continuous fun u : (ℝ × p.I) × ℂ =>
      (u.1.2,p.scale u.1.2 * u.1.1) := by fun_prop
  exact ((continuous_snd.pow j).div_const _).mul ((P.joint _ h).comp h₀)

variable (E) (m q : ℕ)

def sheet (t : p.I) (k : ℝ) (i : Fin (m+1)) : C(E,ℂ) where
  toFun y := iteratedDeriv (q+i.val) (P.poly t k) (y:ℂ)
  continuous_toFun := by
    rw [poly,series_shift]
    exact (series_holo _ _).continuous.comp continuous_subtypeVal.ofReal

def jet (t : p.I) (k : ℝ) : Jet E m :=
  VerticalJet.mk E m (P.sheet E m q t k) (by
    intro i y hy
    have h : Differentiable ℂ (iteratedDeriv (q+i.val) (P.poly t k)) := by
      rw [poly,series_shift]
      exact series_holo _ _
    have hd := (h y).hasDerivAt.comp_ofReal
    rw [Compactness.rep_of_mem _ hy]
    change HasDerivWithinAt _ (iteratedDeriv (q+(i.val+1)) (P.poly t k) (y:ℂ)) _ _
    rw [← add_assoc,iteratedDeriv_succ]
    refine hd.hasDerivWithinAt.congr ?_ ?_
    · intro z hz
      rw [Compactness.rep_of_mem _ hz]
      rfl
    · rw [Compactness.rep_of_mem _ hy]
      rfl)

set_option maxHeartbeats 850000 in
omit [CompactSpace E] in
theorem jet_cont : Continuous (fun u : ℝ × p.I => P.jet E m q u.2 u.1) := by
  have h : Continuous (fun u : ℝ × p.I => P.sheet E m q u.2 u.1) := by
    refine continuous_pi fun i => ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hv : Continuous (fun x : (ℝ × p.I) × E => (x.1, ((x.2:ℝ):ℂ))) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry,sheet,ContinuousMap.coe_mk] using!
      (P.joint_deriv (q+i.val)).comp hv
  have ht := (PiLp.continuous_toLp 1 (fun _ : Fin (m+1) => C(E,ℂ))).comp h
  exact ht.subtype_mk (fun u => (P.jet E m q u.2 u.1).property)


theorem nonneg (P : PolynomialData p n b) (k : ℝ) : 0 ≤ b k := by
  let t : p.I := ⟨0,left_mem_Icc.mpr p.time_pos.le⟩
  exact (mul_nonneg (mul_nonneg (p.weight_pos k t).le (positive t).le)
    (norm_nonneg _)).trans (P.bound t k 0 (by simp))

theorem cauchy (t : p.I) (k y : ℝ) (hy : |y| ≤ 5/4) (i : ℕ) :
    ‖iteratedDeriv i (P.poly t k) (y:ℂ)‖ ≤
      i.factorial * (b k / (p.weight k t * p.scale t)) * (4/3:ℝ)^i := by
  have h : Differentiable ℂ (P.poly t k) := series_holo _ _
  rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num, inv_pow,← div_eq_mul_inv]
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i (by norm_num)
  · exact ⟨h.differentiableOn,h.continuous.continuousOn⟩
  · intro z hz
    have h₀ : ‖z‖ ≤ 2 := by
      have ht := dist_triangle z (y:ℂ) 0
      rw [mem_sphere.mp hz,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at ht
      linarith
    rw [le_div_iff₀ (mul_pos (p.weight_pos k t) (positive t)),mul_comm]
    exact P.bound t k z h₀

def path (k : ℝ) : C(p.I,Jet E m) where
  toFun t := (p.weight k t * p.scale t) • P.jet E m q t k
  continuous_toFun := by
    have hw : Continuous (fun t : p.I => p.weight k t * p.scale t) := by
      unfold weight exponent radius
      fun_prop
    have hj := (P.jet_cont E m q).comp (show Continuous (fun u : p.I => (k,u)) by fun_prop)
    exact hw.smul hj

theorem path_cont : Continuous (P.path E m q) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hw : Continuous (fun t : ℝ × p.I => p.weight t.1 t.2 * p.scale t.2) := by
    unfold weight exponent radius
    fun_prop
  simpa only [Function.uncurry,path,ContinuousMap.coe_mk] using! hw.smul (P.jet_cont E m q)

def cost (m : ℕ) := ((m+1:ℕ):ℝ) * (4/3:ℝ)^m

theorem cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

theorem path_bound (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (k : ℝ) :
    ‖P.path E m q k‖ ≤ cost m * (q+m).factorial * (4/3:ℝ)^q * b k := by
  have hb := P.nonneg k
  have hc := cost_pos m
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hpos := mul_pos (p.weight_pos k t) (positive t)
  let v := b k / (p.weight k t * p.scale t)
  have hv : 0 ≤ v := div_nonneg hb hpos.le
  have hu (i : Fin (m+1)) :
      ‖coord E m i (P.jet E m q t k)‖ ≤ (q+m).factorial * v * (4/3:ℝ)^(q+m) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    refine (P.cauchy t k y (hE y) (q+i.val)).trans ?_
    have hi : q+i.val ≤ q+m := by omega
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hi) hv)
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity) (by positivity)
  rw [path,ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg hpos.le,norm_eq_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hu i)) hpos.le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
  unfold cost v
  have hw := p.weight_pos k t
  have hp := positive t
  field_simp

theorem path_int (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hb : Integrable b) :
    Integrable (P.path E m q) :=
  (hb.const_mul _).mono' (P.path_cont E m q).aestronglyMeasurable
    (.of_forall (P.path_bound E m q hE))

def lift (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hb : Integrable b) : p.Fourier E m :=
  (P.path_int E m q hE hb).toL1 _

theorem lift_bound (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hb : Integrable b)
    (hA : (∫ k, b k) ≤ A) :
    ‖P.lift E m q hE hb‖ ≤ cost m * A * (q+m).factorial * (4/3:ℝ)^q := by
  rw [L1.norm_eq_integral_norm]
  have hc := cost_pos m
  let C : ℝ := cost m * (q+m).factorial * (4/3:ℝ)^q
  refine (integral_mono_ae (L1.integrable_coeFn _).norm (hb.const_mul C) ?_).trans ?_
  · filter_upwards [(P.path_int E m q hE hb).coeFn_toL1] with k hk
    rw [lift,hk]
    exact P.path_bound E m q hE k
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hA (show 0 ≤ C by unfold C; positivity)).trans_eq
      (by unfold C; ring)


theorem read (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hb : Integrable b) (t : p.I) (x : ℝ) (y : E) :
    coord E m 0 (synthesis 0 (P.lift E m q hE hb) t x) y =
      ∫ k, wave x k * ((p.scale t:ℂ) * iteratedDeriv q (P.poly t k) (y:ℂ)) := by
  rw [← coordCLM_apply,synthesis,← (coordCLM E m 0 y).integral_comp_comm
    (SlowProduct.Product.integrable_wave (P.lift E m q hE hb) t x)]
  apply integral_congr_ae
  filter_upwards [(P.path_int E m q hE hb).coeFn_toL1] with k hk
  have he : SlowSynthesis.factor 0 x k = wave x k := by
    simp only [SlowSynthesis.factor,wave,pow_zero,mul_one,Complex.ofReal_mul]
    congr 1
    ring
  rw [SlowSynthesis.wave,p.clamp_eq,Symbol.raw,lift,hk,path,ContinuousMap.coe_mk,mul_smul,
    inv_smul_smul₀ (p.weight_pos k t).ne',he,← Complex.coe_smul,map_smul,map_smul,
    coordCLM_apply,jet,coord_mk]
  rfl

theorem dilate (a : ℝ) (ha : 0 < a) (x : ℝ) (f : ℝ → ℂ) :
    (∫ k, wave x k * ((a:ℂ) * f (a*k))) = synth f (x/a) := by
  let F := fun ξ => wave (x/a) ξ * f ξ
  calc
    _ = ∫ k, a • F (a*k) := by
      apply integral_congr_ae
      filter_upwards with k
      have e : wave (x/a) (a*k) = wave x k := by
        unfold wave
        congr 1
        push_cast
        have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        field_simp
      dsimp only [F]
      rw [e,Complex.real_smul,mul_left_comm]
    _ = _ := by
      rw [integral_smul,Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr ha),
        smul_inv_smul₀ ha.ne']
      rfl

theorem synth_series (n : ℕ) (c : ℕ → ℝ → ℂ) (hc : ∀ j < n, Integrable (c j)) (x : ℝ)
    (z : ℂ) : synth (fun k => series n (fun j => c j k) z) x =
      series n (fun j => synth (c j) x) z := by
  unfold series synth
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  · intro q hq
    simp only [mul_left_comm (wave x _) (z^q / _)]
    exact (wave_int (hc q (Finset.mem_range.mp hq)) x).const_mul _

theorem lift_value (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hb : Integrable b)
    (t : p.I) (x : ℝ) (y : E) :
    coord E m 0 (synthesis 0 (P.lift E m q hE hb) t x) y =
      series (n-q) (fun i => synth (P.coeff t (i+q)) (x/p.scale t)) (y:ℂ) := by
  rw [P.read E m q hE hb t x y]
  simp only [poly,series_shift]
  rw [dilate _ (positive t) x
    (fun ξ => series (n-q) (fun j => P.coeff t (j+q) ξ) (y:ℂ))]
  exact synth_series _ (fun j => P.coeff t (j+q))
    (fun j hj => P.integrable t _ (by omega)) _ _

end PolynomialData


/-- The exponent is uniformly bounded on the common support in the
original horizontal variable. -/
def cap (p : SlowStrip.Scales) (Ξ : ℝ) := 2 * Real.exp (4 * p.c * Ξ)

theorem cap_pos (p : SlowStrip.Scales) (Ξ : ℝ) : 0 < cap p Ξ := by unfold cap; positivity

theorem weight_le (hΞ : 2 * Ξ ≤ 1) (t : p.I) (k : ℝ) (hk : |p.scale t*k| ≤ 2*Ξ) :
    p.weight k t ≤ cap p Ξ := by
  rw [abs_mul,abs_of_pos (positive t)] at hk
  have hb := (mul_le_mul_of_nonneg_right (p.lower _ t.property) (abs_nonneg k)).trans hk
  unfold weight cap
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  unfold exponent radius
  calc
    _ = (2-t.val/p.T) * (p.c*(p.bar t*|k|)) := by ring
    _ ≤ 2 * (p.c*(2*Ξ)) :=
      mul_le_mul (sub_le_self _ (div_nonneg t.property.1 p.time_pos.le))
        (mul_le_mul_of_nonneg_left hb p.c_pos.le)
        (mul_nonneg p.c_pos.le (mul_nonneg (p.bar_pos _).le (abs_nonneg _))) (by norm_num)
    _ = _ := by ring

variable {ψ : ℝ → ℝ}

def Majorizes (p : SlowStrip.Scales) (N : ℕ) (χ : ℝ → ℝ) (F : p.I → Jets) (ψ : ℝ → ℝ) :=
  ∀ (t : p.I) (k : ℝ) (z : ℂ), ‖z‖ ≤ 2 →
    p.scale t * size N χ (F t) z (p.scale t*k) ≤ ψ k

theorem weighted (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1) (hψ : Majorizes p N χ F ψ)
    (t : p.I) (k : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 2) :
    p.weight k t * p.scale t * size N χ (F t) z (p.scale t*k) ≤ cap p Ξ * ψ k := by
  have hn : 0 ≤ p.scale t * size N χ (F t) z (p.scale t*k) :=
    mul_nonneg (positive t).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hi := hψ t k z hz
  rw [mul_assoc]
  rcases le_total |p.scale t*k| (2*Ξ) with hk|hk
  · exact mul_le_mul (weight_le hΞ t k hk) hi hn (cap_pos _ _).le
  · obtain ⟨ha,hb⟩ := outside hχ hk N (F t) z
    simpa only [size,ha,hb,mul_zero,norm_zero,add_zero] using
      (show 0 ≤ cap p Ξ * ψ k from mul_nonneg (cap_pos _ _).le (hn.trans hi))


def vertical (hF : Family C B d R N F) (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1)
    (hψ : Majorizes p N χ F ψ) : PolynomialData p N (fun k => cap p Ξ * ψ k) where
  coeff t i ξ := cutHat χ (F t (i+1)) ξ
  joint i hi := (hχ.continuous.comp continuous_snd).ofReal.mul
    (hF.joint_hat (show i+1 ≤ N by omega))
  integrable t i hi := cutHat_int hχ ((hF.data t).slice (i+1) (by omega))
  bound t k z hz := by
    rw [← sharpHat_deriv]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (mul_nonneg (p.weight_pos k t).le (positive t).le)).trans (weighted hχ hΞ hψ t k z hz)

theorem horizontal_eq {G : Jets} (hG : Data C B d R N G) (ξ : ℝ) (z : ℂ) :
    series (N+1) (fun j => cutHat χ (deriv (G j)) ξ) z =
      Complex.I * ((ξ:ℂ) * sharpHat N χ G ξ z) := by
  unfold sharpHat series
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := hG.slice j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [cutHat,h.hat_deriv]
  ring

def horizontal (hF : Family C B d R N F) (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1)
    (hψ : Majorizes p N χ F ψ) : PolynomialData p (N+1) (fun k => cap p Ξ * ψ k) where
  coeff t i ξ := cutHat χ (deriv (F t i)) ξ
  joint i hi := by
    have he : ∀ t ξ, hat (deriv (F t i)) ξ = Complex.I * ξ * hat (F t i) ξ :=
      fun t => ((hF.data t).slice i (by omega)).hat_deriv
    simp only [cutHat,he]
    exact (hχ.continuous.comp continuous_snd).ofReal.mul
      ((continuous_const.mul continuous_snd.ofReal).mul (hF.joint_hat (show i ≤ N by omega)))
  integrable t i hi := cutHat_int hχ ((hF.data t).slice i (by omega)).derivative
  bound t k z hz := by
    rw [horizontal_eq (hF.data t),norm_mul,Complex.norm_I,one_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (mul_nonneg (p.weight_pos k t).le (positive t).le)).trans (weighted hχ hΞ hψ t k z hz)


open PolynomialData

theorem coefficients (m : ℕ) (hE : ∀ y : E, |(y:ℝ)| ≤ 5/4) (hF : Family C B d R N F)
    (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1) (hψ : Majorizes p N χ F ψ) (hi : Integrable ψ)
    (ha : (∫ k, ψ k) ≤ A) :
    Nonempty (Coefficients p E m N χ F (cost m * (cap p Ξ * A))) := by
  let Y := vertical hF hχ hΞ hψ
  let X := horizontal hF hχ hΞ hψ
  have hb := hi.const_mul (cap p Ξ)
  have hA : (∫ k, cap p Ξ * ψ k) ≤ cap p Ξ * A := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ha (cap_pos _ _).le
  have hy (q : ℕ) (t : p.I) (x : ℝ) (y : E) :
      coord E m 0 (synthesis 0 (Y.lift E m q hE hb) t x) y =
        iteratedDeriv (q+1) (sharp N χ (F t) (x/p.scale t)) (y:ℂ) := by
    rw [Y.lift_value E m q hE hb t x y,sharp,series_shift,Nat.add_sub_add_right]
    simp only [Y,vertical,low,Nat.add_assoc]
  refine ⟨⟨fun q => Y.lift E m q hE hb,X.lift E m 0 hE hb,
    fun q => Y.lift_bound E m q hE hb hA,?_,hy,?_,?_⟩⟩
  · simpa using X.lift_bound E m 0 hE hb hA
  · intro t x y
    rw [X.lift_value E m 0 hE hb t x y,sharp_dx (hF.data t) hχ]
    simp only [Nat.sub_zero,Nat.add_zero,X,horizontal]
    unfold series
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [(low_deriv hχ ((hF.data t).slice i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _).deriv]
    rfl
  · intro t x y z hz
    simp_rw [hy]
    exact series_tail _ _ _ _ hz


open ExteriorPotential
variable {α M K D ε : ℝ}

theorem vertical_domain (he : ε ≤ 1/10) (y : domain ε) : |(y:ℝ)| ≤ 5/4 := by
  rcases y.property with h|h <;> apply abs_le.mpr <;> constructor <;> linarith [h.1,h.2]

/-- Actual fields in the compact projection class, with the mass and
pointwise estimates supplied by st_ext_ab for the original dilation. -/
theorem physical (m : ℕ) (he : ε ≤ 1/10) (hR : 2 ≤ R) (hM : 1 ≤ M)
    (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : p.I → StripProjection.Class α D C (D/(100*M)) R} (hV : Continuous V)
    (hB : ∀ t, Bounds (V t) M K)
    (hi : Integrable (psi V (fun t => p.scale t) M))
    (ha : (∫ k, psi V (fun t => p.scale t) M k) ≤ K) :
    Nonempty (Coefficients p (domain ε) m (order M) (window (bandwidth (constant C) M D))
      (fun t => evalJets (potential (V t))) (cost m * (cap p (bandwidth (constant C) M D) * K))) := by
  have hF := family hV hR (by positivity) hdR hD hC (order_bounds hM).1
  have hχ := window_cut (scales_of_choice hM (zero_lt_one.trans_le (const_ge hC)) hD hΞ).pos
  refine coefficients m (vertical_domain he) hF hχ hΞ ?_ hi ha
  intro t k z hz
  have hb : ∀ t : p.I, p.scale t ≤ p.L * p.bar 0 :=
    fun t => (p.upper _ t.property).trans (mul_le_mul_of_nonneg_left
      (p.anti (left_mem_Icc.mpr p.time_pos.le) t.property t.property.1) p.L_pos.le)
  exact (psi_spec hB (mul_nonneg p.L_pos.le (p.bar_pos _).le) hb k).2 t
    ⟨z,mem_closedBall_zero_iff.mpr hz⟩


/-- For the chosen weight, the exponential on the exterior support has
exponent bounded by a fixed constant times Q⁻¹. -/
theorem cap_scale {Q a : ℝ} (hQ : 0 < Q) (hD : 0 < D)
    (hc : p.c = Q^(-(3*a+1))*D) :
    cap p (bandwidth C (Q^a) D) =
      2 * Real.exp ((4 * Real.exp 2 * 40000 * C) / Q) := by
  unfold cap bandwidth
  rw [hc,Real.rpow_neg hQ.le,Real.rpow_add hQ,Real.rpow_one,
    ← Real.rpow_mul_natCast hQ.le,Nat.cast_ofNat,mul_comm a 3]
  have h : 0 < Q^(3*a) := Real.rpow_pos_of_pos hQ _
  congr 2
  field_simp

theorem cap_uniform {Q a : ℝ} (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hD : 0 < D)
    (hc : p.c = Q^(-(3*a+1))*D) :
    cap p (bandwidth C (Q^a) D) ≤ 2 * Real.exp (4 * Real.exp 2 * 40000 * C) := by
  rw [cap_scale (zero_lt_one.trans_le hQ) hD hc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_self (by positivity) hQ)) (by norm_num)

namespace Coefficients

open SlowProduct

variable (Y : Coefficients p E m N χ F A)

theorem nonneg (Y : Coefficients p E m N χ F A) : 0 ≤ A := by
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans Y.drive) (by positivity)

theorem enlarge (Y : Coefficients p E m N χ F A) {A' : ℝ} (h : A ≤ A') : Nonempty (Coefficients p E m N χ F A') :=
  ⟨⟨Y.P, Y.g,
    fun q => (Y.bound q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)),
    Y.drive.trans (mul_le_mul_of_nonneg_right h (by positivity)),
    Y.Y_eq,Y.X_eq,Y.taylor⟩⟩

variable {r : ℝ}

/-- The real scalar restriction is made at the level of the full
Fourier space, before specializing the coefficient type to jets. -/
def realOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : p.Space X →L[ℂ] p.Space X) : p.Space X →L[ℝ] p.Space X :=
  u.restrictScalars ℝ

set_option maxHeartbeats 800000 in
theorem small (a : SlowLinear.LinearPart p (Jet E m) α C) (c : C(p.I,ℂ))
    (Q : SlowStrip.Series (p.Fourier E m))
    (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hs : (jetProduct E m p).C * (8/3) * R ≤ 1/4)
    (hg : p.T * (A * m.factorial) ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) *
      ((2*C*r^(α-1) + (jetProduct E m p).C * (A * m.factorial)) +
      2 * (K + 2*(profiles E m c).C +
        2*(prefactor m A*(8/3))*(jetProduct E m p).C^2) * R) ≤ 1/4) :
    (a.flux hr hr₁ (realOp ((jetProduct E m p).op (Y.P 0)))
      (assemble (jetProduct E m p).op Q (profiles E m c).op Y.P) Y.g).Small R :=
  small_products a (jetProduct E m p) (profiles E m c) Q Y.P Y.g hr hr₁ hR hQ
    Y.nonneg Y.bound hs ((mul_le_mul_of_nonneg_left Y.drive p.time_pos.le).trans hg) hl hh

set_option maxHeartbeats 800000 in
theorem solve (a : SlowLinear.LinearPart p (Jet E m) α C) (c : C(p.I,ℂ))
    (Q : SlowStrip.Series (p.Fourier E m))
    (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hs : (jetProduct E m p).C * (8/3) * R ≤ 1/4)
    (hg : p.T * (A * m.factorial) ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) *
      ((2*C*r^(α-1) + (jetProduct E m p).C * (A * m.factorial)) +
      2 * (K + 2*(profiles E m c).C +
        2*(prefactor m A*(8/3))*(jetProduct E m p).C^2) * R) ≤ 1/4) :
    ∃! f : p.Fourier E m, ‖f‖ ≤ R ∧
      a.Equation (realOp ((jetProduct E m p).op (Y.P 0)))
        (assemble (jetProduct E m p).op Q (profiles E m c).op Y.P) Y.g f :=
  a.solve hr hr₁ _ _ _ (Y.small a c Q hr hr₁ hR hQ hs hg hl hh)


/-- The horizontal derivative is the ordinary derivative of the scaled
projection, with one inverse dilation. -/
theorem drive_deriv (hF : Family C B d R N F) (hχ : Cut Ξ χ) (t : p.I) (y : E) (x : ℝ) :
    HasDerivAt (fun z => sharp N χ (F t) (z/p.scale t) (y:ℂ))
      ((p.scale t : ℂ)⁻¹ * coord E m 0 (synthesis 0 Y.g t x) y) x := by
  rw [Y.X_eq,sharp_dx (hF.data t) hχ]
  have hh : HasDerivAt (fun v => sharp N χ (F t) v (y:ℂ))
      (ExteriorSmooth.series (N+1) (fun q => deriv (low χ (F t q)) (x/p.scale t)) (y:ℂ))
      (x/p.scale t) := by
    unfold sharp ExteriorSmooth.series
    apply HasDerivAt.fun_sum
    intro q hq
    exact (low_deriv hχ ((hF.data t).slice q (Nat.le_of_lt_succ
      (Finset.mem_range.mp hq))) _).differentiableAt.hasDerivAt.const_mul _
  simpa only [Function.comp_def,one_div,Complex.real_smul,Complex.ofReal_inv] using
    hh.scomp x ((hasDerivAt_id' x).div_const (p.scale t))

set_option maxHeartbeats 600000 in
/-- The synthesized Taylor part of the flux is exactly the increment
of the projected exterior potential on the physical graph. -/
theorem flux (Q : SlowStrip.Series (p.Fourier E m)) (c : C(p.I,ℂ))
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hs : (jetProduct E m p).C * (8/3) * R ≤ 1/4) (hR : R < 3/4)
    {f : p.Fourier E m} (hf : ‖f‖ ≤ R) (t : p.I) (x : ℝ) (y : E) :
    coord E m 0 (synthesis 0 ((jetProduct E m p).op (Y.P 0) f +
        (assemble (jetProduct E m p).op Q (profiles E m c).op Y.P).sum f) t x) y =
      coord E m 0 (synthesis 0 (Q.sum f) t x) y + c t * coord E m 0 (synthesis 0 f t x) y ^ 2 +
      (sharp N χ (F t) (x/p.scale t) ((y:ℂ) + coord E m 0 (synthesis 0 f t x) y) -
        sharp N χ (F t) (x/p.scale t) (y:ℂ)) := by
  have hz : ‖coord E m 0 (synthesis 0 f t x) y‖ < 3/4 :=
    ((norm_coordCLM_le E m 0 y _).trans
      ((Product.norm_synthesis f t x).trans hf)).trans_lt hR
  have ha := (assemble_profile E m Q c Y.P hQ Y.nonneg Y.bound hs hf t x).map
    (ContinuousMap.evalCLM ℂ y) (ContinuousMap.evalCLM ℂ y).continuous
  simp only [ContinuousMap.evalCLM_apply,smul_apply,smul_eq_mul,pow_apply,
    add_apply,sub_apply] at ha
  exact (sub_eq_iff_eq_add'.mp (ha.unique (Y.taylor t x y _ hz)))

end Coefficients



open Filter MovingFrame

set_option maxHeartbeats 900000 in
/-- The choice of scale is uniform in the duration, the frame, the
frequency in its prescribed compact band, and the projected field.
One extra power of Q pays for all the fixed Cauchy constants. -/
theorem at_scales (m : ℕ) {A H lo hi : ℝ} (ha : 0 < α) (ha' : α < 1)
    (he : ε ≤ 1/10) (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop,
      let Q := StripTimes.q l
      let M := Q ^ A
      let D := Real.exp (α/100*Real.sqrt l)
      let R := D * Q ^ 1000
      let Ξ := bandwidth (constant C) M D
      let K := Q^(ExteriorPotential.exponent A + 1) * D^(-α/2)
      ∀ f ∈ Icc lo hi, ∀ p : SlowStrip.Scales, p.c = Q^(-(3*A+1))*D →
        ∀ {W : ℝ → Mat} (Z : Frame p.T W),
          Z.g p.T ≤ Real.exp (H*l) →
          (∀ u ∈ Icc 0 p.T, ∀ t ∈ Icc u p.T, Z.g u ≤ l * Z.g t) →
          (∀ t : p.I, p.scale t = TimeChange.freq f p.T Z.g t) →
          ∀ V : p.I → StripProjection.Class α D C (D/(100*M)) R, Continuous V →
            Cut Ξ (window Ξ) ∧
            Family (constant C) (R*D^(-α/2)) (D/(100*M)) R (order M)
              (fun t => evalJets (potential (V t))) ∧
            Nonempty (Coefficients p (domain ε) m (order M) (window Ξ)
              (fun t => evalJets (potential (V t))) K) := by
  filter_upwards [st_ext_ab ha ha' hA hC hH hlo hlh,scale_choices ha ha' hA C,
    large (cost m * (2 * Real.exp (4 * Real.exp 2 * 40000 * constant C)))] with l h h₀ h₁
  intro Q M D R Ξ K f hf p hc W Z hZ hgr hs V hV
  have hq : 1 ≤ Q := Gsqg.Scales.one_le_Q l 1
  have hq' := zero_lt_one.trans_le hq
  have hR : 2 ≤ R := (h₀ 0).1
  have hd : 0 < D := Real.exp_pos _
  have hm : 1 ≤ M := (show 1 ≤ (10:ℝ) by norm_num).trans (h₀ 0).2.2.1
  have hdr : D/(100*M) ≤ R := (h₀ 0).2.2.2.1
  have hΞ : 2*Ξ ≤ 1 := (h₀ 0).2.2.2.2.2.2
  have hc' := zero_lt_one.trans_le (const_ge hC)
  refine ⟨window_cut (scales_of_choice hm hc' hd hΞ).pos,
    family hV hR (by positivity) hdr hd hC (order_bounds hm).1,?_⟩
  obtain ⟨ht,hi,hk⟩ := h f hf p.T p.time_pos.le Z hZ hgr V
  rw [← funext hs] at hi hk
  obtain ⟨Y⟩ := physical (p := p) m he hR hm hd hC hdr hΞ hV (fun t => (ht t).2.2) hi hk
  refine Y.enlarge ?_
  have hb : cost m * cap p Ξ ≤ Q :=
    (mul_le_mul_of_nonneg_left (cap_uniform hc'.le hq hd hc) (cost_pos _).le).trans (h₁ 0)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  unfold K
  rw [Real.rpow_add hq',Real.rpow_one]
  ring

end Gsqg.SlowExternal
