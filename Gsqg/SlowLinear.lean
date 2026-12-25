module

public import Gsqg.SlowStrip
public import Gsqg.TruncatedFrequency

@[expose] public section

/-!
# The low-frequency singular linear term in st:slow

For finite d the symbol is continuous even at zero. We never integrate a
bare singular majorant |κ|^(α−1) against an arbitrary L¹ density. Splitting
the differentiated symbol with the continuous cutoff r/(r+|κ|) leaves
a bounded regular part and a bounded flux to which st:duh applies.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology

namespace Gsqg.SlowLinear
open SlowStrip SlowStrip.Scales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : Scales} {α C r : ℝ}

/-- A bounded mode multiplier acting on weighted trajectories. -/
structure Coefficient (p : Scales) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  value : C(ℝ × p.I, E →L[ℂ] E)
  size : ℝ
  nonneg : 0 ≤ size
  bound : ∀ z, ‖value z‖ ≤ size

namespace Coefficient

variable (a : Coefficient p E)

def path (k : ℝ) (u : C(p.I,E)) : C(p.I,E) :=
  ⟨fun t => a.value (k,t) (u t), (a.value.continuous.comp
    (continuous_const.prodMk continuous_id)).clm_apply u.continuous⟩

theorem continuous_path : Continuous (Function.uncurry a.path) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (a.value.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).clm_apply
    (continuous_fst.snd.eval continuous_snd)

theorem path_bound (k : ℝ) (u : C(p.I,E)) : ‖a.path k u‖ ≤ a.size * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg a.nonneg (norm_nonneg _))).mpr ?_
  intro t
  exact ((a.value (k,t)).le_opNorm _).trans
    (mul_le_mul (a.bound _) (u.norm_coe_le_norm _) (norm_nonneg _) a.nonneg)

theorem integrable (f : p.Space E) : Integrable (fun k => a.path k (f k)) :=
  Symbol.integrable_nemytskii a.path a.continuous_path a.size a.path_bound f

def act (f : p.Space E) : p.Space E := (a.integrable f).toL1 _

theorem act_ae (f : p.Space E) : a.act f =ᵐ[volume] fun k => a.path k (f k) :=
  (a.integrable f).coeFn_toL1

theorem act_bound (f : p.Space E) : ‖a.act f‖ ≤ a.size * ‖f‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _).norm
    ((L1.integrable_coeFn f).norm.const_mul _) ?_
  filter_upwards [a.act_ae f] with k hk
  rw [hk]
  exact a.path_bound _ _

def linear : p.Space E →ₗ[ℝ] p.Space E where
  toFun := a.act
  map_add' f g := by
    apply Lp.ext
    filter_upwards [a.act_ae (f+g),a.act_ae f,a.act_ae g,Lp.coeFn_add f g,
      Lp.coeFn_add (a.act f) (a.act g)] with k h₁ h₂ h₃ h₄ h₅
    apply ContinuousMap.ext
    intro t
    simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply,path,ContinuousMap.coe_mk,add_apply,map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [a.act_ae (c • f),a.act_ae f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (a.act f)] with k h₁ h₂ h₃ h₄
    apply ContinuousMap.ext
    intro t
    simp only [RingHom.id_apply,h₁,h₂,h₃,h₄,Pi.smul_apply,path,ContinuousMap.coe_mk,
      smul_apply, ContinuousLinearMap.map_smul_of_tower]

def op : p.Space E →L[ℝ] p.Space E := a.linear.mkContinuous a.size a.act_bound

theorem norm_op : ‖a.op‖ ≤ a.size := a.linear.mkContinuous_norm_le a.nonneg a.act_bound

theorem raw_op (f : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I, Symbol.raw (a.op f) k t = a.value (k,t) (Symbol.raw f k t) := by
  filter_upwards [a.act_ae f] with k hk
  intro t
  change Symbol.raw (a.act f) k t = _
  simp only [Symbol.raw,hk,path,ContinuousMap.coe_mk,ContinuousLinearMap.map_smul_of_tower]

end Coefficient

theorem small_power {x : ℝ} (hα : 0 < α) (h₁ : α < 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hx : 0 < x) :
    x / (r+x) * (1 + x ^ (α-1)) ≤ 2 * r ^ (α-1) := by
  have hn := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr₁ (sub_nonpos.mpr h₁.le)
  have ha : x / (r+x) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hr.le)
  rw [mul_add,mul_one,two_mul]
  refine add_le_add (ha.trans hn) ?_
  rcases le_total x r with h|h
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),Real.rpow_sub_one hx.ne',
      mul_div_cancel₀ _ hx.ne']
    refine (Real.rpow_le_rpow hx.le h hα.le).trans ?_
    have hn' := Real.rpow_nonneg hr.le (α-1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx.le) hn')
    rw [Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) ha).trans
      (Real.rpow_le_rpow_of_nonpos hr h (sub_nonpos.mpr h₁.le))

/-- The frequency in the physical horizontal coordinate X. -/
def freq (p : Scales) (z : ℝ × p.I) := p.scale z.2 * z.1

theorem continuous_freq (p : Scales) : Continuous (freq p) := by unfold freq; fun_prop

/-- The finite-cutoff symbol, including the factors ν and the exterior
shear multiplication. The growth estimate is only used away from zero. -/
structure LinearPart (p : Scales) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α C : ℝ) where
  M : C(ℝ × p.I, E →L[ℂ] E)
  hC : 0 ≤ C
  hα : 0 < α
  h₁ : α < 1
  growth : ∀ z, freq p z ≠ 0 → ‖M z‖ ≤ C * (1 + |freq p z| ^ (α-1))

namespace LinearPart

variable (a : LinearPart p E α C) (hr : 0 < r) (hr₁ : r ≤ 1)

include hr hr₁ in
theorem ratio (z : ℝ × p.I) :
    |freq p z| / (r + |freq p z|) * ‖a.M z‖ ≤ 2 * C * r ^ (α-1) := by
  have hc := a.hC
  by_cases hz : freq p z = 0
  · simp only [hz,abs_zero,zero_div,zero_mul]
    positivity
  refine (mul_le_mul_of_nonneg_left (a.growth z hz) (by positivity)).trans ?_
  rw [mul_left_comm,mul_right_comm 2,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (small_power a.hα a.h₁ hr hr₁ (abs_pos.mpr hz)) hc

/-- Keep the small fraction as a flux. -/
def high : Coefficient p E where
  value := ⟨fun z => (|freq p z| / (r + |freq p z|)) • a.M z, by
    have hc := (continuous_freq p).abs
    exact (hc.div (continuous_const.add hc) (fun z => (add_pos_of_pos_of_nonneg hr (abs_nonneg (freq p z))).ne')).smul a.M.continuous⟩
  size := 2*C*r^(α-1)
  nonneg := by have hc := a.hC; positivity
  bound z := by
    simp only [ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg (show
      0 ≤ |freq p z| / (r + |freq p z|) by positivity)]
    exact a.ratio hr hr₁ z

/-- Differentiate the remaining part before estimating it. -/
def low : Coefficient p E where
  value := ⟨fun z => (Complex.I * (freq p z : ℂ)) •
    ((r / (r + |freq p z|)) • a.M z), by
    have hc := continuous_freq p
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).smul
      ((continuous_const.div (continuous_const.add hc.abs)
        (fun z => (add_pos_of_pos_of_nonneg hr (abs_nonneg (freq p z))).ne')).smul a.M.continuous)⟩
  size := 2*C*r^α
  nonneg := by have hc := a.hC; positivity
  bound z := by
    simp only [ContinuousMap.coe_mk,norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,one_mul,abs_of_pos (show 0 < r / (r + |freq p z|) by positivity)]
    have hh := mul_le_mul_of_nonneg_right (a.ratio hr hr₁ z) hr.le
    rw [mul_assoc (2*C),Real.rpow_sub_one hr.ne',div_mul_cancel₀ _ hr.ne'] at hh
    refine le_trans ?_ hh
    exact le_of_eq (by ring)

theorem recover (z : ℝ × p.I) (x : E) :
    (a.low hr hr₁).value z x +
      (Complex.I * (freq p z : ℂ)) • (a.high hr hr₁).value z x =
        (Complex.I * (freq p z : ℂ)) • (a.M z x) := by
  have hq : r + |freq p z| ≠ 0 := by positivity
  change (Complex.I * (freq p z : ℂ)) • ((r / (r + |freq p z|)) • a.M z x) +
    (Complex.I * (freq p z : ℂ)) • ((|freq p z| / (r + |freq p z|)) • a.M z x) = _
  rw [← smul_add,← add_smul,← add_div,div_self hq,one_smul]

theorem recover_ae (f : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I,
      Symbol.raw ((a.low hr hr₁).op f) k t +
        (Complex.I * (p.scale t : ℂ) * (k : ℂ)) • Symbol.raw ((a.high hr hr₁).op f) k t =
      (Complex.I * (p.scale t : ℂ) * (k : ℂ)) • a.M (k,t) (Symbol.raw f k t) := by
  filter_upwards [(a.low hr hr₁).raw_op f,(a.high hr hr₁).raw_op f] with k hl hh
  intro t
  rw [hl,hh]
  simpa only [freq,Complex.ofReal_mul,mul_assoc] using a.recover hr hr₁ (k,t) (Symbol.raw f k t)

theorem gain (f : p.Space E) :
    ‖p.regular.apply ((a.low hr hr₁).op f) +
      p.horizontal.apply ((a.high hr hr₁).op f)‖ ≤
        (p.T * (2*C*r^α) + p.T * (p.L/p.c) * (2*C*r^(α-1))) * ‖f‖ := by
  have h₁ := (a.low hr hr₁).act_bound f
  have h₂ := (a.high hr hr₁).act_bound f
  rw [add_mul,mul_assoc p.T (2*C*r^α),mul_assoc (p.T * (p.L / p.c))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (p.duhamel _).2.trans (mul_le_mul_of_nonneg_left h₁ p.time_pos.le)
  · exact (p.duhamel _).1.trans (mul_le_mul_of_nonneg_left h₂
      (mul_nonneg p.time_pos.le (div_nonneg p.L_pos.le p.c_pos.le)))

/-- The r = D^(-1/2) choice recovers exactly the two exponents in the text. -/
theorem scale_gain {D : ℝ} (hD : 1 ≤ D) (f : p.Space E) :
    ∃ hr : 0 < D ^ (-(1/2) : ℝ), ∃ hr₁ : D ^ (-(1/2) : ℝ) ≤ 1,
      ‖p.regular.apply ((a.low hr hr₁).op f) +
        p.horizontal.apply ((a.high hr hr₁).op f)‖ ≤
        (p.T * (2*C*D^(-α/2)) + p.T * (p.L/p.c) * (2*C*D^((1-α)/2))) * ‖f‖ := by
  have hp := zero_lt_one.trans_le hD
  have hr := Real.rpow_pos_of_pos hp (-(1/2):ℝ)
  have hu := Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num : (-(1/2):ℝ) ≤ 0)
  refine ⟨hr,hu,?_⟩
  have hh := a.gain hr hu f
  rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
    show -(1/2)*α = -α/2 by ring,show -(1/2)*(α-1) = (1-α)/2 by ring] at hh
  exact hh

end LinearPart

/-- Form ν D'_d(0) − b_* y before multiplication by iκ.
The coefficient Y acts by multiplication by the vertical coordinate. -/
def assemble {A B : ℝ} (hα : 0 < α) (h₁ : α < 1) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (D : C(ℝ,E →L[ℂ] E)) (Y : E →L[ℂ] E)
    (ν b : C(p.I,ℝ))
    (hd : ∀ u ≠ 0, ‖D u‖ ≤ A * (1 + |u| ^ (α-1)))
    (hν : ∀ t, ‖ν t‖ ≤ B) (hb' : ∀ t, ‖b t‖ ≤ B) :
    LinearPart p E α (B * (A + ‖Y‖)) where
  M := ⟨fun z => ν z.2 • D (freq p z) - b z.2 • Y,
    ((ν.continuous.comp continuous_snd).smul (D.continuous.comp (continuous_freq p))).sub
      ((b.continuous.comp continuous_snd).smul continuous_const)⟩
  hC := by positivity
  hα := hα
  h₁ := h₁
  growth z hz := by
    simp only [ContinuousMap.coe_mk]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_assoc,add_mul,mul_add]
    have hx : 0 ≤ |freq p z| ^ (α-1) := Real.rpow_nonneg (abs_nonneg _) _
    refine add_le_add (mul_le_mul (hν _) (hd _ hz) (norm_nonneg _) hb) ?_
    exact mul_le_mul (hb' _) (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right hx)) (norm_nonneg _) hb

namespace LinearPart

variable (a : LinearPart p E α C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (P : p.Space E →L[ℝ] p.Space E) (Q : Series (p.Space E)) (g : p.Space E)

/-- P represents the linear convolution with ∂Y Ψ₀♯. Q starts at degree two
and g is the horizontal derivative of the exterior stream at the bare graph. -/
def flux : p.Flux E where
  low := (a.low hr hr₁).op
  high := (a.high hr hr₁).op + P
  series := Q
  drive := g

theorem small {R K : ℝ} (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * ((1/2 : ℝ)^n))
    (hg : p.T * ‖g‖ ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) * ((2*C*r^(α-1) + ‖P‖) + 2*K*R) ≤ 1/4) :
    (a.flux hr hr₁ P Q g).Small R := by
  refine Flux.small_geometric (a.flux hr hr₁ P Q g) (D := K) hR hQ hg ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (a.low hr hr₁).norm_op p.time_pos.le).trans hl
  · have hc : 0 ≤ p.T * (p.L / p.c) :=
      mul_nonneg p.time_pos.le (div_nonneg p.L_pos.le p.c_pos.le)
    exact (mul_le_mul_of_nonneg_left (add_le_add
      ((norm_add_le _ P).trans (add_le_add (a.high hr hr₁).norm_op le_rfl)) le_rfl) hc).trans hh

/-- The coefficient equation has no cutoff factor after recombination. -/
def Equation (f : p.Space E) : Prop :=
    ∀ᵐ k : ℝ, Symbol.raw f k ⟨0,left_mem_Icc.mpr p.time_pos.le⟩ = 0 ∧
      ∀ t : p.I, HasDerivWithinAt (fun u => Symbol.raw f k (p.clamp u))
        (Symbol.raw g k t + (Complex.I * (p.scale t : ℂ) * (k : ℂ)) •
          (a.M (k,t) (Symbol.raw f k t) + Symbol.raw (P f + Q.sum f) k t)) p.I t

theorem raw_add (u v : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I, Symbol.raw (u+v) k t = Symbol.raw u k t + Symbol.raw v k t := by
  filter_upwards [Lp.coeFn_add u v] with k hk
  intro t
  simp only [Symbol.raw,hk,Pi.add_apply,add_apply,smul_add]

theorem combine (u w x y q : E) (c : ℂ) (he : u + c • w = c • q) :
    u + x + c • (w + y) = x + c • (q + y) := by
  rw [smul_add,smul_add,← he]
  abel

set_option maxHeartbeats 600000 in
theorem evolves_iff (f : p.Space E) :
    (a.flux hr hr₁ P Q g).Evolves f f ↔ a.Equation P Q g f := by
  unfold Flux.Evolves Equation
  simp only [flux,add_apply,add_assoc]
  apply eventually_congr
  filter_upwards [a.recover_ae hr hr₁ f,raw_add ((a.low hr hr₁).op f) g,
    raw_add ((a.high hr hr₁).op f) (P f + Q.sum f)] with k hk hl hh
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  rw [hl,hh,combine _ _ _ _ _ _ (hk t)]

theorem solve [CompleteSpace E] {R : ℝ}
    (hs : (a.flux hr hr₁ P Q g).Small R) :
    ∃! f : p.Space E, ‖f‖ ≤ R ∧ a.Equation P Q g f := by
  simpa only [a.evolves_iff hr hr₁ P Q g] using (a.flux hr hr₁ P Q g).solve hs

end LinearPart
end Gsqg.SlowLinear

/-!
# The finite-cutoff symbol in st:slow

The estimates here are independent of d ≥ 8. Cancellation of the constant
kernel in the shear is essential for a bound uniform in this cutoff.
-/

namespace Gsqg.SlowSymbol
open SlowStrip SlowLinear TruncatedFrequency GraphExistence GraphFront
open VerticalJet
open Weighted (Front both)
open GevreyBump (ρ)
open HeatKernel (coefficient)

variable {α d : ℝ} (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)

theorem window (v : Window) : |v.val| ≤ 3 := abs_le.mpr v.property

include ha h₁ hd in
theorem continuous_finite : Continuous (fun z : ℝ × Window => finite α d z.1 z.2) := by
  let H := fun z : ℝ × Window => fun r : ℝ =>
    Real.cos (z.1 * r) * CauchyKernel.cutoff ρ d α (coefficient α) r z.2
  have hp : 0 < d := by linarith
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_integral_filter_of_dominated_convergence (F := H) (f := H z)
    (fun r => ‖CauchyKernel.cutoff ρ d α (coefficient α) r 0‖)
    (Eventually.of_forall fun w => (finite_cos_int ha h₁ hp w.1 w.2).aestronglyMeasurable)
    ?_ (finite_int ha h₁ hp 0).norm ?_
  · apply Eventually.of_forall
    intro w
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
    have hr' : 0 < r^2 := sq_pos_of_ne_zero hr
    unfold H
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    rw [CauchyKernel.cutoff_eq _ _ _ TruncatedDrift.gevrey_window.plateau hd
      ((window w.2).trans (by norm_num)),
      CauchyKernel.cutoff_eq _ _ _ TruncatedDrift.gevrey_window.plateau hd (by norm_num),
      abs_mul,abs_mul,CauchyKernel.potential,CauchyKernel.potential,abs_mul,abs_mul,
      zero_pow (by norm_num),add_zero,abs_of_nonneg (Real.rpow_nonneg hr'.le _),
      abs_of_nonneg (Real.rpow_nonneg (add_nonneg hr'.le (sq_nonneg _)) _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr' (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
      (abs_nonneg _)) (abs_nonneg _)
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
    have hρ := GevreyBump.cutoff.smooth.continuous
    have hh : Continuous (fun w : ℝ × Window => H w r) := by
      unfold H CauchyKernel.cutoff CauchyKernel.potential
      have hx : ∀ w : ℝ × Window, r ^ 2 + w.2.val ^ 2 ≠ 0 :=
        fun w => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)).ne'
      have hp : Continuous (fun w : ℝ × Window => (r ^ 2 + w.2.val ^ 2) ^ (-α/2)) :=
        (show Continuous (fun w : ℝ × Window => r ^ 2 + w.2.val ^ 2) by fun_prop).rpow_const
          (fun w => Or.inl (hx w))
      exact (Real.continuous_cos.comp (continuous_fst.mul continuous_const)).mul
        ((continuous_const.mul (hρ.comp (continuous_subtypeVal.comp continuous_snd
          |>.div_const d))).mul (continuous_const.mul hp))
    exact hh.continuousAt

def kernel : C(ℝ,C(Window,ℂ)) :=
  (⟨fun z => (finite α d z.1 z.2 : ℂ),
    Complex.continuous_ofReal.comp (continuous_finite ha h₁ hd)⟩ :
    C(ℝ × Window,ℂ)).curry

def centered : C(Window,ℂ) :=
  kernel ha h₁ hd 0 - ContinuousMap.const _ (gamma α d 0 : ℂ)

def remainder (α : ℝ) := FrozenKernel.C α * 3^(1-α)

include ha h₁ in
theorem remainder_pos : 0 < remainder α :=
  mul_pos (FrozenKernel.C_pos ha h₁) (Real.rpow_pos_of_pos (by norm_num) _)

theorem osc (κ : ℝ) (v : Window) :
    ‖kernel ha h₁ hd κ v - (gamma α d κ : ℂ)‖ ≤ remainder α := by
  change ‖(finite α d κ v : ℂ) - (gamma α d κ : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (finite_holder ha h₁ hd κ ((window v).trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (window v)
      (sub_nonneg.mpr h₁.le)) (FrozenKernel.C_pos ha h₁).le)

theorem centered_bound : ‖centered ha h₁ hd‖ ≤ remainder α :=
  (ContinuousMap.norm_le _ (remainder_pos ha h₁).le).mpr (osc ha h₁ hd 0)

include ha h₁ in
theorem kernel_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ ≠ 0,
      ‖kernel ha h₁ hd κ‖ ≤ A * (1 + |κ| ^ (α - 1)) := by
  obtain ⟨L,hL,hl⟩ := gdiff ha h₁ 0
  have hr := remainder_pos ha h₁
  have hg := FrozenKernel.g_pos h₁
  refine ⟨remainder α + L + FrozenKernel.g α,by positivity,?_⟩
  intro d hd κ hk
  have hp := Real.rpow_pos_of_pos (abs_pos.mpr hk) (α-1)
  have ht := hl d κ (by linarith) hk
  rw [pow_zero,inv_one,mul_one,FrozenKernel.G_zero h₁ (abs_pos.mpr hk)] at ht
  have hγ : |gamma α d κ| ≤ L * |κ| ^ (α - 1) + FrozenKernel.g α * |κ| ^ (α - 1) := by
    have ht' := (abs_sub_abs_le_abs_sub _ _).trans ht
    rw [abs_of_pos (mul_pos hg hp)] at ht'
    linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro v
  have hh := norm_sub_norm_le (kernel ha h₁ hd κ v) (gamma α d κ : ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  nlinarith [osc ha h₁ hd κ v,mul_pos hr hp]

variable (F : Front) (m : ℕ)

/-- The uniform d bound uses a centered kernel even when κ=0. -/
def drift : Jet (both F) m :=
  let K := centered ha h₁ hd
  VerticalJet.mk (both F) m
    (fun i => smearCLM (both F) K (coord (both F) m i (profile F m)))
    (fun i => smear_diff K (VerticalJet.deriv _ _ (both_local F) (profile F m) i)
      (profile_flat F m i.castSucc) (profile_flat F m i.succ))

theorem drift_bound :
    ‖drift ha h₁ hd F m‖ ≤ volume.real (both F) * remainder α * ‖profile F m‖ := by
  rw [norm_eq_sum,norm_eq_sum (both F) m (profile F m),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (smear_norm (centered ha h₁ hd) (coord _ _ i (profile F m))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (centered_bound ha h₁ hd)
    (by positivity)) (norm_nonneg _)

theorem extend_kernel (κ : ℝ) (v : ℝ) (hv : v ∈ Window) :
    extend (kernel ha h₁ hd κ) v = finite α d κ v := by
  rw [GraphExistence.extend,projIcc_of_mem _ hv]
  rfl

theorem diff_mem (y : both F) (z : ℝ) (hz : z ∈ both F) : (y:ℝ) - z ∈ Window := by
  obtain ⟨hy₁,hy₂⟩ := both_small F y.property
  obtain ⟨hz₁,hz₂⟩ := both_small F hz
  exact ⟨by linarith,by linarith⟩

theorem drift_formula (he : F.ε ≤ 1/10) (y : both F) :
    coord (both F) m 0 (drift ha h₁ hd F m) y =
      TruncatedDrift.Ud ρ α F.ε d (Weighted.p F) y := by
  have hp := KernelProfile.Signed.front F he
  have hy : (y:ℝ) ∈ ModeLeibniz.profile F.ε := KernelProfile.both_eq F ▸ y.property
  have hu := TruncatedDrift.cutoff_formula ha h₁ hp TruncatedDrift.gevrey_window hd
    (show |(y:ℝ)| < 3/2 by linarith [TruncatedDrift.profile_abs he hy])
  change smear (centered ha h₁ hd) (coord (both F) m 0 (profile F m)) y = _
  rw [smear_apply,profile_eq]
  have h₀ : (∫ z in both F, signed F z) = 0 := by
    rw [KernelProfile.both_eq]
    simp only [signed,integral_complex_ofReal,hp.zero_mean,Complex.ofReal_zero]
  have hi := smear_integrable (kernel ha h₁ hd 0) (coord (both F) m 0 (profile F m)) y
  rw [profile_eq] at hi
  have hs : IntegrableOn (signed F) (both F) :=
    (smooth_signed F).continuous.continuousOn.integrableOn_compact (both_compact F)
  have hsh : (∫ z in both F, extend (centered ha h₁ hd) (y-z) * signed F z) =
      ∫ z in both F, extend (kernel ha h₁ hd 0) (y-z) * signed F z := by
    change (∫ z in both F, (extend (kernel ha h₁ hd 0) (y-z) - (gamma α d 0 : ℂ))
      * signed F z) = _
    simp only [sub_mul]
    rw [integral_sub hi (hs.integrable.const_mul _),integral_const_mul,h₀,mul_zero,sub_zero]
  rw [hsh]
  have hD := hu.1
  let D := fun z : ℝ × ℝ => Weighted.p F z.2 *
    CauchyKernel.cutoff ρ d α (coefficient α) z.1 (y-z.2)
  have hm : TruncatedDrift.Ud ρ α F.ε d (Weighted.p F) y =
      ∫ z in both F, ∫ r, D (r,z) := by
    have hm' : TruncatedDrift.Ud ρ α F.ε d (Weighted.p F) y =
        ∫ z in ModeLeibniz.profile F.ε, ∫ r, D (r,z) :=
      (integral_prod D hD).symm.trans (integral_prod_symm D hD)
    exact hm'.trans (congrArg (fun S : Set ℝ => ∫ z in S, ∫ r, D (r,z))
      (KernelProfile.both_eq F).symm)
  rw [hm,← integral_complex_ofReal]
  refine setIntegral_congr_fun (both_compact F).measurableSet fun z hz => ?_
  rw [extend_kernel _ _ _ 0 _ (diff_mem F y z hz)]
  simp only [D,finite,signed,zero_mul,Real.cos_zero,one_mul,integral_const_mul,
    Complex.ofReal_mul]
  exact mul_comm _ _

def convolution : C(Window,ℂ) →L[ℂ] Jet (both F) m →L[ℂ] Jet (both F) m :=
  convolveJetCLM (both_local F) (prodCLM (both F) m (profile F m)) (flat_prod (profile_flat F m))

def symbol : C(ℝ, Jet (both F) m →L[ℂ] Jet (both F) m) :=
  ⟨fun κ => convolution F m (kernel ha h₁ hd κ) - prodCLM (both F) m (drift ha h₁ hd F m),
    ((convolution F m).continuous.comp (kernel ha h₁ hd).continuous).sub continuous_const⟩

set_option maxHeartbeats 600000 in
/-- The zeroth vertical coordinate is precisely (nl:symbol). -/
theorem symbol_formula (he : F.ε ≤ 1/10) (κ : ℝ) (u : Jet (both F) m) (y : both F) :
    coord (both F) m 0 (symbol ha h₁ hd F m κ u) y =
      (∫ z in both F, (finite α d κ (y-z) : ℂ) *
        (signed F z * Compactness.rep (coord (both F) m 0 u) z)) -
      (TruncatedDrift.Ud ρ α F.ε d (Weighted.p F) y : ℂ) * coord (both F) m 0 u y := by
  simp only [symbol,convolution,ContinuousMap.coe_mk,sub_apply,map_sub,
    coord_convolveJetCLM,coord_zero_prod,rep_mul,profile_eq,Pi.mul_apply,mul_apply,
    drift_formula ha h₁ hd F m he]
  refine congrArg (fun w : ℂ => w - (TruncatedDrift.Ud ρ α F.ε d (Weighted.p F) y : ℂ) *
    coord (both F) m 0 u y) ?_
  exact setIntegral_congr_fun (both_compact F).measurableSet fun z hz => by
    rw [extend_kernel _ _ _ κ _ (diff_mem F y z hz)]

/-- Vertical projections commute with the full finite-cutoff multiplier.
This is the compatibility needed for independence of the choice of m. -/
theorem lower_symbol {n : ℕ} (h : n ≤ m) (he : F.ε ≤ 1/10) (κ : ℝ) (u : Jet (both F) m) :
    lower F h (symbol ha h₁ hd F m κ u) = symbol ha h₁ hd F n κ (lower F h u) := by
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [lower_zero,symbol_formula _ _ _ _ _ he,symbol_formula _ _ _ _ _ he,lower_zero]

theorem lower_axis {n : ℕ} (h : n ≤ m) (u : Jet (both F) m) :
    lower F h (prodCLM (both F) m (axis F m) u) =
      prodCLM (both F) n (axis F n) (lower F h u) := by
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [lower_zero,coord_zero_prod,coord_zero_prod,lower_zero,mul_apply,mul_apply,
    axis,axis,coord_restrictProfile,coord_restrictProfile]
  rfl

include ha h₁ in
theorem symbol_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ κ ≠ 0,
      ‖symbol ha h₁ hd F m κ‖ ≤ A * (1 + |κ| ^ (α - 1)) := by
  obtain ⟨L,hL,hk⟩ := kernel_bound ha h₁
  let P := prodCLM (both F) m (profile F m)
  let B := volume.real (both F) * ‖P‖
  let M := ((2:ℝ)^(m+1)-1) * (volume.real (both F) * remainder α * ‖profile F m‖)
  have hr := remainder_pos ha h₁
  have hn : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hm : 0 ≤ M := by unfold M; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B * L + M,by positivity,?_⟩
  intro d hd κ hκ
  have hx := Real.rpow_nonneg (abs_nonneg κ) (α-1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  change ‖convolution F m (kernel ha h₁ hd κ) u - prodCLM (both F) m (drift ha h₁ hd F m) u‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul,add_mul (B*L*(1+_)),mul_assoc B L]
  apply add_le_add
  · refine (norm_convolveJet (both_local F) P (flat_prod (profile_flat F m))
      (kernel ha h₁ hd κ) u).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk d hd κ hκ) hb)
      (norm_nonneg _)
  · refine (norm_prodCLM_le (both F) m _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (drift_bound ha h₁ hd F m) hn).trans
      (le_mul_of_one_le_right hm (le_add_of_nonneg_right hx))

include ha h₁ in
/-- An actual linear part for use in the iteration at any finite cutoff.
The bound is proportional to the uniform size B of ν and b, with prefactor
depending on α, the front and m only. -/
theorem linear_part {p : Scales} :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d : ℝ, ∀ hd : 8 ≤ d, ∀ B : ℝ, 0 ≤ B →
      ∀ ν b : C(p.I,ℝ), (∀ t, ‖ν t‖ ≤ B) → (∀ t, ‖b t‖ ≤ B) →
      ∃ a : LinearPart p (Jet (both F) m) α (B*c), ∀ k : ℝ, ∀ t : p.I,
        a.M (k,t) = ν t • symbol ha h₁ hd F m (p.scale t * k) -
          b t • prodCLM (both F) m (axis F m) := by
  obtain ⟨A,hA,h⟩ := symbol_bound ha h₁ F m
  refine ⟨A + ‖prodCLM (both F) m (axis F m)‖, by positivity,?_⟩
  intro d hd B hB ν b hν hb
  exact ⟨assemble ha h₁ hA hB (symbol ha h₁ hd F m) (prodCLM (both F) m (axis F m))
    ν b (h d hd) hν hb, fun _ _ => rfl⟩

end Gsqg.SlowSymbol
