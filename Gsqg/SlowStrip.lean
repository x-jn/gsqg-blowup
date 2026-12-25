module

public import Gsqg.FlowIntegral
public import Gsqg.VerticalJet
public import Gsqg.TimeChange
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Long-time Fourier iteration in st:slow

The norm is L¹ in Lebesgue frequency of the supremum over a closed time
interval. The variable in this Banach space is the weighted Fourier
coefficient. A pointwise Volterra operator below includes both the
multiplication and the division by the time-dependent weight.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace Gsqg.SlowStrip

/-- The running minimum and the physical scale are extended continuously
outside the slab. Only their restrictions to [0,T] enter the estimates.
Here c is D Q^(-C₃) and L is the ratio bound l². -/
structure Scales where
  T : ℝ
  time_pos : 0 < T
  c : ℝ
  c_pos : 0 < c
  L : ℝ
  L_pos : 0 < L
  bar : C(ℝ,ℝ)
  scale : C(ℝ,ℝ)
  bar_pos : ∀ t, 0 < bar t
  anti : AntitoneOn bar (Icc 0 T)
  lower : ∀ t ∈ Icc 0 T, bar t ≤ scale t
  upper : ∀ t ∈ Icc 0 T, scale t ≤ L * bar t

/-- The past minimum, without using future values of the physical scale. -/
def running (v : ℝ → ℝ) (t : ℝ) := sInf (v '' Icc 0 t)

section Past

variable {v : ℝ → ℝ} {T : ℝ}

theorem running_spec (hc : ContinuousOn v (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∃ u ∈ Icc 0 t, v u = running v t) ∧ ∀ u ∈ Icc 0 t, running v t ≤ v u := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1)
    (hc.mono (Icc_subset_Icc_right ht.2))
  have h : IsLeast (v '' Icc 0 t) (v u) :=
    ⟨mem_image_of_mem _ hu,by rintro _ ⟨r,hr,rfl⟩; exact hm hr⟩
  have he : running v t = v u := h.csInf_eq
  rw [he]
  exact ⟨⟨u,hu,rfl⟩,fun _ hr => hm hr⟩

theorem running_anti (hc : ContinuousOn v (Icc 0 T)) : AntitoneOn (running v) (Icc 0 T) := by
  intro u hu t ht hut
  obtain ⟨r,hr,he⟩ := (running_spec hc hu).1
  exact ((running_spec hc ht).2 r (Icc_subset_Icc_right hut hr)).trans_eq he

theorem running_continuous (hc : ContinuousOn v (Icc 0 T)) :
    ContinuousOn (running v) (Icc 0 T) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  have hlt (r : ℝ) (hr : r ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hrt : dist r t < δ) :
      running v r - running v t < ε := by
    obtain ⟨u,hu,he⟩ := (running_spec hc ht).1
    have hs : min r u ∈ Icc 0 r := ⟨le_min hr.1 hu.1,min_le_left _ _⟩
    have hlu : dist (min r u) u < δ := by
      rw [Real.dist_eq,← min_sub_sub_right, sub_self]
      rw [Real.dist_eq] at hrt
      rw [abs_lt] at hrt ⊢
      exact ⟨lt_min (by linarith [hu.2]) (neg_neg_of_pos hδ), (min_le_right _ _).trans_lt hδ⟩
    have hv := hd _ (Icc_subset_Icc_right hr.2 hs) _ (Icc_subset_Icc_right ht.2 hu) hlu
    rw [Real.dist_eq,he,abs_lt] at hv
    linarith [(running_spec hc hr).2 _ hs]
  refine ⟨δ,hδ,fun r hr t ht hrt => ?_⟩
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [hlt t ht r hr ((dist_comm _ _).trans_lt hrt)],hlt r hr t ht hrt⟩

def extend (hc : ContinuousOn v (Icc 0 T)) (ht : 0 < T) : C(ℝ,ℝ) :=
  ⟨fun r => v (projIcc 0 T ht.le r),hc.comp_continuous continuous_projIcc.subtypeVal
    (fun r => (projIcc 0 T ht.le r).property)⟩

theorem extend_eq (hc : ContinuousOn v (Icc 0 T)) (ht : 0 < T)
    {t : ℝ} (h : t ∈ Icc 0 T) : extend hc ht t = v t := by
  simp only [extend,ContinuousMap.coe_mk,projIcc_of_mem _ h]

open TimeChange MovingFrame

/-- Instantiate the long-time scale with the actual frequency and comparison
from st:t(i), without assuming monotonicity of the frequency itself. -/
theorem of_clock {P α c C τ l Q S lo hi f d : ℝ} {M : ℝ → Mat}
    {F : Frame T M} {b : ℝ → ℝ} (h : Estimates T P α c C τ l Q S lo hi f F b)
    (ht : 0 < T) (hl : 0 < l) (hd : 0 < d) :
    ∃ p : Scales, p.T = T ∧ p.c = d ∧ p.L = l^2 ∧
      ∀ t ∈ Icc 0 T, p.scale t = freq f T F.g t ∧ p.bar t = running (freq f T F.g) t := by
  let lam := freq f T F.g
  have hc : ContinuousOn lam (Icc 0 T) := fun t ht => (h.derivative t ht).continuousWithinAt
  have hp (t : ℝ) (h₁ : t ∈ Icc 0 T) : 0 < running lam t := by
    obtain ⟨u,hu,he⟩ := (running_spec hc h₁).1
    exact ((Real.exp_pos _).trans_le (h.range u (Icc_subset_Icc_right h₁.2 hu)).1).trans_eq he
  let p : Scales := {
    T := T
    time_pos := ht
    c := d
    c_pos := hd
    L := l^2
    L_pos := by positivity
    scale := extend hc ht
    bar := extend (running_continuous hc) ht
    bar_pos := fun t => hp _ (projIcc 0 T ht.le t).property
    anti := fun s hs t hu hst => by
      rw [extend_eq _ _ hs,extend_eq _ _ hu]
      exact running_anti hc hs hu hst
    lower := fun t hs => by
      rw [extend_eq _ _ hs,extend_eq _ _ hs]
      exact (running_spec hc hs).2 t (right_mem_Icc.mpr hs.1)
    upper := fun t hs => by
      rw [extend_eq _ _ hs,extend_eq _ _ hs]
      obtain ⟨u,hu,he⟩ := (running_spec hc hs).1
      rw [← he]
      exact h.compare u (Icc_subset_Icc_right hs.2 hu) t ⟨hu.2,hs.2⟩ }
  exact ⟨p,rfl,rfl,rfl,fun _ hs => ⟨extend_eq hc ht hs,extend_eq (running_continuous hc) ht hs⟩⟩

end Past

namespace Scales

variable (p : Scales)

abbrev I := Icc 0 p.T

def radius (t : ℝ) := p.c * p.bar t

def exponent (k t : ℝ) := (2 - t / p.T) * p.radius t * |k|

def weight (k t : ℝ) := (1 + p.bar t * |k|) * Real.exp (p.exponent k t)

def damping (k t u : ℝ) :=
  Real.exp (-(|k| / p.T) * ∫ r in u..t, p.radius r)

theorem radius_pos (t : ℝ) : 0 < p.radius t := mul_pos p.c_pos (p.bar_pos _)

theorem radius_cont : Continuous p.radius := continuous_const.mul p.bar.continuous

theorem radius_anti : AntitoneOn p.radius p.I :=
  fun _ hu _ ht hut => mul_le_mul_of_nonneg_left (p.anti hu ht hut) p.c_pos.le

theorem weight_pos (k t : ℝ) : 0 < p.weight k t :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (p.bar_pos t).le (abs_nonneg k)))
    (Real.exp_pos _)

theorem weight_cont : Continuous (Function.uncurry p.weight) := by
  unfold Function.uncurry weight exponent radius
  fun_prop

theorem time_factor {t : ℝ} (ht : t ∈ p.I) : 1 ≤ 2 - t / p.T := by
  linarith [(div_le_one p.time_pos).mpr ht.2]

theorem weight_ge_one (k : ℝ) {t : ℝ} (ht : t ∈ p.I) : 1 ≤ p.weight k t := by
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_nonneg_right (mul_nonneg (p.bar_pos t).le (abs_nonneg _))
  · exact Real.one_le_exp (mul_nonneg (mul_nonneg (zero_le_one.trans (p.time_factor ht))
      (p.radius_pos t).le) (abs_nonneg _))

theorem weight_add {t : ℝ} (ht : t ∈ p.I) (k h : ℝ) :
    p.weight (k+h) t ≤ p.weight k t * p.weight h t := by
  have ha := p.bar_pos t
  have hp : 0 ≤ (2 - t / p.T) * p.radius t :=
    mul_nonneg (zero_le_one.trans (p.time_factor ht)) (p.radius_pos t).le
  unfold weight exponent
  rw [mul_mul_mul_comm, ← Real.exp_add]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · have h₁ := mul_le_mul_of_nonneg_left (abs_add_le k h) ha.le
    linarith only [h₁,mul_nonneg (mul_nonneg ha.le (abs_nonneg k))
      (mul_nonneg ha.le (abs_nonneg h))]
  · rw [← mul_add]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (abs_add_le k h) hp)

theorem damping_le_one {u t : ℝ} (hut : u ≤ t) (k : ℝ) : p.damping k t u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (abs_nonneg _) p.time_pos.le))
    (intervalIntegral.integral_nonneg hut fun r _ => (p.radius_pos r).le)

/-- st:wb, including the exact integral of the running radius. -/
theorem weight_decay {u t : ℝ} (hu : u ∈ p.I) (ht : t ∈ p.I) (hut : u ≤ t) (k : ℝ) :
    p.weight k t ≤ p.weight k u * p.damping k t u := by
  have hi : (∫ r in u..t, p.radius r) ≤ (t-u) * p.radius u := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hut (p.radius_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun r hr =>
        p.radius_anti hu ⟨hu.1.trans hr.1,hr.2.trans ht.2⟩ hr.1)
  unfold weight damping
  rw [mul_assoc, ← Real.exp_add]
  have hp := p.bar_pos u
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (p.anti hu ht hut) (abs_nonneg _))
  apply Real.exp_monotone
  calc
    p.exponent k t ≤ (2 - t / p.T) * p.radius u * |k| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.radius_anti hu ht hut)
        (zero_le_one.trans (p.time_factor ht))) (abs_nonneg _)
    _ = p.exponent k u + -(|k| / p.T) * ((t-u) * p.radius u) := by
      unfold exponent
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonpos_left hi
      (neg_nonpos.mpr (div_nonneg (abs_nonneg _) p.time_pos.le)))

theorem damping_deriv (k t u : ℝ) :
    HasDerivAt (p.damping k t) (p.radius u * |k| * p.damping k t u / p.T) u := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (p.radius_cont.intervalIntegrable u t) p.radius_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    p.radius_cont.continuousAt
  apply ((h.const_mul (-(|k| / p.T))).exp).congr_deriv
  unfold damping
  ring

theorem damping_cont (k t : ℝ) : Continuous (p.damping k t) :=
  continuous_iff_continuousAt.mpr fun u => (p.damping_deriv k t u).continuousAt

/-- The derivative cost integrates to T independently of the frequency.
In particular, no division by the frequency occurs at zero. -/
theorem damping_mass (k : ℝ) {t : ℝ} (ht : t ∈ p.I) :
    (∫ u in (0:ℝ)..t, p.radius u * |k| * p.damping k t u) ≤ p.T := by
  have hT := p.time_pos
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (p.damping_cont k t).continuousOn (fun r _ => p.damping_deriv k t r)
    (((p.radius_cont.mul continuous_const).mul (p.damping_cont k t)).div_const p.T
      |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_div] at h
  have he : p.damping k t t = 1 := by simp [damping]
  have h0 : 0 ≤ p.damping k t 0 := (Real.exp_pos _).le
  exact (div_le_one hT).mp (h.trans_le (by linarith))

/-- A frequency multiplier split into a regular part and one derivative.
A and B are independent of time and of the frequency. -/
structure Symbol where
  m : C(ℝ × p.I, ℂ)
  A : ℝ
  B : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  bound : ∀ k (t : p.I), ‖m (k,t)‖ ≤ A + B * (p.radius t * |k|)

def regular : p.Symbol where
  m := 1
  A := 1
  B := 0
  hA := zero_le_one
  hB := le_rfl
  bound _ _ := by simp

/-- The symbol of λ(t)∂ₓ, including the zero-output convention. -/
def horizontal : p.Symbol where
  m := ⟨fun z => Complex.I * (p.scale z.2 : ℂ) * (z.1 : ℂ), by fun_prop⟩
  A := 0
  B := p.L / p.c
  hA := le_rfl
  hB := (div_pos p.L_pos p.c_pos).le
  bound k t := by
    have hs := (p.bar_pos t).le.trans (p.lower _ t.property)
    simp only [ContinuousMap.coe_mk,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,one_mul,zero_add,abs_of_nonneg hs,radius]
    rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ p.c_pos.ne']
    exact mul_le_mul_of_nonneg_right (p.upper _ t.property) (abs_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The weighted Fourier space. No atom at an integer is included. -/
abbrev Space (p : Scales) (E : Type*) [NormedAddCommGroup E] := ℝ →₁[volume] C(p.I,E)

def clamp : ℝ → p.I := projIcc 0 p.T p.time_pos.le

theorem clamp_cont : Continuous p.clamp := continuous_projIcc

theorem clamp_eq (u : p.I) : p.clamp u = u := projIcc_of_mem _ u.property

def primitive (f : C(p.I,E)) : C(p.I,E) :=
  ⟨fun t => ∫ u in (0:ℝ)..t.val, f (p.clamp u),
    (intervalIntegral.continuous_primitive
      (fun a b => (f.continuous.comp p.clamp_cont).intervalIntegrable a b) 0).comp
      continuous_subtypeVal⟩

theorem primitive_cont : Continuous (p.primitive (E := E)) := by
  have h : LipschitzWith p.T.toNNReal (p.primitive (E := E)) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal p.T p.time_pos.le]
    apply (ContinuousMap.norm_le _ (mul_nonneg p.time_pos.le (norm_nonneg _))).mpr
    intro t
    rw [sub_apply]
    unfold primitive
    simp only [ContinuousMap.coe_mk]
    rw [← intervalIntegral.integral_sub (f := fun u => f (p.clamp u)) (g := fun u => g (p.clamp u))
      ((f.continuous.comp p.clamp_cont).intervalIntegrable _ _)
      ((g.continuous.comp p.clamp_cont).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖f-g‖) (fun u _ => (f-g).norm_coe_le_norm (p.clamp u))).trans ?_
    rw [sub_zero, abs_of_nonneg t.property.1,mul_comm]
    exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
  exact h.continuous

namespace Symbol

variable {p} (a : p.Symbol)

def gain := p.T * (a.A + a.B)

theorem gain_nonneg : 0 ≤ a.gain := mul_nonneg p.time_pos.le (add_nonneg a.hA a.hB)

def integrand (k : ℝ) (f : C(p.I,E)) : C(p.I,E) :=
  ⟨fun t => (a.m (k,t) / (p.weight k t : ℂ)) • f t, by
    have hw : Continuous fun t : p.I => p.weight k t :=
      by unfold weight exponent radius; fun_prop
    exact ((a.m.continuous.comp (f := fun t : p.I => (k,t)) (continuous_const.prodMk continuous_id)).div
      (Complex.continuous_ofReal.comp hw) (fun t => Complex.ofReal_ne_zero.mpr
        (p.weight_pos k t).ne')).smul f.continuous⟩

/-- The operator on a single continuous trajectory of Fourier coefficients. -/
def path (k : ℝ) (f : C(p.I,E)) : C(p.I,E) :=
  ⟨fun t => p.weight k t • p.primitive (a.integrand k f) t, by
    have hw : Continuous fun t : p.I => p.weight k t :=
      by unfold weight exponent radius; fun_prop
    exact hw.smul (p.primitive _).continuous⟩

theorem path_cont : Continuous (Function.uncurry (a.path (E := E))) := by
  have hi : Continuous (Function.uncurry (a.integrand (E := E))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hw : Continuous (fun z : (ℝ × C(p.I,E)) × p.I => p.weight z.1.1 z.2) :=
      by unfold weight exponent radius; fun_prop
    exact ((a.m.continuous.comp (continuous_fst.fst.prodMk continuous_snd)).div
      (Complex.continuous_ofReal.comp hw) (fun z => Complex.ofReal_ne_zero.mpr
        (p.weight_pos _ _).ne')).smul (continuous_fst.snd.eval continuous_snd)
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hw : Continuous (fun z : (ℝ × C(p.I,E)) × p.I => p.weight z.1.1 z.2) :=
    by unfold weight exponent radius; fun_prop
  exact hw.smul ((p.primitive_cont.comp (hi.comp continuous_fst)).eval continuous_snd)

theorem coefficient_bound (k : ℝ) (f : C(p.I,E)) (t u : p.I) (hut : u ≤ t) :
    ‖p.weight k t • a.integrand k f u‖ ≤
      (a.A + a.B * (p.radius u * |k| * p.damping k t u)) * ‖f‖ := by
  have hd : 0 ≤ p.damping k t u := (Real.exp_pos _).le
  have hr : p.weight k t / p.weight k u ≤ p.damping k t u := by
    rw [div_le_iff₀ (p.weight_pos _ _),mul_comm]
    exact p.weight_decay u.property t.property hut k
  simp only [integrand,ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg (p.weight_pos k t).le,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (p.weight_pos k u)]
  rw [← mul_assoc,← mul_div_assoc,mul_comm (p.weight _ _),mul_div_assoc]
  apply mul_le_mul _ (f.norm_coe_le_norm u) (norm_nonneg _)
    (add_nonneg a.hA (mul_nonneg a.hB (mul_nonneg
      (mul_nonneg (p.radius_pos u).le (abs_nonneg _)) hd)))
  refine (mul_le_mul (a.bound k u) hr (div_nonneg (p.weight_pos _ _).le (p.weight_pos _ _).le)
    (add_nonneg a.hA (mul_nonneg a.hB (mul_nonneg (p.radius_pos u).le (abs_nonneg _))))).trans ?_
  rw [add_mul,mul_assoc a.B]
  exact add_le_add (mul_le_of_le_one_right a.hA (p.damping_le_one hut k)) le_rfl

theorem path_bound (k : ℝ) (f : C(p.I,E)) : ‖a.path k f‖ ≤ a.gain * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg a.gain_nonneg (norm_nonneg _))).mpr
  intro t
  let G := fun u => p.radius u * |k| * p.damping k t u
  have hg : Continuous G := (p.radius_cont.mul continuous_const).mul (p.damping_cont _ _)
  let F := fun u => p.weight k t • a.integrand k f (p.clamp u)
  have hf : Continuous F := continuous_const.smul ((a.integrand k f).continuous.comp p.clamp_cont)
  simp only [path,primitive,ContinuousMap.coe_mk,← intervalIntegral.integral_smul]
  refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
  have hu (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) : ‖F u‖ ≤ (a.A + a.B * G u) * ‖f‖ := by
    have hs : u ∈ p.I := ⟨hu.1,hu.2.trans t.property.2⟩
    unfold F
    rw [clamp, projIcc_of_mem _ hs]
    exact a.coefficient_bound k f t ⟨u,hs⟩ hu.2
  refine (intervalIntegral.integral_mono_on t.property.1 (hf.norm.intervalIntegrable _ _)
    ((continuous_const.add (continuous_const.mul hg)).mul continuous_const
      |>.intervalIntegrable _ _) hu).trans ?_
  change (∫ u in (0:ℝ)..t.val, (a.A + a.B * G u) * ‖f‖) ≤ _
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add
    (f := fun _ => a.A) (g := fun u => a.B * G u)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [gain,mul_add,mul_comm p.T a.B]
  exact add_le_add (mul_le_mul_of_nonneg_right t.property.2 a.hA)
    (mul_le_mul_of_nonneg_left (p.damping_mass k t.property) a.hB)

theorem path_sub (k : ℝ) (f g : C(p.I,E)) :
    a.path k (f - g) = a.path k f - a.path k g := by
  apply ContinuousMap.ext
  intro t
  simp only [path,primitive,sub_apply,ContinuousMap.coe_mk]
  rw [← smul_sub,← intervalIntegral.integral_sub
    (f := fun u => a.integrand k f (p.clamp u)) (g := fun u => a.integrand k g (p.clamp u))
    (((a.integrand k f).continuous.comp p.clamp_cont).intervalIntegrable _ _)
    (((a.integrand k g).continuous.comp p.clamp_cont).intervalIntegrable _ _)]
  simp only [integrand,ContinuousMap.coe_mk,sub_apply,smul_sub]

theorem integrable_nemytskii {X : Type*} [NormedAddCommGroup X] (F : ℝ → X → X)
    (hc : Continuous (Function.uncurry F)) (C : ℝ) (hb : ∀ k x, ‖F k x‖ ≤ C * ‖x‖)
    (f : ℝ →₁[volume] X) : Integrable (fun k => F k (f k)) := by
  have hp : AEStronglyMeasurable (fun k : ℝ => (k,f k)) volume :=
    continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)
  have he : AEStronglyMeasurable (fun k => F k (f k)) volume :=
    hc.comp_aestronglyMeasurable hp
  exact ((L1.integrable_coeFn f).norm.const_mul C).mono' he
    (Eventually.of_forall fun k => hb _ _)

theorem path_integrable (f : p.Space E) : Integrable (fun k => a.path k (f k)) :=
  integrable_nemytskii a.path a.path_cont a.gain a.path_bound f

def apply (f : p.Space E) : p.Space E := (a.path_integrable f).toL1 _

theorem apply_ae (f : p.Space E) : a.apply f =ᵐ[volume] fun k => a.path k (f k) :=
  (a.path_integrable f).coeFn_toL1

theorem norm_apply (f : p.Space E) : ‖a.apply f‖ ≤ a.gain * ‖f‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _).norm
    ((L1.integrable_coeFn _).norm.const_mul _) ?_
  filter_upwards [a.apply_ae f] with k hk
  rw [hk]
  exact a.path_bound _ _

theorem apply_sub (f g : p.Space E) : a.apply (f-g) = a.apply f - a.apply g := by
  apply Lp.ext
  filter_upwards [a.apply_ae (f-g),Lp.coeFn_sub f g,Lp.coeFn_sub (a.apply f) (a.apply g),
    a.apply_ae f,a.apply_ae g] with k h₁ h₂ h₃ h₄ h₅
  simp only [h₁,h₂,h₃,Pi.sub_apply,h₄,h₅,a.path_sub]

theorem dist_apply (f g : p.Space E) :
    dist (a.apply f) (a.apply g) ≤ a.gain * dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← a.apply_sub]
  exact a.norm_apply _


/-- Undoing the weight recovers the original Fourier coefficient. -/
def raw (f : p.Space E) (k : ℝ) (t : p.I) : E := (p.weight k t)⁻¹ • f k t

theorem apply_raw (f : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I, raw (a.apply f) k t =
      ∫ u in (0:ℝ)..t.val, a.m (k,p.clamp u) • raw f k (p.clamp u) := by
  filter_upwards [a.apply_ae f] with k hk
  intro t
  simp only [raw,hk,path,ContinuousMap.coe_mk,inv_smul_smul₀ (p.weight_pos k t).ne',
    primitive,integrand]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [div_eq_mul_inv,mul_smul,← Complex.ofReal_inv,Complex.coe_smul]

theorem apply_zero (f : p.Space E) :
    ∀ᵐ k : ℝ, a.apply f k ⟨0,left_mem_Icc.mpr p.time_pos.le⟩ = 0 := by
  filter_upwards [a.apply_ae f] with k hk
  simp [hk,path,primitive]

theorem raw_cont (f : p.Space E) (k : ℝ) :
    Continuous (fun t => raw f k (p.clamp t)) := by
  have hw : Continuous (fun t => p.weight k (p.clamp t)) :=
    by unfold weight exponent radius; have hc := p.clamp_cont; fun_prop
  exact (hw.inv₀ (fun _ => (p.weight_pos k _).ne')).smul ((f k).continuous.comp p.clamp_cont)

/-- Time differentiation in unweighted coefficients. Both endpoints use
derivatives relative to the same closed interval. -/
theorem apply_deriv [CompleteSpace E] (f : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I, HasDerivWithinAt (fun u => raw (a.apply f) k (p.clamp u))
      (a.m (k,t) • raw f k t) p.I t := by
  filter_upwards [a.apply_raw f] with k hk
  intro t
  let F := fun u => a.m (k,p.clamp u) • raw f k (p.clamp u)
  have hc : Continuous F := (a.m.continuous.comp
    (continuous_const.prodMk p.clamp_cont)).smul (raw_cont f k)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.val)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : F t.val = a.m (k,t) • raw f k t := by simp [F,p.clamp_eq]
  rw [he] at hd
  refine hd.hasDerivWithinAt.congr_of_mem ?_ t.property
  intro r hr
  simpa only [F,clamp,projIcc_of_mem _ hr] using hk ⟨r,hr⟩

theorem weight_raw (f : p.Space E) (k : ℝ) (t : p.I) :
    p.weight k t * ‖raw f k t‖ ≤ ‖f k‖ := by
  rw [raw,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos _ _).le),
    ← mul_assoc,mul_inv_cancel₀ (p.weight_pos k t).ne',one_mul]
  exact (f k).norm_coe_le_norm t

theorem norm_formula (f : p.Space E) :
    ‖f‖ = ∫ k : ℝ, ⨆ t : p.I, p.weight k t * ‖raw f k t‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards with k
  let : Nonempty p.I := ⟨⟨0,left_mem_Icc.mpr p.time_pos.le⟩⟩
  have hb : BddAbove (range fun t : p.I => p.weight k t * ‖raw f k t‖) :=
    ⟨‖f k‖,forall_mem_range.mpr (weight_raw f k)⟩
  refine le_antisymm ?_ (ciSup_le (weight_raw f k))
  have hz : 0 ≤ ⨆ t : p.I, p.weight k t * ‖raw f k t‖ :=
    (mul_nonneg (p.weight_pos k 0).le (norm_nonneg _)).trans
      (le_ciSup hb (⟨0,left_mem_Icc.mpr p.time_pos.le⟩ : p.I))
  apply ((f k).norm_le hz).mpr
  intro t
  refine le_trans ?_ (le_ciSup hb t)
  rw [raw,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos _ _).le),
    ← mul_assoc,mul_inv_cancel₀ (p.weight_pos k t).ne',one_mul]

end Symbol

theorem physical_moment (h : p.L ≤ p.c) (t : p.I) (k : ℝ) (n : ℕ) :
    (p.scale t * |k|)^n ≤ n.factorial * p.weight k t := by
  have hs := (p.bar_pos t).le.trans (p.lower _ t.property)
  have hm : p.scale t ≤ p.radius t := (p.upper t t.property).trans
    (mul_le_mul_of_nonneg_right h (p.bar_pos t).le)
  have hi : p.scale t * |k| ≤ p.exponent k t := mul_le_mul_of_nonneg_right
    (hm.trans (le_mul_of_one_le_left (p.radius_pos _).le (p.time_factor t.property)))
    (abs_nonneg _)
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  rw [mul_comm (n.factorial : ℝ),← div_le_iff₀ hfac]
  refine (Real.pow_div_factorial_le_exp _ (mul_nonneg hs (abs_nonneg k)) n).trans ?_
  exact (Real.exp_monotone hi).trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (le_add_of_nonneg_right (mul_nonneg (p.bar_pos t).le (abs_nonneg _))))

/-- Uniform spatial moments in physical coordinates with time supremum
inside the frequency integral. -/
theorem physical_integral (h : p.L ≤ p.c) (f : p.Space E) (n : ℕ) :
    (∫⁻ k : ℝ, ⨆ t : p.I, ENNReal.ofReal
      ((p.scale t * |k|)^n * ‖Symbol.raw f k t‖)) ≤ ENNReal.ofReal (n.factorial * ‖f‖) := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((L1.integrable_coeFn f).norm.const_mul _)
      (Eventually.of_forall fun _ => by positivity)]
  apply lintegral_mono
  intro k
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right (p.physical_moment h t k n) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Symbol.weight_raw f k t) (by positivity)

theorem late_radius (h : 3*p.L ≤ p.c) {f : ℝ} (t : p.I) (ht : f ≤ p.scale t) :
    2*p.scale t + f/16 ≤ p.radius t := by
  have hs := (p.bar_pos t).le.trans (p.lower _ t.property)
  have hu : 3 * p.scale t ≤ p.radius t := by
    refine (mul_le_mul_of_nonneg_left (p.upper _ t.property)
      (by norm_num : 0 ≤ (3:ℝ))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (p.bar_pos _).le
  linarith

theorem late_weight {ρ : ℝ} (t : p.I) (k : ℝ)
    (ht : 2 * p.scale t + ρ ≤ p.radius t) :
    (1 + p.scale t * |k|)^2 * Real.exp (ρ * |k|) ≤ p.weight k t := by
  have hs := (p.bar_pos t).le.trans (p.lower t t.property)
  have he : 1 + p.scale t * |k| ≤ Real.exp (p.scale t * |k|) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hp := p.bar_pos t
  calc
    _ ≤ Real.exp (p.scale t * |k|)^2 * Real.exp (ρ * |k|) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (Real.exp_pos _).le
    _ = Real.exp ((2*p.scale t + ρ) * |k|) := by
      rw [sq,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (p.exponent k t) := Real.exp_monotone
      (mul_le_mul_of_nonneg_right (ht.trans
        (le_mul_of_one_le_left (p.radius_pos t).le (p.time_factor t.property))) (abs_nonneg _))
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le
      (le_add_of_nonneg_right (mul_nonneg hp.le (abs_nonneg _)))

/-- Part (i) with an arbitrary terminal time set. The supremum is inside
the integral, so the same weight is used at the time of each evaluation. -/
theorem late_integral (f : p.Space E) (J : Set p.I) (ρ : ℝ)
    (hJ : ∀ t ∈ J, 2 * p.scale t + ρ ≤ p.radius t) :
    (∫⁻ k : ℝ, ⨆ t ∈ J, ENNReal.ofReal ((1 + p.scale t * |k|)^2 * Real.exp (ρ * |k|) *
      ‖Symbol.raw f k t‖)) ≤ ENNReal.ofReal ‖f‖ := by
  rw [L1.norm_eq_integral_norm,ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn f).norm
    (Eventually.of_forall fun k => norm_nonneg _)]
  apply lintegral_mono
  intro k
  refine iSup₂_le fun t ht => ?_
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (p.late_weight t k (hJ t ht)) (norm_nonneg _)).trans (Symbol.weight_raw f k t))


abbrev Fourier (p : Scales) (D : Set ℝ) [CompactSpace D] (m : ℕ) :=
  p.Space (VerticalJet.Jet D m)

theorem fourier_complete (D : Set ℝ) [CompactSpace D] (m : ℕ) :
    CompleteSpace (p.Fourier D m) := inferInstance

/-- The two Duhamel estimates of st:duh. The factor T is kept explicit. -/
theorem duhamel (f : p.Space E) :
    ‖p.horizontal.apply f‖ ≤ p.T * (p.L / p.c) * ‖f‖ ∧
    ‖p.regular.apply f‖ ≤ p.T * ‖f‖ := by
  constructor
  · simpa only [Symbol.gain,horizontal,zero_add] using p.horizontal.norm_apply f
  · simpa only [Symbol.gain,regular,add_zero,mul_one] using p.regular.norm_apply f
end Scales
/-- The series begins in degree two. The multilinear coefficients can
include the vertical polynomial from the exterior field, as well as the
terms from the self-interaction, without requiring a common cutoff. -/
abbrev Series (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  ∀ n : ℕ, ContinuousMultilinearMap ℂ (fun _ : Fin (n+2) => X) X

namespace Series

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (A : Series X) {R : ℝ} {x y : X}

def major (R : ℝ) (n : ℕ) := ‖A n‖ * (n+2 : ℕ) * R^n

def term (x : X) (n : ℕ) := A n (fun _ => x)

def sum (x : X) := ∑' n, A.term x n

theorem term_zero (n : ℕ) : A.term 0 n = 0 :=
  (A n).map_coord_zero (0 : Fin (n+2)) rfl

theorem sum_zero : A.sum 0 = 0 := by simp [sum,A.term_zero]

theorem term_diff (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖A.term x n - A.term y n‖ ≤ A.major R n * R * ‖x-y‖ := by
  have h := (A n).norm_image_sub_le (fun _ => x) (fun _ => y)
  have hR := (norm_nonneg _).trans hx
  have hdiff : ‖(fun _ : Fin (n+2) => x) - (fun _ => y)‖ ≤ ‖x-y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl)
  have hmax : max ‖fun _ : Fin (n+2) => x‖ ‖fun _ : Fin (n+2) => y‖ ≤ R :=
    max_le ((pi_norm_le_iff_of_nonneg hR).mpr (fun _ => hx))
      ((pi_norm_le_iff_of_nonneg hR).mpr (fun _ => hy))
  rw [Fintype.card_fin, show n + 2 - 1 = n + 1 by omega] at h
  refine h.trans ?_
  rw [major,mul_assoc (‖A n‖ * _) (R^n),← pow_succ]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_max_of_le_left (norm_nonneg _)) hmax _) (by positivity)) hdiff (norm_nonneg _)
    (by positivity)

theorem summable [CompleteSpace X] (h : Summable (A.major R)) (hx : ‖x‖ ≤ R) :
    Summable (A.term x) := by
  refine ((h.mul_right R).mul_right ‖x‖).of_norm_bounded ?_
  intro n
  simpa only [A.term_zero,sub_zero] using A.term_diff hx
    (show ‖(0 : X)‖ ≤ R from (norm_zero.trans_le ((norm_nonneg x).trans hx))) n

theorem dist_sum [CompleteSpace X] (h : Summable (A.major R))
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    dist (A.sum x) (A.sum y) ≤ (∑' n, A.major R n) * R * dist x y := by
  rw [sum,sum,dist_eq_norm,dist_eq_norm,← (A.summable h hx).tsum_sub (A.summable h hy)]
  exact tsum_of_norm_bounded ((h.hasSum.mul_right R).mul_right ‖x-y‖) (A.term_diff hx hy)

end Series

namespace Scales

variable (p : Scales) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The low-frequency linear piece includes the derivative in its
definition. The high piece and every term starting at degree two are
differentiated by the weighted Volterra operator. -/
structure Flux where
  low : p.Space E →L[ℝ] p.Space E
  high : p.Space E →L[ℝ] p.Space E
  series : Series (p.Space E)
  drive : p.Space E

namespace Flux

variable {p E} (a : p.Flux E) {R : ℝ}

def update (x : p.Space E) : p.Space E :=
  p.regular.apply (a.low x + a.drive) + p.horizontal.apply (a.high x + a.series.sum x)

def cost (R : ℝ) :=
  p.T * ‖a.low‖ + p.T * (p.L / p.c) * (‖a.high‖ + (∑' n, a.series.major R n) * R)

theorem regular_gain : p.regular.gain = p.T := by simp [regular,Symbol.gain]

theorem horizontal_gain : p.horizontal.gain = p.T * (p.L / p.c) := by
  simp [horizontal,Symbol.gain]

theorem update_zero : ‖a.update 0‖ ≤ p.T * ‖a.drive‖ := by
  have hzero : p.horizontal.apply (0 : p.Space E) = 0 :=
    norm_le_zero_iff.mp (by simpa using p.horizontal.norm_apply (0 : p.Space E))
  simp only [update,map_zero,zero_add,a.series.sum_zero,hzero,add_zero]
  exact (p.duhamel a.drive).2

theorem update_dist [CompleteSpace E] (h : Summable (a.series.major R))
    {x y : p.Space E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    dist (a.update x) (a.update y) ≤ a.cost R * dist x y := by
  have hl := p.regular.dist_apply (a.low x+a.drive) (a.low y+a.drive)
  rw [regular_gain,dist_add_right] at hl
  have hh := p.horizontal.dist_apply (a.high x+a.series.sum x) (a.high y+a.series.sum y)
  rw [horizontal_gain] at hh
  have hm := a.series.dist_sum h hx hy
  have hd (f : p.Space E →L[ℝ] p.Space E) : dist (f x) (f y) ≤ ‖f‖ * dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact f.le_opNorm _
  have hb : dist (a.high x+a.series.sum x) (a.high y+a.series.sum y) ≤
      (‖a.high‖ + (∑' n, a.series.major R n) * R) * dist x y := by
    rw [add_mul]
    exact (dist_add_add_le _ _ _ _).trans (add_le_add (hd a.high) hm)
  unfold update cost
  rw [add_mul,mul_assoc p.T ‖a.low‖,mul_assoc (p.T * _)]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add
    (hl.trans (mul_le_mul_of_nonneg_left (hd a.low) p.time_pos.le))
    (hh.trans (mul_le_mul_of_nonneg_left hb ((horizontal_gain (p := p)) ▸ p.horizontal.gain_nonneg))))

structure Small (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  summable : Summable (a.series.major R)
  drive : p.T * ‖a.drive‖ ≤ R / 4
  slope : a.cost R ≤ 1 / 2

variable [CompleteSpace E]

theorem contraction (h : a.Small R) {x y : p.Space E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    dist (a.update x) (a.update y) ≤ (1 / 2 : ℝ) * dist x y :=
  (a.update_dist h.summable hx hy).trans (mul_le_mul_of_nonneg_right h.slope dist_nonneg)

theorem self_map (h : a.Small R) :
    MapsTo a.update (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
  have hd := a.contraction h hx (show ‖(0 : p.Space E)‖ ≤ R by simpa using h.nonneg)
  rw [dist_zero_right,dist_eq_norm] at hd
  exact (norm_le_norm_sub_add _ (a.update 0)).trans
    (by linarith only [hd,hx,a.update_zero,h.drive,h.nonneg])

/-- Banach iteration of the actual time-integrated map from zero. -/
theorem iterate (h : a.Small R) :
    ∃ f : p.Space E, ‖f‖ ≤ R ∧ a.update f = f ∧
      Tendsto (fun n => a.update^[n] 0) atTop (𝓝 f) ∧
      ∀ g, ‖g‖ ≤ R → a.update g = g → g = f := by
  let b := Metric.closedBall (0 : p.Space E) R
  have hm := a.self_map h
  have hc : ContractingWith (1/2) (hm.restrict a.update b b) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hx : ‖x.val‖ ≤ R := by
      rw [← dist_zero_right]
      exact x.property
    have hy : ‖y.val‖ ≤ R := by
      rw [← dist_zero_right]
      exact y.property
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact a.contraction h hx hy
  have h0 : (0 : p.Space E) ∈ b := Metric.mem_closedBall_self h.nonneg
  obtain ⟨f,hf,he,ht,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc h0 (edist_ne_top _ _)
  have hn : ‖f‖ ≤ R := by simpa [Metric.mem_closedBall] using hf
  refine ⟨f,hn,he,ht,?_⟩
  intro g hg hge
  have hdist := a.contraction h hg hn
  rw [hge,he.eq] at hdist
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := g) (y := f)])

/-- The Picard limit solves the differential equation at almost every
frequency on a *single* full-measure set for all times. -/
def Evolves (f g : p.Space E) : Prop :=
    ∀ᵐ k : ℝ, Symbol.raw g k ⟨0,left_mem_Icc.mpr p.time_pos.le⟩ = 0 ∧
      ∀ t : p.I, HasDerivWithinAt (fun r => Symbol.raw g k (p.clamp r))
        (Symbol.raw (a.low f + a.drive) k t +
          (Complex.I * (p.scale t : ℂ) * (k : ℂ)) •
            Symbol.raw (a.high f + a.series.sum f) k t) p.I t

theorem update_evolves (f : p.Space E) : a.Evolves f (a.update f) := by
  let g := a.low f + a.drive
  let h := a.high f + a.series.sum f
  have he : a.update f =ᵐ[volume] (fun k => p.regular.apply g k + p.horizontal.apply h k) :=
    Lp.coeFn_add _ _
  filter_upwards [he,p.regular.apply_zero g,p.horizontal.apply_zero h,
    p.regular.apply_deriv g,p.horizontal.apply_deriv h] with k hk h₁ h₂ d₁ d₂
  constructor
  · simp only [Symbol.raw,hk,add_apply,h₁,h₂,add_zero,smul_zero]
  · intro t
    have hd := (d₁ t).add (d₂ t)
    have hm : p.regular.m (k,t) = 1 := rfl
    rw [hm,one_smul] at hd
    simp only [Symbol.raw,hk,add_apply,smul_add]
    exact hd

omit [CompleteSpace E] in
theorem evolves_unique {f g h : p.Space E} (hg : a.Evolves f g) (hh : a.Evolves f h) :
    g = h := by
  apply Lp.ext
  filter_upwards [hg,hh] with k hk hl
  have h0 : (0 : ℝ) ∈ p.I := left_mem_Icc.mpr p.time_pos.le
  let d := fun u => Symbol.raw g k (p.clamp u) - Symbol.raw h k (p.clamp u)
  have hd (r : ℝ) (hr : r ∈ p.I) : HasDerivWithinAt d 0 p.I r := by
    exact ((hk.2 ⟨r,hr⟩).sub (hl.2 ⟨r,hr⟩)).congr_deriv (sub_self _)
  have hd0 : d 0 = 0 := by
    unfold d
    rw [clamp,projIcc_of_mem _ h0,hk.1,hl.1,sub_self]
  apply ContinuousMap.ext
  intro t
  have ht := (convex_Icc (0 : ℝ) p.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := d) (f' := fun _ => 0) (C := 0) hd (by simp) h0 t.property
  rw [hd0,sub_zero,zero_mul,norm_le_zero_iff] at ht
  unfold d at ht
  rw [p.clamp_eq,sub_eq_zero,Symbol.raw,Symbol.raw] at ht
  exact (smul_right_injective E (inv_ne_zero (p.weight_pos k t).ne')) ht

theorem differential (f : p.Space E) : a.update f = f ↔ a.Evolves f f :=
  ⟨fun hf => by simpa only [hf] using a.update_evolves f,
    fun h => a.evolves_unique (a.update_evolves f) h⟩

theorem solve (h : a.Small R) :
    ∃! f : p.Space E, ‖f‖ ≤ R ∧ a.Evolves f f := by
  obtain ⟨f,hf,he,_,hu⟩ := a.iterate h
  exact ⟨f,⟨hf,(a.differential f).mp he⟩,fun g hg =>
    hu g hg.1 ((a.differential g).mpr hg.2)⟩

/-- An invariant closed symmetry class can be imposed without restricting
uniqueness to that class. Only preservation on the ball is needed. -/
theorem invariant (h : a.Small R) {P : Set (p.Space E)} (hc : IsClosed P)
    (h0 : 0 ∈ P) (hs : ∀ f ∈ P, ‖f‖ ≤ R → a.update f ∈ P) :
    ∃ f ∈ P, ‖f‖ ≤ R ∧ a.Evolves f f ∧
      ∀ g, ‖g‖ ≤ R → a.Evolves g g → g = f := by
  obtain ⟨f,hf,he,ht,hu⟩ := a.iterate h
  refine ⟨f,hc.mem_of_tendsto ht (Eventually.of_forall ?_),hf,(a.differential f).mp he,
    fun g hg hd => hu g hg ((a.differential g).mpr hd)⟩
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine hs _ ih ?_
    rw [← dist_zero_right]
    exact (a.self_map h).iterate n (Metric.mem_closedBall_self h.nonneg)

/-- Compatibility between vertical regularity levels, once the projection
is norm decreasing and intertwines the updates on the high-order ball. -/
theorem project {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (b : p.Flux Y) (h : a.Small R)
    (P : p.Space Y → p.Space E)
    (hP : ∀ g, ‖P g‖ ≤ ‖g‖)
    (hc : ∀ g, ‖g‖ ≤ R → P (b.update g) = a.update (P g))
    {f : p.Space E} {g : p.Space Y}
    (hf : ‖f‖ ≤ R) (he : a.Evolves f f) (hg : ‖g‖ ≤ R) (hd : b.Evolves g g) :
    P g = f := by
  have hv := hc g hg
  rw [(b.differential g).mpr hd] at hv
  exact (a.solve h).unique ⟨(hP g).trans hg,(a.differential _).mp hv.symm⟩ ⟨hf,he⟩

omit [CompleteSpace E] in
/-- Absorb a geometric tail after the two retained low-degree inputs.
The remaining numerical tests keep the time length in both gains. -/
theorem small_geometric {D : ℝ} (hR : 0 ≤ R)
    (hM : ∀ n : ℕ, a.series.major R n ≤ D * ((1/2 : ℝ)^n))
    (h₀ : p.T * ‖a.drive‖ ≤ R / 4)
    (h₁ : p.T * ‖a.low‖ ≤ 1 / 4)
    (h₂ : p.T * (p.L / p.c) * (‖a.high‖ + 2 * D * R) ≤ 1 / 4) : a.Small R := by
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left D
  have hm : Summable (a.series.major R) := hs.summable.of_nonneg_of_le
    (fun n => by unfold Series.major; positivity) hM
  have hh : (∑' n, a.series.major R n) ≤ 2*D := by
    refine (hasSum_le hM hm.hasSum hs).trans_eq ?_
    ring
  have hl : 0 ≤ p.T * (p.L / p.c) :=
    mul_nonneg p.time_pos.le (div_nonneg p.L_pos.le p.c_pos.le)
  refine ⟨hR,hm,h₀,?_⟩
  exact (add_le_add h₁ ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hR)) hl).trans h₂)).trans_eq (by norm_num)

end Flux
end Scales
end Gsqg.SlowStrip
