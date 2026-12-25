module

public import Gsqg.EarlyFinal
public import Gsqg.LevelVelocity
public import Gsqg.MovingJoin

@[expose] public section

/-!
# Dependence of early strip solutions on the physical coefficients

This gives a direct estimate for §5.11, Step 5. The affine drift can
be unbounded and can differ between solutions. Dividing by a quadratic
weight costs only a bounded zeroth-order term along the characteristics.
Compact support of the fixed-scale kernel makes the same weighted norm
suitable for the convolution.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Gsqg.EarlyStability
open EarlyKernel (Domain)
open EarlyHigher (Time)
open EarlyTensor EarlyUnique EarlyTransport EarlyVelocity
open EarlyCoordinates (drift)
open EarlyChain (Original)

variable {T d K M D U A B ε : ℝ}
  {g : Point → Point} {w z : Domain T → ℝ}
  {V V' : Domain T → Point} {ν ν' χ χ' r r' lam : ℝ → ℝ}

def W (x : Point) := 1 + x.1 ^ 2 + x.2 ^ 2

theorem one_le (x : Point) : 1 ≤ W x := by
  unfold W
  linarith only [sq_nonneg x.1, sq_nonneg x.2]

theorem pos (x : Point) : 0 < W x := zero_lt_one.trans_le (one_le x)

theorem norm_sq (x : Point) : ‖x‖ ^ 2 ≤ W x := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (Kernel.norm_le_radius x) 2
  rw [Kernel.radius,Real.sq_sqrt (by positivity)] at h
  unfold W
  linarith only [h]

theorem norm_le (x : Point) : ‖x‖ ≤ W x := by
  linarith only [norm_sq x,one_le x,sq_nonneg (‖x‖-1)]

theorem W_le {x : Point} (h : ‖x‖ ≤ d) : W x ≤ 1+2*d^2 := by
  have hx : |x.1| ≤ d := (norm_fst_le _).trans h
  have hy : |x.2| ≤ d := (norm_snd_le _).trans h
  have ha := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ha hb
  unfold W
  linarith only [ha,hb]

theorem translation (x y : Point) (hy : ‖y‖ ≤ d) : W (x-y) ≤ (2+4*d^2) * W x := by
  have hh : W (x-y) ≤ 2*W x + 2*W y - 3 := by
    simp only [W,Prod.fst_sub,Prod.snd_sub]
    linarith only [sq_nonneg (x.1+y.1),sq_nonneg (x.2+y.2)]
  linarith only [hh,W_le hy,le_mul_of_one_le_right (sq_nonneg d) (one_le x)]

def slope (x v : Point) := 2*x.1*v.1 + 2*x.2*v.2

theorem slope_bound {x v : Point} (hU : 0 ≤ U) (h : ‖v‖ ≤ U*(1+‖x‖)) :
    ‖slope x v‖ ≤ 8*U*W x := by
  have hx : |x.1| ≤ ‖x‖ := norm_fst_le x
  have hy : |x.2| ≤ ‖x‖ := norm_snd_le x
  have hv : |v.1| ≤ U*(1+‖x‖) := (norm_fst_le _).trans h
  have hw : |v.2| ≤ U*(1+‖x‖) := (norm_snd_le _).trans h
  unfold slope
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*‖x‖*(U*(1+‖x‖)) + 2*‖x‖*(U*(1+‖x‖)) := by gcongr
    _ = 4*U*(‖x‖+‖x‖^2) := by ring
    _ ≤ 4*U*(W x+W x) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_le x) (norm_sq x)) (by positivity)
    _ = _ := by ring

theorem W_deriv {X : ℝ → Point} {t : ℝ} {v : Point}
    (hX : HasDerivWithinAt X v (Icc 0 T) t) :
    HasDerivWithinAt (fun s => W (X s)) (slope (X t) v) (Icc 0 T) t := by
  have hx : HasDerivWithinAt (fun s => (X s).1) v.1 (Icc 0 T) t := hX.fst
  have hy : HasDerivWithinAt (fun s => (X s).2) v.2 (Icc 0 T) t := hX.snd
  simpa only [W,slope,Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.add_def] using!
    ((hx.fun_pow 2).const_add 1).add (hy.fun_pow 2)

/-- For (S5), the kernel on a fixed band is identical across the sequence.
No uniform control of its mass as d grows is required. -/
structure KernelBound (d M : ℝ) (g : Point → Point) : Prop where
  integrable : Integrable g
  support : ∀ y, d < ‖y‖ → g y = 0
  mass : (∫ y, ‖g y‖) ≤ M

theorem kernel {α κ : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (h1 : α < 1)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) (hd : 0 < d) :
    ∃ M, KernelBound d M (Kernel.velocity (Kernel.potential α κ ρ d⁻¹)) := by
  refine ⟨_,Kernel.velocity_integrable α κ hα h1 hρ hs (inv_pos.mpr hd),?_,le_rfl⟩
  intro y hy
  have h : 1 < d⁻¹ * ‖y‖ := by rw [lt_inv_mul_iff₀ hd,mul_one]; exact hy
  exact (Kernel.velocity_support α κ hs d⁻¹ y h).eq_of_nhds

namespace KernelBound
variable (hg : KernelBound d M g)
include hg

theorem nonneg : 0 ≤ M := (integral_nonneg fun _ => norm_nonneg _).trans hg.mass

theorem size (hw : BddJet 1 K w) (t : Time T) (x : Point) :
    ‖Kernel.convolve g (fun y => w (t,y)) x‖ ≤ M*K := by
  unfold Kernel.convolve
  have hl (y) : ‖w (t,x-y) • g y‖ ≤ ‖g y‖*K := by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hw.bound _) (norm_nonneg _)
  have hi := norm_integral_le_of_norm_le (hg.integrable.norm.mul_const K)
    (Eventually.of_forall hl)
  rw [integral_mul_const] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hg.mass ((norm_nonneg _).trans (hw.bound (t,x))))

theorem difference (hw : BddJet 1 K w) (hz : BddJet 1 K z) (t : Time T)
    (hD : 0 ≤ D) (he : ∀ x, ‖w (t,x) - z (t,x)‖ ≤ D*W x) (x : Point) :
    ‖Kernel.convolve g (fun y => w (t,y)) x - Kernel.convolve g (fun y => z (t,y)) x‖ ≤
      M * ((2+4*d^2)*D*W x) := by
  have hi : Integrable (fun y => w (t,x-y) • g y) := conv_integrable scalar hg.integrable hw.cont hw.bound (t,x)
  have hj : Integrable (fun y => z (t,x-y) • g y) := conv_integrable scalar hg.integrable hz.cont hz.bound (t,x)
  unfold Kernel.convolve
  rw [← integral_sub hi hj]
  have hp := pos x
  have hl (y) : ‖w (t,x-y) • g y - z (t,x-y) • g y‖ ≤ ‖g y‖*((2+4*d^2)*D*W x) := by
    rcases le_or_gt ‖y‖ d with h | h
    · rw [← sub_smul,norm_smul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (he _).trans ((mul_le_mul_of_nonneg_left (translation x y h) hD).trans_eq (by ring))
    · simp [hg.support y h]
  have hb := norm_integral_le_of_norm_le
    (hg.integrable.norm.mul_const ((2+4*d^2)*D*W x)) (Eventually.of_forall hl)
  rw [integral_mul_const] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hg.mass (by positivity))

end KernelBound

/-- Data and unknown on the closed physical early interval. V here
denotes the sum of the two exterior fields after cutting them off. -/
structure State (T : ℝ) where
  ν : ℝ → ℝ
  χ : ℝ → ℝ
  r : ℝ → ℝ
  V : Domain T → Point
  w : Domain T → ℝ

variable {a b : State T}

def speed (a : State T) (g : Point → Point) (t : Time T) (x : Point) :=
  a.ν t • Kernel.convolve g (fun y => a.w (t,y)) x + a.V (t,x) + drift a.χ a.r t x

structure Valid (K : ℝ) (g : Point → Point) (a : State T) : Prop where
  bounded : BddJet 1 K a.w
  exterior : BddJet 1 K a.V
  rates : ∀ t : Time T, |a.ν t| ≤ K ∧ |a.χ t| ≤ K ∧ |a.r t| ≤ K
  nu : ContinuousOn a.ν (Icc 0 T)
  shear : ContinuousOn a.r (Icc 0 T)
  stretch : ∃ l : ℝ → ℝ, (∀ t : Time T, 0 < l t) ∧
    ∀ t : Time T, HasDerivWithinAt l (-2*a.χ t*l t) (Icc 0 T) t
  equation : Original g a.ν a.χ a.r a.V a.w

structure Close (ε : ℝ) (a b : State T) : Prop where
  nu : ∀ t : Time T, |a.ν t - b.ν t| ≤ ε
  chi : ∀ t : Time T, |a.χ t - b.χ t| ≤ ε
  shear : ∀ t : Time T, |a.r t - b.r t| ≤ ε
  exterior : ∀ t : Time T, ∀ x, ‖a.V (t,x) - b.V (t,x)‖ ≤ ε*W x

def growth (M K : ℝ) := K*(M*K)+K+3*K

def rate (d M K : ℝ) := K*(K*M*(2+4*d^2)) + 8*growth M K

def cost (M K : ℝ) := K*(M*K+4)

theorem growth_nonneg (hM : 0 ≤ M) (hK : 0 ≤ K) : 0 ≤ growth M K := by
  unfold growth; positivity

theorem rate_nonneg (hM : 0 ≤ M) (hK : 0 ≤ K) : 0 ≤ rate d M K := by
  unfold rate growth; positivity

theorem cost_nonneg (hM : 0 ≤ M) (hK : 0 ≤ K) : 0 ≤ cost M K := by
  unfold cost; positivity

namespace Valid
variable (ha : Valid K g a)
include ha

theorem characteristic (hg : Integrable g) (t : Time T) (x : Point) :
    ∃ X : ℝ → Point, (∀ s : Time T,
      HasDerivWithinAt X (speed a g s (X s)) (Icc 0 T) s) ∧ X t = x := by
  have hn : Continuous (fun t : Time T => a.ν t) :=
    continuousOn_iff_continuous_domRestrict.mp ha.nu
  obtain ⟨_,hk⟩ := scaled_good hg hn
  have hv := velocity_bdd hk ha.bounded ha.exterior
  rw [scaled_velocity] at hv
  obtain ⟨l,hp,hd⟩ := ha.stretch
  have hl : ContinuousOn l (Icc 0 T) := fun s hs => (hd ⟨s,hs⟩).continuousWithinAt
  obtain ⟨X,hX,hx⟩ := EarlyCommutation.characteristics hv hp hd
    (EarlyCoordinates.shear_deriv hl ha.shear) t x
  refine ⟨X,?_,hx⟩
  intro s
  have hh := hX s s.property
  rw [read_at _ s,EarlyCommutation.full,add_comm] at hh
  exact hh

theorem growth_bound (hg : KernelBound d M g) (t : Time T) (x : Point) :
    ‖speed a g t x‖ ≤ growth M K * (1+‖x‖) := by
  obtain ⟨hν,hχ,hr⟩ := ha.rates t
  have hK := (abs_nonneg _).trans hν
  have hM := hg.nonneg
  unfold speed
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (show _ ≤ K*(M*K) from ?_) (ha.exterior.bound _)))
    (EarlyFinal.drift_bound hχ hr (x := x) le_rfl)).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hν (hg.size ha.bounded t x) (norm_nonneg _) hK
  · unfold growth
    linarith only [hK,show 0 ≤ (K*(M*K)+K)*‖x‖ by positivity]

theorem difference (hg : KernelBound d M g) (hb : Valid K g b)
    (he : Close ε a b) (t : Time T) (hD : 0 ≤ D)
    (hd : ∀ x, ‖a.w (t,x) - b.w (t,x)‖ ≤ D*W x) (x : Point) :
    ‖speed a g t x - speed b g t x‖ ≤ (K*M*(2+4*d^2)*D + ε*(M*K+4))*W x := by
  let X := Kernel.convolve g (fun y => a.w (t,y)) x
  let Y := Kernel.convolve g (fun y => b.w (t,y)) x
  have hK := (abs_nonneg _).trans (ha.rates t).1
  have hM := hg.nonneg
  have hε := (abs_nonneg _).trans (he.nu t)
  have heq : drift a.χ a.r t x - drift b.χ b.r t x = drift (a.χ-b.χ) (a.r-b.r) t x := by
    ext <;> simp [drift]
    ring
  have h₁ : ‖a.ν t • (X-Y)‖ ≤ K*(M*((2+4*d^2)*D*W x)) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (ha.rates t).1 (hg.difference ha.bounded hb.bounded t hD hd x)
      (norm_nonneg _) hK
  have h₂ : ‖(a.ν t - b.ν t) • Y‖ ≤ ε*(M*K)*W x := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (he.nu t) (hg.size hb.bounded t x) (norm_nonneg _) hε).trans
      (le_mul_of_one_le_right (by positivity) (one_le x))
  have h₃ := EarlyFinal.drift_bound (χ := a.χ-b.χ) (r := a.r-b.r) (t := t)
    (he.chi t) (he.shear t) (norm_le x)
  unfold speed
  rw [add_sub_add_comm,add_sub_add_comm,heq,
    show a.ν t • X - b.ν t • Y = a.ν t • (X-Y) + (a.ν t-b.ν t) • Y by
      rw [smul_sub,sub_smul]; abel]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (he.exterior t x))) h₃)).trans_eq
      (by ring)

end Valid

theorem divide_bound {f f' u u' : ℝ}
    (hu : 0 < u) (hf : ‖f‖ ≤ D*u) (hf' : ‖f'‖ ≤ A*u) (hu' : ‖u'‖ ≤ B*u) :
    ‖(f'*u - f*u') / u^2‖ ≤ A+D*B := by
  rw [norm_div,norm_pow,Real.norm_eq_abs u,abs_of_pos hu,div_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs u,abs_of_pos hu]
  exact (add_le_add (mul_le_mul_of_nonneg_right hf' hu.le)
    (mul_le_mul hf hu' (norm_nonneg _) ((norm_nonneg _).trans hf))).trans_eq (by ring)

def along (a b : State T) (X : ℝ → Point) (s : ℝ) :=
  read a.w s (X s) - read b.w s (X s)

/-- The derivative bound in the physical coordinates includes the
zeroth-order contribution of differentiating the spatial weight. -/
theorem along_bound (hg : KernelBound d M g) (ha : Valid K g a) (hb : Valid K g b)
    (he : Close ε a b) (t : Time T) (hD : 0 ≤ D)
    (hd : ∀ x, ‖a.w (t,x) - b.w (t,x)‖ ≤ D*W x) {X : ℝ → Point}
    (hX : HasDerivWithinAt X (speed b g t (X t)) (Icc 0 T) t) :
    ∃ v, HasDerivWithinAt (fun s => along a b X s / W (X s)) v (Icc 0 T) t ∧
      ‖v‖ ≤ rate d M K * D + ε * cost M K := by
  have hK := (abs_nonneg _).trans (ha.rates t).1
  have hf : HasDerivWithinAt (along a b X)
      (Dx a.w (t,X t) (speed b g t (X t) - speed a g t (X t))) (Icc 0 T) t := by
    have h₁ := EarlyChain.derivative ha.bounded t (ha.equation t (X t)) hX
    have h₂ := EarlyChain.derivative hb.bounded t (hb.equation t (X t)) hX
    rw [map_sub]
    simpa only [along,speed,Pi.sub_def,sub_eq_add_neg,add_neg_cancel,neg_zero,add_zero] using!
      h₁.sub h₂
  have h₁ : ‖along a b X t‖ ≤ D*W (X t) := by
    unfold along
    rw [read_at _ t, read_at _ t]
    exact hd _
  have h₂ : ‖Dx a.w (t,X t) (speed b g t (X t) - speed a g t (X t))‖ ≤
      (K*(K*M*(2+4*d^2)*D + ε*(M*K+4)))*W (X t) := by
    apply ((Dx a.w (t,X t)).le_opNorm _).trans
    rw [norm_sub_rev,mul_assoc K]
    exact mul_le_mul (ha.bounded.deriv.bound _) (ha.difference hg hb he t hD hd _)
      (norm_nonneg _) hK
  have h₃ := slope_bound (growth_nonneg hg.nonneg hK) (hb.growth_bound hg t (X t))
  refine ⟨_,hf.fun_div (W_deriv hX) (pos _).ne',?_⟩
  exact (divide_bound (pos _) h₁ h₂ h₃).trans_eq (by unfold rate cost; ring)

/-- Halving the bound only uses terminal data at the actual end of
the common interval. -/
theorem improve (hg : KernelBound d M g) (ha : Valid K g a) (hb : Valid K g b)
    (he : Close ε a b) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ht : ∀ x, ‖read a.w T x - read b.w T x‖ ≤ A*W x)
    (hd : ∀ p, ‖a.w p - b.w p‖ ≤ D * weight T (rate d M K) p.1 * W p.2)
    (t : Time T) (x : Point) :
    ‖a.w (t,x) - b.w (t,x)‖ ≤ (D/2+(A+T*(ε*cost M K))) * weight T (rate d M K) t * W x := by
  have hK := (abs_nonneg _).trans (ha.rates t).1
  have hε := (abs_nonneg _).trans (he.nu t)
  have hr := rate_nonneg (d := d) hg.nonneg hK
  obtain ⟨X,hX,rfl⟩ := hb.characteristic hg.integrable t x
  let F := fun s => along a b X s / W (X s)
  have hf : ‖F T‖ ≤ A := by
    rw [show F T = along a b X T / W (X T) from rfl,norm_div,Real.norm_eq_abs (W _),
      abs_of_pos (pos _),div_le_iff₀ (pos _)]
    exact ht _
  have hh := halve hD hA (mul_nonneg hε (cost_nonneg hg.nonneg hK)) hr hf
    (fun s hs => along_bound hg ha hb he ⟨s,hs⟩
      (mul_nonneg hD (zero_le_one.trans (weight_ge hr ⟨s,hs⟩)))
      (fun y => hd (⟨s,hs⟩,y)) (hX ⟨s,hs⟩)) t
  unfold F along at hh
  rwa [norm_div,Real.norm_eq_abs (W _),abs_of_pos (pos _),div_le_iff₀ (pos _),
    read_at _ t,read_at _ t] at hh


/-- Quantitative stability on any common interval of existence, with
different drifts, speed coefficients and exterior velocities. -/
theorem stability (hg : KernelBound d M g) (ha : Valid K g a) (hb : Valid K g b)
    (he : Close ε a b) (hA : 0 ≤ A)
    (ht : ∀ x, ‖read a.w T x - read b.w T x‖ ≤ A*W x)
    (t : Time T) (x : Point) :
    ‖a.w (t,x) - b.w (t,x)‖ ≤ 2*(A+T*(ε*cost M K))*weight T (rate d M K) t*W x := by
  have hK := (abs_nonneg _).trans (ha.rates t).1
  have hε := (abs_nonneg _).trans (he.nu t)
  have hr := rate_nonneg (d := d) hg.nonneg hK
  have hT := t.property.1.trans t.property.2
  let C := 2*(A+T*(ε*cost M K))
  have hC : 0 ≤ C := by have := cost_nonneg hg.nonneg hK; unfold C; positivity
  let D (n : ℕ) := C+(1/2:ℝ)^n*(K+K)
  have hD (n) : 0 ≤ D n := by unfold D; positivity
  have h (n : ℕ) : ∀ p, ‖a.w p - b.w p‖ ≤ D n * weight T (rate d M K) p.1 * W p.2 := by
    induction n with
    | zero =>
      intro p
      have hw := weight_ge hr p.1
      refine (norm_sub_le _ _).trans ((add_le_add (ha.bounded.bound p) (hb.bounded.bound p)).trans ?_)
      apply le_trans _ (le_mul_of_one_le_right
        (mul_nonneg (hD 0) (zero_le_one.trans hw)) (one_le _))
      apply le_trans _ (le_mul_of_one_le_right (hD 0) hw)
      simpa only [D,pow_zero,one_mul] using (show K+K ≤ C+(K+K) from le_add_of_nonneg_left hC)
    | succ n ih =>
      rintro ⟨s,y⟩
      have hh := improve hg ha hb he hA (hD n) ht ih s y
      rwa [show D n/2+(A+T*(ε*cost M K)) = D (n+1) by unfold D C; rw [pow_succ]; ring] at hh
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := (((hlim.mul_const (K+K)).const_add C).mul_const (weight T (rate d M K) t)).mul_const (W x)
  rw [zero_mul,add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun n => h n (t,x))

section Moving

variable {S : ℝ}

def incl (h : S ≤ T) (t : Time S) : Time T := ⟨t, t.property.1, t.property.2.trans h⟩

def State.restrict (a : State T) (h : S ≤ T) : State S :=
  ⟨a.ν,a.χ,a.r,fun p => a.V (incl h p.1,p.2),fun p => a.w (incl h p.1,p.2)⟩

theorem read_restrict (a : State T) (h : S ≤ T) {s} (hs : s ∈ Icc (0:ℝ) S) (x) :
    read (a.restrict h).w s x = read a.w s x := by
  rw [read_at _ ⟨s,hs⟩]
  exact (read_at a.w (incl h ⟨s,hs⟩) x).symm

theorem Valid.restrict (ha : Valid K g a) (h : S ≤ T) : Valid K g (a.restrict h) := by
  have hc : Continuous (incl h) := by unfold incl; fun_prop
  have hs : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc le_rfl h
  refine ⟨EarlyContinuation.reparam hc ha.bounded,EarlyContinuation.reparam hc ha.exterior,
    fun t => ha.rates (incl h t),ha.nu.mono hs,ha.shear.mono hs,?_,?_⟩
  · obtain ⟨l,hp,hd⟩ := ha.stretch
    exact ⟨l,fun t => hp (incl h t),fun t => (hd (incl h t)).mono hs⟩
  · intro t x
    exact ((ha.equation (incl h t) x).mono hs).congr_of_mem
      (fun _ hu => read_restrict a h hu x) t.property

/-- Each solution has a uniform weighted time modulus up to its own
joining time. The drift growth costs only one spatial power. -/
theorem Valid.time_bound (ha : Valid K g a) (hg : KernelBound d M g)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : Point) :
    ‖read a.w s x - read a.w t x‖ ≤ 2*K*growth M K*‖s-t‖*W x := by
  have hK := (abs_nonneg _).trans (ha.rates ⟨s,hs⟩).1
  have hU := growth_nonneg hg.nonneg hK
  let F (r : ℝ) := read a.w r x
  have hd (r : ℝ) (hr : r ∈ Icc 0 T) :
      ∃ v, HasDerivWithinAt F v (Icc 0 T) r ∧ ‖v‖ ≤ K*(growth M K*(W x + W x)) := by
    let u : Time T := ⟨r,hr⟩
    refine ⟨_,ha.equation u x,?_⟩
    rw [norm_neg]
    apply ((Dx a.w (u,x)).le_opNorm _).trans
    exact mul_le_mul (ha.bounded.deriv.bound _)
      ((ha.growth_bound hg u x).trans
        (mul_le_mul_of_nonneg_left (add_le_add (one_le x) (norm_le x)) hU))
      (norm_nonneg _) hK
  choose! v hv hb using hd
  exact ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hv hb ht hs).trans_eq (by ring)

variable {c : State S}

/-- The coefficient errors are measured on the physical overlap. -/
def OnOverlap (ε : ℝ) (a : State T) (c : State S) : Prop :=
  Close ε (a.restrict (min_le_left T S)) (c.restrict (min_le_right T S))

theorem join_error (hg : KernelBound d M g) (ha : Valid K g a) (hc : Valid K g c)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (ht : ∀ x, ‖read a.w T x - read c.w S x‖ ≤ A*W x)
    (x : Point) :
    ‖read a.w (min T S) x - read c.w (min T S) x‖ ≤
      (A+2*K*growth M K*‖T-S‖)*W x := by
  rw [add_mul]
  rcases le_total T S with h | h
  · rw [min_eq_left h]
    have hh := hc.time_bound hg (right_mem_Icc.mpr hS) ⟨hT,h⟩ x
    rw [norm_sub_rev S T] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ (read c.w S x) _).trans (add_le_add (ht x) hh)
  · rw [min_eq_right h,add_comm]
    have hh := ha.time_bound hg ⟨hS,h⟩ (right_mem_Icc.mpr hT) x
    rw [norm_sub_rev S T] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ (read a.w T x) _).trans (add_le_add hh (ht x))

/-- The constant is uniform as S varies across T. Neither solution
is used at a time later than its own join. -/
theorem overlap (hg : KernelBound d M g) (ha : Valid K g a) (hc : Valid K g c)
    (he : OnOverlap ε a c) (hA : 0 ≤ A)
    (ht : ∀ x, ‖read a.w T x - read c.w S x‖ ≤ A*W x)
    {t : ℝ} (ht' : t ∈ Icc 0 (min T S)) (x : Point) :
    ‖read a.w t x - read c.w t x‖ ≤
      2*(A+2*K*growth M K*‖T-S‖+T*(ε*cost M K))*weight T (rate d M K) 0*W x := by
  let u : Time (min T S) := ⟨t,ht'⟩
  have hm := ht'.1.trans ht'.2
  have hT := hm.trans (min_le_left _ _)
  have hS := hm.trans (min_le_right _ _)
  have hK := (abs_nonneg _).trans (ha.rates (incl (min_le_left _ _) u)).1
  have hU := growth_nonneg hg.nonneg hK
  have hr := rate_nonneg (d := d) hg.nonneg hK
  have hε := (abs_nonneg _).trans ((show Close ε _ _ from he).nu u)
  have hp := cost_nonneg hg.nonneg hK
  have hf (y) : ‖read (a.restrict (min_le_left T S)).w (min T S) y -
      read (c.restrict (min_le_right T S)).w (min T S) y‖ ≤
      (A+2*K*growth M K*‖T-S‖)*W y := by
    rw [read_restrict _ _ (right_mem_Icc.mpr hm),read_restrict _ _ (right_mem_Icc.mpr hm)]
    exact join_error hg ha hc hT hS ht y
  have hs := stability hg (ha.restrict (min_le_left _ _)) (hc.restrict (min_le_right _ _))
    he (by positivity : 0 ≤ A+2*K*growth M K*‖T-S‖) hf u x
  rw [← read_restrict a (min_le_left T S) ht',← read_restrict c (min_le_right T S) ht',
    read_at _ u,read_at _ u]
  refine hs.trans ?_
  have hx := pos x
  have hj : weight (min T S) (rate d M K) u ≤ weight T (rate d M K) 0 := by
    unfold weight
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (min_le_left _ _) ht'.1) (by positivity)
  have hw := zero_le_one.trans (weight_ge hr u)
  gcongr
  exact min_le_left _ _

end Moving

theorem valid_of_solution {m : ℕ} {l c C B : ℝ} {η f : Point → ℝ}
    (hl : 0 ≤ l) (hc : 0 < c) (hm : 2 ≤ m)
    (hf : EarlyFinal.Frame l C T ν χ r lam)
    (hw : EarlyFinal.Solution m l c g ν χ r η V V' z f w)
    (hz : BddJet m B z)
    (hv : BddJet m (StripTimes.epsilon l) (EarlyFinal.cut η V + EarlyFinal.cut η V'))
    (hK : 4+B ≤ K) (h : ∀ t : Time T, |ν t| ≤ K ∧ |χ t| ≤ K ∧ |r t| ≤ K) :
    Valid K g ⟨ν,χ,r,EarlyFinal.cut η V+EarlyFinal.cut η V',w⟩ := by
  have hB := (norm_nonneg _).trans (hz.bound (⟨0,left_mem_Icc.mpr hf.time⟩,0))
  have hε : StripTimes.epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.rpow_nonneg hl _) _))
  refine ⟨EarlyBounds.jet_mono (EarlySmooth.restrict_order (by omega) (hw.two hm hz)) ?_,
    EarlyBounds.jet_mono (EarlySmooth.restrict_order (by omega) hv) ?_,h,
    hf.nu,hf.shear,⟨lam,hf.stretch,hf.derivative⟩,hw.equation⟩
  · linarith only [hK,EarlyFinal.target_le_one hl hc]
  · linarith only [hK,hB,hε]

section Convergence
variable {s : ℕ → ℝ} {c : ∀ n, State (s n)}

/-- The convergence in Step 1 is needed only on spatial balls. -/
def Coefficients (a : State T) (c : ∀ n, State (s n)) : Prop :=
  ∀ R : ℝ, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (min T (s n)),
    |a.ν t - (c n).ν t| ≤ δ ∧ |a.χ t - (c n).χ t| ≤ δ ∧ |a.r t - (c n).r t| ≤ δ ∧
    ∀ x : Point, ‖x‖ ≤ R → ‖read a.V t x - read (c n).V t x‖ ≤ δ

def Join (a : State T) (c : ∀ n, State (s n)) : Prop :=
  ∀ R : ℝ, ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ x : Point, ‖x‖ ≤ R →
    ‖read a.w T x - read (c n).w (s n) x‖ ≤ δ

theorem weighted {E : Type} [NormedAddCommGroup E] {u v : Point → E}
    (hu : ∀ x, ‖u x‖ ≤ K) (hv : ∀ x, ‖v x‖ ≤ K)
    (he : 0 < ε) (h : ∀ x : Point, ‖x‖ ≤ (K+K)/ε → ‖u x - v x‖ ≤ ε) (x : Point) :
    ‖u x - v x‖ ≤ ε * W x := by
  rcases le_or_gt ‖x‖ ((K+K)/ε) with hx | hx
  · exact (h x hx).trans (le_mul_of_one_le_right he.le (one_le x))
  refine (norm_sub_le _ _).trans ((add_le_add (hu x) (hv x)).trans ?_)
  rw [mul_comm]
  exact ((div_lt_iff₀ he).mp hx).le.trans (mul_le_mul_of_nonneg_right (norm_le x) he.le)

theorem coefficients_weighted (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (h : Coefficients a c) (he : 0 < ε) : ∀ᶠ n in atTop, OnOverlap ε a (c n) := by
  filter_upwards [h ((K+K)/ε) ε he] with n hn
  let u := min_le_left T (s n)
  let v := min_le_right T (s n)
  refine ⟨fun t => (hn t t.property).1,fun t => (hn t t.property).2.1,
    fun t => (hn t t.property).2.2.1,?_⟩
  intro t x
  apply weighted (u := fun y => a.V (incl u t,y)) (v := fun y => (c n).V (incl v t,y))
    (fun _ => ha.exterior.bound _) (fun _ => (hc n).exterior.bound _) he _ x
  intro y hy
  rw [← read_at a.V (incl u t) y,← read_at (c n).V (incl v t) y]
  exact (hn t t.property).2.2.2 y hy

theorem join_weighted (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : 0 ≤ T) (hs : ∀ n, 0 ≤ s n) (h : Join a c) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖read a.w T x - read (c n).w (s n) x‖ ≤ ε*W x := by
  filter_upwards [h ((K+K)/ε) ε he] with n hn
  apply weighted _ _ he hn
  · intro y
    rw [read_at _ ⟨T,right_mem_Icc.mpr hT⟩]
    exact ha.bounded.bound _
  · intro y
    rw [read_at _ ⟨s n,right_mem_Icc.mpr (hs n)⟩]
    exact (hc n).bounded.bound _

/-- Uniform convergence on every spatial ball throughout the entire
early overlap. The physical joining times can approach in either order. -/
theorem uniform_early (hg : KernelBound d M g) (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : 0 ≤ T) (hs : ∀ n, 0 ≤ s n) (hs' : Tendsto s atTop (𝓝 T))
    (hco : Coefficients a c) (hj : Join a c) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (min T (s n)), ∀ x : Point, ‖x‖ ≤ R →
      ‖read a.w t x - read (c n).w t x‖ < ε := by
  have hK := (abs_nonneg _).trans (ha.rates ⟨T,right_mem_Icc.mpr hT⟩).1
  have hU := growth_nonneg hg.nonneg hK
  have hC := cost_nonneg hg.nonneg hK
  let L := weight T (rate d M K) 0
  have hl : 0 < L := Real.exp_pos _
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε
    (2*(1+2*K*growth M K+T*cost M K)*L*(1+2*R^2))
  filter_upwards [coefficients_weighted ha hc hco hδ,join_weighted ha hc hT hs hj hδ,
    Metric.tendsto_nhds.mp hs' δ hδ] with n hn hterm hdist t ht x hx
  rw [dist_comm,dist_eq_norm] at hdist
  refine (overlap hg ha (hc n) hn hδ.le hterm ht x).trans_lt ?_
  calc
    _ ≤ 2*(δ+2*K*growth M K*δ+T*(δ*cost M K))*L*(1+2*R^2) := by
      have := pos x
      change 2*(_+_+_)*L*W x ≤ _
      gcongr
      · exact W_le hx
    _ = 2*(1+2*K*growth M K+T*cost M K)*L*(1+2*R^2)*δ := by ring
    _ < ε := hsmall

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {p : P → Point} {f : ℝ → C(P,ℝ)} {F : ℕ → ℝ → C(P,ℝ)}

/-- On a compact parameter space, the same physical growth estimate
gives the uniform Lipschitz constant required by MovingJoin. -/
theorem profile_lipschitz (hg : KernelBound d M g) (ha : Valid K g a)
    (he : ∀ t ∈ Icc 0 T, ∀ y, f t y = read a.w t (p y))
    {R : ℝ} (hp : ∀ y, ‖p y‖ ≤ R) {C : NNReal}
    (hC : 2*K*growth M K*(1+2*R^2) ≤ (C:ℝ)) :
    LipschitzOnWith C f (Icc 0 T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  refine (ContinuousMap.dist_le (mul_nonneg C.coe_nonneg dist_nonneg)).mpr ?_
  intro y
  have hK := (abs_nonneg _).trans (ha.rates ⟨t,ht⟩).1
  have hU := growth_nonneg hg.nonneg hK
  rw [he t ht,he u hu,dist_eq_norm,dist_eq_norm]
  refine (ha.time_bound hg ht hu (p y)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (W_le (hp y)) (by positivity)).trans hC) (norm_nonneg _)

/-- Step 5 in exactly the compact-profile topology used to glue
the early and late portions of the strip. -/
theorem uniform_full {L R : ℝ} {C : NNReal}
    (hg : KernelBound d M g) (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : T ∈ Icc 0 L) (hs : ∀ n, s n ∈ Icc 0 L) (hs' : Tendsto s atTop (𝓝 T))
    (hco : Coefficients a c) (hj : Join a c)
    (he : ∀ t ∈ Icc 0 T, ∀ y, f t y = read a.w t (p y))
    (hE : ∀ n, ∀ t ∈ Icc 0 (s n), ∀ y, F n t y = read (c n).w t (p y))
    (hp : ∀ y, ‖p y‖ ≤ R)
    (hC : 2*K*growth M K*(1+2*R^2) ≤ (C:ℝ))
    (hr : ∀ n, LipschitzOnWith C (F n) (Icc (s n) L))
    (hf : LipschitzOnWith C f (Icc T L))
    (ho : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc (max (s n) T) L, dist (f t) (F n t) < ε) :
    TendstoUniformlyOn F f atTop (Icc 0 L) := by
  refine MovingJoin.uniform_from_overlap hT hs' hs
    (fun n => profile_lipschitz hg (hc n) (hE n) hp hC) hr hf ?_ ho
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_early hg ha hc hT.1 (fun n => (hs n).1) hs' hco hj R hε,
    hs'.eventually (lt_mem_nhds ht.2)] with n hn hnt
  rw [dist_comm]
  refine (ContinuousMap.dist_lt_iff hε).mpr ?_
  intro y
  rw [he t ⟨ht.1,ht.2.le⟩,hE n t ⟨ht.1,hnt.le⟩,dist_eq_norm]
  exact hn t ⟨ht.1,le_min ht.2.le hnt.le⟩ (p y) (hp y)

/-- The value at the start converges locally uniformly, which suffices
to pass to the limit after the fixed-scale truncation and mollification. -/
theorem initial (hg : KernelBound d M g) (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : 0 ≤ T) (hs : ∀ n, 0 ≤ s n) (hs' : Tendsto s atTop (𝓝 T))
    (hco : Coefficients a c) (hj : Join a c) :
    TendstoLocallyUniformly (fun n => read (c n).w 0) (read a.w 0) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro S hS
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (continuous_id (X := Point)).continuousOn
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [uniform_early hg ha hc hT hs hs' hco hj R hε] with n hn x hx
  rw [dist_eq_norm]
  exact hn 0 (left_mem_Icc.mpr (le_min hT (hs n))) x (hR x hx)

theorem mollified {R e u : ℝ} (hg : KernelBound d M g)
    (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : 0 ≤ T) (hs : ∀ n, 0 ≤ s n) (hs' : Tendsto s atTop (𝓝 T))
    (hco : Coefficients a c) (hj : Join a c)
    (hf : StripMollify.Slice (read a.w 0)) (hF : ∀ n, StripMollify.Slice (read (c n).w 0))
    (hR : 1 ≤ R) (hu : 0 < u) (he : 0 < e) (k : ℕ) :
    TendstoUniformly
      (fun n => iteratedFDeriv ℝ k (StripMollify.initial R e u (read (c n).w 0)))
      (iteratedFDeriv ℝ k (StripMollify.initial R e u (read a.w 0))) atTop :=
  StripMollify.initial_continuous_dependence hf hF hR hu he
    (initial hg ha hc hT hs hs' hco hj) k

end Convergence

section Profiles

open Metric
variable {L R : ℝ} {s : ℕ → ℝ} {c : ∀ n, State (s n)}
    {f : ℝ → Point → ℝ} {F : ℕ → ℝ → Point → ℝ}

/-- Values outside the physical interval never enter the estimates. -/
structure Stitched (a : State T) (L : ℝ) (f : ℝ → Point → ℝ) : Prop where
  join : T ∈ Icc 0 L
  early : ∀ t ∈ Icc 0 T, ∀ x, f t x = read a.w t x
  cont : ∀ t ∈ Icc 0 L, Continuous (f t)

abbrev Ball (R : ℝ) := closedBall (0:Point) R

def view (R : ℝ) (h : Stitched a L f) (t : ℝ) : C(Ball R,ℝ) :=
  if ht : t ∈ Icc 0 L then ⟨fun x => f t x, (h.cont t ht).comp continuous_subtypeVal⟩ else 0

theorem view_at (h : Stitched a L f) {t : ℝ} (ht : t ∈ Icc 0 L) (x : Ball R) :
    view R h t x = f t x := by simp [view,ht]

theorem view_early (h : Stitched a L f) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Ball R) :
    view R h t x = read a.w t x :=
  (view_at h ⟨ht.1,ht.2.trans h.join.2⟩ x).trans (h.early t ht x)

/-- Only late overlap convergence and uniform late time estimates
on each spatial ball. The moving joining values are not inputs. -/
structure Late (h : Stitched a L f) (H : ∀ n, Stitched (c n) L (F n)) : Prop where
  time : ∀ R : ℝ, ∃ C : NNReal, LipschitzOnWith C (view R h) (Icc T L) ∧
    ∀ n, LipschitzOnWith C (view R (H n)) (Icc (s n) L)
  overlap : ∀ R : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (max (s n) T) L,
    ∀ x : Point, ‖x‖ ≤ R → dist (f t x) (F n t x) < ε

variable {h : Stitched a L f} {H : ∀ n, Stitched (c n) L (F n)}

theorem Late.profiles (hl : Late h H) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (max (s n) T) L, dist (view R h t) (view R (H n) t) < ε := by
  filter_upwards [hl.overlap R ε hε] with n hn t ht
  have ht' : t ∈ Icc 0 L := ⟨h.join.1.trans ((le_max_right _ _).trans ht.1),ht.2⟩
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro x
  rw [view_at _ ht',view_at _ ht']
  exact hn t ht x (mem_closedBall_zero_iff.mp x.property)

theorem Late.join (hl : Late h H) (hs : Tendsto s atTop (𝓝 T)) : Join a c := by
  intro R δ hδ
  obtain ⟨C,hf,hF⟩ := hl.time R
  have hj := MovingJoin.join_from_overlap h.join hs (fun n => (H n).join)
    hf hF (fun _ he => hl.profiles R he)
  filter_upwards [Metric.tendsto_nhds.mp hj δ hδ] with n hn x hx
  let y : Ball R := ⟨x,mem_closedBall_zero_iff.mpr hx⟩
  have hb := (ContinuousMap.dist_lt_iff hδ).mp hn y
  rw [dist_comm,dist_eq_norm,view_early h (right_mem_Icc.mpr h.join.1),
    view_early (H n) (right_mem_Icc.mpr (H n).join.1)] at hb
  exact hb.le

/-- Step 5, including the two moving short intervals. Each ball is
handled separately, with a common Lipschitz constant chosen only
after the ball is fixed. -/
theorem Late.full (hl : Late h H) (hg : KernelBound d M g)
    (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hs : Tendsto s atTop (𝓝 T)) (hco : Coefficients a c) (R : ℝ) :
    TendstoUniformlyOn (fun n => view R (H n)) (view R h) atTop (Icc 0 L) := by
  obtain ⟨C,h₁,h₂⟩ := hl.time R
  let A := 2*K*growth M K*(1+2*R^2)
  let D := max C A.toNNReal
  have hD : A ≤ (D:ℝ) :=
    (Real.le_coe_toNNReal A).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  exact uniform_full (p := fun x : Ball R => x.val) hg ha hc h.join (fun n => (H n).join)
    hs hco (hl.join hs) (fun _ ht => view_early h ht)
    (fun n _ ht => view_early (H n) ht)
    (fun x => mem_closedBall_zero_iff.mp x.property) hD
    (fun n => (h₂ n).weaken (le_max_left _ _)) (h₁.weaken (le_max_left _ _))
    (fun _ he => hl.profiles R he)

theorem Late.ball (hl : Late h H) (hg : KernelBound d M g)
    (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hs : Tendsto s atTop (𝓝 T)) (hco : Coefficients a c) (R : ℝ) :
    TendstoUniformlyOn (fun n => (F n).uncurry) f.uncurry atTop (Icc 0 L ×ˢ Ball R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hl.full hg ha hc hs hco R) ε hε] with n hn
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  have hh := (ContinuousMap.dist_lt_iff hε).mp (hn t ht) ⟨x,hx⟩
  rw [view_at h ht,view_at (H n) ht] at hh
  exact hh

/-- The scalar plateau used for the actual S4/S5 convolution. -/
def Plateau (L : ℝ) (u : ℝ → Point → ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, ∀ x, u t x ∈ Icc (0:ℝ) 1 ∧ (|x.2| ≤ 17/20 → u t x = 1)

def gradient (ρ : ℝ → ℝ) (α d L : ℝ) (f : ℝ → Point → ℝ) (t : Time L) :=
  fderiv ℝ (LevelVelocity.Kd ρ α d (f t)) 0

/-- Uniform convergence of the actual matrix on the physical interval
with the same heat-kernel normalization and scale as the early PDE. -/
theorem Late.gradient (hl : Late h H) {α : ℝ} {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 2 ρ) (hr : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hα : 0 < α) (h₁ : α < 1) (hd : 0 < d)
    (ha : Valid K (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)) a)
    (hc : ∀ n, Valid K (Kernel.velocity
      (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)) (c n))
    (hs : Tendsto s atTop (𝓝 T)) (hco : Coefficients a c)
    (hf : Plateau L f) (hF : ∀ n, Plateau L (F n)) :
    TendstoUniformly (fun n => gradient ρ α d L (F n)) (gradient ρ α d L f) atTop := by
  obtain ⟨_,hg⟩ := kernel (κ := HeatKernel.coefficient α) hα h₁ hρ
    (fun x hx => hr x hx.le) hd
  have hu := hl.ball hg ha hc hs hco (d+1)
  obtain ⟨_,_,hk⟩ := MatrixContinuity.potential_cutoff hρ hr (HeatKernel.coefficient α) α
  unfold Gsqg.EarlyStability.gradient
  simp only [LevelVelocity.Kd_matrix]
  refine MatrixContinuity.tendstoUniformly_velocity_gradient
    (W := fun t : Time L => f t) (V := fun n (t : Time L) => F n t)
    (hk d hd) h₁ (fun t => h.cont _ t.property) (fun n t => (H n).cont _ t.property)
    (fun t x => (hf t t.property x).1) (fun n t x => (hF n t t.property x).1)
    (fun n t x hx => ⟨(hf t t.property x).2 hx,(hF n t t.property x).2 hx⟩) ?_
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  rintro ⟨t,x⟩ ⟨_,hx⟩
  exact hn (t,x) ⟨t.property,hx.1⟩

end Profiles

end Gsqg.EarlyStability
