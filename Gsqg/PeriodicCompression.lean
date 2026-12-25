module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Exact first variation on the resonant plane

The left and right modes need not agree. Keeping both modes avoids
a continuity argument for the spectral projection. The constants β and γ
are the two actual shear matrix elements on the low plane.
-/

noncomputable section
open MeasureTheory Set
open Real (sin cos)
open NormedSpace

namespace Gsqg.PeriodicCompression

variable {ω T : ℝ}

theorem orthogonality (hw : 0 < ω) (hT : ω*T = Real.pi) (a b c : ℝ) :
    (∫ t in (0:ℝ)..T, cos (2*ω*t) *
      (a+b*cos (2*ω*t)+c*sin (2*ω*t))) = b*T/2 := by
  let f (t : ℝ) := (2*a*sin (2*ω*t) + b*sin (2*ω*t)*cos (2*ω*t) +
    c*sin (2*ω*t)*sin (2*ω*t))/(4*ω) + b*t/2
  have hd (t : ℝ) : HasDerivAt f
      (cos (2*ω*t)*(a+b*cos (2*ω*t)+c*sin (2*ω*t))) t := by
    have h := (hasDerivAt_id' t).const_mul (2*ω)
    have he := ((((h.sin.const_mul (2*a)).add ((h.sin.const_mul b).mul h.cos)).add
      ((h.sin.const_mul c).mul h.sin)).div_const (4*ω)).add
        (((hasDerivAt_id' t).const_mul b).div_const 2)
    apply he.congr_deriv
    field_simp
    ring_nf
    rw [Real.sin_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => cos (2*ω*t) *
      (a+b*cos (2*ω*t)+c*sin (2*ω*t)))).intervalIntegrable _ _)]
  simp [f,mul_assoc,hT]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem invariant {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (-(ω • g t)) t)
    (hg : ∀ t, HasDerivAt g (ω • f t) t) (t : ℝ) :
    cos (ω*t) • f t + sin (ω*t) • g t = f 0 := by
  let F (s : ℝ) := cos (ω*s) • f s + sin (ω*s) • g s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have hs := (hasDerivAt_id' s).const_mul ω
    apply ((hs.cos.smul (hf s)).add (hs.sin.smul (hg s))).congr_deriv
    module
  have hx := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  simpa [F] using hx

private theorem rotation {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (-(ω • g t)) t)
    (hg : ∀ t, HasDerivAt g (ω • f t) t) (t : ℝ) :
    f t = cos (ω*t) • f 0 - sin (ω*t) • g 0 ∧
    g t = sin (ω*t) • f 0 + cos (ω*t) • g 0 := by
  have ht := invariant hf hg t
  have ht' := invariant (ω := ω) (f := g) (g := fun s => -f s)
    (fun s => by simpa using hg s) (fun s => by have hs := (hf s).neg; rw [neg_neg] at hs; exact hs) t
  rw [← ht, ← ht']
  constructor
  · calc
      f t = (sin (ω*t)^2 + cos (ω*t)^2) • f t := by rw [Real.sin_sq_add_cos_sq,one_smul]
      _ = _ := by module
  · calc
      g t = (sin (ω*t)^2 + cos (ω*t)^2) • g t := by rw [Real.sin_sq_add_cos_sq,one_smul]
      _ = _ := by module

variable [CompleteSpace E] {A B : E →L[ℝ] E} {u v : E} {p q : E →L[ℝ] ℝ}

structure Pairing (A : E →L[ℝ] E) (ω : ℝ) (u v : E) (p q : E →L[ℝ] ℝ) : Prop where
  ru : A u = ω • v
  rv : A v = -(ω • u)
  lp : ∀ z, p (A z) = -(ω * q z)
  lq : ∀ z, q (A z) = ω * p z

theorem Pairing.right (h : Pairing A ω u v p q) (t : ℝ) :
    exp (t • A) u = cos (ω*t) • u + sin (ω*t) • v ∧
    exp (t • A) v = cos (ω*t) • v - sin (ω*t) • u := by
  have hd (s : ℝ) (x : E) :
      HasDerivAt (fun r : ℝ => exp (r • A) x) (exp (s • A) (A x)) s := by
    have hx := (hasDerivAt_exp_smul_const A s).clm_apply (hasDerivAt_const s x)
    rw [map_zero,add_zero] at hx
    exact hx
  have hf (s : ℝ) := hd s v
  have hg (s : ℝ) := hd s u
  simp only [h.rv,h.ru,map_neg,map_smul] at hf hg
  have he := rotation hf hg t
  simpa [add_comm] using he.symm

theorem Pairing.left (h : Pairing A ω u v p q) (t : ℝ) (z : E) :
    p (exp (t • A) z) = cos (ω*t) * p z - sin (ω*t) * q z ∧
    q (exp (t • A) z) = sin (ω*t) * p z + cos (ω*t) * q z := by
  have hd (s : ℝ) (L : E →L[ℝ] ℝ) :
      HasDerivAt (fun r : ℝ => L (exp (r • A) z)) (L (A (exp (s • A) z))) s := by
    have hz := (hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s z)
    rw [map_zero,add_zero] at hz
    exact L.hasFDerivAt.comp_hasDerivAt s hz
  have hf (s : ℝ) := hd s p
  have hg (s : ℝ) := hd s q
  simp only [h.lp,h.lq] at hf hg
  simpa using rotation (ω := ω) (f := fun r => p (exp (r • A) z))
    (g := fun r => q (exp (r • A) z)) hf hg t

def variation (A B : E →L[ℝ] E) (ω T : ℝ) : E →L[ℝ] E :=
  ∫ t in (0:ℝ)..T, cos (2*ω*t) • (exp ((T-t) • A) * B * exp (t • A))

private theorem entry (hw : 0 < ω) (hT : ω*T = Real.pi) (a b c : ℝ)
    (h : ∀ t : ℝ, p (exp ((T-t) • A) (B (exp (t • A) u))) =
      a+b*cos (2*ω*t)+c*sin (2*ω*t)) :
    p (variation A B ω T u) = b*T/2 := by
  let f (t : ℝ) := cos (2*ω*t) • (exp ((T-t) • A) * B * exp (t • A))
  have he := (differentiable_exp_smul_const ℝ A).continuous
  have hf : Continuous f := by
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
      (((he.comp (continuous_const.sub continuous_id)).mul continuous_const).mul he)
  rw [variation,ContinuousLinearMap.intervalIntegral_apply (hf.intervalIntegrable _ _),
    ← p.intervalIntegral_comp_comm ((hf.clm_apply continuous_const).intervalIntegrable _ _),
    ← orthogonality hw hT a b c]
  apply intervalIntegral.integral_congr
  intro t _
  change p (cos (2*ω*t) • (exp ((T-t) • A) (B (exp (t • A) u)))) = _
  rw [map_smul,h,smul_eq_mul]

theorem Pairing.compress (h : Pairing A ω u v p q)
    (hw : 0 < ω) (hT : ω*T = Real.pi) {β γ : ℝ}
    (hu : p (B u) = 0) (hv : q (B v) = 0)
    (hb : p (B v) = -β) (hg : q (B u) = γ) :
    p (variation A B ω T u) = 0 ∧ q (variation A B ω T v) = 0 ∧
    p (variation A B ω T v) = -((γ-β)*T/4) ∧ q (variation A B ω T u) = -((γ-β)*T/4) := by
  have ht (t : ℝ) : ω*(T-t) = Real.pi-ω*t := by rw [mul_sub,hT]
  refine ⟨?_,?_,?_,?_⟩
  · refine (entry hw hT 0 0 ((β-γ)/2) ?_).trans (by ring)
    intro t
    rw [(h.left _ _).1,(h.right t).1,ht,Real.cos_pi_sub,Real.sin_pi_sub,
      mul_assoc 2 ω,Real.sin_two_mul]
    simp only [map_add,map_smul,smul_eq_mul,hu,hv,hb,hg]
    ring
  · refine (entry hw hT 0 0 ((γ-β)/2) ?_).trans (by ring)
    intro t
    rw [(h.left _ _).2,(h.right t).2,ht,Real.cos_pi_sub,Real.sin_pi_sub,
      mul_assoc 2 ω,Real.sin_two_mul]
    simp only [map_sub,map_smul,smul_eq_mul,hu,hv,hb,hg]
    ring
  · refine (entry hw hT ((β+γ)/2) ((β-γ)/2) 0 ?_).trans (by ring)
    intro t
    rw [(h.left _ _).1,(h.right t).2,ht,Real.cos_pi_sub,Real.sin_pi_sub,
      mul_assoc 2 ω,Real.cos_two_mul]
    simp only [map_sub,map_smul,smul_eq_mul,hu,hv,hb,hg]
    linear_combination γ * Real.sin_sq_add_cos_sq (ω*t)
  · refine (entry hw hT (-(β+γ)/2) ((β-γ)/2) 0 ?_).trans (by ring)
    intro t
    rw [(h.left _ _).2,(h.right t).1,ht,Real.cos_pi_sub,Real.sin_pi_sub,
      mul_assoc 2 ω,Real.cos_two_mul]
    simp only [map_add,map_smul,smul_eq_mul,hu,hv,hb,hg]
    linear_combination -β * Real.sin_sq_add_cos_sq (ω*t)

end Gsqg.PeriodicCompression
