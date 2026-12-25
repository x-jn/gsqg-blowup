module

public import Gsqg.SlowSymmetry
public import Gsqg.SlowInternal
public import Gsqg.KernelAssembly
public import Gsqg.ModeVarying

@[expose] public section

/-!
# The diagonal series on a physical slow trajectory

Lower the input to order one at the same time as the frequency weight.
The resulting slice is an actual graph in the space used for the finite
cutoff identity. In particular no low-frequency vanishing is required.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ENNReal
namespace Gsqg.SlowDiagonal
open SlowStrip SlowStrip.Scales SlowSynthesis SlowSymmetry
open VerticalJet Compactness AnalyticGraph GraphIncrement StarProduct

variable {ε : ℝ} {m : ℕ} {p : Scales}

def slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) (k : ℝ) :=
  ModeVarying.lower hm (Symbol.raw f k t)

theorem lower_zero (hm : 1 ≤ m) (a : Jet (domain ε) m) :
    coord (domain ε) 1 0 (ModeVarying.lower hm a) = coord (domain ε) m 0 a := by
  have he := ModeVarying.lower_component hm (Nat.zero_le 1) a
  rw [component_eq _ _ (Nat.zero_le 1),component_eq _ _ (Nat.zero_le m)] at he
  exact he

theorem lower_norm (hm : 1 ≤ m) (a : Jet (domain ε) m) : ‖ModeVarying.lower hm a‖ ≤ ‖a‖ := by
  rw [GraphTame.norm_range,GraphTame.norm_range]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hm)) (fun _ _ _ => norm_nonneg _))
  refine le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))
  rw [ModeVarying.lower_component hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem profile_slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) (k : ℝ) :
    GraphIncrement.profile (slice hm f t k) =
      Compactness.rep (coord (domain ε) m 0 (Symbol.raw f k t)) := by
  rw [GraphIncrement.profile,slice,lower_zero]

set_option maxHeartbeats 600000 in
theorem integrable_slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) :
    Integrable (slice hm f t) :=
  (raw_integrable f t).norm.mono'
    ((ModeVarying.lower hm).continuous.comp_aestronglyMeasurable (raw_meas f t))
    (ae_of_all _ fun k => lower_norm hm (Symbol.raw f k t))

theorem synth_slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) (x : ℝ) :
    GraphIncrement.profile (synth volume (slice hm f t) x) =
      Compactness.rep (coord (domain ε) m 0 (synthesis 0 f t x)) := by
  unfold slice
  rw [synth_map _ (raw_integrable f t),GraphIncrement.profile,lower_zero]
  simp only [synthesis,synth,wave,factor,pow_zero,mul_one,p.clamp_eq]

theorem real_slice (hm : 1 ≤ m) {f : p.Fourier (domain ε) m}
    (h : Valid f) (t : p.I) : RealGraph volume (slice hm f t) := by
  intro x y hy
  rw [synth_slice]
  rw [LevelVelocity.domain_eq] at hy
  exact (h t x y hy).1

theorem slot (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) (k : ℝ) :
    ‖slice hm f t k‖ * (1 + p.scale t * |k|) ≤ p.L * ‖f k‖ := by
  have ht := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hx : 1 ≤ Real.exp (p.exponent k t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (zero_le_one.trans (p.time_factor t.property))
      (p.radius_pos t).le) (abs_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Symbol.weight_raw f k t) p.L_pos.le)
  rw [mul_comm,← mul_assoc,Scales.weight]
  refine mul_le_mul ?_ (lower_norm hm _) (norm_nonneg _)
    (mul_nonneg p.L_pos.le (p.weight_pos k t).le)
  rw [← mul_assoc]
  exact (SlowPush.slot_le p t k).trans (le_mul_of_one_le_right
    (mul_nonneg p.L_pos.le (add_nonneg zero_le_one (mul_nonneg (p.bar_pos _).le (abs_nonneg _)))) hx)

theorem mass_slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) :
    mass volume 1 0 (p.scale t) (slice hm f t) ≤ ENNReal.ofReal (p.L * ‖f‖) := by
  have hi := (L1.integrable_coeFn f).norm.const_mul p.L
  have ht := (p.bar_pos _).trans_le (p.lower _ t.property)
  rw [mass,L1.norm_eq_integral_norm,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
      mul_nonneg p.L_pos.le (norm_nonneg _))]
  apply lintegral_mono
  intro k
  have he := ENNReal.ofReal_le_ofReal (slot hm f t k)
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,
    ENNReal.ofReal_add zero_le_one (mul_nonneg ht.le (abs_nonneg _)),ENNReal.ofReal_one] at he
  simpa only [Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul,
    pow_one,Wiener.horizontal] using he

theorem graph_slice (hm : 1 ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) :
    IsGraph volume 1 0 (p.scale t) (slice hm f t) :=
  ⟨(integrable_slice hm f t).1,(mass_slice hm f t).trans_lt ENNReal.ofReal_lt_top⟩

section Cutoff

open Weighted (Front)
open GevreyBump (ρ)
open GraphFront (signed)
open KernelInfinity (coeff)
open KernelExpansion (slab row form)
open KernelAssembly (finitePrimitive finiteSymbol)

variable (B : Front) (he : B.ε ≤ 1/10) {α d : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (hd : 8 ≤ d) (hm : 1 ≤ m) {R : ℝ} {f : p.Fourier (domain B.ε) m}

def linear (α d : ℝ) (f : p.Fourier (domain B.ε) m) (t : p.I) (x y k : ℝ) : ℂ :=
  Multilinear.phase (k*x) * finiteSymbol ρ d α (coeff α) (signed B)
    (domain B.ε) (p.scale t*k) y (GraphIncrement.profile (slice hm f t k))

theorem signed_bound :
    ∃ C : ℝ, ∀ y, ‖signed B y‖ ≤ C := by
  let q : C(domain B.ε,ℂ) :=
    ⟨fun y => signed B y, (GraphFront.smooth_signed B).continuous.comp continuous_subtypeVal⟩
  refine ⟨‖q‖,fun y => ?_⟩
  by_cases hy : y ∈ domain B.ε
  · exact q.norm_coe_le_norm ⟨y,hy⟩
  rw [SlowInternal.signed_support B y hy,norm_zero]
  exact norm_nonneg _

include he ha h₁ hd in
theorem expansion (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x y : ℝ) (hy : y ∈ domain B.ε) :
    let g := slice hm f t
    let D := finitePrimitive ρ d α (coeff α)
    let H := KernelAssembly.physical volume D (signed B) (p.scale t) x y g
    let F := linear B hm α d f t x y
    let A := form volume α (coeff α) (fun r => ρ (r/d)) (signed B) (p.scale t) x y g
    Integrable H (slab (domain B.ε)) ∧ Integrable F ∧ Summable (fun j => ‖A j‖) ∧
      (∫ z, H z ∂slab (domain B.ε)) =
        (∫ z, row D (signed B) y z ∂slab (domain B.ε)) + (∫ k, F k) + ∑' j, A j := by
  obtain ⟨_,hq⟩ := signed_bound B
  exact KernelAssembly.nl_N0_finite ha h₁ (HeatKernel.coefficient_pos ha h₁).le
    GevreyBump.cutoff.plateau GevreyBump.measurable GevreyBump.abs_le
    GevreyBump.cutoff.support hd (GraphFront.smooth_signed B).continuous hq
    (SlowInternal.signed_support B) he (graph_slice hm f t)
    ((p.bar_pos _).le.trans (p.lower _ t.property))
    ((mass_slice hm f t).trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hf p.L_pos.le).trans hs)))
    (real_slice hm hv t) hy x

open SlowInternal (series familySeries)

variable (ν : C(p.I,ℝ))

theorem factor_phase (x k : ℝ) :
    factor 0 x k = Multilinear.phase (k*x) := by
  rw [factor,Multilinear.phase,pow_zero,mul_one,mul_comm _ Complex.I]

theorem mode_identity (f : p.Fourier (domain B.ε) m) (t : p.I) (x : ℝ)
    (y : domain B.ε) (j : ℕ) (k : Fin (j+2) → ℝ) :
    coordCLM (domain B.ε) m 0 y
      ((familySeries B he ha h₁ d hm ν j).mode (fun _ => f) t x k) =
      (ν t : ℂ) * KernelTaylor.modeTerm α (coeff α) (fun r => ρ (r/d)) (signed B)
        (p.scale t) x y (slice hm f t) j k := by
  rw [SlowPush.Kernel.mode,map_smul,factor_phase]
  change Multilinear.phase _ • (coordCLM (domain B.ε) m 0 y
    ((ν t : ℂ) • SlowInternal.atom B he ha h₁ d hm (show 2 ≤ j+2 by omega)
      k t (fun i => Symbol.raw f (k i) t))) = _
  rw [map_smul,coordCLM_apply,SlowInternal.apply_zero,smul_eq_mul,smul_eq_mul,mul_left_comm]
  simp only [KernelTaylor.modeTerm,Multilinear.spectral,Multilinear.mode,profile_slice,
    SlowInternal.entry,SlowInternal.difference,
    show j+2-1 = j+1 by omega]
  rfl

theorem diagonal_sum (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R)
    (t : p.I) (x : ℝ) (y : domain B.ε) :
    HasSum (fun j => (ν t : ℂ) * form volume α (coeff α)
      (fun r => ρ (r/d)) (signed B) (p.scale t) x y (slice hm f t) j)
      (coord (domain B.ε) m 0 (synthesis 0 ((series B he ha h₁ d hm ν).sum f) t x) y) := by
  let a := familySeries B he ha h₁ d hm ν
  let T := coordCLM (domain B.ε) m 0 y
  have hR := (norm_nonneg _).trans hf
  have hh := SlowPush.inverse_sum a (SlowProduct.summable_major _ hR
    (SlowInternal.major B he ha h₁ d hm ν hR hs)) hf t x
  have ht := hh.map T T.continuous
  have h (j : ℕ) : T (∫ k, (a j).mode (fun _ => f) t x k ∂SlowPush.tuples (j+2)) =
      (ν t : ℂ) * form volume α (coeff α)
        (fun r => ρ (r/d)) (signed B) (p.scale t) x y (slice hm f t) j := by
    rw [← T.integral_comp_comm ((a j).integrable_mode _ t x),form,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (mode_identity B he (d := d) ha h₁ hm ν f t x y j))
  simp_rw [Function.comp_def,h] at ht
  exact ht

include hd in
/-- Identify the pushed series with the nonlinear part of the actual
finite cutoff expansion. The two subtracted terms are the unperturbed
primitive and the full linear Fourier multiplier, respectively. -/
theorem physical (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x y : ℝ) (hy : y ∈ domain B.ε) :
    let g := slice hm f t
    let D := finitePrimitive ρ d α (coeff α)
    let H := KernelAssembly.physical volume D (signed B) (p.scale t) x y g
    let F := linear B hm α d f t x y
    Integrable H (slab (domain B.ε)) ∧ Integrable F ∧
      coord (domain B.ε) m 0 (synthesis 0 ((series B he ha h₁ d hm ν).sum f) t x) ⟨y,hy⟩ =
        (ν t : ℂ) * ((∫ z, H z ∂slab (domain B.ε)) -
          (∫ z, row D (signed B) y z ∂slab (domain B.ε)) - (∫ k, F k)) := by
  obtain ⟨hi,hF,hA,heq⟩ := expansion B he ha h₁ hd hm hs hf hv t x y hy
  refine ⟨hi,hF,?_⟩
  have h := diagonal_sum B he (d := d) ha h₁ hm ν hs hf t x ⟨y,hy⟩
  rw [h.unique (hA.of_norm.hasSum.mul_left (ν t : ℂ)),heq]
  ring

/-- The quadratic difference estimate for ν times the internal remainder
in the slow norm. The constant contains the factor L², equal to l⁴. -/
theorem lipschitz {g : p.Fourier (domain B.ε) m}
    (hs : p.L * R ≤ 1/32) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    let Q := series B he ha h₁ d hm ν
    ‖Q.sum f - Q.sum g‖ ≤
      2 * SlowInternal.cost B ν α m * (‖f‖ + ‖g‖) * ‖f-g‖ := by
  let r := max ‖f‖ ‖g‖
  have hr : 0 ≤ r := le_max_of_le_left (norm_nonneg f)
  have hsr : p.L * r ≤ 1/32 :=
    (mul_le_mul_of_nonneg_left (max_le hf hg) p.L_pos.le).trans hs
  let C := SlowInternal.cost B ν α m
  let Q := series B he ha h₁ d hm ν
  have h := SlowInternal.major B he ha h₁ d hm ν hr hsr
  have hu := SlowProduct.summable_major _ hr h
  have hd := Q.dist_sum hu (le_max_left ‖f‖ ‖g‖) (le_max_right ‖f‖ ‖g‖)
  rw [dist_eq_norm,dist_eq_norm] at hd
  have hall : (∑' j, Q.major r j) ≤ 2*C := by
    have hh := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left C
    refine (hasSum_le h hu.hasSum hh).trans_eq ?_
    ring
  have hc : 0 ≤ C := by
    have hp := SlowPush.polynomial_nonneg (m+2+1)
    have hb := SlowInternal.size_nonneg B α m
    unfold C SlowInternal.cost
    positivity
  have hr' : r ≤ ‖f‖ + ‖g‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul hall hr' hr
    (mul_nonneg zero_le_two hc)) (norm_nonneg _))

end Cutoff

end Gsqg.SlowDiagonal
