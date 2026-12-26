module

public import Gsqg.Plane.Seed.GraphSeries
public import Gsqg.StripWave
public import Gsqg.FirstStretch

/-!
# Radial amplitude and Fourier summation of the wave

The common parameter radius controls the whole closed time interval.
The identity of the double sum with the horizontal synthesis uses
absolute convergence before exchanging the two indices.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff

namespace Gsqg.Plane.Seed.Reference.Series

open WaveCoefficients (window Coeff)
open WaveSummation (joint series)
open WaveBootstrap (weight)
open FirstStretch (time full)
open StripWave (amplitude terminal)
open Multilinear (phase)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : Coeff E} {l L R r : ℝ}

def scaled (Z : Coeff E) (R : ℝ) (i : Index) := R ^ i.1 • Z i.1 i.2

theorem normal (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (h : Summable (joint (weight l) Z R)) : Normal (scaled Z R) := by
  intro j
  let C := ∑' n : ℕ, (n:ℝ)^j * (3/4:ℝ)^n
  have hgeom : Summable (fun n : ℕ => (n:ℝ)^j * (3/4:ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by unfold charge; positivity)
    ?_ (h.mul_left (2^j*C))
  rintro ⟨n,k⟩
  by_cases hz : Z n k = 0
  · simp [charge,scaled,hz,joint]
  have hu : ‖symbol (n,k)‖ ≤ 2*(n:ℝ) := symbol_bound (n,k) (hs n hz)
  have hv : ‖symbol (n,k)‖^j * (3/4:ℝ)^n ≤ 2^j*C := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu j)
      (by positivity : 0 ≤ (3/4:ℝ)^n)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hgeom.le_tsum n (fun _ _ => by positivity)) (by positivity)
  have hw := le_mul_of_one_le_left (norm_nonneg (Z n k)) (WaveSummation.weight_one hl k)
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  rw [charge,scaled,norm_smul,Real.norm_of_nonneg (pow_nonneg hR _)]
  exact mul_le_mul hv (mul_le_mul_of_nonneg_left hw (pow_nonneg hR _)) (by positivity)
    (by positivity)

def point (r R x : ℝ) : Point := (Real.log (r/R),x)

theorem point_mem (hr : 0 < r) (h : 2*r ≤ R) (x : ℝ) : point r R x ∈ region := by
  have hR : 0 < R := by linarith
  exact ⟨Real.log_lt_log (div_pos hr hR) ((div_lt_iff₀ hR).mpr (by linarith)),trivial⟩

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

theorem term_scaled (Z : Coeff E) (hr : 0 < r) (hR : 0 < R)
    (n : ℕ) (k : ℤ) (x : ℝ) :
    term (scaled Z R) (n,k) (point r R x) = phase (k*x) • (r^n • Z n k) := by
  simp only [term,scaled,symbol_apply,point,phase,Complex.exp_add,← Complex.ofReal_exp,
    Real.exp_natCast_mul,Real.exp_log (div_pos hr hR)]
  rw [mul_comm, mul_smul,← RCLike.ofReal_eq_complex_ofReal,
    ← RCLike.real_smul_eq_coe_smul,smul_smul,← mul_pow,div_mul_cancel₀ _ hR.ne']

variable [CompleteSpace E]

theorem series_eq (h : Normal (scaled Z R)) (hr : 0 < r) (hr' : 2*r ≤ R) (x : ℝ) :
    (∑' i, term (scaled Z R) i (point r R x)) =
      ∑' k : ℤ, phase (k*x) • series Z r k := by
  have hR : 0 < R := by linarith
  have hs := h.term_sum (point_mem hr hr' x)
  refine Eq.trans ((Equiv.prodComm ℤ ℕ).tsum_eq
    (fun i => term (scaled Z R) i (point r R x))).symm ?_
  refine hs.prod_symm.tsum_prod.trans ?_
  apply tsum_congr
  intro k
  rw [series,← tsum_const_smul'']
  exact tsum_congr fun n => term_scaled Z hr hR n k x

theorem joint_smooth (hL : 0 < L) (hl : 0 < l) (hR : 2 * terminal L ≤ R)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (h : Summable (joint (weight l) Z R)) (j : ℕ) :
    ContDiffOn ℝ j (fun z : Point => ∑' k : ℤ,
      phase (k*z.2) • series Z (amplitude L l (z.1-time L)) k) (full L ×ˢ univ) := by
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hR' : 0 < R := by linarith
  let f := fun z : Point => point (amplitude L l (z.1-time L)) R z.2
  have hf : ContDiff ℝ j f := by
    unfold f point amplitude
    have h : ∀ x : Point, terminal L * Real.exp (FirstScale.growth l L * (x.1-time L)) / R ≠ 0 :=
      fun x => by positivity
    fun_prop (disch := exact h _)
  have hm (x : Point) (hx : x ∈ full L ×ˢ (univ : Set ℝ)) :
      2 * amplitude L l (x.1 - time L) ≤ R :=
    (mul_le_mul_of_nonneg_left (StripWave.amplitude_le hL hl (sub_nonpos.mpr hx.1.2))
      zero_le_two).trans hR
  have hp (x : Point) := StripWave.amplitude_pos hL l (x.1 - time L)
  have hc := normal hl.le hR'.le hs h
  exact ((hc.smooth j).comp hf.contDiffOn
    (fun x hx => point_mem (hp x) (hm x hx) x.2)).congr fun x hx =>
      (series_eq hc (hp x) (hm x hx) x.2).symm

end Gsqg.Plane.Seed.Reference.Series
