module

public import Gsqg.FirstMatrix
public import Gsqg.FirstGraphSolve

@[expose] public section

/-!
# The actual graph on the first strip

The prescribed wave pays half of the smallness budget at twice the
terminal amplitude. The remainder pays the other half using the ball
bound, including the horizontal weight in the uncut symbol.
-/

noncomputable section
open Set Filter MeasureTheory
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet coord coordCLM)
open Gsqg.FirstAnalytic (rho)
open Gsqg.FirstLinear (freq)
open Gsqg.FirstMass (Family Scalar Admissible Source)
open Gsqg.FirstRemainder (Scale J Selected Linear d dp)
open Gsqg.FirstGraphEquation (graph du)
open Gsqg.FirstGraphPotential (grid)
open Gsqg.FirstAdmissible (actual synthesis)
open Gsqg.Multilinear (phase norm_phase)
open scoped Topology Gsqg.GraphFront ENNReal NNReal ComplexConjugate

namespace Gsqg.FirstGraphSolve

set_option maxHeartbeats 800000
set_option maxRecDepth 2500

variable {F : Front} {s : Scale} {u v : Family F}
  {C Z U D R α : ℝ} {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
  {A : WaveCoefficients.Coeff (J F)} {E : WaveResolvent.Space F 0} {M : ℕ → ℝ}


def bill (s : Scale) (u : Family F) (t : ℝ) (j : ℤ) := (1+s.l*s.k j) * ‖u j t‖

theorem norm_le_bill (s : Scale) (u : Family F) (t : ℝ) (j : ℤ) :
    ‖u j t‖ ≤ bill s u t j :=
  le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (mul_nonneg s.weight.le (s.kn _)))

theorem Moments.summable (h : Moments s u) {t} (ht : t ∈ s.I) :
    Summable (bill s u t) := by
  obtain ⟨b,hb,he⟩ := h 1
  have hi : Summable (fun j => s.k j * ‖u j t‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (s.kn _) (norm_nonneg _))
      (fun j => by have h := he j t ht; rw [pow_one] at h; exact h) hb
  exact ((h.atTime ht).add (hi.mul_left s.l)).congr (fun j => by
    simp only [bill,add_mul,one_mul,mul_assoc])

theorem remainder_mass (hL : 2 ≤ s.L) (hu : Admissible s.L s.l s.m u) {t} (ht : t ∈ s.I) :
    (∑' j, bill s u t j) ≤ 1/64 := by
  obtain ⟨hs,hb⟩ := charge_norm (s := s) hu
  have h₀ : d s 0 ≤ d s 1 := by
    change FirstAnalytic.slot s.L 0 ≤ FirstAnalytic.slot s.L 1
    rw [(FirstAnalytic.slot_values s.pos).1, (FirstAnalytic.slot_values s.pos).2]
    exact pow_le_pow_right₀ s.level (by norm_num)
  have hc (j : ℤ) : bill s u t j ≤ (32 * (d s 0+d s 1)) * charge s u j := by
    have h := mul_le_mul_of_nonneg_right (FirstAnalytic.bounds s.weight s.time ht).1 (s.kn j)
    have he : 1+s.l*s.k j ≤ 32 * Real.exp (rho s.l s.T t*s.k j) := by
      linarith [Real.add_one_le_exp (rho s.l s.T t*s.k j)]
    refine (mul_le_mul_of_nonneg_right he (norm_nonneg (u j t))).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (coefficient hu j ht) (by norm_num)
  refine ((analytic (s := s) hu).summable ht |>.tsum_le_tsum hc (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h₁ := dp s 0
  have h₂ := dp s 1
  have hl := s.pos
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 32 * (d s 0+d s 1))).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 32 * (d s 0+d s 1) ≤ 32 * (2 * d s 1)
    by linarith) (by positivity : 0 ≤ (s.L^250)⁻¹)).trans ?_
  rw [mul_assoc 32,show d s 1 = FirstAnalytic.slot s.L 1 by rfl,FirstAnalytic.slot_ball s.pos]
  have hh : 2^12 ≤ s.L^128 :=
    (pow_le_pow_left₀ (by norm_num) hL 12).trans (pow_le_pow_right₀ s.level (by norm_num))
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

theorem total (p : Prescribed s he ha h1 R A) (hL : 2 ≤ s.L)
    (hu : Admissible s.L s.l s.m u) {t : ℝ} (ht : t ∈ s.I) :
    (∑' j, bill s (wave s A + u) t j) ≤ 1/32 := by
  have hm := wave_moments p
  have hn := analytic (s := s) hu
  have hb (j : ℤ) : bill s (wave s A + u) t j ≤ bill s (wave s A) t j + bill s u t j := by
    simp only [bill,Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..)
      (add_nonneg zero_le_one (mul_nonneg s.weight.le (s.kn j)))
  refine (((hm.add hn).summable ht).tsum_le_tsum hb
    ((hm.summable ht).add (hn.summable ht))).trans ?_
  rw [(hm.summable ht).tsum_add (hn.summable ht)]
  exact (add_le_add (wave_mass p ht) (remainder_mass hL hu ht)).trans (by norm_num)

theorem small (p : Prescribed s he ha h1 R A) (hL : 2 ≤ s.L)
    (hu : Admissible s.L s.l s.m u) (t : ℝ) (ht : t ∈ s.I) (x : ℝ) :
    ‖graph s 0 (wave s A + u) t x‖ ≤ 1/32 := by
  have hm := (wave_moments p).add (analytic hu)
  have hn (j : ℤ) : ‖term s 0 (wave s A + u) j t x‖ ≤ bill s (wave s A + u) t j := by
    rw [term_norm,pow_zero,one_mul]
    exact norm_le_bill ..
  have hi := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hn (hm.summable ht)
  exact (norm_tsum_le_tsum_norm hi).trans ((hi.tsum_le_tsum hn (hm.summable ht)).trans
    (total p hL hu ht))

theorem mass (p : Prescribed s he ha h1 R A) (hL : 2 ≤ s.L)
    (hu : Admissible s.L s.l s.m u) {t : ℝ} (ht : t ∈ s.I)
    {X : ℝ → J F} (hX : ∀ j, X (freq s.m j) = (wave s A + u) j t) :
    AnalyticGraph.mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32) := by
  have hm := (wave_moments p).add (analytic hu)
  have hn (j : ℤ) : 0 ≤ bill s (wave s A + u) t j :=
    (norm_nonneg _).trans (norm_le_bill ..)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (total p hL hu ht))
  rw [ENNReal.ofReal_tsum_of_nonneg hn (hm.summable ht)]
  simp only [AnalyticGraph.mass,grid,Mixed.first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac]
  apply le_of_eq
  refine tsum_congr fun j => ?_
  have hk := mul_nonneg s.weight.le (s.kn j)
  rw [show Mixed.firstGrid s.m s.grid j = freq s.m j by rfl,hX]
  simp only [Wiener.joint,Wiener.analytic,Wiener.horizontal,pow_one,zero_mul,
    Real.exp_zero,ENNReal.ofReal_one,one_mul,← ofReal_norm]
  rw [bill, mul_comm (1+s.l*s.k j),ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_add zero_le_one hk,ENNReal.ofReal_one]
  rfl

variable (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E)
    (hb : WaveResolvent.Bounds F ha h1 s.l s.μ C M)
    (hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0))
    (hR : 2*s.r ≤ R)

include hb hv hR in
theorem prescribed : Prescribed s he ha h1 R (V.Z 0) :=
  ⟨(V.formal 0).start,V.support hb 0,hv.coefficients,hR⟩

theorem Dynamics.admissible (h : Dynamics s ha h1 u v) (hε : F.ε ≤ 1/10)
    (hb : ∀ t ∈ s.I, ∀ x, ‖graph s 0 u t x‖ ≤ 1/32) :
    LevelGraph.Admissible F.ε (Icc 0 s.T) (Weighted.p F) (actual s u) := by
  have a := h.regular
  have r : FirstAdmissible.Regular F s.T (synthesis s u) (graph s 0 (du s ha h1 u v)) :=
    ⟨a.cont,a.hor,a.time 0,a.dt 0⟩
  exact FirstAdmissible.admissible hε s.time r hb

def forcing (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (A : WaveCoefficients.Coeff (J F)) (N : Family F) (b : Scalar) :=
  waveSource s he ha h1 A + assembled N b

variable {H : Family F → Family F} {B : Family F → Scalar}

structure Solution (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hf : CriticalBand.Thin α F) (A : WaveCoefficients.Coeff (J F))
    (H : Family F → Family F) (B : Family F → Scalar) (u : Family F) : Prop where
  adm : Admissible s.L s.l s.m u
  sel : Selected s ha h1 hf (H u) (B u) u
  finite : (Function.support fun j => u j (-s.T)).Finite
  dynamics : Dynamics s ha h1 (wave s A + u) (forcing s he ha h1 A (H u) (B u))
  levels : LevelGraph.Admissible F.ε (Icc 0 s.T) (Weighted.p F) (actual s (wave s A + u))
  odd : ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
    actual s (wave s A + u) ((t,-x),-y) = -actual s (wave s A + u) ((t,x),y)
  period : ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
    actual s (wave s A + u) ((t,x+s.l*(2*Real.pi/(s.l/s.m))),y) = actual s (wave s A + u) ((t,x),y)
  initial : EqOn (FirstWaveInitial.profile A (a s (-s.T)) s.l +
    FirstGraphInitial.graph s.l s.T s.m u)
    (LevelComparison.rescale (actual s (wave s A + u)) 0 s.l) (LevelComparison.domain F.ε)

include hb hv hR in
theorem solver {C' : ℝ} (w : Linear s ha h1 hf C' Z U D)
    (h : Source s.L s.l s.m (FirstLinear.coeff (CriticalWindow.critical ha h1 hf 0) C') Z D H B)
    (hc : ∀ g, Admissible s.L s.l s.m g → CSource s (H g) (B g))
    (hs : WavePhase.Symmetric F E) (hL : 2 ≤ s.L) :
    ∃! u, Solution s he ha h1 hf (V.Z 0) H B u := by
  obtain ⟨u,⟨hu,hsel,hfin,heq⟩,_⟩ := FirstRemainder.solver w h
  have p := prescribed V hb hv hR
  have hd := (wave_dynamics p).add (remainder h hu (hc u hu) heq)
  refine ⟨u,⟨hu,hsel,hfin,hd,hd.admissible he (small p hL hu),?_,?_,?_⟩,?_⟩
  · exact FirstAdmissible.odd V hb hv hR hs hu
  · exact FirstAdmissible.period s _
  · exact FirstAdmissible.initial V hb hv hR hu
  intro x hx
  obtain ⟨_,_,hx'⟩ := FirstRemainder.fixed w h
  exact (hx' x ⟨hx.adm,hx.sel⟩).trans (hx' u ⟨hu,hsel⟩).symm

theorem coord_zero (hu : Admissible s.L s.l s.m u) (j : ℤ) {t} (ht : t ∈ s.I) :
    (1+s.l*s.k j) * ‖coord (both F) 1 0 (u j t)‖ ≤ (32*d s 0) * charge s u j := by
  have h := mul_le_mul_of_nonneg_right (FirstAnalytic.bounds s.weight s.time ht).1 (s.kn j)
  have he : 1+s.l*s.k j ≤ 32 * Real.exp (rho s.l s.T t*s.k j) := by
    linarith [Real.add_one_le_exp (rho s.l s.T t*s.k j)]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (FirstLinearSplit.value_bound (hu.cont j) s.radius s.small s.l (s.k j) 0 ht).trans
    (mul_le_mul_of_nonneg_left ?_ (dp s 0).le)
  have hv := mul_nonneg (s.dn j)
    (FirstLinearSplit.fv_nonneg s.time.le (hu.cont j) s.radius s.l (s.k j))
  have hi := FirstLinearSplit.fi_nonneg s.time.le (hu.cont j) s.radius s.small s.l (s.k j)
  unfold charge FirstMass.size
  dsimp only
  refine le_trans ?_ (le_mul_of_one_le_left (by linarith [hi 0,hi 1])
    (le_add_of_nonneg_right (s.kn j)))
  exact (le_add_of_nonneg_left hv).trans (le_add_of_nonneg_right (hi 1))

theorem coord_term (hu : Admissible s.L s.l s.m u) (j : ℤ) {t} (ht : t ∈ s.I)
    (x : ℝ) (y : both F) (n : ℕ) (hn : n ≤ 1) :
    s.l^n * ‖coordCLM (both F) 1 0 y (term s n u j t x)‖ ≤ (32*d s 0) * charge s u j := by
  refine le_trans ?_ (coord_zero hu j ht)
  rw [term,map_smul,norm_smul,norm_mul,norm_phase,one_mul,norm_pow,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc,← mul_pow]
  have hk := mul_nonneg s.weight.le (s.kn j)
  refine mul_le_mul ?_ ((coord (both F) 1 0 (u j t)).norm_coe_le_norm y) (norm_nonneg _)
    (add_nonneg zero_le_one hk)
  interval_cases n
  · rw [pow_zero]
    exact le_add_of_nonneg_right hk
  rw [pow_one]
  exact le_add_of_nonneg_left zero_le_one

theorem graph_term (hu : Admissible s.L s.l s.m u) {t} (ht : t ∈ s.I)
    (x : ℝ) (y : both F) (n : ℕ) (hn : n ≤ 1) :
    s.l^n * |(GraphEnergy.toFun F 1 (graph s n u t x) y).re| ≤
      (32*d s 0)*(s.L^250)⁻¹ := by
  let L := coordCLM (both F) 1 0 y
  have hm := term_sum (analytic (s := s) hu) n ht x
  have hs := (L.summable hm).norm
  have hb := charge_norm (s := s) hu
  rw [← StripWave.evalJet_apply,FirstGraphPotential.eval_coord]
  change s.l^n * |(L (∑' j, term s n u j t x)).re| ≤ _
  rw [L.map_tsum hm]
  refine (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm hs)) (pow_nonneg s.weight.le n)).trans ?_
  rw [← tsum_mul_left]
  refine ((hs.mul_left _).tsum_le_tsum (fun j => coord_term hu j ht x y n hn)
    (hb.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (by norm_num) (dp s 0).le)

theorem noise_num (hL : 2 ≤ s.L) :
    (32*d s 0)*(s.L^250)⁻¹ + (32*d s 0)*(s.L^250)⁻¹ ≤ FirstMatrix.noise s.L/2 := by
  have h := s.pos
  rw [show d s 0 = FirstAnalytic.slot s.L 0 by rfl,(FirstAnalytic.slot_values h).1,
    FirstMatrix.noise,FirstStretch.freq,inv_pow,inv_pow]
  have hh : 2^7 ≤ s.L^55 :=
    (pow_le_pow_left₀ (by norm_num) hL 7).trans (pow_le_pow_right₀ s.level (by norm_num))
  field_simp
  nlinarith

theorem noise (hL : 2 ≤ s.L) (hu : Admissible s.L s.l s.m u) {t : ℝ}
    (ht : t ∈ Icc 0 s.T) (x : ℝ) {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    let e := fun a => actual s u ((t,a),y)
    DifferentiableAt ℝ e x ∧ |e x| + |s.l * deriv e x| ≤ FirstMatrix.noise s.L / 2 := by
  intro e
  have ht' := FirstAdmissible.shift ht
  have hd : HasDerivAt e (GraphEnergy.toFun F 1 (graph s 1 u (t-s.T) x) y).re x := by
    unfold e actual
    rw [FirstAdmissible.as_sheet,← FirstAdmissible.get_zero]
    exact (SlowProfile.get (both F) 1 0 y).hasFDerivAt.comp_hasDerivAt x
      (horizontal (analytic (s := s) hu) 0 ht' x)
  have hy' : y ∈ both F := (LevelVelocity.both_eq F).ge hy
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_pos s.weight]
  have h₀ := graph_term (s := s) hu ht' x ⟨_,hy'⟩ 0 (by norm_num)
  have h₁ := graph_term (s := s) hu ht' x ⟨_,hy'⟩ 1 le_rfl
  rw [pow_zero,one_mul] at h₀
  rw [pow_one] at h₁
  exact (add_le_add h₀ h₁).trans (noise_num hL)

section Equation

open FirstGraphPotential (Slice stream)
open LevelVelocity (Gd)
open GevreyBump (ρ)

variable {P A₀ C₀ : ℝ} {Ξ : ℝ → ℝ → ℝ} {Ψ : ℝ → Point → ℝ}
    {hP : 64 ≤ P} {hd : FirstPrimitive.Data P α A₀ C₀ Ξ}

/-- Time in the physical graph starts at zero. The forcing is shifted
by precisely the same amount as the periodic correction. -/
def shifted (s : Scale) (u : Family F) (P : ℝ) (Ξ : ℝ → ℝ → ℝ)
    (Ψ : ℝ → Point → ℝ) (t : ℝ) : Point → ℝ := stream s u P Ξ Ψ (t - s.T)

theorem bracket_shift (s : Scale) (u : Family F) (P α : ℝ) (Ξ : ℝ → ℝ → ℝ)
    (Ψ : ℝ → Point → ℝ) (t y : ℝ) :
    LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p F) (fun _ => s.l)
      (actual s u) 1 0 (shifted s u P Ξ Ψ t) t y =
    LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p F) (fun _ => s.l)
      (FirstGraphEquation.Z s u) 1 0 (stream s u P Ξ Ψ (t-s.T)) (t-s.T) y := by
  funext x
  simp only [LevelGraph.bracket,LevelGraph.graphOp,shifted,FirstAdmissible.actual_eq]

theorem Dynamics.equation (a : Dynamics s ha h1 u v)
    (hε : F.ε ≤ 1/10) (b : FirstPrimitive.Regime P A₀ C₀)
    (hs : ∀ t ∈ s.I, ∃ X W H V, Slice s ha h1 hP hd u v Ψ t X W H V) :
    ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => actual s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (Gd ρ α (P/8))
          (Weighted.p F) (fun _ => s.l) (actual s u) 1 0
            (shifted s u P Ξ Ψ t) t y) x) (Icc 0 s.T) t := by
  intro t ht x y hy
  have h := FirstGraphPotential.equation hε b (fun _ ht => a.velocity.atTime ht)
    (a.regular.time 0) hs _ (FirstAdmissible.shift ht) x y hy
  have h' := h.scomp t (h := fun z : ℝ => z-s.T) (s := Icc 0 s.T)
    ((hasDerivAt_id' t).sub_const s.T).hasDerivWithinAt
    (fun _ hz => FirstAdmissible.shift hz)
  rw [bracket_shift]
  simpa only [Function.comp_def,one_smul,FirstAdmissible.actual_eq] using h'

end Equation

end Gsqg.FirstGraphSolve
