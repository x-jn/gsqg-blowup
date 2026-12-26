module

public import Gsqg.Plane.Statement
public import Gsqg.Velocity
public import Gsqg.Rescale
public import Gsqg.LocalTheory

/-!
# Small short-lived periodic data with a spectral gap

For the square torus, multiplication of both spatial coordinates by a
positive integer n is a covering. The pullback is multiplied by n^(-α)
to retain the original time variable. The velocity is then pulled back
with factor n⁻¹. This gives a small-data theorem at each prescribed
positive lifespan in H^s for s < α, with the low modes exactly zero.

The change of variables need not be inverted on arbitrary periodic
solutions. To prove that the lifespan did not increase, one uses
uniqueness up to each regular time and the divergent gradient integral
of the original solution.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Replica

def freq (n : ℕ) (k : Mode) : Mode := ((n : ℤ) * k.1, (n : ℤ) * k.2)

def dilate (n : ℕ) : Point →L[ℝ] Point := (n : ℝ) • ContinuousLinearMap.id ℝ Point

def datum (α : ℝ) (n : ℕ) (f : Field) : Field := ((n : ℝ)^(-α)) • (f ∘ dilate n)

def speed (n : ℕ) (u : Point → Point) : Point → Point :=
  ((n : ℝ)⁻¹) • (u ∘ dilate n)

variable {n : ℕ} {α T s ε K : ℝ} {f : Field} {v : Point → Point} {θ : Path} {u : Velocity}

theorem freq_inj (hn : 0 < n) : Function.Injective (freq n) := by
  have h : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  intro k p hp
  exact Prod.ext (mul_left_cancel₀ h (congrArg Prod.fst hp))
    (mul_left_cancel₀ h (congrArg Prod.snd hp))

theorem freq_zero (n : ℕ) : freq n 0 = 0 := by simp [freq]

theorem dilate_apply (n : ℕ) (x : Point) : dilate n x = (n : ℝ) • x := rfl

theorem dilate_lattice (n : ℕ) (k : Mode) : dilate n (lattice k) = lattice (freq n k) := by
  rw [dilate_apply]
  ext <;> simp [lattice, freq] <;> ring

theorem periodic {E : Type*} {g : Point → E} (hg : Periodic g) (n : ℕ) :
    Periodic (g ∘ dilate n) := by
  intro x k
  simp only [Function.comp_apply, map_add, dilate_lattice]
  exact hg _ _

theorem regular (α : ℝ) (n : ℕ) (hf : SmoothPeriodic f) :
    SmoothPeriodic (datum α n f) :=
  ⟨(hf.1.comp_continuousLinearMap (g := dilate n)).const_smul ((n : ℝ)^(-α)),
    fun x k => congrArg ((n : ℝ)^(-α) • ·) (periodic hf.2 n x k)⟩

theorem basis_dilate (n : ℕ) (k : Mode) (x : Point) :
    Synthesis.basis k (dilate n x) = Synthesis.basis (freq n k) x := by
  suffices Constant.angle k (dilate n x) = Constant.angle (freq n k) x by
    simp only [Synthesis.basis, Function.comp_apply, this]
  simp [Constant.angle_apply, dilate_apply, freq]
  ring

/-- Orthogonality computes every coefficient of the pulled-back field.
Termwise integration is justified by absolute convergence of the original
Fourier series. -/
theorem fourier_dilate (hf : SmoothPeriodic f) (n : ℕ) (p : Mode) :
    fourier (f ∘ dilate n) p =
      ∑' k : Mode, fourier f k * (if freq n k = p then (1 : ℂ) else 0) := by
  let F := fun (k : Mode) (x : Point) =>
    fourier f k * Synthesis.basis (freq n k) x * Shift.phase p x
  have hi (k : Mode) : IntegrableOn (F k) cell :=
    ((continuous_const.mul (Synthesis.basis_smooth (freq n k)).continuous).mul
      (Shift.continuous_phase p)).continuousOn.integrableOn_compact isCompact_Icc
  have hnorm (k : Mode) (x : Point) : ‖F k x‖ = ‖fourier f k‖ := by
    have h' : Shift.phase p x = Synthesis.basis (-p) x := by
      rw [Synthesis.basis_eq, neg_neg]
    simp only [F, h', norm_mul, Synthesis.basis_norm, mul_one]
  have hsum : Summable fun k => ∫ x in cell, ‖F k x‖ := by
    simp_rw [hnorm, setIntegral_const, smul_eq_mul]
    exact (Decay.summable_norm_fourier hf).mul_left _
  have hinv (x : Point) : (f (dilate n x) : ℂ) =
      ∑' k, fourier f k * Synthesis.basis (freq n k) x := by
    have h := Synthesis.realSeries_eq (Synthesis.fourier_symmetric f) (dilate n x)
    simpa only [Synthesis.inversion hf, Synthesis.series, basis_dilate] using h
  change ((2 * π) ^ 2)⁻¹ • (∫ x in cell, (f (dilate n x) : ℂ) * Shift.phase p x) = _
  simp_rw [hinv, ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, Complex.real_smul, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [← Complex.real_smul]
  simp only [F, mul_assoc, integral_const_mul, ← mul_smul_comm, Synthesis.basis_orthogonal]

theorem fourier_inside (hf : SmoothPeriodic f) (hn : 0 < n) (k : Mode) :
    fourier (f ∘ dilate n) (freq n k) = fourier f k := by
  rw [fourier_dilate hf, tsum_eq_single k]
  · simp
  · intro p hp
    simp [show freq n p ≠ freq n k from fun h => hp (freq_inj hn h)]

theorem fourier_outside (hf : SmoothPeriodic f) {p : Mode} (hp : p ∉ range (freq n)) :
    fourier (f ∘ dilate n) p = 0 := by
  rw [fourier_dilate hf]
  have h (k : Mode) : freq n k ≠ p := fun he => hp ⟨k,he⟩
  simp [h]

theorem freq_sq (n : ℕ) (k : Mode) :
    ((freq n k).1 : ℝ)^2 + ((freq n k).2 : ℝ)^2 =
      (n : ℝ)^2 * ((k.1 : ℝ)^2 + (k.2 : ℝ)^2) := by
  simp [freq]
  ring

theorem symbol_dilate (α : ℝ) (hn : 0 < n) (k : Mode) :
    symbol α (freq n k) = (n : ℝ) ^ (α - 2) * symbol α k := by
  by_cases hk : k = 0
  · simp [hk, freq_zero, symbol]
  have hne : freq n k ≠ 0 := fun h => hk (freq_inj hn (h.trans (freq_zero n).symm))
  simp only [symbol, ite_eq_right hne, ite_eq_right hk, freq_sq]
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
  congr 2
  push_cast
  ring

theorem speed_factor (α : ℝ) (hn : 0 < n) :
    (n : ℝ) * (n : ℝ) ^ (α - 2) * (n : ℝ) ^ (-α) = (n : ℝ)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [mul_assoc, ← Real.rpow_add hn', show α - 2 + -α = -2 by ring,
    Real.rpow_neg hn'.le, Real.rpow_two]
  field_simp

theorem law (hn : 0 < n) (hf : SmoothPeriodic f) (hv : ContDiff ℝ ∞ v)
    (hp : Periodic v) (hl : VelocityLaw α f v) :
    VelocityLaw α (datum α n f) (speed n v) := by
  have h₁ : SmoothPeriodic (fun x => (v x).1) :=
    ⟨hv.fst, fun x k => congrArg Prod.fst (hp x k)⟩
  have h₂ : SmoothPeriodic (fun x => (v x).2) :=
    ⟨hv.snd, fun x k => congrArg Prod.snd (hp x k)⟩
  intro p
  change fourier ((n : ℝ)⁻¹ • ((fun x => (v x).1) ∘ dilate n)) p = _ ∧
    fourier ((n : ℝ)⁻¹ • ((fun x => (v x).2) ∘ dilate n)) p = _
  simp only [datum, Rescale.fourier_smul]
  by_cases h : p ∈ range (freq n)
  · obtain ⟨k, rfl⟩ := h
    rw [fourier_inside h₁ hn, fourier_inside h₂ hn, fourier_inside hf hn,
      (hl k).1, (hl k).2, symbol_dilate α hn]
    have hs := congrArg (fun x : ℝ => (x : ℂ)) (speed_factor α hn)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hs
    rw [← hs]
    simp only [freq, Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul]
    constructor <;> ring
  · simp only [fourier_outside h₁ h, fourier_outside h₂ h, fourier_outside hf h, mul_zero,
      and_self]

theorem derivative (α : ℝ) (n : ℕ) (hf : SmoothPeriodic f) (x z : Point) :
    fderiv ℝ (datum α n f) x z =
      (n : ℝ)^(-α) * fderiv ℝ f (dilate n x) (dilate n z) := by
  rw [datum, fderiv_const_smul_field, Pi.smul_apply,
    ((hf.1.differentiable (by simp) (dilate n x)).hasFDerivAt.comp x
      (dilate n).hasFDerivAt).fderiv]
  rfl

/-- The transformed scalar and velocity satisfy the original closed
problem, including both one-sided time derivative requirements. -/
theorem solves (hn : 0 < n) (h : Solves α f T θ u) :
    Solves α (datum α n f) T (fun t => datum α n (θ t)) (fun t => speed n (u t)) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ × Point → ℝ × Point := fun p => (p.1, dilate n p.2)
  have hg : ContDiff ℝ ∞ g :=
    contDiff_fst.prodMk ((dilate n).contDiff.comp contDiff_snd)
  have hm : MapsTo g (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun _ h' => ⟨h'.1, mem_univ _⟩
  refine ⟨h.positive, by rw [h.initial],
    (h.smooth.comp hg.contDiffOn hm).const_smul ((n : ℝ)^(-α)),
    (h.velocitySmooth.comp hg.contDiffOn hm).const_smul ((n : ℝ)⁻¹),
    fun _ ht => (regular α n (Lifetime.slice h ht)).2, ?_, ?_, ?_⟩
  · intro t ht x k
    exact congrArg ((n : ℝ)⁻¹ • ·) (periodic (h.velocityPeriodic t ht) n x k)
  · intro t ht
    have hd : ContDiff ℝ ∞ (u t) := h.velocitySmooth.comp_contDiff
      ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
    exact law hn (Lifetime.slice h ht) hd (h.velocityPeriodic t ht) (h.law t ht)
  · intro t ht x
    have hv : dilate n (speed n (u t) x) = u t (dilate n x) :=
      smul_inv_smul₀ hp.ne' _
    rw [derivative α n (Lifetime.slice h ht), hv, ← mul_neg]
    exact (h.transport t ht (dilate n x)).const_mul ((n : ℝ)^(-α))

theorem gradSize_eq (α : ℝ) (n : ℕ) (hf : SmoothPeriodic f) (x : Point) :
    gradSize (datum α n f) x =
      ((n : ℝ)^(-α) * n) * gradSize f (dilate n x) := by
  have he (z : Point) : fderiv ℝ (datum α n f) x z =
      ((n : ℝ)^(-α) * n) * fderiv ℝ f (dilate n x) z := by
    rw [derivative α n hf, dilate_apply n z, map_smul, smul_eq_mul, mul_assoc]
  simp only [gradSize, he, mul_pow]
  rw [← mul_add, ← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem gradSup_le (hα : α < 1) (hn : 0 < n) (hf : SmoothPeriodic f) :
    gradSup f ≤ gradSup (datum α n f) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hscale : 1 ≤ (n : ℝ)^(-α) * n := by
    rw [← Real.rpow_add_one hn'.ne']
    exact Real.one_le_rpow h1 (by linarith)
  refine iSup₂_le fun x _ => ?_
  let y := (n : ℝ)⁻¹ • x
  obtain ⟨z, hz, k, hk⟩ := Quotient.exists_cell y
  have he : gradSize (datum α n f) y = gradSize (datum α n f) z := by
    rw [hk, Quotient.periodic_gradSize (regular α n hf).2]
  refine le_trans ?_ (Gradient.gradSize_le _ hz)
  rw [← he, gradSize_eq α n hf, show dilate n y = x from smul_inv_smul₀ hn'.ne' _]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Gradient.gradSize_nonneg _ _) hscale)

/-- Lifetime equality for the replicated datum, proved from the actual
closed solution transformation and uniqueness. -/
theorem lifetime_eq (hα : 0 < α) (hu : α < 1) (hn : 0 < n) (hf : SmoothPeriodic f) :
    lifetime α (datum α n f) = lifetime α f := by
  apply le_antisymm
  · by_contra! hlt
    have hfin := ne_top_of_lt hlt
    let P := (lifetime α f).toReal
    have hp : ENNReal.ofReal P = lifetime α f := ENNReal.ofReal_toReal hfin
    obtain ⟨θ, u, hm, hd⟩ := LocalTheory.local_theory hα hu f hf
    obtain ⟨ψ, v, hm', _⟩ := LocalTheory.local_theory hα hu _ (regular α n hf)
    have hp' : 0 < P := ENNReal.ofReal_pos.mp (hp.symm ▸ hm.positive)
    have hs := hm'.solves P hp' (hp.trans_lt hlt)
    have hle : (∫⁻ t in Ico 0 P, gradSup (θ t)) ≤ ∫⁻ t in Ico 0 P, gradSup (ψ t) := by
      refine setLIntegral_mono' measurableSet_Ico ?_
      intro t ht
      have ht' : t ∈ Gradient.times α f := (Gradient.times_eq hp.symm hp').symm ▸ ht
      obtain ⟨R, hr, hr'⟩ := Gradient.longer_closed hm ht'
      have htR : t ∈ Icc 0 R := ⟨ht.1, hr.le⟩
      have eq := (hm'.unique _ _ _ (solves hn hr')).1 htR
      rw [← eq]
      exact gradSup_le hu hn (Lifetime.slice hr' htR)
    exact (Gradient.closed_lintegral_ne_top hs) (top_unique ((hd P hp.symm).symm.trans_le hle))
  · unfold lifetime
    exact iSup₂_le fun S hS => by
      obtain ⟨θ, u, hs⟩ := hS
      exact Lifetime.closed_le_lifetime ⟨_, _, solves hn hs⟩

theorem fourier_data (α : ℝ) (hn : 0 < n) (hf : SmoothPeriodic f) (k : Mode) :
    fourier (datum α n f) (freq n k) = (((n : ℝ)^(-α) : ℝ) : ℂ) * fourier f k := by
  rw [datum, Rescale.fourier_smul, fourier_inside hf hn]

theorem fourier_data_zero (α : ℝ) (hf : SmoothPeriodic f) {k : Mode}
    (hk : k ∉ range (freq n)) : fourier (datum α n f) k = 0 := by
  rw [datum, Rescale.fourier_smul, fourier_outside hf hk, mul_zero]

/-- All modes of Euclidean length strictly below the covering degree
vanish, including zero when the original mean is zero. -/
theorem gap (α : ℝ) (hf : SmoothPeriodic f) (hm : mean f = 0) (hK : 0 < K)
    (hn : K < n) (p : Mode) (hp : (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ K ^ 2) :
    fourier (datum α n f) p = 0 := by
  by_cases h : p ∈ range (freq n)
  · obtain ⟨k, rfl⟩ := h
    have hn' : 0 < n := by exact_mod_cast hK.trans hn
    have hk : k = 0 := by
      by_contra hne
      rw [freq_sq] at hp
      have hlt : K ^ 2 < (n : ℝ) ^ 2 := by nlinarith
      exact (not_le.mpr hlt) ((le_mul_of_one_le_right (sq_nonneg _)
        (Decay.wavelength_lower hne)).trans hp)
    rw [fourier_data α hn' hf, hk, FourierUnique.fourier_zero, hm, Complex.ofReal_zero, mul_zero]
  · exact fourier_data_zero α hf h

theorem mean_zero (α : ℝ) (hf : SmoothPeriodic f) (hm : mean f = 0) (hn : 0 < n) :
    mean (datum α n f) = 0 := by
  have h := fourier_data α hn hf 0
  rw [freq_zero, FourierUnique.fourier_zero, FourierUnique.fourier_zero, hm,
    Complex.ofReal_zero, mul_zero] at h
  exact_mod_cast h

theorem flat (α : ℝ) (n : ℕ) (hf : Datum f) {x : Point}
    (hx : (n : ℝ) • x ∈ range lattice) (j : ℕ) (hj : 0 < j) :
    iteratedFDeriv ℝ j (datum α n f) x = 0 := by
  obtain ⟨k, hk⟩ := hx
  have hflat : iteratedFDeriv ℝ j f (dilate n x) = 0 := by
    rw [dilate_apply, ← hk, ← zero_add (lattice k), Quotient.periodic_iterated hf.regular.2,
      hf.flat j hj]
  have hd : ContDiffAt ℝ j (f ∘ dilate n) x :=
    ((hf.regular.1.comp_continuousLinearMap (g := dilate n)).of_le (by simp)).contDiffAt
  rw [datum, iteratedFDeriv_const_smul_apply hd,
    (dilate n).iteratedFDeriv_comp_right hf.regular.1 x (by simp), hflat]
  ext
  simp

theorem peaks (α : ℝ) (hn : 0 < n) (hf : Datum f) (x : Point) :
    ((n : ℝ) • x ∈ range lattice → datum α n f x = datum α n f 0 ∧
      ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j (datum α n f) x = 0) ∧
    ((n : ℝ) • x ∉ range lattice → datum α n f x < datum α n f 0) := by
  constructor
  · intro hx
    refine ⟨?_, flat α n hf hx⟩
    obtain ⟨k, hk⟩ := hx
    simp only [datum, Pi.smul_apply, Function.comp_apply, map_zero, dilate_apply, ← hk]
    rw [← zero_add (lattice k), hf.regular.2]
  · intro hx
    simp only [datum, Pi.smul_apply, Function.comp_apply, map_zero, dilate_apply, smul_eq_mul]
    exact mul_lt_mul_of_pos_left (hf.strict _ hx) (by positivity)

/-- The covering scales the H^s energy by at most n^(2(max(s,0) - α))
relative to the H¹ energy of the original smooth datum. -/
theorem energy_bound (hα : 0 < α) (hu : α < 1) (hs : s < α) (hn : 0 < n)
    (hf : SmoothPeriodic f) (k : Mode) :
    energy s (datum α n f) (freq n k) ≤ (n : ℝ)^(-(2*(α-max s 0))) *
      (Decay.sobolevWeight 1 k * ‖fourier f k‖^2) := by
  let W : Mode → ℝ := fun p => 1 + (p.1 : ℝ)^2 + (p.2 : ℝ)^2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw (p : Mode) : 1 ≤ W p := by unfold W; linarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  have hw' (p : Mode) : 0 ≤ W p := zero_le_one.trans (hw p)
  have hsize : W (freq n k) ≤ (n : ℝ)^2 * W k := by
    unfold W
    rw [add_assoc, freq_sq, add_assoc, mul_add _ 1 _, mul_one]
    exact add_le_add_left (by nlinarith) _
  have hr : max s 0 < α := max_lt hs hα
  have hweight : W (freq n k)^s ≤ (n : ℝ)^(2 * max s 0) * W k := by
    refine (Real.rpow_le_rpow_of_exponent_le (hw _) (le_max_left s 0)).trans ?_
    refine (Real.rpow_le_rpow (hw' _) hsize (le_max_right s 0)).trans ?_
    rw [Real.mul_rpow (sq_nonneg _) (hw' _), ← Real.rpow_natCast_mul hn'.le]
    push_cast
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (hw k)
      (hr.trans hu).le).trans_eq (Real.rpow_one _)) (by positivity)
  have hscale : (n : ℝ)^(2 * max s 0) * ((n : ℝ)^(-α))^2 = (n : ℝ)^(-(2*(α-max s 0))) := by
    rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  rw [energy, fourier_data α hn hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hn'.le _), mul_pow, Decay.sobolevWeight, pow_one]
  refine (mul_le_mul_of_nonneg_right hweight (by positivity)).trans_eq ?_
  rw [← hscale]
  unfold W
  ring

def reference (f : Field) : ℝ :=
  ∑' k : Mode, Decay.sobolevWeight 1 k * ‖fourier f k‖ ^ 2

theorem energy_sum (hα : 0 < α) (hu : α < 1) (hs : s < α) (hn : 0 < n)
    (hf : SmoothPeriodic f) :
    Summable (energy s (datum α n f)) ∧
      (∑' k, energy s (datum α n f) k) ≤ (n : ℝ)^(-(2*(α-max s 0))) * reference f := by
  let E := energy s (datum α n f)
  have hz : ∀ k ∉ range (freq n), E k = 0 := by
    intro k hk
    simp [E, energy, fourier_data_zero α hf hk]
  have hb := (Decay.summable_sobolev hf 1).mul_left ((n : ℝ)^(-(2*(α-max s 0))))
  have hsum : Summable (E ∘ freq n) :=
    hb.of_nonneg_of_le (fun k => by simp only [Function.comp_apply,E,energy]; positivity)
      (energy_bound hα hu hs hn hf)
  have he := ((freq_inj hn).hasSum_iff (f := E) hz).mp hsum.hasSum
  exact ⟨he.summable, he.tsum_eq.trans_le
    ((hsum.tsum_le_tsum (energy_bound hα hu hs hn hf) hb).trans_eq tsum_mul_left)⟩


theorem sup_bound (hf : SmoothPeriodic f) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := Gradient.cell_compact.exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨z, hz, k, rfl⟩ := Quotient.exists_cell x
  rw [hf.2, ← Real.norm_eq_abs]
  exact hC z hz

theorem small_factor (C : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ)^(-α) * C) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, zero_mul] using h.mul_const C

theorem of_prescribed (h : PrescribedStatement) : Statement := by
  intro α hα hu s hs T ε K hT hε hK
  obtain ⟨f, hf, _, hl, _⟩ := h α hα hu T hT
  obtain ⟨C, hC⟩ := sup_bound hf.regular
  have hk : ∀ᶠ n : ℕ in atTop, K < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K)
  have hr : 0 < 2 * (α - max s 0) :=
    mul_pos (by norm_num) (sub_pos.mpr (max_lt hs hα))
  have harea : 0 < (2 * Real.pi)^2 := by positivity
  obtain ⟨n, hk, hC', he⟩ := (hk.and (((small_factor C hα).eventually_lt_const hε).and
    ((small_factor (reference f) hr).eventually_lt_const (div_pos (sq_pos_of_pos hε) harea)))).exists
  have hn : 0 < n := by exact_mod_cast hK.trans hk
  have hreg := regular α n hf.regular
  have hl' := (lifetime_eq hα hu hn hf.regular).trans hl
  obtain ⟨θ, u, hm, hd⟩ := LocalTheory.local_theory hα hu _ hreg
  obtain ⟨hsum, hle⟩ := energy_sum hα hu hs hn hf.regular
  refine ⟨datum α n f, hreg, mean_zero α hf.regular hf.mean_zero hn, ?_,
    ⟨_, hC', ?_⟩, hsum, (lt_div_iff₀' harea).mp (hle.trans_lt he), gap α hf.regular hf.mean_zero hK hk,
    ⟨n, hk, peaks α hn hf⟩, hl', θ, u, hm, hd T hl'⟩
  · intro x
    simp only [datum, Pi.smul_apply, Function.comp_apply, map_neg, hf.even]
  · intro x
    simp only [datum, Pi.smul_apply, Function.comp_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-α))]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)


end Gsqg.Replica
