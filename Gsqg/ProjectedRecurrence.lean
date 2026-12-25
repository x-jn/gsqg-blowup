module

public import Gsqg.WaveOrientation
public import Gsqg.WaveMultilinear
public import Gsqg.WavePhysical

@[expose] public section

/-!
# The growing component and the two changes of seed (Remark 3.19(i))

We pull the growing energy projection back to the closed-face jets. The
normalization of the seed, the minus sign in the first row and the factor
i times the physical frequency in the recurrence are all retained.
-/

noncomputable section
open scoped Gsqg.GraphFront
namespace Gsqg.ProjectedRecurrence

open Weighted (Front both H)
open WeightedProjection (proj)
open WaveCone (Frozen)
open WaveResolvent (Space Bounds)
open GraphEnergy (iota)
open WaveAssembly (normal)
open WaveCoefficients (Coeff Q Formal seed)
open Multilinear (phase)

variable {F : Front} {α f μ K G : ℝ} {ha : 0 < α} {h1 : α < 1}
  {z : H F × H F} {m n : ℕ}

section Projection

variable (g : Frozen F ha h1 f μ K G z)

/-- P₊ on the actual jet, with the coefficient referred to the C⁰-normalized e₊. -/
def project (u : Space F m) :=
  (WeightedProjection.coeff F z μ (iota F m u) * (normal g : ℂ)) • WaveAssembly.seed g m

theorem image (u : Space F m) :
    iota F m (project g u) = proj F z μ (iota F m u) := by
  rw [project, map_smul, WaveAssembly.seed_image,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    smul_smul, Complex.ofReal_inv,
    mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr (WaveOrientation.normal_pos g).ne'),
    WeightedProjection.proj_apply]

theorem idempotent (u : Space F m) : project g (project g u) = project g u := by
  apply GraphEnergy.iota_injective F m
  rw [image, image]
  exact (WaveOrientation.range g.eigen g.pos g.group
    (WeightedGroup.proj_eigen F _ g.eigen _)).symm

theorem projected_seed (m : ℕ) :
    project g (WaveAssembly.seed g m) = WaveAssembly.seed g m := by
  apply GraphEnergy.iota_injective F m
  rw [image, WaveAssembly.seed_image,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  apply Eq.symm
  apply WaveOrientation.range g.eigen g.pos g.group
  rw [map_smul, WeightedGroup.mode_eigen F _ g.eigen, smul_comm]

variable {a : ℤ → Space F m} {Z : Coeff (Space F m)} {D : WaveCoefficients.Forms (Space F m)}
  (hf : 0 < f) (hz : Formal f (WaveSpectrum.family F ha h1 m f μ) D a Z)

include hf hz in
/-- Formula in 3.19(i), with h = f μ. No assumption on a projected higher
coefficient and no replacement of the nonlinear source by its complement. -/
theorem projected (hn : 2 ≤ n) :
    project g (Z n 1) =
      (Complex.I * (f : ℂ) / (((n:ℂ)-1) * ((f*μ:ℝ):ℂ))) • project g (Q D Z n 1) := by
  have hk : (Dispersion.input ha h1 (le_refl 0) f).κ = f := ite_eq_left hf
  have h := congrArg (fun u => proj F z μ (iota F m u)) (hz.equation n (by omega) 1 one_ne_zero)
  simp only [WaveSpectrum.family, WaveCoefficients.factor, Int.cast_one, mul_one,
    WaveResolvent.pencil_apply, WaveResolvent.linear, ite_eq_left hf, map_sub, map_smul,
    GraphEnergy.iota_generator F m ⟨α,f,0,ha,h1,hf,le_rfl⟩,
    ← WaveContinuous.physical_input ha h1 hf, WeightedGroup.proj_comm F _ g.eigen,
    WeightedGroup.proj_eigen F _ g.eigen, hk, Complex.ofReal_mul, Complex.ofReal_natCast] at h
  rw [← sub_smul, show (n:ℂ) * ((f:ℂ) * μ) - f * μ =
      ((n:ℂ)-1) * ((f:ℂ) * μ) by ring] at h
  have hn' : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hd := mul_ne_zero hn' (mul_ne_zero (Complex.ofReal_ne_zero.mpr hf.ne')
    (Complex.ofReal_ne_zero.mpr g.pos.ne'))
  apply GraphEnergy.iota_injective F m
  rw [image, map_smul, image, Complex.ofReal_mul, div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hd]

include hf hz in
/-- A zero normalization is compatible precisely when the projected forcing
already vanishes. In particular a nonzero such forcing rules it out. -/
theorem projected_zero_iff (hn : 2 ≤ n) :
    project g (Z n 1) = 0 ↔ project g (Q D Z n 1) = 0 := by
  have hn' : (n:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hv := div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hf.ne'))
    (mul_ne_zero hn' (Complex.ofReal_ne_zero.mpr (mul_pos hf g.pos).ne'))
  rw [projected g hf hz hn, smul_eq_zero, or_iff_right hv]

end Projection

variable {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {hm : 1 ≤ m}
  {C : ℝ} {M : ℕ → ℝ} {Z : Coeff (Space F m)}

/-- Even orders never force a nonzero fundamental. This is why the
statement about the normalization does not assert nonvanishing for every n. -/
theorem even_zero {v w : Space F m} (b : Bounds F ha h1 f μ C M)
    (hz : Formal f (WaveSpectrum.family F ha h1 m f μ)
      (WaveKernel.forms F he ha h1 f hl m hm) (seed v w) Z) (hn : Even n) :
    Z n 1 = 0 := by
  by_contra hx
  have h := (hz.frequency (WaveSpectrum.invertible_tail F ha h1 b m)
    (WaveKernel.adds F he ha h1 f hl m hm) n 1 hx).2.2
  obtain ⟨p,hp⟩ := hn
  omega

section Identification

open WeightedConjugacy (block)
open WeightedGroup (S)

/-- Uniqueness among bounded projections commuting with the frozen
generator onto its growing eigenspace. Thus using the explicit pair
projection in this calculation does not select an arbitrary complement. -/
theorem projection_unique {P : WeightedBlock.Data} (hp : WeightedBlock.RealPair F P μ z)
    (hμ : 0 < μ) (hg : WeightedGroup.Growth F P z μ G)
    (L : Weighted.Pair F →L[ℂ] Weighted.Pair F)
    (hc : ∀ v, L (block F P v) = block F P (L v))
    (he : ∀ v, block F P (L v) = ((P.κ*μ : ℝ) : ℂ) • L v)
    (hf : ∀ v, block F P v = ((P.κ*μ : ℝ) : ℂ) • v → L v = v) :
    L = proj F z μ := by
  apply ContinuousLinearMap.ext
  intro v
  let x := v - proj F z μ v
  let a := P.κ*μ
  have ha : 0 < a := mul_pos P.hk hμ
  let R := ‖L‖ * ((G + ‖proj F z (-μ)‖) * ‖v‖)
  have h (t : ℝ) (ht : 0 ≤ t) : Real.exp (a*t) * ‖L x‖ ≤ R := by
    have hb : ‖L (S F P t x)‖ ≤ R := by
      have hx : S F P t x = (S F P t ∘L (1 - proj F z μ)) v := rfl
      rw [hx]
      refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hg.forward t).trans ?_) (norm_nonneg v))) (norm_nonneg _))
      have hsmall : Real.exp (-(P.κ*μ*t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ht))
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hsmall)
    rw [WeightedGroup.S_comm F P L hc, WeightedGroup.mode_evolve F P (he x),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    exact hb
  by_contra hne
  have hx : 0 < ‖L x‖ := by
    rw [norm_pos_iff, show x = v - proj F z μ v from rfl, map_sub,
      hf _ (WeightedGroup.proj_eigen F P hp v)]
    exact sub_ne_zero.mpr hne
  let t := max 0 (R / ‖L x‖ / a)
  have hlo : R ≤ a*t*‖L x‖ := by
    rw [← div_le_iff₀ hx, mul_comm a, ← div_le_iff₀ ha]
    exact le_max_right ..
  have hhi := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*t)) hx.le).trans
    (h t (le_max_left ..))
  rw [add_mul, one_mul] at hhi
  exact (lt_add_of_pos_right _ hx).not_ge (hhi.trans hlo)

end Identification

section Transformation

/-- The phase is measured in x on the 2π-periodic cylinder, not the
rescaled argument f x. -/
def multiplier (t x₀ : ℝ) (n : ℕ) (k : ℤ) : ℂ :=
  (t:ℂ)^n * phase (k*x₀)

def changeSeed (t x₀ : ℝ) (a : ℤ → Space F m) (k : ℤ) :=
  multiplier t x₀ 1 k • a k

def changeWave (t x₀ : ℝ) (Z : Coeff (Space F m)) : Coeff (Space F m) :=
  fun n k => multiplier t x₀ n k • Z n k

variable (t x₀ : ℝ)

theorem multiplier_prod {i : ℕ} {ν : Fin i → Fin n} {p : Fin i → ℤ} {k : ℤ}
    (hν : ν ∈ WaveCoefficients.parts n i) (hp : ∑ j, p j = k) :
    ∏ j, multiplier t x₀ (ν j).val (p j) = multiplier t x₀ n k := by
  have hs : ∑ j, (p j:ℝ) = (k:ℝ) := by exact_mod_cast hp
  simp only [multiplier, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    (Finset.mem_filter.mp hν).2.2, ← Multilinear.phase_sum, hs]

/-- The exact multilinear integral has the correct complex covariance
even though the differential equation uses a real Banach space. -/
theorem source_change (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hl : 0 ≤ f)
    (hm : 1 ≤ m) (Z : Coeff (Space F m)) (n : ℕ) (k : ℤ) :
    Q (WaveKernel.forms F he ha h1 f hl m hm) (changeWave t x₀ Z) n k =
      multiplier t x₀ n k • Q (WaveKernel.forms F he ha h1 f hl m hm) Z n k := by
  rw [WaveCoefficients.Q_eq, WaveCoefficients.Q_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  unfold WaveKernel.forms WaveCoefficients.atomic
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro p
  split
  · rename_i hp
    have eq := (WaveKernel.atomLinear F he ha h1 f hl m hm i (Finset.mem_Icc.mp hi).1 p).map_smul_univ
      (fun j => multiplier t x₀ (ν j).val (p j)) (fun j => Z (ν j).val (p j))
    simp only [WaveKernel.atomLinear_apply, RingHom.id_apply, multiplier_prod t x₀ hν hp] at eq
    exact eq
  · rw [smul_zero]

private theorem operator_smul (ha : 0 < α) (h1 : α < 1) {κ : ℝ} (hk : 0 < κ)
    (c : ℂ) (u : Space F m) :
    GraphFront.graphOperator F ha h1 m κ 0 (c • u) =
      c • GraphFront.graphOperator F ha h1 m κ 0 u := by
  apply GraphEnergy.iota_injective F m
  rw [map_smul (iota F m), GraphEnergy.iota_generator F m ⟨α,κ,0,ha,h1,hk,le_rfl⟩,
    GraphEnergy.iota_generator F m ⟨α,κ,0,ha,h1,hk,le_rfl⟩, map_smul, map_smul]

theorem pencil_smul (ha : 0 < α) (h1 : α < 1) {κ : ℝ} (hk : κ ≠ 0)
    (r : ℝ) (c : ℂ) (u : Space F m) :
    WaveResolvent.pencil F ha h1 m κ r (c • u) =
      c • WaveResolvent.pencil F ha h1 m κ r u := by
  rw [WaveResolvent.pencil_apply, WaveResolvent.pencil_apply, smul_sub, smul_comm]
  unfold WaveResolvent.linear
  split
  · rename_i hp
    rw [operator_smul ha h1 hp]
  · rename_i hn
    have neg (w : Space F m) : (-GraphFront.graphOperator F ha h1 m (-κ) 0) w =
        -GraphFront.graphOperator F ha h1 m (-κ) 0 w := rfl
    rw [neg, neg, operator_smul ha h1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hk)), smul_neg]

variable {a : ℤ → Space F m} (hf : 0 < f)
  (hz : Formal f (WaveSpectrum.family F ha h1 m f μ)
    (WaveKernel.forms F he ha h1 f hl m hm) a Z)

include hf hz in
theorem changed_formal :
    Formal f (WaveSpectrum.family F ha h1 m f μ)
      (WaveKernel.forms F he ha h1 f hl m hm) (changeSeed t x₀ a) (changeWave t x₀ Z) where
  start := by funext k; simp [changeWave, hz.start]
  first := by funext k; rw [changeWave, changeSeed, hz.first]
  mean n := by rw [changeWave, hz.mean, smul_zero]
  equation n hn k hk := by
    rw [source_change, changeWave, WaveSpectrum.family, pencil_smul ha h1
      (mul_ne_zero hf.ne' (by exact_mod_cast hk)), ← WaveSpectrum.family,
      hz.equation n hn k hk, smul_comm]

include hf hz in
theorem changed_unique (b : Bounds F ha h1 f μ C M) :
    ∃! V, Formal f (WaveSpectrum.family F ha h1 m f μ)
      (WaveKernel.forms F he ha h1 f hl m hm) (changeSeed t x₀ a) V := by
  have h := changed_formal t x₀ hf hz
  exact ⟨_, h, fun _ hw => hw.unique h (WaveSpectrum.invertible_tail F ha h1 b m)⟩


private theorem phase_add (k : ℤ) (x : ℝ) :
    phase (k*(x+x₀)) = phase (k*x) * phase (k*x₀) := by
  simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]

/-- Equality of physical Fourier rows at every order, including n = 1. -/
theorem changed_row (Z : Coeff (Space F m)) (n : ℕ) (x y : ℝ) :
    WaveSymmetry.row F m (changeWave t x₀ Z) n x y =
      (t:ℂ)^n * WaveSymmetry.row F m Z n (x+x₀) y := by
  unfold WaveSymmetry.row
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [changeWave, multiplier, WaveKernel.value, map_smul, VerticalJet.rep_smul,
    Pi.smul_apply, smul_eq_mul, phase_add]
  ring

private theorem changed_term (Z : Coeff (Space F m)) (r : ℝ) (k : ℤ) (n : ℕ) :
    r^n • changeWave t x₀ Z n k = phase (k*x₀) • ((t*r)^n • Z n k) := by
  simp only [changeWave, multiplier, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, smul_smul]
  congr 1
  ring

theorem changed_hasSum (Z : Coeff (Space F m)) (r : ℝ) (k : ℤ) {u : Space F m}
    (h : HasSum (fun n => (t*r)^n • Z n k) u) :
    HasSum (fun n => r^n • changeWave t x₀ Z n k) (phase (k*x₀) • u) := by
  simp_rw [changed_term]
  exact h.const_smul _

theorem changed_series (Z : Coeff (Space F m)) (r : ℝ) (k : ℤ) :
    WaveSummation.series (changeWave t x₀ Z) r k =
      phase (k*x₀) • WaveSummation.series Z (t*r) k := by
  unfold WaveSummation.series
  simp_rw [changed_term, tsum_const_smul'']

/-- Exact translation of the physical sum. Coefficients are transformed
before the horizontal synthesis, so no sums have been interchanged. -/
theorem changed_wave (Z : Coeff (Space F 1)) (r x : ℝ) (y : VerticalJet.domain F.ε) :
    WavePhysical.wave (changeWave t x₀ Z) r x y = WavePhysical.wave Z (t*r) (x+x₀) y := by
  unfold WavePhysical.wave WavePhysical.synth
  apply tsum_congr
  intro k
  rw [changed_series, map_smul, smul_eq_mul, phase_add, mul_assoc]

end Transformation

section Consequences

/-- The canonical oriented data of the frozen problem give a unique
formal wave. The seed has nonzero projection with sign −e₊ at k=1. -/
theorem oriented (g : Frozen F ha h1 f μ K G z) (hf : 0 < f)
    (he : F.ε ≤ 1/10) (b : Bounds F ha h1 f μ C M) (hm : 1 ≤ m) :
    let D := WaveKernel.forms F he ha h1 f hf.le m hm
    let e := WaveAssembly.seed g m
    let a := seed e (GraphNegative.jet (both F) m e)
    let L := WaveSpectrum.family F ha h1 m f μ
    ∃ Z, Formal f L D a Z ∧ (∀ V, Formal f L D a V → V = Z) ∧
      project g (Z 1 1) = -e ∧ project g (Z 1 1) ≠ 0 ∧
      (∀ n ≥ 2, project g (Z n 1) =
        (Complex.I * (f : ℂ) / (((n:ℂ)-1) * ((f*μ:ℝ):ℂ))) • project g (Q D Z n 1)) ∧
      (∀ t x₀ : ℝ, ∀ V, Formal f L D (changeSeed t x₀ a) V → V = changeWave t x₀ Z) := by
  intro D e a L
  obtain ⟨Z,hz,hu⟩ := WaveOrientation.formal g hf (b := b) (hε := he) hm
  have hs : project g (Z 1 1) = -e := by
    rw [hz.first]
    change project g (-WaveAssembly.seed g m) = -WaveAssembly.seed g m
    rw [project, map_neg, map_neg, neg_mul, neg_smul]
    exact congrArg Neg.neg (projected_seed g m)
  have hn : e ≠ 0 := by
    intro h
    have hv := WaveAssembly.seed_image g m
    change iota F m e = _ at hv
    rw [h, map_zero] at hv
    exact (smul_ne_zero (inv_ne_zero (WaveOrientation.normal_pos g).ne')
      (WaveOrientation.mode_nonzero g.eigen)) hv.symm
  exact ⟨Z,hz,hu,hs,by rw [hs]; exact neg_ne_zero.mpr hn,fun _ h => projected g hf hz h,
    fun t x₀ V hV => hV.unique (changed_formal t x₀ hf hz)
      (WaveSpectrum.invertible_tail F ha h1 b m)⟩

/-- A seed t Z₁(x+x₀) yields the convergent physical series Z(t r,x+x₀).
The radius condition is exactly the one for the argument t r. -/
theorem physical {v : Space F 1} {Z V : Coeff (Space F 1)}
    {H D R t r : ℝ} (s : WaveTame.Solution F he ha h1 f μ hl v Z)
    (b : Bounds F ha h1 f μ C M) (hf : 0 < f) (hh : f ≤ H)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (WaveRadius.radius D * μ))
    (ht : 0 < t) (hr : r ∈ Set.Icc 0 (R/t)) (x₀ : ℝ)
    (hv : Formal f (WaveSpectrum.family F ha h1 1 f μ)
      (WaveKernel.forms F he ha h1 f hl 1 le_rfl)
      (changeSeed t x₀ (seed v (GraphNegative.jet (both F) 1 v))) V)
    (x : ℝ) (y : VerticalJet.domain F.ε) :
    WaveSymmetry.row F 1 V 1 x y = (t:ℂ) * WaveSymmetry.row F 1 Z 1 (x+x₀) y ∧
    HasSum (fun n : ℕ => r^n • WaveSymmetry.row F 1 V n x y)
      (WavePhysical.wave Z (t*r) (x+x₀) y) ∧
    WavePhysical.wave V r x y = WavePhysical.wave Z (t*r) (x+x₀) y := by
  have htr : t*r ∈ Set.Icc 0 R :=
    ⟨mul_nonneg ht.le hr.1, (mul_comm t r).trans_le ((le_div_iff₀ ht).mp hr.2)⟩
  have heq := hv.unique (changed_formal t x₀ hf s.formal)
    (WaveSpectrum.invertible_tail F ha h1 b 1)
  subst V
  refine ⟨by rw [changed_row, pow_one], ?_, changed_wave t x₀ Z r x y⟩
  apply (WavePhysical.wave_sum s b hh hd hμ hR hf (t*r) htr (x+x₀) y).congr_fun
  intro n
  rw [changed_row]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow]
  ring

end Consequences

section Summed

/-- The exact summed amplitude remainder. The source is the *full*
nonlinear forcing at every degree. In particular the scalar cubic
model of part (ii) is not inferred from this identity. -/
theorem projected_sum (g : Frozen F ha h1 f μ K G z) {Z : Coeff (Space F 1)}
    {H D R r : ℝ} (s : WaveTame.Solution F he ha h1 f μ hl (WaveAssembly.seed g 1) Z)
    (b : Bounds F ha h1 f μ C M) (hf : 0 < f) (hh : f ≤ H)
    (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (WaveRadius.radius D * μ))
    (hr : r ∈ Set.Icc 0 R) :
    let D₀ := WaveKernel.forms F he ha h1 f hl 1 le_rfl
    HasSum (fun j : ℕ => r^(j+2) •
      ((Complex.I * (f : ℂ) / ((((j+2 : ℕ):ℂ)-1) * ((f*μ:ℝ):ℂ))) •
        project g (Q D₀ Z (j+2) 1)))
      (project g (WaveSummation.series Z r 1) + r • WaveAssembly.seed g 1) := by
  intro D₀
  let P : Space F 1 →L[ℝ] Space F 1 :=
    (((WeightedProjection.coeff F z μ ∘L iota F 1).smulRight
      ((normal g : ℂ) • WaveAssembly.seed g 1))).restrictScalars ℝ
  have hp (u : Space F 1) : P u = project g u := by
    change WeightedProjection.coeff F z μ (iota F 1 u) •
      ((normal g : ℂ) • WaveAssembly.seed g 1) = _
    rw [smul_smul]
    rfl
  have hs : HasSum (fun j : ℕ => r^j • Z j 1) (WaveSummation.series Z r 1) :=
    (WaveEndpoint.summable_series s b hh hd hμ hR hf 1 r hr).hasSum
  have hs' : HasSum (fun j : ℕ => P (r^j • Z j 1)) (P (WaveSummation.series Z r 1)) := P.hasSum hs
  have ht := (hasSum_nat_add_iff' 2).mpr hs'
  have heq : P (WaveAssembly.seed g 1) = WaveAssembly.seed g 1 :=
    (hp _).trans (projected_seed g 1)
  have hs₁ : Z 1 1 = -WaveAssembly.seed g 1 := by
    rw [s.formal.first]
    simp [seed]
  have hc : ∑ i ∈ Finset.range 2, P (r^i • Z i 1) = -(r • WaveAssembly.seed g 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, s.formal.start, hs₁]
    simp [heq]
  rw [hc, sub_neg_eq_add, hp (WaveSummation.series Z r 1)] at ht
  apply ht.congr_fun
  intro j
  rw [map_smul, hp, projected g hf s.formal (show 2 ≤ j+2 by omega)]

end Summed

end Gsqg.ProjectedRecurrence
