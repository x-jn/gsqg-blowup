module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Gsqg.EvolutionPhysical
public import Gsqg.GraphAC

@[expose] public section

/-!
# The generator and the inhomogeneous initial value problem in (ev:eq)

Both the diagonal pair and the scalar frequency vary. Composing their
joint Lipschitz path with the smooth operation defining the generator
gives Lipschitz continuity in operator norm. No bounds uniform down to
zero frequency are used.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal
open Gsqg.Weighted (Front Pair H)
open Gsqg.GraphEnergy (generator)
open Gsqg.GraphInitial (diagonal diagonal_velocity)

namespace Gsqg.GeneratorLipschitz

variable (F : Front) {α a b : ℝ} (ha : 0 < α) (h1 : α < 1) {κ B : ℝ → ℝ}

theorem operator {K L : ℝ≥0} (hk : ∀ t ∈ Icc a b, 0 < κ t)
    (hb : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hκ : LipschitzOnWith K κ (Icc a b)) (hB : LipschitzOnWith L B (Icc a b)) :
    ∃ N, LipschitzOnWith N (fun t => generator F ha h1 (κ t) (B t)) (Icc a b) := by
  obtain ⟨M,hM⟩ := GraphDissipation.diagonal_lipschitz F ha h1 hk hκ hB
  let J := (Indefinite.flat (H F)).op.restrictScalars ℝ
  let f := fun z : ℝ × (Pair F →L[ℝ] Pair F) => z.1 • ((-Complex.I) • J).comp z.2
  have hf : ContDiff ℝ 1 f := contDiff_fst.smul (contDiff_const.clm_comp contDiff_snd)
  have hp := hκ.prodMk hM
  obtain ⟨N,hN⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hp.continuousOn) hf.locallyLipschitz.locallyLipschitzOn
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      generator F ha h1 (κ t) (B t) = f (κ t,diagonal F ha h1 (κ t) (B t)) := by
    apply ContinuousLinearMap.ext
    intro x
    change generator F ha h1 (κ t) (B t) x =
      κ t • (-Complex.I) • (Indefinite.flat (H F)).op (diagonal F ha h1 (κ t) (B t) x)
    refine (diagonal_velocity F ha h1 (hk t ht) (hb t ht) x).symm.trans ?_
    change (-Complex.I * κ t) •
      (Indefinite.flat (H F)).op (diagonal F ha h1 (κ t) (B t) x) = _
    rw [smul_comm (κ t) (-Complex.I),RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal,mul_smul]
  refine ⟨N * (K ⊔ M),?_⟩
  intro s hs t ht
  dsimp only
  rw [he s hs,he t ht]
  exact (hN.comp hp (mapsTo_image _ _)) hs ht

/-- A single homogeneous propagator on the full time square and unique
absolutely continuous solutions for all Bochner integrable sources and
all initial times, specialized to the actual scaled paths. -/
theorem evolution {T Q C l k : ℝ} {lam : ℝ → ℝ}
    (w : EvolutionPhysical.Slab a T Q C l lam B) (hk : 0 < k) :
    let A := fun t => generator F ha h1 (lam t*k) (B t)
    (∃ N, LipschitzOnWith N A (Icc a 0)) ∧
    (∃ Φ, GraphAC.Propagator A a 0 Φ) ∧
    ∀ g : ℝ → Pair F, IntegrableOn g (Icc a 0) → ∀ s ∈ Icc a 0, ∀ x : Pair F,
      ∃ X, GraphExistence.Solves A g a 0 s x X ∧
        ∀ Y, GraphExistence.Solves A g a 0 s x Y → EqOn X Y (Icc a 0) := by
  intro A
  have hp : ∀ t ∈ Icc a 0, 0 < lam t*k :=
    fun t ht => (w.coeff hk).positive.trans_le ((w.coeff hk).inside t ht).1.1
  have hs := ((ContinuousLinearMap.id ℝ ℝ).smulRight k).lipschitzWith
    |>.comp_lipschitzOnWith w.lip.choose_spec
  obtain ⟨N,hN⟩ := operator F ha h1 hp w.nonnegative hs w.lipB.choose_spec
  have hc : ContinuousOn A (Icc a 0) := hN.continuousOn
  refine ⟨⟨N,hN⟩,GraphAC.propagator_exists hc,fun g hg s ht x => ?_⟩
  exact GraphExistence.strong_exists_unique hc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le w.start_neg.le).mpr hg) ht x

open Weighted (W μ energy energy_formula ae_pos)
open WeightedConjugacy (change scalar block)

/-- The forcing identification is meaningful for arbitrary weighted
classes, including inputs with no continuous representative. -/
theorem coordinates (f : W F) :
    let z := (change F).symm f
    ∀ᵐ y ∂μ F, z.fst y = F.φ y * ((f y - f (-y))/2) ∧
      z.snd y = F.φ y * ((f y + f (-y))/2) := by
  intro z
  have hf : energy F z = f := (change F).apply_symm_apply f
  have he := energy_formula F z
  rw [hf] at he
  filter_upwards [he.1,he.2,ae_pos F] with y h₁ h₂ hy
  rw [h₁,h₂]
  have hn := Complex.ofReal_ne_zero.mpr hy.2.ne'
  constructor <;> field_simp <;> ring

theorem forced_iff (W₀ : WeightedBlock.Data) {v : ℝ → Pair F} (t : ℝ) (N : W F) :
    HasDerivAt v (block F W₀ (v t) +
      (Complex.I * (W₀.κ : ℂ)) • (change F).symm N) t ↔
    HasDerivAt (fun s => energy F (v s))
      (scalar F W₀ (energy F (v t)) + (Complex.I * (W₀.κ : ℂ)) • N) t := by
  let d := block F W₀ (v t) + (Complex.I * (W₀.κ : ℂ)) • (change F).symm N
  have hd : scalar F W₀ (energy F (v t)) + (Complex.I * (W₀.κ : ℂ)) • N =
      change F d := by
    unfold d
    rw [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply,
      WeightedConjugacy.intertwine]
    rfl
  rw [hd]
  constructor
  · intro h
    exact ((change F).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have h' := ((change F).symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s => (change F).symm (change F (v s)))
      ((change F).symm (change F d)) t at h'
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h'

open EvolutionFrozen (scaleQ)
open Real Filter

/-- Only finitely many powers are used at any fixed stage. The threshold
may depend on the exponent of the power and the chosen time scale. -/
theorem powers (n : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, L^n ≤ scaleQ L ^ (1/100 : ℝ) ∧
      scaleQ L^n ≤ Real.exp (c*L/100) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).const_mul_left n).def
    (show 0 < c/100 by positivity)
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop
    (100*n), hl] with L h1 hlog h
  have hL := zero_lt_one.trans h1
  rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg hL.le] at h
  unfold scaleQ
  constructor
  · rw [Real.rpow_def_of_pos hL,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hlog (Real.log_nonneg h1.le)]
  · rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
    linarith only [(Real.le_norm_self _).trans h]

end Gsqg.GeneratorLipschitz
