module

public import Gsqg.ComparisonWaves
public import Gsqg.ComparisonTail
public import Gsqg.LateClock
public import Gsqg.JointSmooth

@[expose] public section

/-!
# The late nonlinear wave on the physical time interval

Differentiate the double series on the closed slab using the endpoint
degree majorant. The same integer atoms give the mixed Fourier density
and the real graph. The horizontal derivative of the frozen potential
is pulled back using the physical clock.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Gsqg.GraphFront Topology ContDiff ENNReal ComplexConjugate
namespace Gsqg.LateTailPiece

open Weighted (Front both)
open WaveHigh (Series)
open WaveResolvent (Space Bounds)
open StripWave (amplitude amplitude_pos amplitude_le terminal mu)
open StripWaveTail (coeff zeta Estimate)
open StripWaveEquation (exponential exponential_deriv)
open FirstScale (growth duration)
open StripTimes (q nextScale)
open Mixed (mixed)
open TimeChange (clock)
open LevelGraph (shape bands)
open LateClock (Piece)

set_option maxRecDepth 12000
set_option maxHeartbeats 750000

variable {α f L N a C D H T τ l c₀ hi Λ K G : ℝ} {ha : 0 < α} {h1 : α < 1}
    {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0}
    {M : ℕ → ℝ} {ν phys : ℝ → ℝ}

section Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Z : ℕ → ℤ → E}

def term (L f : ℝ) (Z : ℕ → ℤ → E) (p : ℕ × ℤ) (w : ℝ × ℝ) :=
  exponential p.2 w.2 • (amplitude L f w.1 ^ (p.1+2) • Z p.1 p.2)

def charge (L : ℝ) (Z : ℕ → ℤ → E) (p : ℕ × ℤ) :=
  ((p.1+2:ℕ):ℝ) * terminal L ^ (p.1+2) * ‖Z p.1 p.2‖

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem charge_nonneg (hL : 0 < L) (Z : ℕ → ℤ → E) (p : ℕ × ℤ) :
    0 ≤ charge L Z p := by unfold charge terminal; positivity

omit [CompleteSpace E] in
theorem term_norm (hL : 0 < L) (hf : 0 < f) (Z : ℕ → ℤ → E)
    (p : ℕ × ℤ) (w : ℝ × ℝ) (ht : w.1 ≤ 0) :
    ‖term L f Z p w‖ ≤ charge L Z p := by
  rw [term,norm_smul,StripWaveEquation.unit,one_mul,norm_smul,
    Real.norm_of_nonneg (pow_nonneg (amplitude_pos hL _ _).le _),charge]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (amplitude_pos hL _ _).le (amplitude_le hL hf ht) _).trans
      (le_mul_of_one_le_left (by unfold terminal; positivity) (by push_cast; linarith)))
    (norm_nonneg _)

omit [CompleteSpace E] in
theorem term_deriv (hL : 0 < L) (hf : 0 < f) (hz : StripWave.Modes Z)
    (p : ℕ × ℤ) (w : ℝ × ℝ) (ht : w.1 ≤ 0) :
    ‖fderiv ℝ (term L f Z p) w‖ ≤ (growth f L + 1) * charge L Z p := by
  let n := p.1+2
  let r := amplitude L f w.1
  let z := Z p.1 p.2
  have hr : 0 < r := amplitude_pos hL f _
  have hg : 0 < growth f L := by unfold growth; positivity
  have hr' : r ≤ terminal L := amplitude_le hL hf ht
  have hd : HasDerivAt (fun s => amplitude L f s ^ n)
      ((n:ℝ) * r^n * growth f L) w.1 := by
    convert (StripWave.amplitude_deriv L f w.1).pow n using 1
    change (n:ℝ) * r^n * growth f L = (n:ℝ) * r^(n-1) * (growth f L * r)
    rw [show r^n = r^(n-1)*r by rw [← pow_succ, Nat.sub_add_cancel (by unfold n; omega)]]
    ring
  have hA := (hd.smul_const z).hasFDerivAt.comp w (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hB := (exponential_deriv p.2 w.2).hasFDerivAt.comp w
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h := hB.smul hA
  have he : (exponential p.2 ∘ (Prod.snd : ℝ × ℝ → ℝ)) •
      ((fun s => amplitude L f s ^ n • z) ∘ (Prod.fst : ℝ × ℝ → ℝ)) =
      term L f Z p := rfl
  rw [← he,h.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (charge_nonneg hL _ _))
  intro v
  change ‖exponential p.2 w.2 • (v.1 • (((n:ℝ) * r^n * growth f L) • z)) +
      (v.2 • (exponential p.2 w.2 * ((p.2:ℂ) * Complex.I))) • (r^n • z)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,StripWaveEquation.unit,one_mul,norm_mul,Complex.norm_I,mul_one,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  have hu : |v.1| ≤ ‖v‖ := norm_fst_le v
  have hv : |v.2| ≤ ‖v‖ := norm_snd_le v
  have hj : |(p.2:ℝ)| * ‖z‖ ≤ (n:ℝ) * ‖z‖ := by
    by_cases h' : Z p.1 p.2 = 0
    · simp [z,h']
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact_mod_cast (hz p.1 p.2 h').2
  have hp := pow_le_pow_left₀ hr.le hr' n
  change |v.1| * (|(n:ℝ)| * |r^n| * |growth f L| * ‖z‖) +
    |v.2| * |(p.2:ℝ)| * (|r^n| * ‖z‖) ≤
    (growth f L + 1) * ((n:ℝ) * terminal L ^ n * ‖z‖) * ‖v‖
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_of_nonneg (pow_nonneg hr.le n),abs_of_pos hg]
  calc
    _ = |v.1| * ((n:ℝ) * ‖z‖) * r^n * growth f L +
        |v.2| * (|(p.2:ℝ)| * ‖z‖) * r^n := by ring
    _ ≤ ‖v‖ * ((n:ℝ) * ‖z‖) * terminal L^n * growth f L +
        ‖v‖ * ((n:ℝ) * ‖z‖) * terminal L^n := by
      have hnn : 0 ≤ (n:ℝ) * ‖z‖ := by positivity
      have hrn : 0 ≤ r^n := pow_nonneg hr.le _
      have hn := mul_nonneg (norm_nonneg v) hnn
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hu hnn) hp hrn hn) hg.le)
        (mul_le_mul (mul_le_mul hv hj (by positivity) (norm_nonneg v)) hp hrn hn)
    _ = _ := by ring

end Series

section Joint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Z : ℕ → ℤ → E}

theorem joint (hL : 0 < L) (hf : 0 < f) (ha' : a < 0)
    (hz : StripWave.Modes Z) (hc : Summable (charge L Z)) :
    ContDiffOn ℝ 1 (fun w => ∑' p, term L f Z p w) (Icc a 0 ×ˢ univ) := by
  let U := Ioo a 0 ×ˢ (univ : Set ℝ)
  have hu : closure U = Icc a 0 ×ˢ (univ : Set ℝ) := by
    unfold U
    rw [closure_prod_eq,closure_Ioo ha'.ne,closure_univ]
  have hd : UniqueDiffOn ℝ (closure U) :=
    hu.symm ▸ (uniqueDiffOn_Icc ha').prod uniqueDiffOn_univ
  have hs (p : ℕ × ℤ) : ContDiffOn ℝ ∞ (term L f Z p) (closure U) := by
    change ContDiffOn ℝ ∞ (fun w : ℝ × ℝ =>
      Complex.exp (Complex.ofRealCLM (↑p.2 * w.2) * Complex.I) •
      (amplitude L f w.1 ^ (p.1 + 2) • Z p.1 p.2)) (closure U)
    unfold amplitude
    fun_prop
  have ht (w : ℝ × ℝ) (hw : w ∈ closure U) : w.1 ≤ 0 :=
    (show w ∈ Icc a 0 ×ˢ (univ : Set ℝ) by rwa [← hu]).1.2
  have hb (p : ℕ × ℤ) (w : ℝ × ℝ) (hw : w ∈ closure U) :
      ‖fderivWithin ℝ (term L f Z p) (closure U) w‖ ≤ (growth f L + 1)*charge L Z p := by
    have h : DifferentiableAt ℝ (term L f Z p) w := by unfold term exponential amplitude; fun_prop
    rw [h.fderivWithin (hd w hw)]
    exact term_deriv hL hf hz p w (ht w hw)
  rw [← hu,show (1 : WithTop ℕ∞) = 0+1 from (zero_add _).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hd]
  refine ⟨by simp,_,?_,JointSmooth.hasFDerivWithinAt_sum
    (isOpen_Ioo.prod isOpen_univ) ((convex_Ioo _ _).prod convex_univ) hd hs hc
    (hc.mul_left (growth f L+1)) (fun p w hw => term_norm hL hf Z p w (ht w hw)) hb⟩
  exact contDiffOn_zero.mpr (continuousOn_tsum
    (fun p => (hs p).continuousOn_fderivWithin hd (by simp)) (hc.mul_left _) hb)

end Joint

section Tower

variable (s : Series F he ha h1 f (mu L) hl e)

theorem summable (b : Bounds F ha h1 f (mu L) C M)
    (hs : WavePhase.Symmetric F e) (hh : f ≤ H) (hd : WaveTame.threshold F ha h1 H M ≤ D)
    (hμ : mu L ∈ Ioc (0:ℝ) 1) (hr : terminal L ∈ Ioc 0 (WaveRadius.radius D * mu L))
    (hp : 0 < f) :
    Summable (charge L (ComparisonTail.row s 0)) := by
  have hu := WaveEndpoint.projected_derivative (s.first hs) b hh hd hμ hr hp
  have hL := hr.1
  apply (summable_prod_of_nonneg (fun p => by unfold charge; positivity)).mpr
  constructor
  · intro n
    exact (StripWaveEquation.fourier_norm (WaveEndpoint.row (s.first hs) b (n+2))).1.mul_left
      (((n+2:ℕ):ℝ) * terminal L ^ (n+2))
  refine (((summable_nat_add_iff 1).mpr hu).mul_left (terminal L)).congr ?_
  intro n
  simp only [charge,ComparisonTail.row,tsum_mul_left]
  push_cast
  rw [pow_succ (terminal L) (n+1)]
  ring

theorem evaluated (hL : 0 < L) (hf : 0 < f)
    (b : Bounds F ha h1 f (mu L) C M) (h : Estimate L f N (coeff s))
    (hc : Summable (charge L (ComparisonTail.row s 0)))
    {t : ℝ} (ht : t ≤ 0) (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    VerticalJet.coordCLM (both F) 1 0 ⟨y,hy⟩
      (∑' p, term L f (ComparisonTail.row s 0) p (t,x)) =
      zeta s L t x y := by
  have hu : Summable fun p => term L f (ComparisonTail.row s 0) p (t,x) :=
    .of_norm_bounded hc fun p => term_norm hL hf _ _ _ ht
  rw [← (Equiv.prodComm ℤ ℕ).tsum_eq (fun p => term L f (ComparisonTail.row s 0) p (t,x))]
  change VerticalJet.coordCLM (both F) 1 0 ⟨y,hy⟩
    (∑' p : ℤ × ℕ, term L f (ComparisonTail.row s 0) p.swap (t,x)) = _
  rw [hu.prod_symm.tsum_prod,ContinuousLinearMap.map_tsum _ hu.prod_symm.prod]
  apply tsum_congr
  intro k
  have he := ComparisonTail.restrict s b (m := 1) h ht (k:ℝ)
  simp only [StripWave.waveMode,Mixed.assemble_int] at he
  have ht' : (∑' n : ℕ, term L f (ComparisonTail.row s 0) (n,k) (t,x)) =
      exponential k x • StripWave.tail (amplitude L f t) (ComparisonTail.row s 0) k := by
    simp only [term,StripWave.tail,tsum_const_smul'']
  change VerticalJet.coordCLM (both F) 1 0 ⟨y,hy⟩
    (∑' n : ℕ, term L f (ComparisonTail.row s 0) (n,k) (t,x)) = _
  rw [ht',map_smul,← he,VerticalJet.coordCLM_apply,GraphFront.lower_zero]
  change _ = exponential k x * StripWave.evalJet F 2 y _
  rw [StripWave.evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ hy]
  rfl

theorem smooth (hL : 0 < L) (hf : 0 < f) (ha' : a < 0)
    (b : Bounds F ha h1 f (mu L) C M) (h : Estimate L f N (coeff s))
    (hc : Summable (charge L (ComparisonTail.row s 0))) :
    ContDiffOn ℝ 1 (fun u : LevelGraph.Point => (zeta s L u.1.1 u.1.2 u.2).re)
      (shape (Icc a 0) (bands F.ε)) := by
  have hz : StripWave.Modes (ComparisonTail.row s 0) :=
    StripWave.formal_modes (s.formal 0) (WaveSpectrum.invertible_tail F ha h1 b 1)
      (WaveKernel.adds F he ha h1 f hl 1 le_rfl)
  rw [← LevelVelocity.both_eq]
  refine (SlowProfile.sheet_one (GraphFront.both_local F) (GraphFront.unique_diff F)
    ((uniqueDiffOn_Icc ha').prod uniqueDiffOn_univ)
    (j := 0) zero_lt_one (joint hL hf ha' hz hc)).congr ?_
  intro u hu
  rw [← evaluated s hL hf b h hc hu.1.1.2 u.1.2 hu.2,
    SlowProfile.sheet,SlowProfile.get_mem hu.2,
    VerticalJet.component_eq _ _ (Nat.zero_le 1)]
  rfl

end Tower

/-- A branch condition used to pass to the time derivative. -/
def Ready (ha : 0 < α) (h1 : α < 1) (F : Front) (l f : ℝ) : Prop :=
  ∀ {he : F.ε ≤ 1/10} {hl : 0 ≤ f} {e : Space F 0} {N : ℝ}
    (s : Series F he ha h1 f (mu (nextScale l)) hl e),
    WavePhase.Symmetric F e → Estimate (nextScale l) f N (coeff s) →
      ∀ a < (0:ℝ), ContDiffOn ℝ 1
        (fun u : LevelGraph.Point => (zeta s (nextScale l) u.1.1 u.1.2 u.2).re)
        (shape (Icc a 0) (bands F.ε))

theorem uniform {k r b a A ψ t U : ℝ} (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
      ∀ᶠ l : ℝ in atTop,
        let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
        Ready ha h1 F l f := by
  obtain ⟨η,hη,hη',hu⟩ := StripWaveTail.strip S
  refine ⟨η,hη,hη',?_⟩
  intro F hF hf
  obtain ⟨_,_,C,D,M,_,hd,h⟩ := hu F hF hf
  filter_upwards [h] with l h'
  intro f he hl e N s hs h₂ a ha'
  obtain ⟨hfreq,hr,hL,hp,_,_,_,_,hb,_⟩ := h'
  have hL' := zero_lt_one.trans_le hL
  have hμ : mu (nextScale l) ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have ht : 0 < terminal (nextScale l) := by unfold terminal; positivity
  have hr' : terminal (nextScale l) ∈ Ioc 0 (WaveRadius.radius D * mu (nextScale l)) :=
    ⟨ht,(le_mul_of_one_le_left ht.le (by
      linarith [one_le_exp (by positivity : 0 ≤ f/16)] : 1 ≤ 2 * exp (f/16))).trans hr⟩
  exact smooth s hL' hp ha' hb h₂ (summable s hb hs hfreq.2.le hd hμ hr' hp)

section Spectrum

variable (s : Series F he ha h1 f (mu L) hl e)

theorem entry_integrable (hL : 0 < L) (hf : 0 < f)
    (h : Estimate L f N (coeff s)) {t : ℝ} (ht : t ≤ 0) :
    Integrable (EarlyWave.entry L f (coeff s) t) mixed := by
  rw [Mixed.integrable_mixed_iff]
  constructor
  · apply (integrable_zero _ _ _).congr
    filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
    exact (EarlyWave.entry_off hk _ _ _ _).symm
  have hj := (Mixed.integrable_mixed_iff.mp (h.major_integrable.const_mul (terminal L^2))).2
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => (EarlyWave.entry_bound h hL hf ht j).trans (le_abs_self _)) hj

/-- Real and imaginary parts are identified before combining waves. -/
theorem entry_profile (hL : 0 < L) (hf : 0 < f)
    (h : StripWaveTail.Result L f N s) {t : ℝ} (ht : t ≤ 0) (x : ℝ)
    {y : ℝ} (hy : y ∈ bands F.ε) :
    GraphIncrement.profile (StarProduct.synth mixed (EarlyWave.entry L f (coeff s) t) x) y =
      ((zeta s L t x y).re : ℂ) := by
  rw [Complex.conj_eq_iff_re.mp (h.parity t ht x y).1]
  rw [← LevelVelocity.domain_eq] at hy
  let A := VerticalJet.coordCLM (VerticalJet.domain F.ε) 1 0 ⟨y,hy⟩
  let H := EarlyWave.entry L f (coeff s) t
  have hi : Integrable H mixed := entry_integrable s hL hf h.major ht
  rw [GraphIncrement.profile,Compactness.rep_of_mem _ hy]
  change A (StarProduct.synth mixed H x) = _
  rw [← StarProduct.synth_map A hi]
  let b := fun k : ℝ => Complex.exp (↑(k*x) * Complex.I) • A (H k)
  have hb : Integrable b mixed :=
    Push.integrable_phase (S := fun k => k) (A.integrable_comp hi) measurable_id x
  have hz : ∫ k, b k = 0 := by
    have he' : b =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
      simp only [b,H,EarlyWave.entry_off hk,map_zero,smul_zero]
    rw [integral_congr_ae he',integral_zero]
  change (∫ k, b k ∂mixed) = _
  rw [Mixed.integral_mixed hb,hz,zero_add,zeta,StripWave.synthesize]
  apply tsum_congr
  intro n
  change Complex.exp (↑((n:ℝ)*x) * Complex.I) • A (H n) = _
  rw [show A (H n) = _ from EarlyWave.entry_eval hy L f (coeff s) t n,smul_eq_mul]

end Spectrum

section Admissible

variable (s : Series F he ha h1 f (mu L) hl e)

theorem coefficient (hL : 0 < L) (hf : 0 < f)
    (h : Estimate L f N (coeff s)) {t p : ℝ} (ht : t ≤ 0) (hp : 0 ≤ p) (k : ℝ) :
    ‖EarlyWave.entry L f (coeff s) t k‖ * (1+p*|k|) ≤
      (1+p) * amplitude L f t ^ 2 * StripWaveTail.upper (f/16) (terminal L) (coeff s) k := by
  have ha' := amplitude_pos hL f t
  have he : 1 + p*|k| ≤ (1+p) * ((1+|k|)^2 * exp (f/16*|k|)) := by
    apply le_trans (b := (1+p)*(1+|k|))
    · nlinarith [abs_nonneg k]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  have hw := h.dominates t ht k
  rw [StripWaveTail.weighted,mul_left_comm,inv_mul_le_iff₀ (pow_pos ha' 2)] at hw
  rw [EarlyWave.entry,LinearIsometryEquiv.norm_map,mul_comm]
  apply (mul_le_mul he (StripWaveAssembly.mode_norm _ _ _ _ _) (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc,mul_assoc (1+p)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem mass (hL : 0 < L) (hf : 0 < f) (h : Estimate L f N (coeff s))
    {t p : ℝ} (ht : t ≤ 0) (hp : 0 ≤ p) :
    AnalyticGraph.mass mixed 1 0 p (EarlyWave.entry L f (coeff s) t) ≤
      ENNReal.ofReal ((1+p) * amplitude L f t ^ 2 * (N * L^2)) := by
  let U := StripWaveTail.upper (f/16) (terminal L) (coeff s)
  let B := (1+p) * amplitude L f t ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hi : Integrable (fun k => B * U k) mixed := h.major_integrable.const_mul _
  have hn : 0 ≤ᵐ[mixed] fun k => B * U k :=
    Eventually.of_forall fun k => mul_nonneg hB (h.major_nonneg k)
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (B * U k) ∂mixed := by
      refine lintegral_mono fun k => ?_
      rw [Wiener.joint,Wiener.analytic,zero_mul,exp_zero,ENNReal.ofReal_one,one_mul,
        pow_one,Wiener.horizontal,← ofReal_norm]
      have he := ENNReal.ofReal_le_ofReal (coefficient s hL hf h ht hp k)
      rw [ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_add zero_le_one (mul_nonneg hp (abs_nonneg k)),
        ENNReal.ofReal_one] at he
      exact he
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.major_cost hB)

end Admissible

structure Small (l c₀ hi Λ N : ℝ) : Prop where
  large : 1 ≤ nextScale l
  nonneg : 0 ≤ N
  join : ∀ f > 0, q l ^ Λ * amplitude (nextScale l) f
    (-duration c₀ f (nextScale l)) ≤ terminal (nextScale l)
  cap : (2+|hi|) * terminal (nextScale l) ^ 2 * (N * nextScale l ^ 2) ≤ 1/128

theorem small (hc₀ : 0 < c₀) (hi Λ : ℝ) (hN : 0 ≤ N) :
    ∀ᶠ l : ℝ in atTop, Small l c₀ hi Λ N := by
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,
    hn.eventually_ge_atTop (128*(2+|hi|)*N),StripWave.join_small hc₀ Λ 0]
    with l hL hK h
  refine ⟨hL,hN,fun f hf => ?_,?_⟩
  · simpa only [neg_zero,rpow_zero,one_mul] using h f hf
  have hL' := zero_lt_one.trans_le hL
  have hB := hK.trans (le_self_pow₀ hL (by norm_num : (154:ℕ) ≠ 0))
  rw [terminal,inv_pow]
  field_simp
  linarith only [hB]

theorem Small.bound {κ B : ℝ → ℝ} {t : ℝ} (h : Small l c₀ hi Λ N)
    (w : EvolutionPhysical.Slab a (duration c₀ f (nextScale l)) (q l) Λ f κ B)
    (hf : f ≤ hi) (ht : t ∈ Icc a 0) :
    (1+κ t) * amplitude (nextScale l) f t ^ 2 * (N * nextScale l ^ 2) ≤ 1/128 := by
  have hL := zero_lt_one.trans_le h.large
  have hn := h.nonneg
  have hr := amplitude_pos hL f t
  have hr' := amplitude_le hL w.frequency ht.2
  have hh : 0 < terminal (nextScale l) := hr.trans_le hr'
  refine le_trans ?_ h.cap
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total t (-duration c₀ f (nextScale l)) with he|he
  · have hup := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn w.derivative t ht
    have hp : 0 ≤ q l ^ Λ := (Real.rpow_pos_of_pos (StripTimes.q_pos l) _).le
    have hk := (le_add_of_nonneg_right (w.nonnegative t ht)).trans hup
    have hu := (mul_le_mul_of_nonneg_left (StripWave.amplitude_mono hL w.frequency he) hp).trans
      (h.join f w.frequency)
    rw [add_mul,one_mul,pow_two,pow_two,← mul_assoc (κ t)]
    have hv := mul_le_mul (le_trans (mul_le_mul_of_nonneg_right hk hr.le) hu) hr' hr.le hh.le
    have hw := mul_le_mul hr' hr' hr.le hh.le
    nlinarith only [hv,hw,mul_nonneg (abs_nonneg hi) (mul_nonneg hh.le hh.le)]
  have hu := (w.late t (w.join_late ⟨he,ht.2⟩)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (StripTimes.q_ge_one l) (by norm_num))
  exact mul_le_mul (by linarith [le_abs_self (κ t-f),w.nonnegative t ht,le_abs_self hi])
    (pow_le_pow_left₀ hr.le hr' 2) (sq_nonneg _) (by positivity)

section Physics

variable (s : Series F he ha h1 f (mu L) hl e)

def curve (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  (zeta s L (clock T ν u.1.1) u.1.2 u.2).re

def potential (T : ℝ) (ν phys : ℝ → ℝ) (u : LevelGraph.Point) :=
  f / phys u.1.1 * (StripWaveEquation.synth
    (StripWaveEquation.potential s (clock T ν u.1.1) u.2) u.1.2).re

def velocity (T : ℝ) (ν phys : ℝ → ℝ) (u : LevelGraph.Point) :=
  ν u.1.1 * phys u.1.1 * deriv (fun x => potential s T ν phys ((u.1.1,x),u.2)) u.1.2

end Physics

section Frozen

variable {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
    {s : Series F he ha h1 f (mu L) hl (WaveAssembly.seed g 0)}
    (h : StripWaveAssembly.Frozen s N)
    (c : TimeChange.Change τ T ν)

theorem on_clock (c : TimeChange.Change τ T ν) :
    MapsTo (clock T ν) (Icc τ T) (Icc (clock T ν τ) 0) := by
  rw [← TimeChange.span,← c.onto]
  exact mapsTo_image _ _

include h c

theorem potential_deriv (phys : ℝ → ℝ) {t y : ℝ} (ht : t ∈ Icc τ T) (x : ℝ)
    (hy : y ∈ bands F.ε) :
    HasDerivAt (fun r => potential s T ν phys ((t,r),y))
      (f / phys t * (deriv (StripWaveEquation.synth
        (StripWaveEquation.potential s (clock T ν t) y)) x).re) x := by
  have hd := (h.equation _ (on_clock c ht).2 x y ((LevelVelocity.both_eq F).ge hy)).2.1
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).const_mul (f / phys t)

theorem potential_diff (phys : ℝ → ℝ) {t y : ℝ} (ht : t ∈ Icc τ T) (x : ℝ)
    (hy : y ∈ bands F.ε) :
    DifferentiableAt ℝ (fun r => potential s T ν phys ((t,r),y)) x :=
  (potential_deriv h c phys ht x hy).differentiableAt

theorem derivative {t y : ℝ} (ht : t ∈ Icc τ T) (hp : 0 < phys t) (x : ℝ)
    (hy : y ∈ bands F.ε) :
    HasDerivWithinAt (fun r => curve s T ν ((r,x),y))
      (velocity s T ν phys ((t,x),y)) (Icc τ T) t := by
  have hu := (h.equation _ (on_clock c ht).2 x y ((LevelVelocity.both_eq F).ge hy)).2.2
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hu).scomp
    t (c.derivative t ht) (fun t ht => (show clock T ν t ∈ Iic 0 from (on_clock c ht).2))
  apply hd.congr_deriv
  change ν t * ((f:ℂ) * deriv (StripWaveEquation.synth
    (StripWaveEquation.potential s (clock T ν t) y)) x).re =
    ν t * phys t * deriv (fun r => potential s T ν phys ((t,r),y)) x
  rw [(potential_deriv h c phys ht x hy).deriv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp

end Frozen

section Clock

variable {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
    {s : Series F he ha h1 f (mu (nextScale l)) hl (WaveAssembly.seed g 0)}
    {κ B : ℝ → ℝ}

theorem piece (h : StripWaveAssembly.Frozen s N) (hr : Ready ha h1 F l f)
    (hs : Small l c₀ hi Λ N) (hf : f ≤ hi)
    (w : EvolutionPhysical.Slab (clock T ν τ) (duration c₀ f (nextScale l))
      (q l) Λ f κ B)
    (c : TimeChange.Change τ T ν) (hc : ContinuousOn ν (Icc τ T)) (hτ : τ < T)
    (hp : ∀ t ∈ Icc τ T, phys t = κ (clock T ν t)) :
    Piece F τ T phys (curve s T ν) (velocity s T ν phys) (1/128) := by
  have hL := zero_lt_one.trans_le hs.large
  have hpos (t) (ht : t ∈ Icc τ T) : 0 < phys t :=
    (hp t ht).symm ▸ LateTime.positive w (on_clock c ht)
  refine ⟨by norm_num,LateClock.pull c hτ hc rfl
    (hr s h.symmetry h.tail.major _ w.start_neg),?_,?_,?_⟩
  · intro t ht x y _
    exact (congrArg Complex.re (h.tail.parity _ (on_clock c ht).2 x y).2).trans (Complex.neg_re _)
  · refine ⟨fun t => EarlyWave.entry (nextScale l) f (coeff s) (clock T ν t),
      fun t ht => (entry_integrable s hL w.frequency h.tail.major (on_clock c ht).2).1,?_,?_⟩
    · intro t ht
      apply (mass s hL w.frequency h.tail.major (on_clock c ht).2 (hpos t ht).le).trans
      rw [hp t ht]
      exact ENNReal.ofReal_le_ofReal (hs.bound w hf (on_clock c ht))
    exact fun t ht x y hy => entry_profile s hL w.frequency h.tail (on_clock c ht).2 x hy
  exact fun t ht x y hy => derivative h c ht (hpos t ht) x hy

end Clock

section Assigned
open StripSpace StripSource FirstStretch Scales Outer
open ComparisonWaves (Waves)
open ComparisonClock (Clock)

variable {d : Parameters} {c lo U V : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n : ℕ} {st : Stage (a := d) v hα h₁ hd c C τ n}
  {b : Clock st c₀ lo hi f}

/-- The actual tail is evaluated on the same clock, at the same
frequency and with the same tower as the selected exterior input. -/
theorem assigned (w : Waves F he b U D V N) (x : d.enlarge.space)
    (hr : Ready hα h₁ F (Scales.L (d.L 0) n) f)
    (hs : Small (Scales.L (d.L 0) n) c₀ hi (2*StripTimes.exponent d.α+3) N) :
    let T := time (d.L 0)
    let ν := EarlyUniform.rate st x
    let p := TimeChange.freq f T (st.frame x).g
    Piece F (b.joining x) T p (curve w.tower T ν) (velocity w.tower T ν p) (1/128) := by
  let a := EarlyModes.strip b w.large w.coeff_pos w.lower x
  have h := b.join x
  exact piece w.frozen hr hs b.frequency.2 a.data h.late.rescale h.continuous h.stop
    (fun _ ht => (congrArg (TimeChange.freq f (time (d.L 0)) (st.frame x).g)
      (h.late.rescale.left ht)).symm)

end Assigned

end Gsqg.LateTailPiece
