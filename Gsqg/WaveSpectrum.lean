module

public import Gsqg.WaveCoefficients
public import Gsqg.WaveResolvent
public import Gsqg.WaveContinuous
public import Gsqg.WeightedResolvent

@[expose] public section

/-!
# The frozen spectral input to the wave recursion

H2 and H3 refer to the unscaled inverse. We first treat their two
functional settings separately, and then realize them for the physical
branch by Lemma 2.12. In particular the constants for the vertical
derivatives are chosen before the distance to criticality.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Gsqg.WaveSpectrum

open Weighted (Front both)
open scoped GraphFront
open VerticalJet (coord)
open WaveResolvent
open WeightedConjugacy (scalar)
open Dispersion (input square)
open CriticalWindow (critical critical_spec)
open CriticalBand (Thin)

variable (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
variable {L H V l μ x z D T : ℝ} {k : ℤ}

theorem shift_eq (x z : ℝ) :
    ⇑(shift F ha h1 0 x z) = WaveContinuous.T F ha h1 x z :=
  funext fun _ => shift_apply F ha h1 _ _ _ _

include ha h1 in
theorem separated (he : F.ε ≤ 1/10) (x : ℝ) (hx : 0 < x) (z : ℝ) :
    Separated F α x z := WaveContinuous.divisor F he ha h1 hx z

def EnergyInv (x z V : ℝ) : Prop :=
  let A := scalar F (input ha h1 (le_refl 0) x)
  (z:ℂ) ∉ spectrum ℂ A ∧ ‖resolvent A (z:ℂ)‖ ≤ V

def ContinuousInv (x z V : ℝ) : Prop :=
  Function.Bijective (shift F ha h1 0 x z) ∧
  ∀ u : Space F 0, ‖u‖ ≤ V * ‖shift F ha h1 0 x z u‖

/-- H2, and either of the two alternatives allowed in H3. Negative
frequencies use the simultaneous reversal of generator and shift. -/
def Hypotheses (l μ V : ℝ) : Prop :=
  ∀ n k, Admissible n k →
    let x := |l*k|
    let z := spectral (l*k) (n*(l*μ))
    EnergyInv F ha h1 x z (V * theta μ k) ∨
      (|k| = 1 ∧ ContinuousInv F ha h1 x z (V * theta μ k))

theorem freq_lower (hl : 0 < l) (hk : k ≠ 0) : l ≤ |l*k| := by
  rw [abs_mul, abs_of_pos hl]
  exact le_mul_of_one_le_right hl.le (by exact_mod_cast Int.one_le_abs hk)

theorem unit_freq (hl : 0 < l) (hk : |k| = 1) : |l*k| = l := by
  rw [abs_mul, abs_of_pos hl, show |(k:ℝ)| = 1 by exact_mod_cast hk, mul_one]

theorem continuous_transfer (hx : 0 < x) (hx' : x ≤ H)
    (hV : 0 < V) (ht : 1 ≤ T) (hD : V * H ≤ D)
    (h : ContinuousInv F ha h1 x z (V*T)) : BaseInverse F ha h1 x z (D*T) := by
  refine ⟨h.1,?_⟩
  intro u f he
  have hb := h.2 u
  rw [he, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, ← mul_assoc, mul_right_comm V T x] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx' hV.le).trans hD)
      (zero_le_one.trans ht)) (norm_nonneg _))

/-- Uniform conclusion from the precise alternative in H3. -/
theorem lemma_317 (he : F.ε ≤ 1/10) (hL : 0 < L) (H : ℝ) (hV : 0 < V) :
    ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ l ∈ Icc L H, ∀ μ ∈ Ioc (0:ℝ) 1,
      Hypotheses F ha h1 l μ V → Bounds F ha h1 l μ C M := by
  obtain ⟨A,hA,hb⟩ := WaveContinuous.weighted F he ha h1 hL hV
  let D := max A (V*H)
  have hD : 0 < D := hA.trans_le (le_max_left ..)
  refine ⟨max D (TruncatedDrift.cU α)⁻¹, orderConst F ha h1 D L, ?_⟩
  intro l hl μ hm hs
  have hp := hL.trans_le hl.1
  apply from_base F ha h1 he hL hl.1 hm.1 hm.2 hD (separated F ha h1 he)
  intro n k hk
  have ht := theta_ge hm.1 hm.2 k
  have hx := hl.1.trans (freq_lower hp hk.mode)
  rcases hs n k hk with h|⟨h₁,h⟩
  · obtain ⟨hi,hu⟩ := hb _ _ _ hx ht h.1 h.2
    refine ⟨by rw [shift_eq]; exact hi,?_⟩
    intro u f huf
    rw [shift_eq] at huf
    exact (hu u f huf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans ht)) (norm_nonneg _))
  · exact continuous_transfer F ha h1 (hL.trans_le hx)
      ((unit_freq hp h₁).le.trans hl.2) hV ht (le_max_right ..) h


/-- The actual unstable branch. -/
def rate (l : ℝ) := Real.sqrt (square F (input ha h1 (le_refl 0) l))

/-- Smooth normalized eigenmode in all orders, in the same phase. -/
structure Leading (l μ : ℝ) (e : Space F 0) : Prop where
  norm : ‖e‖ = 1
  equation : shift F ha h1 0 l (l*μ) e = 0
  unique : ∀ v : Space F 0, shift F ha h1 0 l (l*μ) v = 0 → ∃ c : ℂ, v = c • e
  smooth : ContDiffOn ℝ ∞ (Compactness.rep (coord (both F) 0 0 e)) (both F)
  lifts : ∀ m, ∃ v : Space F m, coord (both F) m 0 v = coord (both F) 0 0 e ∧
    shift F ha h1 m l (l*μ) v = 0 ∧ ‖v‖ ≤ costAll F ha h1 m

/-- H1 from the positive real member of the actual spectral pair. -/
theorem leading (he : F.ε ≤ 1/10) (hl : 0 < l) {d c C : ℝ}
    (hs : WeightedBlock.Unstable F (input ha h1 (le_refl 0) l) d c C μ) :
    ∃ e : Space F 0, Leading F ha h1 l μ e := by
  obtain ⟨e,he',eh,eu⟩ := WaveContinuous.growing F he ha h1 hl hs
  rw [← shift_eq F ha h1] at eh eu
  have hd := separated F ha h1 he l hl (l*μ)
  refine ⟨e,he',eh,eu,eigen_smooth F ha h1 he hl hd eh,?_⟩
  intro m
  obtain ⟨v,hv,hu,hb⟩ := eigen_jets F ha h1 he hl hd eh m
  rw [he',mul_one] at hb
  exact ⟨v,hv,hu,hb⟩

/-- The fundamental and high-frequency bounds of Lemma 2.12 apply
at the two signs of each degree. -/
theorem spectral_data :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F,
      let K := critical ha h1 h 0
      ∃ V > 0, ∀ l ∈ Ico (3/4 * K) K,
        let μ := rate F ha h1 l
        0 < μ ∧ (∃ e, Leading F ha h1 l μ e) ∧ Hypotheses F ha h1 l μ V := by
  obtain ⟨ε,A,hε,_,hA,hU⟩ := WeightedResolvent.uniform_wave ha h1
  obtain ⟨δ,c,C,j,L,hδ,_,_,_,_,hI⟩ := WeightedResolvent.uniform_input ha h1
  obtain ⟨B,hB,hH⟩ := WeightedResolvent.uniform_harmonic ha h1
  refine ⟨min (1/10) (min ε δ), by positivity, ?_⟩
  intro F hF h K
  have he := le_min_iff.mp hF
  have hp : 0 < K := (critical_spec ha h1 h le_rfl).pos
  have hk : 0 < 3/4*K := by positivity
  let V := max A (B/(3/4*K))
  have hV : 0 < V := hA.trans_le (le_max_left ..)
  refine ⟨V,hV,?_⟩
  intro l hl μ
  have hl' := hk.trans_le hl.1
  have hu := (hI F (le_min_iff.mp he.2).2 h 0 le_rfl l ⟨hl',hl.2⟩).2.2.1
  have hm : 0 < μ := hu.positive
  refine ⟨hm,leading F ha h1 he.1 hl' hu,?_⟩
  intro n k ha'
  left
  let ζ := spectral (l*k) (n*(l*μ))
  by_cases hj : |k| = 1
  · have hn : 2 ≤ (n:ℝ) := by exact_mod_cast ha'.nonresonant hj
    have hz : n*(l*μ) ≤ |ζ| := le_of_eq (by
      rw [show ζ = spectral (l*k) (n*(l*μ)) from rfl, abs_spectral, abs_of_nonneg (by positivity)])
    obtain ⟨hs,hb⟩ := hU F (le_min_iff.mp he.2).1 h l
      ⟨show K/2 ≤ l by linarith [hl.1], hl.2⟩ n hn ζ hz
    rw [unit_freq hl' hj, theta, ite_eq_left hj]
    refine ⟨hs,hb.trans ?_⟩
    rw [← div_eq_mul_inv]
    exact div_le_div₀ hV.le (le_max_left ..) (sq_pos_of_pos hm)
      (le_mul_of_one_le_left (sq_nonneg μ) (by linarith : 1 ≤ (n:ℝ)))
  · have hj' : 2 ≤ |(k:ℝ)| := by
      have hh : 2 ≤ |k| := by have := Int.one_le_abs ha'.mode; omega
      exact_mod_cast hh
    obtain ⟨hs,hb⟩ := hH F h l hl.1 |(k:ℝ)| hj' ζ
    rw [abs_mul, abs_of_pos hl', theta, ite_eq_right hj, mul_one]
    refine ⟨hs,hb.trans ?_⟩
    have hb' : 3/4*K ≤ l*|(k:ℝ)| :=
      hl.1.trans (le_mul_of_one_le_right hl'.le (by linarith))
    exact (div_le_div_of_nonneg_left hB.le hk hb').trans (le_max_right ..)

/-- The upper endpoint is a genuine one-sided limit. In particular μ≤1
is available on a nonempty interval of physical input frequencies. -/
theorem small_rate (h : Thin α F) :
    Tendsto (rate F ha h1) (𝓝[<] (critical ha h1 h 0)) (𝓝 0) := by
  have H := critical_spec ha h1 h (le_refl 0)
  obtain ⟨_,_,_,_,⟨f,hf,hz,he⟩,_⟩ := (H.bottom le_rfl).branch (h.small ha h1)
  have ht := (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  rw [hz] at ht
  have ht' := ht.sqrt
  rw [Real.sqrt_zero] at ht'
  exact ht'

/-- Full uniform conclusion below criticality, starting from Lemma 2.12. -/
theorem physical :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F,
      let K := critical ha h1 h 0
      ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ᶠ l in 𝓝[<] K,
        let μ := rate F ha h1 l
        l ∈ Ico (3/4*K) K ∧ μ ∈ Ioc (0:ℝ) 1 ∧
          (∃ e, Leading F ha h1 l μ e) ∧ Bounds F ha h1 l μ C M := by
  obtain ⟨ε,hε,hS⟩ := spectral_data ha h1
  refine ⟨min (1/10) ε, by positivity, ?_⟩
  intro F hF h K
  obtain ⟨V,hV,hs⟩ := hS F (le_min_iff.mp hF).2 h
  have hp : 0 < K := (critical_spec ha h1 h le_rfl).pos
  have hk : 0 < 3/4*K := by positivity
  obtain ⟨C,M,hu⟩ := lemma_317 F ha h1 (le_min_iff.mp hF).1 hk K hV
  refine ⟨C,M,?_⟩
  filter_upwards [Ioo_mem_nhdsLT (show 3/4*K < K by linarith),
    (small_rate F ha h1 h).eventually (gt_mem_nhds zero_lt_one)] with l hl hl'
  have h₁ : l ∈ Ico (3/4*K) K := ⟨hl.1.le,hl.2⟩
  obtain ⟨hm,hg,hb⟩ := hs l h₁
  exact ⟨h₁,⟨hm,hl'.le⟩,hg,hu l ⟨hl.1.le,hl.2.le⟩ _ ⟨hm,hl'.le⟩ hb⟩

include ha h1 in
/-- Simultaneous thinness and an arbitrary upper thickness. -/
theorem thin {ε : ℝ} (he : 0 < ε) :
    ∃ F : Front, F.ε ≤ ε ∧ Thin α F := by
  obtain ⟨δ,hδ,hδ',hu⟩ := ModeScale.choose_thickness h1
    (div_pos (WeightedBlock.d₀_pos ha h1) (by norm_num : (0:ℝ)<8))
  have hp := lt_min he hδ
  obtain ⟨F,hF⟩ := Weighted.front_exists (min ε δ) hp ((min_le_right ..).trans hδ')
  have hh := hu (min ε δ) ⟨hp,min_le_right ..⟩
  refine ⟨F, hF.le.trans (min_le_left ..), ?_⟩
  rw [CriticalBand.Thin, hF]
  linarith


/-- For each admissible α there is a single front and a family of
nonresonant inverse estimates at arbitrarily small positive rates. -/
theorem realization :
    ∃ F : Front, ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ δ > 0, ∃ l μ : ℝ, 0 < l ∧
      μ ∈ Ioc (0:ℝ) 1 ∧ μ < δ ∧ (∃ e, Leading F ha h1 l μ e) ∧
      Bounds F ha h1 l μ C M := by
  obtain ⟨ε,hε,hS⟩ := physical ha h1
  obtain ⟨F,hF,h⟩ := thin ha h1 hε
  obtain ⟨C,M,hu⟩ := hS F hF h
  refine ⟨F,C,M,?_⟩
  intro δ hδ
  have hp := (critical_spec ha h1 h (le_refl 0)).pos
  obtain ⟨l,hl,hlt⟩ := (hu.and
    ((small_rate F ha h1 h).eventually (gt_mem_nhds hδ))).exists
  exact ⟨l,rate F ha h1 l, (show 0 < 3/4 * critical ha h1 h 0 by positivity).trans_le hl.1.1,
    hl.2.1,hlt,hl.2.2⟩

section SignedEquivalence

/-- Changes of frequency sign apply to the entire frozen generator. -/
def signedScalar (κ : ℝ) :=
  let A := scalar F (input ha h1 (le_refl 0) |κ|)
  if 0 < κ then A else -A

theorem weighted_sign (κ z V : ℝ) :
    EnergyInv F ha h1 |κ| (spectral κ z) V ↔
    (z:ℂ) ∉ spectrum ℂ (signedScalar F ha h1 κ) ∧
      ‖resolvent (signedScalar F ha h1 κ) (z:ℂ)‖ ≤ V := by
  by_cases hk : 0 < κ
  · simp only [EnergyInv,spectral,signedScalar,ite_eq_left hk]
  simp only [EnergyInv,spectral,signedScalar,ite_eq_right hk, Complex.ofReal_neg]
  let A := scalar F (input ha h1 (le_refl 0) |κ|)
  have hn : (z:ℂ) ∉ spectrum ℂ (-A) ↔ -(z:ℂ) ∉ spectrum ℂ A := by
    rw [← spectrum.neg_eq]
    rfl
  have he (h : -(z:ℂ) ∉ spectrum ℂ A) :
      resolvent (-A) (z:ℂ) = -resolvent A (-(z:ℂ)) := by
    apply (spectrum.resolvent_eq_iff_mul_left_eq_one (spectrum.notMem_iff.mp (hn.mpr h))).mpr
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro w
    let v := resolvent A (-(z:ℂ)) w
    change (z:ℂ) • (-v) - -(A (-v)) = w
    rw [smul_neg, map_neg, neg_neg, ← neg_smul]
    exact WeightedResolvent.solve h w
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨hn.mpr h, by rw [he h,norm_neg]; exact hb⟩
  · rintro ⟨h,hb⟩
    rw [he (hn.mp h),norm_neg] at hb
    exact ⟨hn.mp h,hb⟩

end SignedEquivalence

section Recursion
open WaveCoefficients (Pencil Forms Formal InvertibleTail Estimate seed)
variable {C : ℝ} {M : ℕ → ℝ}

/-- The pencil of the order-by-order nonlinear problem. -/
def family (m : ℕ) (l μ : ℝ) : Pencil (Space F m) :=
  fun n k => pencil F ha h1 m (l*k) (n*(l*μ))

theorem invertible_tail (h : Bounds F ha h1 l μ C M) (m : ℕ) :
    InvertibleTail (family F ha h1 m l μ) :=
  fun n hn k hk => h.bij m n k ⟨by omega,hk,fun _ => hn⟩

theorem estimate_tail (h : Bounds F ha h1 l μ C M) (m : ℕ) :
    Estimate l μ (M m) (family F ha h1 m l μ) :=
  fun n hn k hk u f hu => h.full m n k ⟨by omega,hk,fun _ => hn⟩ u f hu

theorem recurrence (h : Bounds F ha h1 l μ C M) (m : ℕ)
    (D : Forms (Space F m)) {e ebar : Space F m}
    (hp : family F ha h1 m l μ 1 1 e = 0)
    (hm : family F ha h1 m l μ 1 (-1) ebar = 0) :
    ∃! Z, Formal l (family F ha h1 m l μ) D (seed e ebar) Z :=
  WaveCoefficients.existsUnique l D (invertible_tail F ha h1 h m) hp hm

/-- The unique recursively determined coefficient uses exactly the
normalized inverse R of Lemma 3.17. -/
theorem step (h : Bounds F ha h1 l μ C M) {m n : ℕ} {k : ℤ}
    {D : Forms (Space F m)} {a : ℤ → Space F m} {Z : WaveCoefficients.Coeff (Space F m)}
    (hz : Formal l (family F ha h1 m l μ) D a Z) (hk : Admissible n k) :
    Z n k = R F ha h1 (h.bij m n k hk) (WaveCoefficients.Q D Z n k) :=
  R_unique F ha h1 (h.bij m n k hk) (hz.equation n hk.degree k hk.mode)

theorem positive_seed (hl : 0 < l) {m : ℕ} {e : Space F m}
    (he : shift F ha h1 m l (l*μ) e = 0) :
    family F ha h1 m l μ 1 1 e = 0 := by
  rw [family, Int.cast_one, mul_one, Nat.cast_one, one_mul, pencil, linear, ite_eq_left hl]
  exact he

end Recursion

end Gsqg.WaveSpectrum
