module

public import Gsqg.VerticalProduct
public import Gsqg.GraphFrequency
public import Gsqg.CompositionSeries
public import Gsqg.CompositionCauchy
public import Gsqg.ModeVarying
public import Mathlib.Analysis.SpecificLimits.Normed
public import Gsqg.TameNorm
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

@[expose] public section

/-!
# High vertical derivatives of the exterior composition

Proposition 3.14(c), nl:N4. We work with the actual Fourier synthesis
of continuous profiles on E. Differentiating the chain rule by Leibniz
gives the same expansion as the partition formula, with no need to
differentiate a series in the top norm. The top product is removed
before bounding the remainder. In particular no analytic weight is
required on the last derivative of the graph.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal MeasureTheory

namespace Gsqg.CompositionHigh

open VerticalJet GraphFrequency StarProduct
open Wiener (bracket bracket_mono bracket_star)
open Compactness (rep rep_of_mem)

variable {E : Set ℝ} {μ : Measure ℝ} {ρ : ℝ}
  {m n : ℕ}

/-- The factor 1 in the chain rule is kept separately. -/
theorem chain_pair {u v z z' : C(E,ℂ)} {Φ Φ' : ℂ → ℂ} (hz : Pair E z z')
    (hu : ∀ y : E, u y = Φ (↑(y:ℝ) + z y))
    (hv : ∀ y : E, v y = Φ' (↑(y:ℝ) + z y))
    (hΦ : ∀ y : E, HasDerivAt Φ (Φ' (↑(y:ℝ) + z y)) (↑(y:ℝ) + z y)) :
    Pair E u (v + v*z') := by
  intro K hK hc hcv y hy
  let t : E := ⟨y,hK hy⟩
  have h₀ : HasDerivWithinAt (fun r : ℝ ↦ (r:ℂ)) 1 K y := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := y)).hasDerivWithinAt (s := K)
  have h₁ := h₀.add (hz K hK hc hcv y hy)
  have h₂ := (hΦ t).comp_hasDerivWithinAt_of_eq y h₁ (by
    rw [Pi.add_apply,rep_of_mem z (hK hy)])
  rw [rep_of_mem _ (hK hy)]
  change HasDerivWithinAt (rep u) (v t + v t*z' t) K y
  rw [hv]
  rw [mul_add,mul_one,rep_of_mem z' (hK hy)] at h₂
  refine HasDerivWithinAt.congr_of_mem h₂ ?_ hy
  intro r hr
  rw [rep_of_mem _ (hK hr),hu,Function.comp_apply,Pi.add_apply,rep_of_mem _ (hK hr)]

abbrev Profile (E : Set ℝ) := ℝ → C(E,ℂ)

variable (U Z : ℕ → Profile E)

/-- D n i is the nth y-derivative of the shifted exterior derivative
of order i. The recurrence is applied to physical profiles. -/
def D (n i : ℕ) : Profile E :=
  match n with
  | 0 => U i
  | n+1 => D n (i+1) + ∑ j ∈ Finset.range (n+1),
      if _ : j ≤ n then (n.choose j : ℂ) • (D j (i+1) * Z (n+1-j)) else 0
termination_by n
decreasing_by all_goals omega

@[simp] theorem D_zero (i : ℕ) : D U Z 0 i = U i := by rw [D]

theorem D_step (n i : ℕ) :
    D U Z (n+1) i = D U Z n (i+1) + ∑ j ∈ Finset.range (n+1),
      (n.choose j : ℂ) • (D U Z j (i+1) * Z (n+1-j)) := by
  rw [D]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ dite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- At order one this is exactly U 1. -/
def remainder (n i : ℕ) : Profile E :=
  D U Z n (i+1) + ∑ j ∈ (Finset.range (n+1)).erase 0,
    (n.choose j : ℂ) • (D U Z j (i+1) * Z (n+1-j))

@[simp] theorem remainder_zero (i : ℕ) : remainder U Z 0 i = U (i+1) := by
  simp [remainder]

theorem split (n i : ℕ) :
    D U Z (n+1) i = U (i+1) * Z (n+1) + remainder U Z n i := by
  rw [D_step,remainder,← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos n))]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_smul,D_zero,Nat.sub_zero]
  ac_rfl

theorem pair_D (hU : ∀ i x, Pair E (U i x) (U (i+1) x + U (i+1) x * Z 1 x))
    (hZ : ∀ j, j < m → ∀ x, Pair E (Z j x) (Z (j+1) x)) (hn : n < m) (i : ℕ) (x : ℝ) :
    Pair E (D U Z n i x) (D U Z (n+1) i x) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => simpa [D_step] using hU i x
    | succ n =>
      rw [D_step U Z (n+1),D_step U Z n i]
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply]
      refine pair_add E (ih n (by omega) (by omega) (i+1)) ?_
      let w := fun j ↦ D U Z j (i+1) x * Z (n+1+1-j) x
      rw [← pascal_sum n w]
      refine pair_sum E ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply pair_smul
      unfold w
      rw [Nat.add_sub_add_right,show n+1+1-j = n+1-j+1 by omega]
      exact pair_mul E (ih j (by omega) (by omega) (i+1))
        (hZ (n+1-j) (by omega) x)

variable [CompactSpace E]

section Spectrum

variable {U Z} {u v : Profile E} {B C : ℝ≥0∞}

/-- The weighted norm, allowing an infinite value at a radius where
only the unweighted top derivative is known to be integrable. -/
def size {X : Type*} [NormedAddCommGroup X] (μ : Measure ℝ) (ρ : ℝ) (f : ℝ → X) :=
  bracket μ ρ (fun k ↦ ‖f k‖ₑ)

/-- A coefficient for the entire physical profile, including both
endpoints of each component of E. -/
def Spectrum (μ : Measure ℝ) (ρ : ℝ) (u : Profile E) (B : ℝ≥0∞) : Prop :=
  ∃ f : Profile E, Integrable f μ ∧ synth μ f = u ∧ size μ ρ f ≤ B

theorem Spectrum.mono (h : Spectrum μ ρ u B) (hb : B ≤ C) : Spectrum μ ρ u C := by
  obtain ⟨f,hf,he,hb'⟩ := h
  exact ⟨f,hf,he,hb'.trans hb⟩

theorem size_add {X : Type*} [NormedAddCommGroup X] {f g : ℝ → X}
    (hf : Integrable f μ) (hg : Integrable g μ) (ρ : ℝ) :
    size μ ρ (f+g) ≤ size μ ρ f + size μ ρ g := by
  unfold size
  rw [← TameNorm.bracket_add hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm]
  exact bracket_mono (ae_of_all _ fun k ↦ eNorm_add_le _ _) _

theorem synth_add {f g : Profile E} (hf : Integrable f μ) (hg : Integrable g μ) :
    synth μ (f+g) = synth μ f + synth μ g := by
  ext x : 1
  simp only [synth,Pi.add_apply,smul_add]
  exact integral_add (Push.integrable_phase (S := id) hf measurable_id x)
    (Push.integrable_phase (S := id) hg measurable_id x)

theorem Spectrum.add (hu : Spectrum μ ρ u B) (hv : Spectrum μ ρ v C) :
    Spectrum μ ρ (u+v) (B+C) := by
  obtain ⟨f,hf,rfl,hb⟩ := hu
  obtain ⟨g,hg,rfl,hc⟩ := hv
  exact ⟨f+g,hf.add hg,synth_add hf hg,(size_add hf hg ρ).trans (add_le_add hb hc)⟩

theorem Spectrum.scale (hu : Spectrum μ ρ u B) (n : ℕ) :
    Spectrum μ ρ ((n:ℂ) • u) (n * B) := by
  obtain ⟨f,hf,rfl,hb⟩ := hu
  refine ⟨(n:ℂ) • f, hf.smul _, ?_, ?_⟩
  · funext x
    unfold synth
    simp_rw [Pi.smul_apply,smul_comm _ (n:ℂ),integral_smul]
  · apply le_trans _ (mul_le_mul_right hb n)
    unfold size
    rw [TameNorm.bracket_ae (hf.smul (n:ℂ)).aestronglyMeasurable.eNorm,
      TameNorm.bracket_ae hf.aestronglyMeasurable.eNorm,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    apply lintegral_mono
    intro k
    simp only [Pi.smul_apply,eNorm_smul,← ofReal_norm (n:ℂ),Complex.norm_natCast,ENNReal.ofReal_natCast,mul_assoc,le_refl]

theorem Spectrum.sum {ι : Type*} {u : ι → Profile E} {b : ι → ℝ≥0∞} (s : Finset ι)
    (h : ∀ j ∈ s, Spectrum μ ρ (u j) (b j)) :
    Spectrum μ ρ (∑ j ∈ s, u j) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0,integrable_zero _ _ _,?_,?_⟩
    · ext x : 1
      simp [synth]
    · simp [size,Wiener.bracket,Wiener.mass]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

variable [SigmaFinite μ]

theorem conv_ac (hm : StripMeasure μ) : (μ ∗ μ) ≪ μ := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · exact Wiener.mixed_conv_ac
  · exact Wiener.first_conv_ac N hN

theorem Spectrum.mul (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hu : Spectrum μ ρ u B) (hv : Spectrum μ ρ v C) :
    Spectrum μ ρ (u*v) (B*C) := by
  obtain ⟨f,hf,rfl,hb⟩ := hu
  obtain ⟨g,hg,rfl,hc⟩ := hv
  obtain ⟨p,hp,he,hg'⟩ := mul_product (conv_ac hm) hf hg
  simp only [ofReal_norm] at hg'
  refine ⟨p,hp,funext he,?_⟩
  exact (bracket_mono hg' ρ).trans ((bracket_star (conv_ac hm) hρ _ _).trans
    (mul_le_mul' hb hc))

end Spectrum

section Estimates

variable [SigmaFinite μ] {U Z} {A M : ℝ≥0∞}

/-- Deliberately crude, but depends only on the order. -/
def cost : ℕ → ℕ
  | 0 => 1
  | n+1 => cost n + 2^n * cost n

def allowance (n : ℕ) (A M : ℝ≥0∞) := (cost n : ℝ≥0∞) * A * (1+M)^n

theorem allowance_step (n : ℕ) (A M : ℝ≥0∞) :
    allowance n A M + (2:ℝ≥0∞)^n * (allowance n A M * M) ≤ allowance (n+1) A M := by
  have hu : allowance n A M * (1+M) + 2^n * (allowance n A M * (1+M)) =
      allowance (n+1) A M := by
    unfold allowance
    rw [cost, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ (1+M)]
    ring
  rw [← hu]
  exact add_le_add (le_mul_of_one_le_right zero_le (le_add_right le_rfl))
    (mul_le_mul_right (mul_le_mul_right (le_add_left le_rfl) _) _)

theorem sum_choose_le (s : Finset ℕ) (hs : s ⊆ Finset.range (n+1)) (B : ℝ≥0∞) :
    ∑ j ∈ s, (n.choose j : ℝ≥0∞) * B ≤ 2^n * B := by
  rw [← Finset.sum_mul]
  apply mul_le_mul_left
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ zero_le)).trans
  exact_mod_cast (Nat.sum_range_choose n).le

theorem spectrum_step (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (i : ℕ)
    (hu : ∀ j ≤ n, Spectrum μ ρ (D U Z j (i+1)) (allowance n A M))
    (s : Finset ℕ) (hs : s ⊆ Finset.range (n+1))
    (hz : ∀ j ∈ s, Spectrum μ ρ (Z (n+1-j)) M) :
    Spectrum μ ρ (D U Z n (i+1) + ∑ j ∈ s,
      (n.choose j : ℂ) • (D U Z j (i+1) * Z (n+1-j))) (allowance (n+1) A M) := by
  refine ((hu n le_rfl).add (Spectrum.sum (b := fun j ↦
    (n.choose j : ℝ≥0∞) * (allowance n A M * M)) s ?_)).mono
    ((add_le_add le_rfl (sum_choose_le s hs _)).trans (allowance_step n A M))
  intro j hj
  exact ((hu j (Nat.le_of_lt_succ <| Finset.mem_range.mp (hs hj))).mul hm hρ
    (hz j hj)).scale (n.choose j)

/-- Uniform in the exterior shift i, counting i+j against the same
budget. Only the first n graph derivatives are used. -/
theorem spectrum_through (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hU : ∀ i ≤ m, Spectrum μ ρ (U i) A)
    (hZ : ∀ j, 1 ≤ j → j ≤ n → Spectrum μ ρ (Z j) M)
    (j i : ℕ) (hj : j ≤ n) (hi : i+j ≤ m) :
    Spectrum μ ρ (D U Z j i) (allowance n A M) := by
  induction n generalizing i j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simpa [allowance,cost] using hU i (by omega)
  | succ n ih =>
    have hz := fun j h1 (hj : j ≤ n) ↦ hZ j h1 (by omega)
    rcases lt_or_eq_of_le hj with hj|rfl
    · exact (ih hz j i (by omega) hi).mono ((le_add_right le_rfl).trans (allowance_step n A M))
    rw [D_step]
    apply spectrum_step hm hρ _ (fun k hk ↦ ih hz k (i+1) hk (by omega)) _ (by rfl)
    intro k hk
    have := Finset.mem_range.mp hk
    exact hZ _ (by omega) (by omega)

/-- The top derivative of Z is not used, even when its weighted
norm is infinite. -/
theorem spectrum_remainder (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hU : ∀ i ≤ n+1, Spectrum μ ρ (U i) A)
    (hZ : ∀ j, 1 ≤ j → j ≤ n → Spectrum μ ρ (Z j) M) :
    Spectrum μ ρ (remainder U Z n 0) (allowance (n+1) A M) := by
  unfold remainder
  apply spectrum_step hm hρ _ (fun j hj ↦
    spectrum_through hm hρ hU hZ j 1 hj (by omega)) _ (Finset.erase_subset _ _)
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hj
  have := Finset.mem_range.mp h₂
  exact hZ _ (by omega) (by omega)

end Estimates

section Packing

variable {U Z}

/-- Pack a family of synthesized derivative coordinates into one genuine
Cᵐ density. The quotient by the closed derivative relations detects
incompatibility, and the Fourier transform on that quotient is injective.
This also treats discrete frequencies, including zero. -/
theorem pack (hm : StripMeasure μ) (f : Fin (m+1) → Profile E)
    (hf : ∀ i, Integrable (f i) μ)
    (hp : ∀ i : Fin m, ∀ x,
      Pair E (synth μ (f i.castSucc) x) (synth μ (f i.succ) x)) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      ∀ᵐ k ∂μ, ∀ i, coord E m i (G k) = f i k := by
  classical
  let V : ℝ → ArraySpace E m := fun k ↦ WithLp.toLp 1 (fun i ↦ f i k)
  have hi : Integrable V μ := integrable_piLp_iff.mpr hf
  have hv (x : ℝ) (j : Fin (m+1)) : synth μ V x j = synth μ (f j) x :=
    (synth_map (PiLp.proj 1 _ j) hi x).symm
  have hs (x : ℝ) : synth μ V x ∈ space E m := by
    intro j
    rw [hv,hv]
    exact hp j x
  have hclosed := closed_space E m
  let Q := (space E m).mkQL
  have hq (z : ArraySpace E m) : Q z = 0 ↔ z ∈ space E m :=
    Submodule.Quotient.mk_eq_zero (space E m)
  have hm' : ∀ᵐ k ∂μ, V k ∈ space E m := by
    have he : synth μ (fun k ↦ Q (V k)) = synth μ 0 := by
      funext x
      rw [synth_map Q hi, (hq _).mpr (hs x)]
      simp [synth]
    filter_upwards [hm.injective (Q.integrable_comp hi) (integrable_zero _ _ _) he] with k hk
    exact (hq _).mp hk
  let G : ℝ → Jet E m := fun k ↦ if h : V k ∈ space E m then ⟨V k,h⟩ else 0
  have he : (fun k ↦ (G k).val) =ᵐ[μ] V := by
    filter_upwards [hm'] with k hk
    simp [G,hk]
  have hg : Integrable (fun k ↦ (G k).val) μ := hi.congr he.symm
  refine ⟨G,⟨?_,hg.hasFiniteIntegral⟩,?_⟩
  · exact Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hg.aestronglyMeasurable
  · filter_upwards [he] with k hk i
    exact congrArg (fun z : ArraySpace E m ↦ z i) hk

theorem size_jet {G : ℝ → Jet E m} (hG : Integrable G μ) (ρ : ℝ) :
    size μ ρ G = ∑ i, size μ ρ (fun k ↦ coord E m i (G k)) := by
  have hc (i : Fin (m+1)) := (coord E m i).integrable_comp hG
  have he (k : ℝ) : ‖G k‖ₑ = ∑ i, ‖coord E m i (G k)‖ₑ := by
    rw [← ofReal_norm,norm_eq_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [ofReal_norm]
  simp only [size,TameNorm.bracket_ae hG.aestronglyMeasurable.eNorm]
  simp_rw [he,Finset.sum_mul]
  rw [lintegral_finsetSum' _ (fun i _ ↦ (hc i).aestronglyMeasurable.eNorm.fun_mul
    (Wiener.measurable_analytic ρ).aemeasurable)]
  exact Finset.sum_congr rfl fun i _ ↦ (TameNorm.bracket_ae (hc i).aestronglyMeasurable.eNorm).symm

theorem size_congr {X : Type*} [NormedAddCommGroup X] {f g : ℝ → X}
    (he : f =ᵐ[μ] g) (ρ : ℝ) : size μ ρ f = size μ ρ g := by
  have he' : (fun k ↦ ‖f k‖ₑ) =ᵐ[μ] fun k ↦ ‖g k‖ₑ := he.fun_comp (‖·‖ₑ)
  exact le_antisymm (bracket_mono he'.le ρ) (bracket_mono he'.symm.le ρ)

theorem pack_spectrum (hm : StripMeasure μ) (F : ℕ → Profile E) {B : ℝ≥0∞}
    (hp : ∀ j < m, ∀ x, Pair E (F j x) (F (j+1) x))
    (h : ∀ j ≤ m, Spectrum μ ρ (F j) B) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      (∀ j ≤ m, synth μ (fun k ↦ component E m j (G k)) = F j) ∧
      size μ ρ G ≤ (m+1:ℕ) * B := by
  choose f hf he hb using fun i : Fin (m+1) ↦ h i.val (Nat.le_of_lt_succ i.isLt)
  obtain ⟨G,hG,hg⟩ := pack hm f hf <| by
    intro i x
    rw [he,he]
    exact hp i.val i.isLt x
  have he' (i : Fin (m+1)) : (fun k ↦ coord E m i (G k)) =ᵐ[μ] f i :=
    hg.mono fun k hk ↦ hk i
  refine ⟨G,hG,?_,?_⟩
  · intro j hj
    rw [component_eq E m hj,← he ⟨j,Nat.lt_succ_of_le hj⟩]
    funext x
    exact integral_congr_ae ((he' ⟨j,Nat.lt_succ_of_le hj⟩).mono fun k hk ↦
      congrArg (fun a ↦ Complex.exp (↑(k*x)*Complex.I) • a) hk)
  · rw [size_jet hG]
    calc
      _ ≤ ∑ _i : Fin (m+1), B := Finset.sum_le_sum fun i _ ↦
        (size_congr (he' i) ρ).le.trans (hb i)
      _ = _ := by simp

end Packing

section Assembly

variable {U Z}

/-- The rth Fourier coefficient of the y-derivative, with its entire
continuous vertical profile retained. -/
def entry (Z : ℝ → Jet E m) (r : ℕ) : Profile E := fun k ↦ component E m r (Z k)

def spatial (μ : Measure ℝ) (Z : ℝ → Jet E m) (r : ℕ) : Profile E :=
  synth μ (entry Z r)

def lower (Z : ℝ → Jet E (n+1)) : ℝ → Jet E n :=
  fun k ↦ ModeVarying.lower (Nat.le_succ n) (Z k)

theorem size_eq_mass {X : Type*} [NormedAddCommGroup X] {f : ℝ → X}
    (hf : AEStronglyMeasurable f μ) (ρ L : ℝ) :
    size μ ρ f = AnalyticGraph.mass μ 0 ρ L f := by
  simp [size,AnalyticGraph.mass_bracket hf]

theorem entry_spectrum {Z : ℝ → Jet E m} (hZ : Integrable Z μ) (ρ : ℝ) (r : ℕ) :
    Spectrum μ ρ (spatial μ Z r) (size μ ρ Z) := by
  refine ⟨entry Z r,(component E m r).integrable_comp hZ,rfl,?_⟩
  apply bracket_mono
  refine ae_of_all _ fun k ↦ ?_
  exact (show ‖component E m r (Z k)‖ₑ ≤ ‖Z k‖ₑ by
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_component_le E m _ _))

theorem lower_spectrum {Z : ℝ → Jet E (n+1)} (hZ : Integrable Z μ) (ρ : ℝ)
    (r : ℕ) (hr : r ≤ n) :
    Spectrum μ ρ (spatial μ Z r) (size μ ρ (lower Z)) := by
  have he : entry (lower Z) r = entry Z r :=
    funext fun _ ↦ ModeVarying.lower_component (Nat.le_succ n) hr _
  have hi := (ModeVarying.lower (E := E) (Nat.le_succ n)).integrable_comp hZ
  change Integrable (lower Z) μ at hi
  simpa only [spatial,he] using entry_spectrum hi ρ r

theorem pair_spatial {Z : ℝ → Jet E m} (hZ : Integrable Z μ)
    (j : ℕ) (hj : j < m) (x : ℝ) :
    Pair E (spatial μ Z j x) (spatial μ Z (j+1) x) := by
  unfold spatial entry
  rw [synth_map _ hZ,synth_map _ hZ]
  exact pair_component E m (synth μ Z x) hj

variable [SigmaFinite μ]

/-- The frequency-dependent bound of nl:N4(c) before estimation of
the exterior Taylor coefficients. The remainder itself is represented
by an integrable profile even when its weighted norm is infinite. -/
theorem vertical (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    {Z : ℝ → Jet E (n+1)} (hZ : Integrable Z μ) {A B : ℝ≥0∞}
    (hU : ∀ i ≤ n+1, Spectrum μ ρ (U i) A)
    (h₁ : Spectrum μ ρ (U 1) B)
    (hchain : ∀ i x, Pair E (U i x) (U (i+1) x + U (i+1) x * spatial μ Z 1 x)) :
    ∃ G : ℝ → Jet E (n+1), Integrable G μ ∧
      (∀ j ≤ n+1, spatial μ G j = D U (spatial μ Z) j 0) ∧
      size μ ρ G ≤ (n+2:ℕ) * allowance (n+1) A (size μ ρ Z) ∧
      ∃ w R : Profile E, Integrable w μ ∧ Integrable R μ ∧ synth μ w = U 1 ∧
        synth μ R = remainder U (spatial μ Z) n 0 ∧ size μ ρ w ≤ B ∧
        size μ ρ R ≤ allowance (n+1) A (size μ ρ (lower Z)) ∧
        ∀ᵐ k ∂μ, ‖entry G (n+1) k‖ₑ ≤
          Wiener.star μ (fun t ↦ ‖w t‖ₑ) (fun t ↦ ‖entry Z (n+1) t‖ₑ) k + ‖R k‖ₑ := by
  obtain ⟨G,hG,he,hb⟩ := pack_spectrum (m := n+1) hm (fun j ↦ D U (spatial μ Z) j 0)
    (fun j hj x ↦ pair_D _ _ hchain (pair_spatial hZ) hj 0 x)
    (fun j hj ↦ spectrum_through hm hρ hU (fun j _ _ ↦ entry_spectrum hZ ρ j)
      j 0 hj (by omega))
  obtain ⟨w,hw,hw',hwB⟩ := h₁
  obtain ⟨R,hR,hR',hRA⟩ := spectrum_remainder hm hρ hU
    (fun j _ hj ↦ lower_spectrum hZ ρ j hj)
  refine ⟨G,hG,he,hb,w,R,hw,hR,hw',hR',hwB,hRA,?_⟩
  have hz : Integrable (entry Z (n+1)) μ := (component E _ _).integrable_comp hZ
  obtain ⟨V,hV,hv,hvb⟩ := mul_product (conv_ac hm) hw hz
  have hi : Integrable (entry G (n+1)) μ := (component E _ _).integrable_comp hG
  have heq : entry G (n+1) =ᵐ[μ] V + R := by
    apply hm.injective hi (hV.add hR)
    change synth μ (fun k ↦ component E (n+1) (n+1) (G k)) = _
    rw [he _ le_rfl,synth_add hV hR,hR',split]
    have hv' : synth μ V = synth μ w * synth μ (entry Z (n+1)) := funext hv
    rw [hv',hw']
    rfl
  simp only [ofReal_norm] at hvb
  filter_upwards [heq,hvb] with k hk hk'
  rw [hk,Pi.add_apply]
  exact (eNorm_add_le _ _).trans (add_le_add hk' le_rfl)

end Assembly

section Coefficients

/-- The Cauchy constant for the qth Taylor term after i derivatives. -/
def coefficient (i q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((i+q).factorial:ℝ) / q.factorial * (20/3)^(i+q))

def bound (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((i.factorial:ℝ) * (20/3)^i * (1/(1-5/24)^(i+1)))

theorem bound_finite (i : ℕ) : bound i < ⊤ := ENNReal.ofReal_lt_top

theorem bound_one : bound 1 ≤ 11 := by
  unfold bound
  norm_num [Nat.factorial]

/-- The exact sum in nl:Psii, with no constant loss at i = 1. -/
theorem coefficient_sum (i : ℕ) :
    (∑' q : ℕ, coefficient i q * (1/32)^q) = bound i := by
  let a := fun q : ℕ ↦ ((i+q).factorial:ℝ) / q.factorial * (20/3)^(i+q) * (1/32)^q
  have hs : HasSum a ((i.factorial:ℝ) * (20/3)^i * (1/(1-5/24)^(i+1))) := by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one i
      (show ‖(5/24:ℝ)‖ < 1 by norm_num)).mul_left ((i.factorial:ℝ)*(20/3)^i) using 1
    funext q
    have he : ((i+q).factorial:ℝ) / q.factorial =
        ((q+i).choose i:ℝ) * i.factorial := by
      rw [div_eq_iff (by positivity)]
      have hn : (i+q).factorial = (q+i).choose i * i.factorial * q.factorial := by
        rw [Nat.add_comm i q,Nat.mul_right_comm]
        exact (Nat.add_choose_mul_factorial_mul_factorial q i).symm
      exact_mod_cast hn
    unfold a
    rw [he,pow_add,show (5/24:ℝ) = (20/3)*(1/32) by norm_num,mul_pow]
    ring
  rw [bound,← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by unfold a; positivity) hs.summable]
  refine tsum_congr fun q ↦ ?_
  unfold coefficient a
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ ((i+q).factorial:ℝ) /
    q.factorial * (20/3)^(i+q)),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ)<32)]
  norm_num

end Coefficients

/-- A constant depending on m only, valid for both estimates. -/
def upper (m : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range (m+1), bound i

def constant (m : ℕ) : ℝ≥0∞ := (m+1:ℕ) * (cost m : ℝ≥0∞) * upper m

theorem constant_finite (m : ℕ) : constant m < ⊤ := by
  unfold constant upper
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    (ENNReal.sum_ne_top.mpr (fun i _ ↦ (bound_finite i).ne)))

theorem upper_le (i m : ℕ) (hi : i ≤ m) : bound i ≤ upper m :=
  Finset.single_le_sum (f := bound) (fun _ _ ↦ zero_le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem allowance_id (m : ℕ) (B M : ℝ≥0∞) :
    (m+1:ℕ) * allowance m (upper m * B) M = constant m * B * (1+M)^m := by
  unfold allowance constant
  ac_rfl

theorem allowance_le (m : ℕ) (B M : ℝ≥0∞) :
    allowance m (upper m * B) M ≤ constant m * B * (1+M)^m := by
  rw [← allowance_id]
  exact le_mul_of_one_le_left zero_le (by exact_mod_cast Nat.succ_pos m)

theorem zero_atom (hm : StripMeasure μ) : μ {0} = 1 := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · exact Mixed.mixed_zero
  · exact Mixed.first_zero N hN

section Exterior

open ModeLeibniz (profile)
open scoped Gsqg.CompositionCauchy
open Gsqg.CompositionSeries (compose_hasSum eval_sum integrable_majorant small_graph series)

variable {e : ℝ} (P : CompositionCauchy.Field)

def majorant (k : ℝ) := ENNReal.ofReal (P.ψ k)

def amplitude (μ : Measure ℝ) (ρ : ℝ) := bracket μ ρ (majorant P)

def shifted (he : e ≤ 1/10) (i q : ℕ) : Profile (profile e) :=
  (((i+q).factorial:ℂ) / q.factorial) • P.coeff he (i+q)

theorem shifted_norm (he : e ≤ 1/10) (i q : ℕ) (k : ℝ) :
    ‖shifted P he i q k‖ₑ ≤ coefficient i q * majorant P k := by
  rw [shifted,Pi.smul_apply,← ofReal_norm,norm_smul,norm_div,Complex.norm_natCast,
    Complex.norm_natCast,coefficient,majorant,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.coeff_bound he _ k) (by positivity)

theorem shifted_integral (he : e ≤ 1/10) (i q : ℕ) (x : ℝ) (y : profile e) :
    (∫ k, Complex.exp (↑(k*x) * Complex.I) * shifted P he i q k y ∂μ) =
      (((i+q).factorial:ℂ) / q.factorial) *
        (∫ k, Complex.exp (↑(k*x) * Complex.I) * P.coeff he (i+q) k y ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun k ↦ ?_
  change _ * ((((i+q).factorial:ℂ) / q.factorial) * P.coeff he (i+q) k y) = _
  exact mul_left_comm _ _ _

theorem integrable_ψ (hρ : 0 ≤ ρ) (hp : amplitude P μ ρ < ⊤) : Integrable P.ψ μ :=
  integrable_majorant hρ P.ψ_measurable P.ψ_nonneg hp

variable [SigmaFinite μ]

/-- Formula nl:Psii with the shifted Taylor coefficients and the
physical iterated derivative of the exterior integral. -/
theorem Psii (hm : StripMeasure μ) (he : e ≤ 1/10) (hρ : 0 ≤ ρ)
    (hp : amplitude P μ ρ < ⊤) {Z : Profile (profile e)}
    (hz : Integrable Z μ) (hs : size μ ρ Z ≤ 1/32) (i : ℕ) :
    ∃ F : Profile (profile e), Integrable F μ ∧
      (∀ x (y : profile e), synth μ F x y =
        iteratedDeriv i (P.value μ x) ((y:ℂ) + synth μ Z x y)) ∧
      (∀ᵐ k ∂μ, ‖F k‖ₑ ≤ Wiener.star μ (majorant P)
        (series μ (fun r ↦ ‖Z r‖ₑ) (coefficient i)) k) ∧
      size μ ρ F ≤ bound i * amplitude P μ ρ := by
  have hi := integrable_ψ P hρ hp
  have ha (q : ℕ) : Integrable (shifted P he i q) μ :=
    (P.coeff_integrable hi he (i+q)).smul _
  have hb (q : ℕ) : ∀ᵐ k ∂μ, ‖shifted P he i q k‖ₑ ≤ coefficient i q * majorant P k :=
    ae_of_all _ (shifted_norm P he i q)
  obtain ⟨F,hF,hx,hb',hmass⟩ := compose_hasSum (conv_ac hm) (zero_atom hm) hρ
    hz (ae_of_all _ (fun _ ↦ le_rfl)) hs ha hb hp (coefficient_sum i).le (bound_finite i)
  refine ⟨F,hF,?_,hb',hmass⟩
  intro x y
  have h := eval_sum ha hx x y
  simp_rw [shifted_integral P] at h
  exact h.unique (P.taylor_jet hi he x y (small_graph hρ hs x y) i)

/-- Proposition 3.14(c) for the actual exterior field on the two discs.
The output is a single Cᵐ-valued Fourier coefficient. Its highest
component is controlled by a convolution and a lower-order remainder.
All weighted statements use extended norms, with no finiteness
hypothesis on the weighted top derivative. -/
theorem nl_N4c (hm : StripMeasure μ) (he : e ≤ 1/10) (hρ : 0 ≤ ρ)
    (hp : amplitude P μ ρ < ⊤) {Z : ℝ → Jet (profile e) (n+1)}
    (hz : Integrable Z μ) (hs : size μ ρ (entry Z 0) ≤ 1/32) :
    ∃ G : ℝ → Jet (profile e) (n+1), Integrable G μ ∧
      (∀ x (y : profile e), spatial μ G 0 x y =
        P.value μ x ((y:ℂ) + spatial μ Z 0 x y)) ∧
      size μ ρ G ≤ constant (n+1) * amplitude P μ ρ * (1+size μ ρ Z)^(n+1) ∧
      ∃ w R : Profile (profile e), Integrable w μ ∧ Integrable R μ ∧
        (∀ x (y : profile e), synth μ w x y =
          deriv (P.value μ x) ((y:ℂ) + spatial μ Z 0 x y)) ∧
        size μ ρ w ≤ 11 * amplitude P μ ρ ∧
        size μ ρ R ≤ constant (n+1) * amplitude P μ ρ * (1+size μ ρ (lower Z))^(n+1) ∧
        ∀ᵐ k ∂μ, ‖entry G (n+1) k‖ₑ ≤
          Wiener.star μ (fun t ↦ ‖w t‖ₑ) (fun t ↦ ‖entry Z (n+1) t‖ₑ) k + ‖R k‖ₑ := by
  have hi := (component (profile e) (n+1) 0).integrable_comp hz
  change Integrable (entry Z 0) μ at hi
  choose F hF heq hcoeff hsize using Psii P hm he hρ hp hi hs
  let U := fun i ↦ synth μ (F i)
  have hsp (i : ℕ) : Spectrum μ ρ (U i) (bound i * amplitude P μ ρ) :=
    ⟨F i,hF i,rfl,hsize i⟩
  have hU (i : ℕ) (hi : i ≤ n+1) :
      Spectrum μ ρ (U i) (upper (n+1) * amplitude P μ ρ) :=
    (hsp i).mono (mul_le_mul_left (upper_le i _ hi) _)
  have h₁ : Spectrum μ ρ (U 1) (11 * amplitude P μ ρ) :=
    (hsp 1).mono (mul_le_mul_left bound_one _)
  have hchain (i : ℕ) (x : ℝ) :
      Pair (profile e) (U i x) (U (i+1) x + U (i+1) x * spatial μ Z 1 x) := by
    refine chain_pair (Φ := iteratedDeriv i (P.value μ x))
      (Φ' := iteratedDeriv (i+1) (P.value μ x))
      (pair_spatial hz 0 (Nat.succ_pos n) x) (heq i x) (heq (i+1) x) ?_
    intro y
    apply P.value_jet (integrable_ψ P hρ hp)
    apply CompositionCauchy.ball_inside (CompositionCauchy.disc_inclusion he y.property)
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact small_graph hρ hs x y
  obtain ⟨G,hG,hv,hb,w,R,hw,hR,hw',_,hwB,hRA,hsig⟩ := vertical hm hρ hz hU h₁ hchain
  refine ⟨G,hG,?_,hb.trans_eq (allowance_id (n+1) _ _),w,R,hw,hR,?_,hwB,
    hRA.trans (allowance_le _ _ _),hsig⟩
  · intro x y
    rw [hv 0 (Nat.zero_le _),D_zero]
    simpa only [iteratedDeriv_zero,U,spatial] using heq 0 x y
  · intro x y
    rw [hw']
    simpa only [iteratedDeriv_one,U,spatial] using heq 1 x y

theorem pieces (he : e ≤ 1/10) : LocalPieces (profile e) := by
  rw [profile,union_comm]
  exact localPieces_two_intervals (by linarith : -1+e < 1-e)

omit [SigmaFinite μ] in
/-- Every component of the synthesized output, including the highest
one on all four boundaries, is a genuine within-set derivative. -/
theorem physical_jet (he : e ≤ 1/10) (hpos : 0 < e)
    {G : ℝ → Jet (profile e) m} (hG : Integrable G μ) (x : ℝ) :
    ContDiffOn ℝ m (rep (spatial μ G 0 x)) (profile e) ∧ ∀ j ≤ m,
      EqOn (iteratedDerivWithin j (rep (spatial μ G 0 x)) (profile e))
        (rep (spatial μ G j x)) (profile e) := by
  have heq (j : ℕ) : spatial μ G j x = component (profile e) m j (synth μ G x) :=
    synth_map _ hG _
  rw [heq,component_eq _ _ (Nat.zero_le m)]
  refine ⟨contDiffOn_rep _ _ (pieces he) (ModeLeibniz.unique hpos) _,?_⟩
  intro j hj
  rw [heq]
  exact component_eq_deriv _ _ (pieces he) (ModeLeibniz.unique hpos) _ hj

omit [SigmaFinite μ] in
/-- Match any C⁰ representative obtained in parts (a), (b) or (d). -/
theorem agrees (hm : StripMeasure μ) {G : ℝ → Jet E m} {F : Profile E}
    (hG : Integrable G μ) (hF : Integrable F μ)
    (h : ∀ x y, spatial μ G 0 x y = synth μ F x y) :
    entry G 0 =ᵐ[μ] F := by
  apply hm.injective ((component E m 0).integrable_comp hG) hF
  exact funext fun x ↦ ContinuousMap.ext (h x)

omit [SigmaFinite μ] in
/-- The mixed and discrete measures give the same uniqueness conclusion
in the full Cᵐ space, with no choice of boundary traces. -/
theorem unique (hm : StripMeasure μ) (he : e ≤ 1/10) (hpos : 0 < e)
    {F G : ℝ → Jet (profile e) m} (hF : Integrable F μ) (hG : Integrable G μ)
    (h : ∀ x y, spatial μ G 0 x y = spatial μ F 0 x y) : G =ᵐ[μ] F := by
  have hf := (component (profile e) m 0).integrable_comp hF
  filter_upwards [agrees hm hG hf h] with k hk
  apply coord_zero_injective _ _ (pieces he) (ModeLeibniz.unique hpos)
  exact hk

omit [SigmaFinite μ] in
theorem amplitude_eq_mass (L : ℝ) :
    amplitude P μ ρ = AnalyticGraph.mass μ 0 ρ L P.ψ := by
  rw [← size_eq_mass P.ψ_measurable.aestronglyMeasurable]
  simp only [size,amplitude,← ofReal_norm,Real.norm_of_nonneg (P.ψ_nonneg _)]
  rfl

/-- The finite-radius consequence of part (c) stated using the graph
space of the strip estimates. -/
theorem finite (hm : StripMeasure μ) (he : e ≤ 1/10) (hρ : 0 ≤ ρ) {L : ℝ}
    (hp : AnalyticGraph.mass μ 0 ρ L P.ψ < ⊤) {Z : ℝ → Jet (profile e) (n+1)}
    (hz : AnalyticGraph.IsGraph μ 0 ρ L Z)
    (hs : AnalyticGraph.mass μ 0 ρ L (entry Z 0) ≤ 1/32) :
    ∃ G : ℝ → Jet (profile e) (n+1), AnalyticGraph.IsGraph μ 0 ρ L G ∧
      (∀ x (y : profile e), spatial μ G 0 x y =
        P.value μ x ((y:ℂ) + spatial μ Z 0 x y)) ∧
      AnalyticGraph.mass μ 0 ρ L G ≤ constant (n+1) * AnalyticGraph.mass μ 0 ρ L P.ψ *
        (1+AnalyticGraph.mass μ 0 ρ L Z)^(n+1) := by
  have hi := hz.integrable hρ
  have h₀ := (component (profile e) (n+1) 0).integrable_comp hi
  change Integrable (entry Z 0) μ at h₀
  have hψ : amplitude P μ ρ < ⊤ := (amplitude_eq_mass P L).trans_lt hp
  have hz' := (size_eq_mass h₀.aestronglyMeasurable ρ L).le.trans hs
  obtain ⟨G,hG,hx,hb,_⟩ := nl_N4c P hm he hρ hψ hi hz'
  rw [size_eq_mass hG.aestronglyMeasurable ρ L,amplitude_eq_mass P L,
    size_eq_mass hz.measurable ρ L] at hb
  refine ⟨G,⟨hG.aestronglyMeasurable,hb.trans_lt ?_⟩,hx,hb⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (constant_finite _) hp)
    (ENNReal.pow_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hz.finite⟩))

/-- Apply the estimate to any previously constructed Fourier
representative of the same composition. Only the lower derivatives
of Z have to be estimated at the analytic radius. -/
theorem high_on (hm : StripMeasure μ) (he : e ≤ 1/10) (hpos : 0 < e)
    (hρ : 0 ≤ ρ) (hp : amplitude P μ ρ < ⊤)
    {Z G : ℝ → Jet (profile e) (n+1)} (hz : Integrable Z μ)
    (hs : size μ ρ (entry Z 0) ≤ 1/32) (hG : Integrable G μ)
    (hx : ∀ x (y : profile e), spatial μ G 0 x y =
      P.value μ x ((y:ℂ) + spatial μ Z 0 x y)) :
    ∃ w r : ℝ → ℝ≥0∞, AEMeasurable w μ ∧ AEMeasurable r μ ∧
      bracket μ ρ w ≤ 11 * amplitude P μ ρ ∧
      bracket μ ρ r ≤ constant (n+1) * amplitude P μ ρ * (1+size μ ρ (lower Z))^(n+1) ∧
      (size μ ρ (lower Z) < ⊤ → bracket μ ρ r < ⊤) ∧
      ∀ᵐ k ∂μ, ‖entry G (n+1) k‖ₑ ≤
        Wiener.star μ w (fun t ↦ ‖entry Z (n+1) t‖ₑ) k + r k := by
  obtain ⟨H,hH,hy,_,w,R,hw,hr,_,hwB,hrB,hsig⟩ := nl_N4c P hm he hρ hp hz hs
  have ha : G =ᵐ[μ] H := unique hm he hpos hH hG (fun x y ↦ (hx x y).trans (hy x y).symm)
  refine ⟨fun k ↦ ‖w k‖ₑ,fun k ↦ ‖R k‖ₑ,hw.aestronglyMeasurable.eNorm,
    hr.aestronglyMeasurable.eNorm,hwB,hrB,?_,?_⟩
  · intro hl
    exact hrB.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (constant_finite _) hp)
      (ENNReal.pow_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hl⟩)))
  · filter_upwards [ha,hsig] with k hk hk'
    unfold entry at *
    rwa [hk]

end Exterior

end Gsqg.CompositionHigh
