module

public import Gsqg.ModeIntegral

@[expose] public section

/-!
# Continuity of the slow multilinear coefficient

In §5, the scale, frequency tuple and vertical jets move together.
For each term of (3.21), choose the two free slots before applying
Lemma 3.6 to the remaining first derivatives. The resulting continuity
is in the full jet norm, including at zero and coincident frequencies.
-/

noncomputable section
open Set Function
namespace Gsqg.SlowContinuous
open VerticalJet ModeIntegral ModeLeibniz
open KernelFubini (Geometry params amplitude)

variable {X : Type*} [TopologicalSpace X] {n m : ℕ} {E : Set ℝ} [CompactSpace E]
  {α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

theorem params_continuous (P : X → Family (Fin n) E m) (k : X → Fin n → ℝ)
    (hl : Continuous (fun x => (P x).lambda)) (hk : Continuous k)
    (hA : ∀ i, Continuous (fun x => (P x).A i (k x i)))
    {Jp Jm : Set ℝ} (geom : Geometry E Jp Jm)
    (d : Fin n → ℕ) {s : Finset (Fin n)} (hd : ∀ i ∈ s, d i < m) :
    Continuous fun x => params (m := fun _ => m) (P x).A d geom hd (P x).scale (k x) := by
  have ha : Continuous fun x i => amplitude (m := fun _ => m) (P x).A d i (k x i) :=
    continuous_pi fun i => (component E m (d i)).continuous.comp (hA i)
  have hb : Continuous fun x i => KernelFubini.slope (m := fun _ => m) (P x).A d s i (k x i) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [KernelFubini.slope,ite_eq_left hi]
      exact (component E m (d i+1)).continuous.comp (hA i)
    · simp only [KernelFubini.slope,ite_eq_right hi]
      exact continuous_const
  exact (hl.prodMk (hk.prodMk (ha.prodMk hb))).subtype_mk _

/-- The derivative distribution may exhaust the full regularity in one
input slot. The free indices depend on this distribution only. -/
theorem term_continuous (P : X → Family (Fin n) E m) (k : X → Fin n → ℝ)
    (hα : ∀ x, (P x).α = α) (hχ : ∀ x, (P x).χ = χ) (hc : ∀ x, (P x).c = c)
    (hq : ∀ x, (P x).q = q) (hl : Continuous (fun x => (P x).lambda))
    (hk : Continuous k) (hA : ∀ i, Continuous (fun x => (P x).A i (k x i)))
    (x₀ : X) {a : Option (Fin n) → ℕ} (ha : (∑ j, a j) ≤ m) :
    ∃ F : X → C(E,ℂ), Continuous F ∧ ∀ x y, F x y = (P x).term a 0 (k x) y := by
  let B := P x₀
  have geom : Geometry E (plus B.ε) (minus B.ε) :=
    KernelFubini.geometry_intervals B.small B.upper rfl rfl B.shape
  have : Nonempty E := ⟨⟨1,B.shape.ge (Or.inl ⟨by linarith [B.small],by linarith [B.small]⟩)⟩⟩
  obtain ⟨s,hs,hd⟩ := available B.card B.order ha
  have hr := (degree_le a none).trans ha
  let qd := iteratedDeriv (a none) B.q
  have hr' : Continuous qd :=
    B.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr)
  have hs' : ∀ y ∉ E, qd y = 0 := fun _ hy => B.support_iterated hr hy
  let qE : C(E,ℂ) := ⟨fun y => qd y,hr'.comp continuous_subtypeVal⟩
  have hb (y : ℝ) : ‖qd y‖ ≤ ‖qE‖ := by
    by_cases hy : y ∈ E
    · exact qE.norm_coe_le_norm ⟨y,hy⟩
    · rw [hs' _ hy,norm_zero]
      exact norm_nonneg _
  obtain ⟨M,hM,_,_⟩ := ModeContinuity.joint_mode geom.union geom.plus geom.minus
    geom.separation hs B.alpha_pos B.alpha_lt B.nonneg B.cutoff B.cutoff_bound hr' hb hs'
  let d := fun i => a (some i)
  let p := fun x => params (m := fun _ => m) (P x).A d geom hd (P x).scale (k x)
  refine ⟨M ∘ p,M.continuous.comp (params_continuous P k hl hk hA geom d hd),?_⟩
  intro x y
  rw [comp_apply,hM,Family.term,Multilinear.spectral,mul_zero,Multilinear.phase,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  rw [(hα x).trans (hα x₀).symm,(hc x).trans (hc x₀).symm,
    (hχ x).trans (hχ x₀).symm,(hq x).trans (hq x₀).symm]
  simp only [KernelFubini.ext_eq_rep]
  rfl

/-- Each derivative is a finite sum of continuous C⁰-valued coefficients
with its own distribution of vertical derivatives. -/
theorem coordinate_continuous (P : X → Family (Fin n) E m) (k : X → Fin n → ℝ)
    (hα : ∀ x, (P x).α = α) (hχ : ∀ x, (P x).χ = χ) (hc : ∀ x, (P x).c = c)
    (hq : ∀ x, (P x).q = q) (hl : Continuous (fun x => (P x).lambda))
    (hk : Continuous k) (hA : ∀ i, Continuous (fun x => (P x).A i (k x i)))
    (x₀ : X) {r : ℕ} (hr : r ≤ m) :
    Continuous fun x => component E m r ((P x).coefficientJet 0 (k x)) := by
  let S := Finset.piAntidiag (Finset.univ : Finset (Option (Fin n))) r
  choose! F hF he using fun a (ha : a ∈ S) =>
    term_continuous P k hα hχ hc hq hl hk hA x₀
      ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)
  have he' : (fun x => component E m r ((P x).coefficientJet 0 (k x))) =
      fun x => ∑ a ∈ S, (Nat.multinomial Finset.univ a : ℂ) • F a x := by
    funext x
    ext y
    rw [(P x).coefficientJet_leibniz hr,sum_apply]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [smul_apply,smul_eq_mul,he a ha]
  rw [he']
  exact continuous_finsetSum S fun a ha =>
    (hF a ha).const_smul (Nat.multinomial Finset.univ a : ℂ)

/-- Joint continuity in the topology used by SlowPush.Kernel. No
frequency continuity is needed away from the sampled input jets. -/
theorem continuous (P : X → Family (Fin n) E m) (k : X → Fin n → ℝ)
    (hα : ∀ x, (P x).α = α) (hχ : ∀ x, (P x).χ = χ) (hc : ∀ x, (P x).c = c)
    (hq : ∀ x, (P x).q = q) (hl : Continuous (fun x => (P x).lambda))
    (hk : Continuous k) (hA : ∀ i, Continuous (fun x => (P x).A i (k x i))) :
    Continuous (fun x => (P x).coefficientJet 0 (k x)) := by
  rcases isEmpty_or_nonempty X with h|h
  · exact continuous_iff_continuousAt.mpr (fun x => isEmptyElim x)
  obtain ⟨x₀⟩ := h
  apply (ModeIntegral.embedding (P x₀).shape (P x₀).small m).continuous_iff.mpr
  exact (coordinate_continuous P k hα hχ hc hq hl hk hA x₀ (Nat.zero_le m)).prodMk
    (coordinate_continuous P k hα hχ hc hq hl hk hA x₀ le_rfl)

/-- Translation in horizontal position is compatible with the same
continuity statement, including simultaneous variation of the modes. -/
theorem continuous_phase (P : X → Family (Fin n) E m) (k : X → Fin n → ℝ)
    (hα : ∀ x, (P x).α = α) (hχ : ∀ x, (P x).χ = χ) (hc : ∀ x, (P x).c = c)
    (hq : ∀ x, (P x).q = q) (hl : Continuous (fun x => (P x).lambda))
    (hk : Continuous k) (hA : ∀ i, Continuous (fun x => (P x).A i (k x i)))
    {w : X → ℝ} (hw : Continuous w) :
    Continuous (fun x => (P x).coefficientJet (w x) (k x)) := by
  have hu : Continuous (fun x => Multilinear.phase ((∑ i, k x i)*w x)) := by
    have hs : Continuous (fun x => ∑ i, k x i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp hk
    exact (continuous_const.mul (hs.mul hw).ofReal).cexp
  apply (hu.smul (continuous P k hα hχ hc hq hl hk hA)).congr
  intro x
  change Multilinear.phase ((∑ i, k x i)*w x) • (P x).coefficientJet 0 (k x) = _
  simp only [Family.coefficientJet,mul_zero,Multilinear.phase,
    Complex.ofReal_zero,Complex.exp_zero,one_smul]

end Gsqg.SlowContinuous
