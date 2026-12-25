module

public import Gsqg.StripEstimate

@[expose] public section

/-!
# From positive derivative bounds to all orders in `ou:V0`

Oddness fixes the value at the origin. On the closed square this recovers
the missing zeroth derivative with one factor Rb/d. The self term uses
η = 1/3. The two terms from the later strips can each use η = 1/6.
-/

noncomputable section
open Set Filter Metric Module Real
open scoped Topology ContDiff

namespace Gsqg.StripFraction
open StripRegions (Rect)
open MixedDeriv StripEstimate StripGevrey Compactness

variable {α D A B d R η C : ℝ} {ρ : ℝ → ℝ} {f g : Point → Point}

structure Fraction (η α D A d R : ℝ) (F : Point → Point) : Prop where
  smooth : ∀ x ∈ box R, ContDiffAt ℝ ∞ F x
  bound : ∀ w : List (Fin 2), ∀ x ∈ box R,
    Kernel.radius (jet w F x) ≤ η * fieldBounds α D A d w.length

theorem Fraction.third (h : Fraction (1/3) α D A d R f) : Third α D A d R f :=
  ⟨h.smooth,h.bound⟩

theorem Fraction.mono (hd : 0 < d) (hD : 0 < D) (hA : 0 ≤ A)
    (hη : 0 ≤ η) (hle : A ≤ B) (h : Fraction η α D A d R f) :
    Fraction η α D B d R f := by
  refine ⟨h.smooth,?_⟩
  intro w x hx
  apply (h.bound w x hx).trans
  unfold fieldBounds
  gcongr

theorem add_sixths (hr : 0 < R) (hf : Fraction (1/6) α D A d R f)
    (hg : Fraction (1/6) α D A d R g) : Third α D A d R (f + g) := by
  have hs : ∀ x ∈ box R, ContDiffAt ℝ ∞ (f + g) x :=
    fun x hx => (hf.smooth x hx).add (hg.smooth x hx)
  refine ⟨hs,?_⟩
  intro w x hx
  rw [jet_sum hr hs hf.smooth hg.smooth (eqOn_refl _ _) w hx,Pi.add_apply,
    ← StripProjection.norm_encode,map_add]
  refine (norm_add_le _ _).trans ?_
  simp only [StripProjection.norm_encode]
  linarith [hf.bound w x hx,hg.bound w x hx]

private theorem operator_bound {x : Point} {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i : Fin 2, Kernel.radius (jet [i] f x) ≤ L) :
    ‖fderiv ℝ f x‖ ≤ 2*L := by
  refine (fderiv ℝ f x).opNorm_le_bound (by positivity) fun u => ?_
  let M := fderiv ℝ f x
  have h₁ : ‖M (1,0)‖ ≤ L := by
    simpa only [jet_cons,jet_nil,Basis.finTwoProd_zero] using
      (Kernel.norm_le_radius _).trans (hb 0)
  have h₂ : ‖M (0,1)‖ ≤ L := by
    simpa only [jet_cons,jet_nil,Basis.finTwoProd_one] using
      (Kernel.norm_le_radius _).trans (hb 1)
  have he : M u = u.1 • M (1,0) + u.2 • M (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  change ‖M u‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have h₃ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₄ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  refine (add_le_add (mul_le_mul h₃ h₁ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul h₄ h₂ (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

/-- One smallness condition, uniform in space and independent of the order
of differentiation, suffices for the whole family of estimates. -/
theorem of_positive (hr : 0 < R) (hd : 0 < d) (hA : 0 < A) (hD : 0 < D) (hη : 0 ≤ η)
    (hs : ∀ x ∈ box R, ContDiffAt ℝ ∞ f x) (ho : ∀ x, f (-x) = -f x)
    {b : Point → ℝ} (hb : ∀ x, 0 ≤ b x)
    (hsmall : ∀ x ∈ box R, (1 + 8*R*A/d) * b x ≤ η * D^(-α/2))
    (he : ∀ x ∈ box R, ∀ w : List (Fin 2), 1 ≤ w.length →
      Kernel.radius (jet w f x) ≤ b x * A^(w.length+1) * (w.length.factorial:ℝ)^2 / d^w.length) :
    Fraction η α D A d R f := by
  refine ⟨hs,?_⟩
  intro w x hx
  by_cases hw : 1 ≤ w.length
  · have hx' : b x ≤ η * D^(-α/2) := by
      apply le_trans _ (hsmall x hx)
      exact le_mul_of_one_le_left (hb x) (le_add_of_nonneg_right (by positivity))
    refine (he x hx w hw).trans ?_
    unfold fieldBounds
    rw [← mul_div_assoc,← mul_assoc,← mul_assoc]
    gcongr
  have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
  let L := η * D^(-α/2) * A / (8*R)
  have hL : 0 ≤ L := by unfold L;positivity
  have hgrad (y : Point) (hy : y ∈ box R) : ‖fderiv ℝ f y‖ ≤ 2*L := by
    apply operator_bound hL
    intro i
    have h := he y hy [i] (by simp)
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_add,
      Nat.factorial_one,Nat.cast_one,one_pow,mul_one,pow_one] at h
    refine h.trans ?_
    have hy' : 8*R*A/d * b y ≤ η * D^(-α/2) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hb y)).trans (hsmall y hy)
    unfold L
    rw [le_div_iff₀ (by positivity : (0:ℝ)<8*R)]
    exact (show b y * A^2 / d * (8*R) = 8*R*A/d * b y * A by ring).le.trans
      (mul_le_mul_of_nonneg_right hy' hA.le)
  have hz : (0:Point) ∈ box R := mem_closedBall_self (by positivity)
  have hdiff := (convex_closedBall (0:Point) (2*R)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hs y hy).differentiableAt (by simp)) hgrad hz hx
  have hzero : f 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    exact Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst h.symm))
      (eq_zero_of_neg_eq (congrArg Prod.snd h.symm))
  rw [hzero,sub_zero,sub_zero] at hdiff
  rw [hnil,jet_nil,fieldBounds]
  simp only [List.length_nil,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,pow_one,one_pow,
    pow_zero,mul_one,div_one]
  refine (Kernel.radius_le _).trans (mul_le_mul_of_nonneg_left
    (hdiff.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
      (by positivity))) (by norm_num) |>.trans_eq ?_)
  unfold L
  field_simp
  ring


/-- The self and exterior late terms use the same constant. The mass
assumption involves no derivative index. -/
theorem packet_fraction (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (hρ : ∀ t, ρ (-t) = ρ t) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {s : Set Point}, s ⊆ cell → MeasurableSet s → (∀ x, -x ∈ s ↔ x ∈ s) →
      ∀ {f : Field}, ContDiff ℝ ∞ f → (∀ y, f (-y) = f y) →
      ∀ {R D d η : ℝ}, 0 < R → 0 < D → 0 < d → 0 ≤ η → N.δ p*d ≤ 1 →
      2*N.δ p*(2*R) < π/2 → ∀ a : ℝ,
      (∀ x ∈ box R, (1 + 8*R*A/d) * (2 * (|a| * N.δ p^(-α) * d * mass N p s f α d x))
        ≤ η * D^(-α/2)) → Fraction η α D A d R (packet N p s f α ρ d a) := by
  obtain ⟨A,hA,ha⟩ := packet_bound hα h1 hc
  refine ⟨A,hA,?_⟩
  intro X _ N p s hs hm he f hf ho R D d η hr hD hd hη hd' hsmall a hmass
  have hx (x : Point) (hz : x ∈ box R) : ‖N.forward p x‖ < π/2 :=
    ((N.forward_norm p x).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
      (mul_nonneg (by norm_num) (N.pos p).le))).trans_lt hsmall
  refine of_positive hr hd hA hD hη
    (fun x hz => packet_smooth N p hs hf hα h1 hc d a (hx x hz))
    (packet_odd N p hm he ho hρ α d a) ?_ hmass
    (fun x hz => ha N p hs hf hd hd' a x (hx x hz))
  intro x
  have := mass_nonneg N p s f α hd x
  have := N.pos p
  positivity

end Gsqg.StripFraction
