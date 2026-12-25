module

public import Gsqg.StripTrace
public import Gsqg.HeatGevrey

@[expose] public section

/-!
# Scale cancellation and the field criterion in `ou:V0`

The bound in `ou:kd` is uniform in the rotation, physical width and
cutoff length. We keep the Euclidean length in its denominator. Passing
from the operator norm to coordinate derivatives costs one fixed factor.
-/

noncomputable section
open Set Filter Metric Real Module
open scoped Topology ContDiff

namespace Gsqg.StripGevrey

open StripRegions (Rect)
open MovingFrame MixedDeriv

variable {α C d : ℝ} {ρ : ℝ → ℝ} {z : Point}
variable {X : Type*} [TopologicalSpace X]

section Coordinates
variable {f : Point → Point}

theorem jet_smooth_at (h : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    ContDiffAt ℝ ∞ (jet w f) z := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem jet_derivative (h : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (jet w f) z‖ ≤ ‖iteratedFDeriv ℝ (n+w.length) f z‖ := by
  induction w generalizing n with
  | nil => simp
  | cons i w ih =>
    have he : ‖Basis.finTwoProd ℝ i‖ = 1 := by fin_cases i <;> simp [Prod.norm_def]
    have hd := norm_iteratedFDeriv_clm_apply_const (x := z) (c := Basis.finTwoProd ℝ i)
      ((jet_smooth_at h w).fderiv_right (m := ∞) (by simp)) (n := n) (by simp)
    rw [he,one_mul,norm_iteratedFDeriv_fderiv] at hd
    rw [jet_cons,List.length_cons,show n+(w.length+1)=n+1+w.length by omega]
    exact hd.trans (ih (n+1))

theorem jet_bound (h : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    ‖jet w f z‖ ≤ ‖iteratedFDeriv ℝ w.length f z‖ := by
  have h₀ := jet_derivative h w 0
  rw [Nat.zero_add,norm_iteratedFDeriv_zero] at h₀
  exact h₀

theorem jet_radius (h : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    Kernel.radius (jet w f z) ≤ 2 * ‖iteratedFDeriv ℝ w.length f z‖ :=
  (Kernel.radius_le _).trans (mul_le_mul_of_nonneg_left (jet_bound h w) (by norm_num))

theorem comp_bound {U : Set Point} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (A B : Mat) (hz : A z ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (B ∘ f ∘ A) z‖ ≤ ‖B‖ * (‖iteratedFDeriv ℝ n f (A z)‖ * ‖A‖^n) := by
  have h := ho.preimage A.continuous
  have hx : z ∈ A ⁻¹' U := hz
  have hj := (hf.contDiffAt (ho.mem_nhds hz)).comp z A.contDiff.contDiffAt
  refine (B.norm_iteratedFDeriv_comp_left hj (by simp : (n : WithTop ℕ∞) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he := A.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn h.uniqueDiffOn hz
    (by simp : (n : WithTop ℕ∞) ≤ ∞)
  rw [iteratedFDerivWithin_of_isOpen n h hx,iteratedFDerivWithin_of_isOpen n ho hz] at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ n f (A z))
      (fun _ => A))

end Coordinates

section Kernel
variable (N : Rect X) (p : X)

theorem forward_radius (x : Point) :
    Kernel.radius (N.forward p x) = N.δ p * Kernel.radius x := by
  change Kernel.radius (N.δ p • rotation (N.e p) x) = _
  rw [Kernel.radius_smul (N.pos p)]
  congr 1
  exact (HeatCutoff.transpose_radius (N.unit p) (rotation (N.e p) x)).symm.trans
    (by rw [transpose_rotation (N.unit p)])

theorem forward_bound : ‖N.forward p‖ ≤ 2*N.δ p :=
  (N.forward p).opNorm_le_bound (mul_nonneg (by norm_num) (N.pos p).le)
    (fun x => (N.forward_norm p x).2)

def scaled (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) (ζ : Point) :=
  (N.δ p)^(1+α) • transpose (N.e p)
    (HeatCutoff.error α ρ (N.δ p*d) (N.e p) (N.forward p ζ))

theorem scaled_eq (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) (ζ : Point) :
    scaled N p α ρ d ζ =
    (N.δ p)^(1+α) • transpose (N.e p)
      (StripRemainder.error α ρ d (N.inverse p) (N.forward p ζ)) := by
  rw [scaled,HeatCutoff.error_eq,StripRemainder.error,Rect.inverse,smul_smul,mul_inv_rev]

theorem scaled_smooth (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (d : ℝ) (hz : ‖N.forward p z‖ ≤ 3*π/2) :
    ContDiffAt ℝ ∞ (scaled N p α ρ d) z :=
  ((transpose (N.e p)).contDiff.contDiffAt.comp z
    (((HeatCutoff.error_smooth hα h1 hc (N.δ p*d) (N.e p)).contDiffAt
      (isOpen_ball.mem_nhds (HeatRegularity.box_mem hz))).comp z
      (N.forward p).contDiff.contDiffAt)).const_smul _

private theorem cancel {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 < r) (α : ℝ) (n : ℕ) :
    (δ^(1+α) * 2) * (A^(n+1) * (n.factorial:ℝ)^2 * (δ*r)^(-1-α-n) * (2*δ)^n) =
      (2*A)^(n+1) * (n.factorial:ℝ)^2 * r^(-1-α-n) := by
  have he : δ^(1+α) * δ^(-1-α-(n:ℝ)) * δ^n = 1 := by
    rw [← Real.rpow_add hδ,← Real.rpow_natCast,← Real.rpow_add hδ,
      show 1+α+(-1-α-(n:ℝ))+(n:ℝ) = 0 by ring,Real.rpow_zero]
  rw [Real.mul_rpow hδ.le hr.le,mul_pow,mul_pow]
  calc
    _ = δ^(1+α) * δ^(-1-α-(n:ℝ)) * δ^n *
        (2^(n+1) * A^(n+1) * (n.factorial:ℝ)^2 * r^(-1-α-n)) := by ring
    _ = _ := by rw [he,one_mul]

/-- Full multilinear form of (ou:kd), with the same frame-independent
constant at all physical scales. -/
theorem scaled_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {d : ℝ}, 0 < d → N.δ p*d ≤ 1 → ∀ z, ‖N.forward p z‖ ≤ 3*π/2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (scaled N p α ρ d) z‖ ≤
        A^(n+1) * (n.factorial:ℝ)^2 * (d+Kernel.radius z)^(-1-α-n) := by
  obtain ⟨A,hA,ha⟩ := HeatGevrey.error_bound hα h1 hc
  refine ⟨2*A,by positivity,?_⟩
  intro Y _ N p d hd hsmall z hz n
  have hδ := N.pos p
  have hr := (norm_nonneg z).trans (Kernel.norm_le_radius z)
  have hb := ha (mul_pos hδ hd) hsmall (N.unit p) _ hz n
  rw [forward_radius,← mul_add] at hb
  let B := (N.δ p)^(1+α) • transpose (N.e p)
  have hB : ‖B‖ ≤ (N.δ p)^(1+α) * 2 := by
    rw [show B = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (HeatCutoff.transpose_norm (N.unit p)) (by positivity)
  have ht := comp_bound isOpen_ball (HeatCutoff.error_smooth hα h1 hc (N.δ p*d) (N.e p))
    (N.forward p) B (HeatRegularity.box_mem hz) n
  refine ht.trans ?_
  rw [← cancel hδ (add_pos_of_pos_of_nonneg hd hr) α n]
  exact mul_le_mul hB (mul_le_mul hb
    (pow_le_pow_left₀ (norm_nonneg _) (forward_bound N p) n) (by positivity) (by positivity))
    (by positivity) (by positivity)

end Kernel


/-- The mixed coordinate derivatives in the paper with Euclidean norm on
the output. This includes the zeroth derivative and the zero displacement. -/
theorem scaled_mixed (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {d : ℝ}, 0 < d → N.δ p*d ≤ 1 → ∀ z, ‖N.forward p z‖ ≤ 3*π/2 → ∀ w : List (Fin 2),
      Kernel.radius (jet w (scaled N p α ρ d) z) ≤
        A^(w.length+1) * (w.length.factorial:ℝ)^2 * (d+Kernel.radius z)^(-1-α-w.length) := by
  obtain ⟨A,hA,ha⟩ := scaled_bound hα h1 hc
  refine ⟨2*A,by positivity,?_⟩
  intro Y _ N p d hd hsmall z hz w
  refine (jet_radius (scaled_smooth N p hα h1 hc d hz) w).trans
    ((mul_le_mul_of_nonneg_left (ha N p hd hsmall z hz _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hr := (norm_nonneg z).trans (Kernel.norm_le_radius z)
  rw [mul_pow,← mul_assoc,← mul_assoc]
  have h₂ : (2:ℝ) ≤ 2^(w.length+1) :=
    le_self_pow₀ (by norm_num) (by omega)
  gcongr

section Assembly

open StripProjection Compactness

variable {R D A B : ℝ} {f g : Point → Point}

/-- Derivatives of a sum on the closed box, even where the identification
of that sum with the physical field is only known on the box itself. -/
theorem jet_sum {u : Point → Point} (hr : 0 < R)
    (hu : ∀ x ∈ box R, ContDiffAt ℝ ∞ u x)
    (hf : ∀ x ∈ box R, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ box R, ContDiffAt ℝ ∞ g x)
    (he : EqOn u (f + g) (box R)) (w : List (Fin 2)) :
    EqOn (jet w u) (jet w f + jet w g) (box R) := by
  induction w with
  | nil => exact he
  | cons i w ih =>
    intro x hx
    have hd := ((jet_smooth_at (hf x hx) w).differentiableAt (by simp)).hasFDerivAt.add
      ((jet_smooth_at (hg x hx) w).differentiableAt (by simp)).hasFDerivAt
    have hh := hd.hasFDerivWithinAt.congr ih (ih hx)
    have hu' := ((jet_smooth_at (hu x hx) w).differentiableAt (by simp)).hasFDerivAt
    have hder := (unique_box hr x hx).eq hu'.hasFDerivWithinAt hh
    simp only [jet_cons, Pi.add_apply, hder]
    rfl

/-- The per-term target `ou:Vgoal` for η = 1/3. -/
structure Third (α D A d R : ℝ) (F : Point → Point) : Prop where
  smooth : ∀ x ∈ box R, ContDiffAt ℝ ∞ F x
  bound : ∀ w : List (Fin 2), ∀ x ∈ box R,
    Kernel.radius (jet w F x) ≤ (1/3) * fieldBounds α D A d w.length

theorem Third.mono (hD : 0 < D) (hd : 0 < d) (hA : 0 ≤ A) (hle : A ≤ B)
    (h : Third α D A d R f) : Third α D B d R f := by
  refine ⟨h.smooth,?_⟩
  intro w x hx
  apply (h.bound w x hx).trans
  unfold fieldBounds
  gcongr

theorem three_terms {u r : Point → Point} (hr : 0 < R)
    (hu : ∀ x ∈ box R, ContDiffAt ℝ ∞ u x)
    (hf : Third α D C d R f) (hg : Third α D C d R g) (hh : Third α D C d R r)
    (he : EqOn u (f + g + r) (box R)) (w : List (Fin 2)) (x : Point) (hx : x ∈ box R) :
    Kernel.radius (jet w u x) ≤ fieldBounds α D C d w.length := by
  have hfg : ∀ y ∈ box R, ContDiffAt ℝ ∞ (f + g) y :=
    fun y hy => (hf.smooth y hy).add (hg.smooth y hy)
  have h₁ := jet_sum hr hu hfg hh.smooth he w hx
  have h₂ := jet_sum hr hfg hf.smooth hg.smooth (Set.eqOn_refl _ _) w hx
  rw [h₁, Pi.add_apply,h₂,Pi.add_apply,← norm_encode,map_add,map_add]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_encode]
  linarith [hf.bound w x hx,hg.bound w x hx,hh.bound w x hx]

end Assembly


section Physical

open StripSpace StripSpace.Parameters StripSource StripRemainder StripProjection
variable {a : Parameters} {T R D Dstar Cρ : ℝ} (v : Family a T) (j : ℕ)
  (M : a.space × Icc 0 T → Mat) (O N : Rect (a.space × Icc 0 T))

/-- The three terms in Lemma 6.20 before changing the integration variables. -/
def oldTerm (p : a.space × Icc 0 T) (ζ : Point) :=
  N.inverse p (TorusKernel.velocity (HeatVelocity.kernel a.α)
    (v.centeredSum j p) (N.forward p ζ) - M p (N.forward p ζ))

def selfTerm (ρ : ℝ → ℝ) (d : ℝ) (p : a.space × Icc 0 T) (ζ : Point) :=
  N.inverse p (a.amplitude p.1 (j+1) • entire N (v.strip (j+1)) (error a.α ρ d) p ζ)

def lateTerm (ρ : ℝ → ℝ) (d : ℝ) (p : a.space × Icc 0 T) (ζ : Point) :=
  N.inverse p (outside N (v.tail (j+1)) (error a.α ρ d) p ζ
    + inside N (v.tail (j+1)) (fun _ => HeatAnalytic.regular a.α) p ζ)

variable (p : a.space × Icc 0 T)

/-- On the old plateau the excluded part vanishes exactly. -/
theorem raw_terms (ρ : ℝ → ℝ) (d : ℝ) (h : O.forward p = N.forward p)
    (hp : ∀ y ∈ cell ∩ O.region p, v.centeredSum j p y = 0) :
    raw v j M O N ρ d p =
      oldTerm v j M N p + selfTerm v j N ρ d p + lateTerm v j N ρ d p := by
  funext ζ
  have he : StripExterior.exterior O (v.centeredSum j) a.α p ζ =
      TorusKernel.velocity (HeatVelocity.kernel a.α) (v.centeredSum j p) (N.forward p ζ) := by
    rw [StripExterior.exterior,h,TorusKernel.velocity,TorusKernel.velocity]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro y hy
    by_cases hm : y ∈ O.region p
    · simp [hm,hp y ⟨hy,hm⟩]
    · simp [hm]
  simp only [raw,he,Pi.add_apply,oldTerm,selfTerm,lateTerm,map_add,add_assoc]

/-- Once the three separate estimates hold, the actual projection is
inactive on this whole time slice. -/
theorem inactive_of_thirds (hα : 0 < a.α) (h1 : a.α < 1) (ha : StripData.Conclusions a)
    (hc : HeatCutoff.Cutoff ρ Cρ) (he : ∀ x, ρ (-x) = ρ x) (hm : traceless (M p))
    (h : O.forward p = N.forward p) (hr : 2*R < Dstar) (hR : 0 < R)
    (hD : Dstar ≤ O.r p ∧ Dstar ≤ O.s p) (hs : 2*N.δ p*Dstar ≤ π/2)
    (hp : ∀ y ∈ cell ∩ O.region p, v.centeredSum j p y = 0)
    (hF : StripExterior.Regular R (raw v j M O N ρ d))
    {V : C(a.space × Icc 0 T,Class a.α D C d R)} (hv : Realizes hF V)
    (ho : Third a.α D C d R (oldTerm v j M N p))
    (hq : Third a.α D C d R (selfTerm v j N ρ d p))
    (ht : Third a.α D C d R (lateTerm v j N ρ d p)) :
    EqOn (coord (V p) []) (raw v j M O N ρ d p) (Compactness.box R) := by
  apply hv.inactive p
  apply StripTrace.raw_admissible v j M O N d p hα h1 ha hc he hm h hr hD hs
  exact three_terms hR (hF.smooth p) ho hq ht
    (fun x _ => congrFun (raw_terms v j M O N p ρ d h hp) x)

end Physical

end Gsqg.StripGevrey
