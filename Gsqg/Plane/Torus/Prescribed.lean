module

public import Gsqg.Plane.Torus.Placement
public import Gsqg.Rescale
public import Gsqg.DatumScale

/-!
# Prescribing the periodic lifetime at zero background

The amplitude factor is strictly between zero and one. Its time change
preserves the spatial location of the exterior gradient bound, on every
closed solution with the scaled datum. This allows the same localization
argument as for insertion on a general background.
-/

@[expose] public section
noncomputable section

open Set
open scoped Real ENNReal

namespace Gsqg.Plane.Torus

/-- The lifetime is exactly the prescribed positive real number. The
additional cutoff in `Located` records localization of this same blowup. -/
def PrescribedStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ c : Point,
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε r P : ℝ, 0 < ε → 0 < r → 0 < P →
    ∀ F : Finset Mode, ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧
      (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, InBall c r x) ∧ LineGap F b ∧
      SmallBoth s β ε b ∧ Gsqg.lifetime α b = ENNReal.ofReal P ∧
      Located α (P+1) c r b

variable {α s β ε r a T : ℝ} {c : Point} {b : Field} {e : Bool}

theorem SmallBoth.contract (h : SmallBoth s β ε b) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    SmallBoth s β ε (a • b) := by
  obtain ⟨d,hd,hε,hb,ho,hsm,hl⟩ := h
  have hnorm (x : ℝ) : ‖a • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha₁
  have hle (k : Mode) : Replica.energy s (a • b) k ≤ Replica.energy s b k := by
    rw [Replica.energy,Replica.energy,Rescale.fourier_smul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ha₁) 2)
      (by positivity)
  have hsm' : Summable (Replica.energy s (a • b)) :=
    hsm.of_nonneg_of_le (fun k => by unfold Replica.energy; positivity) hle
  refine ⟨d,hd,hε,fun x => (hnorm (b x)).trans_lt (hb x),?_,hsm',?_⟩
  · intro x y
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    exact (hnorm _).trans (ho x y)
  · exact (mul_le_mul_of_nonneg_left (hsm'.tsum_le_tsum hle hsm) (sq_nonneg _)).trans_lt hl

/-- Transfer an exterior estimate from the maximal path to every closed
solution of the scaled problem by uniqueness and strict extendibility. -/
theorem exterior_of_scaled_maximal {θ : Path} {u : Velocity} {M : ℝ}
    (ha : 0 < a) (hT : 0 < T) (ht : Gsqg.lifetime α b = ENNReal.ofReal T)
    (hm : Gsqg.Maximal α b θ u)
    (hM : ∀ t ∈ Ico 0 T, ∀ x, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M) :
    ExteriorBound α (a • b) c r := by
  refine ⟨a * M,?_⟩
  intro S ψ v hψ t hst x hx
  have hm' := Rescale.maximal ha hm
  have hS := (Rescale.before_iff ha).mp (hm'.extendible S ⟨ψ,v,hψ⟩)
  have htime : a * t ∈ Ico 0 T := by
    refine ⟨mul_nonneg ha.le hst.1,?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hst.2 ha.le).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hT).mp (hS.trans_eq ht))
  rw [(hm'.unique S ψ v hψ).1 hst,DatumScale.gradSize_smul ha.le]
  exact mul_le_mul_of_nonneg_left (hM _ htime x hx) ha.le

/-- Periodic case of prescribing time at zero background. -/
theorem prescribed_of_placed (h : PlacedStatement e) : PrescribedStatement e := by
  intro α ha hu c s β hs hβ hl ε r P he hr hP F
  have h0 : SmoothPeriodic 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  obtain ⟨g,hne,hg,hp,hball,hgap,_,hsmall,_,hloc⟩ :=
    h α ha hu 0 h0 c (fun _ _ => rfl) s β hs hβ hl ε P (r/2) he hP (half_pos hr) F
  rw [zero_add] at hloc
  obtain ⟨T,hT,ht,hL,θ,u,hm,_,_,⟨M,hM⟩,_⟩ := hloc
  let a := T / P
  have hpos : 0 < a := div_pos hT hP
  have hle : a ≤ 1 := (div_le_one hP).mpr ht.le
  have hreg : SmoothPeriodic (a • g) :=
    ⟨hg.1.const_smul a,fun x k => congrArg (a • ·) (hg.2 x k)⟩
  have htime : Gsqg.lifetime α (a • g) = ENNReal.ofReal P :=
    Rescale.lifetime_prescribed hT hP hL
  have hshort : Gsqg.lifetime α (a • g) < ENNReal.ofReal (P+1) :=
    htime.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < P+1)).mpr (by linarith))
  have hbound := exterior_of_scaled_maximal hpos hT hL hm hM
  refine ⟨a • g,smul_ne_zero hpos.ne' hne,hreg,fun he z => congrArg (a • ·) (hp he z),
    ?_,?_,hsmall.contract hpos.le hle,htime,
    located_of_early hr hbound (early_blowup ha hu hreg hshort)⟩
  · have hsub : tsupport (a • g) ⊆ tsupport g := by
      apply closure_mono
      intro x hx
      change g x ≠ 0
      intro hz
      exact hx (by rw [Pi.smul_apply,hz,smul_zero])
    intro x hx
    obtain ⟨k,hk⟩ := hball x (hsub hx)
    exact ⟨k,hk.trans (half_lt_self hr)⟩
  · intro k hk j t hj
    rw [Rescale.fourier_smul,hgap k hk j t hj,mul_zero]

end Gsqg.Plane.Torus
