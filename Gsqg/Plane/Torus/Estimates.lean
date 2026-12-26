module

public import Gsqg.Plane.Torus.Observation
public import Gsqg.Plane.Torus.Bootstrap
public import Gsqg.Plane.Torus.Regularity
public import Gsqg.Plane.Exterior.Joint

/-!
# The external field in the presence of all periodic images
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {α δ R ε m l n k T D B C η t s : ℝ} {f : Data} {p g j a : E → ℝ}
  {v Φ Ψ : Velocity}

theorem Initial.copy_field (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (ht : t ∈ Icc 0 T) (z : Point) :
    ‖increment α (p - (f : E → ℝ)) Ψ t z‖ ≤ η/2 * ‖z‖ := by
  let H := carry (p - (f : E → ℝ)) Ψ t
  have hH (y) : ‖H y‖ ≤ 2 := by
    let x := L (Ψ t (L.symm y))
    change ‖p x - f x‖ ≤ 2
    by_cases hx : f x = 0
    · rw [hx,sub_zero]
      exact a.bound _
    rw [a.copy x (by linarith [a.support x hx,w.radius]),sub_self,norm_zero]
    norm_num
  have hh := (a.pieces w h b).1
  have hm : Measurable H := hh.measurable t ht
  have hp := w.radius
  have hF := farCoefficient_nonneg ha hu
  have hI := incrementConstant_nonneg ha hu
  have hZ : 0 ≤ R^(-α) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right w.far (norm_nonneg _))
  rcases le_or_gt ‖z‖ (R/2) with hz | hz
  · have hd (y) (hy : H y ≠ 0) : R/2 ≤ ‖z-L.symm y‖ ∧ R/2 ≤ ‖(0:Point)-L.symm y‖ := by
      have hr := hh.apart t ht hy
      rw [zero_sub,norm_neg,norm_sub_rev]
      constructor <;> linarith [norm_sub_norm_le (L.symm y) z]
    have hi := core_separated ha hu hp hm hH z 0 hd
    simp only [inc_zero, sub_zero] at hi
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hZ) (norm_nonneg _))
    linarith
  · have hi := core_growth ha hu hp hm hH z
    refine hi.trans ?_
    calc
      _ ≤ 4 * incrementConstant α * R^(-α) * (3 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 12 * incrementConstant α * R^(-α) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hZ) (norm_nonneg _)

theorem Initial.field (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖outside α f p g j Ψ t z‖ ≤ η * ‖z‖ := by
  have h₀ := a.copy_field ha hu w h b ht z
  have h₁ := component_increment_lip a.first ha hu a.small₁ (b.first t ht) z 0
  have h₂ := component_increment_lip a.second ha hu a.small₂ (b.second t ht) z 0
  have hz (a : E → ℝ) : increment α a Ψ t 0 = 0 := inc_zero _ _
  simp only [hz,sub_zero] at h₁ h₂
  simp only [outside, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add h₀
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right w.field (norm_nonneg z)]

theorem Initial.deriv (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (ht : t ∈ Icc 0 T) :
    fderiv ℝ (outside α f p g j Ψ t) 0 =
      fderiv ℝ (increment α (p - (f : E → ℝ)) Ψ t) 0 +
      (fderiv ℝ (increment α g Ψ t) 0 + fderiv ℝ (increment α j Ψ t) 0) := by
  obtain ⟨b₀,b₁,b₂⟩ := a.pieces w h b
  have h₀ := b₀.diff ha hu w.large ht
  have h₁ := b₁.diff ha hu w.large ht
  have h₂ := b₂.diff ha hu w.large ht
  rw [outside, fderiv_add h₀ (h₁.add h₂), fderiv_add h₁ h₂]

theorem Initial.rate (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (hB : TimeBound α B)
    (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖fderiv ℝ (outside α f p g j Ψ t) 0 - fderiv ℝ (outside α f p g j Ψ s) 0‖ ≤
      η * |t-s| := by
  obtain ⟨b₀,b₁,b₂⟩ := a.pieces w h b
  have h₀ := hB w.toWindow h.flow h.backward_mp b₀ b.drift ht hs
  have h₁ := hB w.toWindow h.flow h.backward_mp b₁ b.drift ht hs
  have h₂ := hB w.toWindow h.flow h.backward_mp b₂ b.drift ht hs
  rw [a.deriv ha hu w h b ht, a.deriv ha hu w h b hs, add_sub_add_comm, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₀
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  have hz : 0 ≤ 8 * B * D * loss α * ε * |t-s| := (norm_nonneg _).trans h₀
  linarith only [hz, mul_le_mul_of_nonneg_right w.temporal (abs_nonneg (t-s))]

theorem Initial.analytic (a : Initial α δ R ε f p g j m l n k)
    (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (hC : 1 ≤ C) (hA : SpaceBound α C)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : ℕ) (hi : 0 < i) (z : Point) (hz : ‖z‖ ≤ 2) :
    ‖iteratedFDeriv ℝ i (outside α f p g j Ψ t) z‖ ≤ C^(i+1) * i.factorial * η := by
  obtain ⟨b₀,b₁,b₂⟩ := a.pieces w h b
  obtain ⟨d₀,q₀⟩ := hA w.large w.tolerance b₀ ht z hz
  obtain ⟨d₁,q₁⟩ := hA w.large w.tolerance b₁ ht z hz
  obtain ⟨d₂,q₂⟩ := hA w.large w.tolerance b₂ ht z hz
  have hi' : (i : WithTop ℕ∞) ≤ ∞ := by simp
  have d₁₂ : ContDiffAt ℝ ∞ (increment α g Ψ t + increment α j Ψ t) z := d₁.add d₂
  rw [outside, iteratedFDeriv_add_apply (d₀.of_le hi') (d₁₂.of_le hi'),
    iteratedFDeriv_add_apply (d₁.of_le hi') (d₂.of_le hi')]
  refine (norm_add_le _ _).trans ((add_le_add (q₀ i hi)
    ((norm_add_le _ _).trans (add_le_add (q₁ i hi) (q₂ i hi)))).trans ?_)
  have hp := mul_pos (loss_pos α) w.tolerance
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hn : 0 ≤ C^(i+1) * (i.factorial : ℝ) := by positivity
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [w.spatial,hp]) hn

theorem Initial.background (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (h : Evolution α δ T p g j v Φ Ψ) (b : Bounds R D T l k g j v Ψ)
    (hC : 1 ≤ C) (hA : SpaceBound α C) (hB : TimeBound α B) :
    Core.General.Background C η T (outside α f p g j Ψ) :=
  ⟨a.smooth ha hu w.toWindow h b, a.free ha hu w.toWindow h b,
    a.field ha hu w h b, a.rate ha hu w h b hB, a.analytic w h b hC hA⟩

theorem even_background {V : Velocity} (h : Core.General.Background C η T V)
    (ho : ∀ t ∈ Icc 0 T, ∀ z, V t (-z) = -(V t z)) : Core.Background C η T V :=
  ⟨h.smooth,ho,h.free,h.small,h.rate,h.analytic⟩

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  {A : X → Data} {P G J : X → E → ℝ} {U Y Z : X → Velocity}

theorem jointly (ha : 0 < α) (hu : α < 1) (hr : 8 < R)
    (hg : Continuous fun p : X × E => G p.1 p.2)
    (hz : Core.Joint T Z) (h : ∀ x, Piece α R ε T m l (G x) (Z x)) :
    Core.Joint T (fun x => increment α (G x) (Z x)) ∧
    Continuous fun p : X × Icc (0:ℝ) T =>
      fderiv ℝ (increment α (G p.1) (Z p.1) p.2.val) 0 := by
  let H := fun p : X × Icc (0:ℝ) T => carry (G p.1) (Z p.1) p.2.val
  have he (p) : Measurable (H p) := (h p.1).measurable p.2 p.2.property
  have hc (y) : Continuous (fun p => H p y) := by
    have hy : Continuous fun p : X × Icc (0:ℝ) T => Z p.1 p.2.val (L.symm y) :=
      hz.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact hg.comp (continuous_fst.prodMk (L.continuous.comp hy))
  have hb (p y) : ‖H p y‖ ≤ m := ((h p.1).major p.2 p.2.property y).trans (min_le_left _ _)
  refine ⟨?_,continuous_inc_deriv ha hu hc he hb (fun p => (h p.1).zero hr p.2.property)⟩
  exact (continuous_inc ha hu hc he hb).comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

theorem joint_outside (ha : 0 < α) (hu : α < 1) (w : Control α R ε D T η B)
    (ha' : Continuous A) (hp : Continuous fun p : X × E => P p.1 p.2)
    (hg : Continuous fun p : X × E => G p.1 p.2)
    (hj : Continuous fun p : X × E => J p.1 p.2)
    (hz : Core.Joint T Z)
    (a : ∀ x, Initial α δ R ε (A x) (P x) (G x) (J x) m l n k)
    (h : ∀ x, Evolution α δ T (P x) (G x) (J x) (U x) (Y x) (Z x))
    (b : ∀ x, Bounds R D T l k (G x) (J x) (U x) (Z x)) :
    Core.Joint T (fun x => outside α (A x) (P x) (G x) (J x) (Z x)) ∧
    Continuous fun p : X × Icc (0:ℝ) T =>
      fderiv ℝ (outside α (A p.1) (P p.1) (G p.1) (J p.1) (Z p.1) p.2.val) 0 := by
  have hi := fun x => (a x).pieces w (h x) (b x)
  have hrest : Continuous fun p : X × E => (P p.1 - (A p.1 : E → ℝ)) p.2 :=
    hp.sub (continuous_eval_data.comp ((ha'.comp continuous_fst).prodMk continuous_snd))

  obtain ⟨c₀,d₀⟩ := jointly ha hu w.large (G := fun x => P x - (A x : E → ℝ))
    hrest hz (fun x => (hi x).1)
  obtain ⟨c₁,d₁⟩ := jointly ha hu w.large hg hz (fun x => (hi x).2.1)
  obtain ⟨c₂,d₂⟩ := jointly ha hu w.large hj hz (fun x => (hi x).2.2)
  unfold Core.Joint at c₀ c₁ c₂
  refine ⟨c₀.add (c₁.add c₂), (d₀.add (d₁.add d₂)).congr ?_⟩
  intro p
  exact ((a p.1).deriv ha hu w (h p.1) (b p.1) p.2.property).symm

end Gsqg.Plane.Torus
