module

public import Gsqg.Plane.Torus.Flow
public import Gsqg.Plane.Torus.Bootstrap
public import Gsqg.Plane.Torus.Increment

/-!
# A physical gradient bound away from the insertion neighborhood

The backward displacement bound excludes every copy of the core from a
whole neighborhood of the observation point. After recentering, only the
two transported exterior components remain there. Their bounds depend on
the chosen scales and the initial Lipschitz constants, uniformly over the
closed intervals of regularity.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {α S N δ R κ D m l n k r : ℝ} {f : Data} {p g j : E → ℝ}
  {F : Field} {θ : Path} {u : Velocity}

private theorem no_copy {B : Point → Point} (hd : 0 < δ) (hb : δ*R < r)
    (a : Initial α δ R κ f p g j m l n k)
    (hdisp : ∀ z : Point, ‖B z - z‖ < r/8)
    {x : Point} (hx : ∀ i : Mode, r/2 ≤ ‖x - lattice i‖)
    {z : Point} (hz : ‖z-x‖ < r/8) : p (L (δ⁻¹ • B z)) = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := a.copies (L (δ⁻¹ • B z)) hn
  rw [L.symm_apply_apply, period, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hd).le, inv_mul_eq_div] at hi
  have ha := dist_triangle x z (lattice i)
  have hc := dist_triangle z (B z) (lattice i)
  simp only [dist_eq_norm] at ha hc
  rw [norm_sub_rev x z] at ha
  rw [norm_sub_rev z (B z)] at hc
  linarith only [ha,hc,hb,hx i,hz,hdisp z,norm_nonneg (z-x),(div_le_iff₀ hd).mp hi]

private theorem gradient_of_local_bound {C : ℝ} {x : Point} (hc : 0 ≤ C)
    (hb : ∀ᶠ z in 𝓝 x, ‖F z - F x‖ ≤ C * ‖z-x‖) : gradSize F x ≤ 2 * C := by
  have hF := norm_fderiv_le_of_lip' ℝ hc hb
  have hd (v : Point) (hv : ‖v‖ ≤ 1) : (fderiv ℝ F x v)^2 ≤ C^2 := by
    have h := ((fderiv ℝ F x).unit_le_opNorm v hv).trans hF
    simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * C)).mpr
  nlinarith [hd (1,0) (by simp), hd (0,1) (by simp)]

private theorem exterior_lip {Ψ : Velocity} {t : ℝ}
    (hl : 0 < l) (hk : 0 < k)
    (hg : BoundSlope g Ψ t (16*l)) (hj : BoundSlope j Ψ t (16*k))
    {A : ℝ} (ha : 0 < A) (hd : 0 < δ) (c : ℝ) (x z center : Point)
    (hs : F z = A * (carry g Ψ t (δ⁻¹ • L (z-center)) +
      carry j Ψ t (δ⁻¹ • L (z-center)) + c))
    (hx : F x = A * (carry g Ψ t (δ⁻¹ • L (x-center)) +
      carry j Ψ t (δ⁻¹ • L (x-center)) + c)) :
    ‖F z - F x‖ ≤ 32 * A * (l+k) / δ * ‖z-x‖ := by
  let y := fun v : Point => δ⁻¹ • L (v-center)
  have hyd : ‖y z - y x‖ ≤ δ⁻¹ * (2 * ‖z-x‖) := by
    unfold y
    rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hd).le]
    exact mul_le_mul_of_nonneg_left (norm_L_upper _) (by positivity)
  have he : F z - F x = A * ((carry g Ψ t (y z) - carry g Ψ t (y x)) +
      (carry j Ψ t (y z) - carry j Ψ t (y x))) := by
    rw [hs,hx]
    unfold y
    ring
  rw [he, norm_mul, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hg (y z) (y x)) (hj (y z) (y x)))) ha.le).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyd
    (by positivity : 0 ≤ 16*l + 16*k)) ha.le).trans_eq (by ring)

/-- On every shorter smooth slab, a uniform displacement bound and the
normalized exterior hypotheses control the physical gradient outside
the prescribed union of neighborhoods of lattice points. -/
theorem controlled_gradient
    (ha : 0 < α) (hu : α < 1) (hn : 0 < N) (hd : 0 < δ)
    (hr : 0 < r) (hb : δ*R < r) (w : Window α R κ D S)
    (a : Initial α δ R κ f p g j m l n k)
    (h0 : ∃ c : ℝ, ∀ y : E, F (δ • L.symm y) / (N * δ^α) = p y + g y + j y + c)
    (h : Gsqg.Solves α F (S/N) θ u) (t : ℝ) (ht : t ∈ Icc 0 S)
    (hdisp : ∀ z : Point, ‖(lifted (moving_time hn h)).backward t z - z‖ < r/8)
    (x : Point) (hx : ∀ i : Mode, r/2 ≤ ‖x - lattice i‖) :
    Gsqg.gradSize (θ (t/N)) x ≤ 64 * (N * δ^α) * (l+k) / δ := by
  let h' := moving_time hn h
  let W := lifted h'
  let Ψ := Core.zoom δ (W.move 0).backward
  let y := fun z : Point => δ⁻¹ • L (z-W.center 0 t)
  have hinit : ∃ c : ℝ, ∀ z : E,
      δ^(-α) * (N⁻¹ • F) (δ • L.symm z) = p z + g z + j z + c := by
    obtain ⟨c,hc⟩ := h0
    refine ⟨c,fun z => ?_⟩
    rw [← hc z,Pi.smul_apply,smul_eq_mul,Real.rpow_neg hd.le,div_eq_mul_inv,mul_inv]
    ring
  have hv := moving_evolution ha hu hd (velocity_inc ha hu) a hinit h'
  have hs := bootstrap ha hu w a hv
  have he (z : Point) : Ψ t (L.symm (y z)) = δ⁻¹ • W.backward t z := by
    simp only [Ψ, y, Core.zoom, map_smul, L.symm_apply_apply, smul_inv_smul₀ hd.ne',
      SmoothField.move_backward, sub_add_cancel, sub_zero]
  have hθ (z : Point) : θ (t/N) z = F (W.backward t z) := by
    have hv' := congrFun (W.pullback (lifted_passive h') ht) z
    change N⁻¹ • θ (N⁻¹ * t) z = N⁻¹ • F (W.backward t z) at hv'
    rw [inv_mul_eq_div, smul_eq_mul, smul_eq_mul] at hv'
    exact mul_left_cancel₀ (inv_ne_zero hn.ne') hv'
  obtain ⟨c,hc⟩ := h0
  have hA : 0 < N * δ^α := by positivity
  have hp (z : Point) (hz : ‖z-x‖ < r/8) :
      θ (t/N) z = N * δ^α * (carry g Ψ t (y z) + carry j Ψ t (y z) + c) := by
    have hq := hc (L (δ⁻¹ • W.backward t z))
    have hz' : p (L (δ⁻¹ • W.backward t z)) = 0 := no_copy hd hb a hdisp hx hz
    rw [L.symm_apply_apply, smul_inv_smul₀ hd.ne', hz', zero_add] at hq
    rw [hθ,carry,carry,he]
    exact ((div_eq_iff hA.ne').mp hq).trans (mul_comm _ _)
  have hl := a.first.lpos
  have hk := a.second.lpos
  rw [show 64 * (N * δ^α) * (l+k) / δ = 2 * (32 * (N * δ^α) * (l+k) / δ) by ring]
  apply gradient_of_local_bound (by positivity)
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/8 by positivity)] with z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact exterior_lip hl hk (hs.first t ht) (hs.second t ht) hA hd c x z
    (W.center 0 t) (hp z hz) (hp x (by rw [sub_self, norm_zero]; positivity))

end Gsqg.Plane.Torus
