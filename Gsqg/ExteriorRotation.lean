module

public import Gsqg.ExteriorInversion
public import Gsqg.HeatCutoff
public import Gsqg.Shear

@[expose] public section

/-!
# The rotated exterior stream on the first strip

The scalar Green function and the velocity kernel have independent heat
representations. We first identify their classical derivatives away from
the lattice. On the exterior bands the rough source stays a positive
distance from every pole, so differentiation under the convolution only
requires a bound by a constant times its absolute density.
-/

noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped ContDiff Topology
namespace Gsqg.ExteriorRotation

open HeatRegularity HeatGradient HeatPotentialBound HeatBound

variable {α : ℝ} {z v : Point}

section Kernel

lemma images_derivative (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (v : Point) :
    fderiv ℝ (others α) z v = ∑' j, fderiv ℝ (translated α j) z v := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Point) ℝ (fun _ => v)
  have hs : Summable (fun j => iteratedFDeriv ℝ 1 (translated α j) z) :=
    (majorant_summable 1).of_norm_bounded (fun j => translated_bound ha h1 1 j z hz)
  have he := local_series_eq isOpen_ball (convex_ball _ _).isPreconnected
    (translated_smooth ha) majorant_summable (translated_bound ha h1) 1 hz
  have h := (congrArg A he).trans (A.map_tsum hs)
  change iteratedFDeriv ℝ 1 (others α) z (fun _ => v) =
    ∑' j, iteratedFDeriv ℝ 1 (translated α j) z (fun _ => v) at h
  simpa only [iteratedFDeriv_one_apply] using h

lemma radial_component (ha : 0 < α) (hne : z ≠ 0) (v : Point) :
    (4*π)⁻¹ * fderiv ℝ (radial (α/2)) z v = HeatVelocity.shortPlane α v z := by
  rw [(radial_derivative (half_pos ha) hne).fderiv, shortPlane_eq]
  change (4*π)⁻¹ * (profile (α/2+1) (quadratic z) * -((1/2:ℝ) * dot z v)) = _
  rw [add_comm (α/2) 1,dot_apply,dot_apply]
  ring

lemma images_component (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (v : Point) :
    (4*π)⁻¹ * fderiv ℝ (others α) z v = remainder α v z := by
  rw [images_derivative ha h1 hz, ← tsum_mul_left, remainder]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · have he : translated α j = fun _ => 0 := by funext y; simp [translated,hj]
    rw [he]
    simp [copy,HeatSize.images,hj]
  have he : translated α j = fun y => radial (α/2) (y+lattice j) := by
    funext y
    simp [translated,hj]
  rw [he,fderiv_comp_add_right,radial_component ha (image_ne hz hj)]
  simp [copy,HeatSize.images,hj]

lemma tail_component (ha : 0 < α) (h1 : α < 1) (v : Point) :
    (fun z => fderiv ℝ (HeatPotential.long α) z v) = HeatVelocity.long α v := by
  have hp := HeatPotential.long_smooth ha h1
  have hd := Decay.smooth_periodic_deriv hp v
  have hc := HeatVelocity.long_smooth ha h1 v
  refine FourierUnique.fourier_injective hd.1.continuous hc.1.continuous hd.2 hc.2 ?_
  intro k
  have he : fourier (HeatVelocity.long α v) k = HeatVelocity.longCoeff α v k :=
    Synthesis.coefficient (HeatVelocity.long_symmetric α v)
      (HeatVelocity.long_moments ha h1 v).summable k
  rw [Shear.fourier_derivative hp, HeatPotential.long_fourier ha h1, he,
    HeatVelocity.longCoeff,Constant.angle_apply]
  push_cast
  ring

lemma local_component (ha : 0 < α) (h1 : α < 1) (hz : z ∈ box) (hne : z ≠ 0)
    (hv : UnitDirection v) :
    fderiv ℝ (HeatPotential.potential α) z v = HeatVelocity.component α v z := by
  have hr := (radial_derivative (half_pos ha) hne).differentiableAt.hasFDerivAt
  have ho := ((others_smooth ha h1).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hl := (HeatPotential.long_smooth ha h1).1.differentiable (by simp) z
  let c := ((2*π)^2)⁻¹ / (1-α/2)
  have he : HeatPotential.potential α =ᶠ[𝓝 z] fun y =>
      (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ * (radial (α/2) y + others α y) - c +
        HeatPotential.long α y) := by
    filter_upwards [isOpen_ball.mem_nhds hz,
      isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0}ᶜ : Set Point) from hne)]
      with y hy hy'
    rw [HeatPotential.potential,HeatPotentialBound.short_eq ha h1 hy hy']
  have hd := (((((hr.add ho.hasFDerivAt).const_mul ((4*π)⁻¹)).sub_const c).add
    hl.hasFDerivAt).const_mul ((Gamma (1-α/2))⁻¹)).congr_of_eventuallyEq he
  have hlong : fderiv ℝ (HeatPotential.long α) z v = HeatVelocity.long α v z :=
    congrFun (tail_component ha h1 v) z
  rw [hd.fderiv, HeatVelocity.component,short_decomposition ha h1 hv hz]
  change (Gamma (1-α/2))⁻¹ * ((4*π)⁻¹ *
    (fderiv ℝ (radial (α/2)) z v + fderiv ℝ (others α) z v) +
    fderiv ℝ (HeatPotential.long α) z v) = _
  rw [mul_add (4*π)⁻¹,radial_component ha hne,images_component ha h1 hz,hlong]

/-- At every point off the lattice the centered Green function has the
gradient recovered from the two components of the torus velocity kernel. -/
theorem potential_derivative (ha : 0 < α) (h1 : α < 1) (hz : z ∉ range lattice) :
    HasFDerivAt (HeatPotential.potential α) (HeatCutoff.recover (HeatVelocity.kernel α z)) z := by
  obtain ⟨w,hw,k,rfl⟩ := Gsqg.Quotient.exists_cell z
  have hn : w ≠ 0 := by intro h; exact hz ⟨k,by simp [h]⟩
  have hb := cell_box hw
  have hs := (HeatPotentialBound.smooth ha h1 hb hn).differentiableAt (by simp)
  have h : Kernel.velocity (HeatPotential.potential α) w = HeatVelocity.kernel α w := by
    have h₁ := local_component ha h1 hb hn
      (show UnitDirection (0,-1) by simp [UnitDirection])
    have h₂ := local_component ha h1 hb hn
      (show UnitDirection (1,0) by simp [UnitDirection])
    rw [show ((0,-1):Point) = -((0,1):Point) by simp,map_neg] at h₁
    simp only [Prod.neg_mk, neg_zero] at h₁
    exact Prod.ext h₁ h₂
  have hp := HeatPotential.potential_periodic α
  have he : HeatPotential.potential α = HeatPotential.potential α ∘ (fun y => y-lattice k) := by
    funext y
    simpa only [Function.comp_apply,sub_add_cancel] using hp (y-lattice k) k
  have hw' : HeatCutoff.recover (HeatVelocity.kernel α (w + lattice k)) =
      fderiv ℝ (HeatPotential.potential α) w := by
    rw [HeatVelocity.kernel_periodic, ← h]
    exact (congrFun (HeatCutoff.recover_eq _) w).symm
  rw [hw']
  have hh : HasFDerivAt (HeatPotential.potential α ∘ (fun y => y-lattice k))
      (fderiv ℝ (HeatPotential.potential α) w) (w + lattice k) := by
    have hs' : HasFDerivAt (HeatPotential.potential α)
        (fderiv ℝ (HeatPotential.potential α) w) (w + lattice k - lattice k) := by
      simpa using hs.hasFDerivAt
    simpa using! hs'.comp (w + lattice k) (f := fun y => y-lattice k)
      ((hasFDerivAt_id (𝕜 := ℝ) (w + lattice k)).sub_const (lattice k))
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))

end Kernel

open ExteriorRescaling ExteriorInversion ExteriorPeriodic ExteriorGaussian

section Convolution

variable {δ γ B : ℝ} {θ : CellSource}

def away (δ : ℝ) := {x : Point | δ/8 < |x.2| ∧ |x.2| < π}

lemma away_open (δ : ℝ) : IsOpen (away δ) :=
  (isOpen_lt continuous_const continuous_snd.abs).inter (isOpen_lt continuous_snd.abs continuous_const)

lemma separated (hd : δ ≤ 1) {p x : Point} (hx : x ∈ away δ)
    (hp : |p.2| ≤ δ/8) : x - p ∉ range lattice := by
  rintro ⟨k,hk⟩
  have he : 2*π*k.2 = x.2-p.2 := congrArg Prod.snd hk
  by_cases hk₂ : k.2 = 0
  · rw [hk₂,Int.cast_zero,mul_zero] at he
    have he' := sub_eq_zero.mp he.symm
    exact hx.1.not_ge (he' ▸ hp)
  have hm : (1:ℝ) ≤ |(k.2:ℝ)| := by exact_mod_cast Int.one_le_abs hk₂
  have hl := le_mul_of_one_le_right (by positivity : 0 ≤ 2*π) hm
  have hll : 2*π ≤ |x.2-p.2| := by
    rw [← he,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact hl
  linarith only [hll,hx.2,abs_sub x.2 p.2,pi_gt_three,hp,hd]

lemma in_band (hd : 0 < δ) (hd' : δ ≤ 1) (hz : (z.2:ℂ) ∈ region) :
    δ • z ∈ away δ := by
  have hl : 1/8 < |z.2| := hz.1
  have hu : |z.2| < 15/8 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hz.2.2
  change δ/8 < |δ*z.2| ∧ |δ*z.2| < π
  rw [abs_mul,abs_of_pos hd]
  exact ⟨by linarith [mul_lt_mul_of_pos_left hl hd],
    (mul_le_of_le_one_left (abs_nonneg _) hd').trans_lt (by linarith [pi_gt_three])⟩

def convolution (α : ℝ) (θ : CellSource) (x : Point) :=
  ∫ p in cell, HeatPotential.potential α (x-p) * θ p

/-- A pointwise derivative for a rough source supported in a thin slab. The support
condition can hold almost everywhere and the velocity uses cell area. -/
theorem convolution_derivative (ha : 0 < α) (h1 : α < 1) (hd : δ ≤ 1) (hz : z ∈ away δ)
    (hb : ∀ᵐ p ∂volume.restrict cell, ‖θ p‖ ≤ B)
    (hs : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ δ/8)
    (hi : IntegrableOn (fun p => HeatPotential.potential α (z-p) * θ p) cell) :
    HasFDerivAt (convolution α θ)
      (HeatCutoff.recover (TorusKernel.velocity (HeatVelocity.kernel α) θ z)) z := by
  obtain ⟨r,hr,hz'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((away_open δ).mem_nhds hz)
  let S := cell ∩ {p : Point | |p.2| ≤ δ/8}
  have hc : IsCompact S :=
    (show IsCompact cell from isCompact_Icc).inter_right (isClosed_le continuous_snd.abs continuous_const)
  let V := fun x : Point => HeatCutoff.recover (HeatVelocity.kernel α x)
  have hv : ContinuousOn V (range lattice)ᶜ :=
    HeatCutoff.recover.continuous.comp_continuousOn (kernel_smooth ha h1).continuousOn
  have hK := ((isCompact_closedBall z r).prod hc).image
    (show Continuous (fun t : Point × Point => t.1-t.2) from continuous_fst.sub continuous_snd)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hv.mono (by
    rintro _ ⟨⟨x,p⟩,⟨hx,hp⟩,rfl⟩
    exact separated hd (hz' hx) hp.2))
  let F := fun x p : Point => HeatPotential.potential α (x-p) * θ p
  let D := fun x p : Point => θ p • V (x-p)
  have hθ : Integrable θ (volume.restrict cell) :=
    memLp_one_iff_integrable.mp (Lp.memLp θ)
  have hD : IntegrableOn (fun p => θ p • HeatVelocity.kernel α (z-p)) cell :=
    HeatVelocity.convolution_exists ha h1 hθ.aestronglyMeasurable hb z
  have hD' : (∫ p in cell, D z p) =
      HeatCutoff.recover (TorusKernel.velocity (HeatVelocity.kernel α) θ z) := by
    rw [TorusKernel.velocity,← HeatCutoff.recover.integral_comp_comm hD]
    simp only [D,V,map_smul]
  rw [← hD']
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
    (Metric.closedBall_mem_nhds z hr) ?_ hi ?_ ?_ (hθ.norm.mul_const M) ?_
  · exact Eventually.of_forall fun x =>
      ((measurable_potential ha h1).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hθ.aestronglyMeasurable
  · exact hθ.aestronglyMeasurable.smul (HeatCutoff.recover.continuous.measurable.comp
      ((HeatVelocity.kernel_measurable ha h1).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards [hs,ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with p hp hcell x hx
    by_cases he : θ p = 0
    · simp [D,he]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hM _ ⟨(x,p),⟨hx,hcell,hp he⟩,rfl⟩) (norm_nonneg _))
  · filter_upwards [hs] with p hp x hx
    by_cases he : θ p = 0
    · simp only [F,D,he,mul_zero,zero_smul]
      exact hasFDerivAt_const _ _
    have hd' : HasFDerivAt (fun t : Point => HeatPotential.potential α (t-p)) (V (x-p)) x := by
      simpa using! (potential_derivative ha h1 (separated hd (hz' hx) (hp he))).comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
    exact hd'.mul_const (θ p)

/-- Pullback of the stream function contributes δ⁻² and the derivative
of its argument contributes δ. The remaining factor is δ⁻¹. -/
theorem stream_derivative (ha : 0 < α) (h1 : α < 1) (hd : 0 < δ)
    (hP : 16 ≤ 2*π/δ) (hg : γ ≤ 1/16)
    (hb : ∀ᵐ p ∂volume.restrict cell, ‖θ p‖ ≤ B)
    (hs : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*δ)
    (hz : (z.2:ℂ) ∈ region) :
    HasFDerivAt (fun x : Point => stream α (2*π/δ) (ExteriorRescaling.rescale hd θ) x.1 x.2)
      (δ⁻¹ • HeatCutoff.recover (TorusKernel.velocity (HeatVelocity.kernel α) θ (δ • z))) z := by
  have hd' : δ ≤ 1 := by linarith [(le_div_iff₀ hd).mp hP,pi_lt_four]
  have hs' : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ δ/8 := by
    filter_upwards [hs] with p hp he
    exact (hp he).trans (by linarith [mul_le_mul_of_nonneg_right hg hd.le])
  have h := convolution_derivative ha h1 hd' (in_band hd hd' hz) hb hs'
    (original_integral ha h1 hd hP hg hs hz z.1).1
  have he : (fun x : Point => stream α (2*π/δ) (ExteriorRescaling.rescale hd θ) x.1 x.2) =ᶠ[𝓝 z]
      fun x => (δ^2)⁻¹ * convolution α θ (δ • x) := by
    have hc : Continuous (fun x : Point => (x.2:ℂ)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (open_region.mem_nhds hz)] with x hx
    exact (original_integral ha h1 hd hP hg hs hx x.1).2
  have h' := ((h.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul δ)).const_mul
    ((δ^2)⁻¹)).congr_of_eventuallyEq he
  refine h'.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  let A := HeatCutoff.recover (TorusKernel.velocity (HeatVelocity.kernel α) θ (δ • z))
  change (δ^2)⁻¹ * A (δ • y) = δ⁻¹ * A y
  rw [map_smul,smul_eq_mul]
  field_simp

/-- In (X,Y) coordinates the external velocity is exactly the rescaled
torus convolution, with the sign J(a,b) = (−b,a). -/
theorem stream_velocity (ha : 0 < α) (h1 : α < 1) (hd : 0 < δ)
    (hP : 16 ≤ 2*π/δ) (hg : γ ≤ 1/16)
    (hb : ∀ᵐ p ∂volume.restrict cell, ‖θ p‖ ≤ B)
    (hs : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*δ)
    (hz : (z.2:ℂ) ∈ region) :
    Kernel.velocity (fun x : Point => stream α (2*π/δ) (ExteriorRescaling.rescale hd θ) x.1 x.2) z =
      δ⁻¹ • TorusKernel.velocity (HeatVelocity.kernel α) θ (δ • z) := by
  rw [Kernel.velocity,(stream_derivative ha h1 hd hP hg hb hs hz).fderiv]
  ext <;> simp [HeatCutoff.recover,HeatGradient.dot_apply]

end Convolution

section Grid

variable {γ f B Y : ℝ} {N : ℕ} {θ : CellSource}

/-- The two Fourier derivatives recover the rescaled torus velocity
at the rescaled point. The vertical derivative keeps the m = 0 input. -/
theorem grid_velocity (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hg : γ ≤ 1/16)
    (hb : ∀ᵐ p ∂volume.restrict cell, ‖θ p‖ ≤ B)
    (hs : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*(f/N))
    (hY : (Y:ℂ) ∈ region) (x : ℝ) :
    let δ := f/(N:ℝ)
    let q := ExteriorRescaling.rescale (by positivity : 0 < f/N) θ
    δ⁻¹ • TorusKernel.velocity (HeatVelocity.kernel α) θ (δ • ((x/f,Y):Point)) =
      (-((∑' m : ℤ, deriv (ExteriorZero.frequency α f N q (f*((m:ℝ)/N))) Y *
        Complex.exp ((((m:ℝ)/N*x:ℝ):ℂ)*Complex.I)).re),
       (∑' m : ℤ, harmonic α f N q Y m (x/f) * (((f*((m:ℝ)/N):ℝ):ℂ)*Complex.I)).re) := by
  intro δ q
  have hd : 0 < f/(N:ℝ) := by positivity
  have h := stream_derivative (z := (x/f,Y)) ha h1 hd hP hg hb hs hY
  have hy := (h.comp_hasDerivAt_of_eq Y
    ((hasDerivAt_const Y (x/f)).prodMk (hasDerivAt_id' Y)) rfl).unique
      (stream_vertical ha h1 hf hN hP hY q x)
  have hx := (h.comp_hasDerivAt_of_eq (x/f)
    ((hasDerivAt_id' (x/f)).prodMk (hasDerivAt_const (x/f) Y)) rfl).unique
      (stream_horizontal ha h1 hf hN hP hY q (x/f))
  apply Prod.ext
  · simpa [δ,HeatCutoff.recover,HeatGradient.dot_apply] using congrArg Neg.neg hy
  · simpa [δ,HeatCutoff.recover,HeatGradient.dot_apply] using hx

lemma tangent {Z : ℝ → ℝ} {x y d δ : ℝ} (hf : 0 < f) (hd : 0 < δ)
    {Φ : Field} {u : Point} (hZ : HasDerivAt Z d x)
    (h : HasFDerivAt Φ (δ⁻¹ • HeatCutoff.recover u) (x/f,y+Z x)) :
    f * deriv (fun t => Φ (t/f,y+Z t)) x = δ⁻¹ * (u.2 - f*d*u.1) := by
  have hv := (h.comp_hasDerivAt_of_eq x
    (((hasDerivAt_id' x).div_const f).prodMk (hZ.const_add y)) rfl).deriv
  change deriv (fun t => Φ (t/f,y+Z t)) x = δ⁻¹ * (u.2 * (1/f) + (-u.1) * d) at hv
  rw [hv]
  field_simp
  ring

/-- The exterior term in the graph equation. The derivative is taken
after composition, so the horizontal mean can contribute through d. -/
theorem graph_term (ha : 0 < α) (h1 : α < 1) (hf : 0 < f) (hN : 0 < N)
    (hP : 16 ≤ ExteriorImages.period f N) (hg : γ ≤ 1/16)
    (hb : ∀ᵐ p ∂volume.restrict cell, ‖θ p‖ ≤ B)
    (hs : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*(f/N))
    {Z : ℝ → ℝ} {x y d : ℝ} (hZ : HasDerivAt Z d x)
    (hY : ((y + Z x : ℝ):ℂ) ∈ region) :
    let δ := f/(N:ℝ)
    let q := ExteriorRescaling.rescale (by positivity : 0 < f/N) θ
    let u := TorusKernel.velocity (HeatVelocity.kernel α) θ (δ • ((x/f,y+Z x):Point))
    f * deriv (fun t => stream α (ExteriorImages.period f N) q (t/f) (y+Z t)) x =
      δ⁻¹ * (u.2 - f*d*u.1) := by
  intro δ q u
  exact tangent (Φ := fun z => stream α (ExteriorImages.period f N) q z.1 z.2)
    (u := u) (δ := δ) (y := y) hf (by unfold δ; positivity) hZ
    (stream_derivative (z := (x/f,y+Z x)) ha h1 (by positivity : 0 < f/N) hP hg hb hs hY)

end Grid

end Gsqg.ExteriorRotation
