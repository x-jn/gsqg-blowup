module

public import Gsqg.Dispersion

@[expose] public section

/-!
# Splitting a real double Floquet multiplier

Instead of differentiating a moving spectral projection, add a fixed rank-two
operator to make the unperturbed denominator invertible. For a trial multiplier
`-1-δ t` the resulting two by two determinant is regular down to δ = 0.
Only a one-sided derivative in operator norm is needed.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace Gsqg.PeriodicSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def plane (u v : E) (p q : E →L[ℝ] ℝ) : E →L[ℝ] E :=
  p.smulRight u + q.smulRight v

@[simp] theorem plane_apply (u v : E) (p q : E →L[ℝ] ℝ) (z : E) :
    plane u v p q z = p z • u + q z • v := rfl

variable {u v : E} {p q : E →L[ℝ] ℝ} {U : E →L[ℝ] E}

structure Double (U : E →L[ℝ] E) (u v : E) (p q : E →L[ℝ] ℝ) : Prop where
  pu : p u = 1
  pv : p v = 0
  qu : q u = 0
  qv : q v = 1
  ru : U u = -u
  rv : U v = -v
  lp : ∀ z, p (U z) = -p z
  lq : ∀ z, q (U z) = -q z
  unit : IsUnit (U + 1 + (2 : ℝ) • plane u v p q)

def det (u v : E) (p q : E →L[ℝ] ℝ) (X : E →L[ℝ] E) :=
  p (X u) * q (X v) - p (X v) * q (X u)

private theorem singular {a b c d : ℝ} (h : a*d - b*c = 0) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s*a+t*b = 0 ∧ s*c+t*d = 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha],by simp [hc]⟩
      · exact ⟨d,-c,Or.inr (neg_ne_zero.mpr hc),by simp [ha,hb],by ring⟩
    · exact ⟨b,-a,Or.inl hb,by ring,by linarith⟩
  · exact ⟨b,-a,Or.inr (neg_ne_zero.mpr ha),by ring,by linarith⟩

private theorem eig (h : Double U u v p q) (δ : ℝ) (X : E →L[ℝ] E)
    (Z : E →L[ℝ] E) (he : Z = U + 1 + (2:ℝ) • plane u v p q + δ • X)
    (hi : IsUnit Z) (hd : det u v p q (X * Ring.inverse Z) = 0) :
    ∃ z : E, z ≠ 0 ∧ U z + z + δ • X z = 0 := by
  obtain ⟨s,t,hst,hp,hq⟩ := singular hd
  let w := s • u + t • v
  let z := Ring.inverse Z w
  have hz : Z z = w := congrArg (fun L : E →L[ℝ] E => L w)
    (Ring.mul_inverse_cancel Z hi)
  have hns : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hz
    rcases hst with hs|ht
    · exact hs (by simpa [w,h.pu,h.pv] using (congrArg p hz.symm))
    · exact ht (by simpa [w,h.qu,h.qv] using (congrArg q hz.symm))
  have hx : p (X z) = 0 := by
    simp only [z,w,map_add,map_smul,smul_eq_mul]
    exact hp
  have hy : q (X z) = 0 := by
    simp only [z,w,map_add,map_smul,smul_eq_mul]
    exact hq
  rw [he] at hz
  change U z + z + (2:ℝ) • (p z • u + q z • v) + δ • X z = w at hz
  have hu : (2:ℝ) * p z = s := by
    simpa [w,h.lp,hx,h.pu,h.pv] using congrArg p hz
  have hv : (2:ℝ) * q z = t := by
    simpa [w,h.lq,hy,h.qu,h.qv] using congrArg q hz
  have hw : (2:ℝ) • (p z • u + q z • v) = w := by
    rw [smul_add,smul_smul,smul_smul,hu,hv]
  rw [hw,add_right_comm] at hz
  exact ⟨z,hns,add_right_cancel (hz.trans (zero_add w).symm)⟩

private theorem inv_cont [CompleteSpace E] {Z : E →L[ℝ] E}
    (h : IsUnit Z) : ContinuousAt Ring.inverse Z := by
  obtain ⟨a,ha⟩ := h
  rw [← ha]
  exact NormedRing.inverse_continuousAt a

private theorem cont_det (u v : E) (p q : E →L[ℝ] ℝ) : Continuous (det u v p q) := by
  unfold det
  fun_prop

def base (U : E →L[ℝ] E) (u v : E) (p q : E →L[ℝ] ℝ) :=
  U + 1 + (2:ℝ) • plane u v p q

private theorem at_base (h : Double U u v p q) (X : E →L[ℝ] E) :
    det u v p q (X * Ring.inverse (base U u v p q)) = det u v p q X / 4 := by
  let H := base U u v p q
  have aux (x : E) (hx : H x = (2:ℝ) • x) :
      Ring.inverse H x = (1/2:ℝ) • x := by
    have hr : Ring.inverse H (H x) = x :=
      congrArg (fun A : E →L[ℝ] E => A x) (Ring.inverse_mul_cancel H h.unit)
    rw [hx,map_smul] at hr
    conv_rhs => rw [← hr, smul_smul]
    norm_num
  have hu := aux u (by simp [H,base,h.ru,h.pu,h.qu])
  have hv := aux v (by simp [H,base,h.rv,h.pv,h.qv])
  change det u v p q (X * Ring.inverse H) = _
  change p (X (Ring.inverse H u)) * q (X (Ring.inverse H v)) -
    p (X (Ring.inverse H v)) * q (X (Ring.inverse H u)) = _
  simp only [det,hu,hv,map_smul,smul_eq_mul]
  ring

variable [CompleteSpace E]

private theorem denominator (h : Double U u v p q) (R : ℝ) {Y : ℝ → E →L[ℝ] E}
    {D : E →L[ℝ] E} (hY : Tendsto Y (𝓝[>] 0) (𝓝 D)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 R,
      IsUnit (base U u v p q + δ • (Y δ + t • (1 : E →L[ℝ] E))) := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp Units.isOpen (base U u v p q) h.unit
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) (s := Ioi 0)
    tendsto_id).norm.mul
      (hY.norm.add (tendsto_const_nhds (x := R * ‖(1 : E →L[ℝ] E)‖)))
  rw [norm_zero,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with δ hδ t ht
  apply hu
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  apply lt_of_le_of_lt _ hδ
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

/-- A negative determinant of the compression of the first variation
forces a real expanding multiplier. The two diagonal entries vanish and
the two off-diagonal entries are equal in the resonance application. -/
theorem split (M : ℝ → E →L[ℝ] E)
    (h : Double (M 0) u v p q) {D : E →L[ℝ] E}
    (hd : HasDerivAt M D 0) {c : ℝ} (hc : 0 < c)
    (hpu : p (D u) = 0) (hqv : q (D v) = 0)
    (hpv : p (D v) = -c) (hqu : q (D u) = -c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ r : ℝ, r < -1 ∧ ∃ z : E, z ≠ 0 ∧ M δ z = r • z := by
  let H := base (M 0) u v p q
  let Y := slope M 0
  let X (δ t : ℝ) := Y δ + t • (1 : E →L[ℝ] E)
  let Z (δ t : ℝ) := H + δ • X δ t
  let J (δ t : ℝ) := det u v p q (X δ t * Ring.inverse (Z δ t))
  have hY : Tendsto Y (𝓝[>] 0) (𝓝 D) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  have hJ (t : ℝ) : Tendsto (fun δ => J δ t) (𝓝[>] 0) (𝓝 ((t*t-c*c)/4)) := by
    have ht : Tendsto (fun δ => X δ t) (𝓝[>] 0) (𝓝 (D + t • (1 : E →L[ℝ] E))) :=
      hY.add tendsto_const_nhds
    have hz : Tendsto (fun δ => Z δ t) (𝓝[>] 0) (𝓝 H) := by
      simpa only [zero_smul,add_zero,id_eq,Z] using
        (tendsto_const_nhds (x := H)).add
          ((tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) (s := Ioi 0) tendsto_id).smul ht)
    have hi : ContinuousAt Ring.inverse H := inv_cont h.unit
    have hj := (cont_det u v p q).continuousAt.tendsto.comp (ht.mul (hi.tendsto.comp hz))
    have hb : det u v p q ((D+t • (1:E →L[ℝ] E)) * Ring.inverse H) = (t*t-c*c)/4 := by
      rw [show H = base (M 0) u v p q from rfl, at_base h]
      simp [det,h.pu,h.pv,h.qu,h.qv,hpu,hqv,hpv,hqu]
    rw [← hb]
    exact hj
  have ha : (0*0-c*c)/4 < 0 := by nlinarith
  have hb : 0 < (2*c*(2*c)-c*c)/4 := by nlinarith
  filter_upwards [denominator h (2*c) hY, (hJ 0).eventually (gt_mem_nhds ha),
    (hJ (2*c)).eventually (lt_mem_nhds hb), self_mem_nhdsWithin]
    with δ hu hl hr hδ
  have hp : 0 < δ := hδ
  have hcX : Continuous (X δ) := by unfold X; fun_prop
  have hcZ : Continuous (Z δ) := by unfold Z; fun_prop
  have hcJ : ContinuousOn (J δ) (Icc 0 (2*c)) := by
    intro t ht
    have hi : ContinuousAt Ring.inverse (Z δ t) := inv_cont (hu t ht)
    have hc : ContinuousAt (fun r => X δ r * Ring.inverse (Z δ r)) t :=
      hcX.continuousAt.mul (hi.comp hcZ.continuousAt)
    exact ((cont_det u v p q).continuousAt.comp
      hc).continuousWithinAt
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc (by positivity : 0 ≤ 2*c) hcJ
    (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  have htp : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hl.ne hz)
  obtain ⟨z,hn,he⟩ := eig h δ (X δ t) (Z δ t) rfl (hu t ht) hz
  refine ⟨-1-δ*t,sub_lt_self _ (mul_pos hp htp),z,hn,?_⟩
  have hy : δ • Y δ = M δ - M 0 := by
    simp [Y,slope_def_module,smul_inv_smul₀ hp.ne']
  have hy' : δ • Y δ z = M δ z - M 0 z := congrArg (fun A : E →L[ℝ] E => A z) hy
  change M 0 z + z + δ • (Y δ z + t • z) = 0 at he
  rw [smul_add,hy',smul_smul] at he
  rw [sub_smul,neg_smul,one_smul, ← sub_eq_zero]
  exact Eq.trans (by abel) he

end Gsqg.PeriodicSplit
