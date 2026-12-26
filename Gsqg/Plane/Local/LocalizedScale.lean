module

public import Gsqg.Plane.Local.Localized

/-!
# Prescribing the failure time without moving the singular set

Positive amplitude scaling changes the clock. At corresponding times it
multiplies all spatial derivatives of both fields by the same constant.
The set of singular points and the terminal particle position are unchanged.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace Gsqg.Plane.Local

variable {α T P a B : ℝ} {x₀ : E} {Ω : Set E} {θ : ScalarPath} {u : VectorPath} {g : Data}

private theorem clock_maps (ha : 0 < a) (he : a*P = T) :
    MapsTo (fun t : ℝ => a*t) (Ico 0 P) (Ico 0 T) :=
  fun _ ht => ⟨mul_nonneg ha.le ht.1,(mul_lt_mul_of_pos_left ht.2 ha).trans_eq he⟩

private theorem clock_limit (ha : 0 < a) (he : a*P = T) :
    Tendsto (fun t : ℝ => a*t) (𝓝[<] P) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [← he]
    exact ((continuous_const.mul continuous_id).tendsto P).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mul_lt_mul_of_pos_left ht ha).trans_eq he

private theorem smul_gradient (ha : 0 < a) (g : Data) (x : E) :
    ‖fderiv ℝ (a • g : Data) x‖ = a * ‖fderiv ℝ g x‖ := by
  change ‖fderiv ℝ (a • (g : E → ℝ)) x‖ = _
  simp only [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ha]

private theorem singularSet_scaled_subset (ha : 0 < a) (he : a*P = T) (θ : ScalarPath) :
    singularSet P (fun t => a • θ (a*t)) ⊆ singularSet T θ := by
  rintro x ⟨t,z,hi,ht,hz,hg⟩
  refine ⟨fun n => a * t n,z,fun n => clock_maps ha he (hi n),
    (clock_limit ha he).comp ht,hz,?_⟩
  simp only [smul_gradient ha] at hg
  exact (tendsto_const_mul_atTop_of_pos ha).mp hg

theorem singularSet_scaled (ha : 0 < a) (he : a*P = T) (θ : ScalarPath) :
    singularSet P (fun t => a • θ (a*t)) = singularSet T θ := by
  apply Subset.antisymm (singularSet_scaled_subset ha he θ)
  have he' : a⁻¹*T = P := by rw [← he,inv_mul_cancel_left₀ ha.ne']
  simpa only [mul_inv_cancel_left₀ ha.ne',inv_smul_smul₀ ha.ne'] using
    singularSet_scaled_subset (inv_pos.mpr ha) he' (fun t => a • θ (a*t))

theorem Confined.scale (h : Confined T x₀ Ω θ u) (ha : 0 < a) (he : a*P = T) :
    Confined P x₀ Ω (fun t => a • θ (a*t)) (fun t => a • u (a*t)) := by
  obtain ⟨hne,hk,X,x,r,hr,h₀,hX,hlim,hsub,hΩ⟩ := h
  unfold Confined
  rw [singularSet_scaled ha he]
  refine ⟨hne,hk,fun t => X (a*t),x,r,hr,by simpa only [mul_zero] using h₀,?_,
    hlim.comp (clock_limit ha he),hsub,hΩ⟩
  intro t ht
  have ht' : HasDerivWithinAt (fun s : ℝ => a*s) a (Ico 0 P) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
  exact (hX _ (clock_maps ha he ht)).scomp t ht' (clock_maps ha he)

private theorem uniform_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f F : ℝ → E → V} {v w : E → V} {W : Set E} (hP : 0 < P)
    (ha : 0 < a) (he : a*P = T) (h : TendstoUniformlyOn f v (𝓝[<] T) W)
    (hf : ∀ t ∈ Ico 0 P, ∀ x ∈ W, F t x = a • f (a*t) x)
    (hv : ∀ x ∈ W, w x = a • v x) :
    TendstoUniformlyOn F w (𝓝[<] P) W := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu := (clock_limit ha he).eventually
    (Metric.tendstoUniformlyOn_iff.mp h (ε/a) (div_pos hε ha))
  filter_upwards [hu,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hP)]
    with t ht hlt hgt
  intro x hx
  rw [hv x hx,hf t ⟨le_of_lt hgt,hlt⟩ x hx,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg ha.le,← dist_eq_norm]
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ ha).mp (ht x hx))

theorem SmoothLimit.scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → E → V} (h : SmoothLimit f T Ω) (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (f t))
    (hP : 0 < P) (ha : 0 < a) (he : a*P = T) :
    SmoothLimit (fun t => a • f (a*t)) P Ω := by
  obtain ⟨W,v,hw,hsub,hv,hu,hall⟩ := h
  refine ⟨W,a • v,hw,hsub,hv.const_smul a,uniform_scale hP ha he hu
    (fun _ _ _ _ => rfl) (fun _ _ => rfl),?_⟩
  intro n
  obtain ⟨hu',C,hC,hc⟩ := hall n
  have hf (t : ℝ) (ht : t ∈ Ico 0 P) (x : E) (_ : x ∈ W) :
      iteratedFDeriv ℝ n (a • f (a*t)) x = a • iteratedFDeriv ℝ n (f (a*t)) x :=
    iteratedFDeriv_const_smul_apply ((hs _ (clock_maps ha he ht)).of_le (by simp)).contDiffAt
  have hv' (x : E) (hx : x ∈ W) :
      iteratedFDeriv ℝ n (a • v) x = a • iteratedFDeriv ℝ n v x :=
    iteratedFDeriv_const_smul_apply ((hv.contDiffAt (hw.mem_nhds hx)).of_le (by simp))
  refine ⟨uniform_scale hP ha he hu' hf hv',a*a*C,by positivity,?_⟩
  intro t ht x hx
  rw [hf t ht x hx,hv' x hx,← smul_sub,norm_smul,Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (hc _ (clock_maps ha he ht) x hx) ha.le).trans_eq ?_
  rw [← he]
  ring

theorem Concentrated.scale (h : Concentrated α T B θ Ω)
    (ha : 0 < α) (hb : α < 1) (hΩ : IsOpen Ω) (hP : 0 < P)
    (hm : Maximal α g θ u) (hs : 0 < a) (he : a*P = T)
    (hl : lifetime α (a • g) = ENNReal.ofReal P) :
    Concentrated α P (a*B) (fun t => a • θ (a*t)) Ω := by
  have hB (t) (ht : t ∈ Ico 0 P) (x : E) (hx : x ∉ Ω) :
      ‖fderiv ℝ (a • θ (a*t) : Data) x‖ ≤ a*B := by
    rw [smul_gradient hs]
    exact mul_le_mul_of_nonneg_left (h.1 _ (clock_maps hs he ht) x hx) hs.le
  have hm' := Amplitude.maximal hs hm
  refine ⟨hB,tendsto_gradOn ha hb hP hm' hl hB,?_,
    fun _ hq => localized_eLpNorm_power ha hb hP hm' hl hB hq hΩ⟩
  simpa only [ENNReal.rpow_one] using localized_eLpNorm_power ha hb hP hm' hl hB hb.le hΩ

theorem Localized.finite (h : Localized α x₀ Ω g) : lifetime α g < ⊤ := by
  obtain ⟨T,θ,u,_,he,_⟩ := h
  exact he.trans_lt ENNReal.ofReal_lt_top

theorem Localized.scale (h : Localized α x₀ Ω g) (ha : 0 < α) (hb : α < 1)
    (hΩ : IsOpen Ω) (hs : 0 < a) : Localized α x₀ Ω (a • g) := by
  obtain ⟨T,θ,u,hT,he,hm,⟨B,hB,hc⟩,hθ,hu,hk⟩ := h
  have hP := div_pos hT hs
  have ht : a*(T/a) = T := mul_div_cancel₀ _ hs.ne'
  have hl : lifetime α (a • g) = ENNReal.ofReal (T/a) := by
    rw [Amplitude.lifetime_smul hs,he,ENNReal.ofReal_div_of_pos hs]
  have hv (t : ℝ) (hti : t ∈ Ico 0 T) : ContDiff ℝ ∞ (u t) := by
    obtain ⟨S,htS,hST⟩ := exists_between hti.2
    have hr := regular_before hm hT he S (hti.1.trans_lt htS) hST
    rw [(hr.law t ⟨hti.1,htS.le⟩).eq_velocity]
    exact velocity_smooth ha hb _
  exact ⟨T/a,_,_,hP,hl,Amplitude.maximal hs hm,
    ⟨a*B,mul_nonneg hs.le hB,hc.scale ha hb hΩ hP hm hs ht hl⟩,
    hθ.scale (fun t _ => (θ t).smooth ⊤) hP hs ht,hu.scale hv hP hs ht,hk.scale hs ht⟩

theorem Localized.prescribe (h : Localized α x₀ Ω g) (ha : 0 < α) (hb : α < 1)
    (hΩ : IsOpen Ω) (hP : 0 < P) :
    let a := (lifetime α g).toReal/P
    0 < a ∧ lifetime α (a • g) = ENNReal.ofReal P ∧ Localized α x₀ Ω (a • g) := by
  have ht := ENNReal.toReal_pos (lifetime_pos ha hb g).ne' h.finite.ne
  have hs := div_pos ht hP
  exact ⟨hs,Amplitude.lifetime_prescribed ht hP (ENNReal.ofReal_toReal h.finite.ne).symm,
    h.scale ha hb hΩ hs⟩

end Gsqg.Plane.Local
