module

public import Gsqg.Plane.Local

/-!
# Physical particles up to the maximal endpoint

The passive components of a datum are rearranged by the very same
measure-preserving map. Their velocity bounds can therefore use different
scales. A uniform velocity estimate gives a limiting material center even
when the spatial velocity gradient becomes unbounded.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal

namespace Gsqg.Plane.Local

variable {α S T : ℝ} {f b : Data} {θ : ScalarPath} {u : VectorPath}

/-- Displacement of the physical flow between arbitrary times of its slab. -/
theorem physical_step (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    {V : ℝ} (hV : 0 ≤ V) (hu : ∀ t ∈ Icc 0 S, ∀ x, ‖u t x‖ ≤ V)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (x : E) :
    ‖(physical ha hb h).forwardE s x - (physical ha hb h).forwardE t x‖ ≤ V * |s-t| := by
  have hm := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := |V|) ((physical ha hb h).forwardE_trajectory x)
    (fun r hr => (hu r hr _).trans (le_abs_self _)) ht hs
  rwa [Real.norm_eq_abs,abs_of_nonneg hV] at hm

/-- Every passive component retains the distribution of its own datum. -/
theorem passive_rearranged (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    {ψ : ScalarPath} (hp : Passive S (pull b) (fun t => pull (ψ t)) (pullVelocity u))
    {t : ℝ} (ht : t ∈ Icc 0 S) : Rearranged (ψ t) b := by
  let H := physical ha hb h
  let e := L.toHomeomorph.toMeasurableEquiv
  let F := e.symm.trans ((H.measurableFlow ⟨t,ht⟩ H.start).trans e)
  refine ⟨F, Exterior.measurePreserving_conj
    (H.flow_preserving (physical_div ha hb h) ⟨t,ht⟩ H.start), ?_⟩
  funext x
  have he := congrFun (H.pullback hp ht) (L.symm x)
  rw [H.backward_eq ht, pull, L.apply_symm_apply] at he
  exact he


/-- The actual closed solution is the sum of two passive scalars,
both transported by its own material flow. -/
theorem split_rearranged (ha : 0 < α) (hb : α < 1)
    (h : Solves α (f+b) S θ u) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∃ F B : Data, Rearranged F f ∧ Rearranged B b ∧ θ t = F + B := by
  obtain ⟨ψ,_,hp⟩ := exists_passive_path ha hb h f
  obtain ⟨χ,_,hq⟩ := exists_passive_path ha hb h b
  refine ⟨ψ t, χ t, passive_rearranged ha hb h hp ht, passive_rearranged ha hb h hq ht,?_⟩
  let H := physical ha hb h
  ext x
  have he : pull (θ t) (L.symm x) =
      pull (ψ t) (L.symm x) + pull (χ t) (L.symm x) := by
    rw [H.pullback (ofSolves h) ht,H.pullback hp ht,H.pullback hq ht]
    rfl
  simpa only [pull,L.apply_symm_apply,add_apply] using he

/-- A bound uniform in the time slab. The background uses its full
initial size, while the packet uses the scale-sensitive interpolation
between its own amplitude and its mass. -/
theorem split_speed (ha : 0 < α) (hb : α < 1) (h : Solves α (f+b) S θ u)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : E) :
    ‖u t x‖ ≤ datumSize α f +
      velocityConstant α * (SchwartzMap.seminorm ℝ 0 0 b)^((1+α)/2) *
        (∫ y, ‖b y‖)^((1-α)/2) := by
  obtain ⟨F,B,hF,hB,he⟩ := split_rearranged ha hb h ht
  have hv : velocity α (F + B) x = velocity α F x + velocity α B x := by
    simp only [velocity,add_apply,add_smul]
    exact integral_add (velocity_integrable ha hb F x) (velocity_integrable ha hb B x)
  rw [(h.law t ht).eq_velocity,he,hv,← hF.datumSize_eq α,← hB.seminorm_eq,
    ← hB.integral_eq (fun z => ‖z‖)]
  exact (norm_add_le _ _).trans (add_le_add (velocity_le_datumSize ha hb _ _)
    (norm_velocity_le_interpolation ha hb B (B.norm_le_seminorm ℝ) x))


/-- The chosen physical flow is independent of the interval used to
construct it. The claim uses only uniqueness of trajectories. -/
theorem forwardE_agree {v : Velocity} (H : SmoothField S v) (K : SmoothField T v)
    {t : ℝ} (hs : t ∈ Icc 0 S) (ht : t ∈ Icc 0 T) (x : E) :
    H.forwardE t x = K.forwardE t x := by
  have aux {A B : ℝ} (P : SmoothField A v) (Q : SmoothField B v)
      (hle : A ≤ B) (htA : t ∈ Icc 0 A) : P.forwardE t x = Q.forwardE t x := by
    have hi : Icc 0 A ⊆ Icc 0 B := Icc_subset_Icc_right hle
    have hq : Transport.Trajectory A v (fun r => Q.forward r (L.symm x)) :=
      fun r hr => (Q.forward_trajectory (L.symm x) r (hi hr)).mono hi
    have he := P.trajectory_unique (left_mem_Icc.mpr P.positive.le)
      (P.forward_trajectory (L.symm x)) hq (by rw [P.forward_zero,Q.forward_zero])
    exact congrArg L (he htA)
  rcases le_total S T with hle | hle
  · exact aux H K hle hs
  · exact (aux K H hle ht).symm

/-- Canonical trajectory on the half-open interval. Values away from
the interval are set to the initial point. -/
def particle (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α f T θ u) (x₀ : E) (t : ℝ) : E :=
  if ht : t ∈ Ico 0 T then
    (physical ha hb (h ((t+T)/2) (by linarith [ht.1,ht.2])
      (by linarith [ht.2]))).forwardE t x₀
  else x₀

theorem particle_eq (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α f T θ u) (x₀ : E) (hS : 0 < S) (hST : S < T)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    particle ha hb h x₀ t = (physical ha hb (h S hS hST)).forwardE t x₀ := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt hST⟩
  rw [particle,dite_eq_left ht']
  exact forwardE_agree _ _ ⟨ht.1,by linarith [ht'.2]⟩ ht x₀

theorem particle_zero (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (x₀ : E) :
    particle ha hb h x₀ 0 = x₀ := by
  rw [particle_eq ha hb h x₀ (half_pos hT) (half_lt_self hT)
    (left_mem_Icc.mpr (half_pos hT).le),SmoothField.forwardE_zero]
  rfl


theorem particle_step (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α f T θ u) (x₀ : E)
    {V : ℝ} (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    ‖particle ha hb h x₀ s - particle ha hb h x₀ t‖ ≤ V * |s-t| := by
  obtain ⟨R,hR,hRT⟩ := exists_between (max_lt hs.2 ht.2)
  obtain ⟨hsR,htR⟩ := max_lt_iff.mp hR
  have hR₀ := hs.1.trans_lt hsR
  have hs' : s ∈ Icc 0 R := ⟨hs.1,hsR.le⟩
  have ht' : t ∈ Icc 0 R := ⟨ht.1,htR.le⟩
  rw [particle_eq ha hb h x₀ hR₀ hRT hs',particle_eq ha hb h x₀ hR₀ hRT ht']
  exact physical_step ha hb (h R hR₀ hRT) hV
    (fun r hr => hu r ⟨hr.1,hr.2.trans_lt hRT⟩) hs' ht' x₀

/-- Endpoint convergence with a pointwise remaining-displacement bound. -/
theorem particle_limit (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (x₀ : E)
    {V : ℝ} (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V) :
    ∃ x : E, Tendsto (particle ha hb h x₀) (𝓝[<] T) (𝓝 x) ∧
      ∀ t ∈ Ico 0 T, ‖x - particle ha hb h x₀ t‖ ≤ V * (T-t) := by
  let X := particle ha hb h x₀
  have hl : LipschitzOnWith ⟨V,hV⟩ X (Ico 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [dist_eq_norm,Real.dist_eq]
    exact particle_step ha hb h x₀ hV hu hs ht
  have hin : 𝓝[<] T ≤ 𝓟 (Ico 0 T) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hT]
    exact inf_le_right
  have hc : Cauchy (𝓝[<] T) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp
    (hc.map_of_le hl.uniformContinuousOn hin)
  refine ⟨x,hx,fun t ht => ?_⟩
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
  exact le_of_tendsto_of_tendsto (hx.sub_const (X t)).norm
    (((hid.sub_const t).abs).const_mul V)
    (eventually_of_mem (le_principal_iff.mp hin) fun _ hs =>
      particle_step ha hb h x₀ hV hu hs ht)


/-- The real material point on every regular subinterval has a limiting
position controlled by the same speed bound as every preceding position. -/
theorem exists_particle (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (x₀ : E)
    {V : ℝ} (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V) :
    ∃ X : ℝ → E, ∃ x : E, X 0 = x₀ ∧
      (∀ S : ℝ, ∀ hS : 0 < S, ∀ hST : S < T, ∀ t ∈ Icc 0 S,
        X t = (physical ha hb (h S hS hST)).forwardE t x₀) ∧
      (∀ t ∈ Ico 0 T, ‖X t - x₀‖ ≤ V*t) ∧
      Tendsto X (𝓝[<] T) (𝓝 x) ∧ ‖x-x₀‖ ≤ V*T := by
  obtain ⟨x,hx,hd⟩ := particle_limit ha hb hT h x₀ hV hu
  have h₀ := particle_zero ha hb hT h x₀
  have hz : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  refine ⟨particle ha hb h x₀,x,h₀,fun _ hS hST _ ht => particle_eq ha hb h x₀ hS hST ht,
    ?_,hx,?_⟩
  · intro t ht
    have he := particle_step ha hb h x₀ hV hu ht hz
    rwa [h₀,sub_zero,abs_of_nonneg ht.1] at he
  · simpa only [h₀,sub_zero] using hd 0 hz


/-- The glued path solves the physical characteristic equation at every
regular time, including the one-sided initial endpoint. -/
theorem particle_trajectory (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α f T θ u) (x₀ : E) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (particle ha hb h x₀) (u t (particle ha hb h x₀ t)) (Ico 0 T) t := by
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hS := ht.1.trans_lt htS
  have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
  have hm : Icc 0 S ∈ 𝓝[Ico 0 T] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htS)]
      with r hr hr'
    exact ⟨hr.1,le_of_lt hr'⟩
  rw [particle_eq ha hb h x₀ hS hST ht']
  have hd := (physical ha hb (h S hS hST)).forwardE_trajectory x₀ t ht'
  exact (hd.congr_of_mem (fun _ hr => particle_eq ha hb h x₀ hS hST hr) ht').mono_of_mem_nhdsWithin hm

theorem particle_value (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α f T θ u) (x₀ : E) {t : ℝ} (ht : t ∈ Ico 0 T) :
    θ t (particle ha hb h x₀ t) = f x₀ := by
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hS := ht.1.trans_lt htS
  have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
  rw [particle_eq ha hb h x₀ hS hST ht']
  simpa only [SmoothField.forwardE,pull,L.apply_symm_apply] using
    physical_transport ha hb (h S hS hST) ht' (L.symm x₀)


theorem split_speed_before (ha : 0 < α) (hb : α < 1)
    (h : RegularBefore α (f+b) T θ u) {t : ℝ} (ht : t ∈ Ico 0 T) (x : E) :
    ‖u t x‖ ≤ datumSize α f +
      velocityConstant α * (SchwartzMap.seminorm ℝ 0 0 b)^((1+α)/2) *
        (∫ y, ‖b y‖)^((1-α)/2) := by
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  exact split_speed ha hb (h S (ht.1.trans_lt htS) hST) ⟨ht.1,htS.le⟩ x

end Gsqg.Plane.Local

