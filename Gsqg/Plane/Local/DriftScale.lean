module

public import Gsqg.Plane.Local.Drift
public import Gsqg.Plane.Insertion.Trials
public import Gsqg.Plane.Insertion.Holder

/-!
# Drift estimates for the actual concentrated data

The amplitude and mass identities are proved directly for the physical
perturbation. For a compact set of core profiles and any fixed continuous
linear correction, the trial bounds are uniform over all speeds at least
one and all sufficiently small lengths.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Local

open Spatial Insertion

variable {α N δ C R S T : ℝ} {f q b : Data} {θ : ScalarPath} {u : VectorPath}

private theorem seminorm_sup_bound {g : Data} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, ‖g y‖ ≤ M) : SchwartzMap.seminorm ℝ 0 0 g ≤ M := by
  apply SchwartzMap.seminorm_le_bound ℝ 0 0 g hM
  intro y
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h y

/-- Exact amplitude of the physical perturbation, including the zero case. -/
theorem perturb_sup (α : ℝ) (hN : 0 < N) (hd : 0 < δ) (q : Data) :
    SchwartzMap.seminorm ℝ 0 0 (perturb α N hd q) =
      N * δ^α * SchwartzMap.seminorm ℝ 0 0 q := by
  have hA : 0 < N * δ^α := by positivity
  have hn (y : E) :
      ‖perturb α N hd q y‖ = N * δ^α * ‖q (δ⁻¹ • y)‖ := by
    rw [perturb_apply,norm_mul,Real.norm_of_nonneg hA.le]
  apply le_antisymm
  · apply seminorm_sup_bound (mul_nonneg hA.le (apply_nonneg _ _))
    intro y
    rw [hn]
    exact mul_le_mul_of_nonneg_left (q.norm_le_seminorm ℝ _) hA.le
  · apply (le_div_iff₀' hA).mp
    apply seminorm_sup_bound (div_nonneg (apply_nonneg _ _) hA.le)
    intro y
    apply (le_div_iff₀' hA).mpr
    have he := (perturb α N hd q).norm_le_seminorm ℝ (δ • y)
    rwa [hn,inv_smul_smul₀ hd.ne'] at he

/-- Exact planar Jacobian in the `L¹` norm. -/
theorem perturb_L1 (α : ℝ) (hN : 0 < N) (hd : 0 < δ) (q : Data) :
    (∫ y, ‖perturb α N hd q y‖) = N * δ^α * δ^2 * ∫ y, ‖q y‖ := by
  have he : (fun y => ‖perturb α N hd q y‖) =
      fun y => N * δ^α * ‖q (δ⁻¹ • y)‖ := by
    funext y
    rw [perturb_apply,norm_mul,Real.norm_of_nonneg (by positivity)]
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : E => ‖q y‖) hd.le,finrank_euclideanSpace_fin,smul_eq_mul,mul_assoc (N * δ^α)]


theorem perturb_bounds (α : ℝ) (hN : 0 < N) (hd : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ C) (hm : (∫ y, ‖q y‖) ≤ C) :
    SchwartzMap.seminorm ℝ 0 0 (perturb α N hd q) ≤ C * (N * δ^α) ∧
    (∫ y, ‖perturb α N hd q y‖) ≤ C * (N * δ^α) * δ^2 := by
  rw [perturb_sup α hN,perturb_L1 α hN,mul_comm C,mul_right_comm _ C]
  exact ⟨mul_le_mul_of_nonneg_left hsup (by positivity),
    mul_le_mul_of_nonneg_left hm (by positivity)⟩

theorem perturb_speed (ha : 0 < α) (hb : α < 1) (hN : 0 < N) (hd : 0 < δ)
    (h : Solves α (f + perturb α N hd q) S θ u)
    (hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ C) (hm : (∫ y, ‖q y‖) ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : E) :
    ‖u t x‖ ≤ datumSize α f + velocityConstant α * C * N * δ := by
  obtain ⟨hs,hl⟩ := perturb_bounds α hN hd hsup hm
  exact scaled_speed ha hb h ((apply_nonneg _ _).trans hsup) hN hd hs hl ht x


/-- The local oscillation removed at speed `N` is the oscillation at
unit speed divided by `N`. The identity is also valid at zero speed
with the totalized inverse. -/
theorem flatten_speed (α N : ℝ) (χ f : Data) (hd : 0 < δ) :
    flatten α N χ f δ = N⁻¹ • flatten α 1 χ f δ := by
  rw [flatten_pos hd,flatten_pos hd]
  have he : background α N hd f = N⁻¹ • background α 1 hd f := by
    simp [background]
  rw [he]
  ext x
  simp only [window_apply,smul_apply,smul_eq_mul]
  ring

/-- A fixed continuous linear correction preserves uniform profile
bounds. The core can range over any compact family. In particular, the
frequency correction does not need a support bound. -/
theorem uniform_corrected_trials (hb : α < 1) (hR : 0 < R)
    (f : Data) {K : Set Data} (hK : IsCompact K) (A : Data →L[ℝ] Data) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ N : ℝ, 1 ≤ N → ∀ w ∈ K,
      let q := A (raw α N hR f δ w)
      Insertion.size q < C ∧ (∫ y, ‖q y‖) < C := by
  let B := Icc (0:ℝ) 1 ×ˢ K
  have hc : IsCompact B := isCompact_Icc.prod hK
  let F := fun z : Data × (ℝ × Data) => A (z.2.2 - z.2.1 • z.1)
  let J := fun z => max (Insertion.size (F z)) (∫ y, ‖F z y‖)
  have hF : Continuous F := by unfold F; fun_prop
  have hJ : Continuous J := by
    unfold J
    simp_rw [← SchwartzMap.norm_toLp_one]
    exact (size_continuous.comp hF).max (SchwartzMap.continuous_toLp.comp hF).norm
  obtain ⟨D,hD⟩ := (hc.image (hJ.comp
    ((continuous_const (y := (0:Data))).prodMk continuous_id))).bddAbove
  let C := max D 0 + 1
  have hC : 0 < C := by unfold C; positivity
  have hsub : ({0} : Set Data) ×ˢ B ⊆ J ⁻¹' Iio C := by
    rintro ⟨z,p⟩ ⟨(rfl : z = 0),hp⟩
    exact ((hD ⟨p,hp,rfl⟩).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  obtain ⟨U,W,hU,_,hu,hw,huw⟩ :=
    generalized_tube_lemma isCompact_singleton hc (isOpen_Iio.preimage hJ) hsub
  have hsmall := (flatten_zero hb (le_refl 1) (cutoff hR) f).eventually
    (hU.mem_nhds (singleton_subset_iff.mp hu))
  refine ⟨C,hC,?_⟩
  filter_upwards [hsmall,self_mem_nhdsWithin] with δ hδ hd
  intro N hN w hw'
  have hm : (N⁻¹,w) ∈ B :=
    ⟨⟨inv_nonneg.mpr (zero_le_one.trans hN), inv_le_one_of_one_le₀ hN⟩,hw'⟩
  have hlt : J (flatten α 1 (cutoff hR) f δ,N⁻¹,w) < C := huw (mk_mem_prod hδ (hw hm))
  simp only [raw,flatten_speed α N _ _ (show 0 < δ from hd)]
  exact max_lt_iff.mp hlt


/-- The input bound used to choose the moment or frequency correction
can itself be fixed before choosing the speed. -/
theorem uniform_raw (hb : α < 1) (hR : 0 < R) (hf : Central f)
    {K : Set Data} (hK : IsCompact K) (he : ∀ w ∈ K, Central w)
    (hs : ∀ w ∈ K, ∀ z : E, 10 * R < ‖z‖ → w z = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ N : ℝ, 1 ≤ N → ∀ w ∈ K,
      Raw R B (raw α N hR f δ w) := by
  obtain ⟨C,hC,h⟩ := uniform_corrected_trials hb hR f hK (ContinuousLinearMap.id ℝ Data)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with δ hδ hd
  intro N hN w hw
  have hu : Insertion.size (raw α N hR f δ w) < C := (hδ N hN w hw).1
  have hd' : 0 < δ := hd
  refine ⟨?_,raw_support α N hR f hd' (hs w hw),small_of_size hu,jets_of_size hu⟩
  unfold raw
  rw [flatten_pos hd']
  exact central_sub (he w hw) (window_central (cutoff_central hR)
    (bg_central α (zero_lt_one.trans_le hN) hd' hf))


open MomentCorrection (shift)

theorem shift_rearranged (x₀ : E) (q : Data) : Rearranged (shift x₀ q) q := by
  refine ⟨MeasurableEquiv.addRight (-x₀),measurePreserving_add_right volume (-x₀),?_⟩
  funext x
  change q (x-x₀) = q (x + -x₀)
  rw [sub_eq_add_neg]

/-- The same bounds for an arbitrary prescribed insertion point. -/
theorem shift_perturb_bounds (α : ℝ) (hN : 0 < N) (hd : 0 < δ)
    (hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ C) (hm : (∫ y, ‖q y‖) ≤ C) (x₀ : E) :
    SchwartzMap.seminorm ℝ 0 0 (shift x₀ (perturb α N hd q)) ≤ C * (N * δ^α) ∧
    (∫ y, ‖shift x₀ (perturb α N hd q) y‖) ≤ C * (N * δ^α) * δ^2 := by
  have he := shift_rearranged x₀ (perturb α N hd q)
  rw [he.seminorm_eq,he.integral_eq (fun z => ‖z‖)]
  exact perturb_bounds α hN hd hsup hm

/-- Exact restoration of the physical background and packet around `x₀`. -/
theorem shift_restore (α : ℝ) (hN : 0 < N) (hd : 0 < δ) (f q : Data) (x₀ : E) :
    shift x₀ (N • scalar α hd (background α N hd (shift (-x₀) f) + q)) =
      f + shift x₀ (perturb α N hd q) := by
  rw [restore α hN hd,map_add,Spatial.Translation.shift_inverse']


theorem shift_lifetime_restore (α : ℝ) (hN : 0 < N) (hd : 0 < δ) (f q : Data) (x₀ : E) :
    lifetime α (f + shift x₀ (perturb α N hd q)) =
      lifetime α (background α N hd (shift (-x₀) f) + q) / ENNReal.ofReal N := by
  rw [← shift_restore α hN hd,Spatial.Translation.lifetime_shift,
    Amplitude.lifetime_smul hN,lifetime_scale]

theorem shift_existsThrough_restore (hN : 0 < N) (hd : 0 < δ) (x₀ : E) :
    ExistsThrough α (f + shift x₀ (perturb α N hd q)) S ↔
      ExistsThrough α (background α N hd (shift (-x₀) f) + q) (S*N) := by
  rw [← shift_restore α hN hd,Spatial.Translation.existsThrough_iff,
    Amplitude.existsThrough_iff hN,Spatial.existsThrough_iff]

theorem shift_perturb_speed (ha : 0 < α) (hb : α < 1) (hN : 0 < N) (hd : 0 < δ)
    {x₀ : E} (h : Solves α (f + shift x₀ (perturb α N hd q)) S θ u)
    (hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ C) (hm : (∫ y, ‖q y‖) ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : E) :
    ‖u t x‖ ≤ datumSize α f + velocityConstant α * C * N * δ := by
  obtain ⟨hs,hl⟩ := shift_perturb_bounds α hN hd hsup hm x₀
  exact scaled_speed ha hb h ((apply_nonneg _ _).trans hsup) hN hd hs hl ht x


theorem shift_holder_small {β ε : ℝ} (x₀ : E) (h : HolderSmall β ε q) :
    HolderSmall β ε (shift x₀ q) := by
  refine ⟨fun x => h.1 (x - x₀),fun x y => ?_⟩
  simpa only [Spatial.Translation.shift_apply,sub_sub_sub_cancel_right] using
    h.2 (x - x₀) (y - x₀)

/-- The packet bounds are uniform in the speed. At a chosen speed one
further restriction on the length gives simultaneous smallness in both
norms, while preserving either exterior prescription. -/
theorem physical_trial_bounds (ha : 0 < α) (hb : α < 1) (hR : 0 < R)
    (f : Data) (x₀ : E) {K : Set Data} (hK : IsCompact K) (A : Data →L[ℝ] Data)
    {s β ε c : ℝ} (hs : s < 1 + α) (hβ : 0 < β) (hl : β < α)
    (hε : 0 < ε) (hc : 0 < c) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ hd : 0 < δ, ∀ w ∈ K,
      let q := A (raw α N hR (shift (-x₀) f) δ w)
      let b := shift x₀ (perturb α N hd q)
      Small s ε b ∧ HolderSmall β ε b ∧
      SchwartzMap.seminorm ℝ 0 0 b ≤ C * (N * δ^α) ∧
      (∫ y, ‖b y‖) ≤ C * (N * δ^α) * δ^2 ∧
      (Gap c q → Gap κ b) ∧ (Compact q → Compact b) ∧
      (∀ m, Moments m q → Moments m b) := by
  obtain ⟨C,hC,hw⟩ := uniform_corrected_trials hb hR (shift (-x₀) f) hK A
  refine ⟨C,hC,fun N hN => ?_⟩
  have hn := zero_lt_one.trans_le hN
  filter_upwards [hw,uniform_trials ha hb hs hn hε hc C κ,uniform_holder ha hb hβ hl hn hC hε]
    with δ hd' ht hh
  intro hd w hw'
  let q := A (raw α N hR (shift (-x₀) f) δ w)
  obtain ⟨hsize,hL⟩ := hd' N hN w hw'
  have hj := jets_of_size hsize
  obtain ⟨hm,hg,hcomp,hmom,_⟩ := ht hd q (small_of_size hsize)
  have hJ : TwoJets C q := fun i hi x =>
    (q.norm_iteratedFDeriv_le_seminorm ℝ i x).trans (hj i hi).le
  obtain ⟨h₁,h₂⟩ := shift_perturb_bounds α hn hd (hj 0 zero_le_one).le hL.le x₀
  exact ⟨Spatial.Translation.small x₀ hm,shift_holder_small x₀ (hh hd q hJ),h₁,h₂,
    fun h => Spatial.Translation.gap x₀ (hg h),fun h => Spatial.Translation.compact x₀ (hcomp h),
    fun m h => Spatial.Translation.moments x₀ (hmom m h)⟩


/-- Restoring the flattened datum plus its correction gives the original
background plus the corrected packet at the prescribed insertion point. -/
theorem trial_restore (α : ℝ) (hN : 0 < N) (hR : 0 < R) (hd : 0 < δ)
    (f w : Data) (x₀ : E) (A : Data →L[ℝ] Data) :
    let g := shift (-x₀) f
    let r := raw α N hR g δ w
    shift x₀ (perturb α N hd (w + flatPart α N hd (cutoff hR) g + (A r - r))) =
      f + shift x₀ (perturb α N hd (A r)) := by
  let g := shift (-x₀) f
  let r := raw α N hR g δ w
  have he : w + flatPart α N hd (cutoff hR) g + (A r - r) =
      background α N hd g + A r := by
    unfold r raw flatPart
    rw [flatten_pos hd]
    abel
  dsimp only
  rw [he]
  exact shift_restore α hN hd f _ x₀


/-- A failed normalized trial supplies a genuine maximal solution with
a finite physical lifetime and a material endpoint. The particle is the
canonical one defined from the true solution on shorter intervals. -/
theorem exists_trial_particle (ha : 0 < α) (hb : α < 1) (hN : 0 < N) (hd : 0 < δ)
    (hT : 0 < T) (x₀ : E) (hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ C)
    (hm : (∫ y, ‖q y‖) ≤ C)
    (hbad : ¬ ExistsThrough α (background α N hd (shift (-x₀) f) + q) T) :
    let b := shift x₀ (perturb α N hd q)
    let V := datumSize α f + velocityConstant α * C * N * δ
    ∃ S : ℝ, 0 < S ∧ S ≤ T/N ∧ lifetime α (f+b) = ENNReal.ofReal S ∧
      ∃ θ u, Maximal α (f+b) θ u ∧ ∃ hr : RegularBefore α (f+b) S θ u,
      (∀ t ∈ Ico 0 S, ∀ y, ‖u t y‖ ≤ V) ∧
      ∃ x : E, Tendsto (particle ha hb hr x₀) (𝓝[<] S) (𝓝 x) ∧
        ‖x - x₀‖ ≤ V * (T/N) ∧
        (∀ t ∈ Ico 0 S, ‖particle ha hb hr x₀ t - x₀‖ ≤ V * (T/N)) ∧
        (∀ t ∈ Ico 0 S, ‖x - particle ha hb hr x₀ t‖ ≤ V * (S-t)) := by
  let b := shift x₀ (perturb α N hd q)
  let V := datumSize α f + velocityConstant α * C * N * δ
  have hbad' : ¬ ExistsThrough α (f+b) (T/N) := by
    intro hw
    have he := (shift_existsThrough_restore (α:=α) (f:=f) (q:=q) hN hd x₀).mp hw
    rw [div_mul_cancel₀ _ hN.ne'] at he
    exact hbad he
  obtain ⟨θ,u,hθ⟩ := exists_maximal ha hb (f+b)
  have hle := lifetime_le_of_not_closed (div_pos hT hN) hbad'
  have hne := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let S := (lifetime α (f+b)).toReal
  have hS : 0 < S := ENNReal.toReal_pos hθ.positive.ne' hne
  have he : lifetime α (f+b) = ENNReal.ofReal S := (ENNReal.ofReal_toReal hne).symm
  have hST : S ≤ T/N :=
    (ENNReal.ofReal_le_ofReal_iff (div_pos hT hN).le).mp (he.ge.trans hle)
  have hr := regular_before hθ hS he
  obtain ⟨hs,hl⟩ := shift_perturb_bounds α hN hd hsup hm x₀
  have hC := (apply_nonneg _ _).trans hsup
  have hu (t : ℝ) (ht : t ∈ Ico 0 S) (y : E) : ‖u t y‖ ≤ V :=
    scaled_speed_before ha hb hr hC hN hd hs hl ht y
  have hz : (0:ℝ) ∈ Ico 0 S := left_mem_Ico.mpr hS
  have hV : 0 ≤ V := (norm_nonneg _).trans (hu 0 hz 0)
  obtain ⟨x,hx,hstep⟩ := particle_limit ha hb hS hr x₀ hV hu
  have h₀ := particle_zero ha hb hS hr x₀
  refine ⟨S,hS,hST,he,θ,u,hθ,hr,hu,x,hx,?_,?_,hstep⟩
  · have h := hstep 0 hz
    rw [h₀,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hST hV)
  · intro t ht
    have h := particle_step ha hb hr x₀ hV hu ht hz
    rw [h₀,sub_zero,abs_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ht.2.le.trans hST) hV)

/-- The two physical passive data to which the separation estimates apply. -/
theorem trial_split (α : ℝ) (hN : 0 < N) (hR : 0 < R) (hd : 0 < δ)
    (f w : Data) (x₀ : E) (A : Data →L[ℝ] Data) :
    let g := shift (-x₀) f
    let r := raw α N hR g δ w
    let P := (shift x₀).comp (perturb α N hd)
    f + P (A r) = P w + P (flatPart α N hd (cutoff hR) g + (A r - r)) := by
  let g := shift (-x₀) f
  let r := raw α N hR g δ w
  let P := (shift x₀).comp (perturb α N hd)
  have he : P (w + flatPart α N hd (cutoff hR) g + (A r - r)) = f + P (A r) :=
    trial_restore α hN hR hd f w x₀ A
  rw [add_assoc,map_add] at he
  exact he.symm


/-- One positive margin suffices simultaneously for all short solutions
and all possible positions of their limiting particles. -/
theorem drift_neighborhood (ha : 0 < α) (hb : α < 1) (f : Data)
    (hC : 0 ≤ C) (hT : 0 < T) (hR : 0 ≤ R) {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ N₀ δ₀ ρ : ℝ, 0 < N₀ ∧ 0 < δ₀ ∧ 0 < ρ ∧
      ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀, ∀ S : ℝ, S ≤ T / N →
        let V := datumSize α f + velocityConstant α * C * N * δ
        Metric.closedBall x₀ (δ * R + V * S + ρ) ⊆ U ∧
        ∀ x : E, ‖x-x₀‖ ≤ V * (T/N) → Metric.closedBall x (δ * R + ρ) ⊆ U := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N₀,δ₀,hN₀,hδ₀,h⟩ := drift_threshold ha hb f hC hT hR (half_pos hr)
  refine ⟨N₀,δ₀,r/2,hN₀,hδ₀,half_pos hr,?_⟩
  intro N hN δ hδ S hS
  let V := datumSize α f + velocityConstant α * C * N * δ
  have hV : 0 ≤ V := by
    have hN' := hN₀.trans_le hN
    have hd := hδ.1
    have hk := velocityConstant_pos ha hb
    exact add_nonneg (datumSize_nonneg ha hb f) (by positivity)
  have hv : V * (T/N) + δ * R < r/2 := h N hN δ hδ
  constructor
  · intro y hy
    apply hu
    rw [Metric.mem_ball,dist_eq_norm]
    change y ∈ Metric.closedBall x₀ (δ * R + V * S + r/2) at hy
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    linarith only [hy,hv,mul_le_mul_of_nonneg_left hS hV]
  · intro x hx y hy
    apply hu
    rw [Metric.mem_ball,dist_eq_norm]
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    change ‖x-x₀‖ ≤ V * (T/N) at hx
    linarith only [hy,hx,hv,norm_sub_le_norm_sub_add_norm_sub y x x₀]

end Gsqg.Plane.Local
