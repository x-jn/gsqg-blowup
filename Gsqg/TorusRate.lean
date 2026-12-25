module

public import Gsqg.HeatAnalytic
public import Gsqg.TorusGradient
public import Gsqg.EnergyUnique
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# Time derivative of the genuine central matrix in Lemma 6.22

For a transported scalar which vanishes near the origin, differentiate the
matrix from the periodic Fourier law and integrate by parts on the torus.
The derivative falls on the kernel. The singular lattice causes no boundary
term since the product is identically zero in a neighborhood of each copy.
-/

noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped ContDiff Topology
namespace Gsqg.TorusRate
open HeatVelocity FourierDeriv

abbrev Matrix := Point →L[ℝ] Point

variable {α T r t : ℝ} {f : Field} {v : Point → Point} {P : Path} {u : Velocity}

private theorem integrate_direction (hf : ContDiff ℝ 1 f) (hpf : Periodic f)
    (hv : ContDiff ℝ 1 v) (hpv : Periodic v) (hd : divergence v = 0) :
    ∫ z in cell, fderiv ℝ f z (v z) = 0 := by
  let w := fun z ↦ (f z * (v z).1, f z * (v z).2)
  have hw : ContDiff ℝ 1 w := (hf.mul hv.fst).prodMk (hf.mul hv.snd)
  have hpw : Periodic w := by intro z k; simp only [w,hpf z k,hpv z k]
  rw [← EnergyUnique.integral_divergence hw hpw]
  apply integral_congr_ae
  filter_upwards with z
  have h (g : Field) (hg : ContDiff ℝ 1 g) (a : Point) :
      fderiv ℝ (fun y ↦ f y * g y) z a =
        f z * fderiv ℝ g z a + g z * fderiv ℝ f z a := by
    change fderiv ℝ (f * g) z a = _
    rw [((hf.differentiable (by simp) z).hasFDerivAt.mul
      (hg.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  have hz : fderiv ℝ (fun y ↦ (v y).1) z (1,0) + fderiv ℝ (fun y ↦ (v y).2) z (0,1) = 0 :=
    congrFun hd z
  unfold divergence w
  rw [h _ hv.fst,h _ hv.snd,EnergyUnique.gradient_components _ (v z)]
  linarith only [congrArg (fun y ↦ f z * y) hz]

/-- Periodic integration by parts tested against an arbitrary dual vector. -/
theorem transport_integral_zero {g : Point → Matrix}
    (hg : ContDiff ℝ 1 g) (hpg : Periodic g)
    (hv : ContDiff ℝ 1 v) (hpv : Periodic v) (hd : divergence v = 0) :
    ∫ z in cell, fderiv ℝ g z (v z) = 0 := by
  have hc := (hg.continuous_fderiv (by simp)).clm_apply hv.continuous
  have hi : IntegrableOn (fun z ↦ fderiv ℝ g z (v z)) cell :=
    hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc : IsCompact cell)
  obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (∫ z in cell, fderiv ℝ g z (v z))
  change L _ = ‖∫ z in cell, fderiv ℝ g z (v z)‖ at hL
  rw [← norm_eq_zero, ← hL, ← L.integral_comp_comm hi]
  have hp : Periodic (L ∘ g) := fun x k ↦ congrArg L (hpg x k)
  rw [← integrate_direction (L.contDiff.comp hg) hp hv hpv hd]
  apply integral_congr_ae
  filter_upwards with z
  rw [(L.hasFDerivAt.comp z (hg.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

private theorem smooth_at_cell (hα : 0 < α) (h1 : α < 1) {z : Point} (hz : z ∈ cell)
    (hn : z ≠ 0) : ContDiffAt ℝ ∞ (fderiv ℝ (kernel α)) z := by
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hz
  have hb := HeatRegularity.box_mem (show ‖z‖ ≤ 3*π/2 by linarith [pi_pos])
  have hs : ContDiffAt ℝ ∞ (kernel α) z :=
    (HeatRegularity.component_smooth hα h1 (show HeatBound.UnitDirection (0,-1) by
      simp [HeatBound.UnitDirection]) hb hn).prodMk
    (HeatRegularity.component_smooth hα h1 (show HeatBound.UnitDirection (1,0) by
      simp [HeatBound.UnitDirection]) hb hn)
  exact hs.fderiv_right (by simp)

private theorem product_smooth (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f)
    (hp : f =ᶠ[𝓝 0] fun _ ↦ 0) :
    ContDiff ℝ 1 (f • fderiv ℝ (kernel α)) ∧ Periodic (f • fderiv ℝ (kernel α)) := by
  let g := f • fderiv ℝ (kernel α)
  have hpg : Periodic g := by
    intro x k
    simp only [g,Pi.smul_apply',hf.2 x k,Gsqg.Quotient.periodic_fderiv (kernel_periodic α) x k]
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z ↦ ?_),hpg⟩
  obtain ⟨x,hx,k,rfl⟩ := Gsqg.Quotient.exists_cell z
  have hc : ContDiffAt ℝ 1 g x := by
    by_cases hn : x = 0
    · subst x
      refine (contDiffAt_const (c := (0:Matrix))).congr_of_eventuallyEq ?_
      filter_upwards [hp] with y hy
      change f y • fderiv ℝ (kernel α) y = 0
      rw [show f y = 0 from hy,zero_smul]
    exact (hf.1.contDiffAt.smul (smooth_at_cell hα h1 hx hn)).of_le (by simp)
  have he : g = g ∘ (fun y ↦ y-lattice k) := by
    funext y
    simpa only [Function.comp_apply, sub_add_cancel] using hpg (y-lattice k) k
  change ContDiffAt ℝ 1 g _
  rw [he]
  have hc' : ContDiffAt ℝ 1 g (x+lattice k-lattice k) := by simpa using hc
  exact hc'.comp (x+lattice k) (f := fun y ↦ y-lattice k) (contDiffAt_id.sub contDiffAt_const)

/-- The matrix flux after moving the derivative from the scalar to the kernel. -/
def flux (α : ℝ) (f : Field) (v : Point → Point) : Matrix :=
  ∫ z in cell, f z • fderiv ℝ (fderiv ℝ (kernel α)) z (v z)

theorem integration_by_parts (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f)
    (hp : f =ᶠ[𝓝 0] fun _ ↦ 0) (hv : ContDiff ℝ 1 v) (hpv : Periodic v)
    (hd : divergence v = 0) :
    (∫ z in cell, (-(fderiv ℝ f z (v z))) • fderiv ℝ (kernel α) z) = flux α f v := by
  obtain ⟨hg,hpg⟩ := product_smooth hα h1 hf hp
  have hi := ((hg.continuous_fderiv (by simp)).clm_apply hv.continuous).continuousOn
    |>.integrableOn_compact (μ := volume) (isCompact_Icc : IsCompact cell)
  have hi' : IntegrableOn (fun z ↦ (-(fderiv ℝ f z (v z))) • fderiv ℝ (kernel α) z) cell := by
    apply ContinuousOn.integrableOn_compact (μ := volume) (isCompact_Icc : IsCompact cell)
    intro z hz
    by_cases hn : z = 0
    · subst z
      refine (continuousAt_const (y := (0:Matrix))).congr_of_eventuallyEq ?_
        |>.continuousWithinAt
      filter_upwards [hp.fderiv (𝕜 := ℝ)] with y hy
      rw [hy]
      simp
    exact (((hf.1.continuous_fderiv (by simp)).clm_apply hv.continuous).neg.continuousAt.smul
      (smooth_at_cell hα h1 hz hn).continuousAt).continuousWithinAt
  rw [← add_zero (∫ z in cell, (-(fderiv ℝ f z (v z))) • fderiv ℝ (kernel α) z),
    ← transport_integral_zero hg hpg hv hpv hd, ← integral_add hi' hi]
  apply integral_congr_ae
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hne : ∀ᵐ z : Point, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc),
    ae_restrict_of_ae hne] with z hz hn
  rw [fderiv_smul (hf.1.differentiable (by simp) z)
    ((smooth_at_cell hα h1 hz hn).differentiableAt (by simp))]
  change (-(fderiv ℝ f z (v z))) • fderiv ℝ (kernel α) z +
    (f z • fderiv ℝ (fderiv ℝ (kernel α)) z (v z) +
    fderiv ℝ f z (v z) • fderiv ℝ (kernel α) z) = _
  have aux (a : ℝ) (X Y : Matrix) : (-a) • X + (Y + a • X) = Y := by
    have e : (-a) • X = -(a • X) := _root_.neg_smul a X
    rw [e]
    abel
  exact aux _ _ _

/-- The exterior part of the period cell, in the Euclidean distance used
for `ou:Mdot`. -/
def exterior (r : ℝ) : Set Point := cell ∩ {z | r ≤ Kernel.radius z}

def moment (α r : ℝ) (f : Field) (v : Point → Point) : ℝ :=
  ∫ z in exterior r, Kernel.radius z ^ (-3-α) * ‖v z‖ * ‖f z‖

private theorem radius_continuous : Continuous Kernel.radius := by unfold Kernel.radius; fun_prop

theorem compact_exterior (r : ℝ) : IsCompact (exterior r) :=
  (isCompact_Icc : IsCompact cell).inter_right (isClosed_le continuous_const radius_continuous)

theorem moment_integrable (α : ℝ) (hr : 0 < r) (hf : Continuous f) (hv : Continuous v) :
    IntegrableOn (fun z ↦ Kernel.radius z ^ (-3-α) * ‖v z‖ * ‖f z‖) (exterior r) := by
  apply ContinuousOn.integrableOn_compact (compact_exterior r)
  intro z hz
  have hpos : 0 < Kernel.radius z := hr.trans_le hz.2
  exact (((radius_continuous.continuousAt.rpow_const (Or.inl hpos.ne')).mul
    hv.continuousAt.norm).mul hf.continuousAt.norm).continuousWithinAt

/-- The pointwise analytic estimate for the second derivative gives the
weighted integral in `ou:Mdot`. -/
theorem flux_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ {f : Field} {v : Point → Point},
      Continuous f → Continuous v → (∀ z ∈ cell, Kernel.radius z < r → f z = 0) →
      ‖flux α f v‖ ≤ C * moment α r f v := by
  obtain ⟨D,hD,hk⟩ := HeatAnalytic.kernel_bounds hα h1
  refine ⟨D^(2+1) * ((2:ℕ).factorial:ℝ), by positivity, fun {r} hr {f v} hf hv hp ↦ ?_⟩
  unfold flux moment
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (show MeasurableSet cell from measurableSet_Icc) (show exterior r ⊆ cell from inter_subset_left)
    (fun z hz ↦ ?_), ← integral_const_mul]
  · apply norm_integral_le_of_norm_le ((moment_integrable α hr hf hv).const_mul _)
    filter_upwards [ae_restrict_mem (compact_exterior r).measurableSet] with z hz
    have hn : z ≠ 0 := by
      intro he
      have hh : 0 < Kernel.radius z := hr.trans_le hz.2
      simp [he,Kernel.radius] at hh
    have hcell := hz.1
    rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hcell
    have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((hk z (by linarith [pi_pos]) 2).2 hn)
    rw [show (2:ℕ) = 1+1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      show -1-α-((1+1:ℕ):ℝ) = -3-α by push_cast; ring] at hb
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left
      (((fderiv ℝ (fderiv ℝ (kernel α)) z).le_opNorm (v z)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    ring
  · have hn : Kernel.radius z < r := lt_of_not_ge (fun h ↦ hz.2 ⟨hz.1,h⟩)
    rw [hp z hz.1 hn,zero_smul]

private theorem cell_continuous {F : ℝ → Point → Matrix}
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ cell)) :
    ContinuousOn (fun t ↦ ∫ z in cell, F t z) (Icc 0 T) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn hc
  refine continuousOn_of_dominated (bound := fun _ ↦ B) ?_ ?_
    (integrableOn_const Gradient.cell_compact.measure_lt_top.ne) ?_
  · intro t ht
    exact (ContinuousOn.uncurry_left t ht hc).aestronglyMeasurable Gradient.cell_compact.measurableSet
  · intro t ht
    filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with z hz
    exact hB (t,z) ⟨ht,hz⟩
  · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with z hz
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h ↦ ⟨h,hz⟩)

private theorem cell_deriv {F D : ℝ → Point → Matrix} (hT : 0 < T)
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ cell))
    (hd : ContinuousOn D.uncurry (Icc 0 T ×ˢ cell))
    (h : ∀ s ∈ Ioo 0 T, ∀ z ∈ cell, HasDerivAt (fun r ↦ F r z) (D s z) s)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ z in cell, F s z) (∫ z in cell, D t z) (Icc 0 T) t := by
  have hi (a : ℝ) (ha : a ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ∫ z in cell, F s z) (∫ z in cell, D a z) a := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn hd
    have hmem := Ioo_subset_Icc_self ha
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (bound := fun _ ↦ B) (Ioo_mem_nhds ha.1 ha.2) ?_
      ((ContinuousOn.uncurry_left a hmem hc).integrableOn_compact Gradient.cell_compact)
      ((ContinuousOn.uncurry_left a hmem hd).aestronglyMeasurable Gradient.cell_compact.measurableSet)
      ?_ (integrableOn_const Gradient.cell_compact.measure_lt_top.ne) ?_).2
    · filter_upwards [Icc_mem_nhds ha.1 ha.2] with s hs
      exact (ContinuousOn.uncurry_left s hs hc).aestronglyMeasurable Gradient.cell_compact.measurableSet
    · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with z hz
      exact fun s hs ↦ hB (s,z) ⟨Ioo_subset_Icc_self hs,hz⟩
    · filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with z hz
      exact fun s hs ↦ h s hs z hz
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hT.ne]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy ↦ (hi y hy).differentiableAt.differentiableWithinAt) (convex_Ioo ..) isOpen_Ioo ?_ ?_
  · rw [closure_Ioo hT.ne]
    exact fun y hy ↦ (cell_continuous hc y hy).mono Ioo_subset_Icc_self
  · have hC := (ContinuousLinearMap.toSpanSingletonLIE ℝ Matrix).continuous
    exact ((hC.tendsto (∫ z in cell, D t z)).comp
      ((cell_continuous hd t ht).mono Ioo_subset_Icc_self)).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (hi s hs).hasFDerivAt.fderiv.symm)

private theorem continuous_kproduct (hα : 0 < α) (h1 : α < 1)
    (hc : ContinuousOn P.uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (hr : 0 < r) (hp : ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ < r → P s z = 0) :
    ContinuousOn (fun p : ℝ × Point ↦ P p.1 p.2 • fderiv ℝ (kernel α) p.2)
        (Icc 0 T ×ˢ cell) := by
  intro p hx
  by_cases hn : p.2 = 0
  · have hm : ‖p.2‖ < r := by rwa [hn,norm_zero]
    refine (continuousWithinAt_const (b := (0:Matrix))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.norm.continuousAt).eventually (gt_mem_nhds hm))] with q hq h'
      rw [hp q.1 hq.1 q.2 h',zero_smul]
    · rw [hp p.1 hx.1 p.2 hm,zero_smul]
  have hd : ContinuousAt (fun y : ℝ × Point ↦ fderiv ℝ (kernel α) y.2) p :=
    (smooth_at_cell hα h1 hx.2 hn).continuousAt.comp continuous_snd.continuousAt
  exact (hc.mono (prod_mono_right (subset_univ _)) p hx).smul hd.continuousWithinAt

/-- A passive scalar transported by the velocity of an actual solution. -/
structure Passive (P : Path) (u : Velocity) (T : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ P.uncurry (Icc 0 T ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 T, Periodic (P t)
  transport : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s ↦ P s z)
    (-(fderiv ℝ (P t) z (u t z))) (Icc 0 T) t

theorem Passive.slice (h : Passive P u T) (ht : t ∈ Icc 0 T) : SmoothPeriodic (P t) :=
  ⟨h.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z ↦ ⟨ht,mem_univ z⟩),
    h.periodic t ht⟩

def central (α : ℝ) (P : Path) (t : ℝ) : Matrix :=
  fderiv ℝ (Synthesis.velocity α (P t)) 0

variable {θ : Path}

/-- The derivative formula holds up to both endpoints for each fixed
positive plateau radius. -/
theorem matrix_derivative (hα : 0 < α) (h1 : α < 1) (h : Solves α f T θ u)
    (hs : Passive P u T) (hr : 0 < r)
    (hp : ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ < r → P s z = 0) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (central α P) (flux α (P t) (u t)) (Icc 0 T) t := by
  let D := fun s z ↦ -(fderiv ℝ (P s) z (u s z))
  have hzero (s) (hs' : s ∈ Icc 0 T) : P s =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [ball_mem_nhds (0:Point) hr] with z hz
    exact hp s hs' z (mem_ball_zero_iff.mp hz)
  have hzero' (s) (hs' : s ∈ Icc 0 T) (z : Point) (hz : ‖z‖ < r) : D s z = 0 := by
    have hz' : P s =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with y hy
      exact hp s hs' y (mem_ball_zero_iff.mp hy)
    unfold D
    rw [hz'.fderiv_eq]
    simp
  have hc := continuous_kproduct hα h1 hs.smooth.continuousOn hr hp
  have hd := continuous_kproduct (P := D) hα h1
    (((Gradient.continuousOn_spatial _ hs.smooth).clm_apply h.velocitySmooth.continuousOn).neg)
    hr hzero'
  rw [← integration_by_parts hα h1 (hs.slice ht) (hzero t ht) (EnergyUnique.velocity_slice h ht)
    (h.velocityPeriodic t ht) (solution_divergence_free h ht)]
  refine (cell_deriv (F := fun s z ↦ P s z • fderiv ℝ (kernel α) z)
    (D := fun s z ↦ D s z • fderiv ℝ (kernel α) z) h.positive hc hd ?_ ht).congr_of_mem ?_ ht
  · intro s h' z _
    exact ((hs.transport s (Ioo_subset_Icc_self h') z).hasDerivAt
      (Icc_mem_nhds h'.1 h'.2)).smul_const (fderiv ℝ (kernel α) z)
  · intro s h'
    exact (TorusGradient.velocity_hasFDerivAt hα h1 (hs.slice h') (hzero s h')).fderiv

/-- A positive moving Euclidean exclusion radius has a fixed positive lower
bound on the closed time interval. Only the differentiated identity uses
this lower bound. The rate estimate keeps the radius at its actual time. -/
theorem positive_radius (hT : 0 < T) {R : Icc 0 T → ℝ}
    (hR : Continuous R) (hpos : ∀ s, 0 < R s)
    (hp : ∀ t : Icc 0 T, ∀ z ∈ cell, Kernel.radius z < R t → P t z = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 T, ∀ z, ‖z‖ < r → P s z = 0 := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Icc (0:ℝ) T)).Nonempty from ⟨⟨0,left_mem_Icc.mpr hT.le⟩,mem_univ _⟩) hR.continuousOn
  refine ⟨min π (R t/2), lt_min pi_pos (half_pos (hpos t)), fun s hs z hz ↦ ?_⟩
  have hcell : z ∈ cell := by
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hz.le.trans (min_le_left _ _)
  apply hp ⟨s,hs⟩ z hcell
  exact lt_of_lt_of_le (show Kernel.radius z < R t from by
    linarith [Kernel.radius_le z,lt_of_lt_of_le hz (min_le_right _ _)]) (ht (mem_univ _))

theorem moving_matrix_derivative (hα : 0 < α) (h1 : α < 1) (h : Solves α f T θ u)
    (hs : Passive P u T) {R : Icc 0 T → ℝ} (hR : Continuous R) (hpos : ∀ s, 0 < R s)
    (hp : ∀ t : Icc 0 T, ∀ z ∈ cell, Kernel.radius z < R t → P t z = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (central α P) (flux α (P t) (u t)) (Icc 0 T) t := by
  obtain ⟨r,hr,hp'⟩ := positive_radius h.positive hR hpos hp
  exact matrix_derivative hα h1 h hs hr hp' ht

/-- The same coefficient controls every passive input and every choice of
moving radius. After estimating the moment by annuli this yields the
Lipschitz bound for the true matrix on the entire time interval. -/
theorem matrix_rate (hα : 0 < α) (h1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {T : ℝ} {θ : Path} {u : Velocity} {P : Path},
      Solves α f T θ u → Passive P u T → ∀ {R : Icc 0 T → ℝ},
      Continuous R → (∀ s, 0 < R s) →
      (∀ t : Icc 0 T, ∀ z ∈ cell, Kernel.radius z < R t → P t z = 0) →
      (∀ t : Icc 0 T, HasDerivWithinAt (central α P) (flux α (P t) (u t)) (Icc 0 T) t ∧
        ‖flux α (P t) (u t)‖ ≤ C * moment α (R t) (P t) (u t)) ∧
      ∀ B : ℝ, (∀ t : Icc 0 T, moment α (R t) (P t) (u t) ≤ B) →
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          ‖central α P t - central α P s‖ ≤ C * B * ‖t-s‖ := by
  obtain ⟨C,hC,hF⟩ := flux_bound hα h1
  refine ⟨C,hC,?_⟩
  intro f T θ u P h hs R hR hpos hp
  have hd := fun t (ht : t ∈ Icc 0 T) ↦ moving_matrix_derivative hα h1 h hs hR hpos hp ht
  have hb (t : Icc 0 T) := hF (hpos t) (hs.slice t.property).1.continuous
    (EnergyUnique.velocity_slice h t.property).continuous (hp t)
  refine ⟨fun t ↦ ⟨hd t t.property,hb t⟩,fun B hB s hss t ht ↦ ?_⟩
  exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ flux α (P t) (u t)) hd (fun t h' ↦ (hb ⟨t,h'⟩).trans
      (mul_le_mul_of_nonneg_left (hB ⟨t,h'⟩) hC.le)) hss ht

end Gsqg.TorusRate
