module

public import Gsqg.Indefinite
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Fixed-frequency evolution on moving intervals

This is the Banach-space step of Lemma 4.8(ii) (`ev:cont`) used in Step 3 of
the proof of (S5). Fix one nonexceptional frequency. Take `E` to be the space
of graph functions with its spatial norm, `A` the linear graph operator, and
`N` the entire inhomogeneous term, including its frequency factor. The
constants here may depend on that frequency. No differentiability in time
of the inhomogeneous term is required.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Gsqg.EvolutionContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b s K B : ℝ} {A : ℝ → E →L[ℝ] E} {N u : ℝ → E} {x : E}

/-- Left extension of a solution by its own initial trace. -/
def extend (s : ℝ) (u : ℝ → E) (t : ℝ) := u (max s t)

/-- Cutting off the whole right side gives exactly the constant extension. -/
def rhs (s : ℝ) (A : ℝ → E →L[ℝ] E) (N u : ℝ → E) :=
  (Ioi s).indicator (fun t => A t (u t) + N t)

/-- The integral form on the actual interval of evolution. -/
structure Solution (s b : ℝ) (A : ℝ → E →L[ℝ] E) (N : ℝ → E) (x : E)
    (u : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc s b)
  eqn : ∀ t ∈ Icc s b, u t = x + ∫ r in s..t, A r (u r) + N r

/-- Bounds on the actual time interval. The source is only required to be
essentially bounded. Its values off the interval are immaterial. -/
structure Bounds (a b K B : ℝ) (A : ℝ → E →L[ℝ] E) (N : ℝ → E) : Prop where
  op_nonneg : 0 ≤ K
  src_nonneg : 0 ≤ B
  op_cont : ContinuousOn A (Icc a b)
  src_meas : AEStronglyMeasurable N (volume.restrict (Ioc a b))
  op_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ K
  src_bound : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖N t‖ ≤ B

theorem Solution.extend_cont (hu : Solution s b A N x u) (hs : s ∈ Icc a b) :
    ContinuousOn (extend s u) (Icc a b) :=
  hu.cont.comp ((continuous_const (y := s)).max continuous_id).continuousOn
    (fun _ ht => ⟨le_max_left _ _, max_le hs.2 ht.2⟩)

/-- Both directions of a moving initial point reduce to one common
integral identity. No claim about a time derivative at the join is used. -/
theorem Solution.extend_eqn (hu : Solution s b A N x u) (hs : s ∈ Icc a b)
    (t : ℝ) (ht : t ∈ Icc a b) :
    extend s u t = x + ∫ r in a..t, rhs s A N (extend s u) r := by
  rw [intervalIntegral.integral_of_le ht.1]
  unfold rhs
  rw [setIntegral_indicator measurableSet_Ioi]
  have he : Ioc a t ∩ Ioi s = Ioc s t := by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans_lt h.1, h.2⟩, h.1⟩⟩
  rw [he]
  rcases le_total s t with h | h
  · rw [extend, max_eq_right h, hu.eqn _ ⟨h, ht.2⟩, intervalIntegral.integral_of_le h]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [extend, max_eq_right hr.1.le]
  · rw [extend, max_eq_left h, hu.eqn _ ⟨le_rfl, hs.2⟩, Ioc_eq_empty_of_le h]
    simp

theorem Bounds.rhs_bound (h : Bounds s b K B A N) (a : ℝ) (u : ℝ → E) :
    ∀ᵐ t : ℝ, t ∈ Ioc a b → ‖rhs s A N u t‖ ≤ K * ‖u t‖ + B := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h.src_bound] with t hN
  intro ht
  by_cases hst : s < t
  · rw [rhs, indicator_of_mem (show t ∈ Ioi s from hst)]
    exact (norm_add_le _ _).trans (add_le_add
      ((A t).le_of_opNorm_le (h.op_bound t ⟨hst.le,ht.2⟩) _) (hN ⟨hst,ht.2⟩))
  · rw [rhs, indicator_of_notMem (show t ∉ Ioi s from hst), norm_zero]
    exact add_nonneg (mul_nonneg h.op_nonneg (norm_nonneg _)) h.src_nonneg

theorem Bounds.rhs_meas (h : Bounds s b K B A N) (hs : s ∈ Icc a b)
    (hu : ContinuousOn u (Icc a b)) :
    AEStronglyMeasurable (rhs s A N u) (volume.restrict (Ioc a b)) := by
  have hc := (h.op_cont.clm_apply
    (hu.mono (Icc_subset_Icc hs.1 le_rfl))).mono Ioc_subset_Icc_self
  rw [rhs, aestronglyMeasurable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, sup_of_le_right hs.1]
  exact (hc.aestronglyMeasurable measurableSet_Ioc).add h.src_meas

theorem Bounds.rhs_integrable (h : Bounds s b K B A N) (hs : s ∈ Icc a b)
    (hu : ContinuousOn u (Icc a b)) : IntegrableOn (rhs s A N u) (Ioc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine Integrable.mono' (integrableOn_const (C := K * C + B) (s := Ioc a b)
    (μ := volume) (by simp [Real.volume_Ioc])) (h.rhs_meas hs hu) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h.rhs_bound a u] with t hb
  intro ht
  exact (hb ht).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) h.op_nonneg) _)

/-- Grönwall in the scalar integral form. Only the continuous difference
of the two solutions is differentiated after taking its primitive. -/
theorem integral_gronwall {f : ℝ → ℝ} {D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ContinuousOn f (Icc a b)) (hn : ∀ r ∈ Icc a b, 0 ≤ f r)
    (hi : ∀ r ∈ Icc a b, f r ≤ D + ∫ t in a..r, K * f t)
    (r : ℝ) (hr : r ∈ Icc a b) :
    f r ≤ D * Real.exp (K * (b - a)) := by
  have hab := hr.1.trans hr.2
  let g t := K * f (max a (min t b))
  have cg : Continuous g :=
    continuous_const.mul (hc.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      (fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩))
  have ge : ∀ t ∈ Icc a b, g t = K * f t := fun t ht => by
    simp only [g, min_eq_left ht.2, max_eq_right ht.1]
  let F y := D + ∫ t in a..y, g t
  have hF (y : ℝ) : HasDerivAt F (g y) y :=
    (intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a y)
      cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt).const_add D
  have hfF (y : ℝ) (hy : y ∈ Icc a b) : f y ≤ F y := by
    have he : (∫ t in a..y, K * f t) = ∫ t in a..y, g t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hy.1]
      exact fun t ht => (ge t ⟨ht.1, ht.2.trans hy.2⟩).symm
    exact (hi y hy).trans_eq (congrArg (D + ·) he)
  have deriv_bound : ∀ y ∈ Ico a b, ‖g y‖ ≤ K * ‖F y‖ + 0 := by
    intro y hy
    have hy' := Ico_subset_Icc_self hy
    rw [ge y hy', Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hn y hy')), add_zero]
    exact mul_le_mul_of_nonneg_left ((hfF _ hy').trans (le_abs_self _)) hK
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := F) (f' := g) (δ := D)
    (continuous_iff_continuousAt.mpr (fun y => (hF y).continuousAt)).continuousOn
    (fun y _ => (hF y).hasDerivWithinAt) (by simp [F, abs_of_nonneg hD])
    deriv_bound r hr
  rw [gronwallBound_ε0] at hg
  refine (hfF _ hr).trans ((le_abs_self _).trans (hg.trans ?_))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 a) hK)) hD

private theorem restrict_interval {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {t : ℝ} (hi : IntegrableOn f (Ioc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume a t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    (hi.mono_set (Ioc_subset_Ioc le_rfl ht.2))

/-- The modulus bound for an integral equation, with an integrable error.
Applied to the difference equation it only needs the time integral of the
coefficient and source discrepancy along the limiting path. -/
theorem norm_from_integral {f : ℝ → E} {R : ℝ → ℝ}
    (hK : 0 ≤ K) (hu : ContinuousOn u (Icc a b))
    (he : ∀ t ∈ Icc a b, u t = x + ∫ r in a..t, f r)
    (hi : IntegrableOn R (Ioc a b)) (hR : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hf : ∀ᵐ t : ℝ, t ∈ Ioc a b → ‖f t‖ ≤ K * ‖u t‖ + R t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ (‖x‖ + ∫ r in a..b, R r) * Real.exp (K * (b - a)) := by
  have hab := ht.1.trans ht.2
  refine integral_gronwall hK
    (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab hR))
    hu.norm (fun _ _ => norm_nonneg _) ?_ t ht
  intro y hy
  have hfi : IntervalIntegrable (fun r => K * ‖u r‖) volume a y :=
    ContinuousOn.intervalIntegrable_of_Icc hy.1
      ((continuousOn_const.mul hu.norm).mono (Icc_subset_Icc le_rfl hy.2))
  have hri := restrict_interval hi hy
  have hr' : (∫ r in a..y, R r) ≤ ∫ r in a..b, R r := by
    apply intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hR z (Ioc_subset_Icc_self hz)
  have hbnd : ‖∫ r in a..y, f r‖ ≤ ∫ r in a..y, K * ‖u r‖ + R r := by
    apply intervalIntegral.norm_integral_le_of_norm_le hy.1 _ (hfi.add hri)
    filter_upwards [hf] with r hr
    exact fun h => hr ⟨h.1, h.2.trans hy.2⟩
  rw [intervalIntegral.integral_add hfi hri] at hbnd
  calc
    ‖u y‖ = ‖x + ∫ r in a..y, f r‖ := congrArg _ (he _ hy)
    _ ≤ ‖x‖ + ‖∫ r in a..y, f r‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ((∫ r in a..y, K * ‖u r‖) + ∫ r in a..b, R r) :=
      add_le_add le_rfl (hbnd.trans (add_le_add le_rfl hr'))
    _ = _ := by rw [add_comm (∫ r in a..y, K * ‖u r‖), add_assoc]

/-- A frequency-dependent uniform bound obtained from coefficients, initial
values and the bounded forcing alone. -/
theorem Solution.norm_le (hu : Solution s b A N x u) (h : Bounds s b K B A N)
    (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖extend s u t‖ ≤ (‖x‖ + (b - a) * B) * Real.exp (K * (b - a)) := by
  have H := norm_from_integral (R := fun _ => B) h.op_nonneg (hu.extend_cont hs)
    (hu.extend_eqn hs) (integrableOn_const (by simp [Real.volume_Ioc]))
    (fun _ _ => h.src_nonneg) (h.rhs_bound a _) t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using H

/-- Uniform Lipschitz estimate for each fixed frequency. This also holds
on the full constant extension, including times straddling either endpoint. -/
theorem Solution.lipschitz (hu : Solution s b A N x u) (h : Bounds s b K B A N)
    (hs : s ∈ Icc a b) {C : ℝ} (hx : ‖x‖ ≤ C)
    (t : ℝ) (ht : t ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc a b) :
    ‖extend s u t - extend s u v‖ ≤
      (K * ((C + (b - a) * B) * Real.exp (K * (b - a))) + B) * |t - v| := by
  have hi := h.rhs_integrable hs (hu.extend_cont hs)
  rw [hu.extend_eqn hs _ ht, hu.extend_eqn hs _ hv, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (restrict_interval hi ht)
      (restrict_interval hi hv)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [h.rhs_bound a (extend s u)] with r hb
  intro hr
  have hr₀ : r ∈ Ioc a b :=
    ⟨(le_min hv.1 ht.1).trans_lt hr.1, hr.2.trans (max_le hv.2 ht.2)⟩
  have hr' := Ioc_subset_Icc_self hr₀
  refine (hb hr₀).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hu.norm_le h hs _ hr').trans ?_) h.op_nonneg) le_rfl)
  exact mul_le_mul_of_nonneg_right (add_le_add hx le_rfl) (Real.exp_pos _).le

variable {s' : ℝ} {A' : ℝ → E →L[ℝ] E} {N' v : ℝ → E} {y : E}

/-- Discrepancy when two vector fields are applied at the same time to
the same path. The equation for the path need not be solved twice. -/
def residual (s' s : ℝ) (A' A : ℝ → E →L[ℝ] E) (N' N v : ℝ → E) (r : ℝ) : ℝ :=
  ‖rhs s' A' N' v r - rhs s A N v r‖

theorem Bounds.rhs_sub_le (h' : Bounds s' b K B A' N') (s : ℝ)
    (A : ℝ → E →L[ℝ] E) (N u v : ℝ → E) (r : ℝ) (hr : r ≤ b) :
    ‖rhs s' A' N' u r - rhs s A N v r‖ ≤
      K * ‖u r - v r‖ + residual s' s A' A N' N v r := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rhs s' A' N' v r) _).trans
    (add_le_add ?_ le_rfl)
  by_cases hsr : s' < r
  · simp only [rhs, indicator_of_mem (show r ∈ Ioi s' from hsr),
      add_sub_add_right_eq_sub, ← map_sub]
    exact (A' r).le_of_opNorm_le (h'.op_bound r ⟨hsr.le, hr⟩) _
  · simp only [rhs, indicator_of_notMem (show r ∉ Ioi s' from hsr), sub_self, norm_zero]
    exact mul_nonneg h'.op_nonneg (norm_nonneg _)

/-- Comparison on the entire common horizon, for arbitrary relative order
of the two initial times. -/
theorem Solution.compare (hu : Solution s' b A' N' x u) (hv : Solution s b A N y v)
    (h' : Bounds s' b K B A' N') (h : Bounds s b K B A N)
    (hs' : s' ∈ Icc a b) (hs : s ∈ Icc a b)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖extend s' u t - extend s v t‖ ≤
      (‖x - y‖ + ∫ r in a..b, residual s' s A' A N' N (extend s v) r) *
        Real.exp (K * (b - a)) := by
  have cu := hu.extend_cont hs'
  have cv := hv.extend_cont hs
  have hi := h'.rhs_integrable hs' cu
  have hj := h.rhs_integrable hs cv
  refine norm_from_integral (u := fun t => extend s' u t - extend s v t)
    (f := fun t => rhs s' A' N' (extend s' u) t - rhs s A N (extend s v) t)
    h'.op_nonneg (cu.fun_sub cv) ?_
    (((h'.rhs_integrable hs' cv).sub hj).norm) (fun _ _ => norm_nonneg _)
    (Eventually.of_forall (fun r hr => h'.rhs_sub_le s A N _ _ r hr.2)) t ht
  intro r hr
  rw [hu.extend_eqn hs' r hr, hv.extend_eqn hs r hr,
    intervalIntegral.integral_sub (restrict_interval hi hr) (restrict_interval hj hr)]
  exact add_sub_add_comm _ _ _ _

variable {sn : ℕ → ℝ} {An : ℕ → ℝ → E →L[ℝ] E} {Nn un : ℕ → ℝ → E} {xn : ℕ → E}

/-- Left endpoints do not have to move monotonically, and no source convergence
is needed on the intervals lost by moving the endpoint. -/
theorem rhs_tendsto (hsn : Tendsto sn atTop (𝓝 s))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r)))
    (a : ℝ) (v : ℝ → E) :
    ∀ᵐ r ∂volume.restrict (Ioc a b),
      Tendsto (fun n => rhs (sn n) (An n) (Nn n) v r) atTop (𝓝 (rhs s A N v r)) := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [volume.ae_ne s, (ae_restrict_iff' measurableSet_Ioc).mp hN] with r hrs hn
  intro hr
  rcases lt_or_gt_of_ne hrs with h | h
  · rw [rhs, indicator_of_notMem (show r ∉ Ioi s from not_lt_of_ge h.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsn.eventually (lt_mem_nhds h)] with n hn'
    exact (indicator_of_notMem (show r ∉ Ioi (sn n) from not_lt_of_ge (le_of_lt hn')) _).symm
  · have hsr : r ∈ Ioc s b := ⟨h, hr.2⟩
    rw [rhs, indicator_of_mem (show r ∈ Ioi s from h)]
    have ha : Tendsto (fun n => (An n r) (v r)) atTop (𝓝 (A r (v r))) :=
      ((ContinuousLinearMap.apply ℝ E (v r)).continuous.tendsto _).comp (hA r hsr)
    refine (ha.add (hn hsr)).congr' ?_
    filter_upwards [hsn.eventually (gt_mem_nhds h)] with n hn'
    simp only [rhs, indicator_of_mem (show r ∈ Ioi (sn n) from hn')]

/-- The integrated discrepancy tends to zero by a single domination,
including the short interval between different initial times. -/
theorem residual_tendsto (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r)))
    (hv : ContinuousOn v (Icc a b)) :
    Tendsto (fun n => ∫ r in a..b, residual (sn n) s (An n) A (Nn n) N v r)
      atTop (𝓝 0) := by
  let R n := residual (sn n) s (An n) A (Nn n) N v
  let C r := K * ‖v r‖ + B
  have hc : ContinuousOn C (Icc a b) :=
    (continuousOn_const.mul hv.norm).add continuousOn_const
  have hci : IntegrableOn (fun r => C r + C r) (Ioc a b) :=
    (hc.add hc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmeas (n : ℕ) : AEStronglyMeasurable (R n) (volume.restrict (Ioc a b)) :=
    (((hn n).rhs_meas (hm n) hv).sub (h.rhs_meas hs hv)).norm
  have hbound (n : ℕ) : ∀ᵐ r ∂volume.restrict (Ioc a b), ‖R n r‖ ≤ C r + C r := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(hn n).rhs_bound a v, h.rhs_bound a v] with r h₁ h₂
    intro hr
    simp only [R, residual, norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ hr) (h₂ hr))
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc a b), Tendsto (fun n => R n r) atTop (𝓝 0) := by
    filter_upwards [rhs_tendsto hsn hA hN a v] with r hr
    simpa only [R, residual, sub_self, norm_zero] using (hr.sub_const (rhs s A N v r)).norm
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    _ hmeas hci hbound hlim
  simpa only [intervalIntegral.integral_of_le (hs.1.trans hs.2), integral_zero, R] using ht

/-- A single time-Lipschitz constant for the entire sequence and its
limit, with no pointwise interpretation of the time derivatives. -/
theorem uniform_lipschitz
    (hun : ∀ n, Solution (sn n) b (An n) (Nn n) (xn n) (un n))
    (hu : Solution s b A N x u)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hx : Tendsto xn atTop (𝓝 x)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ r ∈ Icc a b,
      (∀ n, ‖extend (sn n) (un n) t - extend (sn n) (un n) r‖ ≤ L * |t - r|) ∧
      ‖extend s u t - extend s u r‖ ≤ L * |t - r| := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto xn hx).exists_norm_le
  let D := max C ‖x‖
  refine ⟨K * ((D + (b - a) * B) * Real.exp (K * (b - a))) + B, ?_, ?_⟩
  · have hD : 0 ≤ D := (norm_nonneg x).trans (le_max_right _ _)
    exact add_nonneg (mul_nonneg h.op_nonneg (mul_nonneg
      (add_nonneg hD (mul_nonneg (sub_nonneg.mpr (hs.1.trans hs.2)) h.src_nonneg))
      (Real.exp_pos _).le)) h.src_nonneg
  · intro t ht r hr
    exact ⟨fun n => (hun n).lipschitz (hn n) (hm n)
      ((hC _ (mem_range_self n)).trans (le_max_left _ _)) t ht r hr,
      hu.lipschitz h hs (le_max_right _ _) t ht r hr⟩

/-- Forward continuous dependence in Lemma 4.8(ii). At one frequency,
convergence of the selected initial graphs, pointwise operator convergence
and a.e. convergence of the forcing on the limiting interval suffice for
uniform convergence on the full time interval of the constant extensions. -/
theorem uniform_convergence
    (hun : ∀ n, Solution (sn n) b (An n) (Nn n) (xn n) (un n))
    (hu : Solution s b A N x u)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    TendstoUniformlyOn (fun n => extend (sn n) (un n)) (extend s u) atTop (Icc a b) := by
  have hR := residual_tendsto hn h hm hs hsn hA hN (hu.extend_cont hs)
  have hlim := ((hx.sub_const x).norm.add hR).mul_const (Real.exp (K * (b - a)))
  simp only [sub_self, norm_zero, add_zero, zero_mul] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n he
  intro r hr
  rw [dist_comm, dist_eq_norm]
  exact ((hun n).compare hu (hn n) h (hm n) hs r hr).trans_lt he

/-- Integral equation with fixed terminal time, as for the auxiliary
vector in the nontrivial branch of Definition 4.3. -/
structure TerminalSolution (s b : ℝ) (A : ℝ → E →L[ℝ] E) (N : ℝ → E) (x : E)
    (u : ℝ → E) : Prop where
  cont : ContinuousOn u (Icc s b)
  eqn : ∀ t ∈ Icc s b, u t = x - ∫ r in t..b, A r (u r) + N r

theorem TerminalSolution.extend_cont (hu : TerminalSolution s b A N x u)
    (hs : s ∈ Icc a b) : ContinuousOn (extend s u) (Icc a b) :=
  hu.cont.comp ((continuous_const (y := s)).max continuous_id).continuousOn
    (fun _ ht => ⟨le_max_left _ _, max_le hs.2 ht.2⟩)

theorem TerminalSolution.extend_eqn (hu : TerminalSolution s b A N x u)
    (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
    extend s u t = x - ∫ r in t..b, rhs s A N (extend s u) r := by
  have hm : max s t ∈ Icc s b := ⟨le_max_left _ _, max_le hs.2 ht.2⟩
  rw [extend, hu.eqn _ hm, intervalIntegral.integral_of_le ht.2,
    intervalIntegral.integral_of_le hm.2, rhs, setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, sup_comm t s]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [extend, max_eq_right ((le_max_left s t).trans hr.1.le)]

/-- Backward counterpart of the Grönwall estimate via reflection in time. -/
theorem norm_from_terminal {f : ℝ → E} {R : ℝ → ℝ}
    (hK : 0 ≤ K) (hu : ContinuousOn u (Icc a b))
    (he : ∀ t ∈ Icc a b, u t = x - ∫ r in t..b, f r)
    (hi : IntegrableOn R (Ioc a b)) (hR : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hf : ∀ t ∈ Icc a b, ‖f t‖ ≤ K * ‖u t‖ + R t)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ (‖x‖ + ∫ r in a..b, R r) * Real.exp (K * (b - a)) := by
  have hab := ht.1.trans ht.2
  have hfwd : ∀ z ∈ Icc (-b) (-a), -z ∈ Icc a b :=
    fun _ hz => ⟨le_neg.mpr hz.2, neg_le.mpr hz.1⟩
  have hcu : ContinuousOn (fun z => -u (-z)) (Icc (-b) (-a)) :=
    (hu.comp continuousOn_id.neg hfwd).neg
  have hrev : ∀ z ∈ Icc (-b) (-a), -u (-z) = -x + ∫ r in (-b)..z, f (-r) := by
    intro z hz
    rw [he _ (hfwd z hz), intervalIntegral.integral_comp_neg, neg_neg,
      neg_sub, sub_eq_neg_add]
  have hri : IntegrableOn (fun r => R (-r)) (Ioc (-b) (-a)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_neg hab)).mp
      ((IntervalIntegrable.iff_comp_neg).mp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)).symm
  have hf' : ∀ᵐ r : ℝ, r ∈ Ioc (-b) (-a) → ‖f (-r)‖ ≤ K * ‖-u (-r)‖ + R (-r) :=
    Eventually.of_forall fun r hr => by
      rw [norm_neg]
      exact hf _ (hfwd r (Ioc_subset_Icc_self hr))
  have hh := norm_from_integral (x := -x) (f := fun r => f (-r)) hK hcu hrev
    hri (fun z hz => hR _ (hfwd z hz)) hf' (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  simpa only [intervalIntegral.integral_comp_neg, neg_neg, norm_neg, neg_sub_neg] using hh

private theorem restrict_tail {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {t : ℝ} (hi : IntegrableOn f (Ioc a b)) (ht : t ∈ Icc a b) :
    IntervalIntegrable f volume t b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
    (hi.mono_set (Ioc_subset_Ioc ht.1 le_rfl))

theorem TerminalSolution.compare (hu : TerminalSolution s' b A' N' x u)
    (hv : TerminalSolution s b A N y v)
    (h' : Bounds s' b K B A' N') (h : Bounds s b K B A N)
    (hs' : s' ∈ Icc a b) (hs : s ∈ Icc a b)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖extend s' u t - extend s v t‖ ≤
      (‖x - y‖ + ∫ r in a..b, residual s' s A' A N' N (extend s v) r) *
        Real.exp (K * (b - a)) := by
  have cu := hu.extend_cont hs'
  have cv := hv.extend_cont hs
  have hi := h'.rhs_integrable hs' cu
  have hj := h.rhs_integrable hs cv
  refine norm_from_terminal (u := fun t => extend s' u t - extend s v t)
    (f := fun t => rhs s' A' N' (extend s' u) t - rhs s A N (extend s v) t)
    h'.op_nonneg (cu.fun_sub cv) ?_
    (((h'.rhs_integrable hs' cv).sub hj).norm) (fun _ _ => norm_nonneg _)
    (fun r hr => h'.rhs_sub_le s A N _ _ r hr.2) t ht
  intro r hr
  rw [hu.extend_eqn hs' r hr, hv.extend_eqn hs r hr,
    intervalIntegral.integral_sub (restrict_tail hi hr) (restrict_tail hj hr)]
  exact sub_sub_sub_comm _ _ _ _

/-- Uniform convergence of the auxiliary terminal-value solutions. -/
theorem terminal_uniform_convergence
    (hun : ∀ n, TerminalSolution (sn n) b (An n) (Nn n) (xn n) (un n))
    (hu : TerminalSolution s b A N x u)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    TendstoUniformlyOn (fun n => extend (sn n) (un n)) (extend s u) atTop (Icc a b) := by
  have hR := residual_tendsto hn h hm hs hsn hA hN (hu.extend_cont hs)
  have hlim := ((hx.sub_const x).norm.add hR).mul_const (Real.exp (K * (b - a)))
  simp only [sub_self, norm_zero, add_zero, zero_mul] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n he
  intro r hr
  rw [dist_comm, dist_eq_norm]
  exact ((hun n).compare hu (hn n) h (hm n) hs r hr).trans_lt he

/-- A nonzero terminal vector of the homogeneous equation cannot be zero
at the moving initial point. -/
theorem TerminalSolution.initial_ne_zero
    (hu : TerminalSolution s b A (fun _ => 0) x u)
    (h : Bounds s b K 0 A (fun _ => 0)) (hsb : s ≤ b) (hx : x ≠ 0) :
    u s ≠ 0 := by
  intro hu0
  have hi : ContinuousOn (fun r => A r (u r) + 0) (Icc s b) :=
    (h.op_cont.clm_apply hu.cont).add continuousOn_const
  have hsol : Solution s b A (fun _ => 0) (u s) u := by
    refine ⟨hu.cont, ?_⟩
    intro t ht
    have hi₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.1
      (hi.mono (Icc_subset_Icc le_rfl ht.2))
    have hi₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht.2
      (hi.mono (Icc_subset_Icc ht.1 le_rfl))
    rw [hu.eqn _ ht, hu.eqn _ ⟨le_rfl, hsb⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    abel
  have hn := hsol.norm_le h (show s ∈ Icc s b from ⟨le_rfl, hsb⟩) b ⟨hsb, le_rfl⟩
  simp only [extend, max_eq_right hsb, hu.eqn _ ⟨hsb, le_rfl⟩, intervalIntegral.integral_same,
    sub_zero, hu0, norm_zero, mul_zero, add_zero, zero_mul] at hn
  exact hx (norm_le_zero_iff.mp hn)

omit [NormedSpace ℝ E] in
/-- The moving left trace is evaluation at the common initial time after
constant extension. -/
theorem initial_tendsto (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hc : TendstoUniformlyOn (fun n => extend (sn n) (un n))
      (extend s u) atTop (Icc a b)) :
    Tendsto (fun n => un n (sn n)) atTop (𝓝 (u s)) := by
  simpa only [extend, max_eq_left hs.1, fun n => max_eq_left (hm n).1] using
    hc.tendsto_at (left_mem_Icc.mpr (hs.1.trans hs.2))

/-- The scalar integral in the selected initial vector of Definition 4.3.
The form on graph functions is real-bilinear since its first argument is
conjugate linear. The forcing `N` includes the factor `i λ k`. -/
theorem pairing_integral_tendsto (P : E →L[ℝ] E →L[ℝ] ℂ)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r)))
    (hcn : ∀ n, ContinuousOn (un n) (Icc (sn n) b)) (hu : ContinuousOn u (Icc s b))
    (hc : TendstoUniformlyOn (fun n => extend (sn n) (un n))
      (extend s u) atTop (Icc a b)) :
    Tendsto (fun n => ∫ r in sn n..b, P (un n r) (Nn n r)) atTop
      (𝓝 (∫ r in s..b, P (u r) (N r))) := by
  let J (z : ℝ) (w F : ℝ → E) := (Ioi z).indicator (fun r => P (w r) (F r))
  have eqJ (z : ℝ) (hz : z ∈ Icc a b) (w F : ℝ → E) :
      (∫ r in z..b, P (w r) (F r)) = ∫ r in Ioc a b, J z w F r := by
    rw [intervalIntegral.integral_of_le hz.2]
    unfold J
    rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, sup_of_le_right hz.1]
  simp_rw [fun n => eqJ _ (hm n) (un n) (Nn n), eqJ _ hs u N]
  have hmeas (n : ℕ) : AEStronglyMeasurable (J (sn n) (un n) (Nn n))
      (volume.restrict (Ioc a b)) := by
    unfold J
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      sup_of_le_right (hm n).1]
    exact P.aestronglyMeasurable_comp₂
      (((hcn n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hn n).src_meas
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hC0 := (norm_nonneg _).trans (hC s ⟨le_rfl, hs.2⟩)
  let D := ‖P‖ * (C + 1) * B
  have hb : ∀ᶠ n in atTop, ∀ᵐ r ∂volume.restrict (Ioc a b),
      ‖J (sn n) (un n) (Nn n) r‖ ≤ D := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc 1 one_pos] with n he
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hn n).src_bound] with r hf
    intro hr
    by_cases hnr : sn n < r
    · have he' := he r (Ioc_subset_Icc_self hr)
      rw [dist_comm, dist_eq_norm, extend, extend, max_eq_right hnr.le] at he'
      have hy : ‖un n r‖ ≤ C + 1 := by
        rw [add_comm]
        exact (norm_le_norm_sub_add _ (u (max s r))).trans
          (add_le_add he'.le (hC _ ⟨le_max_left _ _, max_le hs.2 hr.2⟩))
      unfold J D
      rw [indicator_of_mem (show r ∈ Ioi (sn n) from hnr)]
      exact (P.le_opNorm₂ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hy (norm_nonneg P)) (hf ⟨hnr, hr.2⟩)
        (norm_nonneg _) (mul_nonneg (norm_nonneg P) (by positivity)))
    · unfold J D
      rw [indicator_of_notMem (show r ∉ Ioi (sn n) from hnr), norm_zero]
      exact mul_nonneg (by positivity) (hn n).src_nonneg
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (Eventually.of_forall hmeas) hb
    (integrableOn_const (by simp [Real.volume_Ioc])) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [volume.ae_ne s, (ae_restrict_iff' measurableSet_Ioc).mp hN] with r hrs hn'
  intro hr
  rcases lt_or_gt_of_ne hrs with h | h
  · simp only [J, indicator_of_notMem (show r ∉ Ioi s from not_lt_of_ge h.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsn.eventually (lt_mem_nhds h)] with n he
    simp only [indicator_of_notMem (show r ∉ Ioi (sn n) from not_lt_of_ge (le_of_lt he))]
  · have hy := hc.tendsto_at (Ioc_subset_Icc_self hr)
    have hy' : Tendsto (fun n => un n r) atTop (𝓝 (u r)) := by
      rw [extend, max_eq_right h.le] at hy
      refine hy.congr' ?_
      filter_upwards [hsn.eventually (gt_mem_nhds h)] with n he
      simp only [extend, max_eq_right (le_of_lt he)]
    have hl : Tendsto (fun n => P (un n r) (Nn n r)) atTop (𝓝 (P (u r) (N r))) :=
      (P.continuous₂.tendsto _).comp (hy'.prodMk_nhds (hn' ⟨h, hr.2⟩))
    simp only [J, indicator_of_mem (show r ∈ Ioi s from h)]
    refine hl.congr' ?_
    filter_upwards [hsn.eventually (gt_mem_nhds h)] with n he
    simp only [indicator_of_mem (show r ∈ Ioi (sn n) from he)]

/-- Restrict coefficients to the terminal time of the auxiliary equation. -/
theorem Bounds.until {τ : ℝ} (h : Bounds s b K B A N) (ht : τ ≤ b) :
    Bounds s τ K B A N where
  op_nonneg := h.op_nonneg
  src_nonneg := h.src_nonneg
  op_cont := h.op_cont.mono (Icc_subset_Icc le_rfl ht)
  src_meas := h.src_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl)
  op_bound := fun t hr => h.op_bound t ⟨hr.1, hr.2.trans ht⟩
  src_bound := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) h.src_bound

theorem Bounds.homogeneous (h : Bounds s b K B A N) :
    Bounds s b K 0 A (fun _ => 0) where
  op_nonneg := h.op_nonneg
  src_nonneg := le_rfl
  op_cont := h.op_cont
  src_meas := aestronglyMeasurable_const
  op_bound := h.op_bound
  src_bound := Eventually.of_forall (fun _ => (norm_zero).le)

/-- The two conclusions of Lemma 4.8(ii) for a fixed frequency. -/
structure StableFamily (a b : ℝ) (f : ℕ → ℝ → E) (v : ℝ → E) : Prop where
  uniform : TendstoUniformlyOn f v atTop (Icc a b)
  time_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ r ∈ Icc a b,
    (∀ n, ‖f n t - f n r‖ ≤ L * |t - r|) ∧ ‖v t - v r‖ ≤ L * |t - r|

/-- The zero-initial-value branch of Definition 4.3. -/
theorem zero_branch_stable
    (hun : ∀ n, Solution (sn n) b (An n) (Nn n) 0 (un n))
    (hu : Solution s b A N 0 u)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    StableFamily a b (fun n => extend (sn n) (un n)) (extend s u) :=
  ⟨uniform_convergence hun hu hn h hm hs hsn tendsto_const_nhds hA hN,
    uniform_lipschitz hun hu hn h hm hs tendsto_const_nhds⟩

section Selection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [Module ℂ E] [ContinuousSMul ℂ E]

/-- Graph version of Definition 4.3 on the nonzero-initial-value branch.
Here `ι` is the embedding into the energy space, `J` the graph map of
the swap (multiplication by `j`), `P` the indefinite pairing pulled back
along `ι`, and `Y` the graph of the auxiliary homogeneous solution. -/
def selectedInitial (ι : E →L[ℝ] H) (J : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℂ)
    (s τ : ℝ) (Y N : ℝ → E) : E :=
  (-(∫ r in s..τ, P (Y r) (N r))) • ((‖ι (Y s)‖ ^ 2)⁻¹ • J (Y s))

/-- From convergent nonzero terminal data to convergence of the initial
data for the selected equation. There is no convergence hypothesis on
the moving initial values of the homogeneous solutions. -/
theorem selectedInitial_tendsto (ι : E →L[ℝ] H) (hι : Function.Injective ι)
    (J : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℂ)
    {τ : ℝ} (ht : τ ≤ b) {Y : ℝ → E} {Yn : ℕ → ℝ → E}
    (hYn : ∀ n, TerminalSolution (sn n) τ (An n) (fun _ => 0) (xn n) (Yn n))
    (hY : TerminalSolution s τ A (fun _ => 0) x Y)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0)
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    Tendsto (fun n => selectedInitial ι J P (sn n) τ (Yn n) (Nn n))
      atTop (𝓝 (selectedInitial ι J P s τ Y N)) := by
  have h₁ := (h.until ht).homogeneous
  have huc := terminal_uniform_convergence hYn hY
    (fun n => ((hn n).until ht).homogeneous) h₁ hm hs hsn hx
    (fun r hr => hA r ⟨hr.1, hr.2.trans ht⟩) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hp := pairing_integral_tendsto P (fun n => (hn n).until ht) hm hs hsn
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) hN)
    (fun n => (hYn n).cont) hY.cont huc
  have hy := initial_tendsto hm hs huc
  have hne : ι (Y s) ≠ 0 :=
    fun he => hY.initial_ne_zero h₁ hs.2 hx0 (hι (he.trans (map_zero ι).symm))
  have hden := (((ι.continuous.tendsto _).comp hy).norm.pow 2).inv₀
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  exact hp.neg.smul (hden.smul ((J.continuous.tendsto _).comp hy))

/-- The branch of Definition 4.3 with auxiliary terminal data. The terminal
time is fixed once the branch is fixed, but the left endpoints may vary.
This permits both terminal times `s_e` and `0` of the paper. -/
theorem selected_branch_stable (ι : E →L[ℝ] H) (hι : Function.Injective ι)
    (J : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℂ)
    {τ : ℝ} (ht : τ ≤ b) {Y : ℝ → E} {Yn : ℕ → ℝ → E}
    (hYn : ∀ n, TerminalSolution (sn n) τ (An n) (fun _ => 0) (xn n) (Yn n))
    (hY : TerminalSolution s τ A (fun _ => 0) x Y)
    (hun : ∀ n, Solution (sn n) b (An n) (Nn n)
      (selectedInitial ι J P (sn n) τ (Yn n) (Nn n)) (un n))
    (hu : Solution s b A N (selectedInitial ι J P s τ Y N) u)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0)
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    StableFamily a b (fun n => extend (sn n) (un n)) (extend s u) := by
  have hi := selectedInitial_tendsto ι hι J P ht hYn hY hn h hm hs hsn hx hx0 hA hN
  have hm' : ∀ n, sn n ∈ Icc a b := fun n => ⟨(hm n).1, (hm n).2.trans ht⟩
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht⟩
  exact ⟨uniform_convergence hun hu hn h hm' hs' hsn hi hA hN,
    uniform_lipschitz hun hu hn h hm' hs' hi⟩

end Selection

theorem Solution.scale_homogeneous (hu : Solution s b A (fun _ => 0) x u) (c : ℝ) :
    Solution s b A (fun _ => 0) (c • x) (fun t => c • u t) where
  cont := continuousOn_const.smul hu.cont
  eqn t ht := by
    rw [hu.eqn _ ht]
    simp only [add_zero, map_smul, smul_add, intervalIntegral.integral_smul]

/-- Normalization step for the wave in Proposition 4.6 and Lemma 4.8(ii).
The initial map `M` is the graph map of `iY^flat`, `d` is the real
terminal coefficient and `c` the prescribed coefficient. -/
theorem wave_stable (M : E →L[ℝ] E) (d : E →L[ℝ] ℝ) (c : ℝ)
    {τ : ℝ} (ht : τ ≤ b) {Y : ℝ → E} {Yn : ℕ → ℝ → E}
    (hYn : ∀ n, TerminalSolution (sn n) τ (An n) (fun _ => 0) (xn n) (Yn n))
    (hY : TerminalSolution s τ A (fun _ => 0) x Y)
    (hun : ∀ n, Solution (sn n) b (An n) (fun _ => 0) (M (Yn n (sn n))) (un n))
    (hu : Solution s b A (fun _ => 0) (M (Y s)) u)
    (hn : ∀ n, Bounds (sn n) b K 0 (An n) (fun _ => 0))
    (h : Bounds s b K 0 A (fun _ => 0)) (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hd : d (u b) ≠ 0) (hdn : ∀ n, d (un n b) ≠ 0) :
    StableFamily a b (fun n => extend (sn n) (fun t => (c / d (un n b)) • un n t))
      (extend s (fun t => (c / d (u b)) • u t)) ∧
      (∀ n, d ((c / d (un n b)) • un n b) = c) ∧ d ((c / d (u b)) • u b) = c := by
  have huc := terminal_uniform_convergence hYn hY
    (fun n => (hn n).until ht) (h.until ht) hm hs hsn hx
    (fun r hr => hA r ⟨hr.1, hr.2.trans ht⟩) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hi := (M.continuous.tendsto _).comp (initial_tendsto hm hs huc)
  have hm' : ∀ n, sn n ∈ Icc a b := fun n => ⟨(hm n).1, (hm n).2.trans ht⟩
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht⟩
  have hconv := uniform_convergence hun hu hn h hm' hs' hsn hi hA
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hb : Tendsto (fun n => un n b) atTop (𝓝 (u b)) := by
    simpa only [extend, max_eq_right hs'.2, fun n => max_eq_right (hm' n).2] using
      hconv.tendsto_at (right_mem_Icc.mpr (hs'.1.trans hs'.2))
  have hinit := ((tendsto_const_nhds (x := c)).div
    ((d.continuous.tendsto _).comp hb) hd).smul hi
  have hscaled := fun n => (hun n).scale_homogeneous (c / d (un n b))
  have hscaled' := hu.scale_homogeneous (c / d (u b))
  refine ⟨⟨uniform_convergence hscaled hscaled' hn h hm' hs' hsn hinit hA
    (Eventually.of_forall fun _ => tendsto_const_nhds),
    uniform_lipschitz hscaled hscaled' hn h hm' hs' hinit⟩, ?_, ?_⟩
  · intro n
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hdn n)]
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]


section Construction

theorem Bounds.src_integrable (h : Bounds s b K B A N) (hs : s ≤ b) :
    IntervalIntegrable N volume s b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  exact Integrable.mono' (integrableOn_const (C := B) (s := Ioc s b)
    (μ := volume) (by simp [Real.volume_Ioc])) h.src_meas h.src_bound

variable [CompleteSpace E]

/-- Produce a forward solution and prove its uniqueness on its own interval.
Values outside the interval have no role in this assertion. -/
theorem Bounds.exists_forward (h : Bounds s b K B A N) (hs : s ≤ b) (x : E) :
    ∃ u, Solution s b A N x u ∧ ∀ v, Solution s b A N x v → EqOn u v (Icc s b) := by
  obtain ⟨u, hu, hun⟩ := Indefinite.mild_exists_unique h.op_cont (h.src_integrable hs)
    (left_mem_Icc.mpr hs) x
  exact ⟨u, ⟨hu.1, hu.2⟩, fun v hv => hun v ⟨hv.cont, hv.eqn⟩⟩

/-- Produce a terminal-value solution and prove its uniqueness. -/
theorem Bounds.exists_backward (h : Bounds s b K B A N) (hs : s ≤ b) (x : E) :
    ∃ u, TerminalSolution s b A N x u ∧
      ∀ v, TerminalSolution s b A N x v → EqOn u v (Icc s b) := by
  obtain ⟨u, hu, hun⟩ := Indefinite.mild_exists_unique h.op_cont (h.src_integrable hs)
    (right_mem_Icc.mpr hs) x
  refine ⟨u, ⟨hu.1, ?_⟩, ?_⟩
  · intro t ht
    rw [hu.2 _ ht, intervalIntegral.integral_symm b t, sub_eq_add_neg, neg_neg]
  · intro v hv
    refine hun v ⟨hv.cont, ?_⟩
    intro t ht
    rw [hv.eqn _ ht, intervalIntegral.integral_symm b t, sub_eq_add_neg, neg_neg]

def Bounds.forward (h : Bounds s b K B A N) (hs : s ≤ b) (x : E) : ℝ → E :=
  Classical.choose (h.exists_forward hs x)

theorem Bounds.forward_solution (h : Bounds s b K B A N) (hs : s ≤ b) (x : E) :
    Solution s b A N x (h.forward hs x) :=
  (Classical.choose_spec (h.exists_forward hs x)).1

/-- Auxiliary homogeneous trajectory with terminal value `x` at `τ`. -/
def Bounds.auxiliary (h : Bounds s b K B A N) {τ : ℝ} (ht : τ ∈ Icc s b) (x : E) : ℝ → E :=
  Classical.choose ((h.until ht.2).homogeneous.exists_backward ht.1 x)

theorem Bounds.auxiliary_solution (h : Bounds s b K B A N)
    {τ : ℝ} (ht : τ ∈ Icc s b) (x : E) :
    TerminalSolution s τ A (fun _ => 0) x (h.auxiliary ht x) :=
  (Classical.choose_spec ((h.until ht.2).homogeneous.exists_backward ht.1 x)).1

/-- Stability with zero initial value, for the solutions constructed here. -/
theorem zero_stable
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a b) (hs : s ∈ Icc a b)
    (hsn : Tendsto sn atTop (𝓝 s))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    StableFamily a b (fun n => extend (sn n) ((hn n).forward (hm n).2 0))
      (extend s (h.forward hs.2 0)) :=
  zero_branch_stable (fun n => (hn n).forward_solution (hm n).2 0)
    (h.forward_solution hs.2 0) hn h hm hs hsn hA hN

/-- The unnormalized homogeneous wave of Proposition 4.6 at a fixed frequency. -/
def Bounds.rawWave (h : Bounds s b K 0 A (fun _ => 0)) (M : E →L[ℝ] E)
    {τ : ℝ} (ht : τ ∈ Icc s b) (x : E) : ℝ → E :=
  h.forward (ht.1.trans ht.2) (M (h.auxiliary ht x s))

/-- Construct the normalized wave and obtain both conclusions of Lemma
4.8(ii). Non-vanishing of the normalizing coefficient is the separate
estimate of Proposition 4.6. -/
theorem normalized_wave_stable (M : E →L[ℝ] E) (d : E →L[ℝ] ℝ) (c : ℝ)
    {τ : ℝ} (ht : τ ≤ b)
    (hn : ∀ n, Bounds (sn n) b K 0 (An n) (fun _ => 0))
    (h : Bounds s b K 0 A (fun _ => 0)) (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x))
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hd : d (h.rawWave M ⟨hs.2, ht⟩ x b) ≠ 0)
    (hdn : ∀ n, d ((hn n).rawWave M ⟨(hm n).2, ht⟩ (xn n) b) ≠ 0) :
    let Wn n := (hn n).rawWave M ⟨(hm n).2, ht⟩ (xn n)
    let W := h.rawWave M ⟨hs.2, ht⟩ x
    StableFamily a b (fun n => extend (sn n) (fun t => (c / d (Wn n b)) • Wn n t))
      (extend s (fun t => (c / d (W b)) • W t)) ∧
      (∀ n, d ((c / d (Wn n b)) • Wn n b) = c) ∧ d ((c / d (W b)) • W b) = c :=
  wave_stable M d c ht (fun n => (hn n).auxiliary_solution ⟨(hm n).2, ht⟩ (xn n))
    (h.auxiliary_solution ⟨hs.2, ht⟩ x)
    (fun n => (hn n).forward_solution ((hm n).2.trans ht) _)
    (h.forward_solution (hs.2.trans ht) _) hn h hm hs hsn hx hA hd hdn

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [Module ℂ E] [ContinuousSMul ℂ E]

/-- Construction on the branch using the terminal pairing. -/
def Bounds.selected (h : Bounds s b K B A N) (ι : E →L[ℝ] H) (J : E →L[ℝ] E)
    (P : E →L[ℝ] E →L[ℝ] ℂ) {τ : ℝ} (ht : τ ∈ Icc s b) (x : E) : ℝ → E :=
  h.forward (ht.1.trans ht.2) (selectedInitial ι J P s τ (h.auxiliary ht x) N)

/-- The fixed-branch conclusion with both trajectories constructed from
the data. Neither existence of a solution nor convergence of the initial
graph is assumed. -/
theorem selected_stable (ι : E →L[ℝ] H) (hι : Function.Injective ι)
    (J : E →L[ℝ] E) (P : E →L[ℝ] E →L[ℝ] ℂ)
    {τ : ℝ} (ht : τ ≤ b)
    (hn : ∀ n, Bounds (sn n) b K B (An n) (Nn n))
    (h : Bounds s b K B A N) (hm : ∀ n, sn n ∈ Icc a τ) (hs : s ∈ Icc a τ)
    (hsn : Tendsto sn atTop (𝓝 s)) (hx : Tendsto xn atTop (𝓝 x)) (hx0 : x ≠ 0)
    (hA : ∀ r ∈ Ioc s b, Tendsto (fun n => An n r) atTop (𝓝 (A r)))
    (hN : ∀ᵐ r ∂volume.restrict (Ioc s b), Tendsto (fun n => Nn n r) atTop (𝓝 (N r))) :
    StableFamily a b
      (fun n => extend (sn n) ((hn n).selected ι J P ⟨(hm n).2, ht⟩ (xn n)))
      (extend s (h.selected ι J P ⟨hs.2, ht⟩ x)) := by
  exact selected_branch_stable ι hι J P ht
    (fun n => (hn n).auxiliary_solution ⟨(hm n).2, ht⟩ (xn n))
    (h.auxiliary_solution ⟨hs.2, ht⟩ x)
    (fun n => (hn n).forward_solution ((hm n).2.trans ht) _)
    (h.forward_solution (hs.2.trans ht) _) hn h hm hs hsn hx hx0 hA hN

end Construction

end Gsqg.EvolutionContinuity
