module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.Tactic.Ring

/-!
# Amplitude scaling for the planar equation

This adapts the arguments of `Gsqg.Rescale` and `Gsqg.DatumScale` to a
Schwartz scalar and the planar Riesz kernel. The closed solution predicate
includes decay and integrability at every time. The lifetime formula is
unconditional, even when the supremum is infinite.

The last equivalence reduces prescribed lifetime to existence of one
finite-lifetime peak for each exponent. It does not assert that existence.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Gsqg.Plane.Amplitude

variable {α a S : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- Multiplying a scalar by a constant preserves absolute convergence
of the velocity integral. -/
theorem law_smul {v : E → E} (a : ℝ) (hv : Law α f v) :
    Law α (a • f) (a • v) := by
  intro x
  obtain ⟨hi, he⟩ := hv x
  simp only [smul_apply, smul_assoc, Pi.smul_apply]
  exact ⟨hi.smul a, by rw [he, integral_smul]⟩

/-- The compact support, sign, symmetry, strict comparison and flatness
refer to the same scaled function. -/
theorem peak (ha : 0 < a) (h : Peak f) : Peak (a • f) where
  compact := HasCompactSupport.comp_left h.compact (g := fun r : ℝ => a • r) (smul_zero a)
  even x := by simp only [smul_apply, h.even x]
  nonneg x := mul_nonneg ha.le (h.nonneg x)
  nonzero := smul_ne_zero ha.ne' h.nonzero
  strict x hx := mul_lt_mul_of_pos_left (h.strict x hx) ha
  flat n hn := by
    have hf : ContDiffAt ℝ n (f : E → ℝ) 0 := (f.smooth n).contDiffAt
    change iteratedFDeriv ℝ n (a • (f : E → ℝ)) 0 = 0
    rw [iteratedFDeriv_const_smul_apply hf, h.flat n hn, smul_zero]

theorem peak_iff (ha : 0 < a) : Peak (a • f) ↔ Peak f := by
  refine ⟨fun h => ?_, peak ha⟩
  simpa only [inv_smul_smul₀ ha.ne'] using peak (inv_pos.mpr ha) h

theorem maps_interval (ha : 0 < a) (S : ℝ) :
    MapsTo (fun t => a * t) (Icc 0 (S / a)) (Icc 0 S) := by
  intro t ht
  exact ⟨mul_nonneg ha.le ht.1, by simpa only [mul_comm] using (le_div_iff₀ ha).mp ht.2⟩

/-- Both transport terms acquire two factors of `a`. The chain rule is
taken within the transformed interval, with no extension past an endpoint. -/
theorem solves (ha : 0 < a) (h : Solves α f S θ u) :
    Solves α (a • f) (S / a) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) := by
  have hm := maps_interval ha S
  let g : ℝ × E → ℝ × E := fun p => (a * p.1, p.2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
  have hmap : MapsTo g (Icc 0 (S / a) ×ˢ univ) (Icc 0 S ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1, mem_univ _⟩
  refine ⟨div_pos h.positive ha, by simp only [mul_zero, h.initial],
    (h.decay.comp (continuous_id.const_mul a).continuousOn hm).const_smul a,
    (h.smooth.comp hg.contDiffOn hmap).const_smul a,
    (h.velocitySmooth.comp hg.contDiffOn hmap).const_smul a,
    fun _ ht => law_smul a (h.law _ (hm ht)), ?_⟩
  · intro t ht x
    have ht' : HasDerivWithinAt (fun r : ℝ => a * r) a (Icc 0 (S / a)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
    have hd := ((h.transport _ (hm ht) x).comp t ht' hm).const_mul a
    have he (v : E) :
        fderiv ℝ ((a • θ (a * t) : Data) : E → ℝ) x v = a * fderiv ℝ (θ (a * t)) x v := by
      change fderiv ℝ (a • (θ (a * t) : E → ℝ)) x v = _
      rw [fderiv_const_smul_field]
      rfl
    rw [he, Pi.smul_apply, map_smul, smul_eq_mul]
    rw [show -(a * (a * fderiv ℝ (θ (a * t)) x (u (a * t) x))) =
        a * (-(fderiv ℝ (θ (a * t)) x (u (a * t) x)) * a) by ring]
    exact hd

theorem solves_inverse (ha : 0 < a) (h : Solves α (a • f) S θ u) :
    Solves α f (S * a) (fun t => a⁻¹ • θ (a⁻¹ * t)) (fun t => a⁻¹ • u (a⁻¹ * t)) := by
  simpa only [inv_smul_smul₀ ha.ne', div_inv_eq_mul] using solves (inv_pos.mpr ha) h

/-- The changed scalar and velocity solve the equation exactly when the original pair does. -/
theorem solves_iff (ha : 0 < a) :
    Solves α (a • f) (S / a) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) ↔
      Solves α f S θ u := by
  refine ⟨fun h => ?_, solves ha⟩
  simpa only [div_mul_cancel₀ _ ha.ne', mul_inv_cancel_left₀ ha.ne',
    inv_smul_smul₀ ha.ne'] using solves_inverse ha h

theorem existsThrough_iff (ha : 0 < a) :
    ExistsThrough α (a • f) S ↔ ExistsThrough α f (S * a) := by
  constructor
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves_inverse ha h⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, by simpa only [mul_div_cancel_right₀ _ ha.ne'] using solves ha h⟩

/-- The supremum change also preserves infinite lifetimes. -/
theorem lifetime_smul (ha : 0 < a) (α : ℝ) (f : Data) :
    lifetime α (a • f) = lifetime α f / ENNReal.ofReal a := by
  have h0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have ht : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  apply le_antisymm
  · refine (ENNReal.le_div_iff_mul_le (.inl h0) (.inl ht)).mpr ?_
    simp only [lifetime, ENNReal.iSup_mul]
    refine iSup_le fun S => iSup_le fun h => ?_
    have h' := (existsThrough_iff ha).mp h
    rw [mul_comm, ← ENNReal.ofReal_mul ha.le, mul_comm a]
    exact le_iSup₂_of_le (S * a) h' le_rfl
  · simp only [lifetime, ENNReal.iSup_div]
    refine iSup_le fun S => iSup_le fun h => ?_
    rw [← ENNReal.ofReal_div_of_pos ha]
    obtain ⟨ψ, v, h⟩ := h
    exact le_iSup₂_of_le (S / a) ⟨_, _, solves ha h⟩ le_rfl

/-- Taking scale `T / P` realizes any specified positive lifetime `P`. -/
theorem lifetime_prescribed {T P : ℝ} (hT : 0 < T) (hP : 0 < P)
    (h : lifetime α f = ENNReal.ofReal T) :
    lifetime α ((T / P) • f) = ENNReal.ofReal P := by
  have ha := div_pos hT hP
  rw [lifetime_smul ha, h, ← ENNReal.ofReal_div_of_pos ha,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hT.ne']

/-- Exact comparison of positive cutoffs before and after scaling. -/
theorem before_iff (ha : 0 < a) :
    ENNReal.ofReal S < lifetime α (a • f) ↔ ENNReal.ofReal (S * a) < lifetime α f := by
  rw [lifetime_smul ha, ENNReal.lt_div_iff_mul_lt
    (.inl (ENNReal.ofReal_pos.mpr ha).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm S, ENNReal.ofReal_mul ha.le, mul_comm]

/-- The maximal path and its velocity transform together. The uniqueness
argument compares only the parts of the functions on the closed interval. -/
theorem maximal (ha : 0 < a) (h : Maximal α f θ u) :
    Maximal α (a • f) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) := by
  constructor
  · rw [lifetime_smul ha]
    exact ENNReal.div_pos h.positive.ne' ENNReal.ofReal_ne_top
  · intro S hS hlt
    have hsol := h.solves _ (mul_pos hS ha) ((before_iff ha).mp hlt)
    simpa only [mul_div_cancel_right₀ _ ha.ne'] using solves ha hsol
  · intro S hex
    exact (before_iff ha).mpr (h.extendible _ ((existsThrough_iff ha).mp hex))
  · intro S ψ v hψ
    obtain ⟨hθ, hu⟩ := h.unique _ _ _ (solves_inverse ha hψ)
    have hmap : MapsTo (fun t => a * t) (Icc 0 S) (Icc 0 (S * a)) := by
      simpa only [mul_div_cancel_right₀ _ ha.ne'] using maps_interval ha (S * a)
    constructor
    · intro t ht
      simpa only [inv_mul_cancel_left₀ ha.ne', smul_inv_smul₀ ha.ne'] using
        congrArg (a • ·) (hθ (hmap ht))
    · intro t ht
      simpa only [inv_mul_cancel_left₀ ha.ne', smul_inv_smul₀ ha.ne'] using
        congrArg (a • ·) (hu (hmap ht))

/-- A bijection on the spaces of closed solutions, retaining both components.
Although the representatives are total functions, the transport laws here
impose no conditions outside their respective time intervals. -/
def closedEquiv (ha : 0 < a) (α S : ℝ) (f : Data) :
    {p : ScalarPath × VectorPath // Solves α f S p.1 p.2} ≃
      {p : ScalarPath × VectorPath // Solves α (a • f) (S / a) p.1 p.2} where
  toFun p := ⟨(fun t => a • p.val.1 (a * t), fun t => a • p.val.2 (a * t)), solves ha p.property⟩
  invFun p :=
    ⟨(fun t => a⁻¹ • p.val.1 (a⁻¹ * t), fun t => a⁻¹ • p.val.2 (a⁻¹ * t)), by
      simpa only [div_mul_cancel₀ _ ha.ne'] using solves_inverse ha p.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext t <;> simp only [mul_inv_cancel_left₀ ha.ne',
      inv_smul_smul₀ ha.ne']
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext t <;> simp only [inv_mul_cancel_left₀ ha.ne',
      smul_inv_smul₀ ha.ne']

theorem maximal_iff (ha : 0 < a) :
    Maximal α (a • f) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) ↔
      Maximal α f θ u := by
  refine ⟨fun h => ?_, maximal ha⟩
  simpa only [mul_inv_cancel_left₀ ha.ne', inv_smul_smul₀ ha.ne'] using
    maximal (inv_pos.mpr ha) h

/-- A strict lifespan bound scales with the same factor, retaining the
existence of a unique maximal pair in both directions. -/
theorem short_iff (ha : 0 < a) :
    Short α S (a • f) ↔ Short α (S * a) f := by
  have hlt : lifetime α (a • f) < ENNReal.ofReal S ↔
      lifetime α f < ENNReal.ofReal (S * a) := by
    rw [lifetime_smul ha, ENNReal.div_lt_iff
      (.inl (ENNReal.ofReal_pos.mpr ha).ne') (.inl ENNReal.ofReal_ne_top),
      mul_comm S, ENNReal.ofReal_mul ha.le, mul_comm]
  unfold Short
  rw [hlt]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ψ, v, hm⟩
    have hi := maximal (inv_pos.mpr ha) hm
    rw [inv_smul_smul₀ ha.ne'] at hi
    exact ⟨_, _, hi⟩
  · rintro ⟨ψ, v, hm⟩
    exact ⟨_, _, maximal ha hm⟩

theorem gradSup_smul (ha : 0 ≤ a) (f : Data) :
    gradSup (a • f) = ENNReal.ofReal a * gradSup f := by
  unfold gradSup
  change (⨆ x : E, ENNReal.ofReal ‖fderiv ℝ (a • (f : E → ℝ)) x‖) = _
  simp only [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ha, ENNReal.ofReal_mul ha, ENNReal.mul_iSup]

/-- Scaling preserves the extended gradient integral, including the case
where it diverges. This change of variables does not assume a continuation
criterion. -/
theorem gradIntegral_scale (ha : 0 < a) (θ : ScalarPath) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / a), gradSup (a • θ (a * t))) =
      ∫⁻ s in Ico 0 T, gradSup (θ s) := by
  have h := Real.smul_map_volume_mul_left ha.ne'
  rw [abs_of_pos ha] at h
  conv_rhs => rw [← h]
  simp only [gradSup_smul ha.le]
  rw [setLIntegral_smul_measure, smul_eq_mul, Measure.restrict_map
    (measurable_const_mul a) measurableSet_Ico, preimage_const_mul_Ico₀ 0 T ha, zero_div,
    (measurableEmbedding_mulLeft₀ ha.ne').lintegral_map,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For a fixed exponent, a single finite positive maximal lifetime on a
peak gives every prescribed positive lifetime by an explicit amplitude. -/
theorem prescribe {P : ℝ} (hp : 0 < P) (hf : Peak f) (hfin : lifetime α f < ⊤)
    (hm : Maximal α f θ u) :
    let a := (lifetime α f).toReal / P
    Peak (a • f) ∧ lifetime α (a • f) = ENNReal.ofReal P ∧
      Maximal α (a • f) (fun t => a • θ (a * t)) (fun t => a • u (a * t)) := by
  have ht := ENNReal.toReal_pos hm.positive.ne' hfin.ne
  have ha := div_pos ht hp
  exact ⟨peak ha hf, lifetime_prescribed ht hp (ENNReal.ofReal_toReal hfin.ne).symm,
    maximal ha hm⟩

/-- A contradiction to smooth continuation through a fixed positive horizon
yields a weak upper bound at that horizon. The endpoint itself need not be
regular. -/
theorem no_through_iff_le (hs : 0 < S) (hm : Maximal α f θ u) :
    ¬ ExistsThrough α f S ↔ lifetime α f ≤ ENNReal.ofReal S := by
  constructor
  · intro hn
    exact le_of_not_gt fun h => hn ⟨θ, u, hm.solves S hs h⟩
  · exact fun h he => (hm.extendible S he).not_ge h

/-- The strict short-time conclusion uses a strict margin between the
excluded horizon and the requested upper bound. -/
theorem short_of_no_through {τ : ℝ} (hs : 0 < S) (hlt : S < τ)
    (hm : Maximal α f θ u) (hn : ¬ ExistsThrough α f S) : Short α τ f := by
  exact ⟨((no_through_iff_le hs hm).mp hn).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hlt)).mpr hlt), θ, u, hm⟩

/-- The existence problem left by amplitude scaling. Positivity, uniqueness
and strict extension of each closed solution are all included in `Maximal`. -/
theorem prescribed_iff_finite :
    AStatement ↔ ∀ α : ℝ, 0 < α → α < 1 →
      ∃ g : Data, Peak g ∧ lifetime α g < ⊤ ∧ ∃ θ u, Maximal α g θ u := by
  constructor
  · intro h α ha hu
    obtain ⟨g, hg, ht, hm⟩ := h α ha hu 1 zero_lt_one
    exact ⟨g, hg, ht.trans_lt ENNReal.ofReal_lt_top, hm⟩
  · intro h α ha hu P hp
    obtain ⟨g, hg, ht, θ, u, hm⟩ := h α ha hu
    obtain ⟨hg', ht', hm'⟩ := prescribe hp hg ht hm
    exact ⟨_, hg', ht', _, _, hm'⟩

/-- Equivalent endpoint formulation for a proof by contradiction over
a whole family of trial data. The witness need not be a fixed point. -/
theorem prescribed_iff_no_through :
    AStatement ↔ ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (g : Data) (T : ℝ), Peak g ∧ 0 < T ∧ (¬ ExistsThrough α g T) ∧
        ∃ θ u, Maximal α g θ u := by
  constructor
  · intro h α ha hu
    obtain ⟨g, hg, ht, θ, u, hm⟩ := h α ha hu 1 zero_lt_one
    exact ⟨g, 1, hg, zero_lt_one, (no_through_iff_le zero_lt_one hm).mpr ht.le, θ, u, hm⟩
  · intro h
    apply prescribed_iff_finite.mpr
    intro α ha hu
    obtain ⟨g, T, hg, ht, hn, θ, u, hm⟩ := h α ha hu
    exact ⟨g, hg, ((no_through_iff_le ht hm).mp hn).trans_lt ENNReal.ofReal_lt_top, θ, u, hm⟩

end Gsqg.Plane.Amplitude
