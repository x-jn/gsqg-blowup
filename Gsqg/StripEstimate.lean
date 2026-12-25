module

public import Gsqg.StripGevrey

@[expose] public section

/-!
# Differentiation of the self and later-strip contributions in `ou:V0`

A single integral with the first-derivative kernel controls every positive
order. The exact powers of the physical width disappear in the coordinate
change. The matrix acts on vector values after pullback.
-/

noncomputable section
open Set Filter Metric Real Module MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.StripEstimate
open StripRegions (Rect)
open MovingFrame MixedDeriv StripGevrey StripTrace

variable {α C d : ℝ} {ρ : ℝ → ℝ}
variable {X : Type*} [TopologicalSpace X]

section Integral
variable {s K U V : Set Point} {k : Point → Point} {f : Field}

private theorem partial_step (hK : IsCompact K) (hs : s ⊆ K) (ho : IsOpen V) {x : Point} (hx : x ∈ V)
    (hsub : ∀ z ∈ V, ∀ y ∈ K, z-y ∈ U) (hu : IsOpen U)
    (hf : ContDiff ℝ ∞ f) (hk : ContDiffOn ℝ ∞ k U) (e : Point) :
    fderiv ℝ (convolution s k f) x e =
      convolution s (fun u => fderiv ℝ k u e) f x := by
  let H := fun z y => f y • k (z-y)
  have hH : ContDiffOn ℝ 1 H.uncurry (V ×ˢ K) :=
    ((hf.of_le (by simp)).comp contDiff_snd).contDiffOn.smul
      ((hk.of_le (by simp)).comp (contDiffOn_fst.sub contDiffOn_snd)
        (fun q hq => hsub q.1 hq.1 q.2 hq.2))
  have hi : Integrable (fun y => fderiv ℝ (fun z => H z y) x) (volume.restrict s) := by
    have hH' : ContDiffOn ℝ (0+1) H.uncurry (V ×ˢ K) := by simpa using hH
    have hD := ContDiffOn.fderiv_left (f := H) (n := 0) ho hH'
    have hc : ContinuousOn (fun y => fderiv ℝ (fun z => H z y) x) K :=
      hD.continuousOn.comp (f := fun y : Point => (x,y))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
    exact (hc.integrableOn_compact hK).mono_set hs
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := H) (ho.mem_nhds hx)
    hK ((measure_mono hs).trans_lt hK.measure_lt_top).ne hs hH
  change fderiv ℝ (fun z => ∫ y in s, H z y) x e = _
  rw [hd.fderiv,ContinuousLinearMap.integral_apply hi]
  have ha : ∀ᵐ y ∂volume.restrict s, y ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem hK.measurableSet)
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  have ht := (hk.contDiffAt (hu.mem_nhds (hsub _ hx _ hy))).differentiableAt (by simp)
  have hd' := (ht.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul
    (f y)
  exact congrArg (fun m : Mat => m e) hd'.fderiv

theorem jet_convolution (hK : IsCompact K) (hs : s ⊆ K) (ho : IsOpen V)
    (hsub : ∀ z ∈ V, ∀ y ∈ K, z-y ∈ U) (hu : IsOpen U)
    (hf : ContDiff ℝ ∞ f) (hk : ContDiffOn ℝ ∞ k U) (w : List (Fin 2)) :
    EqOn (jet w (convolution s k f)) (convolution s (jet w k) f) V := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro x hx
    have he : jet w (convolution s k f) =ᶠ[𝓝 x] convolution s (jet w k) f :=
      Filter.mem_of_superset (ho.mem_nhds hx) fun _ hy => ih hy
    have hw : ContDiffOn ℝ ∞ (jet w k) U :=
      fun _ hy => (jet_smooth_at (hk.contDiffAt (hu.mem_nhds hy)) w).contDiffWithinAt
    simp only [jet_cons,he.fderiv_eq (𝕜 := ℝ)]
    exact partial_step hK hs ho hx hsub hu hf hw _

theorem jet_smul (c : ℝ) (w : List (Fin 2)) : jet w (c • k) = c • jet w k := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext z
    simp only [jet_cons,ih,fderiv_const_smul_field]
    rfl

end Integral

section Scaling
variable (N : Rect X) (p : X)

def scaledCell := N.forward p ⁻¹' cell

theorem compact_cell : IsCompact (scaledCell N p) := by
  have h : scaledCell N p = N.inverse p '' cell := by
    ext z
    constructor
    · exact fun hz => ⟨_,hz,N.inverse_forward p z⟩
    · rintro ⟨y,hy,rfl⟩
      rw [scaledCell,mem_preimage,N.forward_inverse]
      exact hy
  rw [h]
  exact (isCompact_Icc : IsCompact cell).image (N.inverse p).continuous

theorem scale_integral (s : Set Point) (g : Point → Point) :
    (∫ y in s, g y) = (N.δ p)^2 • ∫ y in N.forward p ⁻¹' s, g (N.forward p y) := by
  have hO : LinearMap.det (rotation (N.e p)).toLinearMap = 1 := rotation_det (N.unit p)
  have h := (CenterCell.frame_measure (N.pos p) hO).setIntegral_preimage_emb
    (CenterCell.frame (N.pos p) hO).measurableEmbedding g s
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h.symm

/-- Complete change of variables for an arbitrary physical kernel and any
measurable or nonmeasurable integration set. -/
theorem scale_convolution (s : Set Point) (k : Point → Point) (f : Field) (α : ℝ) (ζ : Point) :
    N.inverse p (convolution s k f (N.forward p ζ)) =
    (N.δ p)^(-α) • convolution (N.forward p ⁻¹' s)
      (fun u => (N.δ p)^(1+α) • transpose (N.e p) (k (N.forward p u)))
      (fun y => f (N.forward p y)) ζ := by
  let g := fun y => f y • k (N.forward p ζ - y)
  let O := HeatCutoff.frame (N.unit p)
  have h : N.inverse p (∫ y in s, g y) =
      N.δ p • ∫ y in N.forward p ⁻¹' s, O.symm (g (N.forward p y)) := by
    rw [scale_integral N p s g, map_smul,O.symm.integral_comp_comm]
    change (N.δ p)^2 • ((N.δ p)⁻¹ • O.symm _) = _
    rw [← mul_smul,show (N.δ p)^2 * (N.δ p)⁻¹ = N.δ p by
      have := N.pos p;field_simp]
  rw [show convolution s k f (N.forward p ζ) = ∫ y in s, g y from rfl,h,
    StripTrace.convolution,← integral_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [g,map_smul,map_sub]
  rw [smul_comm (f _) ((N.δ p)^(1+α)),← mul_smul ((N.δ p)^(-α)) ((N.δ p)^(1+α)),
    ← Real.rpow_add (N.pos p),show -α + (1+α) = 1 by ring,Real.rpow_one]
  rfl

end Scaling


section ScaledFields
open StripRemainder
variable (N : Rect X) (p : X)

def packet (s : Set Point) (f : Field) (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) (a : ℝ) :=
  (a * N.δ p ^ (-α)) • convolution (N.forward p ⁻¹' s) (scaled N p α ρ d)
    (fun y => f (N.forward p y))

theorem packet_eq (s : Set Point) (f : Field) (α : ℝ) (ρ : ℝ → ℝ) (d a : ℝ) (ζ : Point) :
    packet N p s f α ρ d a ζ =
      N.inverse p (a • convolution s (error α ρ d (N.inverse p)) f (N.forward p ζ)) := by
  rw [map_smul,scale_convolution N p s _ f α,packet,Pi.smul_apply,mul_smul]
  simp only [StripTrace.convolution,scaled_eq]

def regularScaled (α : ℝ) (z : Point) :=
  transpose (N.e p) (HeatAnalytic.regular α (N.forward p z))

def interiorTerm (f : Field) (α : ℝ) :=
  N.δ p • convolution (N.forward p ⁻¹' (cell ∩ N.region p)) (regularScaled N p α)
    (fun y => f (N.forward p y))

theorem interior_eq (f : Field) (α : ℝ) (ζ : Point) :
    interiorTerm N p f α ζ =
    N.inverse p (convolution (cell ∩ N.region p) (HeatAnalytic.regular α) f (N.forward p ζ)) := by
  rw [scale_convolution N p _ _ f 0]
  simp only [interiorTerm,Pi.smul_apply,neg_zero,Real.rpow_zero,one_smul,
    add_zero,Real.rpow_one,StripTrace.convolution,regularScaled,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  exact smul_comm _ _ _

end ScaledFields

section Physical
open StripSpace StripSource StripRemainder
variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ)
  (N : Rect (a.space × Icc 0 T)) (p : a.space × Icc 0 T)

theorem self_eq (ρ : ℝ → ℝ) (d : ℝ) :
    selfTerm v j N ρ d p =
    packet N p cell (v.strip (j+1) p) a.α ρ d (a.amplitude p.1 (j+1)) :=
  funext fun ζ => (packet_eq N p _ _ _ _ _ _ ζ).symm

theorem late_eq (ρ : ℝ → ℝ) (d : ℝ) :
    lateTerm v j N ρ d p =
    packet N p (cell \ N.region p) (v.tail (j+1) p) a.α ρ d 1 +
      interiorTerm N p (v.tail (j+1) p) a.α := by
  funext ζ
  rw [lateTerm,Pi.add_apply,packet_eq,one_smul,interior_eq,map_add]
  rfl

end Physical

section Bound
variable (N : Rect X) (p : X)

def weight (α d : ℝ) (x : Point) := (d + Kernel.radius x)^(-2-α)

def mass (s : Set Point) (f : Field) (α d : ℝ) (x : Point) :=
  ∫ y in N.forward p ⁻¹' s, ‖f (N.forward p y)‖ * weight α d (x-y)

theorem weight_continuous (α : ℝ) (hd : 0 < d) : Continuous (weight α d) := by
  have hc : Continuous Kernel.radius := by unfold Kernel.radius;fun_prop
  exact (continuous_const.add hc).rpow_const fun x => Or.inl
    (add_pos_of_pos_of_nonneg hd ((norm_nonneg _).trans (Kernel.norm_le_radius x))).ne'

theorem weight_nonneg (α : ℝ) (hd : 0 < d) (x : Point) : 0 ≤ weight α d x :=
  Real.rpow_nonneg (add_nonneg hd.le ((norm_nonneg _).trans (Kernel.norm_le_radius x))) _

theorem weight_order (α : ℝ) (hd : 0 < d) (x : Point) {n : ℕ} (hn : 1 ≤ n) :
    (d + Kernel.radius x)^(-1-α-n) ≤ d / d^n * weight α d x := by
  have hr := (norm_nonneg x).trans (Kernel.norm_le_radius x)
  have hp := add_pos_of_pos_of_nonneg hd hr
  have h : d / d^n = d^((1:ℝ)-n) := by
    rw [Real.rpow_sub hd, Real.rpow_one,Real.rpow_natCast]
  rw [h,weight,show -1-α-(n:ℝ) = (1-n)+(-2-α) by ring,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hd (le_add_of_nonneg_right hr)
      (sub_nonpos.mpr (by exact_mod_cast hn))) (by positivity)


theorem mass_integrable {s : Set Point} (hs : s ⊆ cell) {f : Field} (hf : Continuous f)
    (α : ℝ) (hd : 0 < d) (x : Point) :
    IntegrableOn (fun y => ‖f (N.forward p y)‖ * weight α d (x-y)) (N.forward p ⁻¹' s) := by
  have hc : Continuous (fun y => ‖f (N.forward p y)‖ * weight α d (x-y)) :=
    ((hf.comp (N.forward p).continuous).norm).mul
      ((weight_continuous α hd).comp (continuous_const.sub continuous_id))
  exact (hc.continuousOn.integrableOn_compact (compact_cell N p)).mono_set (preimage_mono hs)

theorem mass_nonneg (s : Set Point) (f : Field) (α : ℝ) (hd : 0 < d) (x : Point) :
    0 ≤ mass N p s f α d x :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (weight_nonneg α hd _)

theorem displacement {x y : Point} (hx : ‖N.forward p x‖ < π/2) (hy : y ∈ scaledCell N p) :
    ‖N.forward p (x-y)‖ ≤ 3*π/2 := by
  rw [scaledCell,mem_preimage,TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
  rw [map_sub]
  linarith [norm_sub_le (N.forward p x) (N.forward p y)]

theorem scaled_word {s : Set Point} (hs : s ⊆ cell) {f : Field} (hf : ContDiff ℝ ∞ f)
    {k : Point → Point} (hk : ContDiffOn ℝ ∞ k (N.forward p ⁻¹' HeatRegularity.box))
    {x : Point} (hx : ‖N.forward p x‖ < π/2) (w : List (Fin 2)) :
    jet w (convolution (N.forward p ⁻¹' s) k (f ∘ N.forward p)) x =
    convolution (N.forward p ⁻¹' s) (jet w k) (f ∘ N.forward p) x := by
  have hu : IsOpen (N.forward p ⁻¹' HeatRegularity.box) :=
    isOpen_ball.preimage (N.forward p).continuous
  exact jet_convolution (V := N.forward p ⁻¹' ball (0:Point) (π/2))
    (U := N.forward p ⁻¹' HeatRegularity.box) (compact_cell N p) (preimage_mono hs)
    (isOpen_ball.preimage (N.forward p).continuous)
    (fun _ hz _ hy => HeatRegularity.box_mem
      (displacement N p (mem_ball_zero_iff.mp hz) hy))
    hu (hf.comp (N.forward p).contDiff) hk w (mem_ball_zero_iff.mpr hx)

theorem scaled_contDiff (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (d : ℝ) :
    ContDiffOn ℝ ∞ (scaled N p α ρ d) (N.forward p ⁻¹' HeatRegularity.box) :=
  ((transpose (N.e p)).contDiff.comp_contDiffOn
    ((HeatCutoff.error_smooth hα h1 hc (N.δ p*d) (N.e p)).comp
      (N.forward p).contDiff.contDiffOn (fun _ h => h))).const_smul _

theorem packet_word {s : Set Point} (hs : s ⊆ cell) {f : Field} (hf : ContDiff ℝ ∞ f)
    (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (d a : ℝ)
    {x : Point} (hx : ‖N.forward p x‖ < π/2) (w : List (Fin 2)) :
    jet w (packet N p s f α ρ d a) x =
    (a * N.δ p ^ (-α)) • ∫ y in N.forward p ⁻¹' s,
      f (N.forward p y) • jet w (scaled N p α ρ d) (x-y) := by
  rw [packet,jet_smul,Pi.smul_apply]
  exact congrArg (fun y : Point => (a * N.δ p ^ (-α)) • y)
    (scaled_word N p hs hf (scaled_contDiff N p hα h1 hc d) hx w)

end Bound


section Packet
variable (N : Rect X) (p : X) {s : Set Point} {f : Field}

theorem scaled_convolution_smooth (hs : s ⊆ cell) (hf : ContDiff ℝ ∞ f)
    {k : Point → Point} (hk : ContDiffOn ℝ ∞ k (N.forward p ⁻¹' HeatRegularity.box))
    {x : Point} (hx : ‖N.forward p x‖ < π/2) :
    ContDiffAt ℝ ∞ (convolution (N.forward p ⁻¹' s) k (f ∘ N.forward p)) x := by
  let V := N.forward p ⁻¹' ball (0:Point) (π/2)
  have ho : IsOpen V := isOpen_ball.preimage (N.forward p).continuous
  have hz : x ∈ V := mem_ball_zero_iff.mpr hx
  have hK := compact_cell N p
  have he : N.forward p ⁻¹' s ⊆ scaledCell N p := preimage_mono hs
  let H (x y : Point) := f (N.forward p y) • k (x-y)
  have hc : ContDiffOn ℝ ∞ H.uncurry (V ×ˢ scaledCell N p) :=
    ((hf.comp (N.forward p).contDiff).comp contDiff_snd).contDiffOn.smul
      (hk.comp (contDiffOn_fst.sub contDiffOn_snd) (fun q hq => HeatRegularity.box_mem
        (displacement N p (mem_ball_zero_iff.mp hq.1) hq.2)))
  exact (ContDiffOn.parametric_integral (f := H) (μ := volume)
    ho hK he hc ((measure_mono he).trans_lt hK.measure_lt_top).ne).contDiffAt (ho.mem_nhds hz)

theorem packet_smooth (hs : s ⊆ cell) (hf : ContDiff ℝ ∞ f)
    (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (d a : ℝ)
    {x : Point} (hx : ‖N.forward p x‖ < π/2) :
    ContDiffAt ℝ ∞ (packet N p s f α ρ d a) x :=
  (scaled_convolution_smooth N p hs hf (scaled_contDiff N p hα h1 hc d) hx).const_smul (a * N.δ p^(-α))

theorem packet_odd (hs : MeasurableSet s) (he : ∀ x, -x ∈ s ↔ x ∈ s)
    (hf : ∀ y, f (-y) = f y) (hρ : ∀ t, ρ (-t) = ρ t)
    (α d a : ℝ) (x : Point) :
    packet N p s f α ρ d a (-x) = -packet N p s f α ρ d a x := by
  have hk (y : Point) : scaled N p α ρ d (-y) = -scaled N p α ρ d y := by
    rw [scaled_eq,scaled_eq,map_neg,error_odd α hρ,map_neg,smul_neg]
  have h := convolution_odd (hs.preimage (N.forward p).continuous.measurable)
    (fun y => by simp only [mem_preimage,map_neg,he])
    (f := fun y => f (N.forward p y)) (fun y => by rw [map_neg,hf]) hk x
  rw [packet,Pi.smul_apply,Pi.smul_apply,h,smul_neg]

/-- For every positive derivative, only one weighted mass is needed.
The factor d multiplying this mass pays for the first derivative. -/
theorem packet_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {s : Set Point}, s ⊆ cell → ∀ {f : Field}, ContDiff ℝ ∞ f →
      ∀ {d : ℝ}, 0 < d → N.δ p*d ≤ 1 → ∀ (a : ℝ) (x : Point), ‖N.forward p x‖ < π/2 →
      ∀ w : List (Fin 2), 1 ≤ w.length →
      Kernel.radius (jet w (packet N p s f α ρ d a) x) ≤
        2 * (|a| * N.δ p^(-α) * d * mass N p s f α d x) *
          A^(w.length+1) * (w.length.factorial:ℝ)^2 / d^w.length := by
  obtain ⟨A,hA,ha⟩ := scaled_bound hα h1 hc
  refine ⟨A,hA,?_⟩
  intro Y _ N p s hs f hf d hd hsmall a x hx w hw
  let L := A^(w.length+1) * (w.length.factorial:ℝ)^2
  let M := L * (d / d^w.length)
  have hL : 0 ≤ L := by unfold L;positivity
  have hi := (mass_integrable N p hs hf.continuous α hd x).integrable.const_mul M
  have hK : ∀ᵐ y ∂volume.restrict (N.forward p ⁻¹' s), y ∈ scaledCell N p :=
    ae_restrict_of_ae_restrict_of_subset (preimage_mono hs)
      (ae_restrict_mem (compact_cell N p).measurableSet)
  have hb : ∀ᵐ y ∂volume.restrict (N.forward p ⁻¹' s),
      ‖f (N.forward p y) • jet w (scaled N p α ρ d) (x-y)‖ ≤
        M * (‖f (N.forward p y)‖ * weight α d (x-y)) := by
    filter_upwards [hK] with y hy
    have he := displacement N p hx hy
    have hj := (jet_bound (scaled_smooth N p hα h1 hc d he) w).trans (ha N p hd hsmall _ he _)
    have hg := hj.trans (mul_le_mul_of_nonneg_left (weight_order α hd (x-y) hw) hL)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans_eq ?_
    unfold M L
    ring
  have hδ := N.pos p
  have hq := norm_integral_le_of_norm_le hi hb
  rw [integral_const_mul] at hq
  rw [packet_word N p hs hf hα h1 hc d a hx w]
  refine (Kernel.radius_le _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < (N.δ p)^(-α) by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold mass M L
  ring

end Packet

end Gsqg.StripEstimate
