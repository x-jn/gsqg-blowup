module

public import Gsqg.FlowRecurrence
public import Gsqg.Kernel

@[expose] public section

/-!
# The spatial flux in ou:C3

For each time the compact support of the velocity kernel restricts the
source of the convolution to the preceding layer. Integrating the kernel
over a vertically bounded but horizontally unbounded strip gives a
constant independent of the cutoff d. This proves ou:L1 for the actual
two convolutions and removes the flux premise from the flow comparison.
-/

noncomputable section
namespace Gsqg.ComparisonFlux

open MeasureTheory Filter Set Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.CenterCell Gsqg.Recurrence Gsqg.FlowRecurrence
open scoped Real ContDiff Topology

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {S α : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M} {h : Solves α f S θ u}

def strip : Set Point := {v : Point | |v.2| ≤ 5/4}

theorem strip_meas : MeasurableSet strip :=
  measurableSet_le continuous_snd.abs.measurable measurable_const

/-- The column integral of Lemma 6.2(e), including the kernel constant. -/
def stripConst (α K : ℝ) :=
  K * ((8 / (1 - α) + 4 * (1 + 1 / α)) * (5/4 : ℝ) ^ (1 - α))

theorem column {k : Point → Point} {K : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hK : 0 ≤ K)
    (hki : Integrable k) (hk : ∀ z, z ≠ 0 → ‖k z‖ ≤ K * Kernel.singular α z)
    (y : Point) {R : Set Point} (hR : R ⊆ strip) :
    IntegrableOn (fun x => ‖k (x-y)‖) R ∧
    (∫ x in R, ‖k (x-y)‖) ≤ stripConst α K := by
  let V := {z : Point | |z.2 - -y.2| ≤ 5/4}
  have hm : MeasurableSet V := measurableSet_le (by fun_prop) measurable_const
  have hi := (hki.comp_sub_right y).norm
  have he : (∫ x in strip, ‖k (x-y)‖) = ∫ z in V, ‖k z‖ := by
    rw [← integral_indicator strip_meas,← integral_indicator hm,
      ← integral_sub_right_eq_self (V.indicator (fun z => ‖k z‖)) y]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    have hx : x ∈ strip ↔ x-y ∈ V := by simp [strip,V]
    by_cases hs : x ∈ strip
    · rw [indicator_of_mem hs,indicator_of_mem (hx.mp hs)]
    · rw [indicator_of_notMem hs,indicator_of_notMem (mt hx.mpr hs)]
  obtain ⟨hint,hb⟩ := Kernel.strip_mass hα hα' (by norm_num : (0:ℝ) < 5/4) (-y.2)
  have hd : (∫ z in V, ‖k z‖) ≤ ∫ z in V, K * Kernel.singular α z := by
    refine integral_mono_ae hki.norm.restrict (hint.integrable.const_mul K) ?_
    filter_upwards [Measure.ae_ne _ 0] with z hz
    exact hk z hz
  rw [integral_const_mul] at hd
  exact ⟨hi.integrableOn,
    (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall hR)).trans (he.trans_le (hd.trans (mul_le_mul_of_nonneg_left hb hK)))⟩

/-- Restricting the source before taking its norm. -/
theorem convolve_eq_on {k : Point → Point} {B a b ρ : ℝ} (x : Point)
    (hb : 1 ≤ B) (hx : x ∈ box B a) (hgap : a + ρ ≤ b)
    (hs : ∀ z, ρ < ‖z‖ → k z = 0) (p : Field) :
    Kernel.convolve k p x = ∫ y in box B b, p y • k (x-y) := by
  rw [Kernel.convolve_eq,← integral_indicator (compact_box _ _).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [truncate_kernel hb hx hgap k hs p y]
  by_cases hy : y ∈ box B b
  · rw [indicator_of_mem hy,indicator_of_mem hy]
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_smul]

variable (d : Data h F)

/-- The rectangle N from the admissible data in ou:adm. -/
def N : Set Point :=
  {z : Point | |z.1| ≤ 2 * (d.D * d.Q ^ 1000) ∧ |z.2| ≤ 2 * d.γ}

def signed (r : ℝ) (y : Point) := d.q (d.label r y) - d.W r y

def outside (r : ℝ) := (N d)ᶜ.indicator (d.mass r)

def escaping (i : ℕ) (r : ℝ) : Field :=
  {y : Point | d.threshold i r ≤ |y.2|}.indicator (d.mass r)

def source (i : ℕ) (r : ℝ) (y : Point) := d.error r y + d.ε * escaping d i r y

theorem esc_meas (i : ℕ) (r : ℝ) : MeasurableSet {y : Point | d.threshold i r ≤ |y.2|} :=
  measurableSet_le measurable_const continuous_snd.abs.measurable

theorem esc_unit (i : ℕ) (r : ℝ) (y : Point) : escaping d i r y ∈ Icc (0:ℝ) 1 := by
  unfold escaping
  by_cases hy : y ∈ {y : Point | d.threshold i r ≤ |y.2|}
  · rw [indicator_of_mem hy]
    exact d.p_unit _
  · simp only [indicator_of_notMem hy,mem_Icc,le_refl,zero_le_one,and_self]

theorem esc_control {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S)
    {y : Point} (hy : y ∈ layer F d.Q d.D d.E i r) :
    |outside d r y| ≤ escaping d i r y := by
  have hn : 0 < ⌈d.E⌉₊ := by exact_mod_cast d.n_pos
  have hb := box_mono (zero_le_one.trans (d.geometry.lower hr))
    (radius_bounds d.geometry.size hn hi).2 hy
  have hnorm := (box_sup_bound (d.geometry.lower hr) (d.geometry.upper hr) hb).trans
    (radius_fits d.geometry.size.le (by linarith [d.large]))
  have hyx : |y.1| ≤ 2 * (d.D * d.Q ^ 1000) := by
    have h1 : |y.1| ≤ ‖y‖ := norm_fst_le y
    linarith only [h1,hnorm,norm_nonneg y]
  by_cases hm : y ∈ N d
  · rw [outside,indicator_of_notMem (notMem_compl_iff.mpr hm),abs_zero]
    exact (esc_unit d i r y).1
  have hv : 2 * d.γ < |y.2| := lt_of_not_ge (fun h => hm ⟨hyx,h⟩)
  have he : y ∈ {y : Point | d.threshold i r ≤ |y.2|} :=
    (d.threshold_le hi ⟨r,hr⟩).trans hv.le
  rw [outside,indicator_of_mem (mem_compl hm),escaping,indicator_of_mem he]
  exact (abs_of_nonneg (d.p_unit _).1).le

theorem source_meas (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 S) : Measurable (source d i r) :=
  (continuousOn_univ.mp (d.error_cont.uncurry_left r hr)).measurable.add
    (measurable_const.mul ((continuousOn_univ.mp (d.mass_cont.uncurry_left r hr)).measurable.indicator
      (esc_meas d i r)))

theorem source_pos (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 S) (y : Point) : 0 ≤ source d i r y :=
  add_nonneg (d.error_unit r hr y).1 (mul_nonneg d.eps (esc_unit d i r y).1)

theorem source_integral (i : ℕ) {r : ℝ} (hr : r ∈ Icc 0 S) :
    IntegrableOn (source d i r) (layer F d.Q d.D d.E i r) ∧
    F.δ d.w r ^ 2 * (∫ y in layer F d.Q d.D d.E i r, source d i r y) = d.A i r := by
  have h₁ : IntegrableOn (d.error r) (layer F d.Q d.D d.E i r) :=
    (continuousOn_univ.mp (d.error_cont.uncurry_left r hr)).continuousOn.integrableOn_compact
      (compact_box _ _)
  have h₂ : IntegrableOn (escaping d i r) (layer F d.Q d.D d.E i r) :=
    ((continuousOn_univ.mp (d.mass_cont.uncurry_left r hr)).continuousOn.integrableOn_compact
      (compact_box _ _)).indicator (esc_meas d i r)
  refine ⟨h₁.integrable.add (h₂.integrable.const_mul _),?_⟩
  rw [show source d i r = fun y => d.error r y + d.ε * escaping d i r y from rfl,
    integral_add h₁ (h₂.integrable.const_mul _),integral_const_mul,escaping,
    setIntegral_indicator (esc_meas d i r),Data.A,Data.stripError,Data.escaped,bandMass,bandMass,
    d.band_zero]
  rw [show layer F d.Q d.D d.E i r ∩ {y : Point | d.threshold i r ≤ |y.2|} =
    band (d.x i r) (d.y i) (d.threshold i r) from rfl]
  ring

/-- Split velocity error in ou:G. K is the fixed pointwise constant
for the compactly supported velocity kernel k. -/
structure Split (d : Data h F) (k : Point → Point) (ν : ℝ → ℝ) (K : ℝ) : Prop where
  pos : 0 < α
  lt : α < 1
  K_nonneg : 0 ≤ K
  coefficient : 2 * stripConst α K ≤ d.C
  measurable : Measurable k
  int : Integrable k
  bound : ∀ z, z ≠ 0 → ‖k z‖ ≤ K * Kernel.singular α z
  support : ∀ z, d.D / (100*d.E) < ‖z‖ → k z = 0
  amplitude : ∀ r ∈ Icc 0 S, ν r ∈ Icc (0:ℝ) (2*d.H)
  formula : ∀ r ∈ Icc 0 S, ∀ x ∈ box (aspect F d.Q r) (2*d.D),
    d.V r x = ν r • Kernel.convolve k (signed d r) x +
      (ν r * d.ε) • Kernel.convolve k (outside d r) x

namespace Split

variable {d} {k : Point → Point} {ν : ℝ → ℝ} {K : ℝ} (s : Split d k ν K)
include s

theorem pointwise {i : ℕ} (hi : i < ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S)
    {x : Point} (hx : x ∈ larger F d.Q d.D d.E α (i+1) r) :
    ‖d.V r x‖ ≤ ν r * ∫ y in layer F d.Q d.D d.E i r, ‖k (x-y)‖ * source d i r y := by
  let R := layer F d.Q d.D d.E i r
  have hm : MeasurableSet R := (compact_box _ _).measurableSet
  have hgap : radius d.D ⌈d.E⌉₊ (i+1) + κ d.Q d.D α + d.D / (100*d.E) ≤
      radius d.D ⌈d.E⌉₊ i := by
    unfold radius
    push_cast
    linarith only [d.geometry.gap]
  have hc (p : Field) : Kernel.convolve k p x = ∫ y in R, p y • k (x-y) :=
    convolve_eq_on x (d.geometry.lower hr) hx hgap s.support p
  have hmem : x ∈ box (aspect F d.Q r) (2*d.D) :=
    (previous_layer (d.geometry.lower hr) d.geometry.size hi d.geometry.gap hx
      (show ‖x-x‖ ≤ d.D / (100*d.E) by rw [sub_self,norm_zero]; exact d.geometry.gap_pos.le)).2
  have hint := ((s.int.comp_sub_left x).norm.restrict (s := R))
  have h₁ : IntegrableOn (fun y => ‖k (x-y)‖ * d.error r y) R :=
    hint.mul_bdd (continuousOn_univ.mp (d.error_cont.uncurry_left r hr)).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (d.error_unit r hr y).1]
                               exact (d.error_unit r hr y).2)
  have h₂ : IntegrableOn (fun y => ‖k (x-y)‖ * escaping d i r y) R :=
    hint.mul_bdd ((continuousOn_univ.mp (d.mass_cont.uncurry_left r hr)).aestronglyMeasurable.indicator
      (esc_meas d i r))
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (esc_unit d i r y).1]
                               exact (esc_unit d i r y).2)
  have hb₁ : ‖Kernel.convolve k (signed d r) x‖ ≤ ∫ y in R, ‖k (x-y)‖ * d.error r y := by
    rw [hc]
    apply norm_integral_le_of_norm_le h₁
    exact ae_of_all _ fun y => by
      simp only [norm_smul,Real.norm_eq_abs,signed,Data.error,mul_comm,le_refl]
  have hb₂ : ‖Kernel.convolve k (outside d r) x‖ ≤ ∫ y in R, ‖k (x-y)‖ * escaping d i r y := by
    rw [hc]
    apply norm_integral_le_of_norm_le h₂
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (esc_control d hi.le hr hy) (norm_nonneg _)
  have hν := (s.amplitude r hr).1
  have hε := mul_nonneg hν d.eps
  have he : (fun y => ‖k (x-y)‖ * source d i r y) =
      fun y => ‖k (x-y)‖ * d.error r y + d.ε * (‖k (x-y)‖ * escaping d i r y) := by
    funext y
    unfold source
    ring
  rw [s.formula r hr x hmem,he,integral_add h₁ (h₂.integrable.const_mul _),integral_const_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hν,abs_of_nonneg hε]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb₁ hν)
    (mul_le_mul_of_nonneg_left hb₂ hε)).trans_eq (by ring)

theorem flux : d.Flux := by
  intro i hi r hr
  let R := layer F d.Q d.D d.E i r
  let L := larger F d.Q d.D d.E α (i+1) r
  let U := L ∩ strip
  have hm : MeasurableSet U := (compact_box _ _).measurableSet.inter strip_meas
  have hu : AEStronglyMeasurable (d.V r) (volume.restrict U) :=
    (continuousOn_univ.mp (d.V_cont.uncurry_left r hr)).aestronglyMeasurable
  have hprod : Measurable (fun z : Point × Point => ‖k (z.2 - z.1)‖ * source d i r z.1) :=
    (s.measurable.comp (measurable_snd.sub measurable_fst)).norm.mul
      ((source_meas d i hr).comp measurable_fst)
  obtain ⟨hs₁,hs₂⟩ := source_integral d i hr
  have hv := kernel_flux (K := fun x y => ‖k (x-y)‖)
    (μ := volume.restrict U) (τ := volume.restrict R) (q := source d i r)
    (s.amplitude r hr).1 hu hs₁ (source_pos d i hr) hprod.aestronglyMeasurable
    (fun _ _ => norm_nonneg _)
    (ae_of_all _ fun y => column s.pos s.lt s.K_nonneg s.int s.bound y inter_subset_right)
    (by
      filter_upwards [ae_restrict_mem hm] with x hx
      exact s.pointwise hi hr hx.1)
  have hK : 0 ≤ stripConst α K := by
    have hp := s.pos
    have h₁ := sub_pos.mpr s.lt
    have h₂ := s.K_nonneg
    unfold stripConst
    positivity
  have hc : ν r * stripConst α K ≤ d.C * d.H := by
    have hb := mul_le_mul_of_nonneg_right (s.amplitude r hr).2 hK
    linarith only [hb,mul_le_mul_of_nonneg_right s.coefficient d.H_nonneg]
  have hnorm : 0 ≤ ∫ y in R, source d i r y := integral_nonneg (source_pos d i hr)
  have he : (∫ y in L, d.g r y) = ∫ y in U, ‖d.V r y‖ :=
    setIntegral_indicator strip_meas
  change F.δ d.w r ^ 2 * (∫ y in L, d.g r y) ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hv.2.trans (mul_le_mul_of_nonneg_right hc hnorm))
    (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,hs₂]

/-- ou:C3 with the ou:L1 hypothesis discharged by the two convolutions. -/
theorem comparison (t : Icc 0 S) :
    F.δ d.w t ^ 2 * (∫ z in box (aspect F d.Q t) d.D, d.error t z) ≤ Real.exp (-d.E) ∧
    d.ε * (F.δ d.w t ^ 2 *
      (∫ z in box (aspect F d.Q t) d.D ∩ {z : Point | 2*d.γ < |z.2|}, d.mass t z)) ≤
      Real.exp (-d.E) := d.comparison s.flux t

end Split

/-- The kernel of the truncated velocity in the coordinates used in §6.
The argument of the cutoff is the Euclidean radius divided by d. -/
def cutoff (c : ℝ) (ρ : ℝ → ℝ) :=
  Kernel.velocity (Kernel.potential α c ρ (d.D / (100*d.E))⁻¹)

/-- A uniform constant for all cutoff lengths. Once this constant has
been fixed only the scalar choice of C, the amplitude bound and the
identity ou:G are required to instantiate the kernel step. -/
theorem split_of_cutoff (hα : 0 < α) (hα' : α < 1) (c : ℝ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hs : ∀ r, 1 < |r| → ρ r = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
      {F : Frame S M} {h : Solves α f S θ u} (d : Data h F) (ν : ℝ → ℝ),
      2 * stripConst α K ≤ d.C →
      (∀ r ∈ Icc 0 S, ν r ∈ Icc (0:ℝ) (2*d.H)) →
      (∀ r ∈ Icc 0 S, ∀ x ∈ box (aspect F d.Q r) (2*d.D),
        d.V r x = ν r • Kernel.convolve (cutoff d c ρ) (signed d r) x +
          (ν r * d.ε) • Kernel.convolve (cutoff d c ρ) (outside d r) x) →
      Split d (cutoff d c ρ) ν K := by
  obtain ⟨K,hK,hb⟩ := Kernel.velocity_bounds α c hρ hs
  refine ⟨K,hK,?_⟩
  intro S M f θ u F h d ν hC hν he
  have hp := inv_pos.mpr d.geometry.gap_pos
  refine ⟨hα,hα',hK.le,hC,Kernel.velocity_measurable α c hρ _,
    Kernel.velocity_integrable α c hα hα' hρ hs hp,fun z hz => (hb _ hp.le z hz).1,
    ?_,hν,he⟩
  intro z hz
  exact (Kernel.velocity_support α c hs _ z
    ((one_lt_inv_mul₀ d.geometry.gap_pos).mpr hz)).eq_of_nhds

end Gsqg.ComparisonFlux
