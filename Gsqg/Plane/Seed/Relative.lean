module

public import Gsqg.Plane.Seed
public import Gsqg.Plane.Seed.RelativeSupport
public import Gsqg.Plane.Recovery.TimeMotion

/-!
# First planar strip in a material frame

The choice of reference wave precedes the horizontal truncation.
Every sufficiently large horizontal radius works. The profile, its
frequency and its reference matrix are fixed for the whole family of
flows. The only symmetry used during the evolution is symmetry of the
isolated reference wave.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed

open FirstStretch (full time error freq)
open MovingFrame (Mat traceless)

open SlabKernel (moment plane_eq)

variable {α C A T L δ t D : ℝ} {q : Field} {W : Path} {v Φ Ψ V : Velocity}

structure Strain (δ T : ℝ) (V : Velocity) : Prop where
  differentiable : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (V t) 0
  free : ∀ t ∈ Icc 0 T, traceless (fderiv ℝ (V t) 0)
  small : ∀ t ∈ Icc 0 T, ∀ z, ‖V t z‖ ≤ δ * ‖z‖
  rate : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    ‖fderiv ℝ (V t) 0 - fderiv ℝ (V s) 0‖ ≤ |t-s|

theorem Strain.background (hδ : δ ≤ 1) (hV : Core.General.Background D δ T V) :
    Strain δ T V := by
  refine ⟨?_,fun t ht => hV.free t ht 0,hV.small,?_⟩
  · intro t ht
    have h : ContDiff ℝ ∞ (V t) :=
      hV.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
        (fun _ => ⟨ht,trivial⟩)
    exact (h.differentiable (by simp)) 0
  · exact fun t ht s hs => (hV.rate t ht s hs).trans (mul_le_of_le_one_left (abs_nonneg _) hδ)

theorem Strain.size (h : Strain δ T V) (hδ : 0 ≤ δ) (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (V t) 0‖ ≤ δ := by
  have hv : V t 0 = 0 := norm_le_zero_iff.mp (by simpa using h.small t ht 0)
  refine (h.differentiable t ht).hasFDerivAt.le_of_lip' hδ ?_
  filter_upwards with z
  rw [hv,sub_zero,sub_zero]
  exact h.small t ht z

namespace Journey

variable (r : Journey α δ (time L) q (W 0) v Φ Ψ)
include r

theorem observe (ha : 0 < α) (hu : α < 1)
    (hV : Strain δ (time L) V) (ht : t ∈ full L) :
    Core.observe α q Ψ V t = fderiv ℝ (Local.K α (q ∘ Ψ t)) 0 + fderiv ℝ (V t) 0 ∧
      traceless (Core.observe α q Ψ V t) := by
  obtain ⟨hs,hc⟩ := r.flow.transported ht r.launch.seed.smooth r.launch.compact
  obtain ⟨hk,htr⟩ := compact_velocity ha hu hs hc
  rw [Core.observe, fderiv_add ((hk.differentiable (by simp)) 0) (hV.differentiable t ht)]
  refine ⟨rfl,?_⟩
  have he := hV.free t ht
  let M := fderiv ℝ (Local.K α (q ∘ Ψ t)) 0
  let N := fderiv ℝ (V t) 0
  change (M (1,0)).1 + (N (1,0)).1 + ((M (0,1)).2 + (N (0,1)).2) = 0
  unfold traceless at htr he
  dsimp only [M,N]
  linarith only [htr,he]

/-- The plateau removes any inner cutoff which is one outside the
disk of radius twice the first radius. The integral is absolute. -/
theorem observed_integral (ha : 0 < α) (hu : α < 1) (hV : Strain δ (time L) V)
    (ht : t ∈ full L) (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q (Ψ t z) = 1)
    {ξ : Field} (hξ : ∀ z, 1/8 ≤ Kernel.radius z → ξ z = 1) :
    Integrable (fun z => ((q (Ψ t z)-1) * ξ z) • fderiv ℝ (Local.pointKernel α) (-z)) ∧
    Core.observe α q Ψ V t = fderiv ℝ (V t) 0 +
      ∫ z, ((q (Ψ t z)-1) * ξ z) • fderiv ℝ (Local.pointKernel α) (-z) := by
  obtain ⟨hs,hc⟩ := r.flow.transported ht r.launch.seed.smooth r.launch.compact
  have hb : ∀ z, (q ∘ Ψ t) z ∈ Icc (0:ℝ) 1 := fun z => r.launch.seed.range _
  have hid : (fun z => ((q (Ψ t z)-1) * ξ z) • fderiv ℝ (Local.pointKernel α) (-z)) =
      moment α 0 (q ∘ Ψ t) := by
    funext z
    rw [Recovery.pointKernel_eq,plane_eq,moment,Function.comp_apply]
    rcases le_total (1/8) (Kernel.radius z) with hz|hz
    · rw [hξ z hz,mul_one]
    · rw [hp z ((Kernel.norm_le_radius z).trans hz),sub_self,zero_mul]
  obtain ⟨K,hK⟩ := SlabKernel.bounds α
  rw [hid,(r.observe ha hu hV ht).1,add_comm]
  refine ⟨hK.integrable_defect ha hs.continuous.measurable hb hp le_rfl,?_⟩
  rw [Recovery.Old.K_derivative ha hu (by norm_num : (0:ℝ) < 1/16) hs.continuous hc hb
    (fun z hz => hp z ((Kernel.norm_le_radius z).trans (by linarith)))]
  simp only [plane_eq,zero_sub]
  rfl

theorem estimated (ha : 0 < α) (hu : α < 1) (k : RelativeControl α C)
    (m : Motion α A L W) (hA : 0 < A) (b : Budget C A 1 L δ)
    (hV : Strain δ (time L) V) (ht : t ∈ full L) :
    ‖Core.observe α q Ψ V t - matrix α W t‖ ≤ error L / 2 := by
  have hsize := width_large k.positive r.flow.positive.le
  have hctrl := k.gradient (by linarith : 1 ≤ width C (time L))
    (mul_pos (gain_pos _ _ _) b.positive).le (r.confined k t ht) ((m.layer t ht).mono hsize)
    (r.close k m hA ht) (r.plateau k m hA b ht) (m.plateau t ht)
  rw [(r.observe ha hu hV ht).1,add_sub_right_comm,matrix]
  refine (norm_add_le _ _).trans ?_
  have he : 0 < error L := Real.exp_pos _
  linarith only [hctrl,hV.size b.positive.le ht,b.observe,he]

end Journey

/-- This bound is uniform in the horizontal window, the external
analytic constant, and the duration of the slab. -/
theorem relative_rate (ha : 0 < α) (hu : α < 1) (k : RelativeControl α C) :
    ∃ N : ℝ, 0 < N ∧
      ∀ {A L δ : ℝ} {q : Field} {W : Path} {v Φ Ψ V : Velocity},
        Journey α δ (time L) q (W 0) v Φ Ψ → Motion α A L W → 0 < A →
        Budget C A 1 L δ → Strain δ (time L) V →
        ∀ t ∈ full L, ∀ s ∈ full L,
          ‖Core.observe α q Ψ V t - Core.observe α q Ψ V s‖ ≤ (N+1) * |t-s| := by
  obtain ⟨M,hM,hm⟩ := Recovery.Time.single_motion ha hu
  have hv := speedBound_pos k.positive
  refine ⟨M * speedBound C * (1/16 : ℝ) ^ (-α), by positivity, ?_⟩
  intro A L δ q W v Φ Ψ V r m hA b hV t ht s hs
  rw [(r.observe ha hu hV ht).1,(r.observe ha hu hV hs).1,add_sub_add_comm,add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hV.rate t ht s hs))
  refine hm (r := fun _ => 1/16) r.flow hv.le (by positivity)
    (fun _ _ => ⟨by norm_num,le_rfl⟩) r.launch.seed.smooth.continuous r.launch.compact
    r.launch.seed.range ?_ (fun _ ht => r.far_speed k m hA b ht) t ht s hs
  intro u hu z hz
  exact r.plateau k m hA b hu z ((Kernel.norm_le_radius z).trans (by linarith))

variable {c f : ℝ}

/-- Conclusions on the entire time interval, including recovery of
the matrix with an arbitrary inner cutoff and the rate of the error. -/
structure RelativeResult (α c A L f : ℝ) (W : Path) (q : Field) (Ψ V : Velocity) : Prop where
  plateau : ∀ t ∈ full L, ∀ z : Point, ‖z‖ ≤ 3/16 → q (Ψ t z) = 1
  integral : ∀ t ∈ full L, ∀ ξ : Field, (∀ z, 1/8 ≤ Kernel.radius z → ξ z = 1) →
    Integrable (fun z => ((q (Ψ t z)-1) * ξ z) • fderiv ℝ (Local.pointKernel α) (-z)) ∧
    Core.observe α q Ψ V t = fderiv ℝ (V t) 0 +
      ∫ z, ((q (Ψ t z)-1) * ξ z) • fderiv ℝ (Local.pointKernel α) (-z)
  trace : ∀ t ∈ full L, traceless (Core.observe α q Ψ V t)
  size : ∀ t ∈ full L, ‖Core.observe α q Ψ V t - matrix α W t‖ ≤ error L / 2
  rate : ∀ t ∈ full L, ∀ s ∈ full L,
    ‖(Core.observe α q Ψ V - matrix α W) t -
      (Core.observe α q Ψ V - matrix α W) s‖ ≤ L * |t-s|
  stretch : ∀ τ ≤ (1/2 : ℝ), FirstStretch.Data c A f τ L (matrix α W)
    (Core.observe α q Ψ V - matrix α W)

/-- All flows satisfying the error bounds. The perturbation need not
have any prescribed derivative or parity, or even vanish at the origin. -/
def Stable (α c A L f δ : ℝ) (W : Path) (q : Field) : Prop :=
  ∀ v Φ Ψ V w : Velocity, Core.Motion (time L) v Φ Ψ → Strain δ (time L) V →
    (∀ t ∈ full L, ∀ z, ‖w t z‖ ≤ δ) →
    (∀ t ∈ full L, v t = Core.relativeK α (q ∘ Ψ t) + V t + w t) →
    RelativeResult α c A L f W q Ψ V

/-- The first-strip proposition, with the common budget for the two
small fields chosen as the reciprocal of the horizontal radius. -/
theorem moving_seed (ha : 0 < α) (hu : α < 1) :
    ∃ c A lo hi : ℝ, 0 < c ∧ c ≤ A ∧ 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
      ∃ f ∈ Icc lo hi, ∃ W : Path, ReferenceWave α c A L f W ∧
        ∀ᶠ R : ℝ in atTop, ∃ q : Field, Launch R⁻¹ q (W 0) ∧ Stable α c A L f R⁻¹ W q := by
  obtain ⟨C,k⟩ := relative_control ha hu
  obtain ⟨N,hN,hrate⟩ := relative_rate ha hu k
  obtain ⟨c,A,lo,hi,hc,hA,hlo,hhi,hW⟩ := reference_wave ha hu
  have hpos := hc.trans_le hA
  refine ⟨c,A,lo,hi,hc,hA,hlo,hhi,?_⟩
  filter_upwards [hW,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N+1+A)] with L hw hL hlarge
  obtain ⟨f,hf,W,h⟩ := hw
  have m := h.toWaveControl.toMotion
  have hl := zero_lt_one.trans_le hL
  have hb : ∀ᶠ R : ℝ in atTop, Budget C A 1 L R⁻¹ :=
    tendsto_inv_atTop_nhdsGT_zero.eventually (budget C A 1 hl)
  refine ⟨f,hf,W,h,?_⟩
  filter_upwards [hb] with R b
  obtain ⟨q,hq⟩ := m.launch hl b.positive b.half
  refine ⟨q,hq,?_⟩
  intro v Φ Ψ V w hφ hV hw hv
  have r := hq.journey hφ hV.small hw hv
  have ht := fun t (ht : t ∈ full L) => (r.observe ha hu hV ht).2
  have he := fun t (ht : t ∈ full L) => r.estimated ha hu k m hpos b hV ht
  have hm := hrate r m hpos b hV
  have hB : FirstMatrix.Result c A L f (matrix α W) := h.exact_matrix
  have hreg := smooth_rate hB.derivative
  refine ⟨fun _ ht => r.plateau_wide k m hpos b ht,?_,ht,he,?_,?_⟩
  · intro t ht ξ hξ
    exact r.observed_integral ha hu hV ht (r.plateau k m hpos b ht) hξ
  · intro t ht s hs
    have hfreq : freq L ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hm t ht s hs) (hreg t ht s hs)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_right (mul_le_of_le_one_right hpos.le hfreq) _).trans hlarge) (abs_nonneg _)
  · intro τ hτ
    exact stretch_input hL hτ hpos hN.le hlarge (hB.prediction hl τ hpos.le le_rfl le_rfl)
      hB.trace ht hreg hm he

/-- The same seed and choice of budget work for every exterior
analytic constant and every admissible stretching horizon. -/
theorem relative_statement (ha : 0 < α) (hu : α < 1) : Core.General.SeedStatement α := by
  obtain ⟨c,A,lo,hi,hc,hA,hlo,hhi,hw⟩ := moving_seed ha hu
  refine ⟨c,A,lo,hi,1/2,1/16,hc,hA,hlo,hhi,by norm_num,by norm_num,le_rfl,?_⟩
  intro τ hτ D _
  filter_upwards [hw] with L hL
  obtain ⟨f,hf,W,_,hR⟩ := hL
  obtain ⟨R,q,hq,hs⟩ := hR.exists
  have hδ : R⁻¹ ≤ 1 := hq.small.trans (by norm_num)
  refine ⟨R⁻¹,R⁻¹,hq.positive,hδ,hq.positive,⟨2 * (R⁻¹)⁻¹,q,f,matrix α W,hq.seed,hf,?_⟩⟩
  intro v Φ Ψ V w hφ hV hw hv
  have h := hs v Φ Ψ V w hφ (Strain.background hδ hV) hw hv
  exact ⟨h.stretch τ hτ.2, fun t ht z hz => h.plateau t ht z (hz.trans (by norm_num))⟩

/-- The same wave works in an odd velocity field, with no loss of
horizon, frequency bounds, plateau radius or error tolerance. -/
theorem even_of_general (h : Core.General.SeedStatement α) : Core.SeedStatement α := by
  obtain ⟨c,A,lo,hi,τ₀,γ,hc,hA,hlo,hhi,hτ,hγ,hγ',hp⟩ := h
  refine ⟨c,A,lo,hi,τ₀,γ,hc,hA,hlo,hhi,hτ,hγ,hγ',?_⟩
  intro τ hτ D hD
  filter_upwards [hp τ hτ D hD] with L hL
  obtain ⟨η,ε,hη,hu,hε,⟨p⟩⟩ := hL
  refine ⟨η,ε,hη,hu,hε,⟨p.R,p.q,p.f,p.A,p.seed,p.frequency,?_⟩⟩
  intro v Φ Ψ V w hφ hV hw hv
  apply p.valid v Φ Ψ V w hφ.toMotion ⟨hV.smooth,hV.free,hV.small,hV.rate,hV.analytic⟩ hw
  intro t ht
  have he (z : Point) : (p.q ∘ Ψ t) (-z) = (p.q ∘ Ψ t) z := by
    have ho : Ψ t (-z) = -(Ψ t z) := by
      apply (hφ.left t ht).injective
      rw [hφ.right t ht,hφ.forward_odd t ht,hφ.right t ht]
    simp only [Function.comp_apply,ho,p.seed.even]
  have hh : Core.relativeK α (p.q ∘ Ψ t) = Local.K α (p.q ∘ Ψ t) := by
    funext z
    rw [Core.relativeK,Recovery.K_even_zero α he,sub_zero]
  rw [hh,hv t ht]

end Gsqg.Plane.Seed
