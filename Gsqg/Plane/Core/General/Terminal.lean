module

public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Core.General.Compact
public import Gsqg.Plane.Core.General.Terminal.Continuity
public import Gsqg.Plane.Core.General.Terminal.Formula
public import Gsqg.Plane.Core.Terminal.Integral

/-!
# Observation estimates for a planar scene in material coordinates

The continuous paths used in the stage recursion and the bounded
sequence used at the terminal time are the same physical matrices.
-/

@[expose] public section
noncomputable section

/-! ## Joint continuity

Each wave has its own common disk on the compact parameter space.
We sum the corresponding continuous gradients at each fixed level.
-/

open Set Function Metric Filter TopologicalSpace
open scoped Topology

namespace Gsqg.Plane.Core.Plan.Ready

open General (Space)

private theorem continuous_path_slice {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {I : Set ℝ} (m : X → ℝ → Y)
    (h : Continuous fun y : X × I => m y.1 y.2) (x : X) : ContinuousOn (m x) I := by
  have hp : Continuous fun t : I => (x,t) := continuous_const.prodMk continuous_id
  have hc := h.comp hp
  exact continuousOn_iff_continuous_domRestrict.mpr hc

variable {p : Plan} {a : StripSpace.Parameters} {R σ C η T : ℝ} {q : Field}
  {f : Space p a → Field} (hr : p.Ready a)
include hr

theorem height_continuous (σ : ℝ) (i : ℕ) :
    Continuous fun x : Space p a => General.height σ x i := by
  cases i with
  | zero =>
    change Continuous (fun _ : Space p a => σ ^ (-a.α))
    exact continuous_const
  | succ n => exact hr.amplitude_continuous n

theorem wave_plateau_common (hq : Seed R q) (σ : ℝ) (i : ℕ) :
    ∀ᶠ z in 𝓝 (0 : Point), ∀ x : Space p a, General.wave q σ x i z = 1 := by
  cases i with
  | zero =>
    have ht : Tendsto (fun z : Point => σ • z) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.const_smul σ).tendsto (0 : Point)
    filter_upwards [ht.eventually hq.plateau] with z hz
    exact fun _ => hz
  | succ n =>
    have h₁ := mul_pos (by norm_num : (0 : ℝ) < 1/2)
      (Plateau.horizontal_pos a.α (a.L n))
    have h₂ := mul_pos (by norm_num : (0 : ℝ) < 3/4)
      (show 0 < a.width n from Real.exp_pos _)
    filter_upwards [closedBall_mem_nhds 0 (lt_min h₁ h₂)] with z hz
    obtain ⟨hX,hY⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hz)
    exact fun x => hr.packet_one x n z ((norm_fst_le z).trans hX) ((norm_snd_le z).trans hY)

variable (hq : Seed R q) (hσ : 0 < σ) (F : General.Family (X := Space p a) a.α C η T f)
include hq hσ

theorem wave_gradient_continuous (i : ℕ) :
    Continuous fun y : Space p a × Icc (0 : ℝ) T =>
      fderiv ℝ (Local.K a.α (General.wave q σ y.1 i ∘ F.Ψ y.1 y.2)) 0 := by
  let : MetrizableSpace (Space p a) := hr.metrizable_space
  let : CompactSpace (Space p a) := hr.compact_space
  exact F.plateau_gradient_continuous hr.box.αpos hr.box.αlt
    (u := fun x => General.wave q σ x i)
    (hr.wave_continuous hq σ i) (fun x => hr.wave_compact hq hσ x i)
    (fun x => hr.wave_range hq σ x i) (hr.wave_plateau_common hq σ i)

/-- Joint continuity at every fixed finite level, before any recovery
of the quantitative radii. -/
theorem observe_continuous (n : ℕ) :
    Continuous fun y : Space p a × Icc (0 : ℝ) T =>
      observe a.α (General.prefixField q σ y.1 n) (F.Ψ y.1) (F.V y.1) y.2 := by
  have hs : Continuous fun y : Space p a × Icc (0 : ℝ) T =>
      ∑ i ∈ Finset.range (n+1), General.height σ y.1 i •
        fderiv ℝ (Local.K a.α (General.wave q σ y.1 i ∘ F.Ψ y.1 y.2)) 0 :=
    continuous_finsetSum _ fun i _ => ((hr.height_continuous σ i).comp continuous_fst).smul
      (hr.wave_gradient_continuous hq hσ F i)
  exact (F.continuous_DV.add hs).congr fun y =>
    (hr.observe_sum hq hσ y.1 n (F.flow y.1) (F.background y.1) y.2.property).symm

theorem observe_on (x : Space p a) (n : ℕ) :
    ContinuousOn (observe a.α (General.prefixField q σ x n) (F.Ψ x) (F.V x)) (Icc 0 T) :=
  continuous_path_slice (I := Icc 0 T)
    (fun y : Space p a => observe a.α (General.prefixField q σ y n) (F.Ψ y) (F.V y))
    (hr.observe_continuous hq hσ F n) x

end Gsqg.Plane.Core.Plan.Ready

/-! ## Centered integral over a recovered prefix

On the last recovered disk the transported scalar attains the sum
of all the wave heights. The integral below is therefore independent
of the cutoff on that disk.
-/

open Set Function MeasureTheory

namespace Gsqg.Plane.Core

variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {R σ C η t : ℝ}
  {x : General.Space p a} {n : ℕ} {r : ℕ → ℝ → ℝ} {v Φ Ψ V : Velocity}

namespace General.Plateaux

variable (P : Plateaux q σ x Ψ n r) (ht : t ∈ p.I)
include P ht

/-- The central value is fixed by the recovered plateaux alone. -/
theorem value {z : Point} (hz : Kernel.radius z ≤ 2 * r n t) :
    prefixField q σ x n (Ψ t z) = ∑ i ∈ Finset.range (n+1), height σ x i := by
  rw [prefixField_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := hz.trans (mul_le_mul_of_nonneg_left (P.ordered i hi' t ht) (by norm_num))
  rw [P.plateau i hi' _ ht _ h,mul_one]

theorem center :
    prefixField q σ x n (Ψ t 0) = ∑ i ∈ Finset.range (n+1), height σ x i := by
  apply P.value ht
  simpa [Kernel.radius] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (P.pos n le_rfl t ht).le

theorem constant {z : Point} (hz : Kernel.radius z ≤ 2 * r n t) :
    prefixField q σ x n (Ψ t z) = prefixField q σ x n (Ψ t 0) :=
  (P.value ht hz).trans (P.center ht).symm

end General.Plateaux

/-- Every cutoff that is one outside the last recovered disk produces
the actual matrix, with an absolutely convergent integral. -/
theorem Plan.Ready.observe_cutoff (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ)
    (hf : Motion p.T v Φ Ψ) (hV : General.Background C η p.T V)
    (P : General.Plateaux q σ x Ψ n r) (ht : t ∈ p.I)
    (χ : Field) (hχ : ∀ z, 2 * r n t ≤ Kernel.radius z → χ z = 1) :
    let u := General.prefixField q σ x n ∘ Ψ t
    let g := fun z => (χ z * (u z - u 0)) • fderiv ℝ (HeatAnalytic.plane a.α) (0-z)
    Integrable g ∧
      observe a.α (General.prefixField q σ x n) Ψ V t = fderiv ℝ (V t) 0 + ∫ z, g z := by
  let u := General.prefixField q σ x n ∘ Ψ t
  have h₀ : 0 < u 0 := by
    change 0 < General.prefixField q σ x n (Ψ t 0)
    rw [P.center ht]
    exact Finset.sum_pos (fun i _ => hr.height_pos hσ x i)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hu (z : Point) : u z ∈ Icc (0 : ℝ) (u 0) := by
    change General.prefixField q σ x n (Ψ t z) ∈ Icc (0 : ℝ)
      (General.prefixField q σ x n (Ψ t 0))
    rw [P.center ht,General.prefixField_sum]
    refine ⟨Finset.sum_nonneg fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩
    · exact mul_nonneg (hr.height_pos hσ x i).le (hr.wave_range hq σ x i _).1
    · exact mul_le_of_le_one_right (hr.height_pos hσ x i).le (hr.wave_range hq σ x i _).2
  obtain ⟨hs,hc⟩ := hr.prefix_transported hq hσ x n hf ht
  obtain ⟨hi,he⟩ := Terminal.K_centered hr.box.αpos hr.box.αlt (P.pos n le_rfl t ht)
    hs hc h₀ hu (fun z hz => P.constant ht hz.le)
  have ha (z : Point) : χ z * (u z - u 0) = u z - u 0 := by
    rcases le_total (Kernel.radius z) (2 * r n t) with hz|hz
    · rw [show u z = u 0 from P.constant ht hz,sub_self,mul_zero]
    · rw [hχ z hz,one_mul]
  have ha' (z : Point) :
      χ z * ((General.prefixField q σ x n ∘ Ψ t) z - (General.prefixField q σ x n ∘ Ψ t) 0) =
        (General.prefixField q σ x n ∘ Ψ t) z - (General.prefixField q σ x n ∘ Ψ t) 0 := ha z
  dsimp only
  simp only [ha']
  refine ⟨hi,?_⟩
  rw [hr.observe_add hq hσ x n hf hV ht]
  exact congrArg (fderiv ℝ (V t) 0 + ·) he

end Gsqg.Plane.Core

/-! ## Physical matrix paths -/

namespace Gsqg.Plane.Core.General.Scene

variable {p : Plan} {a : StripSpace.Parameters} (d : Scene p a) (hr : p.Ready a)
include hr

theorem jointM : d.JointM :=
  fun n => hr.observe_continuous d.seed d.scale d.family n

theorem bounded (x : Space p a) : ∃ B : ℝ, ∀ n, ‖d.M n x p.T‖ ≤ B :=
  hr.terminal d.seed d.scale x (d.family.flow x) (d.family.background x)

/-- Once the nested sets have supplied one common trial, the lower
bound from the recovered frames contradicts that trial's own bound. -/
theorem no_uniform_growth (x : Space p a) {κ : ℝ} (hk : 0 < κ) :
    ¬ ∀ n, κ * Scales.H p.b n ≤ ‖d.M n x p.T‖ :=
  fun hg => Scales.no_uniform_bound hr.large hk hg (d.bounded hr x)

end Gsqg.Plane.Core.General.Scene
