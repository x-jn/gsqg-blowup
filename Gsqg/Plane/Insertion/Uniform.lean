module

public import Gsqg.Plane.Local.DriftScale
public import Gsqg.Plane.Exterior.GeneralInterface
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Uniform bounds on full families of profiles

The admissible length and all the profile seminorm bounds can be fixed
independently of the speed. In particular there is no dependence of the
velocity estimate for the drift on a subsequently chosen length.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Pointwise

namespace Gsqg.Plane.Insertion

open Spatial

variable {α R ε δ N B : ℝ} {p : Bool} {f q : Data}

/-- Collect the cut-out background oscillations over the two scales. -/
def oscillations (α : ℝ) (χ f : Data) : Set Data :=
  {v | ∃ N δ : ℝ, 1 ≤ N ∧ 0 < δ ∧ δ ≤ 1 ∧ v = flatten α N χ f δ}

theorem oscillations_bounded (hu : α < 1) (χ f : Data) :
    Bornology.IsVonNBounded ℝ (oscillations α χ f) := by
  rw [(schwartz_withSeminorms ℝ E ℝ).isVonNBounded_iff_seminorm_bounded]
  rintro ⟨k,n⟩
  let J := Finset.Icc 1 (n+1)
  let M := ∑ i ∈ J, SchwartzMap.seminorm ℝ 0 i f
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hw := windowCost_nonneg χ k n
  refine ⟨M * windowCost χ k n + 1,by positivity,?_⟩
  rintro _ ⟨N,δ,hN,hd,hle,rfl⟩
  change SchwartzMap.seminorm ℝ k n (flatten α N χ f δ) < _
  rw [flatten_pos hd]
  refine (window_bound χ _ k n hM ?_).trans_lt (lt_add_one _)
  intro i hi x
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hn := one_pos.trans_le hN
  rw [background_jet α hn, norm_smul, Real.norm_of_nonneg (by positivity)]
  have ht : δ ^ ((i : ℝ) - α) / N ≤ 1 :=
    (div_le_self (by positivity) hN).trans
      (Real.rpow_le_one hd.le hle (sub_nonneg.mpr (hu.le.trans hi₁)))
  refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
  refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f i _).trans ?_
  exact Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 j f)
    (fun _ _ => apply_nonneg _ _) hi

theorem raw_bounded (hu : α < 1) (hR : 0 < R) (f : Data)
    {W : Set Data} (hW : IsCompact W) :
    ∃ Z : Set Data, Bornology.IsVonNBounded ℝ Z ∧
      ∀ N : ℝ, 1 ≤ N → ∀ δ ∈ Ioc (0:ℝ) 1, ∀ w ∈ W, raw α N hR f δ w ∈ Z := by
  refine ⟨_,(hW.isVonNBounded ℝ).sub (oscillations_bounded hu (cutoff hR) f),?_⟩
  intro N hn δ hd w hw
  exact ⟨w,hw,_,⟨N,δ,hn,hd.1,hd.2,rfl⟩,rfl⟩

/-- Simultaneously bound mass, the H² norm and the two lowest classical jets. -/
theorem mass_size {W : Set Data} (hw : Bornology.IsVonNBounded ℝ W) :
    ∃ D : ℝ, 0 < D ∧ ∀ q ∈ W,
      Small 2 D q ∧ TwoJets D q ∧ (∫ y, ‖q y‖) ≤ D := by
  have hh := (schwartz_withSeminorms ℝ E ℝ).isVonNBounded_iff_seminorm_bounded.mp hw
  obtain ⟨U,hU,hu⟩ := hh (0,0)
  obtain ⟨V,hV,hv⟩ := hh (0,1)
  obtain ⟨H,hH⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hw.image (hsMap 2))
  let L : Data →L[ℝ] Lp ℝ 1 (volume : Measure E) := SchwartzMap.toLpCLM ℝ ℝ 1 volume
  obtain ⟨M,hM⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (hw.image L)
  refine ⟨U + V + |H| + |M|,by positivity,?_⟩
  intro q hq
  refine ⟨small_iff.mpr ?_,?_,?_⟩
  · have hle := hH _ (mem_image_of_mem _ hq)
    linarith [le_abs_self H, abs_nonneg M]
  · intro i hi x
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q i x).trans ?_
    have hu' : SchwartzMap.seminorm ℝ 0 0 q < U := hu _ hq
    have hv' : SchwartzMap.seminorm ℝ 0 1 q < V := hv _ hq
    interval_cases i <;> linarith [abs_nonneg H, abs_nonneg M]
  · rw [← SchwartzMap.norm_toLp_one]
    refine (hM _ (mem_image_of_mem _ hq)).trans ?_
    linarith [le_abs_self M, abs_nonneg H]

/-- The condition for one exterior component. -/
def Admissible (p : Bool) (α R ε : ℝ) (g : Data) : Prop :=
  Parity p g ∧ Exterior.General.Ready α R ε g

theorem Admissible.central {g : Data} (h : Admissible true α R ε g) :
    Exterior.Ready α R ε g := ⟨h.1 rfl,h.2.plateau,h.2.small⟩

theorem admissible_correction {u v : Data} (α : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hu : Parity p u) (hv : Parity p v) (he : ∀ z : E, ‖z‖ ≤ 5*R → v z = u z)
    (hj : ∀ i : ℕ, i ≤ 1 → ∀ z : E,
      ‖iteratedFDeriv ℝ i ((v-u : Data) : E → ℝ) z‖ ≤ ε) :
    Admissible p α R ε (v-u) := by
  have hz (z : E) (h : ‖z‖ ≤ 5 * R) : (v-u : Data) z = 0 := sub_eq_zero.mpr (he z h)
  have hz0 := hz 0 (by rw [norm_zero]; positivity)
  refine ⟨fun h => central_sub (hv h) (hu h),
    fun z h => (hz z h).trans hz0.symm, ε, ε, hε, hε, ?_, ?_, ?_⟩
  · intro z
    rw [hz0, sub_zero]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hj 0 (by decide) z
  · intro z
    simpa only [norm_iteratedFDeriv_one] using hj 1 le_rfl z
  · rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_one]

theorem admissible_background (α : ℝ) (hR : 0 < R) (hε : 0 < ε) (hf : Parity p f) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 →
      Admissible p α R ε (flatPart α N hδ (cutoff hR) f) := by
  let p := fun i => SchwartzMap.seminorm ℝ 0 i f
  have hp (i : ℕ) : 0 ≤ p i := apply_nonneg _ _
  let B := (1 + p 0) + p 1 + p 2
  have hB : 0 < B := by unfold B; linarith [hp 0,hp 1,hp 2]
  have hB0 : p 0 ≤ B := by unfold B; linarith [hp 1,hp 2]
  have hb : ∀ i ∈ Finset.Icc 1 2, p i ≤ B := by
    intro i hi
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> unfold B <;> linarith [hp 0,hp 1,hp 2]
  let C := (2 + windowCost (cutoff hR) 0 1) * B
  have hC : 0 < C := mul_pos (by linarith [windowCost_nonneg (cutoff hR) 0 1]) hB
  filter_upwards [eventually_gt_atTop (C / ε)] with N hlarge
  have hN := (div_pos hC hε).trans hlarge
  intro δ hδ hd
  refine ⟨?_,?_,?_⟩
  · intro hp
    have hg := bg_central α hN hδ (hf hp)
    exact central_sub hg (window_central (cutoff_central hR) hg)
  · intro z hz
    apply sub_eq_zero.mp
    rw [flatPart_osc, cutoff_unit hR hz, sub_self, mul_zero]
  · refine ⟨C / (N * δ ^ α), δ * (C / (N * δ ^ α)), by positivity, by positivity,
       flatPart_amplitude α hN hδ hR f hB hB0,
       flatPart_derivative α hN hδ hd _ f hB hb, ?_⟩
    rw [strain_factor α hN hδ hC]
    exact (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hlarge).le)

end Gsqg.Plane.Insertion
