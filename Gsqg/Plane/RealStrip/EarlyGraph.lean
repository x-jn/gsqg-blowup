module

public import Gsqg.EarlyGraph
public import Gsqg.Plane.RealStrip.Graph

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.EarlyGraph

open Set Filter Topology MeasureTheory
open EarlyKernel (Domain)
open EarlyTensor EarlyHigher Gsqg.EarlyFinal EarlyNumerics Gsqg.EarlyVertical
open Gsqg.EarlyTrace (onTime)
open LevelVelocity (slice transport)
open LevelGraph (W cylinder bands Admissible)
open LevelComparison (domain rescale)
open Partials (mixed)
open StripTimes
open Gsqg.EarlyGraph (region region_open cutoff cutoff_smooth cutoff_off cut_off cutoff_bounds
  cost rough cutoff_one)

variable {m n : ℕ} {P : Weighted.Front} {α κ l C H D E C₆ c c₁ T B : ℝ}
  {I : Set ℝ} {lam ν χ r : ℝ → ℝ} {g : Point → Point}
  {η : Point → ℝ} {V F : Domain T → Point}
  {Z Y : LevelGraph.Point → ℝ} {ρ : ℝ → ℝ}

/-- Uniform hypotheses on the slow graph. Its spatial bounds suffice
for the joint jet estimate, using one more bounded spatial order. -/
structure Slow (m : ℕ) (P : Weighted.Front) (l H : ℝ) (I : Set ℝ)
    (Y : LevelGraph.Point → ℝ) (lam ν χ r : ℝ → ℝ)
    (g : Point → Point) (V : Domain T → Point) : Prop where
  sub : Icc 0 T ⊆ I
  regular : UniqueDiffOn ℝ I
  admissible : Admissible P.ε I (Weighted.p P) Y
  initial : ∀ x, ∀ y ∈ bands P.ε, Y ((0,x),y) = 0
  slices : ∀ t : Time T, ContDiffOn ℝ (m+2:ℕ) (rescale Y t (lam t)) (domain P.ε)
  size : ∀ t : Time T, ∀ i j : ℕ, i+j ≤ m+2 → ∀ z ∈ interior (domain P.ε),
    |mixed i j (rescale Y t (lam t)) z| ≤ H*epsilon l^3
  smooth : ContDiffOn ℝ 1 (W (Weighted.p P) lam Y) (cylinder I)
  equation : ∀ t : Time T, ∀ x : Point,
    let w := W (Weighted.p P) lam Y
    transport I w (χ t) (r t)
      (ν t • Kernel.convolve g (slice w t) x + V (t,x)) t x.1 x.2 = 0

theorem Slow.profile (h : Slow m P l H I Y lam ν χ r g V) (t : Time T) :
    Profile (onTime (W (Weighted.p P) lam Y)) t (85/100) (115/100) := by
  intro x
  obtain ⟨hr,h₁,h₀⟩ := front_bounds (lam := lam) h.admissible h.regular
    (h.sub t.property) x.1 x.2
  exact ⟨hr,fun hx => h₁ (by linarith),fun hx => h₀ (by linarith)⟩

/-- Terminal perturbation in unscaled horizontal coordinates. -/
structure Late (m : ℕ) (P : Weighted.Front) (l T D C₆ c : ℝ) (I : Set ℝ)
    (Z Y : LevelGraph.Point → ℝ) : Prop where
  mem : T ∈ I
  regular : UniqueDiffOn ℝ I
  admissible : Admissible P.ε I (Weighted.p P) Z
  smooth : ContDiffOn ℝ m (rescale Z T 1 - rescale Y T 1) (domain P.ε)
  size : ∀ i j : ℕ, i+j ≤ m → ∀ z ∈ interior (domain P.ε),
    |mixed i j (rescale Z T 1 - rescale Y T 1) z| ≤ q l ^ D * LevelComparison.errorWeight c C₆ l

/-- Jet bounds for the two cutoff exterior fields on the full plane. -/
structure Exterior (m : ℕ) (α l E c₁ : ℝ) (η : Point → ℝ)
    (V F : Domain T → Point) : Prop where
  cutoff : ∀ x : Point, |x.2| ∈ Icc (7/10:ℝ) (13/10) → η x = 1
  exterior : BddJet m (epsilon l) (cut η V + cut η F)
  perturbation : BddJet m
    (E * (Real.exp (α/100*Real.sqrt l)*q l^1000) * Real.exp (-(c₁*nextScale l))) (cut η F)

/-- Local estimates on the open vertical bands supplied by the exterior
field construction. Only the values are required to be jointly continuous. -/
structure BandField (m : ℕ) (K : ℝ) (V : Domain T → Point) : Prop where
  cont : ContinuousOn V {p | p.2 ∈ region}
  bounds : ∀ t : Time T, LevelComparison.Bounded region (m+1) K (fun x => V (t,x))

variable {A K : ℝ}

theorem BandField.joint (h : BandField m K V) : Continuous (cut cutoff V) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.2 ∈ region
  · have hv := h.cont.continuousAt
      ((region_open.preimage continuous_snd).mem_nhds (show p ∈ Prod.snd ⁻¹' region from hp))
    exact (cutoff_smooth.continuous.comp continuous_snd).continuousAt.smul hv
  · refine continuousAt_const.congr (f := fun _ => (0:Point)) ?_
    filter_upwards [(continuous_snd.tendsto p).eventually (cutoff_off p.2 hp)] with q hq
    change 0 = cutoff q.2 • V q
    rw [show cutoff q.2 = 0 from hq,zero_smul]

theorem BandField.slice (h : BandField m K V) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hbound : ∀ i ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ i cutoff x‖ ≤ A)
    (t : Time T) :
    LevelComparison.Bounded univ (m+1) (2^(m+1)*A*K) (fun y => cut cutoff V (t,y)) := by
  have hc : ContDiffOn ℝ (m+1:ℕ) cutoff region := (cutoff_smooth.of_le (by simp)).contDiffOn
  have hh := hc.smul (h.bounds t).reg
  refine ⟨?_,?_⟩
  · apply ContDiff.contDiffOn
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ region
    · exact hh.contDiffAt (region_open.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (cut_off V t x hx)
  · intro k hk x _
    rw [iteratedFDerivWithin_univ]
    by_cases hx : x ∈ region
    · have hi := norm_iteratedFDerivWithin_smul_le hc (h.bounds t).reg
        region_open.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
      rw [iteratedFDerivWithin_of_isOpen _ region_open hx] at hi
      refine hi.trans (le_trans (b := 2^k*A*K) ?_ ?_)
      · rw [show (2:ℝ)^k = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) by
          rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat],
          Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [iteratedFDerivWithin_of_isOpen _ region_open hx]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hbound i (by omega) x) (by positivity))
          ((h.bounds t).bound (k-i) (by omega) x hx) (norm_nonneg _) (by positivity)
      · gcongr; norm_num
    · rw [((cut_off V t x hx).iteratedFDeriv ℝ k).eq_of_nhds]
      cases k with
      | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
      | succ k => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

theorem BandField.jet (h : BandField m K V) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hbound : ∀ i ≤ m+1, ∀ x, ‖iteratedFDeriv ℝ i cutoff x‖ ≤ A) :
    BddJet m (2^(m+1)*A*K) (cut cutoff V) :=
  Gsqg.EarlyTrace.joint_jet h.joint (by positivity)
    (fun t => (h.slice hK hA hbound t).early T)

open Real

/-- From the separated derivative estimates of Lemma 5.4 to the
global cutoff fields of Lemma 5.10. The rough component is never
evaluated close to the source, even when differentiating the cutoff. -/
theorem of_bands (m : ℕ) (hα : 0 < α) (hc : 0 < c₁)
    (hC : 0 ≤ C) (D : ℝ) (hE : 0 ≤ E) :
    ∃ E' : ℝ, 0 ≤ E' ∧ ∀ᶠ l : ℝ in atTop, ∀ {T : ℝ} (V F : Domain T → Point),
      BandField m (Gsqg.EarlyGraph.coarse α l C D) V → BandField m (rough α l E c₁) F →
      Exterior m α l E' c₁ cutoff V F := by
  obtain ⟨A,hA,hb⟩ := cutoff_bounds (m+1)
  let K := 2^(m+1)*A
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K*E,mul_nonneg hK hE,?_⟩
  filter_upwards [cost hα hc (K*C) D (K*E)] with l hl
  intro T V F hV hF
  have hq := q_pos l
  have hv := hV.jet (by unfold Gsqg.EarlyGraph.coarse; positivity) hA hb
  have hf := hF.jet (by unfold rough; positivity) hA hb
  have h₁ : K*Gsqg.EarlyGraph.coarse α l C D = Gsqg.EarlyGraph.coarse α l (K*C) D := by unfold Gsqg.EarlyGraph.coarse; ring
  have h₂ : K*rough α l E c₁ = rough α l (K*E) c₁ := by unfold rough; ring
  change BddJet m (K*Gsqg.EarlyGraph.coarse α l C D) (cut cutoff V) at hv
  change BddJet m (K*rough α l E c₁) (cut cutoff F) at hf
  rw [h₁] at hv
  rw [h₂] at hf
  exact ⟨cutoff_one,EarlyBounds.jet_mono (hv.add hf) hl,hf⟩

end Gsqg.Plane.RealStrip.EarlyGraph
