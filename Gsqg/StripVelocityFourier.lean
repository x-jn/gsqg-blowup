module

public import Gsqg.StripVelocityMatrix
public import Gsqg.ComparisonLate
public import Gsqg.KernelProfile

@[expose] public section

/-!
# Fixed Fourier graphs in Lemma 5.11(ii)

A single horizontal moment of a vertical first jet gives joint C¹ regularity on the
two closed bands, including their endpoints.  Freeze the time coordinate before
applying the level-set results.  Thus there is no time differentiability premise,
nor is any regularity of the zero extension across an endpoint used.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Gsqg.StripVelocityFourier
open AnalyticGraph VerticalJet StarProduct GraphIncrement
open Compactness (rep rep_of_mem)
open LevelGraph (shape bands Admissible W)
open LevelVelocity (slice domain_eq)
open StripVelocityMatrix

/-- Keep the vertical increment within the closed set and take the horizontal
increment along a segment at the new height. The vertical set need not be convex. -/
theorem joint {E : Set ℝ} (he : UniqueDiffOn ℝ E) {F A B : ℝ → ℝ → ℝ}
    (hA : ContinuousOn (fun z : LevelGraph.Point => A z.1.2 z.2) (shape univ E))
    (hB : ContinuousOn (fun z : LevelGraph.Point => B z.1.2 z.2) (shape univ E))
    (hx : ∀ x, ∀ y ∈ E, HasDerivAt (fun u => F u y) (A x y) x)
    (hy : ∀ x, ∀ y ∈ E, HasDerivWithinAt (F x) (B x y) E y) :
    ContDiffOn ℝ 1 (fun z : LevelGraph.Point => F z.1.2 z.2) (shape univ E) := by
  let L := StrongDual.smulRightL ℝ LevelGraph.Point ℝ
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
  let M := StrongDual.smulRightL ℝ LevelGraph.Point ℝ (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let D := fun z : LevelGraph.Point => L (A z.1.2 z.2) + M (B z.1.2 z.2)
  have hD : ContinuousOn D (shape univ E) :=
    (L.continuous.comp_continuousOn hA).add (M.continuous.comp_continuousOn hB)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (LevelGraph.unique_shape uniqueDiffOn_univ he)]
  refine ⟨by simp,D,contDiffOn_zero.mpr hD,?_⟩
  intro z hz
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hh := half_pos hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hA z hz) (ε/2) hh
  have h₁ := (hy z.1.2 _ hz.2).hasFDerivWithinAt.isLittleO.bound hh
  have h₂ : Tendsto Prod.snd (𝓝[shape univ E] z) (𝓝[E] z.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hw => hw.2)
  filter_upwards [self_mem_nhdsWithin,h₂.eventually h₁,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with y hym hv hyd
  have hc' : (dist y.1.1 z.1.1 < δ ∧ dist y.1.2 z.1.2 < δ) ∧ dist y.2 z.2 < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using hyd
  let G := fun u => F u y.2 - u • A z.1.2 z.2
  have hd (u : ℝ) (_hu : u ∈ Metric.ball z.1.2 δ) :
      HasDerivWithinAt G (A u y.2 - A z.1.2 z.2) (Metric.ball z.1.2 δ) u := by
    simpa only [G,one_smul] using! ((hx u _ hym.2).sub
      ((hasDerivAt_id' u).smul_const (A z.1.2 z.2))).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ Metric.ball z.1.2 δ) : ‖A u y.2 - A z.1.2 z.2‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hc (x := ((y.1.1,u),y.2)) ⟨⟨trivial,trivial⟩,hym.2⟩ (by
      rw [Prod.dist_eq,Prod.dist_eq]
      exact max_lt (max_lt hc'.1.1 hu) hc'.2)).le
  have hht := (convex_ball z.1.2 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Metric.mem_ball_self hδ) hc'.1.2
  change ‖F z.1.2 y.2 - F z.1.2 z.2 - (y.2-z.2) • B z.1.2 z.2‖ ≤ ε/2 * ‖y.2-z.2‖ at hv
  change ‖F y.1.2 y.2 - F z.1.2 z.2 -
    ((y.1.2-z.1.2) • A z.1.2 z.2 + (y.2-z.2) • B z.1.2 z.2)‖ ≤ ε * ‖y-z‖
  rw [show F y.1.2 y.2 - F z.1.2 z.2 -
    ((y.1.2-z.1.2) • A z.1.2 z.2 + (y.2-z.2) • B z.1.2 z.2) =
    G y.1.2 - G z.1.2 + (F z.1.2 y.2 - F z.1.2 z.2 - (y.2-z.2) • B z.1.2 z.2) by
       unfold G; rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add hht hv).trans ?_)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact (add_le_add (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_left _ _)) hh.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le)).trans_eq (by ring)

variable {e L t : ℝ} {μ : Measure ℝ} {f : ℝ → Jet (domain e) 1}

theorem joint_eval {u : ℝ → Jet (domain e) 1} (hu : Continuous u) (i : Fin 2) :
    ContinuousOn (fun z : LevelGraph.Point => (rep (coord (domain e) 1 i (u z.1.2)) z.2).re)
      (shape univ (domain e)) := by
  let S := shape univ (domain e)
  let y : S → domain e := fun z => ⟨z.val.2,z.property.2⟩
  have hy : Continuous y := Continuous.subtype_mk (by fun_prop) _
  have hc : Continuous (fun z : S => coord (domain e) 1 i (u z.val.1.2)) :=
    (coord (domain e) 1 i).continuous.comp (hu.comp (by fun_prop))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Complex.continuous_re.comp (hc.eval hy)).congr ?_
  intro z
  exact congrArg Complex.re (rep_of_mem (coord (domain e) 1 i (u z.val.1.2)) z.property.2).symm

/-- Differentiate in the unscaled Fourier argument. Only positivity of the
scale is needed here, no lower bound uniform over graphs is required. -/
theorem synth_dx (hL : 0 < L) (hf : IsGraph μ 1 0 L f) (x : ℝ) :
    HasDerivAt (synth μ f) (L⁻¹ • synth μ (dX L f) x) x := by
  have h := (hf.synth_deriv (a := 0) le_rfl hL.le 0 (x/L)).scomp x
    ((hasDerivAt_id' x).div_const L)
  simpa only [Function.comp_def,zero_add,mul_div_cancel₀ _ hL.ne',one_div] using! h

/-- Joint spatial regularity of the synthesized graph. The real part
also covers data given with their Hermitian frequency symmetry. -/
theorem synth_C1 (he : 0 < e) (he' : e ≤ 1/10) (hL : 0 < L)
    (hf : IsGraph μ 1 0 L f) :
    ContDiffOn ℝ 1 (fun z : LevelGraph.Point => (profile (synth μ f z.1.2) z.2).re)
      (shape univ (bands e)) := by
  rw [← domain_eq]
  have hu := continuous_synth (hf.integrable le_rfl)
  have hv : Continuous (fun x => L⁻¹ • synth μ (dX L f) x) :=
    (continuous_const (y := L⁻¹)).smul (continuous_synth ((hf.dx (a := 0) hL.le).1.integrable le_rfl))
  refine joint (domain_geometry he he').2 (F := fun x y => (profile (synth μ f x) y).re)
    (A := fun x y => (profile (L⁻¹ • synth μ (dX L f) x) y).re)
    (B := fun x y => (rep (coord (domain e) 1 1 (synth μ f x)) y).re)
    (joint_eval hv 0) (joint_eval hu 1) ?_ ?_
  · intro x y hy
    let T := Complex.reCLM.comp ((coordCLM (domain e) 1 0 ⟨y,hy⟩).restrictScalars ℝ)
    have hd := T.hasFDerivAt.comp_hasDerivAt x (synth_dx hL hf x)
    simp only [profile,rep_of_mem _ hy]
    exact hd
  · intro x y hy
    have hd := VerticalJet.deriv (domain e) 1 (domain_geometry he he').1
      (synth μ f x) 0 y hy
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y hd

variable {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}

/-- The constant-in-time representative of one slice. -/
def freeze (t : ℝ) (Z : LevelGraph.Point → ℝ) (z : LevelGraph.Point) : ℝ := Z ((t,z.1.2),z.2)

theorem signed_support (hp : KernelProfile.Signed e p) (y : ℝ)
    (hy : y ∉ interior (LevelGraph.plus e) ∪ interior (LevelGraph.minus e)) : p y = 0 := by
  have h : EqOn p (fun _ => 0) (bands e)ᶜ := fun z hz => hp.supported z hz
  have hc := h.closure hp.regular.continuous continuous_const
  have hd : Disjoint (closure (LevelGraph.plus e)) (closure (LevelGraph.minus e)) := by
    rw [LevelGraph.plus,LevelGraph.minus,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq]
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    linarith [hz.1,hz'.2,hp.small.2]
  rw [closure_compl,bands,interior_union_of_disjoint_closure hd] at hc
  exact hc hy

/-- From one Fourier slice to all hypotheses needed for the level-set
construction. The parameter t is fixed even if Z is discontinuous in time. -/
theorem admissible (hp : KernelProfile.Signed e p) (hL : 0 < L)
    (hm : AEStronglyMeasurable f μ) (hb : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,x),y) = (profile (synth μ f x) y).re) :
    Admissible e univ p (freeze t Z) := by
  refine LevelVelocity.of_mass (lam := fun _ => L) (f := fun _ => f) (μ := μ)
    hp.small.1 hp.small.2 hp.regular.continuous hp.odd (signed_support hp) ?_
    (fun _ _ => hm) (fun _ _ => hb) (fun _ _ => hz)
  exact (synth_C1 hp.small.1 hp.small.2 hL
    (show IsGraph μ 1 0 L f from ⟨hm,hb.trans_lt ENNReal.ofReal_lt_top⟩)).congr
      (fun z h => hz z.1.2 z.2 h.2)

/-- Physical uniform norm, with no control requested outside E. -/
def height (e t : ℝ) (Z : LevelGraph.Point → ℝ) : ℝ :=
  ⨆ z : ℝ × bands e, |Z ((t,z.1),z.2.val)|

theorem height_bounds (ha : Admissible e univ p (freeze t Z)) :
    0 ≤ height e t Z ∧ height e t Z ≤ 1/32 ∧
    ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ height e t Z := by
  have h (z : ℝ × bands e) : |Z ((t,z.1),z.2.val)| ≤ 1/32 :=
    ha.small ((t,z.1),z.2.val) ⟨⟨trivial,trivial⟩,z.2.property⟩
  refine ⟨Real.iSup_nonneg (fun _ => abs_nonneg _),Real.iSup_le h (by norm_num),?_⟩
  intro x y hy
  exact le_ciSup (f := fun z : ℝ × bands e => |Z ((t,z.1),z.2.val)|)
    ⟨1/32,forall_mem_range.mpr h⟩ (x,⟨y,hy⟩)

variable {ρ : ℝ → ℝ} {C α d : ℝ}

/-- The first estimate of st:vel(ii), directly at a Fourier slice. -/
theorem profile_bound (hp : KernelProfile.Signed e p) (hl : 0 < lam t)
    (hm : AEStronglyMeasurable f μ) (hb : mass μ 1 0 (lam t) f ≤ ENNReal.ofReal (1/32))
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,x),y) = (profile (synth μ f x) y).re)
    {P : ℝ} (hP : ∀ y, |p y| ≤ P) (z : MatrixContinuity.Plane) :
    |slice (W p lam Z) t z - background p z| ≤ 2 * P * height e t Z := by
  have ha := admissible hp hl hm hb hz
  obtain ⟨h₀,_,hs⟩ := height_bounds ha
  exact ComparisonLate.profile_bound (t := t) (lam := lam) ha (mem_univ _)
    hP h₀ z (hs _)

theorem freeze_slice (p lam : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (t : ℝ) :
    slice (W p (fun _ => lam t) (freeze t Z)) t = slice (W p lam Z) t := by
  funext z
  rw [slice,slice,LevelGraph.W_eq_profile,LevelGraph.W_eq_profile]
  rfl

theorem freeze_displacement (e t L : ℝ) (Z : LevelGraph.Point → ℝ) :
    displacement e t L (freeze t Z) = displacement e t L Z := rfl

set_option maxHeartbeats 500000 in
/-- Taylor's estimate in the physical norm. The moment hypothesis is
used only to justify admissibility, not as a replacement for this norm. -/
theorem graph_taylor (hρ : HeatCutoff.Cutoff ρ C) (h1 : α < 1) (hd : 0 < d)
    {B : ℝ → ℝ} (h : Envelope (kernel ρ α d) B)
    (hp : KernelProfile.Signed e p) (hl : 0 < lam t)
    (hm : AEStronglyMeasurable f μ) (hb : mass μ 1 0 (lam t) f ≤ ENNReal.ofReal (1/32))
    (hz : ∀ x, ∀ y ∈ bands e, Z ((t,x),y) = (profile (synth μ f x) y).re)
    (ho : ∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) :
    ‖matrix ρ α d (slice (W p lam Z) t) - matrix ρ α d (background p) -
      variation (kernel ρ α d) p (displacement e t (lam t) Z)‖ ≤
      (∫ x, B x) * (∫ y, ‖p y‖) * height e t Z ^ 2 := by
  have ha := admissible hp hl hm hb hz
  obtain ⟨h₀,hu,hs⟩ := height_bounds ha
  have hq := st_vel_taylor (lam := fun _ => lam t) (t := t) hρ h1 hd h ha
    uniqueDiffOn_univ (mem_univ _) contDiffOn_const hp.regular ho hp.nonnegative hp.mass h₀ hu hs
  rw [freeze_slice,freeze_displacement] at hq
  exact hq

/-- Both error constants can be chosen before choosing the cutoff scale,
Fourier measure, horizontal scale, time, and graph. In particular both
bounds apply to the mixed measure and to the discrete first strip. -/
theorem uniform (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (hp : KernelProfile.Signed e p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : ℝ) (μ : Measure ℝ) (lam : ℝ → ℝ) (t : ℝ)
      (Z : LevelGraph.Point → ℝ) (f : ℝ → Jet (domain e) 1),
      0 < d → 0 < lam t → AEStronglyMeasurable f μ →
      mass μ 1 0 (lam t) f ≤ ENNReal.ofReal (1/32) →
      (∀ x, ∀ y ∈ bands e, Z ((t,x),y) = (profile (synth μ f x) y).re) →
      (∀ x, ∀ y ∈ bands e, Z ((t,-x),-y) = -Z ((t,x),y)) →
      (∀ z, |slice (W p lam Z) t z - background p z| ≤ K * height e t Z) ∧
      ‖matrix ρ α d (slice (W p lam Z) t) - matrix ρ α d (background p) -
        variation (kernel ρ α d) p (displacement e t (lam t) Z)‖ ≤ K * height e t Z ^ 2 := by
  obtain ⟨B,hB⟩ := uniform_kernel hρ hα
  have hc : IsCompact (bands e) := isCompact_Icc.union isCompact_Icc
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn hp.regular.continuous.continuousOn
  have hp' (y : ℝ) : |p y| ≤ max P 0 := by
    by_cases hy : y ∈ bands e
    · rw [← Real.norm_eq_abs]
      exact (hP y hy).trans (le_max_left _ _)
    · rw [hp.supported y hy,abs_zero]
      exact le_max_right _ _
  let R := (∫ x, B x) * (∫ y, ‖p y‖)
  refine ⟨max 1 (max (2 * max P 0) R),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro d μ lam t Z f hd hl hm hb hz ho
  have hs := (height_bounds (admissible hp hl hm hb hz)).1
  constructor
  · intro z
    exact (profile_bound hp hl hm hb hz hp' z).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ R).trans (le_max_right _ _)) hs)
  · exact (graph_taylor hρ h1 hd (hB d hd) hp hl hm hb hz ho).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ R).trans (le_max_right _ _)) (sq_nonneg _))

end Gsqg.StripVelocityFourier
