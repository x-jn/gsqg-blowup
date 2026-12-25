module

public import Gsqg.FirstStageSolution
public import Gsqg.FirstGraphTime
public import Gsqg.FirstGraphResult

@[expose] public section

/-!
# Family assignment for the first strip

Uniform convergence of the physical graphs on the two closed label bands
implies joint continuity of the plane scalar. For each observation point
at most one level contributes an indicator jump. The derivative at the
centre then depends continuously on the scalar, because of the common
plateau and the smooth periodic correction. This argument never differentiates
a graph with respect to the exterior datum.
-/

noncomputable section
namespace Gsqg.FirstStageFamily

open Filter Set MeasureTheory Real FirstStretch MovingFrame
open FirstTransport (first)
open FirstMatrix (Graph scalar delta width)
open LevelComparison (rescale domain)
open LevelGraph (bands)
open StripSpace (Parameters)
open StripMap (FirstResult)
open StripSource (Family)
open Outer (firstMatrix FirstStage FirstDatum)
open FirstStageSolution (Sheet)
open GevreyBump (ρ)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {α L f γ lo hi c cA CA τ δ : ℝ} {P : Weighted.Front}
  {X : Type*} [TopologicalSpace X] {Z : X → LevelGraph.Point → ℝ}
  {w : WaveResolvent.Space P 0} {a b : Parameters}

/-- The graph convergence used below measures displacement in the physical
horizontal coordinate X. Only labels belonging to the two bands matter. -/
def Depends (P : Weighted.Front) (L f : ℝ) (Z : X → LevelGraph.Point → ℝ) :=
  ∀ x, TendstoUniformlyOn
    (fun i (q : full L × Point) => rescale (Z i) q.1 f q.2)
    (fun q => rescale (Z x) q.1 f q.2) (𝓝 x)
    (univ ×ˢ domain P.ε)

/-- The common translation from physical time to the selected wave clock
does not enter the convergence bound. -/
theorem of_physical {s : FirstRemainder.Scale} {U : s.I → Point → ℝ}
    {A : X → FirstMass.Family P} (t : full L → s.I)
    (ht : ∀ x, TendstoUniformly
      (fun i => (FirstGraphTime.physical s U (A i)).uncurry)
      (FirstGraphTime.physical s U (A x)).uncurry (𝓝 x))
    (he : ∀ i u, EqOn (FirstGraphTime.physical s U (A i) (t u))
      (rescale (Z i) u f) (domain P.ε)) : Depends P L f Z := by
  intro x
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht x) ε hε] with i hi q hq
  rw [← he x q.1 hq.2,← he i q.1 hq.2]
  exact hi (t q.1,q.2)

/-- Joint convergence of each label height even when the horizontal
position and time are varied. -/
theorem Depends.label (u : Depends P L f Z)
    (h : ∀ i, Graph P w L f (Z i)) (y : ℝ) (hy : y ∈ bands P.ε) :
    Continuous (fun q : (X × full L) × Point => Z q.1.1 ((q.1.2,f*q.2.1),y)) := by
  let F := fun i (q : (X × full L) × Point) => Z i ((q.1.2,f*q.2.1),y)
  have hc (i : X) : Continuous (F i) :=
    (h i).levels.smooth.continuousOn.comp_continuous
      ((continuous_fst.snd.subtypeVal.prodMk (continuous_const.mul continuous_snd.fst)).prodMk
        continuous_const) (fun q => ⟨⟨q.1.2.property,trivial⟩,hy⟩)
  apply continuous_iff_continuousAt.mpr
  intro r
  have ht : TendstoUniformly (fun q : (X × full L) × Point => F q.1.1)
      (F r.1.1) (𝓝 r) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(continuous_fst.fst.tendsto r).eventually
      (Metric.tendstoUniformlyOn_iff.mp (u r.1.1) ε hε)] with q hq p
    exact hq (p.1.2,p.2.1,y) ⟨trivial,trivial,hy⟩
  exact ht.tendsto_comp (hc _).continuousAt tendsto_id

theorem Depends.plane [FirstCountableTopology X] (u : Depends P L f Z)
    (h : ∀ i, Graph P w L f (Z i)) (hL : 0 < L) :
    Continuous fun q : (X × full L) × Point => scalar P f (Z q.1.1) q.1.2 q.2 := by
  let I := (X × full L) × Point
  let H := fun (q : I) (y : ℝ) => y + Z q.1.1 ((q.1.2,f*q.2.1),y)
  let F := fun q : I => {y | q.2.2 < H q y}.indicator (Weighted.p P)
  have he (q : I) : scalar P f (Z q.1.1) q.1.2 q.2 = ∫ y, F q y :=
    LevelGraph.W_eq_profile (Weighted.p P) (fun _ => f) _ _ _ _
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro r
  have hh : Set.Subsingleton {y ∈ bands P.ε | H r y = r.2.2} :=
    fun _ ha _ hb => ((h r.1.1).levels.order (FirstMatrix.unique hL) r.1.2.property
      (f*r.2.1)).injOn ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hm (q : I) : Integrable (F q) :=
    (h q.1.1).levels.integrable_levels q.1.2.property (f*q.2.1) q.2.2
  have hb (q : I) (y : ℝ) : ‖F q y‖ ≤ ‖Weighted.p P y‖ := by
    by_cases h' : q.2.2 < H q y <;> simp [F,h']
  refine continuousAt_of_dominated (F := F)
    (Eventually.of_forall fun q => (hm q).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_of_all _ (hb q))
    (h r.1.1).levels.integrable.norm ?_
  filter_upwards [hh.countable.ae_notMem volume] with y hy
  by_cases hy' : y ∈ bands P.ε
  · have hc : Continuous (fun q : I => H q y) := continuous_const.add (u.label h y hy')
    have hY : Continuous (fun q : I => q.2.2) := continuous_snd.snd
    rcases lt_or_gt_of_ne (show H r y ≠ r.2.2 from fun he => hy ⟨hy',he⟩) with hlo|hhi
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [(isOpen_lt hc hY).mem_nhds hlo]
        with q hq
      change H q y < q.2.2 at hq
      simp [F,hq.not_gt]
    · refine (continuousAt_const (y := Weighted.p P y)).congr ?_
      filter_upwards [(isOpen_lt hY hc).mem_nhds hhi]
        with q hq
      change q.2.2 < H q y at hq
      simp [F,hq]
  · simpa [F,indicator,(h r.1.1).levels.support_bands hy'] using
      (continuousAt_const (x := r) (y := (0:ℝ)))

private theorem eval_right {Y : Type*} [TopologicalSpace Y] (f : X × Y → ℝ) (y : Y)
    (h : Continuous f) : Continuous (fun x => f (x,y)) :=
  h.comp (continuous_id.prodMk continuous_const)

/-- Periodization uses a fixed chart at each physical point. The chart
need not depend continuously on the point for this conclusion. -/
theorem Depends.point [FirstCountableTopology X] (u : Depends P L f Z)
    (h : ∀ i, Graph P w L f (Z i)) (hL : 0 < L) (δ : ℝ) (z : Point) :
    Continuous fun r : X × full L => first P f δ (Z r.1) r.2 z := by
  let y := FirstPeriodize.chart δ (FirstPeriodize.n z) z
  change Continuous (fun r : X × full L => scalar P f (Z r.1) r.2 y)
  apply eval_right (fun q : (X × full L) × Point => scalar P f (Z q.1.1) q.1.2 q.2) y
  exact u.plane h hL

theorem Depends.correction [FirstCountableTopology X] (u : Depends P L f Z)
    (h : ∀ i, Graph P w L f (Z i)) (hL : 0 < L) (ha : 0 < α) (hu : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    Continuous fun r : X × full L => FirstVelocityError.R α δ (scalar P f (Z r.1) r.2) := by
  have hJ : IntegrableOn (FirstMatrix.jac α) cell := (FirstMatrix.jac_cont ha hu).integrableOn_compact isCompact_Icc
  have hm (r : X × full L) :=
    FirstVelocityError.jacobian_integrable ha hu
      (((h r.1).supported hL r.2.property).cont_lift hd hd').continuousOn
  suffices H : Continuous (fun r : X × full L => FirstVelocityError.jacobian α
      (first P f δ (Z r.1) r.2)) from H.const_smul (δ^α)
  unfold FirstVelocityError.jacobian
  apply continuous_of_dominated (bound := fun z => ‖FirstMatrix.jac α z‖)
  · exact fun r => (hm r).aestronglyMeasurable
  · intro r
    refine ae_of_all _ fun z => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((h r.1).unit hL r.2.property _)
  · exact hJ.norm
  · exact ae_of_all _ fun z => (u.point h hL δ z).smul continuous_const

theorem Depends.matrix [FirstCountableTopology X] (u : Depends P L f Z)
    (h : ∀ i, Graph P w L f (Z i)) (hL : 0 < L) (ha : 0 < α) (hu : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : ∀ i t, t ∈ full L → SmoothPeriodic (first P f δ (Z i) t)) :
    Continuous fun r : X × full L =>
      δ^α • fderiv ℝ (Synthesis.velocity α (first P f δ (Z r.1) r.2)) 0 := by
  let U := fun r : X × full L => scalar P f (Z r.1) r.2
  have hb (r : X × full L) (z : Point) : U r z ∈ Icc (0:ℝ) 1 :=
    ((h r.1).profile hL r.2.property z).1
  have hi (r : X × full L) (z : Point) : |z.2| ≤ 17/20 → U r z = 1 :=
    ((h r.1).profile hL r.2.property z).2.1
  have hK : Continuous fun r => fderiv ℝ (LevelVelocity.Kd ρ α
      (FirstVelocityError.d δ) (U r)) 0 := by
    simp only [LevelVelocity.Kd_matrix,LevelVelocity.Gd]
    exact (MatrixContinuity.strip_gradient (W := U)
      (GevreyBump.cutoff.smooth.of_le (by simp)) GevreyBump.cutoff.support
      (HeatKernel.coefficient α) hu (FirstVelocityError.d_pos hd) (u.plane h hL) hb hi).1
  refine (hK.add (u.correction h hL ha hu hd hd')).congr ?_
  intro r
  rw [← HeatVelocity.velocity_eq_synthesis ha hu (hw _ _ r.2.property)]
  exact (FirstVelocityError.matrix_kernel ha hu hd hd' ((h r.1).supported hL r.2.property)
    (hb r) (hi r)).symm

/-- The periodic initial value bounded by FirstGraphResult is the one
fed to the outer stage. -/
theorem initial {s : FirstRemainder.Scale} {G : LevelGraph.Point → ℝ}
    (hδ : s.l/s.m = a.δ) (h : FirstResult a (FirstGraphResult.data s G P 0)) :
    FirstResult a (first P s.l a.δ G 0) := by
  rw [← hδ]
  exact h

/-- Data produced by solving the equation separately for each member of
the outer compact space. The stage below retains this precise family. -/
structure Data (a : Parameters) (v : Family a.enlarge (time (a.L 0)))
    (γ : ℝ) (P : Weighted.Front) (w : WaveResolvent.Space P 0) (f : ℝ) where
  Z : a.enlarge.space → LevelGraph.Point → ℝ
  Ψ : a.enlarge.space → Path
  graph : ∀ x, Graph P w (a.L 0) f (Z x)
  sheet : ∀ x, Sheet v x γ P f (Z x) (Ψ x)
  initial : ∀ x, FirstResult a (first P f a.δ (Z x) 0)
  depends : Depends P (a.L 0) f Z

namespace Data

variable {v : Family a.enlarge (time (a.L 0))} (d : Data a v γ P w f)

def W (x : a.enlarge.space) : Path := first P f a.δ (d.Z x)

theorem continuous (hL : 0 < a.L 0) (z : Point) : Continuous fun x => d.W x 0 z := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  let t : full (a.L 0) := ⟨0,le_rfl,by unfold time; positivity⟩
  apply eval_right (fun r : a.enlarge.space × full (a.L 0) => first P f a.δ (d.Z r.1) r.2 z) t
  exact d.depends.point d.graph hL a.δ z

theorem matrix (hL : 0 < a.L 0) (ha : 0 < a.α) (hu : a.α < 1) (hd : 0 < a.δ) (hd' : a.δ ≤ 1)
    (hs : ∀ x, FirstPlateau.FirstSolution v x γ (d.W x)) :
    Continuous fun q : a.enlarge.space × Icc 0 (time (a.L 0)) => firstMatrix v d.W q.1 q.2 := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hh := d.depends.matrix d.graph hL ha hu hd hd' (fun i => (hs i).smooth)
  exact hh.congr fun r => (ite_eq_left r.2.property).symm

end Data

/-- Fix the matrix constants before the exterior forcing and scale.
They may subsequently be weakened to the common constants for all strips.
Every field of the outer stage is realized by the same graph family. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∀ {c γ : ℝ}, 0 < c → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop, ∀ (a : Parameters), a.α = α → a.c = c → a.L 0 = L →
    ∀ (ha : 0 < a.α) (hu : a.α < 1) {f u R G z} (g : WaveCone.Frozen P ha hu f u R G z),
    f ∈ Icc lo hi → WeightedBlock.m P (Dispersion.input ha hu le_rfl f) < 0 →
    a.δ = delta a.α L f → ∀ (v : Family a.enlarge (time (a.L 0))),
    FirstDatum (a := a) v γ → ∀ d : Data a v γ P (WaveAssembly.seed g 0) f,
    ∀ τ : ℝ, ∀ {c₀ C₀ : ℝ}, c₀ ≤ cA → CA ≤ C₀ →
      ∃ s : FirstStage a v γ c₀ C₀ f τ, s.W = d.W := by
  obtain ⟨εmax,hεmax,h⟩ := FirstStageSolution.uniform hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hlh
  obtain ⟨cA,CA,hcA,hCA,hsol⟩ := h P he hε lo hi hlo hlh
  refine ⟨cA,CA,hcA,hCA,?_⟩
  intro c γ hc hg hg'
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop hi,
    hsol (half_pos hc) hg hg'] with L hL hhi hs
  intro a ha' hc' hL' ha hu f u R G z g hf hm hδ v hv d τ c₀ C₀ hh hh'
  subst α c L
  have hpos : 0 < a.L 0 := by linarith
  have hf' := hlo.trans_le hf.1
  have hd : 0 < a.δ := by rw [hδ]; exact (FirstScale.first_amplitude_pos ha hu hL hf').2.1
  have hd' : a.δ ≤ 1 := by rw [hδ]; exact (FirstVerticalBudget.scale ha hu hL hf' hf.2 hhi).2.1
  have H := hs a.enlarge rfl ha hu g hf hm hδ v hv
  have hS (x : a.enlarge.space) : FirstPlateau.FirstSolution v x γ (d.W x) :=
    (H x (d.graph x) (d.sheet x)).1
  have hM (x : a.enlarge.space) :
      FirstMatrix.Result cA CA (a.L 0) f (firstMatrix v d.W x) :=
    (H x (d.graph x) (d.sheet x)).2 d.W (fun _ _ => rfl)
  exact ⟨⟨d.W,hS,d.initial,d.continuous hpos,d.matrix hpos ha hu hd hd' hS,
    fun x => (hM x).trace,
    fun x => (hM x).prediction hpos τ (hcA.le.trans hCA) hh hh'⟩,rfl⟩

end Gsqg.FirstStageFamily
