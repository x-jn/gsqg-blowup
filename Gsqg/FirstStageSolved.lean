module

public import Gsqg.FirstStageFamily
public import Gsqg.FirstCorrectedTransport
public import Gsqg.FirstSourceFamily
public import Gsqg.OuterOffer
public import Gsqg.FirstSolved

@[expose] public section

/-!
# The first-strip solver on the full outer parameter space

Translate the exterior data to the negative time clock in L¹, with a
single representative map continuous for the uniform-in-time topology.
The source on the physical clock is recovered almost everywhere in the
cell, for each parameter and every time, including both endpoints.
-/

noncomputable section
namespace Gsqg.FirstStageSolved

open Filter Set MeasureTheory Real FirstStretch
open ExteriorRescaling (CellSource)
open StripSpace (Parameters)
open StripSource (Family Admissible firstRegion)
open FirstRemainder (Scale)
open FirstNonlinear.Parameters (Allowed)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {a b : Parameters} {L γ c₁ : ℝ} {s : Scale} {F : Weighted.Front}

/-- The width and lower exponential rate are fixed before any forcing.
A larger decay coefficient is allowed on the physical source. -/
theorem sources (v : Family b (time s.L)) (hδ : s.l/s.m = b.δ)
    {c : ℝ} (hc : c₁ ≤ c)
    (hv : Admissible (volume.restrict cell) (firstRegion γ b.δ)
      (exp (-c*s.L)) (v.firstSource γ)) :
    ∃ η : C(b.space,C(s.I,CellSource)), (∀ x, Allowed s.L s.l γ c₁ s.m (η x)) ∧
      ∀ x, ∀ t : Icc (0:ℝ) s.T,
        η x ⟨t-s.T,FirstAdmissible.shift t.property⟩ =ᵐ[volume.restrict cell]
          v.firstSource γ (x,t) := by
  have h' : Admissible (volume.restrict cell) (firstRegion γ b.δ)
      (exp (-c₁*s.L)) (v.firstSource γ) :=
    ⟨hv.continuous,hv.even,hv.outside,fun p z =>
      (hv.bound p z).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hc) s.pos.le))⟩
  obtain ⟨q⟩ := FirstSourceFamily.of_first (s := s) v hδ.symm h'
  refine ⟨q.path,q.allowed,fun x t => ?_⟩
  change q.path x (FirstSourceFamily.shifted s t) =ᵐ[volume.restrict cell] _
  rw [q.physical_time]
  exact q.agree x t

/-- Avoid transporting indexed solutions along a scale equality. The
fields use the solver's clock until the very last application. -/
theorem pack (a : Parameters) (hL : s.L = a.L 0)
    {E : WaveResolvent.Space F 0}
    (h : ∀ v : Family a.enlarge (time s.L),
      Admissible (volume.restrict cell) (firstRegion γ a.δ)
        (exp (-(a.c/2)*s.L)) (v.firstSource γ) →
      ∃ (Z : a.enlarge.space → LevelGraph.Point → ℝ) (Ψ : a.enlarge.space → Path),
        (∀ x, FirstMatrix.Graph F E s.L s.l (Z x)) ∧
        (∀ x, FirstStageSolution.Sheet v x γ F s.l (Z x) (Ψ x)) ∧
        (∀ x, StripMap.FirstResult a (FirstTransport.first F s.l a.δ (Z x) 0)) ∧
        FirstStageFamily.Depends F s.L s.l Z) :
    ∀ v : Family a.enlarge (time (a.L 0)), Outer.FirstDatum (a := a) v γ →
      Nonempty (FirstStageFamily.Data a v γ F E s.l) := by
  rw [hL] at h
  intro v hv
  obtain ⟨Z,Ψ,hG,hS,hi,hu⟩ := h v hv
  exact ⟨Z,Ψ,hG,hS,hi,hu⟩

open FirstSolved (Problem Bundle Output)
open FirstCorrectedTransport (stream restored)
open FirstGraphSolve (wave)
open ExteriorImages (period)

section Waves

variable {α C Z U D K : ℝ} {he : F.ε ≤ 1/10} {ha : 0 < α} {hu : α < 1}
  {hf : CriticalBand.Thin α F} {E : WaveResolvent.Space F 0}
  {V : WaveHigh.Series F he ha hu s.l s.μ s.weight.le E}
  {p : Problem s ha hu hf he C Z U D γ c₁ V}
  {X : Type*} [TopologicalSpace X]

theorem depends (η : C(X,C(s.I,CellSource))) (o : ∀ x, Output p (η x)) :
    FirstStageFamily.Depends F s.L s.l (fun i => (o i).Z) := by
  let t := fun r : full s.L => (⟨r-s.T,FirstAdmissible.shift r.property⟩ : s.I)
  refine FirstStageFamily.of_physical (s := s) (U := p.W) (A := fun i => (o i).u)
    t ?_ (fun i r => (o i).physical r)
  intro x
  exact ((o x).stability (qᵢ := η) o (η.continuous.tendsto x)).1

variable {η : C(s.I,CellSource)}

theorem sheet (o : Output p η) (v : Family b (time s.L)) (x : b.space)
    (heq : b.α = α) (hd : 0 < b.δ) (hδ : s.l/s.m = b.δ) (hg : γ ≤ 1/16)
    (hv : Admissible (volume.restrict cell) (firstRegion γ b.δ) K (v.firstSource γ))
    (hη : ∀ t : Icc (0:ℝ) s.T,
      η ⟨t-s.T,FirstAdmissible.shift t.property⟩ =ᵐ[volume.restrict cell]
        v.firstSource γ (x,t))
    (hi : ContDiff ℝ ∞ (FirstTransport.first F s.l b.δ o.Z 0)) :
    FirstStageSolution.Sheet v x γ F s.l o.Z
      (stream b.α (period s.l s.m) F s.l o.Z hd (restored s η)) := by
  subst α
  let Ξ : Path := fun t => if h : t ∈ s.I then
    FirstExteriorSystem.stream p.r.external.scale (η ⟨t,h⟩) else 0
  have hΞ (t : s.I) : Ξ t = FirstExteriorSystem.stream p.r.external.scale (η t) :=
    dite_eq_left t.property
  exact FirstCorrectedTransport.sheet_of_grid (u := o.coeffs) v x p.r.external.scale
    hd hδ p.r.hp hg hv hη hΞ o.sol.levels o.sol.odd
    (FirstAdmissible.period s o.coeffs) (o.equation hΞ) hi

/-- Every element of the outer compact space is treated, including those
that are not fixed points. All use the same frozen seed and constants. -/
theorem data (r : Bundle s ha hu hf he C Z U D γ c₁ V) (hg : γ ≤ 1/16)
    (a : Parameters) (hα : a.α = α) (hL : s.L = a.L 0) (hδ : s.l/s.m = a.δ)
    (hc : c₁ ≤ a.c/2) (hfix : ∀ n, r.cost n ≤ a.fixedBound 0 n) :
    ∀ v : Family a.enlarge (time (a.L 0)), Outer.FirstDatum (a := a) v γ →
      Nonempty (FirstStageFamily.Data a v γ F E s.l) := by
  apply pack a hL
  intro v hv
  obtain ⟨η,hη,ht⟩ := sources (s := s) v hδ hc hv
  let o := fun x => r.p.solve (η x) (hη x)
  have hd : 0 < a.δ := hδ ▸ div_pos s.weight (by exact_mod_cast s.grid)
  have hi (x) := r.initial (a := a) hδ hfix (o x)
  refine ⟨fun x => (o x).Z, fun x => stream a.α (period s.l s.m) F s.l
    (o x).Z hd (restored s (η x)),fun x => r.graph (o x),?_,hi,depends η o⟩
  intro x
  exact sheet (o x) v x hα hd hδ hg hv (ht x) (hi x).smooth.1

end Waves

/-- The first stage required by Outer.Maps. Its constants are independent
of the exterior rate, chosen scale, and particular exterior datum. -/
theorem uniform {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ F : Weighted.Front, ∀ he : F.ε ≤ 1/10, F.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∀ {c γ : ℝ}, 0 < c → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop, ∀ s : Scale, s.L = L → s.m = FirstScale.waveCount α L →
    ∀ {u R G z} (g : WaveCone.Frozen F ha hu s.l u R G z),
    s.l ∈ Icc lo hi → WeightedBlock.m F (Dispersion.input ha hu le_rfl s.l) < 0 →
    ∀ {hf : CriticalBand.Thin α F} {C Z U D c₁ : ℝ}
      {V : WaveHigh.Series F he ha hu s.l s.μ s.weight.le (WaveAssembly.seed g 0)}
      (r : Bundle s ha hu hf he C Z U D γ c₁ V), c₁ ≤ c/2 →
    ∀ a : Parameters, a.α = α → a.c = c → a.L 0 = L → s.l/s.m = a.δ →
      (∀ n, r.cost n ≤ a.fixedBound 0 n) →
      ∀ τ : ℝ, ∀ {c₀ C₀ : ℝ}, c₀ ≤ cA → CA ≤ C₀ →
      Outer.Initial a γ c₀ C₀ s.l τ := by
  obtain ⟨εmax,hεmax,h⟩ := FirstStageFamily.uniform ha hu
  refine ⟨εmax,hεmax,?_⟩
  intro F he hε lo hi hlo hlh
  obtain ⟨cA,CA,hcA,hCA,hsol⟩ := h F he hε lo hi hlo hlh
  refine ⟨cA,CA,hcA,hCA,?_⟩
  intro c γ hc hg hg'
  filter_upwards [hsol hc hg hg'] with L hL
  intro s hs hN u R G z g hfreq hm hf C Z U D c₁ V r hc₁ a hα hec hL' hδ hfix τ c₀ C₀ hh hh' v hv
  subst α
  obtain ⟨d⟩ := data r hg' a rfl (hs.trans hL'.symm) hδ (hec.symm ▸ hc₁) hfix v hv
  have hd : a.δ = FirstMatrix.delta a.α L s.l := by
    rw [← hδ,FirstMatrix.delta,hN]
  exact ⟨(hL a rfl hec hL' ha hu g hfreq hm hd v hv d τ hh hh').choose⟩

end Gsqg.FirstStageSolved
