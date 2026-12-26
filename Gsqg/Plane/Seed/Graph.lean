module

public import Gsqg.Plane.Seed.GraphDefs
public import Gsqg.Plane.Seed.GraphTrajectory
public import Gsqg.Plane.Seed.GraphSlice
public import Gsqg.Plane.Seed.GraphJoint
public import Gsqg.Plane.Seed.GraphSmooth
public import Gsqg.FirstGraphClose
public import Gsqg.FirstTowerRate

/-!
# The isolated reference graph

The lattice is used only to synthesize the integer modes of one
wave. The remainder is zero in the graph and size estimates. The
physical equation is obtained by taking the limit of the finite
brackets for this same wave.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped ContDiff Topology Gsqg.GraphFront

namespace Gsqg.Plane.Seed

open FirstRemainder (Scale)
open FirstStretch (time full)
open StripWave (terminal amplitude tailConstant frozenBound)
open WaveResolvent (Space Bounds)
open WaveRadius (Bound)
open WaveBootstrap (shift)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Reference

variable {F : Weighted.Front} {he : F.ε ≤ 1/10} {s : Scale}
    {α C B lo hi R : ℝ} {ha : 0 < α} {h1 : α < 1}
    {M J : ℕ → ℝ} {e : Space F 0}

abbrev pattern (s : Scale) (A : WaveCoefficients.Coeff (Space F 1)) :=
  FirstAdmissible.actual s (FirstGraphSolve.wave s A)

variable (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le e)
    (hb : Bounds F ha h1 s.l s.μ C M)
    (hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0))
    (hR : 2*s.r ≤ R)

include hb hv hR

/-- The physical wave on the one-period lattice agrees with the
synthesized profile on all labels, up to both time endpoints. -/
theorem profile (t : ℝ) (ht : t ∈ full s.L) (x : ℝ) (y : VerticalJet.domain F.ε) :
    pattern s (V.Z 0) ((t,x),y) =
      (WavePhysical.wave (V.Z 0) (amplitude s.L s.l (t-time s.L)) x y).re :=
  FirstAdmissible.wave_eq V hb hv hR ht x y.property

/-- The common radius and compatibility of the jets give joint smoothness
without adding copies in the transverse direction. -/
theorem regular (hJ : ∀ m, Bound (shift (V.A m)) (shift (V.B m)) s.μ R (J m))
    (hG : FirstMatrix.Graph F e s.L s.l (pattern s (V.Z 0))) :
    WaveSmooth s.L s.l (FirstMatrix.scalar F s.l (pattern s (V.Z 0))) := by
  have hz := joint V hb hJ s.pos s.weight hR (profile V hb hv hR)
  exact smooth_wave s.pos s.weight (smooth_scalar s.pos hG.levels hz)
    (fun t ht => periodic_slice s.weight (profile V hb hv hR t ht))
    (fun t ht z => (hG.profile s.pos ht z).2.2)

/-- Setting the extra graph modes to zero in the shape estimates
retains the exact orientation of the first harmonic. -/
theorem pure_graph (hs : WavePhase.Symmetric F e)
    (hfrozen : StripWave.Frozen s.l (s.l/16) s.r (frozenBound B s.L s.l)
      (FirstWaveFamily.remainder V))
    (hB : 0 ≤ B) (hlo : 0 < lo) (hf : s.l ∈ Icc lo hi)
    (hL : 2 * (1+hi) * tailConstant lo hi B ≤ s.L) (h₂ : 2 ≤ s.L) :
    FirstMatrix.Graph F e s.L s.l (pattern s (V.Z 0)) := by
  have p := FirstGraphSolve.prescribed V hb hv hR
  have hz := FirstSourceControl.zero_mem (F := F) s.L s.l s.m
  have hsmall := FirstGraphSolve.small p h₂ hz
  have hc := FirstGraphClose.close V hb hv hR hfrozen hB hlo hf hL h₂ hz
  rw [add_zero] at hsmall hc
  exact ⟨(FirstGraphSolve.wave_dynamics p).admissible he hsmall,
    fun _ ht x _ hy => FirstAdmissible.wave_odd V hb hv hR hs ht x hy,hc⟩

end Reference

/-- Existence of an arbitrarily thin front and a compact positive
frequency interval working for all sufficiently large first scales. -/
theorem reference_graph_good {α : ℝ} (ha : 0 < α) (hu : α < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Weighted.Front, F.ε ≤ 1/10 ∧ F.ε ≤ ε ∧
      ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
        ∃ (f u R G : ℝ) (z : Weighted.H F × Weighted.H F)
          (g : WaveCone.Frozen F ha hu f u R G z) (Z : LevelGraph.Point → ℝ),
          f ∈ Icc lo hi ∧ WeightedBlock.m F (Dispersion.input ha hu le_rfl f) < 0 ∧
          FirstMatrix.Graph F (WaveAssembly.seed g 0) L f Z ∧
          ContDiff ℝ ∞ (FirstMatrix.scalar F f Z 0) ∧ Tends F α L f Z ∧
          WaveSmooth L f (FirstMatrix.scalar F f Z) := by
  obtain ⟨_,_,F,hf,hF,he,_,_,_,_,_,_,_,_,_,d,hw⟩ :=
    FirstTowerRate.physical ha hu hε
  let hi := CriticalWindow.critical ha hu hf 0
  let lo := 3/4 * hi
  have hhi : 0 < hi := d.critical_pos
  have hlo : 0 < lo := by unfold lo; positivity
  refine ⟨F,he,hF,lo,hi,hlo,by unfold lo; linarith,?_⟩
  obtain ⟨C,M,J,hC,hM,_,hselect⟩ := hw 1 zero_lt_one
  obtain ⟨hr,hcommon⟩ := WaveHigh.common F ha hu hhi.le hC hM
  have hthreshold := WaveHigh.threshold F ha hu hhi.le hC hM
  obtain ⟨D,hD,hbound⟩ := hcommon 1
  obtain ⟨K,hK⟩ := StripWave.analytic_factor hhi.le (by norm_num : (0:ℝ) ≤ 2)
  filter_upwards [hselect,StripWave.wave_radius hr.1 hi,
    eventually_ge_atTop (2 * (1+hi) * tailConstant lo hi (8*K*D))] with L hselected hrad hL
  obtain ⟨s,hLs,_,_,hbranch⟩ := hselected
  subst L
  obtain ⟨hfreq,hm,_,⟨k,g,z,v⟩,hseries⟩ := hbranch 0 (by norm_num)
  obtain ⟨V,hV⟩ := hseries k g z v
  obtain ⟨R,hv,hR,hJ⟩ := hV.physical
  have hℓ : s.l ∈ Icc lo hi := ⟨hfreq.1,hfreq.2.le⟩
  have hμ : s.μ ∈ Ioc (0:ℝ) 1 :=
    ⟨s.small,inv_le_one_of_one_le₀ (one_le_pow₀ s.level)⟩
  have hb := hV.coefficients
  have hs := hV.symmetric
  have hbound' := hbound (he := he) (hl := s.weight.le) hb s.weight hℓ.2 V.leading hs
    (V.lift 1) (V.formal 1) hμ ⟨by have := s.pos; unfold terminal; positivity,
      (hrad s.l s.weight hℓ.2).1⟩
  have hfr := FirstWaveFamily.frozen V hb hℓ.2 s.pos hD hK hbound'
  have hG := Reference.pure_graph V hb hv hR hs hfr (by have := hK.1; positivity)
    hlo hℓ hL hV.large
  have hR' : 0 ≤ R := (mul_nonneg zero_le_two s.radius.le).trans hR
  have hsmooth := Reference.regular V hb hv hR (J := J)
    (fun m => hJ m R ⟨hR',le_rfl⟩) hG
  refine ⟨s.l,s.μ,k,g,z,v,Reference.pattern s (V.Z 0),hℓ,hm,hG,
    hsmooth.smooth (left_mem_Icc.mpr s.time.le),?_,hsmooth⟩
  have hsize := (hrad s.l s.weight hℓ.2).2 0 le_rfl
  rw [StripWave.amplitude_zero] at hsize
  exact Reference.level_evolution (V.first hs) hb hℓ.2 hthreshold s.level s.weight
    hsize (Reference.profile V hb hv hR)

/-- Version used by the seed comparison. -/
theorem reference_graph {α : ℝ} (ha : 0 < α) (hu : α < 1)
    {ε : ℝ} (hε : 0 < ε) : ReferenceGraph α ha hu ε := by
  obtain ⟨F,he,hF,lo,hi,hlo,hhi,h⟩ := reference_graph_good ha hu hε
  refine ⟨F,he,hF,lo,hi,hlo,hhi,?_⟩
  filter_upwards [h] with L hL
  obtain ⟨f,u,R,G,z,g,Z,hf,hm,hG,h₀,ht,_⟩ := hL
  exact ⟨f,u,R,G,z,g,Z,hf,hm,hG,h₀,ht⟩

end Gsqg.Plane.Seed
