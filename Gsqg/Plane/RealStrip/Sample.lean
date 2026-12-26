module

public import Gsqg.Plane.RealStrip.SampleKernel
public import Gsqg.Plane.RealStrip.Readout
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-!
# Closed-time readout of a real strip

The matrix and velocity use the same actual offset. All constants are
fixed before the choice of parameters, profiles and paths.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.Sample

open Set StripTimes Filter Topology
open LevelVelocity (Kd)
open GevreyBump (ρ)
open GeneralInputs (Params)
open StripVelocityCore (central)

set_option maxRecDepth 8192

variable {X : Type*} [TopologicalSpace X] {W : X → Path} {α d T l : ℝ}

theorem path_velocity (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Icc (0:ℝ) T × Point => W p.1 p.2.1 p.2.2)) :
    Continuous (fun p : X × Icc (0:ℝ) T × Point => Kd ρ α d (W p.1 p.2.1) p.2.2) := by
  have h := velocity_continuous (W := fun p : X × Icc (0:ℝ) T => W p.1 p.2)
    GevreyBump.cutoff ha hd (hc.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  exact h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

theorem path_jets (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Icc (0:ℝ) T × Point => W p.1 p.2.1 p.2.2))
    (hW : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ∀ z : Point, |z.2| ≤ 17/20 → W p t z = 1)
    (n : ℕ) :
    Continuous (fun p : X × Icc (0:ℝ) T × central =>
      iteratedFDeriv ℝ n (Kd ρ α d (W p.1 p.2.1)) p.2.2) := by
  have h := jets_continuous (W := fun p : X × Icc (0:ℝ) T => W p.1 p.2)
    GevreyBump.cutoff hα ha hd (hc.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
    (fun p => hW p.1 _ p.2.property) n
  exact h.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

section Convergence

variable {ι : Type*} {L : Filter ι} {u : ι → X} {x : X}

/-- Locally uniform dependence on the full closed time interval. -/
theorem velocity_locally_uniform (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Icc (0:ℝ) T × Point => W p.1 p.2.1 p.2.2))
    (hu : Tendsto u L (𝓝 x)) :
    TendstoLocallyUniformly (fun i (p : Icc (0:ℝ) T × Point) => Kd ρ α d (W (u i) p.1) p.2)
      (fun p => Kd ρ α d (W x p.1) p.2) L := by
  let F : C(X × Icc (0:ℝ) T × Point, Point) := ⟨_,path_velocity ha hd hc⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((F.curry.continuous.tendsto x).comp hu)

/-- Local uniform convergence includes both edges of the core. -/
theorem jets_locally_uniform (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Icc (0:ℝ) T × Point => W p.1 p.2.1 p.2.2))
    (hW : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ∀ z : Point, |z.2| ≤ 17/20 → W p t z = 1)
    (hu : Tendsto u L (𝓝 x)) (n : ℕ) :
    TendstoLocallyUniformly (fun i (p : Icc (0:ℝ) T × central) =>
      iteratedFDeriv ℝ n (Kd ρ α d (W (u i) p.1)) p.2)
      (fun p => iteratedFDeriv ℝ n (Kd ρ α d (W x p.1)) p.2) L := by
  have hclosed : IsClosed central := isClosed_le continuous_snd.abs continuous_const
  let : LocallyCompactSpace central := hclosed.locallyCompactSpace
  let F : C(X × Icc (0:ℝ) T × central, Point [×n]→L[ℝ] Point) :=
    ⟨_,path_jets hα ha hd hc hW n⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((F.curry.continuous.tendsto x).comp hu)

end Convergence

theorem offset_continuous (hα : 0 < α) (ha : α < 1) (hd : 0 < d) (hl : epsilon l ≤ 1/2)
    (hc : Continuous (fun p : X × Icc (0:ℝ) T × Point => W p.1 p.2.1 p.2.2))
    (hW : ∀ p, ∀ t ∈ Icc (0:ℝ) T, ∀ z : Point, |z.2| ≤ 17/20 → W p t z = 1) :
    Continuous (fun p : X × Offset T l × Icc (0:ℝ) T =>
      fderiv ℝ (Kd ρ α d (W p.1 p.2.2)) (p.2.1.val p.2.2)) := by
  refine matrix_continuous (W := fun p : X × Offset T l × Icc (0:ℝ) T => W p.1 p.2.2)
    GevreyBump.cutoff hα ha hd (hc.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd)))
    (fun p => hW p.1 _ p.2.2.property)
    (continuous_snd.fst.subtypeVal.eval continuous_snd.snd) ?_
  exact fun p => (norm_snd_le _).trans ((p.2.1.property.1 p.2.2).trans hl)

set_option maxHeartbeats 600000 in
theorem readout (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {s : Params}, s.α = α → epsilon s.l ≤ 1/2 →
      ∀ W : Datum s → Path, Continuous (fun p : Datum s × s.I × Point => W p.1 p.2.1 p.2.2) →
      (∀ p, ∀ t ∈ s.I, ∀ z : Point, |W p t z| ≤ 1) →
      (∀ p, ∀ t ∈ s.I, ∀ z : Point, |z.2| ≤ 17/20 → W p t z = 1) →
      (∀ p, ∀ t ∈ s.I, ‖Kd ρ s.α s.d (W p t) 0‖ ≤ epsilon s.l ^ (5/4:ℝ)) →
      Readout s D W := by
  obtain ⟨D,hD,hb⟩ := taylor GevreyBump.cutoff hα ha
  refine ⟨D,hD,?_⟩
  intro s he hl W hc hu hW h0
  subst α
  constructor
  · have h := path_velocity ha s.d_pos hc
    have heval : Continuous (fun p : (Datum s × Offset s.T s.l) × s.I => p.1.2.val p.2) :=
      continuous_fst.snd.subtypeVal.eval continuous_snd
    refine (h.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk heval))).congr ?_
    intro p
    rw [sampleValue,Compactness.rep_of_mem _ p.2.property]
    rfl
  · have h := offset_continuous hα ha s.d_pos hl hc hW
    refine (h.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))).congr ?_
    intro p
    rw [sampleMatrix,Compactness.rep_of_mem _ p.2.property]
    rfl
  · intro x a t
    have h : Continuous (W x t) := hc.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rw [sampleValue,sampleMatrix,Compactness.rep_of_mem _ t.property]
    exact (hb s.d_pos h (hu x _ t.property) (hW x _ t.property)
      (a.val t) ((a.property.1 t).trans hl)).trans (add_le_add (h0 x _ t.property) le_rfl)

/-- Both time traces converge uniformly when data and offset converge. -/
theorem readout_uniform {s : Params} {D : ℝ} {U : Datum s → Path}
    (h : Readout s D U) {ι : Type*} {L : Filter ι}
    {u : ι → Datum s} {x : Datum s} {b : ι → Offset s.T s.l} {a : Offset s.T s.l}
    (hu : Tendsto u L (𝓝 x)) (hb : Tendsto b L (𝓝 a)) :
    TendstoUniformly (fun i (t : s.I) => sampleValue s.α s.d (U (u i)) (b i) t)
      (fun t => sampleValue s.α s.d (U x) a t) L ∧
    TendstoUniformly (fun i (t : s.I) => sampleMatrix s.α s.d (U (u i)) (b i) t)
      (fun t => sampleMatrix s.α s.d (U x) a t) L := by
  let V : C((Datum s × Offset s.T s.l) × s.I, Point) := ⟨_,h.joint⟩
  let A : C((Datum s × Offset s.T s.l) × s.I, Point →L[ℝ] Point) := ⟨_,h.matrix⟩
  have he := hu.prodMk_nhds hb
  exact ⟨ContinuousMap.tendsto_iff_tendstoUniformly.mp
      ((V.curry.continuous.tendsto (x,a)).comp he),
    ContinuousMap.tendsto_iff_tendstoUniformly.mp
      ((A.curry.continuous.tendsto (x,a)).comp he)⟩

end Gsqg.Plane.RealStrip.Sample
