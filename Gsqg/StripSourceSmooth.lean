module

public import Gsqg.StripMatrix
public import Gsqg.SmoothTopology

@[expose] public section

/-!
# Smooth dependence under the common flow in Proposition 6.13

All spatial derivatives vary continuously in the parameter, uniformly on
the closed time interval and the period cell. Each passive field is the
pullback by the very flow of the full series. This applies to the whole
tail without interchanging the transport equation with an infinite sum.
-/

noncomputable section
namespace Gsqg.StripSource

open Set Filter Topology
open StripSpace StripSpace.Parameters
open SmoothTopology (D observe curve)
open MixedDeriv (jet)
open SobolevEmbedding (smooth_sub)
open PicardEnergy (Step)
open scoped ContDiff

set_option maxRecDepth 10000
set_option maxHeartbeats 950000

section Initial

variable {X : Type*} [TopologicalSpace X]

/-- Subtraction in the topology of uniform derivative seminorms. -/
theorem continuous_difference {F G : X → D} (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun x => (⟨(F x).val - (G x).val,
      smooth_sub (F x).smooth (G x).smooth⟩ : D)) := by
  apply SmoothTopology.inducing.continuous_iff.mpr
  apply continuous_pi
  intro p
  have hf' := (continuous_apply p).comp (SmoothTopology.inducing.continuous_iff.mp hf)
  have hg' := (continuous_apply p).comp (SmoothTopology.inducing.continuous_iff.mp hg)
  exact (hf'.sub hg').congr fun x => ContinuousMap.ext fun z =>
    (congrFun (SmoothTopology.jet_sub (F x) (G x) p) z).symm

def constant (r : ℝ) : D := ⟨fun _ => r,contDiff_const,fun _ _ => rfl⟩

theorem constant_word (i : Fin 2) (p : List (Fin 2)) (r : ℝ) :
    jet (i::p) (constant r).val = 0 := by
  induction p generalizing i with
  | nil => funext z; simp [constant]
  | cons j p ih =>
    rw [MixedDeriv.jet_cons,ih]
    funext z
    simp

theorem continuous_constant : Continuous constant := by
  apply SmoothTopology.inducing.continuous_iff.mpr
  apply continuous_pi
  intro p
  apply ContinuousMap.continuous_of_continuous_uncurry
  cases p with
  | nil => exact continuous_fst
  | cons i p =>
    apply (continuous_const (y := (0:ℝ))).congr
    exact fun z => (congrFun (constant_word i p z.1) z.2).symm

theorem continuous_initial [FirstCountableTopology X] {g : X → Field}
    (hg : ∀ x, SmoothPeriodic (g x))
    (hd : ∀ n, Continuous fun p : X × Point => iteratedFDeriv ℝ n (g p.1) p.2) :
    Continuous fun x => (⟨g x,hg x⟩ : D) := by
  apply SeqContinuous.continuous
  intro u x hu
  exact SmoothTopology.tendsto (StripMatrix.initial hg hd hu)

end Initial

variable {a : Parameters} {T : ℝ}

theorem series_continuous (h : StripData.Conclusions a) (s : Set ℕ) :
    Continuous (fun x : a.space => (⟨a.series s x,h.smooth s x⟩ : D)) := by
  let : TopologicalSpace.MetrizableSpace a.space := h.metrizable
  refine continuous_initial (h.smooth s) ?_
  intro k
  obtain ⟨G,hG⟩ := h.continuous s k
  exact ((G.continuous.comp continuous_fst).eval continuous_snd).congr fun p => hG p.1 p.2

theorem profile_continuous (j : ℕ) :
    Continuous (fun x : a.space =>
      (⟨profile x j,(a.stripBounds x.property).regular j⟩ : D)) := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  refine continuous_initial (g := fun x : a.space => profile x j)
    (fun x => (a.stripBounds x.property).regular j) ?_
  intro k
  simp only [a.component_derivatives]
  exact ((continuous_apply k).comp ((a.continuous_component j).comp continuous_fst)).eval
    continuous_snd

/-- The target topology is the compact-open one on paths into C∞. -/
def SmoothPaths (P : a.space × Icc 0 T → Field) : Prop :=
  ∃ F : C(a.space,C(Icc 0 T,D)), ∀ x t, (F x t).val = P (x,t)

namespace Family

variable (v : Family a T)

/-- The active field and a passive field with arbitrary smooth initial
family are continuous in the same topology of paths. -/
theorem active_passive (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    {g : a.space → D} (hg : Continuous g) :
    SmoothPaths (a := a) (T := T) (fun p => v.θ p.1 p.2) ∧
    SmoothPaths (a := a) (T := T) (fun p => (g p.1).val ∘ v.back p) := by
  choose q hq hq₀ hd hback using fun x => v.passive x (g x).smooth
  have hk (x) : Step a.α T (g x).val (v.θ x) (q x) (v.u x) :=
    ⟨(hq x).positive,hq₀ x,fun _ ht => (Lifetime.slice (v.solves x) ht).1.continuous,
      (hq x).smooth,(v.solves x).velocitySmooth,(hq x).periodic,(v.solves x).velocityPeriodic,
      (v.solves x).law,hd x⟩
  obtain ⟨x,hx⟩ := h.nonempty
  have hT := (v.solves ⟨x,hx⟩).positive
  have hc := SmoothTopology.continuous_family hα h1 (series_continuous h univ) hg
    v.solves hk hT
  exact ⟨⟨⟨_,hc.fst⟩,fun _ _ => rfl⟩,⟨⟨_,hc.snd⟩,hback⟩⟩

theorem smooth_strip (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) (j : ℕ) :
    SmoothPaths (a := a) (v.strip j) :=
  (v.active_passive hα h1 h (profile_continuous (a := a) j)).2

theorem smooth_tail (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) (j : ℕ) :
    SmoothPaths (a := a) (v.tail j) :=
  (v.active_passive hα h1 h (series_continuous h (Ioi j))).2

theorem smooth_centered (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) (j : ℕ) :
    SmoothPaths (a := a) (v.centeredSum j) := by
  have h₀ := continuous_difference (series_continuous h univ) (series_continuous h (Ioi j))
  have h₁ : Continuous (fun x : a.space => constant
      (∑ i ∈ Finset.range (j+1), a.amplitude x i)) :=
    continuous_constant.comp (continuous_finsetSum _ fun i _ => a.continuous_amplitude i)
  obtain ⟨F,hF⟩ := (v.active_passive hα h1 h (continuous_difference h₀ h₁)).2
  refine ⟨F,fun x t => ?_⟩
  rw [hF]
  funext z
  change a.series univ x (v.back (x,t) z) - v.tail j (x,t) z -
    (∑ i ∈ Finset.range (j+1), a.amplitude x i) = v.centeredSum j (x,t) z
  have ha : a.series univ x (v.back (x,t) z) = v.θ x t z := by
    rw [StripData.series_univ]
    exact (v.physical_series (x,t) z).symm
  rw [ha,v.centered_split h j (x,t)]
  ring

/-- Proposition 6.13, smooth dependence on the entire compact class
of input profiles and amplitudes, prior to taking any fixed point. -/
theorem smooth_paths (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) :
    SmoothPaths (a := a) (T := T) (fun p => v.θ p.1 p.2) ∧
    ∀ j, SmoothPaths (a := a) (v.strip j) ∧ SmoothPaths (a := a) (v.tail j) ∧
      SmoothPaths (a := a) (v.centeredSum j) :=
  ⟨(v.active_passive hα h1 h (series_continuous h univ)).1,fun j =>
    ⟨v.smooth_strip hα h1 h j,v.smooth_tail hα h1 h j,v.smooth_centered hα h1 h j⟩⟩

end Family
end Gsqg.StripSource
