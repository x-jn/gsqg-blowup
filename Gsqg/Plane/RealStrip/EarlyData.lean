module

public import Gsqg.EarlyData
public import Gsqg.Plane.RealStrip.ExteriorPotential
public import Gsqg.Plane.RealStrip.StripMollify

@[expose] public section

/-!
# Continuous physical data for the real strip

The projected smooth field uses all its jets. The rough field is
evaluated only after the cutoff, using the separation of its support
from the two active bands. The early solution needs no parity.
-/

noncomputable section
open Set Filter MeasureTheory Topology
namespace Gsqg.Plane.RealStrip.EarlyData

open Gsqg.EarlyData (sharp_continuous rough cut_continuous roughPart kernel)
open Gsqg.Plane.RealStrip.StripMollify (Slice)

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  {α D B C d R M γ c₁ L : ℝ}

section Smooth
open ExteriorSmooth

theorem smooth_continuous {q : P → Class α D C d R} {x : P → Point}
    (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R) (hD : 0 < D) (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hq : Continuous q) (hx : Continuous x) :
    Continuous (fun z => ExteriorPotential.velocity (q z) M (x z)) := by
  have hc := zero_lt_one.trans_le (ExteriorPotential.const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hχ := window_cut (show 0 < bandwidth (ExteriorPotential.constant C) M D by
    unfold bandwidth; positivity)
  have hG := ExteriorPotential.family hq hR hd hdR hD hC (order_bounds hM).1
  obtain ⟨hy,hx'⟩ := sharp_continuous hG hχ hx.fst hx.snd
  apply (Continuous.prodMk (Complex.continuous_re.comp hy).neg (Complex.continuous_re.comp hx')).congr
  intro z
  exact (ExteriorPotential.velocity_eq (q := q z) hR hd hdR hD hC hM (x z).1 (x z).2).symm

end Smooth

open EarlyKernel (Domain)
open EarlyHigher (Time)
open ExteriorGaussian (Source Rough)
open TimeChange (longitudinal transverse)
open MovingFrame (Mat Frame)
open Gsqg.EarlyStability (State Valid)

variable {X : Type*} [TopologicalSpace X] {T H f Q : ℝ}
  {A : X → ℝ → Mat} {F : ∀ x, Frame T (A x)}
  {t : X → ℝ} {b₀ : X → ℝ → ℝ}
  {q : X × Time T → Class α D C d R} {θ : X × Time T → Source}

/-- Fixed scales, projected smooth field in the topology of all its
jets on the box, and rough field with its L¹ topology. -/
structure Data (M γ c₁ L : ℝ) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) : Prop where
  alpha : 0 < α
  upper : α < 1
  radius : 2 ≤ R
  cutoff : 0 < d
  size : d ≤ R
  pos : 0 < D
  const : 1 ≤ C
  exponent : 1 ≤ M
  gap : γ ≤ 1/16
  regular : Continuous q
  source : Continuous θ
  support : ∀ p, Rough R γ c₁ L (θ p)

def exterior (M : ℝ) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (p : X × Time T) (z : Point) :=
  Gsqg.EarlyGraph.cutoff z • ExteriorPotential.velocity (q p) M z +
    Gsqg.EarlyGraph.cutoff z • rough α (θ p) z

def smoothPart (M : ℝ) (q : X × Time T → Class α D C d R)
    (ht : ∀ x, t x ∈ Icc 0 T) (x : X) (p : Domain (t x)) :=
  ExteriorPotential.velocity (q (x,Gsqg.EarlyStability.incl (ht x).2 p.1)) M p.2

def state (M H : ℝ) (F : ∀ x, Frame T (A x)) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (ht : ∀ x, t x ∈ Icc 0 T)
    (w : ∀ x, Domain (t x) → ℝ) (x : X) : State (t x) :=
  ⟨ClockContinuity.vel α H F x,longitudinal (F x),transverse (F x),
    Gsqg.EarlyFinal.cut Gsqg.EarlyGraph.cutoff (smoothPart M q ht x) +
      Gsqg.EarlyFinal.cut Gsqg.EarlyGraph.cutoff (roughPart α θ ht x),w x⟩

variable {ht : ∀ x, t x ∈ Icc 0 T} {w : ∀ x, Domain (t x) → ℝ}
    {u : ℕ → X} {x : X}

omit [TopologicalSpace X] in
theorem read_exterior (M H : ℝ) (F : ∀ x, Frame T (A x))
    (q : X × Time T → Class α D C d R) (θ : X × Time T → Source)
    (ht : ∀ x, t x ∈ Icc 0 T) (w : ∀ x, Domain (t x) → ℝ)
    (x : X) {r} (hr : r ∈ Icc 0 (t x)) (z : Point) :
    EarlyTransport.read (state M H F q θ ht w x).V r z =
      exterior M q θ (x,⟨r,hr.1,hr.2.trans (ht x).2⟩) z := by
  rw [EarlyTransport.read_at _ ⟨r,hr⟩]
  rfl


section Limits
variable [FirstCountableTopology X]

omit [FirstCountableTopology X] in
theorem Data.joint (h : Data M γ c₁ L q θ) {p : P → X × Time T} {z : P → Point}
    (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun i => exterior M q θ (p i) (z i)) := by
  have hs := smooth_continuous h.radius h.cutoff h.size h.pos h.const h.exponent
    (h.regular.comp hp) hz
  have hr := cut_continuous h.alpha h.upper h.gap (by linarith [h.radius] : 0 ≤ R)
    (h.source.comp hp) (fun i => h.support (p i)) hz
  exact ((Gsqg.EarlyGraph.cutoff_smooth.continuous.comp hz).smul hs).add hr

theorem Data.uniform (h : Data M γ c₁ L q θ) (hu : Tendsto u atTop (𝓝 x)) (r : ℝ) :
    TendstoUniformly
      (fun n (p : Time T × Gsqg.EarlyStability.Ball r) => exterior M q θ (u n,p.1) p.2)
      (fun p : Time T × Gsqg.EarlyStability.Ball r => exterior M q θ (x,p.1) p.2) atTop := by
  let Y := Time T × Gsqg.EarlyStability.Ball r
  let f : C(X × Y, Point) := ⟨_,
    h.joint (p := fun i : X × Y => (i.1,i.2.1)) (z := fun i => i.2.2.val)
      (continuous_fst.prodMk continuous_snd.fst) continuous_snd.snd.subtypeVal⟩
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((f.curry.continuous.tendsto x).comp hu)

theorem Data.coefficients (h : Data M γ c₁ L q θ)
    (hl : ClockContinuity.Limits α H f Q F b₀ t u x atTop)
    (hu : Tendsto u atTop (𝓝 x)) (ht : ∀ y, t y ∈ Icc 0 T) (w : ∀ y, Domain (t y) → ℝ) :
    Gsqg.EarlyStability.Coefficients (state M H F q θ ht w x) (fun n => state M H F q θ ht w (u n)) := by
  intro r δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl.ν _ hδ,
    Metric.tendstoUniformlyOn_iff.mp hl.χ _ hδ,
    Metric.tendstoUniformlyOn_iff.mp hl.shear _ hδ,
    Metric.tendstoUniformly_iff.mp (h.uniform hu r) _ hδ] with n hn hc hs he v hv
  have ha : v ∈ Icc 0 (t x) := ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
  have hb : v ∈ Icc 0 (t (u n)) := ⟨hv.1,hv.2.trans (min_le_right _ _)⟩
  have hv' : v ∈ Icc 0 T := ⟨ha.1,ha.2.trans (ht x).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.dist_eq _ _).symm.trans_le (hn _ hv').le
  · exact (Real.dist_eq _ _).symm.trans_le (hc _ hv').le
  · exact (Real.dist_eq _ _).symm.trans_le (hs _ hv').le
  · intro z hz
    rw [read_exterior _ _ _ _ _ _ _ _ ha,read_exterior _ _ _ _ _ _ _ _ hb]
    exact (dist_eq_norm _ _).symm.trans_le
      (he (⟨v,hv'⟩,⟨z,mem_closedBall_zero_iff.mpr hz⟩)).le

end Limits

variable {m : ℕ} {ρ : ℝ → ℝ} {l c C₀ : ℝ}

/-- The predecessor estimates, with a common bound on the slow
background. The terminal and solution norms themselves can vary. -/
structure Solved (m : ℕ) (l c B C₀ M H f : ℝ) (ρ : ℝ → ℝ)
    (F : ∀ x, Frame T (A x)) (q : X × Time T → Class α D C d R)
    (θ : X × Time T → Source) (ht : ∀ x, t x ∈ Icc 0 T) (w : ∀ x, Domain (t x) → ℝ) : Prop where
  order : 2 ≤ m
  size : 0 ≤ l
  positive : 0 < c
  frame : ∀ x, Gsqg.EarlyFinal.Frame l C₀ (t x) (ClockContinuity.vel α H F x)
    (longitudinal (F x)) (transverse (F x)) (ClockContinuity.lam f F x)
  bounded : ∀ x, EarlyTensor.BddJet m (StripTimes.epsilon l) (state M H F q θ ht w x).V
  solution : ∀ x, ∃ b z, EarlyTensor.BddJet m B b ∧
    Gsqg.EarlyFinal.Solution m l c (kernel α d ρ)
      (ClockContinuity.vel α H F x) (longitudinal (F x)) (transverse (F x)) Gsqg.EarlyGraph.cutoff
      (smoothPart M q ht x) (roughPart α θ ht x) b z (w x)

namespace Solved
variable (h : Solved m l c B C₀ M H f ρ F q θ ht w)
include h

omit [TopologicalSpace X] in
theorem slice (x : X) :
    Slice (EarlyTransport.read (state M H F q θ ht w x).w 0) := by
  let u : Time (t x) := ⟨0,left_mem_Icc.mpr (ht x).1⟩
  have he : EarlyTransport.read (state M H F q θ ht w x).w 0 = fun z => w x (u,z) :=
    funext fun z => EarlyTransport.read_at (w x) u z
  rw [he]
  obtain ⟨_,_,_,hs⟩ := h.solution x
  obtain ⟨_,hw⟩ := hs.bounded
  refine ⟨(hw.slice u).of_le (by exact_mod_cast (show 1 ≤ m from le_trans (by norm_num) h.order)),
    fun y => (hs.profile u y).1,?_,?_⟩
  · intro y hy
    exact (hs.profile u y).2.1 (by linarith)
  · intro y hy
    exact (hs.profile u y).2.2 (by linarith)

theorem uniform_valid (hf : ClockContinuity.Fields α H f F)
    (hu : Tendsto u atTop (𝓝 x)) :
    ∃ K, Valid K (kernel α d ρ) (state M H F q θ ht w x) ∧
      ∀ n, Valid K (kernel α d ρ) (state M H F q θ ht w (u n)) := by
  let S := insert x (range u)
  have hS : IsCompact S := hu.isCompact_insert_range
  have hj : IsCompact (S ×ˢ (univ : Set (Time T))) := hS.prod isCompact_univ
  obtain ⟨K₁,h₁⟩ := hj.exists_bound_of_continuousOn hf.speed.continuousOn
  obtain ⟨K₂,h₂⟩ := hj.exists_bound_of_continuousOn hf.frame.chi.continuousOn
  obtain ⟨K₃,h₃⟩ := hj.exists_bound_of_continuousOn hf.frame.shear.continuousOn
  let K := max (4+B) (max K₁ (max K₂ K₃))
  have hb (y : X) (hy : y ∈ S) :
      Valid K (kernel α d ρ) (state M H F q θ ht w y) := by
    obtain ⟨b,z,hb,hs⟩ := h.solution y
    refine Gsqg.EarlyStability.valid_of_solution h.size h.positive h.order (h.frame y)
      hs hb (h.bounded y) (le_max_left _ _) ?_
    intro r
    let p : X × Time T := (y,Gsqg.EarlyStability.incl (ht y).2 r)
    have hp : p ∈ S ×ˢ univ := ⟨hy,mem_univ _⟩
    exact ⟨(h₁ _ hp).trans (le_max_of_le_right (le_max_left _ _)),
      (h₂ _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (h₃ _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  exact ⟨K,hb x (mem_insert _ _),fun n => hb (u n) (mem_insert_of_mem _ (mem_range_self n))⟩

end Solved

end Gsqg.Plane.RealStrip.EarlyData
