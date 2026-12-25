module

public import Gsqg.OuterMaps
public import Gsqg.OuterProfile
public import Gsqg.ComparisonClock
public import Gsqg.EarlyData

@[expose] public section

/-! A single family of early and late solutions supplies all the
coordinates of the later response, including the true derivative. -/
noncomputable section

namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMap FirstStretch
  MovingFrame EarlyKernel ComparisonAssembly Scales
open scoped Topology

set_option maxRecDepth 16000

theorem joint_matrix {X : Type*} [TopologicalSpace X] {T : ℝ}
    (A : X → Icc 0 T → Mat) (h : ∀ x, Continuous (A x))
    (u : Continuous fun x => UniformFun.ofFun (A x)) :
    Continuous fun z : X × Icc 0 T => A z.1 z.2 := by
  let B : X → C(Icc 0 T,Mat) := fun x => ⟨A x,h x⟩
  have hb : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (UniformFun.tendsto_iff_tendstoUniformly.mp (u.tendsto x))
  exact (hb.comp continuous_fst).eval continuous_snd

variable {a : Parameters} {γ c C τ c₀ β cA CA lo hi CV Cw : ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}

/-- Both level graphs and the two exterior terms refer to one clock. -/
structure Profiles (I : Inputs s γ GevreyBump.ρ CV Cw)
    (P : Weighted.Front) (k : ComparisonGeneral.Constants) (m : ℕ)
    (c₀ lo hi : ℝ) where
  f : ℝ
  clock : ComparisonClock.Clock s c₀ lo hi f
  Z : a.enlarge.space → LevelGraph.Point → ℝ
  Y : a.enlarge.space → LevelGraph.Point → ℝ
  V₀ : a.enlarge.space → Velocity
  V₁ : a.enlarge.space → Velocity
  data : ∀ x, ComparisonGeneral.Data P k m I.E x (clock.joining x)
    (FirstScale.duration c₀ f (L (a.L 0) (n+1))) f
    (ComparisonClock.reference s x) (Z x) (Y x) (V₀ x) (V₁ x)

variable {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {k : ComparisonGeneral.Constants} {m : ℕ}

namespace Profiles
variable (p : Profiles I P k m c₀ lo hi)

abbrev Section := ∀ x, Domain (p.clock.joining x) → ℝ

def q (w : p.Section) (x : a.enlarge.space) : Field :=
  ComparisonGeneral.initial a.α (a.L 0) Cw n (p.clock.joining x) (w x)

def path (w : p.Section) (x : a.enlarge.space) : Path :=
  ComparisonResidual.joined (w x) (ComparisonGeneral.scalar P (s.frame x) p.f (p.Z x))

def resolved (he : P.ε ≤ 1/10) (w : p.Section) : Prop :=
  ∀ x, ComparisonGeneral.Output P he k m I.E x (p.clock.joining x)
    p.f (p.Z x) (p.Y x) (p.V₀ x) (p.V₁ x) (w x)

def A (w : p.Section) (x : a.enlarge.space) (t : ℝ) : Mat :=
  fderiv ℝ (Kernel.convolve
    (VelocityPhysical.cutoff a.α GevreyBump.ρ (cutoffLength a.α (a.L 0) Cw n))
    (p.path w x t)) 0

def ν (x : a.enlarge.space) :=
  TimeChange.speed a.α (H (a.L 0) (n+1)) (time (a.L 0)) (s.frame x).g

/-- Remaining pointwise matrix estimates and dependence of the two outputs.
The derivative here is fixed by the scalar. -/
structure Control (w : p.Section) (cA CA β : ℝ) : Prop where
  initial : ∀ z, Continuous fun x => p.q w x z
  cont : ∀ x, Continuous fun t : Icc 0 (time (a.L 0)) => p.A w x t
  uniform : Continuous fun x => UniformFun.ofFun
    (fun t : Icc 0 (time (a.L 0)) => p.A w x t)
  trace : ∀ x t, t ∈ Icc 0 (time (a.L 0)) → traceless (p.A w x t)
  entries : ∀ x,
    let l := L (a.L 0) (n+1)
    AssignedStretch.Entries (time (a.L 0)) (Q (a.L 0) (n+1)) l
      (FirstScale.duration c₀ p.f l) β cA CA p.f τ (ν (s := s) x) (p.A w x)

def packet {w : p.Section} (hq : ∀ x, PlaneResult a n (p.q w x))
    (hc : p.Control w cA CA β) : Packet s c₀ β cA CA lo hi where
  f := p.f
  range := p.clock.frequency
  q := p.q w
  shape := hq
  continuous := hc.initial
  A := ⟨_, joint_matrix _ hc.cont hc.uniform⟩
  trace z := hc.trace z.1 z.2 z.2.property
  U := p.A w
  restrict _ _ := rfl
  entries := hc.entries

theorem produce (he : P.ε ≤ 1/10) (hw : 2 ≤ Cw)
    (hl : OuterProfile.Local P he k a.α γ Cw m (L (a.L 0) n) ∧
      2 ≤ Q (a.L 0) (n+1))
    (hshape : ∀ x (w : Domain (p.clock.joining x) → ℝ),
      ComparisonGeneral.Output P he k m I.E x (p.clock.joining x)
        p.f (p.Z x) (p.Y x) (p.V₀ x) (p.V₁ x) w →
      PlaneResult a n (ComparisonGeneral.initial a.α (a.L 0) Cw n (p.clock.joining x) w))
    (control : ∀ w, p.resolved he w → p.Control w cA CA β) :
    Nonempty (Response I c₀ β cA CA lo hi) := by
  have loc : OuterProfile.Local P he k a.α γ Cw m (L (a.L 0) n) := hl.1
  have out := fun x : a.enlarge.space => loc (a := a.enlarge) (b := a.L 0) (j := n)
    (G := I.G) (v := v) (E := I.E) (x := x) rfl rfl (p.data x)
  choose w h using out
  have hc := control w h
  exact ⟨p.packet (w := w) (fun x => hshape x (w x) (h x)) hc,p.path w,
    fun x => (h x).comparison.strip ha hu GevreyBump.cutoff hl.2 hw,
    fun _ _ => rfl⟩

end Profiles
end Gsqg.Outer
