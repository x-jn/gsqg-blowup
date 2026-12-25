module

public import Gsqg.StripMatrixAssigned
public import Gsqg.FirstStage

@[expose] public section

/-!
# Common entry constants in Lemma 7.1

The same constants have to work in (S4) and in (S₁)(iii) before the
stretching constants are selected. Decreasing the lower constant and
increasing the upper constant preserves all four entry derivatives and
every underlying datum, including the velocity matrix and the two
physical parts of the assigned solution.
-/

noncomputable section
namespace Gsqg
open Set MovingFrame FirstStretch StripSpace StripSource Outer

set_option maxRecDepth 16000

variable {T Q L S β cA CA cA' CA' f τ : ℝ} {ν : ℝ → ℝ} {U : ℝ → Mat}

/-- The quantitative part of (S4) used in the matrix assignment. -/
theorem AssignedStretch.Entries.weaken
    (h : AssignedStretch.Entries T Q L S β cA CA f τ ν U)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') :
    AssignedStretch.Entries T Q L S β cA' CA' f τ ν U := by
  have reg := mul_le_mul_of_nonneg_right hu (show 0 ≤ (L⁻¹)^78 by positivity)
  have bnd (t : ℝ) (ht : t ∈ Icc 0 T) (hs : TimeChange.clock T ν t ∈ Icc (-S) 0) :
      FirstScale.entryBounds cA' CA' (Stretch.wave L⁻¹ f (TimeChange.clock T ν t))
        ((L⁻¹)^400) (Stretch.entries (U t)).b (Stretch.entries (U t)).a
        (Stretch.entries (U t)).c := by
    have q : FirstScale.entryBounds cA CA (Stretch.wave L⁻¹ f (TimeChange.clock T ν t))
        ((L⁻¹)^400) (Stretch.entries (U t)).b (Stretch.entries (U t)).a
        (Stretch.entries (U t)).c :=
      ⟨(h.upper t ht hs).1,(h.upper t ht hs).2,h.diag t ht hs,h.lower t ht hs⟩
    exact q.weaken (by unfold Stretch.wave; positivity) hl hu le_rfl
  exact ⟨h.start,fun t ht hs => ⟨(bnd t ht hs).1,(bnd t ht hs).2.1⟩,
    fun t ht hs => (bnd t ht hs).2.2.1,fun t ht hs => (bnd t ht hs).2.2.2,
    h.reg11.weaken reg,h.reg12.weaken reg,h.reg21.weaken reg,h.reg22.weaken reg⟩

/-- The same change for the first strip on its own time interval. -/
theorem Outer.Prediction.FirstEntries.weaken
    (h : Prediction.FirstEntries cA CA f τ L U) (hl : cA' ≤ cA) (hu : CA ≤ CA') :
    Prediction.FirstEntries cA' CA' f τ L U := by
  have reg := mul_le_mul_of_nonneg_right hu (show 0 ≤ freq L by unfold freq; positivity)
  have bnd (t : ℝ) (ht : t ∈ full L) :
      FirstScale.entryBounds cA' CA' (waveAt L f t) ((L⁻¹)^400)
        (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c := by
    have q : FirstScale.entryBounds cA CA (waveAt L f t) ((L⁻¹)^400)
        (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c :=
      ⟨(h.B12 t ht).1,(h.B12 t ht).2,h.B11 t ht,h.B21 t ht⟩
    exact q.weaken (by unfold waveAt Stretch.wave; positivity) hl hu le_rfl
  exact ⟨fun t ht => ⟨(bnd t ht).1,(bnd t ht).2.1⟩,fun t ht => (bnd t ht).2.2.1,
    fun t ht => (bnd t ht).2.2.2,h.reg11.weaken reg,h.reg12.weaken reg,
    h.reg21.weaken reg,h.reg22.weaken reg⟩

variable {γ c C c₀ lo hi CV Cw : ℝ} {a : Parameters}
  {v : Family a.enlarge (time (a.L 0))}

/-- Change just the constants in the first assignment. -/
def Outer.FirstStage.weaken (z : FirstStage a v γ cA CA f τ)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : FirstStage a v γ cA' CA' f τ :=
  ⟨z.W,z.solution,z.initial,z.continuous,z.matrix,z.trace,
    fun x => (z.entries x).weaken hl hu⟩

theorem Outer.FirstStage.weaken_W (z : FirstStage a v γ cA CA f τ)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : (z.weaken hl hu).W = z.W := rfl

theorem Outer.FirstStage.weaken_A (z : FirstStage a v γ cA CA f τ)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : (z.weaken hl hu).A = z.A := rfl

theorem Outer.FirstStage.weaken_prediction (z : FirstStage a v γ cA CA f τ)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') (hs : FirstPlateau.Small a.enlarge (time (a.L 0)) γ)
    (hδ : a.δ ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    (z.weaken hl hu).prediction hs hδ ht ht' = z.prediction hs hδ ht ht' := rfl

variable {ha : 0 < a.α} {h1 : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n : ℕ} {s : Stage (a := a) v ha h1 hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {P : Weighted.Front}
  {k : ComparisonGeneral.Constants} {m : ℕ}
  {p : Profiles I P k m c₀ lo hi} {w : p.Section}

/-- The solution section and its actual derivative remain fixed. -/
theorem StripMatrixAssigned.Matrices.weaken
    (h : StripMatrixAssigned.Matrices p w cA CA) (hl : cA' ≤ cA) (hu : CA ≤ CA') :
    StripMatrixAssigned.Matrices p w cA' CA' :=
  ⟨h.cont,h.trace,fun x => (h.entries x).weaken hl hu⟩

theorem Outer.Profiles.Control.weaken (h : p.Control w cA CA β)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : p.Control w cA' CA' β :=
  ⟨h.initial,h.cont,h.uniform,h.trace,fun x => (h.entries x).weaken hl hu⟩

def Outer.Packet.weaken (q : Packet s c₀ β cA CA lo hi)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : Packet s c₀ β cA' CA' lo hi :=
  ⟨q.f,q.range,q.q,q.shape,q.continuous,q.A,q.trace,q.U,q.restrict,
    fun x => (q.entries x).weaken hl hu⟩

def Outer.Response.weaken {ρ : ℝ → ℝ} {J : Inputs s γ ρ CV Cw}
    (r : Response J c₀ β cA CA lo hi) (hl : cA' ≤ cA) (hu : CA ≤ CA') :
    Response J c₀ β cA' CA' lo hi :=
  ⟨r.p.weaken hl hu,r.W,r.strip,r.matrix⟩

def Outer.Realized.weaken {ρ : ℝ → ℝ} (r : Realized s γ c₀ β cA CA lo hi ρ CV Cw)
    (hl : cA' ≤ cA) (hu : CA ≤ CA') : Realized s γ c₀ β cA' CA' lo hi ρ CV Cw :=
  ⟨r.packet.weaken hl hu,r.geometry,r.exterior,r.W,r.strip,r.matrix⟩

end Gsqg
