module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Core.Plan
public import Gsqg.Plane.RealStrip.Offset

/-! # The compact factors in the material frame -/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General

open StripSpace (Parameters Profile bounded value)

/-- Planar jets in the original width units. -/
def profiles (a : Parameters) (n : ℕ) : Set Profile :=
  {q | q ∈ bounded (a.enlarge.laterBound n) ∧
    (∀ z, value q z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z : Point, |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n) →
      |z.2| ≤ 3/4 * a.width n → value q z = 1) ∧
    ∀ z : Point, value q z ≠ 0 → |z.1| ≤ Plateau.horizontal a.α (a.L n) ∧
      |z.2| ≤ 5/4 * a.width n}

abbrev Factors (p : Plan) (a : Parameters) (n : ℕ) :=
  ↥(a.amps n) × ↥(profiles a n) × RealStrip.Offset p.T (Scales.L p.b n)

abbrev Space (p : Plan) (a : Parameters) := ∀ n, Factors p a n

variable {p : Plan} {a : Parameters} (x : Space p a)

def amplitude (n : ℕ) := (x n).1.val
def packet (n : ℕ) := StripSpace.value (x n).2.1.val
def offset (n : ℕ) := (x n).2.2
def shift (n : ℕ) : ℝ → Point := Compactness.rep (offset x n).val

def mass (j : ℕ) : ℝ := ∑' n : Set.Ici j, amplitude x n
def rest (j : ℕ) (z : Point) := ∑' n : Set.Ici j, amplitude x n * packet x n z
def normalized (n : ℕ) (z : Point) : ℝ := (mass x (n+1))⁻¹ * rest x (n+1) z

def block (j : ℕ) (z : Point) := ∑ n ∈ Finset.range j, amplitude x n * packet x n z

def trial (q : Field) (σ : ℝ) (x : Space p a) (z : Point) :=
  q z + σ ^ a.α * rest x 0 (σ⁻¹ • z)
def prefixField (q : Field) (σ : ℝ) (x : Space p a) (j : ℕ) (z : Point) :=
  scaledSeed a.α σ q z + block x j z
def normalizedTrial (q : Field) (σ : ℝ) (x : Space p a) :=
  scaledSeed a.α σ q + rest x 0

end Gsqg.Plane.Core.General
