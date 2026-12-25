module

public import Gsqg.ComparisonSolved
public import Gsqg.ComparisonForcingFamily
public import Gsqg.ComparisonScaleSelection
public import Gsqg.LateSourceAssembly
public import Gsqg.LateEvolution

@[expose] public section

/-!
# The physical source gives the assigned correction

At a fixed outer stage, the source at each point is evaluated on the
same Fourier paths as its limit. The analytic radius is chosen only once
for the family, before taking the limit of the moving selectors.
-/

noncomputable section
namespace Gsqg.ComparisonSolved

open ComparisonForcingParts (Selected weighted Slow)
open ComparisonForcingFamily (assigned)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonAssembly (cutoffLength)
open LateExteriorSpectrum (Model)
open LateSourcePhysical (Potential)
open LateSourceAssembly (Bounds)
open LateSourceLimit (term SmallAt)
open LateSpectralLimit (Disc)
open LateContraction (ball)
open Set Filter MeasureTheory
open Weighted (Front)
open EarlySpectral (Primed)
open Mixed (mixed)
open StripTimes (q nextScale)
open ComparisonProfiles (Late)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonExterior (Fields)
open TimeChange (freq)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip params Correction graph spectrum Verified Solver)
open scoped Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {a : Parameters} {c C τ c₀ lo f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo U f}
  {w : Waves P he b U D V N}

variable {R Z₀ C' B M : ℝ}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

/-- Pointwise data after pricing the actual four source pieces. The
smallness condition uses the original paths, including the atom at zero.
Identification concerns the potential before taking the x derivative. -/
def Priced (A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (d : Fields I) (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    (x : a.enlarge.space) : Prop :=
  let p := params A.prepared w x
  let W := strip w x
  let G := assigned w hs J x
  (∀ z : Disc P p, SmallAt W G (LateSourceLimit.input z.val)) ∧
  ∃ Φ : Potential P p,
    Bounds ha hu hd' W.κ B Φ (term (P := A.prepared) he hd' W G) ∧
    ∀ z : LateSpace.Space P p, ‖z‖ ≤ ball p.Q →
      ∀ t X y, (Φ.total z t X y).re = LateEvolution.actual d w x (Y x) z t X y

theorem from_source (A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (hY : ∀ x, ComparisonSlow.Selection P m K I b x (Y x))
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    (h : ∀ x, Priced A hd' d w hs J x) :
    ∃ E : Forcing A.prepared w, E.Converges ∧ E.Evolves d Y := by
  choose Φ hc using fun x => (h x).2
  let E : Forcing A.prepared w :=
    fun x => LateSourceAssembly.data A.prepared (strip w x) hd' (hc x).1
  refine ⟨E,?_,?_⟩
  · obtain ⟨ρ,hρ,hr,C₁,h₁⟩ := ComparisonForcingFamily.analytic w hy hs
      (ComparisonForcingFamily.path w J.smooth) (ComparisonForcingFamily.path w J)
    intro i r hi
    exact LateSourceLimit.common (H := assigned w hs J) he hd' E
      (fun _ _ => rfl) (fun _ _ => rfl) (strip_limit w i r hi)
      (ComparisonForcingFamily.assigned_converges w hs J hi) hρ hr h₁ (h i).1
  · intro i
    obtain ⟨hR,heq⟩ := LateSourceAssembly.solution A.prepared (strip w i) hd' (hc i).1
    exact LateEvolution.assigned (r := A.prepared) d w i hd' (hY i)
      A.slow A.leading A.tower A.tail_bound A.correction A.frequency.2
      (E.bound i) (E.data i) hR heq ((hc i).2 _ (E.bound i))

theorem actual (A : ComparisonScaleSelection.Data ha hu hf he (L (a.L 0) n) f c₀ c C τ U D V N
      R Z₀ C' lo B M n₆ n₇ m)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (h : ComparisonSpectral.Local P m a.α C CV Cw lo U (L (a.L 0) n))
    (hp : ∀ K : ℝ, 0 ≤ K → ∀ Y : a.enlarge.space → LevelGraph.Point → ℝ,
      (∀ x, ComparisonSlow.Selection P m K I b x (Y x)) →
      ∀ Z u, Selected P m K I b Y Z u →
        ∀ hs : Slow (P := P) b Y (weighted Z u b),
          ∃ J, ∀ x, Priced A hd' d w hs J x) :
    Solver d w A.prepared m := by
  apply solver A.budget
  intro K hK Y hY
  obtain ⟨Z,u,hy,hs⟩ := ComparisonForcingParts.realize b hb hlog hτ hτ' h hY
  obtain ⟨J,hJ⟩ := hp K hK Y hY Z u hy hs
  exact from_source A hd' hY hy hs J hJ

end Gsqg.ComparisonSolved
