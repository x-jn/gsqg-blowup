module

public import Gsqg.FirstNonlinearClosing
public import Gsqg.FirstExteriorSystem
public import Gsqg.FirstParityContinuous
public import Gsqg.FirstImageContinuous
public import Gsqg.FirstImageParity

@[expose] public section

/-! # First-strip source bounds at the selected physical period -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront ContDiff
namespace Gsqg.FirstNonlinear
open GraphLinear (Data)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible nm factor)
open FirstNonlinearCut (IntegerModes)
open GevreyBump (ρ)
open FirstScale (waveCount)
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

variable {N : ℕ} {F : Front} {L l B D p C Z M : ℝ}
    {P : Data (both F)} {hN : 0 < N} {m : ℝ≥0∞}

def atPeriod (P : Data (both F)) (l : ℝ) (hl : 0 ≤ l) (p : ℝ) : Data (both F) :=
  { P with L := l, scale := hl, χ := fun t => ρ (t/(p/8))
           cutoff := GevreyBump.measurable.comp (by fun_prop)
           bounded := fun _ => GevreyBump.abs_le _ }

theorem atPeriod_even (P : Data (both F)) (hl : 0 ≤ l) (p t : ℝ) :
    (atPeriod P l hl p).χ (-t) = (atPeriod P l hl p).χ t := by
  simp only [atPeriod,neg_div,GevreyBump.even]

namespace System

/-- Changing the physical cutoff does not change any estimates on
the inputs to the first-variation map. -/
theorem localize_control (P : Data (both F)) (hl : 0 ≤ l) (p : ℝ)
    {w : Curve hN (SourceCoupling.atScale P l hl) L}
    (h : FirstWaveFamily.Control hN (SourceCoupling.atScale P l hl) L w m) :
    FirstWaveFamily.Control hN (atPeriod P l hl p) L w m := by
  obtain ⟨M,T,hm,hc⟩ := h.split
  refine ⟨h.nonnegative,h.small,M,T,hm,fun t => ?_⟩
  obtain ⟨A,B,hb,he⟩ := hc t
  exact ⟨A,B,⟨hb.slow,hb.leading,hb.tail,hb.slow_bound,hb.leading_bound,hb.tail_bound,hb.pair⟩,he⟩

theorem Prices.large {c : ℝ} (P : Data (both F)) (hc : 0 < c) (A : ℝ)
    (hB : 0 ≤ B) (D C Z M : ℝ) (hm : m < ⊤)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : Function.Periodic f 1) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ 32*D*(B+2) ≤ L ∧
      ∀ l ∈ Icc c A, ∀ hl : 0 ≤ l,
        let N := waveCount P.α L
        let p := 2*Real.pi/(l/(N:ℝ))
        let Q := atPeriod P l hl p
        ∃ hp : 64 ≤ p, ∀ {hN : 0 < N} (s : System hN Q L l D B),
          IntegerModes (values s.w) →
          FirstWaveFamily.Control hN (SourceCoupling.atScale P l hl) L s.w m →
          Prices s hp (FirstMultiplier.dilate f p P.α) m C Z M := by
  filter_upwards [FirstNonlinearCut.actual P.small P.upper F hc A hB hf hf',
    uniform_rates P B D A C Z M (FirstShiftLoss.constant_finite P hm),
    FirstShiftLoss.large P hm] with L hv h hshift
  refine ⟨hshift.1,h.2.1,?_⟩
  intro l hl hl' N p Q
  obtain ⟨hp,ht⟩ := hv l hl
  exact ⟨hp,fun {hN} s hi hw =>
    ⟨⟨ρ,GevreyBump.measurable,GevreyBump.range,GevreyBump.cutoff.plateau,rfl⟩,
     h.2.2.2.2 l ⟨hc.trans_le hl.1,hl.2⟩,fun u => ht (R L l) u,
     hi,localize_control P hl' p hw,hshift.2.2,h.2.2.1,h.2.2.2.1⟩⟩

open Mixed (firstGrid)
open FirstParity (Input Output)
open FirstNonlinearImage (Image)
open ExteriorRescaling (CellSource)
open FirstNonlinearExterior (Operator Scaled)

variable {K : ℝ} {x : Family F} {hp : 64 ≤ p} {e : ℝ → ℝ}
    {s : System hN P L l D B} {w : Weights p} {q : Times L → CellSource}
    {τ : ExteriorComposition.Scale P.α l N} {A : ℝ≥0∞}
    {G H : Field F hN L l}

structure Internal (s : System hN P L l D B) (w : Weights p) where
  Q : Family F → Vector L F
  W : Vector L F
  Y : Family F → Vector L F
  graph : ∀ x, Admissible L l N x → Represents hN P 0 (s.w+s.u x) 0 (Q x)
  wave : Represents hN (KernelCutoff.fullData P) 0 s.w 0 W
  image : ∀ x, Admissible L l N x → ∀ t, Image hN l (s.total x t) 0 w (Y x t)

theorem Internal.nonempty (s : System hN P L l D B) (hw : ImageData p P.α K B L w) :
    Nonempty (Internal s w) := by
  obtain ⟨Q,W,hQ,hW⟩ := s.nonlinear_exists
  obtain ⟨Y,hY⟩ := s.image_exists hw
  exact ⟨Q,W,Y,hQ,hW,hY⟩

theorem add_output {U V : Vector L F} (hu : Output hN U) (hv : Output hN V) :
    Output hN (U+V) where
  measurable j := (hu.measurable j).add (hv.measurable j)
  real j t := by simp only [Pi.add_apply,hu.real,hv.real,map_add]
  even j t y hy := by
    have h (u v : VerticalJet.Jet (both F) 1) (r : ℝ) :
        GraphEnergy.toFun F 1 (u+v) r =
        GraphEnergy.toFun F 1 u r + GraphEnergy.toFun F 1 v r := by
      simp only [GraphEnergy.toFun,map_add,VerticalJet.rep_add,Pi.add_apply]
    simp only [Pi.add_apply,h,hu.even j t y hy,hv.even j t y hy,map_add]

structure Compatible (s : System hN P L l D B) (w : Weights p) (K : ℝ) : Prop where
  cutoff : ∀ r, P.χ (-r) = P.χ r
  small : F.ε ≤ 1/10
  input : Input hN (values s.w)
  continuous : ∀ j, Continuous (fun t => values s.w t (firstGrid N hN j))
  image : ImageData p P.α K B L w
  mirror : FirstImageParity.Symmetric w

structure FieldData {α : ℝ} (τ : ExteriorComposition.Scale α l N)
    (q : Times L → CellSource) (A : ℝ≥0∞) (G H : Field F hN L l) : Prop where
  continuous : Continuous q
  symmetric : ∀ i, FirstExteriorParity.symmetric (q i)
  operator : Operator τ (both F) q (R L l) G H A
  scaled : Scaled τ (both F) (R L l) G H L

variable (a : Internal s w)

theorem Internal.continuous (hp : 64 ≤ p) (hs : Compatible s w K)
    (hd : FieldData τ q A G H) (hx : Admissible L l N x) (j : ℤ) :
    Continuous (fun t => s.raw hp a.Q a.W a.Y G x t (firstGrid N hN j)) := by
  have hh := FirstExteriorSystem.ball_continuous s hx hs.continuous
  have hI := FirstParityContinuous.system hN P s hs.cutoff hs.input hs.continuous hx
    (a.graph x hx) a.wave
  have hj := (FirstImageContinuous.jets_zero s.radius (s.total x)).trans (s.small' hx)
  have hz : jets N (fun _ => 0) (s.total x) ≤ 1/2 := hj.trans
    (by rw [one_div,one_div]; exact ENNReal.inv_le_inv.mpr (by norm_num))
  have hi := FirstImageContinuous.continuous hN hs.image.positive hs.image.nonneg
    hs.image.weights hs.image.radius hz (s.valid x) hh (a.image x hx) j
  have he := FirstExteriorSystem.time s τ hs.small hd.continuous hd.operator hs.continuous hx j
  have hl := (FirstNonlinearCut.continuous_time P.small P.upper hp l 0 (s.total x)
    (firstGrid N hN j) (hh j)).1
  exact ((hl.add (hI.2 j)).add hi).add he

end System
end Gsqg.FirstNonlinear
