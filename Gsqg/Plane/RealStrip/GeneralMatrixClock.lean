module

public import Gsqg.Plane.RealStrip.GeneralMatrix
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.GeneralEarly
public import Gsqg.Plane.RealStrip.GeneralExterior

@[expose] public section

/-!
# Matrix response for the full data space

The matrix is evaluated on the very scalar selected for (S1)–(S3).
The estimates use only the zeroth exterior jet on the active bands and
are uniform in the order selected for the initial smoothing.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrixClock

open Set Filter Real
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields V₀ V₁)
open Gsqg.ComparisonGeneral (scalar Constants)
open Gsqg.ComparisonResidual (joined)
open TimeChange (physical clock freq)
open FirstScale (duration)
open Gsqg.Plane.RealStrip.GeneralMatrix (Ready Result)
open StripTimes (epsilon)
open Gsqg.StripMatrixLate (Right small_field)
open scoped Topology GraphFront

set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

variable {s : Params} {P : Weighted.Front} {he : P.ε ≤ 1/10}
    {α c C c₀ c₁ lo hi f cA CA CM : ℝ} {Cn : ℕ → ℝ}

def exteriorCost (α CM c₁ l : ℝ) :=
  Gsqg.EarlyGraph.coarse α l (2^(0+1:ℕ)) (Gsqg.ExteriorPotential.exponent CM) +
    Gsqg.EarlyGraph.rough α l (Gsqg.ComparisonExterior.roughCost α 0) c₁

theorem band_size {m : ℕ} {T K : ℝ} {V : Velocity}
    (h : EarlyGraph.BandField m K (Gsqg.ComparisonGeneral.restrict T V))
    {t : ℝ} (ht : t ∈ Icc 0 T) {z : Point} (hz : |z.2| ∈ Icc (17/20:ℝ) (23/20)) :
    ‖V t z‖ ≤ K := by
  have h' : z ∈ Gsqg.EarlyGraph.region := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  simpa only [norm_iteratedFDerivWithin_zero,Gsqg.ComparisonGeneral.restrict] using
    (h.bounds ⟨t,ht⟩).bound 0 (Nat.zero_le _) z h'

theorem field {a : ℝ} (h : Fields s) (x : Datum s) (ha : 0 ≤ a)
    (hm : exteriorCost s.α s.CM s.c₁ s.l ≤ epsilon s.l) :
    small_field a s.T s.l (V₀ x + V₁ x) := by
  intro t ht z hz
  have ht' : t ∈ Icc 0 s.T := ⟨ha.trans ht.1,ht.2⟩
  have h₀ := h.analytic x le_rfl 0
  have h₁ := h.rough x le_rfl 0
  exact (norm_add_le _ _).trans ((add_le_add
    (band_size (z := z) h₀ ht' hz)
    (band_size (z := z) h₁ ht' hz)).trans hm)

/-- The two inverses coincide on the full late window. -/
theorem same_inverse (b : Clock s lo hi f) (x : Datum s)
    (hS : 0 < duration s.c₀ f s.L) :
    EqOn (physical (b.joining x) s.T (rate x)) (physical 0 s.T (rate x))
      (Icc (-(duration s.c₀ f s.L)) 0) := by
  intro r hr
  have h := (b.join x).late.rescale
  have h₀ : clock s.T (rate x) (b.joining x) < -2*duration s.c₀ f s.L :=
    (b.join x).late.coefficients.start
  have hm : r ∈ TimeChange.span (b.joining x) s.T (rate x) :=
    ⟨by linarith [hr.1],hr.2⟩
  have ht := h.back hm
  have hfull := (b.physical_change x).left (show physical (b.joining x) s.T (rate x) r ∈
    Icc 0 s.T from ⟨(b.mem x).1.trans ht.1,ht.2⟩)
  have hright : clock s.T (rate x) (physical (b.joining x) s.T (rate x) r) = r := h.right hm
  rw [hright] at hfull
  exact hfull.symm


/-- Every selected early scalar, whatever the smoothing order, has
the asserted response. The input bounds are used only through the
clock change and the prescribed exterior fields. -/
theorem response (b : Clock s lo hi f) (x : Datum s) (h : Fields s)
    {k : Constants} {m : ℕ} {V : s.I → Point → Point} {θ : s.I → ExteriorGaussian.Source}
    {Z Y : LevelGraph.Point → ℝ} {w : EarlyKernel.Domain (b.joining x) → ℝ}
    (hready : Ready P b.valid.alpha b.valid.upper lo hi cA CA s.c s.C s.c₀ k.c s.CM s.l Cn)
    (hm : exteriorCost s.α s.CM s.c₁ s.l ≤ epsilon s.l)
    (d : GeneralEarly.Data P k m x.frame s.α s.C s.CM s.l s.Hp (b.joining x)
       (duration s.c₀ f s.L) f x.b₀ V θ Z Y (V₀ x) (V₁ x))
    (o : GeneralEarly.Output P he k m x.frame s.α s.CM s.l s.Hp s.γ s.w
       (b.joining x) f V θ Z Y (V₀ x) (V₁ x) w)
    {u K G : ℝ} {z} (g : WaveCone.Frozen P b.valid.alpha b.valid.upper f u K G z)
    (hr : Right P (WaveAssembly.seed g 0) s.l f (duration s.c₀ f s.L) (b.joining x)
      s.T (rate x) (freq f s.T x.frame.g) Z) :
    Result P s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn (rate x)
      (joined w (scalar P x.frame f Z)) := by
  obtain ⟨_,hwin⟩ := d.windows
  exact hready (H := s.Hp) (T := s.T) (F := x.frame) (a := b.joining x)
    (K := k.K) (b := x.b₀) (V := V₀ x + V₁ x) (Z := Z)
    b.valid.scale (x.continuous b.valid) b.frequency d.join (b.restricted x) d.graph
    (field h x (b.join x).start.le hm) g hr hwin.left w
    o.bound o.comparison.smooth.continuousOn o.comparison.profile

/-- Actual differentiation in the late inverse clock, including both
endpoints of the closed window. -/
theorem derivative (b : Clock s lo hi f) (x : Datum s) {W : Path}
    (h : Result P s.α s.d s.l s.T (duration s.c₀ f s.L) f cA CA Cn (rate x) W)
    {r : ℝ} (hr : r ∈ Icc (-(duration s.c₀ f s.L)) 0) :
    let A := fun v => fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ s.α s.d
      (W (physical (b.joining x) s.T (rate x) v))) 0
    let I := Icc (-(duration s.c₀ f s.L)) 0
    HasDerivWithinAt A (derivWithin A I r) I r ∧
      ‖derivWithin A I r‖ ≤ CA * s.L⁻¹^78 := by
  intro A I
  let A₀ := fun v => fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ s.α s.d
    (W (physical 0 s.T (rate x) v))) 0
  have he : EqOn A A₀ I := fun v hv =>
    congrArg (Gsqg.StripMatrixLate.path s.α s.d W) (same_inverse b x h.positive hv)
  have hd : HasDerivWithinAt A (derivWithin A₀ I r) I r :=
    (h.pointwise hr).1.congr he (he hr)
  have hi := uniqueDiffOn_Icc (neg_lt_zero.mpr h.positive) r hr
  rw [hd.derivWithin hi]
  exact ⟨hd,(h.pointwise hr).2⟩

/-- Constants applicable simultaneously to every datum, including
the rough exterior field. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    0 < GeneralMatrix.shear P α ∧
    deriv (TruncatedDrift.U α P.ε (Weighted.p P)) 0 = GeneralMatrix.shear P α ∧
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ c C c₀ c₁ CM : ℝ, 0 < c → 1 ≤ C → 0 < c₀ → 0 < c₁ →
    ∀ r : Gsqg.ComparisonProfiles.Rates c₁ C lo hi,
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
      ∀ᶠ l in atTop, Ready P hα h1 lo hi cA CA c C c₀ r.perturbation CM l Cn ∧
        exteriorCost α CM c₁ l ≤ epsilon l := by
  obtain ⟨εmax,hεmax,h⟩ := GeneralMatrix.uniform hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P hε hP lo hi hlo hhi
  obtain ⟨hβ,hval,cA,CA,hcA,hCA,hready⟩ := h P hε hP lo hi hlo hhi
  refine ⟨hβ,hval,cA,CA,hcA,hCA,?_⟩
  intro c C c₀ c₁ CM hc hC hc₀ hc₁ r
  obtain ⟨Cn,hCn,hu⟩ := hready c C c₀ r.perturbation CM hc hC hc₀ r.decay
  exact ⟨Cn,hCn,hu.and (Gsqg.EarlyGraph.cost hα hc₁ (2^(0+1:ℕ))
    (Gsqg.ExteriorPotential.exponent CM) (Gsqg.ComparisonExterior.roughCost α 0))⟩

end Gsqg.Plane.RealStrip.GeneralMatrixClock
