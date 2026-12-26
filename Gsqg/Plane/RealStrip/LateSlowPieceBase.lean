module

public import Gsqg.LateSlowPiece
public import Gsqg.Plane.RealStrip.LateClock
public import Gsqg.Plane.RealStrip.ExteriorPotential
public import Gsqg.Plane.RealStrip.SlowSymmetry

@[expose] public section

/-!
# Projected stream and the physical bracket on a real strip

At every physical time the projected field is evaluated using the given
jet. Differentiability of the physical bracket only uses admissibility
of the graph and differentiability of the potential on the two bands.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
namespace Gsqg.Plane.RealStrip.LateSlowPiece

open Weighted (Front)
open Mixed (mixed)
open Gsqg.Plane.RealStrip.LateClock (Piece)
open VerticalJet (domain)
open GraphIncrement (profile)
open StarProduct (synth)
open LevelGraph (shape bands bracket)
open LevelVelocity (Gd)
open SlowProfile (output)
open SlowStrip (Scales)
open Gsqg.Plane.RealStrip.ExteriorPotential (projectedReal)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

export Gsqg.LateSlowPiece (mass_density synth_density force density measurable small
  bracket_scale graph_image)

variable {P : Front} {p : Scales} {m : ℕ}
    {α D CV M R d T τ : ℝ} {lam : ℝ → ℝ}

/-- The projected stream alone, before composing either exterior
potential with a perturbed graph. -/
def stream (M : ℝ) (V : Icc 0 T → Class α D CV (D/(100*M)) R) :=
  EarlyTransport.read (S := T) (fun z => projectedReal (V z.1) M z.2)

theorem stream_at (V : Icc 0 T → Class α D CV (D/(100*M)) R)
    (t : Icc (0:ℝ) T) (z : Point) :
    stream M V t z = projectedReal (V t) M z :=
  EarlyTransport.read_at _ _ _

theorem stream_zero (V : Icc 0 T → Class α D CV (D/(100*M)) R)
    (hV : ∀ t, (V t).val = 0) (t : Icc (0:ℝ) T) : stream M V t = 0 := by
  rw [funext (stream_at V t),ExteriorPotential.projectedReal_zero (hV t)]

section Slices
variable {u : p.Fourier (domain P.ε) m}

theorem value (hm : 1 ≤ m) (hu : SlowSymmetry.Valid u)
    (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands P.ε) :
    profile (synth mixed (density hm u t) x) y = (output u ((t,x),y) : ℂ) := by
  rw [density,p.clamp_eq,synth_density (Gsqg.SlowDiagonal.integrable_slice hm u t),
    Gsqg.SlowDiagonal.synth_slice]
  exact hu.eq t x hy

end Slices

variable {Y : LevelGraph.Point → ℝ}

section Bracket
open LevelGraph (W cylinder)
variable {U : LevelGraph.Point → ℝ} {t x y K' : ℝ}

theorem admissible (g : Piece P τ T lam Y U K') (he : P.ε ≤ 1/10) (hk : K' ≤ 1/32) :
    LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Y := by
  obtain ⟨u,hm,hb,hu⟩ := g.spectrum
  exact LevelVelocity.of_mass P.small.1 he (LevelVelocity.smooth_p P).continuous
    (Weighted.p_odd P) (LevelVelocity.support_p P) g.smooth hm
    (fun t ht => (hb t ht).trans (ENNReal.ofReal_le_ofReal hk))
    (fun t ht x y hy => by rw [hu t ht x y hy,Complex.ofReal_re])

/-- A single spatial differentiability lemma works for both the
projected slow bracket and the total bracket. Away from the two
bands we first choose a measurable version of the graph. -/
theorem bracket_differentiable (g : Piece P τ T lam Y U K')
    (he : P.ε ≤ 1/10) (hk : K' ≤ 1/32) (hτ : τ < T)
    (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (ht : t ∈ Icc τ T) (hl : lam t ≠ 0) (hy : y ∈ bands P.ε)
    (x a b : ℝ) {Ψ : Point → ℝ}
    (hΨ : ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ Ψ (X,Y)) :
    DifferentiableAt ℝ (bracket (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y a b Ψ t y) x := by
  classical
  have H := admissible g he hk
  let S := shape (Icc τ T) (bands P.ε)
  let Y' := S.piecewise Y (fun _ => 0)
  have hS : MeasurableSet S :=
    (measurableSet_Icc.prod MeasurableSet.univ).prod (measurableSet_Icc.union measurableSet_Icc)
  have hY' : Measurable Y' :=
    H.smooth.continuousOn.measurable_piecewise continuousOn_const hS
  have hy' : EqOn Y' Y S := fun _ hw => piecewise_eq_of_mem _ _ _ hw
  have A : LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Y' := by
    refine ⟨H.positive,H.narrow,H.density,H.odd,H.support,H.smooth.congr hy',
      fun _ hw => (hy' hw).symm ▸ H.small _ hw,?_⟩
    intro w hw
    rw [fderivWithin_congr' hy' hw]
    exact H.slope w hw
  let L : ℝ → ℝ := fun _ => lam t
  have hw : ContDiffOn ℝ 1 (W (Weighted.p P) L Y') (cylinder (Icc τ T)) := by
    simpa using A.W_smooth (lam := L) (uniqueDiffOn_Icc hτ) 0 contDiffOn_const
      (LevelVelocity.smooth_p P) (by simpa using A.smooth)
  have hg := LevelVelocity.Gd_integrable GevreyBump.cutoff hα ha hd
  have hp (z : Point) := LevelGraph.potential_derivative hg
    (LevelVelocity.compact GevreyBump.cutoff.support hd) hw ht z
    (LevelGraph.integrable_potential (lam := L) hg A.integrable hY' t z.1 z.2)
  have hYx : DifferentiableWithinAt ℝ Y' S ((t,x),y) :=
    A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩
  have hc := HasFDerivWithinAt.comp_hasDerivAt (𝕜 := ℝ)
    (l := Y') (t := S) (f := fun r : ℝ => ((t,r),y)) x hYx.hasFDerivWithinAt
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
    (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))
  have hv : DifferentiableAt ℝ (fun u => y + Y' ((t,u),y)) x :=
    hc.differentiableAt.const_add y
  have hpos := graph_image A ht hy x
  have hψ := hΨ (x/lam t) _ hpos.1 hpos.2
  let z : ℝ → Point := fun r => (r/lam t,y+Y' ((t,r),y))
  have hz : DifferentiableAt ℝ z x := (differentiableAt_id.div_const _).prodMk hv
  rw [bracket_scale (lam' := L) (show lam t = L t from rfl),
    ← LevelGraph.bracket_congr hy' (fun _ => H.support_bands) ht hy,
    LevelGraph.bracket_eq hg A.integrable A.zero hY' (show L t ≠ 0 from hl)]
  exact ((((hp (z x)).differentiableAt.const_mul a).add hψ).comp x hz).sub
    ((hv.pow 2).const_mul (b/2))

end Bracket

/-- The projected potential needs differentiability on the open bands. -/
structure Regular (Ψ : Point → ℝ) : Prop where
  diff : ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ Ψ (X,Y)

end Gsqg.Plane.RealStrip.LateSlowPiece
