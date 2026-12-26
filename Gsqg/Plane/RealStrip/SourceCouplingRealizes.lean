module

public import Gsqg.SourceCouplingRealizes
public import Gsqg.Plane.RealStrip.SourceCouplingInputs
public import Gsqg.Plane.RealStrip.LateSourcePhysical

@[expose] public section

/-!
# Physical realization of the nonlinear source on real corrections

The series identity and removal of the zero atom hold for all graph
coefficients. Apply them to the real direction in the common packet.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingRealizes

open Weighted (Front both)
open GraphLinear (Data)
open VerticalJet (Jet)
open Mixed (mixed)
open Gsqg.LateSourceScale (Initial)
open LateSpace (Params)
open Correction (Space)
open SourceCoupling (Q)
open Gsqg.SourceCouplingInputs (Stage Slice Packet FieldPath packet size)
open Gsqg.SourceCouplingPrice (Rates bound)
open Gsqg.SourceCouplingWindows (Background)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent)
open Gsqg.Plane.RealStrip.SourceQuadraticWindows (Interval Physical residual toSpace toSpace_ae)
open LateContraction (ball)
open StripTimes (nextScale)

export Gsqg.SourceCouplingRealizes
  (wave cross source_eq project mixed_path series form_congr linear_congr
   residual_eq recombine small identity)

set_option maxHeartbeats 600000
set_option maxRecDepth 5500

variable {F : Front} {p : Params} {P : Data (both F)} {c₀ : ℝ}
    {f Λ : ℝ} {lam shear : ℝ → ℝ}

def quadratic (d : Background p P) (frozen : Gsqg.LateSourceScale.Field F p)
    (z : Space F p) : Gsqg.LateSourceScale.Field F p :=
  fun s x y => Q (d.K s) (d.pair.x s + d.pair.z s + (tangent d z).z s) x y -
    Q (d.K s) (d.pair.x s) x y - frozen s x y

def linear (d : Background p P) (g : Space F p) : Gsqg.LateSourceScale.Field F p :=
  fun s x y => ∑' i, (tangent d g).diff s x y i

def remainder (w : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam shear)
    (P : Data (both F)) (x : SourceQuadraticWindows.Background F p lam)
    (g j : Space F p) : Gsqg.LateSourceScale.Field F p :=
  fun s a y => ∑' i, residual w P x g j s a y i

theorem direction_eq (g j : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    (toSpace (g-j) L hL s).val =ᵐ[mixed] (toSpace g L hL s - toSpace j L hL s).val := by
  filter_upwards [Correction.raw_sub g j,toSpace_ae g,toSpace_ae j,toSpace_ae (g-j)]
    with k hh hx hy hz
  rw [Submodule.coe_sub,Pi.sub_apply,hx,hy,hz,hh]

theorem zero (d : Background p P) (frozen : Gsqg.LateSourceScale.Field F p) :
    quadratic d frozen 0 = cross d + (wave d - frozen) := by
  funext s a y
  have hz : ((tangent d 0).z s).val =ᵐ[mixed] 0 := by
    have h := direction_eq (0 : Space F p) 0 (d.l s) (d.pair.nonneg s) s
    rw [sub_zero,sub_self] at h
    exact h
  have he : Q (d.K s) (d.pair.x s + d.pair.z s + (tangent d 0).z s) a y =
      Q (d.K s) (d.pair.x s + d.pair.z s) a y := by
    refine tsum_congr fun i => form_congr (P := d.K s) (i := i) ?_ a y
    intro j
    filter_upwards [hz] with k hk
    simp only [Submodule.coe_add,Pi.add_apply,hk,Pi.zero_apply,add_zero]
  simp only [quadratic,Pi.add_apply,Pi.sub_apply,cross,wave,he]
  abel

open Gsqg.Plane.RealStrip.SourceQuadraticWindows (cap positive)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)

variable {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
  {M U V N B : ℝ}

set_option maxHeartbeats 1300000 in
theorem difference (x : Packet p lam u z Z f M U V N)
    (w : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam shear)
    (P : Data (both F)) (r : Rates p Λ (size M U V N) 0)
    (hf : f ≤ B) (g j : Space F p)
    (ha : cap B p.L * (‖g‖+‖j‖) ≤ 1/64) (frozen : Gsqg.LateSourceScale.Field F p) :
    quadratic (x.background P) frozen g - quadratic (x.background P) frozen j =
      linear (x.background P) (g-j) + remainder w P (x.quadratic P w.join r) g j := by
  let h := x.quadratic P w.join r
  obtain ⟨A,hA,hb⟩ := SourceQuadraticWindows.full_envelope w r.good hf P h g j ha
  funext s a y
  simp only [Pi.sub_apply,Pi.add_apply,quadratic,sub_sub_sub_cancel_right]
  exact identity (P := SourceQuadraticWindows.profile w P s) (x := h.x s)
    (u := toSpace g (lam s) (positive w s).le s) (v := toSpace j (lam s) (positive w s).le s)
    (w := toSpace (g-j) (lam s) (positive w s).le s)
    (Gsqg.SourceCouplingWindows.Background.Both.radius_nonneg p s)
    ((SourceQuadratic.same_time (hb s)).trans hA)
    (direction_eq g j (lam s) (positive w s).le s) a y

/-- The only remaining pure wave term is r₅, with the same graph and
the factor λ_f/λ contained in the frozen term. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
        {v : Slice F} {C : ℝ} (h : Stage p lam u z Z v f M U V C N Λ l),
        let d := (packet hL y h).background P
        ∀ (frozen : Gsqg.LateSourceScale.Field F p) (t : Potential F p),
        t.quadratic = quadratic d frozen → Initial p lam (wave d - frozen) →
        Potential.Quadratic p lam (2*bound P₀ (size M U V N)) t := by
  filter_upwards [SourceCouplingInputs.actual hc hlo n₆ n₇ Λ B P₀ hp M U V N,
    SourceQuadraticWindows.budget B (K := 0) le_rfl] with l hq hB
  intro p hL f hf lam shear y P hα hc' hε hP u z Z v C h d frozen t he h₅
  obtain ⟨⟨b,hb,h₄⟩,h₁,r,h₃⟩ := hq hL hf y P hα hc' hε hP h
  constructor
  · exact ⟨cross d,wave d - frozen,by rw [he,zero],⟨_,mixed_path hb,h₄⟩,h₅⟩
  intro g j hg hj
  obtain ⟨c,hc₁,hc₂⟩ := h₁ g j hg hj
  obtain ⟨e,he₁,he₂⟩ := h₃ g j hg hj
  have ha : cap B p.L * (‖g‖+‖j‖) ≤ 1/64 := by
    rw [hL]
    refine (hB (by positivity) ?_).small
    rw [two_mul,show StripTimes.q l = p.Q by rw [y.scale,hL]; rfl]
    exact add_le_add hg hj
  refine ⟨linear d (g-j),remainder y.slab P ((packet hL y h).quadratic P y.slab.join r) g j,
    ?_,⟨_,series hc₁,hc₂⟩,⟨_,series he₁,he₂⟩⟩
  rw [he]
  exact difference (packet hL y h) y.slab P r hf.2 g j ha frozen

end Gsqg.Plane.RealStrip.SourceCouplingRealizes
