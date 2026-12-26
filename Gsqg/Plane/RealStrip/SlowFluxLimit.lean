module

public import Gsqg.SlowFluxLimit
public import Gsqg.Plane.RealStrip.SlowResult
public import Gsqg.Plane.RealStrip.SlowExteriorLimit

@[expose] public section

/-!
# Continuity of the physical slow flux

All coefficients of one Picard step are pulled back to a common weighted
space. The fixed point is then compared with a single step at the limiting
weighted density. In particular varying analytic radii cause no comparison
of norms of a physical density at distinct radii.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.RealStrip.SlowFluxLimit
open VerticalJet SlowStrip SlowFixedContinuous Gsqg.Plane.RealStrip.SlowFlux
open SlowLinear (LinearPart)
open Gsqg.SlowExternal (Coefficients)
open Gsqg.Plane.RealStrip.ExteriorPotential (constant potential)
open ExteriorSmooth (Family Cut bandwidth order window evalJets)
open Weighted (Front)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T c L H α D d C₀ M R l A C r : ℝ} {B : Front} {m : ℕ}
    {Z : X → {p : Scales // p.T = T}}
    {v b : X → C(Time T,ℝ)}
    {ν β : X → ℝ → ℝ}
    {V : X → Time T → Class α D C₀ (D/(100*M)) R}

abbrev FamilySpace (T : ℝ) (B : Front) (m : ℕ) := Space T (Jet (domain B.ε) m)

set_option maxHeartbeats 1100000 in
theorem fixed (he : B.ε ≤ 1/10) (hα : 0 < α) (ha : α < 1) (hm : 1 ≤ m)
    (hd : 8 ≤ d) (hH : 0 ≤ H) (hR : 2 ≤ R) (hC : 1 ≤ C₀)
    (hD : 0 < D) (hM : 1 ≤ M) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C₀) M D ≤ 1)
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (hb : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (hl : ∀ x, (retime (Z x)).L = L)
    (hgap : ∀ x, (retime (Z x)).L ≤ (retime (Z x)).c)
    (hv : Continuous v) (hw : Continuous b) (hbound : ∀ x t, ‖v x t‖ ≤ H)
    (hν : ∀ x, ∀ t : Time T, v x t = ν x t)
    (hβ : ∀ x, ∀ t : Time T, b x t = β x t)
    (hV : Continuous (Function.uncurry V))
    (hr : 0 < r) (hr₁ : r ≤ 1)
    (a : ∀ x, LinearPart (retime (Z x)) (Jet (domain B.ε) m) α C)
    (hsym : ∀ x, Gsqg.SlowProjection.Symbol B d (v x) (b x) (a x))
    (hlo : ∀ f : FamilySpace T B m, Continuous (Y := FamilySpace T B m)
      (fun x => ((a x).low hr hr₁).op f))
    (hhi : ∀ f : FamilySpace T B m, Continuous (Y := FamilySpace T B m)
      (fun x => ((a x).high hr hr₁).op f))
    (hcut : Cut (bandwidth (constant C₀) M D) (window (bandwidth (constant C₀) M D)))
    (hF : ∀ x, Family (constant C₀) (R*D^(-α/2)) (D/(100*M)) R (order M)
      (fun t => evalJets (potential (V x t))))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain B.ε) m (order M)
      (window (bandwidth (constant C₀) M D)) (fun t => evalJets (potential (V x t))) A)
    (hsize : ∀ x, Bounds (p := retime (Z x)) B (v x) (b x) m α r A C (StripTimes.epsilon l^3))
    {u : X → FamilySpace T B m}
    (hu : ∀ x, SlowResult.Solves (p := retime (Z x)) B d l (ν x) (β x) (V x) (u x)) :
    Continuous u := by
  let f := fun x => realize he hα ha hd hm (Y x) (hsize x) (hν x) (hβ x)
    (stream_eq (p := retime (Z x)) (V x) hR hC hD hM) (hF x) hcut hr hr₁ (hgap x) (hsym x)
  obtain ⟨hP,hg⟩ := SlowExteriorLimit.physical_local Z hs hb hc B.small.1 he
    hR hM hD hC hdR hΞ hV Y
  have hQ := SlowInternalContinuous.series B he hα ha d hm hs hb hc hl hv
    (fun x => (ContinuousMap.norm_le _ hH).mpr (hbound x))

  let q : X → Series (FamilySpace T B m) := fun x =>
    SlowInternal.series B he hα ha d hm (p := retime (Z x)) (v x)
  let w : X → C(Time T,ℂ) := fun x => shear (p := retime (Z x)) (b x)
  let P : X → ℕ → FamilySpace T B m := fun x => (Y x).P
  have hw' : Continuous w := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (Complex.continuous_ofReal.comp
      ((hw.comp continuous_fst).eval continuous_snd)).neg.div_const _
  have hR' : 0 < StripTimes.epsilon l ^ 3 := by unfold StripTimes.epsilon; positivity
  refine SlowPicard.continuous (a := fun x => (f x).flux) hs hb hc hl
    hR' (fun x => (f x).small) hlo ?_ hg ?_ (fun x => (hu x).2.1) ?_
  · intro z
    exact (hhi z).add (SlowProductLimit.feedback (P := P) hb hc hP z)
  · exact SlowProductLimit.higher (Q := q) (P := P) hb hc hP hw' hQ
  · intro x
    obtain ⟨hvalid,hsmall,heq⟩ := hu x
    exact (f x).representation.evolves he (hgap x) hvalid hsmall heq


export Gsqg.SlowFluxLimit (family)
end Gsqg.Plane.RealStrip.SlowFluxLimit
