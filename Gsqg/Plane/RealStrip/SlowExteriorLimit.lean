module

public import Gsqg.SlowExteriorLimit
public import Gsqg.Plane.RealStrip.ExteriorPotential

@[expose] public section

/-!
# Strong continuity of the slow exterior coefficients

The dilated polynomials are lifted to one weighted path space.
Their common frequency support is needed only locally in the datum.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Gsqg.Plane.RealStrip.SlowExteriorLimit
set_option maxHeartbeats 850000
open SlowFixedContinuous (retime)
open Gsqg.SlowExternal (Coefficients)
open Gsqg.SlowExteriorLimit (FamilySpace)
open ExteriorSmooth VerticalJet

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T lo c ε C R K : ℝ} {m : ℕ}

open Gsqg.Plane.RealStrip.ExteriorPotential

/-- The projected physical exterior field, including its separate
horizontal driving term, at fixed strip scales. -/
theorem physical {α M D : ℝ}
    (Z : X → {p : SlowStrip.Scales // p.T = T})
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (hl : 0 < lo) (ha : ∀ x (t : Icc (0:ℝ) T), lo ≤ (retime (Z x)).scale t)
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hR : 2 ≤ R) (hM : 1 ≤ M) (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : X → Icc (0:ℝ) T → Class α D C (D/(100*M)) R}
    (hV : Continuous (Function.uncurry V))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain ε) m (order M)
      (window (bandwidth (constant C) M D)) (fun t => evalJets (potential (V x t))) K) :
    (∀ q, Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).P q : FamilySpace T ε m))) ∧
      Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).g : FamilySpace T ε m)) := by
  have hF := family hV hR (by positivity) hdR hD hC (order_bounds hM).1
  have hχ := window_cut (scales_of_choice hM (zero_lt_one.trans_le (const_ge hC)) hD hΞ).pos
  exact Gsqg.SlowExteriorLimit.continuous (F := fun x t => evalJets (potential (V x t)))
    Z hscl hb hc hl ha he he' hχ hΞ hF Y

/-- The terminal value of the running minimum is locally bounded away
from zero. A global lower bound over the entire input space is unnecessary. -/
theorem physical_local {α M D : ℝ}
    (Z : X → {p : SlowStrip.Scales // p.T = T})
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hR : 2 ≤ R) (hM : 1 ≤ M) (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : X → Icc (0:ℝ) T → Class α D C (D/(100*M)) R}
    (hV : Continuous (Function.uncurry V))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain ε) m (order M)
      (window (bandwidth (constant C) M D)) (fun t => evalJets (potential (V x t))) K) :
    (∀ q, Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).P q : FamilySpace T ε m))) ∧
      Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).g : FamilySpace T ε m)) := by
  have H (x : X) :
      ∃ S ∈ 𝓝 x,
        (∀ q, ContinuousOn (Y := FamilySpace T ε m) (fun y => (Y y).P q) S) ∧
        ContinuousOn (Y := FamilySpace T ε m) (fun y => (Y y).g) S := by
    let p := retime (Z x)
    let l := p.bar T / 2
    have hl : 0 < l := half_pos (p.bar_pos T)
    let S := {y : X | l < (retime (Z y)).bar T}
    have hT : T ∈ Icc (0:ℝ) T := right_mem_Icc.mpr p.time_pos.le
    have ht : Continuous (fun y => (retime (Z y)).bar T) :=
      hb.comp (show Continuous (fun y : X => (y,(⟨T,hT⟩ : Icc (0:ℝ) T))) by fun_prop)
    have hx : S ∈ 𝓝 x := (isOpen_lt continuous_const ht).mem_nhds
      (show l < (retime (Z x)).bar T from half_lt_self (p.bar_pos T))
    have ha (y : S) (t : Icc (0:ℝ) T) : l ≤ (retime (Z y)).scale t :=
      (le_of_lt y.property).trans (((retime (Z y)).anti t.property hT t.property.2).trans
        ((retime (Z y)).lower t t.property))
    have hm : Continuous (fun u : S × Icc (0:ℝ) T => (u.1.val,u.2)) := by fun_prop
    have h := physical (X := S) (V := fun y => V y) (fun y => Z y)
      (hscl.comp hm) (hb.comp hm) (fun y => hc y) hl ha he he' hR hM hD hC hdR hΞ
      (hV.comp hm) (fun y => Y y)
    exact ⟨S,hx,fun q => continuousOn_iff_continuous_domRestrict.mpr (h.1 q),
      continuousOn_iff_continuous_domRestrict.mpr h.2⟩
  constructor
  · intro q
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨S,hS,h⟩ := H x
    exact (h.1 q).continuousAt hS
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨S,hS,h⟩ := H x
    exact h.2.continuousAt hS

end Gsqg.Plane.RealStrip.SlowExteriorLimit
