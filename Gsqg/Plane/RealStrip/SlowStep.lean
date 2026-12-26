module

public import Gsqg.Plane.RealStrip.SlowFluxLimit
public import Gsqg.SlowSpectral

@[expose] public section

/-!
# Step 2 for the actual families in Proposition 5.1

The threshold is chosen before the parameter space. Thus this result
applies directly to the set of admissible data at a fixed scale.
-/

noncomputable section
open Set Filter
namespace Gsqg.Plane.RealStrip.SlowStep
open VerticalJet SlowStrip SlowFixedContinuous
open MovingFrame (Mat Frame)
open TimeChange (freq speed transverse Data)
open Weighted (Front)
open StripTimes (q nextScale epsilon)
open Gsqg.SlowExternal (Coefficients)
open Gsqg.Plane.RealStrip.ExteriorPotential (constant potential)
open ExteriorSmooth (Family Cut bandwidth window evalJets order)

variable {α a C C₀ lo hi : ℝ}

set_option maxHeartbeats 1500000 in
/-- The graph is returned in the strong weighted path space. The
weights are the respective weights of the data. -/
theorem st_slow_limit
    (B : Front) (he : B.ε ≤ 1/10) (m : ℕ) (hm : 1 ≤ m)
    (hα : 0 < α) (ha : α < 1) (hA : 1 ≤ a) (hC : 1 ≤ C) (hV : 1 ≤ C₀)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop,
      let Q := q l
      let D := Real.exp (α/100*Real.sqrt l)
      let M := Q^a
      let d := D/(100*M)
      ∀ {X : Type*} [TopologicalSpace X] [FirstCountableTopology X],
      ∀ f ∈ Icc lo hi, ∀ (T P c τ : ℝ) (A : X → ℝ → Mat) (Y : ∀ x, Frame T (A x))
        (b : X → ℝ → ℝ) (V : X → Time T → Class α D C₀ d (D*Q^1000)),
      Continuous (fun z : X × Time T => A z.1 z.2) → Continuous (Function.uncurry V) →
      (∀ x, ∀ t ∈ Icc 0 T, FirstStretch.Box (A x t) (C*P)) →
      (∀ x, Data T P c C τ l (nextScale l) Q (Y x) (b x)) →
      ∀ Z : X → {p : Scales // p.T = T},
      (∀ x, (retime (Z x)).c = Q^(-(3*a+1))*D) →
      (∀ x, (retime (Z x)).L = l^2) →
      (∀ x, ∀ t ∈ Icc 0 T, (retime (Z x)).scale t = freq f T (Y x).g t ∧
        (retime (Z x)).bar t = running (freq f T (Y x).g) t) →
      ∀ u : X → Space T (Jet (domain B.ε) m),
      (∀ x, SlowResult.Solves (p := retime (Z x)) B d l
        (speed α (Q*P) T (Y x).g) (transverse (Y x)) (V x) (u x)) →
      Continuous u := by
  obtain ⟨K,_,hL⟩ := SlowFluxLimit.family B he hα ha m
  filter_upwards [SlowNumbers.at_scales B m hα ha hA K,
    SlowExternal.at_scales m hα ha he hA hV hC hlo hlh,SlowNumbers.data hα ha C,
    ExteriorPotential.scale_choices hα ha hA C₀] with l hn hx hd hchoice
  intro Q D M d X _ _ f hf T P c τ A Y b V hA' hV' hM hdata Z hc hl heq u hu
  rcases isEmpty_or_nonempty X with h | ⟨⟨x₀⟩⟩
  · exact continuous_iff_continuousAt.mpr (fun x => (h.false x).elim)
  have hT : 0 < T := (retime (Z x₀)).time_pos
  obtain ⟨_,hβ,hν,hfreq,hrun⟩ := SlowSpectral.frame_joint Y α (Q*P) f hT.le hA'
  have hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2) :=
    hfreq.congr (fun x => (heq x.1 x.2 x.2.property).1.symm)
  have hb : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2) :=
    hrun.congr (fun x => (heq x.1 x.2 x.2.property).2.symm)

  let v : X → C(Time T,ℝ) := fun x => ⟨fun t => speed α (Q*P) T (Y x).g t,
    hν.comp (continuous_const.prodMk continuous_id)⟩
  let w : X → C(Time T,ℝ) := fun x => ⟨fun t => transverse (Y x) t,
    hβ.comp (continuous_const.prodMk continuous_id)⟩
  have hv : Continuous v := ContinuousMap.continuous_of_continuous_uncurry _ hν
  have hw : Continuous w := ContinuousMap.continuous_of_continuous_uncurry _ hβ
  have hv' (x : X) (t : Time T) : ‖v x t‖ ≤ Q^4 := (hd (hM x) (hdata x)).2.1 t t.property
  have hw' (x : X) (t : Time T) : ‖w x t‖ ≤ Q^4 := (hd (hM x) (hdata x)).2.2 t t.property
  have hTQ : T ≤ Q := (hd (hM x₀) (hdata x₀)).1
  let g := Q^(ExteriorPotential.exponent a + 1) * D^(-α/2)
  let r := SlowNumbers.splitScale D
  obtain ⟨hr,hr₁,h8,h2,h1,hbound⟩ := hn
  have hD : 0 < D := Real.exp_pos _
  have hsize : d ≤ D*Q^1000 := (hchoice 0).2.2.2.1
  have hΞ : 2*bandwidth (constant C₀) M D ≤ 1 := (hchoice 0).2.2.2.2.2.2
  have hH : 0 ≤ Q^4 := by positivity
  obtain ⟨a',hsym,hlo',hhi'⟩ := hL T d (Q^4) r h8 hH hr hr₁ Z hs v w hv hw hv' hw'
  have hg (x : X) : (retime (Z x)).L ≤ (retime (Z x)).c := by
    linarith [(hbound (retime (Z x)) hTQ (hl x) (hc x)).1,(retime (Z x)).L_pos]

  let Ξ := bandwidth (constant C₀) M D
  let F := fun x t => evalJets (potential (V x t))
  have ext (x : X) :
      Cut Ξ (window Ξ) ∧ Family (constant C₀) (D*Q^1000*D^(-α/2)) d
        (D*Q^1000) (order M) (F x) ∧
      Nonempty (Coefficients (retime (Z x)) (domain B.ε) m (order M) (window Ξ) (F x) g) :=
    hx f hf (retime (Z x)) (hc x) (Y x) (hdata x).size (hdata x).growth
      (fun t => (heq x t t.property).1) (V x) (hV'.comp (continuous_const.prodMk continuous_id))
  exact SlowFluxLimit.fixed he hα ha hm h8 hH h2 hV hD h1 hsize hΞ hs hb hc hl hg hv hw hv'
    (ν := fun x => speed α (Q*P) T (Y x).g) (β := fun x => transverse (Y x))
    (fun _ _ => rfl) (fun _ _ => rfl) hV' hr hr₁ a' hsym hlo' hhi'
    (ext x₀).1 (fun x => (ext x).2.1) (fun x => Classical.choice (ext x).2.2)
    (fun x => (hbound (retime (Z x)) hTQ (hl x) (hc x)).2 (Q^4) hH le_rfl
      (v x) (w x) (hv' x) (hw' x)) hu

end Gsqg.Plane.RealStrip.SlowStep
