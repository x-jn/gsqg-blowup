module

public import Gsqg.SlowProjection
public import Gsqg.SlowFixedContinuous

@[expose] public section

/-!
# Continuity of the finite-cutoff linear response in §5.11 Step 2

The jet multiplier is continuous in operator norm before the frequency
integration, including at zero. After splitting the differentiated symbol
into low and high parts we have two bounds independent of the parameters,
so that strong continuity holds on the full weighted slow space.
-/

noncomputable section
open Set
namespace Gsqg.SlowLinearLimit
open SlowStrip SlowLinear SlowFixedContinuous VerticalJet
open Weighted (Front both)
open scoped GraphFront

variable {X : Type*} [TopologicalSpace X]
    {T α C r : ℝ} {m : ℕ} {Z : X → {p : Scales // p.T = T}}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ∀ x, LinearPart (retime (Z x)) E α C}

/-- The two presentations of the vertical bands give the same topology
on continuous operators, independently of the time parameter. -/
theorem transfer {D F : Set ℝ} [CompactSpace D] [CompactSpace F] (h : D = F)
    {A : ∀ x, LinearPart (retime (Z x)) (Jet D m) α C} (k : ℝ)
    (hc : Continuous (fun x : X × Time T => (A x.1).M (k,x.2))) :
    Continuous (fun x : X × Time T =>
      (SlowProjection.transfer h (A x.1)).M (k,x.2)) := by
  subst F
  exact hc

theorem freq_continuous
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2)) (k : ℝ) :
    Continuous (fun x : X × Time T => freq (retime (Z x.1)) (k,x.2)) :=
  hs.mul continuous_const

theorem low_value (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (k : ℝ) (hm : Continuous (fun x : X × Time T => (a x.1).M (k,x.2))) :
    Continuous (fun x : X × Time T => ((a x.1).low hr hr₁).value (k,x.2)) := by
  have hf := freq_continuous hs k
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hf)).smul
    ((continuous_const.div (continuous_const.add hf.abs)
      (fun x => (add_pos_of_pos_of_nonneg hr (abs_nonneg _)).ne')).smul hm)

theorem high_value (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (k : ℝ) (hm : Continuous (fun x : X × Time T => (a x.1).M (k,x.2))) :
    Continuous (fun x : X × Time T => ((a x.1).high hr hr₁).value (k,x.2)) := by
  have hf := (freq_continuous hs k).abs
  exact (hf.div (continuous_const.add hf)
    (fun x => (add_pos_of_pos_of_nonneg hr (abs_nonneg _)).ne')).smul hm

variable [FirstCountableTopology X]

theorem split (hr : 0 < r) (hr₁ : r ≤ 1)
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (hm : ∀ k : ℝ, Continuous (fun x : X × Time T => (a x.1).M (k,x.2))) :
    (∀ f : Space T E, Continuous (Y := Space T E) (fun x => ((a x).low hr hr₁).op f)) ∧
    (∀ f : Space T E, Continuous (Y := Space T E) (fun x => ((a x).high hr hr₁).op f)) := by
  constructor
  · exact coefficient (Z := Z) (a := fun x => (a x).low hr hr₁) (K := 2*C*r^α)
      (fun k => low_value hr hr₁ hs k (hm k)) (fun _ => rfl)
  · exact coefficient (Z := Z) (a := fun x => (a x).high hr hr₁) (K := 2*C*r^(α-1))
      (fun k => high_value hr hr₁ hs k (hm k)) (fun _ => rfl)

set_option maxHeartbeats 600000 in
/-- One uniform constant suffices before choosing the time interval,
cutoff, splitting radius, or family of physical coefficients. -/
theorem family (B : Front) (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (T d H r : ℝ), 8 ≤ d → 0 ≤ H →
    ∀ hr : 0 < r, ∀ hr₁ : r ≤ 1, ∀ Z : X → {p : Scales // p.T = T},
    Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2) →
    ∀ v b : X → C(Time T,ℝ), Continuous v → Continuous b →
    (∀ x t, ‖v x t‖ ≤ H) → (∀ x t, ‖b x t‖ ≤ H) →
    ∃ a : ∀ x, LinearPart (retime (Z x)) (Jet (domain B.ε) m) α (H*c),
      (∀ x, SlowProjection.Symbol B d (v x) (b x) (a x)) ∧
      (∀ f : Space T (Jet (domain B.ε) m), Continuous (Y := Space T (Jet (domain B.ε) m))
         (fun x => ((a x).low hr hr₁).op f)) ∧
      (∀ f : Space T (Jet (domain B.ε) m), Continuous (Y := Space T (Jet (domain B.ε) m))
         (fun x => ((a x).high hr hr₁).op f)) := by
  obtain ⟨A,hA,hD⟩ := SlowSymbol.symbol_bound ha h₁ B m
  let Y := prodCLM (both B) m (GraphFront.axis B m)
  refine ⟨A + ‖Y‖, by positivity, ?_⟩
  intro T d H r hd hH hr hr₁ Z hs v b hv hb hV hB
  let D := SlowSymbol.symbol ha h₁ hd B m
  let u := fun x => assemble (p := retime (Z x)) ha h₁ hA hH D Y
    (v x) (b x) (hD d hd) (hV x) (hB x)
  let a := fun x => SlowProjection.transfer (SlowProjection.both_eq B) (u x)
  refine ⟨a,fun x => SlowProjection.transfer_symbol (a := u x) (ν := v x) (β := b x)
    B he ha h₁ hd (fun _ _ => rfl), split (a := a) hr hr₁ hs ?_⟩
  intro k
  apply transfer (Z := Z) (A := u) (SlowProjection.both_eq B) k
  exact ((hv.comp continuous_fst).eval continuous_snd).smul
    (D.continuous.comp (freq_continuous hs k)) |>.sub
      (((hb.comp continuous_fst).eval continuous_snd).smul continuous_const)

end Gsqg.SlowLinearLimit
