module

public import Gsqg.FirstNonlinearOperator
public import Gsqg.FirstWaveFamily

@[expose] public section

/-! # Closing the nonlinear estimates in the first strip -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstNonlinear
open Mixed (first)
open FirstAnalyticMajorant (size peak)
open VerticalJet (Jet component coord)
open GraphLinear (Data)
open GraphRemainder (residualTerm)
open StarProduct (synth)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible nm factor)
open FirstNonlinearCut (regular rank)
open FirstNonlinearExterior (Ball)
open FirstNonlinearImage (Image)
open SourceMajorant (Profile moment)

set_option maxRecDepth 4000
set_option maxHeartbeats 850000

variable {I : Type*} {N : ℕ} {r : I → ℝ} {F : Front}
    {L l B D p C : ℝ} {P : Data (both F)} {hN : 0 < N}


namespace System
variable (s : System hN P L l D B) {x y : Family F}
open FirstNonlinearImage (jointInput mass multiple radius Bounds)
open FirstIntegral (p₁)

abbrev Weights (p : ℝ) := ℕ → C(FirstIntegral.R p,ℂ)

structure ImageData (p α C B L : ℝ) (w : Weights p) : Prop where
  positive : 0 < p
  nonneg : 0 ≤ C
  weights : Bounds p α C w
  radius : FirstNonlinearImage.radius C p ≤ 1/10
  rate : ∃ A : ℝ≥0∞, multiple C p α ≤ A*ENNReal.ofReal (L^400)⁻¹ ∧
    A*ENNReal.ofReal B*ENNReal.ofReal (L^478)⁻¹ ≤ ENNReal.ofReal (L^476)⁻¹ ∧
    A*ENNReal.ofReal (L^278)⁻¹ ≤ ENNReal.ofReal (L^266)⁻¹

theorem ImageData.large {α : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (hC : 0 ≤ C) (B A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 A,
      let p := 2*Real.pi/(l/(FirstScale.waveCount α L:ℝ))
      ∀ w : Weights p, Bounds p α C w → ImageData p α C B L w := by
  let K := FirstNonlinearImage.constant α C A
  have hk : K < ⊤ := by unfold K FirstNonlinearImage.constant; finiteness
  have hb : K*ENNReal.ofReal B < ⊤ := by finiteness
  filter_upwards [FirstNonlinearImage.actual (A := A) ha h₁ hC,
    FirstNonlinearImage.absorb_constant hb 476 2 (by norm_num),
    FirstNonlinearImage.absorb_constant hk 266 12 (by norm_num),
    FirstMultiplier.period_large ha h₁ 1 A] with L hs hw hd hp
  intro l hl p w h
  exact ⟨zero_lt_one.trans_le (le_trans (by norm_num) (hp l hl).1),hC,h,(hs l hl).1,
    K,(hs l hl).2,hw,hd⟩

variable {w : Weights p}

theorem image_exists (hw : ImageData p P.α C B L w) :
    ∃ Y : Family F → Vector L F, ∀ x, Admissible L l N x →
      ∀ t, Image hN l (s.total x t) 0 w (Y x t) := by
  have hex (x : Family F) : ∃ Z : Vector L F, Admissible L l N x →
      ∀ t, Image hN l (s.total x t) 0 w (Z t) := by
    by_cases hx : Admissible L l N x
    · have h0 : jets N (R L l) (0 : Vector L F) ≤ 1/32 := by
        simp [jets,size,peak,← ofReal_norm]
      obtain ⟨Y,hY⟩ := FirstNonlinearImage.exists_family hN hw.positive hw.nonneg (s.valid x)
        (D := 0) (fun _ => integrable_zero _ _ _) l hw.weights hw.radius s.radius
        (joint_small (s.small' hx) h0)
      exact ⟨Y,fun _ => hY⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose Y hy using hex
  exact ⟨Y,hy⟩

theorem image_bounds (hw : ImageData p P.α C B L w) {Y : Family F → Vector L F}
    (hy : ∀ x, Admissible L l N x → ∀ t, Image hN l (s.total x t) 0 w (Y x t)) :
    jets N (R L l) (Y 0) ≤ ENNReal.ofReal (L^476)⁻¹ ∧
    ∀ x y, Admissible L l N x → Admissible L l N y →
      jets N (R L l) (Y x-Y y) ≤ ENNReal.ofReal (L^266)⁻¹ * nm L l N (x-y) := by
  have h0 := FirstSourceControl.zero_mem (F := F) L l N
  have ht : FirstIntegral.Test F (p₁ F) := Or.inr (Or.inr rfl)
  have hpos := zero_lt_one.trans_le s.hL
  obtain ⟨K,hK,hB,hD⟩ := hw.rate
  constructor
  · have h : jets N (R L l) (0 : Vector L F) ≤ 1/32 := by
      simp [jets,size,peak,← ofReal_norm]
    have he := FirstNonlinearImage.st_E1 hN hw.positive hw.nonneg (s.valid 0)
      (D := 0) (fun _ => integrable_zero _ _ _) hw.weights hw.radius s.radius
      (joint_small (s.small' h0) h) (R₁ := Y 0) (hy 0 h0) ht
    rw [sub_zero,mass_eq,mass_eq,total_zero] at he
    have hbase := s.wave
    rw [ENNReal.ofReal_mul s.nonneg] at hbase
    exact (FirstNonlinearImage.wave_power hpos he hK hbase).trans hB
  intro x y hx hy'
  have he := FirstNonlinearImage.st_E1 hN hw.positive hw.nonneg (s.valid x) (s.valid y)
    hw.weights hw.radius s.radius (joint_small (s.small' hx) (s.small' hy'))
    (R₁ := Y x - Y y) (fun t => (hy x hx t).sub (hy y hy' t)
      (s.valid x t) (s.valid y t) (integrable_zero _ _ _)) ht
  rw [mass_eq,mass_eq] at he
  exact (FirstNonlinearImage.variation_power hpos he hK (s.correction hx hy').1).trans
    (mul_le_mul_left hD _)

theorem origin_exists {Q : Data (both F)} {Z : Curve hN Q L}
    (hD : 1 ≤ D) (hu : Q.L ≤ D) (hl : 1 ≤ D*Q.L)
    (hr : ∀ t, 0 ≤ R L l t)
    (hs : ENNReal.ofReal D * jets N (R L l) (values Z) ≤ 1/32) :
    ∃ U : Vector L F, Represents hN Q 0 Z 0 U := by
  have h0 : jets N (R L l) (values (0 : Curve hN Q L)) = 0 := by
    simp [jets,size,peak,← ofReal_norm]
  obtain ⟨G,hi,he,_⟩ := quadratic hN hr Q hD hu hl 0 Z 0 (by
    change ENNReal.ofReal D * (jets N (R L l) (values (0 : Curve hN Q L)) + _ +
      jets N (R L l) (values (0 : Curve hN Q L))) ≤ _
    rw [h0,zero_add,add_zero]
    exact hs)
  exact ⟨G,hi,he⟩

theorem nonlinear_exists :
    ∃ Q : Family F → Vector L F, ∃ W : Vector L F,
      (∀ x, Admissible L l N x → Represents hN P 0 (s.w+s.u x) 0 (Q x)) ∧
      Represents hN (KernelCutoff.fullData P) 0 s.w 0 W := by
  have hex (x : Family F) : ∃ U : Vector L F,
      Admissible L l N x → Represents hN P 0 (s.w+s.u x) 0 U := by
    by_cases hx : Admissible L l N x
    · obtain ⟨U,hU⟩ := origin_exists (Z := s.w+s.u x) s.one s.upper s.lower s.radius (s.small hx)
      exact ⟨U,fun _ => hU⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose Q hQ using hex
  have h := s.small (FirstSourceControl.zero_mem L l N)
  rw [total_zero] at h
  obtain ⟨W,hW⟩ := origin_exists (Q := KernelCutoff.fullData P) (Z := s.w)
    s.one s.upper s.lower s.radius h
  exact ⟨Q,W,hQ,hW⟩

open FirstSourceControl (budget)
open FirstShiftLoss (constant)
variable {m : ℝ≥0∞} {Q : Family F → Vector L F} {W : Vector L F}

theorem nonlinear_diff (hm : FirstWaveFamily.Control hN P L s.w m)
    (hc : SourceCoupling.energyCost P m ≤ ENNReal.ofReal L)
    (hQ : ∀ x, Admissible L l N x → Represents hN P 0 (s.w+s.u x) 0 (Q x))
    (hx : Admissible L l N x) (hy : Admissible L l N y) :
    ∃ T : Vector L F,
      budget L l N T 0 ≤ constant P m * ENNReal.ofReal L⁻¹ * nm L l N (x-y) ∧
      energy P N (R L l) (Q x-Q y-T) ≤
        quadCost P D * ENNReal.ofReal (L^201)⁻¹ * nm L l N (x-y) ∧
      jets N (R L l) (Q x-Q y-T) ≤
        quadCost P D * ENNReal.ofReal (L^6)⁻¹ * nm L l N (x-y) := by
  have h := hm.family (s.u x - s.u y)
  rw [show R L P.L = R L l from congrArg (R L) s.ref] at h
  obtain ⟨M,V,T,Y,hx',hz',hM⟩ := h
  have he (t) (j : ℤ) : (Y t).z.val (FirstLinear.freq N j) = (x-y) j t := by
    rw [hz']
    change (s.u x t).val ((j:ℝ)/N) - (s.u y t).val ((j:ℝ)/N) = _
    rw [s.grid x hx,s.grid y hy]
    rfl
  refine ⟨T,FirstShiftLoss.estimate s.scale s.positive s.profile
    (x := x-y) (fun j => (hx.cont j).sub (hy.cont j)) Y he hM hm.small hc,?_⟩
  have hxq := hQ x hx
  have hyq := hQ y hy
  have hR : Represents hN P s.w (s.u x) (s.u y) (Q x-Q y-T) := by
    refine ⟨fun t => ((hxq.integrable t).sub (hyq.integrable t)).sub (Y t).integrable,?_⟩
    intro t a b
    have ht := (Y t).evaluates a b
    rw [hx',hz'] at ht
    exact FirstResidualIdentity.residual P (s.w t) (s.u x t) (s.u y t)
      (hxq.integrable t) (hyq.integrable t) (Y t).integrable
      (hxq.series t a b) (hyq.series t a b) ht
  exact hR.quadratic_bound s.profile s.one s.nonneg s.hL s.upper s.lower s.radius
    s.large s.wave hx hy (s.grid x hx) (s.grid y hy)

open FirstNonlinearCut (Bound IntegerModes)
variable {hp : 64 ≤ p} {e : ℝ → ℝ}

def LinearRate (P : Data (both F)) (L l B : ℝ) (N : ℕ) (hp : 64 ≤ p) (e : ℝ → ℝ) : Prop :=
  ∀ u : Vector L F,
    (IntegerModes u → jets N (R L l) u ≤ ENNReal.ofReal (B * (L^78)⁻¹) →
      Bound N (R L l) (regular P.small P.upper hp l u) (rank P.α p l e u)
        (ENNReal.ofReal (L^476)⁻¹)) ∧
    (∀ d : ℝ≥0∞, jets N (R L l) u ≤ ENNReal.ofReal (L^122)*d →
      FirstNonlinearCut.energy N (R L l) u ≤ ENNReal.ofReal ((L^73)⁻¹)*d →
      Bound N (R L l) (regular P.small P.upper hp l u) (rank P.α p l e u)
        (ENNReal.ofReal (L^266)⁻¹*d))

def linear (hp : 64 ≤ p) (x : Family F) :=
  regular P.small P.upper hp l (s.total x)

def scalar (p : ℝ) (e : ℝ → ℝ) (x : Family F) :=
  rank P.α p l e (s.total x)

theorem linear_origin (hl : LinearRate P L l B N hp e)
    (hi : IntegerModes (values s.w)) :
    Bound N (R L l) (s.linear hp 0) (s.scalar p e 0) (ENNReal.ofReal (L^476)⁻¹) := by
  unfold linear scalar
  rw [total_zero]
  exact (hl _).1 hi s.wave

theorem linear_diff (hl : LinearRate P L l B N hp e)
    (hx : Admissible L l N x) (hy : Admissible L l N y) :
    Bound N (R L l) (s.linear hp x-s.linear hp y) (s.scalar p e x-s.scalar p e y)
      (ENNReal.ofReal (L^266)⁻¹*nm L l N (x-y)) := by
  unfold linear scalar
  rw [← FirstNonlinearCut.regular_sub,← FirstNonlinearCut.rank_sub]
  obtain ⟨hj,he⟩ := s.correction hx hy
  rw [energy_eq s.profile] at he
  exact (hl _).2 _ hj he

/-- Bounds at the physical period p and d=p/8. -/
structure Prices (s : System hN P L l D B) (hp : 64 ≤ p) (e : ℝ → ℝ) (m : ℝ≥0∞)
    (C Z M : ℝ) : Prop where
  cutoff : ∃ χ : ℝ → ℝ, Measurable χ ∧ (∀ t, χ t ∈ Icc (0:ℝ) 1) ∧
    (∀ t, |t| ≤ 1/2 → χ t = 1) ∧ P.χ = fun t => χ (t/(p/8))
  tail : cutoffCost D P * B^2 * (p/8)^(-1-P.α) ≤ (L^320)⁻¹
  multiplier : LinearRate P L l B N hp e
  integer : IntegerModes (values s.w)
  first : FirstWaveFamily.Control hN P L s.w m
  shift : SourceCoupling.energyCost P m ≤ ENNReal.ofReal L
  origin : 4*factor C Z M*35 ≤ ENNReal.ofReal L
  variation : 4*factor C Z M*(constant P m+5*quadCost P D+25) ≤ ENNReal.ofReal L

def raw (hp : 64 ≤ p) (Q : Family F → Vector L F) (W : Vector L F)
    (Y : Family F → Vector L F) (G : Field F hN L l) (x : Family F) :=
  s.linear hp x + (Q x - W) + Y x + s.exterior G x

variable {Z M K : ℝ} {Y : Family F → Vector L F} {G H : Field F hN L l}

/-- The nonlinear map from Step 4 of §5.13. Projection is required
only at the output, after the complete exterior field is composed.
Each term is specified by its synthesis, not by a bound on its size. -/
theorem st_source (pr : Prices s hp e m C Z M)
    (hQ : ∀ x, Admissible L l N x → Represents hN P 0 (s.w+s.u x) 0 (Q x))
    (hW : Represents hN (KernelCutoff.fullData P) 0 s.w 0 W)
    (hw : ImageData p P.α K B L w)
    (hY : ∀ x, Admissible L l N x → ∀ t, Image hN l (s.total x t) 0 w (Y x t))
    (q : ExteriorComposition.Scale P.α l N)
    (hg : FirstNonlinearExterior.Scaled q (both F) (R L l) G H L)
    {f : Family F → Family F} {g : Family F → FirstMass.Scalar}
    (hmatch : ∀ x, Admissible L l N x →
      FirstSourceControl.Matches L N (s.raw hp Q W Y G x) (s.scalar p e x) (f x) (g x))
    (hs : ∀ x, Admissible L l N x → FirstMass.Symmetric L (f x) (g x)) :
    FirstMass.Source L l N C Z M f g := by
  have hi := s.image_bounds hw hY
  have hψ := s.exterior_bounds q hg
  refine FirstNonlinear.source s.profile s.hL pr.origin pr.variation hmatch hs ?_ ?_
  · refine ⟨s.linear hp 0,Q 0-W,Y 0,s.exterior G 0,rfl,
      s.linear_origin pr.multiplier pr.integer,?_,hi.1,hψ.1⟩
    have h := hQ 0 (FirstSourceControl.zero_mem L l N)
    rw [s.zero,add_zero] at h
    obtain ⟨χ,hc,hcb,hc₀,hχ⟩ := pr.cutoff
    exact h.cutoff hW s.one s.nonneg s.hL s.upper s.lower s.radius s.large s.wave
      (FirstNonlinearCut.eighth hp) hc hcb hc₀ hχ ENNReal.toReal_nonneg
      (cutoffCost_bound D P) pr.tail
  intro x y hx hy
  obtain ⟨T,ht,he,hj⟩ := s.nonlinear_diff pr.first pr.shift hQ hx hy
  refine ⟨T,Q x-Q y-T,s.linear hp x-s.linear hp y,Y x-Y y,
    s.exterior G x-s.exterior G y,?_,ht,he,hj,s.linear_diff pr.multiplier hx hy,
    hi.2 _ _ hx hy,hψ.2 _ _ hx hy⟩
  unfold raw
  abel

end System
end Gsqg.FirstNonlinear
