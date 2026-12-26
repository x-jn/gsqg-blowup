module

public import Gsqg.Plane.RealStrip.SourceCouplingRealizes
public import Gsqg.Plane.RealStrip.SourceCouplingMixedBounds
public import Gsqg.Plane.RealStrip.SourceQuadraticMixed

@[expose] public section

/-!
# Comparing the internal source with its zero-exterior value

Evaluate both potentials at one correction. The frozen subtraction cancels
exactly, and the mixed series has one slow input and one wave input.
All constants and the power of Q are chosen before the physical slab.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingMixed

open Weighted (Front both)
open GraphLinear (Data)
open GraphLinearJet (space)
open VerticalJet (Jet)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open SourceCoupling (Q)
open Gsqg.SourceCouplingWindows (Background eps eps_pos)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent)
open Gsqg.SourceCouplingPrice (Rates Masses rates weight_bound)
open Gsqg.SourceCouplingInputs (Packet Slice FieldPath size)
open Gsqg.SourceQuadraticWindows (Physical Interval cap expn budget lower)
open Gsqg.SourceCouplingRealizes (form_congr)
open Gsqg.Plane.RealStrip.SourceCouplingRealizes (quadratic)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.LateSourceAggregate (Price)
open SourceQuadraticMixed (cost cost_nonneg same_cost mixed_path)
open StripTimes (nextScale epsilon q)
open StripLinearLow (tiny)

set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {F : Front} {p : Params} {P : Data (both F)} {d : Background p P}
    {m Λ f c₀ B lo : ℝ} {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}
    {u u₀ : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
    {M U V N : ℝ}

/-- The potential of the full wave and correction with no slow graph. -/
def bare (d : Background p P) (frozen : Gsqg.LateSourceScale.Field F p)
    (g : Space F p) : Gsqg.LateSourceScale.Field F p :=
  fun s a y => Q (d.K s) (d.pair.z s + (tangent d g).z s) a y - frozen s a y

private theorem Q_congr {v w : space mixed P.L (both F)} (h : v.val =ᵐ[mixed] w.val)
    (a : ℝ) (y : both F) : Q P v a y = Q P w a y :=
  tsum_congr fun i => form_congr (P := P) (i := i) (fun _ => h) a y

private theorem Q_zero (P : Data (both F)) (a : ℝ) (y : both F) :
    Q P (0 : space mixed P.L (both F)) a y = 0 := by
  have h (i : ℕ) : GraphDirectional.diagonal P (0 : space mixed P.L (both F)) a y i = 0 :=
    (GraphLinearJet.form P mixed i a y).map_coord_zero 0 rfl
  simp only [Q,h,tsum_zero]

/-- A vanishing slow graph suffices almost everywhere for the mixed measure.
The two packets have identical wave and tail coefficients. -/
theorem bare_eq (x : Packet p lam u z Z f M U V N)
    (x₀ : Packet p lam u₀ z Z f M U V N)
    (hu : ∀ᵐ k ∂mixed, ∀ t : ℝ, u₀ t k = 0)
    (P : Data (both F)) (frozen : Gsqg.LateSourceScale.Field F p) (g : Space F p) :
    bare (x.background P) frozen g = quadratic (x₀.background P) frozen g := by
  let d := x₀.background P
  funext s a y
  have hx : (d.pair.x s).val =ᵐ[mixed] (0 : space mixed (d.K s).L (both F)).val :=
    hu.mono fun _ hk => hk s
  have hv : (d.pair.x s + d.pair.z s + (tangent d g).z s).val =ᵐ[mixed]
      (d.pair.z s + (tangent d g).z s).val := by
    filter_upwards [hx] with k hk
    simp only [Submodule.coe_add,Pi.add_apply,hk,Submodule.coe_zero,Pi.zero_apply,zero_add]
  change Q (d.K s) (d.pair.z s + (tangent d g).z s) a y - frozen s a y =
    Q (d.K s) (d.pair.x s + d.pair.z s + (tangent d g).z s) a y -
      Q (d.K s) (d.pair.x s) a y - frozen s a y
  rw [Q_congr (P := d.K s) hv,Q_congr (P := d.K s) hx,Q_zero,sub_zero]

theorem difference (d : Background p P) (frozen : Gsqg.LateSourceScale.Field F p)
    (g : Space F p) :
    quadratic d frozen g - bare d frozen g = SourceQuadraticMixed.cross (inputs d g) := by
  funext s a y
  change Q (d.K s) (d.pair.x s + d.pair.z s + (tangent d g).z s) a y -
      Q (d.K s) (d.pair.x s) a y - frozen s a y -
      (Q (d.K s) (d.pair.z s + (tangent d g).z s) a y - frozen s a y) =
    Q (d.K s) (d.pair.x s + (d.pair.z s + (tangent d g).z s)) a y -
      Q (d.K s) (d.pair.x s) a y - Q (d.K s) (d.pair.z s + (tangent d g).z s) a y
  rw [add_assoc,sub_sub_sub_cancel_right]

private theorem priced (w : Physical p c₀ f Λ n₆ n₇ lam shear) (r : Rates p Λ m 0)
    (hd : ∀ s : Interval p, d.l s = lam s) (x : Masses d m) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hf : f ∈ Icc lo B) (g : Space F p) (hg : ‖g‖ ≤ ball p.Q)
    (hc : cap B p.L * ‖g‖ ≤ 1/64) :
    let R := cost P (1+lo⁻¹) * ((eps p)^3 * (2*m)) * ((4*m+4)*p.Q^expn p.n₇ Λ)
    ∃ h, Realizes p h (SourceQuadraticMixed.cross (inputs d g)) ∧
      Price p lam h (2*(tiny p.L)⁻¹*R) (2*R) := by
  let c := x.windows r w.slab.join
  have hq := profile_bound x r w.slab.join hm
  obtain ⟨X,hX,hx⟩ := slow c hq
  obtain ⟨Z,hZ,hz⟩ := wave c g hm hq _ (weighted_cost r.good w hd) hg
  have hc' : ENNReal.ofReal (cap B p.L) * ENNReal.ofReal ‖g‖ ≤ 1/64 := by
    rw [← ENNReal.ofReal_mul (by unfold cap; positivity)]
    refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have hs : c.size + ENNReal.ofReal (cap B p.L) * ENNReal.ofReal ‖g‖ ≤ 1/32 := by
    refine (add_le_add (x.small r w.slab.join) hc').trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  obtain ⟨U,hU,hu⟩ := small c g _ (weight_bound r.good w hf.2 hd) hs
  have hD : 1 ≤ 1 + lo⁻¹ := le_add_of_nonneg_right (by positivity)
  have hl (s : Interval p) : 1 ≤ (1 + lo⁻¹) * d.l s := by
    rw [hd]
    exact (inv_mul_cancel₀ hlo.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (hf.1.trans (lower w.slab s))
        hlo.le (zero_le_one.trans hD))
  have he := eps_pos p
  have hQ := zero_lt_one.trans_le p.w.large
  exact mixed_path (inputs d g) hD hl
    (show 0 ≤ (eps p)^3 * (2*m) by positivity)
    (show 0 ≤ (4*m+4)*p.Q^expn p.n₇ Λ by positivity)
    hX hZ hU hu hx hz w.slab.join c.rate lam

/-- The slow factor costs ε³ and the weight conversion on the second
window costs one inverse square root of ε. -/
theorem actual (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (M U V N : ℝ) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
      ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
        ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
        Physical p c₀ f Λ n₆ n₇ lam shear →
        ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
        ∀ {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
          (x : Packet p lam u z Z f M U V N) (g : Space F p), ‖g‖ ≤ ball p.Q →
        ∀ frozen : Gsqg.LateSourceScale.Field F p,
          let d := x.background P
          let R := C * (epsilon l)^3 * p.Q^n
          ∃ h, Realizes p h (quadratic d frozen g - bare d frozen g) ∧
            Price p lam h (2*(tiny p.L)⁻¹*R) (2*R) := by
  let m := size M U V N
  have hm : 0 ≤ m :=
    add_nonneg (add_nonneg (le_max_right _ _) (zero_le_one.trans (le_max_left _ _)))
      (zero_le_one.trans (le_max_left _ _))
  let C := cost P₀ (1+lo⁻¹) * (2*m) * (4*m+4)
  have hp := cost_nonneg P₀ (1+lo⁻¹)
  refine ⟨C,expn n₇ Λ,by unfold C; positivity,?_⟩
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (rates hc n₆ n₇ Λ m 0),budget B (K := 0) le_rfl] with l hr hb
  intro p hL f hf lam shear w P hα hc' hε hP u z Z x g hg frozen d R
  have hcap : cap B p.L * ‖g‖ ≤ 1/64 := by
    rw [hL]
    refine (hb (norm_nonneg _) ?_).small
    rw [show q l = p.Q by rw [w.scale,hL]; rfl]
    exact hg.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hg) one_le_two)
  have h := priced w (hr hL w) (d := d) (fun _ => rfl) (x.masses P w.slab.join) hm
    hlo hf g hg hcap
  have he : eps p = epsilon l := by rw [eps,hL,SourceCutoff.tiny_sq]
  have hR : cost P (1+lo⁻¹) * ((eps p)^3 * (2*m)) * ((4*m+4)*p.Q^expn p.n₇ Λ) = R := by
    rw [same_cost hα hc' hε hP,he,w.seven]
    unfold R C
    ring
  dsimp only at h
  rw [hR] at h
  rw [difference]
  exact h

end Gsqg.Plane.RealStrip.SourceCouplingMixed
