module

public import Gsqg.FirstMass
public import Gsqg.FirstAnalyticMajorant

@[expose] public section

/-!
# First-strip source budget, Proposition 5.13, Step 4

Convert the four sums of time-uniform analytic majorants into the three
real-valued source controls for (st:lin1).  The loss is applied to the
energy at its own frequency.  A vertical constant enters the energy and
zeroth graph slots with the factor min(1, |k|), never the first derivative
slot.  Only the output at j = 0 is discarded.
-/

noncomputable section

namespace Gsqg.FirstSourceControl

open MeasureTheory Set
open scoped ENNReal Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (Jet coord)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open FirstAnalyticMajorant (size peak)
open FirstLinear (Raw freq)
open FirstMass (Family Scalar p cost factor Control Small)
open StripLinearNorm (loss)

set_option maxHeartbeats 600000

abbrev Times (L : ℝ) := Icc (-(L^40)) (0:ℝ)

def R (L l : ℝ) (t : Times L) := FirstAnalytic.rho l (L^40) t

variable {F : Front}

def energy (L l : ℝ) (m : ℕ) (X : Times L → ℝ → Jet (both F) 1) :=
  size m (R L l) (fun t k => ENNReal.ofReal (loss L (L^40)⁻¹ |k|) *
    ENNReal.ofReal (weightedNorm (phi F) (X t k)))

def graph (L l : ℝ) (m : ℕ) (i : Fin 2) (X : Times L → ℝ → Jet (both F) 1) :=
  size m (R L l) (fun t k => ‖coord (both F) 1 i (X t k)‖ₑ)

def scalar (L l : ℝ) (m : ℕ) (z : Times L → ℝ → ℂ) :=
  size m (R L l) (fun t k => ENNReal.ofReal (min 1 |k|) * ‖z t k‖ₑ)

def budget (L l : ℝ) (m : ℕ) (X : Times L → ℝ → Jet (both F) 1)
    (z : Times L → ℝ → ℂ) :=
  ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹) * (energy L l m X +
    ENNReal.ofReal (L^37)⁻¹ * (ENNReal.ofReal ((L^40)⁻¹ ^ 3) * graph L l m 0 X +
      ENNReal.ofReal ((L^40)⁻¹ ^ 5) * graph L l m 1 X) + 2 * scalar L l m z)

/-- Matching is imposed only on the nonzero *outputs*, after all products. -/
structure Matches (L : ℝ) (m : ℕ) (X : Times L → ℝ → Jet (both F) 1)
    (z : Times L → ℝ → ℂ) (N : Family F) (u : Scalar) : Prop where
  graph : ∀ j : ℤ, j ≠ 0 → ∀ t : Times L, N j t = X t (freq m j)
  scalar : ∀ j : ℤ, j ≠ 0 → ∀ t : Times L, u j t = z t (freq m j)
  meas : ∀ j : ℤ, j ≠ 0 → AEStronglyMeasurable (N j) (volume.restrict (Times L))
  measScalar : ∀ j : ℤ, j ≠ 0 → AEStronglyMeasurable (u j) (volume.restrict (Times L))

variable {L l : ℝ} {m : ℕ} {X : Times L → ℝ → Jet (both F) 1}
    {z : Times L → ℝ → ℂ} {N : Family F} {u : Scalar}

theorem Matches.sub {Y : Times L → ℝ → Jet (both F) 1} {w : Times L → ℝ → ℂ}
    {M : Family F} {v : Scalar} (h : Matches L m X z N u) (g : Matches L m Y w M v) :
    Matches L m (X-Y) (z-w) (N-M) (u-v) where
  graph j hj t := congrArg₂ (· - ·) (h.graph j hj t) (g.graph j hj t)
  scalar j hj t := congrArg₂ (· - ·) (h.scalar j hj t) (g.scalar j hj t)
  meas j hj := (h.meas j hj).sub (g.meas j hj)
  measScalar j hj := (h.measScalar j hj).sub (g.measScalar j hj)

theorem loss_bounds (hL : 1 ≤ L) (μ k : ℝ) : 0 < loss L μ k ∧ loss L μ k ≤ 1 := by
  unfold loss
  have h : 0 < L := zero_lt_one.trans_le hL
  split
  · exact ⟨by positivity,inv_le_one_of_one_le₀ hL⟩
  · exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩

private theorem point (r : Times L → ℝ) (b : Times L → ℝ → ℝ≥0∞) (t : Times L) (k : ℝ)
    (x : ℝ) (h : ENNReal.ofReal x ≤ b t k) :
    ENNReal.ofReal ((1+|k|) * Real.exp (r t * |k|) * x) ≤ peak r b k := by
  refine le_iSup_of_le t ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one, mul_comm (_ + _)]
  simpa only [Wiener.joint,Wiener.analytic,Wiener.horizontal,one_mul,pow_one]
    using mul_le_mul_right h (Wiener.joint 1 (r t) 1 k)

private theorem finite_of_mul {a : ℝ} {b : ℝ≥0∞} (ha : 0 < a)
    (h : ENNReal.ofReal a * b < ⊤) : b < ⊤ := by
  by_contra! hb
  rw [top_le_iff.mp hb, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at h
  exact lt_irrefl _ h

/-- Allocate a peak to a real control with horizontal weight a and vertical
scale f. Finiteness is proved before using the real representative. -/
private def allocate (a f : ℝ) (x : ℝ≥0∞) := x.toReal / (a*f)

private theorem allocate_bound {a f y : ℝ} {x : ℝ≥0∞} (ha : 0 < a) (hf : 0 < f)
    (hx : x < ⊤) (h : ENNReal.ofReal (a*y) ≤ x) : y ≤ f * allocate a f x := by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [allocate,← mul_assoc,mul_div_cancel₀ _ (mul_pos ha hf).ne']
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (h.trans_eq (ENNReal.ofReal_toReal hx.ne).symm)

private theorem allocate_cost {a f : ℝ} {x : ℝ≥0∞} (ha : 0 < a) (hf : 0 < f)
    (hx : x < ⊤) :
    ENNReal.ofReal (a * allocate a f x) = ENNReal.ofReal f⁻¹ * x := by
  rw [show a * allocate a f x = f⁻¹ * x.toReal by unfold allocate; field_simp,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hx.ne]

private theorem allocated {a b d h μ : ℝ} {e g₀ g₁ s : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hh : 0 < h) (hμ : 0 < μ)
    (hsmall : d * μ^3 ≤ 1)
    (hf : ENNReal.ofReal h⁻¹ * (e + ENNReal.ofReal d *
      (ENNReal.ofReal (μ^3) * g₀ + ENNReal.ofReal (μ^5) * g₁) + 2 * s) < ⊤) :
    ∃ V V₀ V₁ : ℝ, 0 ≤ V ∧ 0 ≤ V₀ ∧ 0 ≤ V₁ ∧
      (∀ y, ENNReal.ofReal (a*b*y) ≤ e + s → y ≤ h * V) ∧
      (∀ y, ENNReal.ofReal (a*y) ≤ g₀ + s → y ≤ h * (μ^3)⁻¹ * V₀) ∧
      (∀ y, ENNReal.ofReal (a*y) ≤ g₁ → y ≤ h * (μ^5)⁻¹ * V₁) ∧
      ENNReal.ofReal (a*(b*V+d*(V₀+V₁))) ≤ ENNReal.ofReal h⁻¹ *
        (e + ENNReal.ofReal d * (ENNReal.ofReal (μ^3) * g₀ +
          ENNReal.ofReal (μ^5) * g₁) + 2 * s) := by
  obtain ⟨he',hs'⟩ := ENNReal.add_lt_top.mp (finite_of_mul (inv_pos.mpr hh) hf)
  obtain ⟨he,hg⟩ := ENNReal.add_lt_top.mp he'
  obtain ⟨hg₀,hg₁⟩ := ENNReal.add_lt_top.mp (finite_of_mul hd hg)
  have h₀ := finite_of_mul (pow_pos hμ 3) hg₀
  have h₁ := finite_of_mul (pow_pos hμ 5) hg₁
  have hs : s < ⊤ := by
    rw [two_mul] at hs'
    exact (ENNReal.add_lt_top.mp hs').1
  let V := allocate (a*b) h (e+s)
  let V₀ := allocate a (h*(μ^3)⁻¹) (g₀+s)
  let V₁ := allocate a (h*(μ^5)⁻¹) g₁
  have hv : 0 ≤ V := by unfold V allocate; positivity
  have hv₀ : 0 ≤ V₀ := by unfold V₀ allocate; positivity
  have hv₁ : 0 ≤ V₁ := by unfold V₁ allocate; positivity
  have hee := ENNReal.add_lt_top.mpr ⟨he,hs⟩
  have hgg := ENNReal.add_lt_top.mpr ⟨h₀,hs⟩
  have hp₀ : 0 < h*(μ^3)⁻¹ := by positivity
  have hp₁ : 0 < h*(μ^5)⁻¹ := by positivity
  refine ⟨V,V₀,V₁,hv,hv₀,hv₁,fun _ => allocate_bound (mul_pos ha hb) hh hee,
    fun _ => allocate_bound ha hp₀ hgg,fun _ => allocate_bound ha hp₁ h₁,?_⟩
  rw [show a*(b*V+d*(V₀+V₁)) = a*b*V+d*(a*V₀+a*V₁) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hd.le, ENNReal.ofReal_add (by positivity) (by positivity)]
  dsimp only [V,V₀,V₁]
  rw [allocate_cost (mul_pos ha hb) hh hee, allocate_cost ha hp₀ hgg,
    allocate_cost ha hp₁ h₁, mul_inv, mul_inv, inv_inv, inv_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
  have hds : ENNReal.ofReal d * ENNReal.ofReal (μ^3) * s ≤ s := by
    rw [← ENNReal.ofReal_mul hd.le]
    exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hsmall) s).trans_eq (one_mul _)
  calc
    _ = ENNReal.ofReal h⁻¹ * (e + ENNReal.ofReal d *
        (ENNReal.ofReal (μ^3) * g₀ + ENNReal.ofReal (μ^5) * g₁) +
        (s + ENNReal.ofReal d * ENNReal.ofReal (μ^3) * s)) := by ring
    _ ≤ _ := by
      rw [two_mul]
      exact mul_le_mul_right (add_le_add le_rfl (add_le_add le_rfl hds)) _


private def atom (L l : ℝ) (X : Times L → ℝ → Jet (both F) 1)
    (z : Times L → ℝ → ℂ) (k : ℝ) : ℝ≥0∞ :=
  let e := peak (R L l) (fun t k => ENNReal.ofReal (loss L (L^40)⁻¹ |k|) *
    ENNReal.ofReal (weightedNorm (phi F) (X t k))) k
  let g := fun i => peak (R L l) (fun t k => ‖coord (both F) 1 i (X t k)‖ₑ) k
  let s := peak (R L l) (fun t k => ENNReal.ofReal (min 1 |k|) * ‖z t k‖ₑ) k
  ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹) * (e +
    ENNReal.ofReal (L^37)⁻¹ * (ENNReal.ofReal ((L^40)⁻¹ ^ 3) * g 0 +
      ENNReal.ofReal ((L^40)⁻¹ ^ 5) * g 1) + 2 * s)

private theorem atom_sum :
    ∑' j : ℤ, atom L l X z (freq m j) = budget L l m X z := by
  simp only [atom,budget,energy,graph,scalar,size,freq,tsum_add,ENNReal.tsum_mul_left]

private theorem combine {e s : ℝ≥0∞} {a b r x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (he : ENNReal.ofReal (a*r*(b*x)) ≤ e)
    (hs : ENNReal.ofReal (a*r*y) ≤ s) :
    ENNReal.ofReal (a*b*(r*(x+y))) ≤ e + s := by
  have h : a*b*(r*(x+y)) ≤ a*r*(b*x) + a*r*y := by
    rw [show a*b*(r*(x+y)) = a*r*(b*x) + a*r*y*b by ring]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hb')
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add he hs

private theorem oneMode (hL : 1 ≤ L) (hm : Matches L m X z N u)
    (j : ℤ) (hj : j ≠ 0) (hf : atom L l X z (freq m j) < ⊤) :
    ∃ v v₀ v₁, Raw l (L^40) (p m j) (L^78)⁻¹ (L^40)⁻¹ v v₀ v₁ (N j) (u j) ∧
      ENNReal.ofReal ((1+p m j) * (loss L (L^40)⁻¹ (p m j) * v +
        (L^37)⁻¹ * (v₀+v₁))) ≤ atom L l X z (freq m j) := by
  let k := freq m j
  let e := fun t k => ENNReal.ofReal (loss L (L^40)⁻¹ |k|) *
    ENNReal.ofReal (weightedNorm (phi F) (X t k))
  let g := fun i t k => ‖coord (both F) 1 i (X t k)‖ₑ
  let s := fun t k => ENNReal.ofReal (min 1 |k|) * ‖z t k‖ₑ
  have hpos := zero_lt_one.trans_le hL
  have ha : 0 < 1 + |k| := by positivity
  obtain ⟨hb,hb'⟩ := loss_bounds hL (L^40)⁻¹ |k|
  have hd : (L^37)⁻¹ * (L^40)⁻¹ ^ 3 ≤ 1 :=
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))).trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  unfold atom at hf
  dsimp only at hf
  obtain ⟨v,v₀,v₁,hv,hv₀,hv₁,he,h₀,h₁,hcost⟩ :=
    allocated ha hb (by positivity) (by positivity) (by positivity) hd hf
  have hs (t : Times L) :
      ENNReal.ofReal ((1+|k|)*Real.exp (R L l t * |k|)*(min 1 |k| * ‖z t k‖)) ≤
      peak (R L l) s k :=
    point _ s t k _ (by simp only [s, ENNReal.ofReal_mul (le_min zero_le_one (abs_nonneg _)),
      ofReal_norm, le_refl])
  have hg (i : Fin 2) (t : Times L) :
      ENNReal.ofReal ((1+|k|)*Real.exp (R L l t * |k|)*‖coord (both F) 1 i (X t k)‖) ≤
      peak (R L l) (g i) k :=
    point _ (g i) t k _ (by simp only [g, ofReal_norm, le_refl])
  refine ⟨v,v₀,v₁,⟨hv,hv₀,hv₁,hm.meas j hj,hm.measScalar j hj,?_,?_,?_⟩,hcost⟩
  · intro t ht
    let τ : Times L := ⟨t,ht⟩
    rw [show N j t = X τ k from hm.graph j hj τ,show u j t = z τ k from hm.scalar j hj τ]
    apply he
    apply combine ha.le hb.le hb' (Real.exp_pos _).le (Real.sqrt_nonneg _)
      (mul_nonneg (le_min zero_le_one (abs_nonneg _)) (norm_nonneg _)) _ (hs τ)
    exact point (R L l) e τ k _ (by rw [ENNReal.ofReal_mul hb.le]; exact le_rfl)
  · intro t ht
    let τ : Times L := ⟨t,ht⟩
    rw [show N j t = X τ k from hm.graph j hj τ,show u j t = z τ k from hm.scalar j hj τ]
    apply h₀
    have h := hg 0 τ
    rw [← one_mul ‖coord (both F) 1 0 (X τ k)‖] at h
    simpa only [mul_one,R,p,k,g,s,τ] using combine ha.le zero_le_one le_rfl (Real.exp_pos _).le
      (norm_nonneg _) (mul_nonneg (le_min zero_le_one (abs_nonneg _)) (norm_nonneg _)) h (hs τ)
  · intro t ht
    let τ : Times L := ⟨t,ht⟩
    rw [show N j t = X τ k from hm.graph j hj τ]
    apply h₁
    simpa only [mul_assoc,R,p,k,g,τ] using hg 1 τ


/-- The cost of the real controls is bounded by the same-time analytic sums.
No restriction on the source value at frequency zero is required. -/
theorem control (hL : 1 ≤ L) (hm : Matches L m X z N u)
    (hf : budget L l m X z < ⊤) :
    ∃ V V₀ V₁, Control L l m N u V V₀ V₁ ∧ cost L m V V₀ V₁ ≤ budget L l m X z := by
  rw [← atom_sum] at hf ⊢
  have h (j : ℤ) : ∃ v v₀ v₁, (j = 0 → v = 0 ∧ v₀ = 0 ∧ v₁ = 0) ∧
      (j ≠ 0 → Raw l (L^40) (p m j) (L^78)⁻¹ (L^40)⁻¹ v v₀ v₁ (N j) (u j)) ∧
      ENNReal.ofReal ((1+p m j) * (loss L (L^40)⁻¹ (p m j) * v +
        (L^37)⁻¹ * (v₀+v₁))) ≤ atom L l X z (freq m j) := by
    by_cases hj : j = 0
    · exact ⟨0,0,0,fun _ => ⟨rfl,rfl,rfl⟩,fun h => (h hj).elim,by simp⟩
    obtain ⟨v,v₀,v₁,hr,hc⟩ := oneMode hL hm j hj ((le_tsum _ j).trans_lt hf)
    exact ⟨v,v₀,v₁,fun h => (hj h).elim,fun _ => hr,hc⟩
  choose V V₀ V₁ hV using h
  exact ⟨V,V₀,V₁,⟨(hV 0).1 rfl,fun j => (hV j).2.1⟩,
    tsum_le_tsum fun j => (hV j).2.2⟩

theorem small {b : ℝ≥0∞} {C Z D : ℝ} (hL : 1 ≤ L) (hm : Matches L m X z N u)
    (hb : b < ⊤) (h : factor C Z D * budget L l m X z ≤ b) :
    Small L l m C Z D N u b := by
  have hp : 0 < 7 * StripLinearNorm.constant C Z (D/4) 1 :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (StripLinearNorm.constant_one _ _ _ one_pos))
  obtain ⟨V,V₀,V₁,hv,hc⟩ := control hL hm (finite_of_mul hp (h.trans_lt hb))
  exact ⟨V,V₀,V₁,hv,(mul_le_mul_right hc _).trans h⟩

private theorem size_mono {I : Type*} {r : I → ℝ}
    {u v : I → ℝ → ℝ≥0∞} (h : ∀ t k, u t k ≤ v t k) : size m r u ≤ size m r v :=
  tsum_le_tsum fun _ => iSup_mono fun _ => mul_le_mul_right (h _ _) _

theorem energy_le (hL : 1 ≤ L) (l : ℝ) (m : ℕ) (X : Times L → ℝ → Jet (both F) 1) :
    energy L l m X ≤ size m (R L l) (fun t k =>
      ENNReal.ofReal (weightedNorm (phi F) (X t k))) := by
  apply size_mono
  intro t k
  have h := ENNReal.ofReal_le_one.mpr (loss_bounds hL (L^40)⁻¹ |k|).2
  exact (mul_le_mul_left h _).trans_eq (one_mul _)

theorem energy_jet (hL : 1 ≤ L) (l : ℝ) (m : ℕ) (X : Times L → ℝ → Jet (both F) 1) :
    energy L l m X ≤ 2 * size m (R L l) (fun t k => ‖X t k‖ₑ) := by
  refine (energy_le hL l m X).trans ?_
  rw [← FirstAnalyticMajorant.size_mul]
  apply size_mono
  intro t k
  rw [GraphEnergy.norm_embed]
  have h : ‖GraphEnergy.embed F 1 (X t k)‖ ≤ 2 * ‖X t k‖ :=
    (GraphEnergy.norm_le F 1 _).trans (mul_le_mul_of_nonneg_right
      (by norm_num [Real.sqrt_le_iff]) (norm_nonneg _))
  simpa only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat,
    ofReal_norm] using ENNReal.ofReal_le_ofReal h

theorem graph_le (L l : ℝ) (m : ℕ) (i : Fin 2) (X : Times L → ℝ → Jet (both F) 1) :
    graph L l m i X ≤ size m (R L l) (fun t k => ‖X t k‖ₑ) := by
  apply size_mono
  intro t k
  simpa only [ofReal_norm] using
    ENNReal.ofReal_le_ofReal (VerticalJet.norm_coord_le (both F) 1 i (X t k))

private theorem size_triangle {I : Type*} {r : I → ℝ}
    {u v w : I → ℝ → ℝ≥0∞} (h : ∀ t k, w t k ≤ u t k + v t k) :
    size m r w ≤ size m r u + size m r v :=
  (size_mono h).trans (FirstAnalyticMajorant.size_add m r u v)

private theorem triangle {B : Type*} [NormedAddCommGroup B] (x y : B) :
    ‖x+y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := by
  simpa only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm] using
    ENNReal.ofReal_le_ofReal (norm_add_le x y)

theorem energy_add (L l : ℝ) (m : ℕ) (X Y : Times L → ℝ → Jet (both F) 1) :
    energy L l m (X+Y) ≤ energy L l m X + energy L l m Y := by
  unfold energy
  apply size_triangle
  intro t k
  simp only [Pi.add_apply,GraphEnergy.norm_embed,map_add,ofReal_norm,← mul_add]
  exact mul_le_mul_right (triangle _ _) _

theorem graph_add (L l : ℝ) (m : ℕ) (i : Fin 2) (X Y : Times L → ℝ → Jet (both F) 1) :
    graph L l m i (X+Y) ≤ graph L l m i X + graph L l m i Y := by
  unfold graph
  apply size_triangle
  intro t k
  simp only [Pi.add_apply,map_add]
  exact triangle _ _

theorem scalar_add (L l : ℝ) (m : ℕ) (z w : Times L → ℝ → ℂ) :
    scalar L l m (z+w) ≤ scalar L l m z + scalar L l m w := by
  unfold scalar
  apply size_triangle
  intro t k
  simp only [Pi.add_apply,← mul_add]
  exact mul_le_mul_right (triangle _ _) _

/-- Each of the pieces of the source may be estimated separately, with
the vertical constants split off before applying the energy estimate. -/
theorem budget_add (L l : ℝ) (m : ℕ) (X Y : Times L → ℝ → Jet (both F) 1)
    (z w : Times L → ℝ → ℂ) :
    budget L l m (X+Y) (z+w) ≤ budget L l m X z + budget L l m Y w := by
  unfold budget
  refine (mul_le_mul_right (add_le_add (add_le_add (energy_add L l m X Y)
      (mul_le_mul_right (add_le_add (mul_le_mul_right (graph_add L l m 0 X Y) _)
        (mul_le_mul_right (graph_add L l m 1 X Y) _)) _))
      (mul_le_mul_right (scalar_add L l m z w) _)) _).trans_eq ?_
  ring

theorem budget_sub (L l : ℝ) (m : ℕ) (X Y : Times L → ℝ → Jet (both F) 1)
    (z w : Times L → ℝ → ℂ) :
    budget L l m (X-Y) (z-w) ≤ budget L l m X z + budget L l m Y w := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine (budget_add L l m X (-Y) z (-w)).trans_eq ?_
  simp only [budget,energy,graph,scalar,Pi.neg_apply,GraphEnergy.norm_embed,map_neg,norm_neg,
    ← ofReal_norm]

open FirstMass (Admissible Symmetric Source nm)

theorem zero_mem (L l : ℝ) (m : ℕ) : Admissible L l m (0 : Family F) := by
  have : Nonempty (Times L) := ⟨⟨0,neg_nonpos.mpr (by positivity),le_rfl⟩⟩
  refine ⟨fun _ => continuousOn_const,fun _ _ _ => rfl,rfl,?_,?_,?_⟩
  · intro j _
    funext t
    simp [StripLinearHigh.reflect]
  · intro j hj t ht y hy
    simp [GraphEnergy.toFun,Compactness.rep]
  · simp [nm,FirstMass.size,FirstAnalytic.fv,GraphEnergy.norm_embed,
      FirstLinearSplit.fi,StripLinearSplit.val]

/-- From two estimates, at zero and on differences, one obtains
controls at every point of the closed ball.  In particular, no extra
bound on the norm of a difference has to be added to the hypotheses. -/
theorem source {C Z D : ℝ}
    {A : Family F → Times L → ℝ → Jet (both F) 1} {B : Family F → Times L → ℝ → ℂ}
    {f : Family F → Family F} {g : Family F → Scalar}
    (hL : 1 ≤ L)
    (hm : ∀ x, Admissible L l m x → Matches L m (A x) (B x) (f x) (g x))
    (hs : ∀ x, Admissible L l m x → Symmetric L (f x) (g x))
    (hb : factor C Z D * budget L l m (A 0) (B 0) ≤ ENNReal.ofReal ((L^250)⁻¹/4))
    (hd : ∀ x y, Admissible L l m x → Admissible L l m y →
      factor C Z D * budget L l m (A x - A y) (B x - B y) ≤ nm L l m (x-y)/4) :
    Source L l m C Z D f g := by
  have hp : 0 < 7 * StripLinearNorm.constant C Z (D/4) 1 :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (StripLinearNorm.constant_one _ _ _ one_pos))
  have h0 : Admissible L l m (0 : Family F) := zero_mem L l m
  have hfin (x : Family F) (hx : Admissible L l m x) : budget L l m (A x) (B x) < ⊤ := by
    have h := hd x 0 hx h0
    rw [sub_zero x] at h
    have hh := finite_of_mul hp (h.trans_lt
      (ENNReal.div_lt_top (hx.ball.trans_lt ENNReal.ofReal_lt_top).ne (by norm_num)))
    have hu := budget_add L l m (A x - A 0) (A 0) (B x - B 0) (B 0)
    rw [sub_add_cancel,sub_add_cancel] at hu
    exact hu.trans_lt (ENNReal.add_lt_top.mpr
      ⟨hh,finite_of_mul hp (hb.trans_lt ENNReal.ofReal_lt_top)⟩)
  refine ⟨hs,?_,small hL (hm 0 h0) ENNReal.ofReal_lt_top hb,?_⟩
  · intro x hx
    obtain ⟨V,V₀,V₁,hc,_⟩ := control hL (hm x hx) (hfin x hx)
    exact ⟨V,V₀,V₁,hc⟩
  intro x y hx hy
  have hf := (budget_sub L l m (A x) (A y) (B x) (B y)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hfin x hx,hfin y hy⟩)
  obtain ⟨V,V₀,V₁,hc,hv⟩ := control hL ((hm x hx).sub (hm y hy)) hf
  exact ⟨V,V₀,V₁,hc,(mul_le_mul_right hv _).trans (hd x y hx hy)⟩

end Gsqg.FirstSourceControl
