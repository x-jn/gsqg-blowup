module

public import Gsqg.StripLinearSplit
public import Gsqg.StripLinearHigh

@[expose] public section

/-! # The graph part of the linear step, Lemma 5.7 -/

noncomputable section
open Set MeasureTheory
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet coord)
open Gsqg.GraphFront (phi cost Solution)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.StripLinearLow (weight second slot fv Raw)
open Gsqg.EvolutionFrozen (radius radius_pos)
open Gsqg.EvolutionPhysical (Slab)
open scoped Gsqg.GraphFront

namespace Gsqg.StripLinearSplit
variable {F : Front} {α k a c b s R m G A D T h r₀ ω δ μ Q l CΛ L V V₀ V₁ W Z H : ℝ}
    {ha : 0 < α} {h1 : α < 1} {n₆ n₇ : ℕ}
    {lam B ρ q : ℝ → ℝ} {f N : ℝ → Jet (both F) 1} {z : ℝ → ℂ}

structure Stage (F : Front) (ha : 0 < α) (h1 : α < 1) (a c b R m G : ℝ)
    (lam B ρ : ℝ → ℝ) : Prop where
  left : c ∈ Icc a 0
  right : b ≤ 0
  pos : 0 < m
  slope : ∀ s ∈ Icc c b, ∀ t ∈ Icc c s, m*(s-t) ≤ ρ t - ρ s
  size : 1 ≤ R
  kernel : |FrozenKernel.g α * Real.sqrt 2| ≤ R
  derivative : |cost F 1 ha h1 1| ≤ R
  stretch : ∀ t ∈ Icc c b, lam t ≤ R
  shear : ∀ t ∈ Icc c b, 1+B t ≤ R
  gain : (b-c+1/m)*R^3 ≤ G

namespace Stage
variable (u : Stage F ha h1 a c b R m G lam B ρ) (g : Graph ha h1 k a lam B f N z)
include u g

theorem zero (hs : s ∈ Icc c b) (hq : ∀ t ∈ Icc c s, lam t*k ≤ (1+k)*R^2*q t)
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*weightedNorm (phi F) (f t) ≤ A)
    (hn : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*(val 0 (N t)+q t*‖z t‖) ≤ D) :
    Real.exp (ρ s*k)*val 0 (f s) ≤ Real.exp (ρ c*k)*val 0 (f c) + G*(A+D) := by
  refine (g.zero_piece u.left ⟨hs.1,hs.2.trans u.right⟩ u.pos (u.slope s hs)
    u.size u.kernel (fun t ht => u.stretch t (Icc_subset_Icc_right hs.2 ht)) hq hA hD hx hn).trans ?_
  rw [← mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_trans ?_ u.gain) (add_nonneg hA hD))
  exact mul_le_mul (add_le_add (sub_le_sub hs.2 le_rfl) le_rfl)
    (pow_le_pow_right₀ u.size (by norm_num)) (sq_nonneg _)
    (add_nonneg (sub_nonneg.mpr (hs.1.trans hs.2)) (one_div_nonneg.mpr u.pos.le))

theorem first (hs : s ∈ Icc c b) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*val 0 (f t) ≤ A)
    (hn : ∀ t ∈ Icc c s, Real.exp (ρ t*k)*val 1 (N t) ≤ D) :
    Real.exp (ρ s*k)*val 1 (f s) ≤ Real.exp (ρ c*k)*val 1 (f c) + G*(A+D) := by
  refine (g.first_piece u.left ⟨hs.1,hs.2.trans u.right⟩ u.pos (u.slope s hs)
    u.size u.derivative (fun t ht => u.stretch t (Icc_subset_Icc_right hs.2 ht))
    (fun t ht => u.shear t (Icc_subset_Icc_right hs.2 ht)) hA hD hx hn).trans ?_
  rw [← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add (sub_le_sub hs.2 le_rfl) le_rfl)
      (pow_nonneg (zero_le_one.trans u.size) _)).trans u.gain) (add_nonneg hA hD))

end Stage

def fi (Q μ a T h r₀ ω k : ℝ) (n₇ : ℕ) (i : Fin 2) (ρ : ℝ → ℝ)
    (f : ℝ → Jet (both F) 1) : ℝ :=
  ⨆ t : Icc (-(Q^2)) (0:ℝ),
    Real.exp (ρ t * k) * val i (f (max a t)) / denom Q μ T h r₀ ω n₇ i.val t

private theorem sup_bound {x y : ℝ → ℝ}
    (h : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), y t > 0)
    (hb : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), x t ≤ y t * A) :
    (⨆ t : Icc (-(Q^2)) (0:ℝ), x t / y t) ≤ A ∧
      ∀ t ∈ Icc (-(Q^2)) (0:ℝ),
        x t ≤ y t * (⨆ t : Icc (-(Q^2)) (0:ℝ), x t / y t) := by
  have : Nonempty (Icc (-(Q^2)) (0:ℝ)) := ⟨⟨0, neg_nonpos.mpr (sq_nonneg _), le_rfl⟩⟩
  let F := fun t : Icc (-(Q^2)) (0:ℝ) => x t / y t
  have hf (t : Icc (-(Q^2)) (0:ℝ)) : F t ≤ A :=
    (div_le_iff₀ (h _ t.property)).mpr ((hb _ t.property).trans_eq (mul_comm _ _))
  refine ⟨ciSup_le hf, fun t ht => ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (h t ht)).mp (le_ciSup (show BddAbove (Set.range F) from
    ⟨A,forall_mem_range.mpr hf⟩) ⟨t,ht⟩)


namespace Graph
variable (g : Graph ha h1 k a lam B f N z) (w : Weights Q μ T h r₀ ω δ n₆ n₇)
include g w

theorem energy (ha₀ : a ≤ 0) (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 A) :
    0 ≤ fv Q a T h r₀ ω k ρ f ∧ ∀ t ∈ Icc (-(Q^2)) (0:ℝ),
      Real.exp (ρ t*k)*weightedNorm (phi F) (f (max a t)) ≤
        weight T h r₀ ω t * fv Q a T h r₀ ω k ρ f := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (GraphBounds.weighted_continuousOn (GraphFront.phi_mem F) g.solution.continuousOn)
  have hb := sup_bound (Q := Q)
    (x := fun t => Real.exp (ρ t*k) * weightedNorm (phi F) (f (max a t)))
    (y := weight T h r₀ ω) (A := Real.exp (A*k)*|M|/ω)
    (fun t _ => w.omega.trans_le (w.low t))
  have hc := hb (by
    intro t ht
    have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hρ t ht).2 g.pos.le)
    have h₂ := (Real.le_norm_self _).trans ((hM (max a t) ⟨le_max_left _ _,max_le ha₀ ht.2⟩).trans
      (le_abs_self _))
    have hw := w.omega
    refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (w.low t) (by positivity))
    rw [mul_div_cancel₀ _ hw.ne'])
  refine ⟨?_,hc.2⟩
  have hz : (0:ℝ) ∈ Icc (-(Q^2)) 0 := ⟨neg_nonpos.mpr (sq_nonneg _),le_rfl⟩
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans (hc.2 0 hz))
    (w.omega.trans_le (w.low 0))

end Graph


def earlyLoss (H G : ℝ) := 2*H+2*G+G*(2*H+2*G+1)

theorem early (g : Graph ha h1 k a lam B f N z) (w : Weights Q μ T h r₀ ω δ n₆ n₇)
    (u : Stage F ha h1 a a (-T) R m G lam B ρ) (haq : -(Q^2) ≤ a)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hinit : ‖f a‖ ≤ H * weightedNorm (phi F) (f a))
    (hv : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), Real.exp (ρ t*k)*weightedNorm (phi F) (f (max a t))
      ≤ weight T h r₀ ω t * V)
    (hn : ∀ t ∈ Icc a (-T), Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖z t‖) ≤ ω*W)
    (hs : s ∈ Icc (-(Q^2)) (-T)) (i : Fin 2) :
    Real.exp (ρ s*k)*val i (f (max a s)) ≤ earlyLoss H G * ω * (V+W) := by
  have hw := w.omega
  have htr (t : ℝ) (ht : t ∈ Icc (-(Q^2)) (-T)) (hta : t ≤ a) (j : Fin 2) :
      Real.exp (ρ t*k)*val j (f a) ≤ H * (2*ω*V) := by
    have hp := (hv t ⟨ht.1,ht.2.trans u.right⟩).trans
      (mul_le_mul_of_nonneg_right (w.high ht.2) hV)
    rw [max_eq_left hta] at hp
    refine (mul_le_mul_of_nonneg_left ((VerticalJet.norm_coord_le _ _ j _).trans hinit)
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp hH

  have h₀ : H*(2*ω*V) ≤ (2*H+2*G)*ω*(V+W) := by
    rw [show H*(2*ω*V) = 2*H*ω*V by ring]
    gcongr <;> linarith
  have hp : (2*H+2*G)*ω*(V+W) ≤ earlyLoss H G*ω*(V+W) := by
    unfold earlyLoss
    gcongr ?_ * ω * (V+W)
    exact le_add_of_nonneg_right (by positivity)
  rcases le_total s a with h|h
  · rw [max_eq_left h]
    exact (htr s hs h i).trans (h₀.trans hp)
  rw [max_eq_right h]
  have hstart := htr a ⟨haq,h.trans hs.2⟩ le_rfl
  have hq (t : ℝ) (ht : t ∈ Icc a (-T)) : 0 < lam t*k :=
    mul_pos (g.positive t ⟨ht.1,ht.2.trans u.right⟩) g.pos
  have hzero (r : ℝ) (hr : r ∈ Icc a (-T)) :
      Real.exp (ρ r*k)*val 0 (f r) ≤ (2*H+2*G)*ω*(V+W) := by
    have hi := u.zero g hr (q := fun t => lam t*k) (fun t ht =>
      le_mul_of_one_le_left (hq t (Icc_subset_Icc_right hr.2 ht)).le
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right g.pos.le) (one_le_pow₀ u.size)))
      (show 0 ≤ 2*ω*V by positivity) (show 0 ≤ ω*W by positivity)
    refine (hi ?_ ?_).trans ?_
    · intro t ht
      have ht' := ht.2.trans hr.2
      have ht'' := hv t ⟨haq.trans ht.1,ht'.trans u.right⟩
      rw [max_eq_right ht.1] at ht''
      exact ht''.trans (mul_le_mul_of_nonneg_right (w.high ht') hV)
    · intro t ht
      exact (mul_le_mul_of_nonneg_left (add_le_add (VerticalJet.norm_coord_le _ _ _ _) le_rfl)
        (Real.exp_pos _).le).trans (hn t (Icc_subset_Icc_right hr.2 ht))
    refine (add_le_add (hstart 0) le_rfl).trans ?_
    nlinarith only [show 0 ≤ H*ω*W by positivity,show 0 ≤ G*ω*W by positivity]

  have hs' : s ∈ Icc a (-T) := ⟨h,hs.2⟩
  fin_cases i
  · exact (hzero s hs').trans hp
  have hb := u.first g hs' (show 0 ≤ (2*H+2*G)*ω*(V+W) by positivity)
    (show 0 ≤ ω*W by positivity) (fun t ht => hzero t (Icc_subset_Icc_right hs.2 ht))
  refine (hb ?_).trans ?_
  · intro t ht
    have ht' := Icc_subset_Icc_right hs.2 ht
    exact (mul_le_mul_of_nonneg_left ((VerticalJet.norm_coord_le _ _ _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (hq t ht').le (norm_nonneg _)))) (Real.exp_pos _).le).trans
        (hn t ht')
  refine (add_le_add ((hstart 1).trans h₀) le_rfl).trans ?_
  unfold earlyLoss
  nlinarith only [show 0 ≤ G*ω*V by positivity]


structure SourceJets (Q μ T h r₀ ω δ k V₀ V₁ : ℝ) (n₇ : ℕ)
    (ρ : ℝ → ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  zero : 0 ≤ V₀
  first : 0 ≤ V₁
  bound₀ : ∀ t ∈ Icc (-T) 0,
    Real.exp (ρ t*k) * (val 0 (N t) + min 1 k * ‖z t‖) ≤
      second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 0 t * V₀
  bound₁ : ∀ t ∈ Icc (-T) 0,
    Real.exp (ρ t*k) * val 1 (N t) ≤
      second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 1 t * V₁

section Late
variable (g : Graph ha h1 k a lam B f N z) (w : Weights Q μ T h r₀ ω δ n₆ n₇)
    (u : Stage F ha h1 a (-T) 0 R m G lam B ρ)
    (bnd : SourceJets Q μ T h r₀ ω δ k V₀ V₁ n₇ ρ N z)
include g w u bnd

theorem late_zero (hs : s ∈ Icc (-T) 0) (hV : 0 ≤ V)
    (hv : ∀ t ∈ Icc (-T) 0, Real.exp (ρ t*k)*weightedNorm (phi F) (f t)
      ≤ weight T h r₀ ω t * V) :
    Real.exp (ρ s*k)*val 0 (f s) ≤ Real.exp (ρ (-T)*k)*val 0 (f (-T)) +
      G*(weight T h r₀ ω s*V + 4*r₀*denom Q μ T h r₀ ω n₇ 0 s*V₀) := by
  have hp := w.denom_pos 0 s
  have hω := w.omega.trans_le (w.low s)
  have hr := w.amp
  have hv₀ := bnd.zero
  refine u.zero g hs (q := fun _ => min 1 k) ?_ (by positivity) (by positivity) ?_ ?_

  · intro t ht
    have hR : lam t ≤ R^2 := (u.stretch t (Icc_subset_Icc_right hs.2 ht)).trans
      (by nlinarith [u.size])
    rcases le_total k 1 with hk|hk
    · rw [min_eq_right hk]
      exact mul_le_mul_of_nonneg_right
        (hR.trans (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right g.pos.le))) g.pos.le
    rw [min_eq_left hk,mul_one,mul_comm (1+k)]
    exact mul_le_mul hR (le_add_of_nonneg_left zero_le_one) g.pos.le (sq_nonneg _)
  · intro t ht
    exact (hv t (Icc_subset_Icc_right hs.2 ht)).trans
      (mul_le_mul_of_nonneg_right (w.inc ht.1 ht.2) hV)
  · intro t ht
    exact (bnd.bound₀ t (Icc_subset_Icc_right hs.2 ht)).trans
      (mul_le_mul_of_nonneg_right (w.transfer 0 ht hs.2) hv₀)

theorem late_first (hs : s ∈ Icc (-T) 0) (hZ : 0 ≤ Z)
    (hz : ∀ t ∈ Icc (-T) 0, Real.exp (ρ t*k)*val 0 (f t)
      ≤ denom Q μ T h r₀ ω n₇ 0 t * Z) :
    Real.exp (ρ s*k)*val 1 (f s) ≤ Real.exp (ρ (-T)*k)*val 1 (f (-T)) +
      G*(4*μ^2*denom Q μ T h r₀ ω n₇ 1 s*Z + 4*r₀*denom Q μ T h r₀ ω n₇ 1 s*V₁) := by
  have hp := w.denom_pos 1 s
  have hr := w.amp
  have hv₁ := bnd.first
  refine u.first g hs (by positivity) (by positivity) ?_ ?_
  · intro t ht
    exact (hz t (Icc_subset_Icc_right hs.2 ht)).trans
      (mul_le_mul_of_nonneg_right (w.transfer_first ht) hZ)
  · intro t ht
    exact (bnd.bound₁ t (Icc_subset_Icc_right hs.2 ht)).trans
      (mul_le_mul_of_nonneg_right (w.transfer 1 ht hs.2) hv₁)

end Late


variable {R' m' G' P : ℝ}
structure Gains (Q μ L H G' G : ℝ) (n₆ n₇ : ℕ) : Prop where
  init : 0 ≤ H
  early : 0 ≤ G'
  late : 0 ≤ G
  large : 1 ≤ L
  small : μ ≤ 1
  absorb : 2*earlyLoss H G'*Q^n₆ ≤ μ*Q^n₇
  zero : 2*G*μ^2 ≤ 1
  first : 4*G*μ ≤ L^2

set_option maxHeartbeats 1100000 in
theorem both_jets (g : Graph ha h1 k a lam B f N z) (w : Weights Q μ T h r₀ ω δ n₆ n₇)
    (pre : Stage F ha h1 a a (-T) R' m' G' lam B ρ)
    (post : Stage F ha h1 a (-T) 0 R m G lam B ρ)
    (bnd : SourceJets Q μ T h r₀ ω δ k V₀ V₁ n₇ ρ N z)
    (gain : Gains Q μ L H G' G n₆ n₇)
    (haq : -(Q^2) ≤ a) (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 A)
    (hinit : ‖f a‖ ≤ H * weightedNorm (phi F) (f a))
    (hW : 0 ≤ W)
    (hn : ∀ t ∈ Icc a (-T), Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖z t‖) ≤ ω*W) :
    let E := fv Q a T h r₀ ω k ρ f
    let F₀ := fi Q μ a T h r₀ ω k n₇ 0 ρ f
    let F₁ := fi Q μ a T h r₀ ω k n₇ 1 ρ f
    F₀ ≤ μ*E + 4*G*r₀*V₀ + W ∧
    F₁ ≤ L^2*μ*(E+F₀) + 4*G*r₀*V₁ + W := by
  intro E F₀ F₁
  obtain ⟨hE,hv⟩ := g.energy w pre.left.2 hρ
  change 0 ≤ E at hE
  let M := earlyLoss H G'*ω*(E+W)
  let d := denom Q μ T h r₀ ω n₇
  have hw := w.omega
  have hμ := w.pos
  have hG := gain.late
  have hr := w.amp
  have h₀ := bnd.zero
  have h₁ := bnd.first
  have hd (i : ℕ) (t : ℝ) : 0 < d i t := w.denom_pos _ _
  have hi {s} (hs : s ∈ Icc (-(Q^2)) (-T)) := early g w pre haq gain.init gain.early hE hW hinit hv hn hs
  have hj (i : Fin 2) : Real.exp (ρ (-T)*k) * val i (f (-T)) ≤ M := by
    simpa only [max_eq_right post.left.1] using hi ⟨haq.trans post.left.1,le_rfl⟩ i

  have hM (i : ℕ) (t : ℝ) : M ≤ d i t * (μ/2*E + W) := by
    have hq := zero_lt_one.trans_le w.large
    have hh : Q^n₇ * radius h r₀ (-T) ≤ d i t :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.large
        (show n₇ ≤ (1+i)*n₇ by rw [add_mul,one_mul]; omega))
        (radius_pos w.amp _ _).le).trans (w.floor i t)
    have hmq : earlyLoss H G'*ω ≤ d i t * (μ/2) := by
      rw [w.endpoint]
      nlinarith only [mul_le_mul_of_nonneg_right gain.absorb (radius_pos w.amp h (-T)).le,
        mul_le_mul_of_nonneg_left hh hμ.le]
    refine (mul_le_mul_of_nonneg_right hmq (add_nonneg hE hW)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [gain.small]) (hd _ _).le
  have hz := sup_bound (Q := Q)
    (x := fun t => Real.exp (ρ t*k)*val 0 (f (max a t))) (y := d 0)
    (A := μ*E+4*G*r₀*V₀+W) (fun t _ => hd 0 t)
  have hF := hz (by
    intro t ht
    have hdt := hd 0 t
    rcases le_total t (-T) with hu|hu
    · exact ((hi ⟨ht.1,hu⟩ 0).trans (hM 0 t)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hμ.le hE, show 0 ≤ 4*G*r₀*V₀ by positivity]) hdt.le)
    rw [max_eq_right (post.left.1.trans hu)]
    have hlate := late_zero g w post bnd ⟨hu,ht.2⟩ hE (by
      intro r hr'
      simpa only [max_eq_right (post.left.1.trans hr'.1)] using
        hv r ⟨haq.trans (post.left.1.trans hr'.1),hr'.2⟩)
    refine (hlate.trans (add_le_add ((hj 0).trans (hM 0 t)) le_rfl)).trans ?_
    have hw' : weight T h r₀ ω t ≤ d 0 t * μ^3 := by
      apply (div_le_iff₀ (by positivity : 0 < μ^3)).mp
      rw [div_eq_mul_inv]
      exact w.main 0 hu
    have hs : G * (weight T h r₀ ω t * E) ≤ d 0 t * (μ/2*E) := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hG) hE,
        mul_le_mul_of_nonneg_right gain.zero (show 0 ≤ d 0 t*μ*E by positivity)]
    unfold d at *
    linarith only [hs])

  have hF₀ : 0 ≤ F₀ := by
    have ht : (0:ℝ) ∈ Icc (-(Q^2)) 0 := ⟨neg_nonpos.mpr (sq_nonneg _),le_rfl⟩
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hF.2 0 ht)) (hd 0 0)
  refine ⟨hF.1, (sup_bound (Q := Q)
    (x := fun t => Real.exp (ρ t*k)*val 1 (f (max a t))) (y := d 1)
    (A := L^2*μ*(E+F₀)+4*G*r₀*V₁+W) (fun t _ => hd 1 t) ?_).1⟩
  intro t ht
  have hdt := hd 1 t
  have hle : μ/2*E ≤ L^2*μ*E := by
    have h2 : 1 ≤ L^2 := one_le_pow₀ gain.large
    exact mul_le_mul_of_nonneg_right (by nlinarith) hE
  rcases le_total t (-T) with hu|hu
  · refine ((hi ⟨ht.1,hu⟩ 1).trans (hM 1 t)).trans (mul_le_mul_of_nonneg_left ?_ hdt.le)
    nlinarith only [hle,show 0 ≤ L^2*μ*F₀ by positivity,show 0 ≤ 4*G*r₀*V₁ by positivity]
  rw [max_eq_right (post.left.1.trans hu)]
  have hlate := late_first g w post bnd ⟨hu,ht.2⟩ hF₀ (by
    intro r hr'
    have hp := hF.2 r ⟨haq.trans (post.left.1.trans hr'.1),hr'.2⟩
    rw [max_eq_right (post.left.1.trans hr'.1)] at hp
    exact hp)
  refine (hlate.trans (add_le_add ((hj 1).trans (hM 1 t)) le_rfl)).trans ?_
  have hf := mul_le_mul_of_nonneg_right gain.first (show 0 ≤ μ*d 1 t*F₀ by positivity)
  have he := mul_le_mul_of_nonneg_left hle hdt.le
  unfold d at *
  linarith only [hf,he]


section Scales
open Gsqg.EvolutionFrozen (scaleQ)
open Gsqg.EvolutionSelected (degree)
open Gsqg.StripLinearLow (Ready tiny)
open Gsqg.StripLinearHigh (Strip)
open Gsqg.CriticalBand (Thin)

def base (F : Front) (ha : 0 < α) (h1 : α < 1) (A : ℝ) :=
  max (1+2*A) (max |FrozenKernel.g α * Real.sqrt 2| |cost F 1 ha h1 1|)

def price (R b : ℝ) := (1+64/b)*R^3

def prePower (CΛ : ℝ) : ℕ := 7 + 3*(⌈CΛ⌉₊+1)
def initPower (α CΛ : ℝ) : ℕ := ((EvolutionGrowth.exponent (degree α CΛ) + 3) * (12*(1+1)))
def required (α CΛ : ℝ) (n₆ : ℕ) : ℕ :=
  n₆ + 2*(initPower α CΛ + prePower CΛ) + 4

private theorem early_growth (hQ : 4 ≤ Q) (p q : ℕ) :
    2*earlyLoss (Q^p) (Q^q) ≤ Q^(2*(p+q)+3) := by
  let M := Q^(p+q)
  have hq : 1 ≤ Q := by linarith
  have hM : 1 ≤ M := one_le_pow₀ hq
  have h₁ : Q^p ≤ M := pow_le_pow_right₀ hq (by omega)
  have h₂ : Q^q ≤ M := pow_le_pow_right₀ hq (by omega)
  have h₃ : 64 ≤ Q^3 := by
    exact (show (64:ℝ) ≤ 4^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ 3)
  have hp := pow_nonneg (zero_le_one.trans hq) q
  have hg : Q^q * (2*Q^p+2*Q^q+1) ≤ M * (5*M) :=
    mul_le_mul h₂ (by linarith) (by have := pow_nonneg (zero_le_one.trans hq) p; positivity)
      (zero_le_one.trans hM)
  rw [pow_add, Nat.mul_comm 2, pow_mul]
  change _ ≤ M^2 * Q^3
  unfold earlyLoss
  nlinarith only [hM,h₁,h₂,hg,mul_le_mul_of_nonneg_left h₃ (sq_nonneg M)]

private theorem separation (hQ : 4 ≤ Q) (hp : 0 < μ) (hm : μ ≤ 1) (hc : 1 ≤ μ^2*Q)
    (hn : required α CΛ n₆ ≤ n₇) :
    1+Q^n₆ ≤ 2*μ^2*Q^n₇ ∧
    2*earlyLoss (Q^initPower α CΛ) (Q^prePower CΛ)*Q^n₆ ≤ μ*Q^n₇ := by
  have hq : 1 ≤ Q := by linarith
  have hqp := zero_lt_one.trans_le hq
  unfold required at hn
  constructor
  · have hs := pow_le_pow_right₀ hq (show n₆+1 ≤ n₇ by omega)
    rw [pow_succ] at hs
    nlinarith only [one_le_pow₀ (n := n₆) hq,
      mul_le_mul_of_nonneg_left hs (sq_nonneg μ),
      mul_le_mul_of_nonneg_left hc (pow_nonneg hqp.le n₆)]
  · let p := initPower α CΛ
    let q := prePower CΛ
    have hs := pow_le_pow_right₀ hq (show 2*(p+q)+3+n₆+1 ≤ n₇ by unfold p q; omega)
    rw [pow_succ] at hs
    refine (mul_le_mul_of_nonneg_right (early_growth hQ p q) (pow_nonneg hqp.le n₆)).trans ?_
    rw [← pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hp.le)
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) (hc.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hqp.le))

private theorem early_gain (hQ : 4 ≤ Q) (hl : 0 < l) (hi : l⁻¹ ≤ Q)
    (hlen : -T-a ≤ Q^2) :
    (-T-a+1/((l/16)/(4*Q^2)))*(Q^(⌈CΛ⌉₊+1))^3 ≤ Q^prePower CΛ := by
  have hq : 1 ≤ Q := by linarith
  have hqp := zero_lt_one.trans_le hq
  have h₃ : 65 ≤ Q^4 :=
    (show (65:ℝ) ≤ 4^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hQ _)
  have he : 1/((l/16)/(4*Q^2)) = Q^2*(64*l⁻¹) := by field_simp; ring
  rw [prePower,pow_add Q 7,Nat.mul_comm 3,pow_mul,he]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₂ := pow_le_pow_right₀ hq (show 2 ≤ (3:ℕ) by norm_num)
  nlinarith only [hlen,h₂,mul_le_mul_of_nonneg_left hi (sq_nonneg Q),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ Q^3 by positivity)]


private theorem stages (w : Slab a T Q CΛ l lam B) (u : Strip a Q T l A ρ)
    (hQ : 4 ≤ Q) (hi : l⁻¹ ≤ Q) (hc : Q ^ (-(1/2):ℝ) ≤ l)
    (hb : 0 < b) (hl : b ≤ l) (hl' : l ≤ A) (ht : 0 < T)
    (hr : base F ha h1 A ≤ Q) :
    Stage F ha h1 a a (-T) (Q^(⌈CΛ⌉₊+1)) ((l/16)/(4*Q^2)) (Q^prePower CΛ) lam B ρ ∧
    Stage F ha h1 a (-T) 0 (base F ha h1 A) ((l/16)/(4*T)) (price (base F ha h1 A) b*T)
      lam B ρ := by
  let R := base F ha h1 A
  have hp := w.frequency
  have hq : 1 ≤ Q := by linarith
  have hqp := zero_lt_one.trans_le hq
  have h₀ : 1+2*A ≤ R := le_max_left _ _
  have h₁ : |FrozenKernel.g α * Real.sqrt 2| ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : |cost F 1 ha h1 1| ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 1 ≤ R := by linarith
  have hR' : R ≤ Q^(⌈CΛ⌉₊+1) := hr.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hq (show 1 ≤ ⌈CΛ⌉₊+1 by omega))
  have h₃ (t : ℝ) (ht : t ∈ Icc a (-T)) : lam t+B t ≤ Q^⌈CΛ⌉₊ :=
    (EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn w.derivative t ⟨ht.1,ht.2.trans w.join.2⟩).trans
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hq (Nat.le_ceil _))
  have h₄ : 1+Q^⌈CΛ⌉₊ ≤ Q^(⌈CΛ⌉₊+1) := by
    rw [pow_succ]
    nlinarith [show 1 ≤ Q^⌈CΛ⌉₊ from one_le_pow₀ hq]
  constructor
  · refine ⟨left_mem_Icc.mpr w.start_neg.le,w.join.2,by positivity,u.early,
      hR.trans hR',h₁.trans hR',h₂.trans hR',?_,?_,early_gain hQ hp hi ?_⟩
    · intro t ht
      linarith only [h₃ t ht,h₄,w.nonnegative t ⟨ht.1,ht.2.trans w.join.2⟩]
    · intro t ht
      linarith only [h₃ t ht,h₄,w.final_pos,w.anti ⟨ht.1,ht.2.trans w.join.2⟩
        (right_mem_Icc.mpr w.start_neg.le) (ht.2.trans w.join.2)]
    · linarith only [w.duration,neg_le_abs a,w.time]

  refine ⟨w.join,le_rfl,by positivity,u.late,hR,h₁,h₂,?_,?_,?_⟩
  · intro t ht'
    linarith only [h₀,hl',hc,w.late_shear t ht',w.nonnegative t (Icc_subset_Icc_left w.join.1 ht'),
      le_abs_self (lam t - lam 0),w.final]
  · intro t ht'
    linarith only [h₀,hl',hp,hc,w.late_shear t ht',abs_nonneg (lam t - lam 0)]
  · have he : 0- -T+1/((l/16)/(4*T)) = (1+64/l)*T := by field_simp; ring
    rw [he,price,mul_right_comm (1+64/l)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hb hl))
        (pow_nonneg (zero_le_one.trans hR) _)) ht.le

end Scales


open Gsqg.EvolutionFrozen (scaleQ)
open Gsqg.EvolutionSelected (degree)
open Gsqg.StripLinearLow (Ready tiny)
open Gsqg.StripLinearHigh (Strip Equation reflect scalar)
open Gsqg.CriticalBand (Thin)
open Gsqg.GraphDuhamel (constant)
open Filter

/-- Auxiliary size conditions independent of paths, frequency, and source. -/
structure Large (F : Front) (ha : 0 < α) (h1 : α < 1) (A b L : ℝ) : Prop where
  one : 1 ≤ L
  bound : base F ha h1 A ≤ scaleQ L
  gap : L^80 ≤ scaleQ L
  length : 4*price (base F ha h1 A) b ≤ b*L

theorem large (F : Front) (ha : 0 < α) (h1 : α < 1) (A : ℝ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, Large F ha h1 A b L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),EvolutionPhysical.tendsto_scale.eventually_ge_atTop
    (base F ha h1 A),Real.tendsto_log_atTop.eventually_ge_atTop 80,
    eventually_ge_atTop (4*price (base F ha h1 A) b/b)] with L hL hq hl hd
  have hp := zero_lt_one.trans_le hL
  refine ⟨hL,hq,?_,((div_le_iff₀ hb).mp hd).trans_eq (mul_comm _ _)⟩
  rw [scaleQ, ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
    Real.log_pow, Real.log_exp]
  push_cast
  nlinarith

variable {hf : Thin α F} {c₀ C : ℝ}

private theorem late_gain (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hL : 1 ≤ L) (hD : 4*D ≤ b*L) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    2*(D*T)*μ^2 ≤ 1 ∧ 4*(D*T)*μ ≤ L^2 := by
  intro μ T
  have hLp := zero_lt_one.trans_le hL
  have hμ : 0 < μ := inv_pos.mpr (pow_pos hLp 40)
  have hμ' : L^2*μ ≤ 1 := by
    unfold μ
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hL (by norm_num))
  have he : 4*(D*T)*μ ≤ L^2 := by
    have hp := hb.trans_le hl
    rw [show 4*(D*T)*μ = 4*D*(c₀*L)/l by unfold T; field_simp]
    rw [div_le_iff₀ hp]
    refine (mul_le_mul hD (show c₀*L ≤ L from mul_le_of_le_one_left hLp.le hc.2)
      (mul_nonneg hc.1.le hLp.le) (mul_nonneg hb.le hLp.le)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg L)]
  exact ⟨by nlinarith only [hμ',mul_le_mul_of_nonneg_right he hμ.le],he⟩


def JetBounds (Q μ L a T h r₀ ω k D V₀ V₁ W : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ)
    (f : ℝ → Jet (both F) 1) : Prop :=
  let E := fv Q a T h r₀ ω k ρ f
  let F₀ := fi Q μ a T h r₀ ω k n₇ 0 ρ f
  let F₁ := fi Q μ a T h r₀ ω k n₇ 1 ρ f
  F₀ ≤ μ*E + 4*(D*T)*r₀*V₀ + W ∧
  F₁ ≤ L^2*μ*(E+F₀) + 4*(D*T)*r₀*V₁ + W

theorem reflect_solution (w : Slab a T Q CΛ l lam B) (hk : k < 0)
    (he : Equation ha h1 k a lam B N z f) :
    Solution F 1 ha h1 (fun t => lam t*|k|) B
      (reflect N + fun t => constant F (scalar z t)) a 0 a (reflect f a) (reflect f) := by
  rw [Equation,ite_eq_right (not_lt.mpr hk.le)] at he
  apply (GraphNegative.graph_iff (w.coeff (abs_pos.mpr hk.ne)) ha h1
    (reflect N + fun t => constant F (scalar z t)) a (reflect f a) (reflect f)).mpr
  simp only [Pi.add_apply,reflect,scalar,map_add (GraphNegative.jet (both F) 1),
    GraphNegative.jet_involutive _ _ _,StripLinearHigh.constant_jet,starRingEnd_self_apply]
  exact he

theorem SourceJets.reflect_input (u : SourceJets Q μ T h r₀ ω δ k V₀ V₁ n₇ ρ N z) :
    SourceJets Q μ T h r₀ ω δ k V₀ V₁ n₇ ρ (reflect N) (scalar z) := by
  refine ⟨u.zero,u.first,?_,?_⟩
  · simpa only [val,reflect,scalar,GraphNegative.coord_jet,norm_star,Complex.norm_conj] using u.bound₀
  · simpa only [val,reflect,GraphNegative.coord_jet,norm_star] using u.bound₁

theorem JetBounds.reflect_output (u : JetBounds Q μ L a T h r₀ ω k D V₀ V₁ W n₇ ρ (reflect f)) :
    JetBounds Q μ L a T h r₀ ω k D V₀ V₁ W n₇ ρ f := by
  unfold JetBounds at *
  rw [StripLinearHigh.fv_reflect] at u
  simpa only [fi,val,reflect,GraphNegative.coord_jet,norm_star] using u


set_option maxRecDepth 3200 in
set_option maxHeartbeats 1200000 in
/-- The two remaining slots of Lemma 5.7. Applies directly to every signed
solution and initial trace returned by StripLinearHigh.st_lin. The early
term has coefficient 1 after division by the two chosen slot weights. -/
theorem st_lin (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hx : Large F ha h1 A b L) (hn : required α CΛ n₆ ≤ n₇) (hk : k ≠ 0) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    let D := price (base F ha h1 A) b
    Slab a T Q CΛ l lam B → Strip a Q T l A ρ →
    Raw Q μ a T h r₀ ω (tiny L) |k| V W lam ρ N z →
    SourceJets Q μ T h r₀ ω (tiny L) |k| V₀ V₁ n₇ ρ N z →
    Equation ha h1 k a lam B N z f →
    ‖f a‖ ≤ GraphEndpoint.factor Q (degree α CΛ) 1 * ‖GraphEnergy.iota F 1 (f a)‖ →
    JetBounds Q μ L a T h r₀ ω |k| D V₀ V₁ W n₇ ρ f := by
  intro Q μ h T r₀ ω D w u src jets eq trace
  have hq : 1 ≤ Q := le_trans (by norm_num : (1:ℝ) ≤ 4) s.size
  have hp := zero_lt_one.trans_le hq
  have hm : 0 < μ := inv_pos.mpr (pow_pos s.scale 40)
  have hμ : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx.one)
  have hscale : 1 ≤ μ^2*Q := by
    unfold μ
    rw [inv_pow,← pow_mul,inv_mul_eq_div]
    exact (one_le_div (by have := s.scale; positivity)).mpr hx.gap
  have hh := mul_pos w.frequency hm
  have hT : 0 < T := div_pos (mul_pos hc.1 s.scale) hh
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos s.scale 78)
  have hR : 0 < base F ha h1 A := lt_of_lt_of_le (by linarith [w.frequency,s.upper] :
    0 < 1 + 2*A) (le_max_left _ _)
  have hd : 0 < D := by unfold D price; positivity
  obtain ⟨hsep,hgain⟩ := separation s.size hm hμ hscale hn
  obtain ⟨hzero,hfirst⟩ := late_gain hc hb hl hx.one hx.length

  have gain : Gains Q μ L (Q^initPower α CΛ) (Q^prePower CΛ) (D*T) n₆ n₇ :=
    ⟨pow_nonneg hp.le _,pow_nonneg hp.le _,(mul_pos hd hT).le,hx.one,hμ,hgain,hzero,hfirst⟩
  have weights : Weights Q μ T h r₀ ω (tiny L) n₆ n₇ :=
    ⟨hq,hm,hh.le,hr,rfl,hsep,s.square h hh⟩
  obtain ⟨pre,post⟩ := stages w u s.size s.inverse s.cap hb hl s.upper hT hx.bound
  have hinit : ‖f a‖ ≤ Q^initPower α CΛ * weightedNorm (phi F) (f a) :=
    trace.trans (mul_le_mul_of_nonneg_left (GraphDuhamel.iota_le_weighted _) (pow_nonneg hp.le _))
  have apply_pos (N' : ℝ → Jet (both F) 1) (z' : ℝ → ℂ) (f' : ℝ → Jet (both F) 1)
      (src' : Raw Q μ a T h r₀ ω (tiny L) |k| V W lam ρ N' z')
      (jets' : SourceJets Q μ T h r₀ ω (tiny L) |k| V₀ V₁ n₇ ρ N' z')
      (sol : Solution F 1 ha h1 (fun t => lam t*|k|) B
        (N' + fun t => constant F (z' t)) a 0 a (f' a) f')
      (init : ‖f' a‖ ≤ Q^initPower α CΛ * weightedNorm (phi F) (f' a)) :
      JetBounds Q μ L a T h r₀ ω |k| D V₀ V₁ W n₇ ρ f' := by
    obtain ⟨hN,hz⟩ := src'.integrable w (abs_pos.mpr hk) hr u.bounds
    have graph : Graph ha h1 |k| a lam B f' N' z' :=
      ⟨fun t ht => w.final_pos.trans_le (w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2),
        w.nonnegative,w.lip.choose_spec.continuousOn,w.lipB.choose_spec.continuousOn,
        abs_pos.mpr hk,hN,hz,sol⟩
    exact both_jets graph weights pre post jets' gain
      (by linarith only [neg_le_abs a,w.duration]) u.bounds init src'.early src'.first
  rcases lt_or_gt_of_ne hk with hneg|hpos
  · refine (apply_pos _ _ _ (StripLinearHigh.raw_reflect src) jets.reflect_input
      (reflect_solution w hneg eq) ?_).reflect_output
    simpa only [reflect,GraphNegative.jet_norm,StripLinearHigh.norm_jet] using hinit
  rw [Equation,ite_eq_left hpos] at eq
  exact apply_pos N z f src jets eq hinit


set_option maxHeartbeats 900000 in
/-- Lemma 5.7, all three slots on the same selected signed graph. Neither
the branch nor the initial direction depends on any source. The graph is
chosen before the upper bounds on the two vertical source coordinates. -/
theorem st_lin_full (s : Ready ha h1 hf Z C A c₀ L l n₆) (hC : 1 ≤ C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hx : Large F ha h1 A b L) (hk : k ≠ 0)
    (hn : EvolutionEstimates.cost (degree α CΛ) 1 ≤ n₆) (hn' : required α CΛ n₆ ≤ n₇) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    let p := |k|
    let hp := abs_pos.mpr hk
    ∀ w : Slab a T Q CΛ l lam B, Strip a Q T l A ρ →
    ∃ x, StripLinearLow.datum ha h1 hf w hp μ x ∧
      (∀ y, StripLinearLow.datum ha h1 hf w hp μ y → y = x) ∧
      ∀ (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) (V W : ℝ),
      Raw Q μ a T h r₀ ω (tiny L) p V W lam ρ N z →
      ∃ f, Equation ha h1 k a lam B N z f ∧ StripLinearHigh.Selected ha h1 hf w hk μ x N z f ∧
        fv Q a T h r₀ ω p ρ f ≤ StripLinearHigh.coeff A C * StripLinearHigh.rate Z p μ L T *
          r₀ * V + Q^StripLinearHigh.exponent α CΛ n₆*W ∧
        ∀ V₀ V₁, SourceJets Q μ T h r₀ ω (tiny L) p V₀ V₁ n₇ ρ N z →
          JetBounds Q μ L a T h r₀ ω p (price (base F ha h1 A) b) V₀ V₁ W n₇ ρ f := by
  intro Q μ h T r₀ ω p hp w u
  obtain ⟨x,hinit,hu,h⟩ := StripLinearHigh.st_lin s hC hc hk hn w u
  refine ⟨x,hinit,hu,?_⟩
  intro N z V W src
  obtain ⟨f,he,hsel,htr,hv⟩ := h N z V W src
  exact ⟨f,he,hsel,hv,fun _ _ jets => st_lin s hc hb hl hx hn' hk w u src jets he htr⟩

open EvolutionFrozen (branchRate)
open CriticalWindow (critical)

/-- The same front and spectral data realize the hypotheses of the
energy and both graph slots, uniformly over all k. -/
theorem realized (ha : 0 < α) (h1 : α < 1) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, ∃ C ≥ 1, ∃ κ₂ c A,
    ∃ D : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∃ b > 0, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ n₆ : ℕ, ∀ᶠ L : ℝ in atTop,
      let l := D.frequency (L^40)⁻¹
      let T := c₀ * L / (l * (L^40)⁻¹)
      let Q := scaleQ L
      Ready ha h1 hf Z C (critical ha h1 hf 0) c₀ L l n₆ ∧
        Large F ha h1 (critical ha h1 hf 0) b L ∧ b ≤ l ∧
        ∀ CΛ ≥ (3:ℝ), Slab (-Q) T Q CΛ l (fun _ => l) (fun t => (1-t)/Q^3) := by
  obtain ⟨Z,hZ,F,hf,C,hC,κ₂,c,A,D,h⟩ := StripLinearLow.realized ha h1
  let b := 3/4 * critical ha h1 hf 0
  have hb : 0 < b := mul_pos (by norm_num) (CriticalWindow.critical_spec ha h1 hf le_rfl).pos
  refine ⟨Z,hZ,F,hf,C,hC,κ₂,c,A,D,b,hb,?_⟩
  intro c₀ hc n₆
  filter_upwards [h c₀ hc n₆,large F ha h1 (critical ha h1 hf 0) hb,D.scaled_frequency]
    with L hL hu hs
  exact ⟨hL.1,hu,hs.2.2.1,hL.2⟩

theorem SourceJets.toRaw (u : SourceJets Q μ T h r₀ ω δ k V₀ V₁ n₇ ρ N z)
    (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hm : AEStronglyMeasurable N (volume.restrict (Icc a 0)))
    (hs : AEStronglyMeasurable z (volume.restrict (Icc a 0)))
    (hi : ∀ t ∈ Icc a (-T), Real.exp (ρ t*k) * (‖N t‖+lam t*k*‖z t‖) ≤ ω*W)
    (hj : ∀ t ∈ Icc (-T) 0,
      Real.exp (ρ t*k) * (weightedNorm (phi F) (N t)+min 1 k*‖z t‖) ≤ second T h r₀ ω δ t*V) :
    Raw Q μ a T h r₀ ω δ k V W lam ρ N z :=
  ⟨hv,hw,hm,hs,hi,hj,n₇,V₀,V₁,fun t ht => ⟨u.bound₀ t ht,u.bound₁ t ht⟩⟩

end Gsqg.StripLinearSplit
