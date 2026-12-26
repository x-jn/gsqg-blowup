module

public import Gsqg.Plane.RealStrip.Sampled
public import Gsqg.Plane.RealStrip.GeneralMatrixMovedScale

@[expose] public section

/-!
# Passing the matrix estimates to an offset

The scalar and the offset are composed with the same inverse clock.
The spatial error is added to the early constant at every order.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrixMoved

open Set Filter StripTimes
open MovingFrame (traceless)
open TimeChange (physical)
open Compactness (rep rep_of_mem)
open LevelVelocity (Kd)
open GevreyBump (ρ)
open Gsqg.StripMatrixLate (path)
open Gsqg.Plane.RealStrip.GeneralMatrix (Result shear)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {P : Weighted.Front} {α d l T S f cA CA D J : ℝ} {C : ℕ → ℝ}
  {ν : ℝ → ℝ} {W : Path}

/-- The spatial matrix bound is uniform in the cutoff. -/
def Spatial (α D : ℝ) : Prop :=
  ∀ {d : ℝ} {U : Point → ℝ}, 0 < d → Continuous U → (∀ z, U z ∈ Icc (0:ℝ) 1) →
    (∀ z, |z.2| ≤ 17/20 → U z = 1) → (∀ z, 23/20 ≤ |z.2| → U z = 0) →
    ∀ x : Point, ‖x‖ ≤ 1/2 → traceless (fderiv ℝ (Kd ρ α d U) x) ∧
      ‖fderiv ℝ (Kd ρ α d U) x - fderiv ℝ (Kd ρ α d U) 0‖ ≤ D*‖x‖

/-- The temporal matrix bound is uniform in both the path and its domain. -/
def Moving (α J : ℝ) : Prop :=
  ∀ {d u v M K : ℝ} {U U' : ℝ → Point → ℝ} {x : ℝ → Point},
    0 < d → 0 ≤ M → 0 ≤ K →
    (∀ t ∈ Icc u v, Continuous (U t)) →
    (∀ t ∈ Icc u v, ∀ z, U t z ∈ Icc (0:ℝ) 1) →
    (∀ t ∈ Icc u v, ∀ z, |z.2| ≤ 17/20 → U t z = 1) →
    (∀ t ∈ Icc u v, ∀ z, 23/20 ≤ |z.2| → U t z = 0) →
    (∀ t ∈ Icc u v, ∀ z, HasDerivWithinAt (fun s ↦ U s z) (U' t z) (Icc u v) t) →
    (∀ t ∈ Icc u v, ∀ z, |U' t z| ≤ M*(1+|z.1|)) →
    (∀ t ∈ Icc u v, ‖x t‖ ≤ 1/2) →
    (∀ t ∈ Icc u v, ∀ r ∈ Icc u v, ‖x t - x r‖ ≤ K * |t-r|) →
    FirstStretch.Regular (fun t => fderiv ℝ (Kd ρ α d (U t)) (x t)) (Icc u v) (J*(M+K))

theorem spatial_bound (h : Result P α d l T S f cA CA C ν W) (a : Offset T l)
    (hd : 0 < d) (hD : 0 < D) (hb : Spatial α D) (hs : Small cA D l)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    traceless (sampleMatrix α d W a t) ∧
      ‖sampleMatrix α d W a t - path α d W t‖ ≤ D * epsilon l := by
  have hx : ‖rep a.val t‖ ≤ epsilon l := by
    rw [rep_of_mem _ ht]
    exact a.property.1 _
  obtain ⟨htr,hm⟩ := hb hd (h.slices _ ht) (h.profile.range _ ht)
    (fun z hz => h.profile.plateau _ ht z (by linarith))
    (fun z hz => h.profile.support _ ht z (by linarith)) _ (hx.trans hs.offset)
  exact ⟨htr,hm.trans (mul_le_mul_of_nonneg_left hx hD.le)⟩

theorem regular (h : Result P α d l T S f cA CA C ν W) (a : Offset T l)
    (hd : 0 < d) (hC : 0 ≤ CA) (hm : Moving α J) (hs : Small cA D l) :
    FirstStretch.Regular (fun s => sampleMatrix α d W a (physical 0 T ν s)) (Icc (-S) 0)
      ((J*(CA+1)) * (nextScale l)⁻¹^78) := by
  obtain ⟨U',hU'⟩ := h.transport
  let U := fun s => W (physical 0 T ν s)
  let x := fun s => rep a.val (physical 0 T ν s)
  have hrep (s : ℝ) (hv : s ∈ Icc (-S) 0) : x s = a.val ⟨physical 0 T ν s,hU'.back hv⟩ :=
    rep_of_mem _ (hU'.back hv)
  rw [mul_assoc,add_mul,one_mul]
  refine hm (U := U) (U' := U') (x := x) hd (by positivity) (by positivity)
    (fun _ hv => h.slices _ (hU'.back hv)) (fun _ hv => h.profile.range _ (hU'.back hv))
    (fun _ hv z hz => h.profile.plateau _ (hU'.back hv) z (by linarith))
    (fun _ hv z hz => h.profile.support _ (hU'.back hv) z (by linarith))
    hU'.derivative hU'.bound ?_ ?_
  · intro s hv
    rw [hrep s hv]
    exact (a.property.1 _).trans hs.offset
  · intro s hv r hr
    rw [hrep s hv,hrep r hr]
    exact (a.property.2 _ _).trans
      (mul_le_mul hs.rate (hU'.inverse s hv r hr) (abs_nonneg _) (by positivity))

theorem shift (h : Result P α d l T S f cA CA C ν W) (a : Offset T l)
    (hd : 0 < d) (hc : 0 < cA) (hC : cA ≤ CA)
    (hD : 0 < D) (hb : Spatial α D) (hm : Moving α J)
    (hs : Small cA D l) {K : ℕ → ℝ}
    (hK : ∀ n : ℕ, epsilon l ≤ K n * (q l)⁻¹ ^ n) :
    Sampled P α d l T S f (cA/2) (max (2*CA) (J*(CA+1)))
      (fun n => C n + D * K n) ν W a := by
  have he := spatial_bound h a hd hD hb hs
  refine ⟨fun t ht => (he t ht).1,?_,?_,
    (regular h a hd (hc.le.trans hC) hm hs).weaken
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · intro t ht hw n
    have hb' := h.early t ht hw n
    calc
      _ ≤ ‖sampleMatrix α d W a t - path α d W t‖ +
          ‖path α d W t - EarlyStretch.base (shear P α)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ D * (K n * (q l)⁻¹ ^ n) + C n * (q l)⁻¹ ^ n :=
        add_le_add ((he t ht).2.trans (mul_le_mul_of_nonneg_left (hK n) hD.le)) hb'
      _ = _ := by ring
  · intro t ht hw
    exact shift_entries hc hC (le_max_left _ _) (by unfold Stretch.wave; positivity)
      (h.late t ht hw) (he t ht).2 hs.shear hs.noise

end Gsqg.Plane.RealStrip.GeneralMatrixMoved
