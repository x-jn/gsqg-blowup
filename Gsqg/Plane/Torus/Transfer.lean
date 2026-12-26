module

public import Gsqg.Plane.Torus.Estimates
public import Gsqg.Plane.Torus.Flow
public import Gsqg.Plane.Torus.Increment
public import Gsqg.Plane.Core

/-!
# Transfer from a physical torus flow to the planar obstruction
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  {A : X → Data} {P G J : X → E → ℝ} {F : X → Field} {e : Bool}
  {α δ N T R η κ C D B m l n k : ℝ}

/-- If every trial were regular, the rescaled relative velocities and
the common exterior field would furnish the ruled-out family. -/
theorem transfer (ha : 0 < α) (hu : α < 1) (hN : 0 < N) (hd : 0 < δ)
    (hC : 1 ≤ C) (hA : SpaceBound α C) (hB : TimeBound α B)
    (w : Control α R κ D T η B)
    (hc : Continuous A) (hpar : ∀ x, Parity e (A x))
    (hp : Continuous fun p : X × E => P p.1 p.2)
    (hg : Continuous fun p : X × E => G p.1 p.2)
    (hj : Continuous fun p : X × E => J p.1 p.2)
    (hf : Continuous fun p : X × Point => F p.1 p.2) (he : ∀ x, Symmetry e (F x))
    (a : ∀ x, Initial α δ R κ (A x) (P x) (G x) (J x) m l n k)
    (h0 : ∀ x, ∃ c : ℝ, ∀ y : E,
      F x (δ • L.symm y) / (N * δ^α) = P x y + G x y + J x y + c)
    (h : ∀ x, Gsqg.ExistsThrough α (F x) (T/N)) :
    Nonempty (Core.General.Family α C η T (fun x => pull (A x))) ∧
      (e = true → Nonempty (Core.Family α C η T (fun x => pull (A x)))) := by
  unfold Gsqg.ExistsThrough at h
  choose θ u hs using h
  obtain ⟨v,Φ,Ψ,hΦ,hΨ,hdyn,hodd⟩ :=
    moving_family (f := A) (p := P) (g := G) (j := J) ha hu hN hd (velocity_inc ha hu) hf he
      (fun x => ⟨m,l,n,k,a x⟩) h0 hs
  let V := fun x => outside α (A x) (P x) (G x) (J x) (Ψ x)
  have b := fun x => bootstrap ha hu w.toWindow (a x) (hdyn x)
  obtain ⟨hv,hm⟩ := joint_outside ha hu w hc hp hg hj hΨ a hdyn b
  have hbg := fun x => (a x).background ha hu w (hdyn x) (b x) hC hA hB
  constructor
  · exact ⟨⟨v,V,Φ,Ψ,fun x => (hdyn x).flow,fun x => (hdyn x).fixed,hbg,
      fun x => (a x).relative_law ha hu w.toWindow (hdyn x) (b x),hv,hΦ,hΨ,hm⟩⟩
  · intro h'
    have hq := hodd h'
    exact ⟨⟨v,V,Φ,Ψ,hq,fun x => even_background (hbg x)
      ((a x).odd ha hu w.toWindow (hdyn x) (b x) (hq x) (hpar x h')),
      fun x => (a x).law ha hu w.toWindow (hdyn x) (b x) (hq x) (hpar x h'),
      hv,hΦ,hΨ,hm⟩⟩

/-- The obstruction is instantiated by either of the two planar theorems.
Their distinct parity requirements are retained at the family level. -/
structure Site (e : Bool) (α : ℝ) where
  C : ℝ
  B : ℝ
  T : ℝ
  η : ℝ
  R : ℝ
  κ : ℝ
  D : ℝ
  large : 1 ≤ C
  space : SpaceBound α C
  temporal : TimeBound α B
  time : 0 < T
  control : Control α R κ D T η B
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [firstCountable : FirstCountableTopology X]
  A : X → Data
  continuous : Continuous A
  parity : ∀ x, Parity e (A x)
  bound : ∀ x y, ‖A x y‖ ≤ 2
  support : ∀ x y, A x y ≠ 0 → ‖y‖ ≤ R/8
  impossible : ¬ (Nonempty (Core.General.Family α C η T (fun x => pull (A x))) ∧
    (e = true → Nonempty (Core.Family α C η T (fun x => pull (A x)))))

attribute [instance] Site.topology Site.compact Site.firstCountable

theorem even_site (ha : 0 < α) (hu : α < 1) : Nonempty (Site true α) := by
  obtain ⟨C,hC,hA⟩ := space_bound ha hu
  obtain ⟨B,_,hB⟩ := time_bound ha hu
  obtain ⟨q⟩ := Core.even α ha hu C hC
  obtain ⟨R,κ,D,_,_,hr,w⟩ := controls (T := q.T) ha q.small.1 q.R B
  refine ⟨⟨C,B,q.T,q.η,R,κ,D,hC,hA,hB,q.positive,w,q.X,q.f,q.continuous,
    fun x _ => (q.peak x).even,?_,?_,fun h => q.impossible (h.2 rfl)⟩⟩
  · intro x y
    rw [Real.norm_of_nonneg ((q.peak x).nonneg y)]
    rcases eq_or_ne y 0 with rfl | hn
    · exact (q.center x).2
    exact ((q.peak x).strict y hn).le.trans (q.center x).2
  · intro x y hy
    have h : ‖y‖ < 3*q.R := lt_of_not_ge fun he => hy (q.support x y he)
    linarith

theorem moving_site (core : Core.General.Statement) (ha : 0 < α) (hu : α < 1) : Nonempty (Site false α) := by
  obtain ⟨C,hC,hA⟩ := space_bound ha hu
  obtain ⟨B,_,hB⟩ := time_bound ha hu
  obtain ⟨q⟩ := core α ha hu C hC
  obtain ⟨R,κ,D,_,_,hr,w⟩ := controls (T := q.T) ha q.small.1 q.R B
  refine ⟨⟨C,B,q.T,q.η,R,κ,D,hC,hA,hB,q.positive,w,q.X,q.f,q.continuous,
    (fun _ h => by cases h),?_,?_,fun h => q.impossible h.1⟩⟩
  · intro x y
    rw [Real.norm_of_nonneg ((q.peak x).nonneg y)]
    rcases eq_or_ne y 0 with rfl | hn
    · exact (q.center x).2
    exact ((q.peak x).strict y hn).le.trans (q.center x).2
  · intro x y hy
    have h : ‖y‖ < 3*q.R := lt_of_not_ge fun he => hy (q.support x y he)
    linarith

end Gsqg.Plane.Torus
