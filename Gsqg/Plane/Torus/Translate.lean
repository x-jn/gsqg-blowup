module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Velocity
public import Gsqg.Quotient

/-!
# Local periodic insertion at a prescribed point

Translations of the real periodic lifts preserve the closed solution
intervals. Each Fourier coefficient acquires the same unit phase for
the scalar and the two velocity components at its frequency. We use a
smaller radius in the centered result to control the closed support,
including at points represented on the boundary of a period cell.
-/

@[expose] public section
noncomputable section

open Set
open scoped Real ENNReal ContDiff

namespace Gsqg.Plane.Torus

/-- The comparison with a ball about c is made modulo both periods.
The support here is the closure of the nonzero set in the plane. -/
def CenteredStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → ∀ c : Point,
    (e = true → ∀ z, f (c-z) = f (c+z)) →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      ∃ b : Field, SmoothPeriodic b ∧ (e = true → ∀ z, b (c-z) = b (c+z)) ∧
        (∀ x ∈ tsupport b, ∃ k : Mode, ‖x - c - lattice k‖ < r) ∧
        (∀ k ∈ F, Gsqg.fourier b k = 0) ∧
        Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2 ∧
        0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ

namespace Translation

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem regular (hf : SmoothPeriodic f) (c : Point) :
    SmoothPeriodic (fun x => f (c+x)) := by
  refine ⟨hf.1.comp (contDiff_const.add contDiff_id),?_⟩
  intro x k
  simpa only [← add_assoc] using hf.2 (c+x) k

theorem fourier (hf : SmoothPeriodic f) (c : Point) (k : Mode) :
    Gsqg.fourier (fun x => f (c+x)) k = Gsqg.fourier f k * Synthesis.basis k c := by
  let a := fun p => Gsqg.fourier f p * Synthesis.basis p c
  have ha : Synthesis.Symmetric a := by
    intro p
    simp only [a,map_mul,Synthesis.fourier_symmetric f p,Synthesis.conj_basis]
  have hs : Summable (fun p => ‖a p‖) := by
    simpa only [a,norm_mul,Synthesis.basis_norm,mul_one] using (Synthesis.moments hf).summable
  have eq : (fun x => f (c+x)) = Synthesis.realSeries a := by
    funext x
    refine (congrFun (Synthesis.inversion hf).symm (c+x)).trans ?_
    simp only [Synthesis.realSeries,Synthesis.series,a,Synthesis.basis,Function.comp_apply,
      map_add,Synthesis.character,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  rw [eq]
  exact Synthesis.coefficient ha hs k

theorem energy (hf : SmoothPeriodic f) (c : Point) (s : ℝ) :
    Replica.energy s (fun x => f (c+x)) = Replica.energy s f := by
  funext k
  rw [Replica.energy,Replica.energy,fourier hf,norm_mul,Synthesis.basis_norm,mul_one]

/-- Shift each time slice. This uses differentiability only on the
given slab and makes no mean-zero assumption. -/
theorem solves (h : Gsqg.Solves α f S θ u) (c : Point) :
    Gsqg.Solves α (fun x => f (c+x)) S (fun t x => θ t (c+x)) (fun t x => u t (c+x)) := by
  let F : ℝ × Point → ℝ × Point := fun p => (p.1,c+p.2)
  let I := Icc 0 S ×ˢ (univ : Set Point)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
  have hm : MapsTo F I I := fun _ hp => ⟨hp.1,trivial⟩
  refine ⟨h.positive,?_,h.smooth.comp hF.contDiffOn hm,h.velocitySmooth.comp hF.contDiffOn hm,
    ?_,?_,?_,?_⟩
  · simp only [h.initial]
  · intro t ht x k
    simpa only [← add_assoc] using h.periodic t ht (c+x) k
  · intro t ht x k
    simpa only [← add_assoc] using h.velocityPeriodic t ht (c+x) k
  · intro t ht k
    have hf : SmoothPeriodic (θ t) :=
      ⟨h.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
        (fun _ => ⟨ht,trivial⟩),h.periodic t ht⟩
    have hv : ContDiff ℝ ∞ (u t) :=
      h.velocitySmooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
        (fun _ => ⟨ht,trivial⟩)
    have hx : SmoothPeriodic (fun x => (u t x).1) :=
      ⟨hv.fst,fun x j => congrArg Prod.fst (h.velocityPeriodic t ht x j)⟩
    have hy : SmoothPeriodic (fun x => (u t x).2) :=
      ⟨hv.snd,fun x j => congrArg Prod.snd (h.velocityPeriodic t ht x j)⟩
    have ex := (fourier hx c k).trans (congrArg (· * Synthesis.basis k c) (h.law t ht k).1)
    have ey := (fourier hy c k).trans (congrArg (· * Synthesis.basis k c) (h.law t ht k).2)
    simpa only [fourier hf c k,mul_assoc] using And.intro ex ey
  · intro t ht x
    change HasDerivWithinAt (fun r => θ r (c+x))
      (-(fderiv ℝ (fun y => θ t (c+y)) x (u t (c+x)))) (Icc 0 S) t
    rw [fderiv_comp_add_left]
    exact h.transport t ht (c+x)

theorem through (α : ℝ) (f : Field) (S : ℝ) (c : Point) :
    Gsqg.ExistsThrough α (fun x => f (c+x)) S ↔ Gsqg.ExistsThrough α f S := by
  constructor
  · rintro ⟨θ,u,h⟩
    refine ⟨fun t x => θ t (-c+x),fun t x => u t (-c+x),?_⟩
    simpa only [add_neg_cancel_left] using solves h (-c)
  · rintro ⟨θ,u,h⟩
    exact ⟨_,_,solves h c⟩

theorem lifetime (α : ℝ) (f : Field) (c : Point) :
    Gsqg.lifetime α (fun x => f (c+x)) = Gsqg.lifetime α f := by
  simp_rw [Gsqg.lifetime,through α f _ c]

theorem support {g : Field} {r : ℝ} (hg : Periodic g) (hr : 0 < r)
    (hs : ∀ y ∈ cell, r/2 ≤ ‖y‖ → g y = 0) (c : Point)
    (x : Point) (hx : x ∈ tsupport (fun z => g (-c+z))) :
    ∃ k : Mode, ‖x - c - lattice k‖ < r := by
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos hr)
  change g (-c+z) ≠ 0 at hz
  obtain ⟨y,hy,k,hk⟩ := Gsqg.Quotient.exists_cell (-c+z)
  rw [hk,hg] at hz
  have hsmall : ‖y‖ < r/2 := lt_of_not_ge fun h => hz (hs y hy h)
  have he : x - c - lattice k = x-z+y := by
    calc
      _ = x-z+(-c+z)-lattice k := by abel
      _ = _ := by rw [hk]; abel
  refine ⟨k,?_⟩
  rw [he]
  rw [dist_eq_norm] at hxz
  exact (norm_add_le _ _).trans_lt (by linarith only [hxz,hsmall])

end Translation

/-- Insertion at an arbitrary point, with the optional reflection
condition about that point and all prescribed coefficients retained. -/
theorem centered_of_insertion {e : Bool} (h : Statement e) : CenteredStatement e := by
  intro α ha hu f hf c hs s hreg ε τ r he ht hr F
  let f₀ : Field := fun x => f (c+x)
  have hsym : Symmetry e f₀ := by
    intro he x
    exact hs he x
  obtain ⟨g,hg,hp,hball,hzero,hsm,hb,hlo,hhi⟩ :=
    h α ha hu f₀ (Translation.regular hf c) hsym s hreg ε τ (r/2) he ht (half_pos hr) F
  let b : Field := fun x => g (-c+x)
  have hener : Replica.energy s b = Replica.energy s g := Translation.energy hg (-c) s
  have heq : f + b = fun x => (f₀ + g) (-c+x) := by
    funext x
    simp only [Pi.add_apply,f₀,b,add_neg_cancel_left]
  refine ⟨b,Translation.regular hg (-c),?_,Translation.support hg.2 hr hball c,?_,
    hener.symm ▸ hsm,?_,?_⟩
  · intro he z
    simpa only [b,sub_eq_add_neg,neg_add_cancel_left] using hp he z
  · intro k hk
    rw [Translation.fourier hg (-c) k,hzero k hk,zero_mul]
  · rwa [hener]
  · rw [heq,Translation.lifetime]
    exact ⟨hlo,hhi⟩

end Gsqg.Plane.Torus
