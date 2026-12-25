module

public import Gsqg.GraphSymmetry

@[expose] public section

/-!
# The real energy subspace on arbitrary weighted graph classes

This is the graph interpretation of the symmetry following ev:sel.
The representative need only agree almost everywhere with the inverse
energy coordinates. The two branch formulas, including their signs,
give the action of reflection before imposing the fixed-point equation.
-/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Gsqg.EnergySymmetry

open Weighted (Front Pair W μ ν weighted energy)
open GraphSymmetry (RealForm reflect)
open GraphContinuity (Coeff)
open GraphEndpoint (Selected freeze Data Tests)

section Equivalence
variable (F : Front)

/-- Negation preserves the null sets of the weighted two-band measure. -/
theorem ae_neg {p : ℝ → Prop} :
    (∀ᵐ y ∂weighted F, p (-y)) ↔ ∀ᵐ y ∂weighted F, p y := by
  rw [Weighted.ae_weighted,Weighted.ae_split,Weighted.ae_weighted,Weighted.ae_split]
  simp only [neg_neg,and_comm]

theorem injective : Function.Injective (energy F) := by
  intro X Y h
  have hh := Weighted.energy_norm_sq F (X - Y)
  rw [map_sub,h,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

/-- Reflection of the pair switches the two graph branches and
conjugates their values with a minus sign. -/
theorem energy_reflect (X : Pair F) :
    ∀ᵐ y ∂weighted F, energy F (reflect F X) (-y) = -conj (energy F X y) := by
  have hr := Weighted.energy_formula F (reflect F X)
  have hx := Weighted.energy_formula F X
  have hc : ∀ᵐ y ∂μ F, (reflect F X).fst y = conj (X.fst y) ∧
      (reflect F X).snd y = -conj (X.snd y) := by
    filter_upwards [WeightedBlock.star_ae F X.fst,WeightedBlock.star_ae F X.snd,
      Lp.coeFn_neg (star X.snd)] with y hf hs hn
    rw [GraphSymmetry.reflect_fst,GraphSymmetry.reflect_snd,hf,hn,Pi.neg_apply,hs]
    exact ⟨rfl,rfl⟩
  rw [Weighted.ae_weighted,Weighted.ae_split]
  constructor
  · filter_upwards [hr.2,hx.1,hc] with y he he' h
    rw [he,he',h.1,h.2,map_div₀,map_add,Complex.conj_ofReal]
    ring
  · filter_upwards [hr.1,hx.2,hc] with y he he' h
    rw [neg_neg,he,he',h.1,h.2,map_div₀,map_sub,Complex.conj_ofReal]
    ring

/-- Exact assertion after Definition 4.3 for the original, unscaled
graph. No derivatives, traces or continuity assumptions occur. -/
theorem energy_iff (X : Pair F) :
    RealForm F X ↔ ∀ᵐ y ∂weighted F, energy F X (-y) = -conj (energy F X y) := by
  rw [← GraphSymmetry.fixed_iff]
  constructor
  · intro h
    simpa only [h] using energy_reflect F X
  intro h
  apply injective F
  apply Lp.ext
  apply (ae_neg F (p := fun y => energy F (reflect F X) y = energy F X y)).mp
  filter_upwards [energy_reflect F X,h] with y he hx
  exact he.trans hx.symm

/-- The symmetry holds for every representative of the class. -/
theorem representative_iff (X : Pair F) {f : ℝ → ℂ}
    (hf : f =ᵐ[weighted F] energy F X) :
    RealForm F X ↔ ∀ᵐ y ∂weighted F, f (-y) = -conj (f y) := by
  have hn := (ae_neg F (p := fun y => f y = energy F X y)).mpr hf
  rw [energy_iff]
  constructor
  · intro h
    filter_upwards [hf,hn,h] with y hi hj hk
    rw [hj,hi,hk]
  intro h
  filter_upwards [hf,hn,h] with y hi hj hk
  rw [← hj,← hi,hk]

theorem volume_iff (X : Pair F) {f : ℝ → ℂ} (hf : f =ᵐ[ν F] energy F X) :
    RealForm F X ↔ ∀ᵐ y ∂ν F, f (-y) = -conj (f y) :=
  (representative_iff F X ((Weighted.ae_weighted F).mpr hf)).trans (Weighted.ae_weighted F)

/-- In the other direction every weighted L² graph class has one
energy pair, and the very same pair obeys the real-subspace criterion. -/
theorem inverse (f : W F) :
    ∃! X : Pair F, energy F X = f ∧
      (RealForm F X ↔ ∀ᵐ y ∂weighted F, f (-y) = -conj (f y)) := by
  obtain ⟨X,hX⟩ := Weighted.energy_onto F f
  refine ⟨X,⟨hX,representative_iff F X (by rw [hX])⟩,fun Y h => ?_⟩
  exact injective F (h.1.trans hX.symm)

end Equivalence

section Evolution
variable {F : Front} {α δ M a b s Q k l : ℝ} {d : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b} {D : Exceptional.Parameters}
    {g X : ℝ → Pair F} {y : Pair F}

/-- On all branches of ev:sel, a forcing satisfying the graph reflection
law almost everywhere in time gives that law at *every* solution time.
The exceptional set in the vertical variable may depend on time. -/
theorem selected (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l)
    (hy : Data F (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) l y (D.branch k))
    (hg : IntervalIntegrable g volume a b)
    (hr : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ᵐ r ∂weighted F, energy F (g t) (-r) = -conj (energy F (g t) r))
    (hX : Selected F ha h1 c s y (D.branch k) g X) :
    ∀ t ∈ Icc a b, ∀ᵐ r ∂weighted F,
      energy F (X t) (-r) = -conj (energy F (X t) r) := by
  have hu := GraphSymmetry.selected_real h hs (GraphSymmetry.data_fixed hs ht hy) hg
    (hr.mono fun t ht => (energy_iff F (g t)).mpr ht) hX
  exact fun t ht => (energy_iff F (X t)).mp (hu t ht)

end Evolution

end Gsqg.EnergySymmetry
