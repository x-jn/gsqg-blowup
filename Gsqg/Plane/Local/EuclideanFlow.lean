module

public import Gsqg.Plane.Local.Variation
public import Gsqg.Plane.Local.FlowDerivatives
public import Gsqg.Plane.Local.Conservation

/-!
# The physical flow and its inverse on Euclidean space

The two maps preserve Lebesgue area at every time. Their derivatives
of every order vary continuously in the uniform topology on each
fixed compact set and compact time interval.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α S t : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

namespace SmoothField

variable {v : Velocity}

def backwardE (h : SmoothField S v) : VectorPath :=
  fun t x => L (h.backward t (L.symm x))

theorem backwardE_zero (h : SmoothField S v) : h.backwardE 0 = id := by
  funext x
  rw [backwardE, h.backward_zero, id_eq, L.apply_symm_apply, id_eq]

theorem inverseE_left (h : SmoothField S v) (t : ℝ) :
    Function.LeftInverse (h.backwardE t) (h.forwardE t) := by
  intro x
  rw [backwardE, forwardE, L.symm_apply_apply,h.left_inverse t _,L.apply_symm_apply]

theorem inverseE_right (h : SmoothField S v) (t : ℝ) :
    Function.RightInverse (h.backwardE t) (h.forwardE t) := by
  intro x
  rw [backwardE, forwardE, L.symm_apply_apply,h.right_inverse t _,L.apply_symm_apply]

theorem backwardE_smooth (h : SmoothField S v) :
    ContDiffOn ℝ ∞ h.backwardE.uncurry (Icc 0 S ×ˢ univ) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × E => (p.1,L.symm p.2)) :=
    contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)
  exact L.contDiff.comp_contDiffOn (h.backward_smooth.comp hp.contDiffOn
    (fun _ hm => ⟨hm.1,trivial⟩))

theorem forwardE_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (t : ℝ) :
    MeasurePreserving (h.forwardE t) :=
  Exterior.measurePreserving_conj (h.forward_preserving hd t)

theorem backwardE_preserving (h : SmoothField S v) (hd : DivergenceFree S v) (t : ℝ) :
    MeasurePreserving (h.backwardE t) :=
  Exterior.measurePreserving_conj (h.backward_preserving hd t)

theorem backwardE_det (h : SmoothField S v) (hd : DivergenceFree S v)
    (t : ℝ) (z : E) : (fderiv ℝ (h.backwardE t) z).det = 1 := by
  let a := projIcc 0 S h.positive.le t
  have hp : ContDiff ℝ ∞ (h.backward t) := h.flow_smooth a h.start
  have hr := L.hasFDerivAt.comp z
    (((hp.differentiable (by simp) (L.symm z)).hasFDerivAt).comp z L.symm.hasFDerivAt)
  have he : h.backwardE t = L ∘ h.backward t ∘ L.symm := rfl
  rw [he, hr.fderiv]
  exact (LinearMap.det_conj (fderiv ℝ (h.backward t) (L.symm z)).toLinearMap
    L.toLinearEquiv).trans (h.flow_det hd a h.start (L.symm z))

end SmoothField

theorem physical_forwardE (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : E) :
    θ t ((physical ha hb h).forwardE t x) = f x := by
  simpa only [pull, SmoothField.forwardE,L.apply_symm_apply] using
    (physical ha hb h).forward_transport (ofSolves h) ht (L.symm x)

theorem physical_backwardE (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : E) :
    θ t x = f ((physical ha hb h).backwardE t x) := by
  have he := physical_forwardE ha hb h ht ((physical ha hb h).backwardE t x)
  rwa [(physical ha hb h).inverseE_right t x] at he

section Families

variable {X : Type*} [TopologicalSpace X] {F : X → Data}
    {Θ : X → ScalarPath} {U : X → VectorPath}

theorem uniform_euclidean_flow_derivatives (ha : 0 < α) (hb : α < 1) (hf : Continuous F)
    (h : ∀ a, Solves α (F a) S (Θ a) (U a)) (a : X) (m : ℕ)
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).forwardE t) x -
        iteratedFDeriv ℝ m ((physical ha hb (h a)).forwardE t) x‖ < ε ∧
      ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).backwardE t) x -
        iteratedFDeriv ℝ m ((physical ha hb (h a)).backwardE t) x‖ < ε := by
  let H := fun z : X × ℝ × E =>
    (iteratedFDeriv ℝ m ((physical ha hb (h z.1)).forwardE z.2.1) z.2.2,
     iteratedFDeriv ℝ m ((physical ha hb (h z.1)).backwardE z.2.1) z.2.2)
  have hc : Continuous H := continuous_euclidean_flow_derivatives ha hb hf h m
  let D := fun z : X × ℝ × E => dist (H z) (H (a,z.2))
  have hd : Continuous D := hc.dist (hc.comp (continuous_const.prodMk continuous_snd))
  have hs : ({a} : Set X) ×ˢ (Icc 0 S ×ˢ K) ⊆ D ⁻¹' Iio ε := by
    rintro ⟨b,y⟩ ⟨(rfl : b = a),_⟩
    simpa only [mem_preimage,D,dist_self,mem_Iio] using hε
  obtain ⟨w,v,hw,_,haw,hKv,hwv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod hK) (isOpen_Iio.preimage hd) hs
  filter_upwards [hw.mem_nhds (singleton_subset_iff.mp haw)] with b hbw
  intro t ht x hx
  have he : dist (H (b,t,x)) (H (a,t,x)) < ε := hwv (mk_mem_prod hbw (hKv (mk_mem_prod ht hx)))
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at he
  exact max_lt_iff.mp he

end Families

end Gsqg.Plane.Local
