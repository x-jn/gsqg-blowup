module

public import Gsqg.Plane.Amplitude
public import Gsqg.Plane.Local.Neighborhood
public import Gsqg.Plane.Local.FlowContinuity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Joint continuity of every spatial flow derivative

Near a fixed image point, two compactly supported coordinate functions
recover the flow itself. Passive scalar dependence therefore recovers
the derivatives of the inverse flow, without estimating its variational
system order by order. Reversing the equation on a variable interval
and rescaling to unit time gives the same conclusion for the forward flow.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α S : ℝ} {X : Type*} [TopologicalSpace X]

namespace FlowDerivatives

/-- Joint evaluation of Schwartz derivatives in product coordinates. -/
theorem continuous_tensor (m : ℕ) :
    Continuous (fun z : SchwartzMap Point ℝ × Point =>
      iteratedFDeriv ℝ m (z.1 : Field) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hr : Continuous (fun q : SchwartzMap Point ℝ × Point =>
      iteratedFDeriv ℝ m (z.1 : Field) q.2) :=
    ((z.1.smooth m).continuous_iteratedFDeriv le_rfl).comp continuous_snd
  apply (hr.tendsto z).congr_dist
  let d := fun q : SchwartzMap Point ℝ × Point => SchwartzMap.seminorm ℝ 0 m (z.1 - q.1)
  have hd : Continuous d :=
    (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 m).comp (continuous_const.sub continuous_fst)
  have hz : d z = 0 := by simp [d]
  have hd' : Tendsto d (𝓝 z) (𝓝 0) := by simpa only [hz] using hd.tendsto z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
    (fun _ => dist_nonneg) ?_
  intro q
  dsimp only
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (z.1.smooth m).contDiffAt
    (q.1.smooth m).contDiffAt]
  exact (z.1 - q.1).norm_iteratedFDeriv_le_seminorm ℝ m q.2

private theorem coordinate_cutoff (x : Point) :
    ∃ g h : Data, ∀ᶠ y in 𝓝 x, (pull g y, pull h y) = y := by
  let b : ContDiffBump (L x) := ⟨1,2,by norm_num,by norm_num⟩
  let g := fun z : E => b z * (L.symm z).1
  let h := fun z : E => b z * (L.symm z).2
  have hgc : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hhc : HasCompactSupport h := b.hasCompactSupport.mul_right
  have hgs : ContDiff ℝ ∞ g := b.contDiff.mul (contDiff_fst.comp L.symm.contDiff)
  have hhs : ContDiff ℝ ∞ h := b.contDiff.mul (contDiff_snd.comp L.symm.contDiff)
  refine ⟨hgc.toSchwartzMap hgs,hhc.toSchwartzMap hhs,?_⟩
  filter_upwards [(L.continuous.tendsto x).eventually b.eventuallyEq_one] with y hy
  change (g (L y), h (L y)) = y
  change b (L y) = 1 at hy
  simp only [g,h,hy,one_mul,L.symm_apply_apply]


/-- All pullbacks of compact coordinate tests are available as continuous
families of Schwartz functions. Locally, two such tests suffice. -/
private theorem from_pullbacks {T : X → Point → Point}
    (hc : Continuous T.uncurry)
    (hp : ∀ g : Data, ∃ ψ : X → Data, Continuous ψ ∧ ∀ a, pull (ψ a) = pull g ∘ T a)
    (m : ℕ) :
    Continuous (fun z : X × Point => iteratedFDeriv ℝ m (T z.1) z.2) := by
  let P : Data →L[ℝ] SchwartzMap Point ℝ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L
  have tensor {ψ : X → Data} (hψ : Continuous ψ) :
      Continuous (fun z : X × Point => iteratedFDeriv ℝ m (pull (ψ z.1)) z.2) :=
    (continuous_tensor m).comp (((P.continuous.comp hψ).comp continuous_fst).prodMk continuous_snd)
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨g,h,hgh⟩ := coordinate_cutoff (T z.1 z.2)
  obtain ⟨ψ,hψ,hg⟩ := hp g
  obtain ⟨χ,hχ,hh⟩ := hp h
  have hd := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => Point) ℝ ℝ).continuous.comp
    ((tensor hψ).prodMk (tensor hχ))
  refine (hd.continuousAt (x := z)).congr ?_
  have hlocal := (hc.tendsto z).eventually hgh
  filter_upwards [hlocal.eventually_nhds] with q hq
  have he : (fun y => (pull (ψ q.1) y, pull (χ q.1) y)) =ᶠ[𝓝 q.2] T q.1 := by
    have ht : Tendsto (fun y : Point => (q.1,y)) (𝓝 q.2) (𝓝 q) :=
      (continuous_const.prodMk continuous_id).tendsto q.2
    filter_upwards [ht.eventually hq] with y hy
    rw [hg,hh]
    exact hy
  refine Eq.trans ?_ (he.iteratedFDeriv ℝ m).eq_of_nhds
  rw [iteratedFDeriv_prodMk (smooth_pull _).contDiffAt
    (smooth_pull _).contDiffAt (by simp)]
  rfl

end FlowDerivatives

/-- All spatial Fréchet tensors of the inverse flow in product coordinates. -/
theorem continuous_backward_tensor (ha : 0 < α) (hb : α < 1)
    {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath} (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) (m : ℕ) :
    Continuous (fun z : (X × Icc (0:ℝ) S) × Point =>
      iteratedFDeriv ℝ m ((physical ha hb (h z.1.1)).backward z.1.2.val) z.2) := by
  refine FlowDerivatives.from_pullbacks
    (T := fun a : X × Icc (0:ℝ) S => (physical ha hb (h a.1)).backward a.2.val)
    ((continuous_backward ha hb hf h).comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) ?_ m
  intro g
  obtain ⟨ψ,hc,hp,_⟩ := passive_paths ha hb hf (continuous_const (y := g)) h
  exact ⟨_,continuous_passive ha hb hf continuous_const h hc hp,
    fun a => (physical ha hb (h a.1)).pullback (hp a.1) a.2.property⟩


namespace FlowDerivatives

def flipTime (s r : ℝ) := s * (1-r)

theorem flipTime_mem {s : ℝ} (hs : s ∈ Icc 0 S) :
    MapsTo (flipTime s) (Icc (0:ℝ) 1) (Icc 0 S) := by
  intro r hr
  exact ⟨mul_nonneg hs.1 (sub_nonneg.mpr hr.2),
    (mul_le_of_le_one_right hs.1 (sub_le_self 1 hr.1)).trans hs.2⟩

theorem flipTime_deriv (s r : ℝ) :
    HasDerivWithinAt (flipTime s) (-s) (Icc 0 1) r := by
  unfold flipTime
  exact (((hasDerivAt_id' r).const_sub 1).const_mul s).hasDerivWithinAt.congr_deriv (by ring)

/-- The negative amplitude allows the rescaled equation to run backward
from any time `s` in the closed interval, including `s = 0`. -/
theorem reversed {f : Data} {θ : ScalarPath} {u : VectorPath}
    (h : Solves α f S θ u) (s : Icc (0:ℝ) S) :
    Solves α ((-s.val) • θ s.val) 1
      (fun r => (-s.val) • θ (flipTime s.val r))
      (fun r => (-s.val) • u (flipTime s.val r)) := by
  let g : ℝ × E → ℝ × E := fun z => (flipTime s.val z.1,z.2)
  have hg : ContDiff ℝ ∞ g := by unfold g flipTime; fun_prop
  have hm := flipTime_mem s.property
  have hmap : MapsTo g (Icc 0 1 ×ˢ univ) (Icc 0 S ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1,trivial⟩
  have hc : Continuous (flipTime s.val) := by unfold flipTime; fun_prop
  refine ⟨zero_lt_one,by simp [flipTime],(h.decay.comp hc.continuousOn hm).const_smul (-s.val),
    (h.smooth.comp hg.contDiffOn hmap).const_smul (-s.val),
    (h.velocitySmooth.comp hg.contDiffOn hmap).const_smul (-s.val),
    fun _ hr => Amplitude.law_smul (-s.val) (h.law _ (hm hr)),?_⟩
  intro r hr x
  have hd := ((h.transport _ (hm hr) x).comp r (flipTime_deriv _ _) hm).const_mul (-s.val)
  have he (v : E) :
      fderiv ℝ (((-s.val) • θ (flipTime s.val r) : Data) : E → ℝ) x v =
        -s.val * fderiv ℝ (θ (flipTime s.val r)) x v := by
    change fderiv ℝ ((-s.val) • (θ (flipTime s.val r) : E → ℝ)) x v = _
    rw [fderiv_const_smul_field]
    rfl
  rw [he,Pi.smul_apply,map_smul,smul_eq_mul]
  exact hd.congr_deriv (by ring)


open Gsqg.Transport (Trajectory)

/-- Terminal evaluation of the reversed inverse flow equals the original
forward flow at the chosen time. -/
theorem terminal_identity (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath} (h : Solves α f S θ u)
    (s : Icc (0:ℝ) S) :
    (physical ha hb (reversed h s)).backward 1 = (physical ha hb h).forward s.val := by
  funext x
  let H := physical ha hb h
  let Y := fun r => H.forward (flipTime s.val r) x
  have hY : Trajectory 1
      (pullVelocity (fun r => (-s.val) • u (flipTime s.val r))) Y := by
    intro r hr
    have hm := flipTime_mem s.property
    have hd := (H.forward_trajectory x _ (hm hr)).scomp r (flipTime_deriv _ _) hm
    refine hd.congr_deriv ?_
    change (-s.val) • L.symm (u (flipTime s.val r) (L (Y r))) =
      L.symm ((-s.val) • u (flipTime s.val r) (L (Y r)))
    exact (map_smul _ _ _).symm
  have he := (physical ha hb (reversed h s)).backward_trace hY
    (right_mem_Icc.mpr zero_le_one)
  simpa [Y,flipTime,H,SmoothField.forward_zero] using he

end FlowDerivatives

/-- Forward spatial derivative dependence follows by moving the base
time of the reversed equation together with the parameter. -/
theorem continuous_forward_tensor (ha : 0 < α) (hb : α < 1)
    {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath} (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) (m : ℕ) :
    Continuous (fun z : (X × Icc (0:ℝ) S) × Point =>
      iteratedFDeriv ℝ m ((physical ha hb (h z.1.1)).forward z.1.2.val) z.2) := by
  let Y := X × Icc (0:ℝ) S
  let g := fun y : Y => (-y.2.val) • θ y.1 y.2.val
  have hg : Continuous g :=
    continuous_snd.subtypeVal.neg.smul (continuous_family ha hb hf h).1
  let t : Icc (0:ℝ) 1 := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  let p := fun z : Y × Point => ((z.1,t),z.2)
  have hp : Continuous p := by unfold p; fun_prop
  have hrev := continuous_backward_tensor ha hb hg
    (fun y => FlowDerivatives.reversed (h y.1) y.2) m
  refine (hrev.comp hp).congr fun z => ?_
  exact congrArg (fun F : Point → Point => iteratedFDeriv ℝ m F z.2)
    (FlowDerivatives.terminal_identity ha hb (h z.1.1) z.1.2)


section Families

variable {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath}

/-- Joint continuity of the spatial flow tensors for all real time
arguments, using constant extensions of the flows at both faces. -/
theorem continuous_flow_derivatives (ha : 0 < α) (hb : α < 1) (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) (m : ℕ) :
    Continuous (fun z : X × Z =>
      (iteratedFDeriv ℝ m ((physical ha hb (h z.1)).forward z.2.1) z.2.2,
       iteratedFDeriv ℝ m ((physical ha hb (h z.1)).backward z.2.1) z.2.2)) := by
  rw [continuous_iff_continuousAt]
  intro q
  let p : X × Z → (X × Icc (0:ℝ) S) × Point := fun z =>
    ((z.1,projIcc 0 S (h q.1).positive.le z.2.1),z.2.2)
  have hp : Continuous p := by unfold p; fun_prop
  have hc := ((continuous_forward_tensor ha hb hf h m).prodMk
    (continuous_backward_tensor ha hb hf h m)).comp hp
  refine (hc.congr fun z => ?_).continuousAt
  let v := physical ha hb (h z.1)
  let t := projIcc 0 S (h q.1).positive.le z.2.1
  change (iteratedFDeriv ℝ m (v.forward t) z.2.2, iteratedFDeriv ℝ m (v.backward t) z.2.2) =
    (iteratedFDeriv ℝ m (v.forward z.2.1) z.2.2, iteratedFDeriv ℝ m (v.backward z.2.1) z.2.2)
  have he : v.forward t = v.forward z.2.1 := by funext x; rw [v.forward_eq t.property]; rfl
  have he' : v.backward t = v.backward z.2.1 := by funext x; rw [v.backward_eq t.property]; rfl
  rw [he,he']

/-- The forward and backward variational matrices are jointly continuous. -/
theorem continuous_flow_jacobians (ha : 0 < α) (hb : α < 1) (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun z : X × Z =>
      (fderiv ℝ ((physical ha hb (h z.1)).forward z.2.1) z.2.2,
       fderiv ℝ ((physical ha hb (h z.1)).backward z.2.1) z.2.2)) := by
  have hc := continuous_flow_derivatives ha hb hf h 1
  have hd := (continuousMultilinearCurryFin1 ℝ Point Point).continuous
  refine ((hd.comp hc.fst).prodMk (hd.comp hc.snd)).congr fun z => ?_
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro x <;>
    simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply,
      iteratedFDeriv_one_apply] <;> rfl


private theorem uniform_near {Y V : Type*} [TopologicalSpace Y] [PseudoMetricSpace V]
    {F : X × Y → V} (h : Continuous F) (a : X) {K : Set Y} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ y ∈ K, dist (F (b,y)) (F (a,y)) < ε := by
  let D := fun z : X × Y => dist (F z) (F (a,z.2))
  have hc : Continuous D := h.dist (h.comp (continuous_const.prodMk continuous_snd))
  have hs : ({a} : Set X) ×ˢ K ⊆ D ⁻¹' Iio ε := by
    rintro ⟨b,y⟩ ⟨(rfl : b = a),_⟩
    simpa only [mem_preimage,D,dist_self,mem_Iio] using hε
  obtain ⟨u,v,hu,_,hau,hKv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_Iio.preimage hc) hs
  exact eventually_of_mem (hu.mem_nhds (singleton_subset_iff.mp hau)) fun _ hb _ hy =>
    huv (mk_mem_prod hb (hKv hy))

/-- Convergence on every compact subset in space, uniformly through both
time faces and for derivatives of any prescribed order. -/
theorem uniform_flow_derivatives (ha : 0 < α) (hb : α < 1) (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) (a : X) (m : ℕ)
    {K : Set Point} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).forward t) x -
        iteratedFDeriv ℝ m ((physical ha hb (h a)).forward t) x‖ < ε ∧
      ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).backward t) x -
        iteratedFDeriv ℝ m ((physical ha hb (h a)).backward t) x‖ < ε := by
  filter_upwards [uniform_near (continuous_flow_derivatives ha hb hf h m)
    a ((isCompact_Icc (a := 0) (b := S)).prod hK) hε] with b hd
  intro t ht x hx
  have h' := hd (t,x) ⟨ht,hx⟩
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at h'
  exact max_lt_iff.mp h'

end Families


namespace FlowDerivatives

/-- Conjugation by the fixed coordinate equivalence acts continuously
on the tensor of each order. -/
private def conjugate (m : ℕ) :
    (Point [×m]→L[ℝ] Point) →L[ℝ] (E [×m]→L[ℝ] E) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin m => E) Point E L.toContinuousLinearMap).comp
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin m => L.symm.toContinuousLinearMap))

private theorem conjugate_eq {F : Point → Point} (hF : ContDiff ℝ ∞ F)
    (m : ℕ) (x : E) :
    conjugate m (iteratedFDeriv ℝ m F (L.symm x)) =
      iteratedFDeriv ℝ m (L ∘ F ∘ L.symm) x := by
  rw [L.iteratedFDeriv_comp_left]
  change _ = L.toContinuousLinearMap.compContinuousMultilinearMap
    (iteratedFDeriv ℝ m (F ∘ L.symm.toContinuousLinearMap) x)
  rw [L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hF x (by simp)]
  rfl

end FlowDerivatives

section Euclidean

variable {f : X → Data} {θ : X → ScalarPath} {u : X → VectorPath}

/-- Joint continuity of all physical flow tensors in Euclidean coordinates. -/
theorem continuous_euclidean_flow_derivatives (ha : 0 < α) (hb : α < 1) (hf : Continuous f)
    (h : ∀ a, Solves α (f a) S (θ a) (u a)) (m : ℕ) :
    Continuous (fun z : X × ℝ × E =>
      (iteratedFDeriv ℝ m (L ∘ (physical ha hb (h z.1)).forward z.2.1 ∘ L.symm) z.2.2,
       iteratedFDeriv ℝ m (L ∘ (physical ha hb (h z.1)).backward z.2.1 ∘ L.symm) z.2.2)) := by
  let P : X × ℝ × E → X × Z := fun z => (z.1,z.2.1,L.symm z.2.2)
  have hP : Continuous P := by unfold P; fun_prop
  have hc := (continuous_flow_derivatives ha hb hf h m).comp hP
  have he := (FlowDerivatives.conjugate m).continuous
  refine ((he.comp hc.fst).prodMk (he.comp hc.snd)).congr fun z => ?_
  let H := physical ha hb (h z.1)
  let t := projIcc 0 S H.positive.le z.2.1
  exact Prod.ext (FlowDerivatives.conjugate_eq (H.flow_smooth H.start t) m z.2.2)
    (FlowDerivatives.conjugate_eq (H.flow_smooth t H.start) m z.2.2)

end Euclidean


end Gsqg.Plane.Local
