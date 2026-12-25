module

public import Gsqg.LateSymbolLimit
public import Gsqg.LateExteriorLimit

@[expose] public section

/-!
# The quadratic shear and the full linear shear in §5.11 Step 3(b)

The regular linear source already contains (B-B̂)y(ℓ+z).
The remaining terms are -B̂ y ζ₂ and -B̂ (Z²-f_b²)/2, where Z is the
entire graph, before projection. Products are formed with both the
continuous frequency density and the integer atoms. Only the final
output is restricted to nonzero frequencies.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Topology
namespace Gsqg.LateShearLimit

open Weighted (Front both)
open VerticalJet (Jet coordCLM coordCLM_zero_prod)
open Mixed (mixed)
open StarProduct (synth)
open LateExteriorLimit (eval sumAt convolution project project_ae project_zero)
open LateSymbolLimit (axis axisL shear timesL)
open SourceCutoff (J)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000

abbrev Space (I : Set ℝ) [CompactSpace I] (F : Front) :=
  LateSymbolLimit.Space I (J F)

variable {I : Set ℝ} [CompactSpace I] {F : Front}

theorem eval_mul (u v : Space I F) (x : ℝ) (t : I) (y : both F) :
    eval x t y (convolution (I := I) (E := both F) u v) =
      eval x t y u * eval x t y v := by
  change coordCLM (both F) 1 0 y
    (sumAt (I := I) (E := both F) x (LateExteriorLimit.mul u v) t) = _
  rw [LateExteriorLimit.sumAt_mul]
  exact coordCLM_zero_prod (both F) 1 y _ _

theorem eval_axis (u : Space I F) (x : ℝ) (t : I) (y : both F) :
    eval x t y (axisL F u) = (y:ℂ) * eval x t y u := by
  let T := (axis F).compLeftContinuous ℂ I
  have he : synth mixed (axisL F u) x = T (synth mixed u x) := by
    rw [← StarProduct.synth_map T (L1.integrable_coeFn u)]
    unfold synth
    refine integral_congr_ae ?_
    filter_upwards [T.coeFn_compLpL u] with k hk
    change _ • T.compLpL 1 mixed u k = _
    rw [hk]
  change coordCLM (both F) 1 0 y (synth mixed (axisL F u) x t) = _
  rw [he]
  change coordCLM (both F) 1 0 y
    (VerticalJet.prodCLM (both F) 1 (GraphFront.axis F 1) (synth mixed u x t)) = _
  rw [coordCLM_zero_prod]
  congr 1

theorem eval_times (b : C(I,ℝ)) (u : Space I F) (x : ℝ) (t : I) (y : both F) :
    eval x t y (timesL F b u) = (b t : ℂ) * eval x t y u := by
  have he : synth mixed (fun k => timesL F b u k t) x =
      (b t : ℂ) • synth mixed (fun k => u k t) x := by
    unfold synth
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [LateSymbolLimit.timesL_apply F b u] with k hk
    rw [hk t,← Complex.coe_smul,smul_comm]
  have h (v : Space I F) : eval x t y v =
      coordCLM (both F) 1 0 y (synth mixed (fun k => v k t) x) := by
    have hv := StarProduct.synth_map (ContinuousMap.evalCLM ℂ (M := J F) t)
      (L1.integrable_coeFn v) x
    exact congrArg (coordCLM (both F) 1 0 y) hv.symm
  rw [h,he,map_smul,smul_eq_mul,h]

theorem eval_shear (b : C(I,ℝ)) (u : Space I F) (x : ℝ) (t : I) (y : both F) :
    eval x t y (shear F b u) = (b t : ℂ) * ((y:ℂ) * eval x t y u) := by
  rw [shear,eval_times,eval_axis]

/-- zAll = f_b + ℓ + ζ₂ + z. The y ζ₂ term cannot be dropped. -/
def full (b : C(I,ℝ)) (zAll slow tail : Space I F) :=
  timesL F (-b) (axisL F tail + (1/2 : ℂ) •
    (convolution (I := I) (E := both F) zAll zAll -
     convolution (I := I) (E := both F) slow slow))

def physical (b : C(I,ℝ)) (zAll slow tail : Space I F) (x : ℝ) (t : I) (y : both F) :=
  -(b t : ℂ) * (y:ℂ) * eval x t y tail -
    (b t : ℂ)/2 * ((eval x t y zAll)^2 - (eval x t y slow)^2)

theorem eval_full (b : C(I,ℝ)) (zAll slow tail : Space I F) (x : ℝ) (t : I) (y : both F) :
    eval x t y (full b zAll slow tail) = physical b zAll slow tail x t y := by
  unfold full physical
  rw [eval_times,map_add,eval_axis,map_smul,map_sub,smul_eq_mul,eval_mul,eval_mul,neg_apply,
    Complex.ofReal_neg]
  ring

def source (b : C(I,ℝ)) (zAll slow tail : Space I F) :=
  project (full b zAll slow tail)

theorem source_zero (b : C(I,ℝ)) (zAll slow tail : Space I F) :
    source b zAll slow tail 0 = 0 := project_zero _

theorem source_ae (b : C(I,ℝ)) (zAll slow tail : Space I F) :
    source b zAll slow tail =ᵐ[mixed] Mixed.nonzero (full b zAll slow tail) :=
  project_ae _

/-- Inverse transform uniqueness on the mixed space identifies any
integrable construction of the unprojected shear at a fixed time. -/
theorem slice {g : Space I F} {v : ℝ → J F} (hv : Integrable v mixed) (t : I)
    (he : ∀ x (y : both F), eval x t y g = coordCLM (both F) 1 0 y (synth mixed v x)) :
    (fun k => project g k t) =ᵐ[mixed] Mixed.nonzero v := by
  have hi := SourceShear.eval_int (L1.integrable_coeFn g) t
  have h : (fun k => g k t) =ᵐ[mixed] v := by
    apply StarProduct.synth_injective_ae hi hv
    funext x
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [← StarProduct.synth_map _ hi]
    exact ContinuousMap.ext fun y => (LateExteriorLimit.eval_eq x t y g).symm.trans (he x y)
  filter_upwards [project_ae g,h] with k hk hu
  rw [hk]
  by_cases h₀ : k = 0
  · simp [h₀]
  rw [Mixed.nonzero_apply _ h₀,Mixed.nonzero_apply _ h₀,hu]

theorem source_slice (b : C(I,ℝ)) (zAll slow tail : Space I F) (t : I)
    {v : ℝ → J F} (hv : Integrable v mixed)
    (h : ∀ x (y : both F), coordCLM (both F) 1 0 y (synth mixed v x) =
      physical b zAll slow tail x t y) :
    (fun k => source b zAll slow tail k t) =ᵐ[mixed] Mixed.nonzero v :=
  slice hv t (fun x y => (eval_full b zAll slow tail x t y).trans (h x y).symm)

variable {A : Type*} {l : Filter A}

theorem mul_tendsto {u : Space I F} {U : A → Space I F}
    (hu : Tendsto U l (𝓝 u)) :
    Tendsto (fun i => convolution (I := I) (E := both F) (U i) (U i)) l
      (𝓝 (convolution (I := I) (E := both F) u u)) := by
  have hc : Continuous (fun z : Space I F =>
      convolution (I := I) (E := both F) z z) :=
    (convolution (I := I) (E := both F)).continuous.clm_apply continuous_id
  exact (hc.tendsto _).comp hu

theorem times_tendsto {b : C(I,ℝ)} {B : A → C(I,ℝ)}
    {u : Space I F} {U : A → Space I F} (hb : Tendsto B l (𝓝 b)) (hu : Tendsto U l (𝓝 u)) :
    Tendsto (fun i => timesL F (B i) (U i)) l (𝓝 (timesL F b u)) := by
  have hc : Continuous (fun p : C(I,ℝ) × Space I F => timesL F p.1 p.2) :=
    ((timesL (I := I) F).continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hc.tendsto (b,u)).comp (hb.prodMk_nhds hu)
  simp only [Function.comp_def] at h
  exact h

theorem full_tendsto {b : C(I,ℝ)} {B : A → C(I,ℝ)}
    {z slow tail : Space I F} {Z S T : A → Space I F}
    (hb : Tendsto B l (𝓝 b)) (hz : Tendsto Z l (𝓝 z))
    (hs : Tendsto S l (𝓝 slow)) (ht : Tendsto T l (𝓝 tail)) :
    Tendsto (fun i => full (B i) (Z i) (S i) (T i)) l (𝓝 (full b z slow tail)) := by
  have hp := ((axisL (I := I) F).continuous.tendsto tail).comp ht
  have hq := ((mul_tendsto hz).sub (mul_tendsto hs)).const_smul (1/2:ℂ)
  unfold full
  exact times_tendsto hb.neg (hp.add hq)

theorem source_tendsto {b : C(I,ℝ)} {B : A → C(I,ℝ)}
    {z slow tail : Space I F} {Z S T : A → Space I F}
    (hb : Tendsto B l (𝓝 b)) (hz : Tendsto Z l (𝓝 z))
    (hs : Tendsto S l (𝓝 slow)) (ht : Tendsto T l (𝓝 tail)) :
    Tendsto (fun i => source (B i) (Z i) (S i) (T i)) l (𝓝 (source b z slow tail)) :=
  (LateExteriorLimit.project_continuous.tendsto _).comp (full_tendsto hb hz hs ht)

/-- Restore the linear shear already included in LateSymbolLimit. -/
def joined (B b : C(I,ℝ)) (slow ell tail z : Space I F) :=
  shear F (B-b) (ell+z) + full b (slow+ell+tail+z) slow tail

/-- Exactly the pair of y-dependent terms written in (st:N). -/
def joinedValue (B b : C(I,ℝ)) (slow ell tail z : Space I F)
    (x : ℝ) (t : I) (y : both F) :=
  (B t : ℂ) * (y:ℂ) * (eval x t y ell + eval x t y z) -
    (b t : ℂ) / 2 * (((y:ℂ) + eval x t y (slow+ell+tail+z))^2 -
      ((y:ℂ) + eval x t y slow)^2)

theorem eval_joined (B b : C(I,ℝ)) (slow ell tail z : Space I F)
    (x : ℝ) (t : I) (y : both F) :
    eval x t y (joined B b slow ell tail z) = joinedValue B b slow ell tail z x t y := by
  unfold joined joinedValue
  rw [map_add,eval_shear,eval_full,physical]
  simp only [map_add,sub_apply,Complex.ofReal_sub]
  ring

theorem project_add (u v : Space I F) :
    project (u+v) = project u + project v := by
  apply Lp.ext
  filter_upwards [project_ae (u+v),Lp.coeFn_add (project u) (project v),
    Lp.coeFn_add u v,project_ae u,project_ae v] with k hp ha hu hv hw
  rw [hp,ha,Pi.add_apply,hv,hw]
  by_cases h : k = 0
  · simp [h]
  rw [Mixed.nonzero_apply _ h,Mixed.nonzero_apply _ h,Mixed.nonzero_apply _ h,hu]
  rfl

theorem project_eq (u : Space I F) (hu : u 0 = 0) : project u = u := by
  apply Lp.ext
  filter_upwards [project_ae u] with k hk
  rw [hk]
  by_cases h : k = 0
  · simp [h,hu]
  exact Mixed.nonzero_apply _ h

theorem shear_origin (b : C(I,ℝ)) (ell z : Space I F) (he : ell 0 = 0) (hz : z 0 = 0) :
    shear F b (ell+z) 0 = 0 := by
  have hu : (ell + z : Space I F) 0 = 0 := by
    simpa [he,hz] using (Mixed.ae_mixed_iff.mp (Lp.coeFn_add ell z)).2 0
  have h := (Mixed.ae_mixed_iff.mp (LateSymbolLimit.shear_ae F b (ell+z))).2 0
  apply ContinuousMap.ext
  intro t
  simp only [Int.cast_zero] at h
  rw [h t,hu]
  simp

/-- The split used in the limit proof is identical to projecting the
original sum, with projection after multiplication. -/
theorem glue (B b : C(I,ℝ)) (slow ell tail z : Space I F) (he : ell 0 = 0) (hz : z 0 = 0) :
    project (joined B b slow ell tail z) =
      shear F (B-b) (ell+z) + source b (slow+ell+tail+z) slow tail := by
  rw [joined,project_add,project_eq _ (shear_origin _ ell z he hz)]
  rfl

theorem joined_slice (B b : C(I,ℝ)) (slow ell tail z : Space I F)
    (he : ell 0 = 0) (hz : z 0 = 0) (t : I) {v : ℝ → J F} (hv : Integrable v mixed)
    (h : ∀ x (y : both F), coordCLM (both F) 1 0 y (synth mixed v x) =
      joinedValue B b slow ell tail z x t y) :
    (fun k => (shear F (B-b) (ell+z) + source b (slow+ell+tail+z) slow tail) k t)
      =ᵐ[mixed] Mixed.nonzero v := by
  rw [← glue B b slow ell tail z he hz]
  exact slice hv t (fun x y => (eval_joined B b slow ell tail z x t y).trans (h x y).symm)

/-- Constant extensions enter the products at their own joining times. -/
def Extends (θ : C(I,I)) (u : Space I F) : Prop :=
  ∀ᵐ k ∂mixed, ∀ t, u k (θ t) = u k t

theorem Extends.eval_eq {θ : C(I,I)} {u : Space I F} (h : Extends θ u)
    (x : ℝ) (t : I) (y : both F) : eval x (θ t) y u = eval x t y u := by
  rw [LateExteriorLimit.eval_eq,LateExteriorLimit.eval_eq]
  unfold synth
  apply congrArg (fun c : C(both F,ℂ) => c y)
  apply integral_congr_ae
  filter_upwards [h] with k hk
  unfold CompositionFirst.part
  simp only [hk]

theorem extends_project {θ : C(I,I)} {u : Space I F}
    (h : ∀ x t (y : both F), eval x (θ t) y u = eval x t y u) :
    Extends θ (project u) := by
  have hx (t : I) : ∀ᵐ k ∂mixed, project u k (θ t) = project u k t := by
    have hi := SourceShear.eval_int (L1.integrable_coeFn u) t
    have he (x : ℝ) (y : both F) :
        eval x (θ t) y u = coordCLM (both F) 1 0 y (synth mixed (fun k => u k t) x) := by
      rw [h,LateExteriorLimit.eval_eq]
      unfold CompositionFirst.part
      rw [StarProduct.synth_map _ hi]
      rfl
    have g := slice hi (θ t) he
    filter_upwards [g,project_ae u] with k hk hk'
    rw [hk,hk']
    by_cases h₀ : k = 0
    · simp [h₀]
    rw [Mixed.nonzero_apply _ h₀,Mixed.nonzero_apply _ h₀]
  cases isEmpty_or_nonempty I with
  | inl hI => exact ae_of_all _ fun _ t => isEmptyElim t
  | inr hI =>
    filter_upwards [ae_all_iff.mpr (fun n => hx (TopologicalSpace.denseSeq I n))] with k hk
    exact congrFun ((TopologicalSpace.denseRange_denseSeq I).equalizer
      ((project u k).continuous.comp θ.continuous) (project u k).continuous (funext hk))

theorem extends_source {θ : C(I,I)} {b : C(I,ℝ)} {zAll slow tail : Space I F}
    (hb : ∀ t, b (θ t) = b t)
    (hz : Extends θ zAll) (hs : Extends θ slow) (ht : Extends θ tail) :
    Extends θ (source b zAll slow tail) := by
  apply extends_project
  intro x t y
  rw [eval_full,eval_full]
  unfold physical
  rw [hb,hz.eval_eq,hs.eval_eq,ht.eval_eq]

theorem extends_joined {θ : C(I,I)} {B b : C(I,ℝ)} {slow ell tail z : Space I F}
    (hB : ∀ t, B (θ t) = B t) (hb : ∀ t, b (θ t) = b t)
    (hs : Extends θ slow) (he : Extends θ ell) (ht : Extends θ tail) (hz : Extends θ z) :
    Extends θ (project (joined B b slow ell tail z)) := by
  apply extends_project
  intro x t y
  rw [eval_joined,eval_joined]
  simp only [joinedValue,map_add,hB,hb,hs.eval_eq,he.eval_eq,ht.eval_eq,hz.eval_eq]

end Gsqg.LateShearLimit
