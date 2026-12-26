module

public import Gsqg.GeneralOutputs
public import Gsqg.Plane.RealStrip.MovedInitial
public import Gsqg.Plane.RealStrip.Readout
public import Gsqg.Plane.RealStrip.ComparisonResidual

@[expose] public section

/-!
# Physical observations and translation of the real outputs

Use the compact-open topology for the scalar. Joint dependence on
the offset in the translated pair uses the uniform topology on the
matrix path and on every spatial derivative of the mollification.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.Plane.RealStrip.GeneralOutputs

open MovingFrame (Mat)
open EarlyHigher (Time)
open Gsqg.GeneralOutputs (S5)
open Gsqg.ComparisonResidual (slab)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)

section ProfileTopology
variable {X : Type*} [TopologicalSpace X] {T : ℝ} {W : X → Path}
    (h : Continuous fun p : X × Time T × Point => W p.1 p.2.1 p.2.2)
include h

/-- In particular, the observation point need not be the origin. -/
theorem fixed_point (z : Point) :
    Continuous (fun p : X × Time T => W p.1 p.2 z) :=
  h.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- Bundle each physical scalar in the compact-open topology. -/
def profilePath : C(X, C(Time T × Point,ℝ)) :=
  (⟨_,h⟩ : C(X × Time T × Point,ℝ)).curry

theorem profilePath_apply (x : X) (p : Time T × Point) :
    profilePath h x p = W x p.1 p.2 := rfl

/-- Local uniform convergence holds on the whole closed time interval
for any convergent family of inputs. -/
theorem profile_locally_uniform {ι : Type*} {l : Filter ι} {u : ι → X} {x : X}
    (hu : Tendsto u l (𝓝 x)) :
    TendstoLocallyUniformly (fun i (p : Time T × Point) => W (u i) p.1 p.2)
      (fun p : Time T × Point => W x p.1 p.2) l :=
  ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    (((profilePath h).continuous.tendsto x).comp hu)

end ProfileTopology

section Translation

open Gsqg.Plane.RealStrip.StripMollify (S3 Slice moved_jets moved_value)
open Compactness (rep rep_of_mem)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 850000 in
/-- The initial shift is measured in strip coordinates. The physical
translation is the width times that shift. The original mollification
formula supplies the spare support and plateau margins used by S3.moved. -/
theorem moved {s : GeneralInputs.Params} {m : ℕ} {C : ℕ → ℝ} {D : ℝ}
    {W : Datum s → Path} {q₀ : Datum s → Field} {A : Datum s → ℝ → Mat}
    (hs : GeneralInputs.Valid s) (he : StripTimes.epsilon s.l ≤ 1/100)
    (h₅ : S5 s.R s.w s.T q₀ A)
    (h₃ : ∀ x, S3 s.R s.w s.M m C (W x 0) (q₀ x))
    (hq : ∀ x, q₀ x = Gsqg.StripMollify.initial s.R (Real.exp (-4*s.M)) s.w (W x 0))
    (hw : ∀ x, ContDiffOn ℝ 1 (W x).uncurry (slab s.I))
    (hp : ∀ x, Profile s.I s.Q (W x)) (h : Readout s D W) :
    (∀ x (a : Offset s.T s.l),
      S3 s.R s.w s.M m C (fun z => W x 0 (z + rep a.val 0))
        (fun z => q₀ x (z + s.w • rep a.val 0))) ∧
    S5 s.R s.w s.T
      (fun p : Datum s × Offset s.T s.l => fun z => q₀ p.1 (z + s.w • rep p.2.val 0))
      (fun p => sampleMatrix s.α s.d (W p.1) p.2) := by
  have ht : (0:ℝ) ∈ s.I := left_mem_Icc.mpr hs.time.le
  have hR : 1 ≤ s.R :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (mul_nonneg (div_nonneg hs.alpha.le (by norm_num)) (Real.sqrt_nonneg _)))
      (one_le_pow₀ (StripTimes.q_ge_one s.l))
  have hb : Continuous (fun p : Datum s × Offset s.T s.l => rep p.2.val 0) := by
    simp only [rep_of_mem _ ht]
    exact continuous_snd.subtypeVal.eval_const _
  have hq' (p : Datum s × Offset s.T s.l) := h₅.smooth p.1
  have hc (p : Datum s × Offset s.T s.l) := (h₃ p.1).compact
  have hj (k : ℕ) : Continuous (fun p : Datum s × Offset s.T s.l =>
      UniformFun.ofFun (iteratedFDeriv ℝ k (q₀ p.1))) :=
    (h₅.jets k).comp continuous_fst
  have h₃' (x : Datum s) (a : Offset s.T s.l) :
      S3 s.R s.w s.M m C (fun z => W x 0 (z + rep a.val 0))
        (fun z => q₀ x (z + s.w • rep a.val 0)) := by
    have ha : ‖rep a.val 0‖ ≤ 1/100 := by
      rw [rep_of_mem _ ht]
      exact (a.property.1 _).trans he
    have hslice : Slice (W x 0) := by
      refine ⟨(hw x).comp_contDiff (f := fun z : Point => ((0:ℝ),z))
        (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩),
        (hp x).range _ ht,?_,?_⟩
      · exact fun z hz => (hp x).plateau _ ht z (by linarith)
      · exact fun z hz => (hp x).support _ ht z (by linarith)
    have hinit := h₃ x
    rw [hq x] at hinit ⊢
    exact hinit.moved hR hs.hw (StripTimes.q_ge_one s.l) hs.hM hslice ((hp x).gradient _ ht) ha
  let F : C((Datum s × Offset s.T s.l) × s.I, Mat) := ⟨_,h.matrix⟩
  refine ⟨h₃',fun p => (h₃' p.1 p.2).smooth,fun p => (h₃' p.1 p.2).common_support,
    fun p => continuousOn_iff_continuous_domRestrict.mpr (F.curry p).continuous,
    moved_value hq' hc hj hb s.w,moved_jets hq' hc hj hb s.w,?_⟩
  exact (ContinuousMap.continuous_iff_continuous_uniformFun F.curry).mp F.curry.continuous

end Translation

end Gsqg.Plane.RealStrip.GeneralOutputs
