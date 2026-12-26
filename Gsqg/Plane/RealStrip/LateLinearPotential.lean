module

public import Gsqg.LateLinearPotential

@[expose] public section

/-!
# Reality of the linear potential

The same conjugate pairing applies to graph and flux paths. The moving
scale, frozen frequency ratio and all wave masks remain unchanged.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateLinearPotential

open Weighted (Front both)
open LateSpace (Params J)
open LateSymbolLimit (Space Scale)
open Gsqg.LateLinearPotential (linear field)
open GraphNegative (jet)
open VerticalJet (coordCLM)
open SourceCutoff (discrepancy full)
open Mixed (mixed)
open StarProduct (synth)

set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 5500

variable {p : Params} {F : Front} {I : Set ℝ} [CompactSpace I]
  {α d lo f : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
  (hlo : 0 < lo) (hf : lo ≤ f)

/-- A single full-measure set for the two conjugate frequency paths. -/
def Paired (X : Space I (J F)) : Prop :=
  ∀ᵐ k ∂mixed, ∀ s : I, jet (both F) 1 (X (-k) s) = X k s

variable {X Y : Space I (J F)}

theorem Paired.add (hx : Paired X) (hy : Paired Y) : Paired (X+Y) := by
  filter_upwards [hx,hy,Lp.coeFn_add X Y,LateSpace.ae_neg (Lp.coeFn_add X Y)]
    with k hu hv h h'
  intro s
  rw [h,h']
  simp only [Pi.add_apply,add_apply,map_add,hu s,hv s]

theorem Paired.sub (hx : Paired X) (hy : Paired Y) : Paired (X-Y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub X Y,LateSpace.ae_neg (Lp.coeFn_sub X Y)]
    with k hu hv h h'
  intro s
  rw [h,h']
  simp only [Pi.sub_apply,sub_apply,map_sub,hu s,hv s]

theorem transform (a : Scale I lo) (h : Paired X)
    (A : LateSymbolLimit.Symbol lo (J F) (J F)) (hA : A.mask = LateSymbolLimit.wave)
    (hh : ∀ t k u, jet (both F) 1 (A.op t (-k) u) = A.op t k (jet (both F) 1 u)) : Paired (A.act a X) := by
  filter_upwards [h,A.act_ae a X,LateSpace.ae_neg (A.act_ae a X)] with k hv hx hy
  intro s
  rw [hx,hy]
  have hs : -k ∈ A.mask ↔ k ∈ A.mask := by
    rw [hA]; simp only [LateSymbolLimit.wave,mem_ofPred_eq,abs_neg]
  by_cases hk : k ∈ A.mask
  · rw [A.path_eq a hk,A.path_eq a (hs.mpr hk)]
    rw [hh,hv s]
  rw [A.path_out a hk,A.path_out a (mt hs.mp hk)]
  simp

theorem paired (a : Scale I lo) (hx : Paired X) (hy : Paired Y) :
    Paired (linear ha h1 hd hlo hf a X Y) := by
  refine Paired.sub (Paired.add (transform a hx _ rfl ?_) (transform a hy _ rfl ?_))
    (transform a hy _ rfl ?_)
  · intro t k u
    change jet (both F) 1 (discrepancy ha h1 hd F (t * -k) u) = _
    rw [mul_neg]
    exact (SourceLinearReflection.discrepancy ha h1 hd F (t*k) u).1
  · intro t k u
    change jet (both F) 1 (SlowSymbol.symbol ha h1 hd F 1 (t * -k) u) = _
    rw [mul_neg]
    exact (SourceLinearReflection.finite ha h1 hd F (t*k) u).1
  intro t k u
  change jet (both F) 1 ((f/t) • full ha h1 F (f * -k) u) =
    (f/t) • full ha h1 F (f*k) (jet (both F) 1 u)
  rw [mul_neg,map_smul,(SourceLinearReflection.full ha h1 F (f*k) u).1]

theorem synthesized {b : ℝ → J F} (hb : Integrable b mixed)
    (he : ∀ᵐ k ∂mixed, jet (both F) 1 (b (-k)) = b k)
    (x : ℝ) (y : both F) :
    conj (coordCLM _ _ 0 y (synth mixed b x)) = coordCLM _ _ 0 y (synth mixed b x) := by
  have hr : jet (both F) 1 (synth mixed b x) = synth mixed b x := by
    rw [← Gsqg.LateSourceSymmetry.synth_jet hb]
    apply integral_congr_ae
    filter_upwards [he] with k hk
    rw [hk]
  have hr' := WaveSymmetry.jet_apply F 1 (synth mixed b x) y.val
  rw [hr,WaveKernel.value,Compactness.rep_of_mem _ y.property] at hr'
  exact hr'.symm

open LateExteriorBounds (sample_integrable)
variable (p : Params)

theorem field_symmetry {V : Space p.I (J F)} (hv : Paired V)
    (t : Icc p.a 0) (x : ℝ) (y : both F) :
    conj (field p V t x y) = field p V t x y :=
  synthesized (sample_integrable V t)
    (hv.mono fun _ h => h (p.clamp t)) x y

theorem linear_symmetry (a : Scale p.I lo) {U V : Space p.I (J F)}
    (hu : Paired U) (hv : Paired V) (t : Icc p.a 0) (x : ℝ) (y : both F) :
    let W := field p (linear ha h1 hd hlo hf a U V)
    conj (W t x y) = W t x y :=
  field_symmetry p (paired ha h1 hd hlo hf a hu hv) t x y

end Gsqg.Plane.RealStrip.LateLinearPotential
