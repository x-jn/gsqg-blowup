module

public import Gsqg.LateSourceSymmetry
public import Gsqg.LateExteriorBounds

@[expose] public section

/-!
# The physical linear wave potential in the late source

The moving fundamental modes carry the difference of the two symbols.
The tail carries the finite symbol at the moving scale minus the frozen
full symbol, including the frequency ratio. We retain the common time
representatives and identify the first residual before projecting.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.LateLinearPotential

open Weighted (Front both)
open LateSpace (Params J)
open LateSymbolLimit (Space Scale waveCut waveFinite waveFrozen)
open LateSourceAggregate (Source Residual)
open LateSourceScale (Realizes Initial)
open LateSourceParts (value)
open LateSourceSymmetry (reflect mirror)
open WaveSymmetry (sigma)
open GraphNegative (jet)
open VerticalJet (coordCLM prodCLM)
open SourceCutoff (discrepancy full)
open SourceCutoffPrice (fundamental)
open Mixed (mixed)
open StarProduct (synth)
open WaveVarying (modes)

set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 5500

variable {p : Params} {F : Front} {I : Set ℝ} [CompactSpace I]
  {α d lo f : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
  (hlo : 0 < lo) (hf : lo ≤ f)

def linear (a : Scale I lo) (X Y : Space I (J F)) : Space I (J F) :=
  (waveCut ha h1 hd F hlo).act a X + (waveFinite ha h1 hd F hlo).act a Y -
    (waveFrozen ha h1 hd F hlo hf).act a Y

def Odd (X : Space I (J F)) : Prop :=
  ∀ᵐ k ∂mixed, ∀ s : I, jet (both F) 1 (X (-k) s) = X k s ∧
    sigma F 1 (X (-k) s) = X k s

def Even (X : Space I (J F)) : Prop :=
  ∀ᵐ k ∂mixed, ∀ s : I, jet (both F) 1 (X (-k) s) = X k s ∧
    sigma F 1 (X (-k) s) = -X k s

variable {X Y : Space I (J F)}

theorem Even.add (hx : Even X) (hy : Even Y) : Even (X+Y) := by
  filter_upwards [hx,hy,Lp.coeFn_add X Y,LateSpace.ae_neg (Lp.coeFn_add X Y)]
    with k hu hv h h'
  intro s
  rw [h,h']
  simp only [Pi.add_apply,add_apply,map_add,(hu s).1,(hu s).2,(hv s).1,(hv s).2,neg_add]
  exact ⟨trivial,trivial⟩

theorem Even.sub (hx : Even X) (hy : Even Y) : Even (X-Y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub X Y,LateSpace.ae_neg (Lp.coeFn_sub X Y)]
    with k hu hv h h'
  intro s
  rw [h,h']
  simp only [Pi.sub_apply,sub_apply,map_sub,(hu s).1,(hu s).2,(hv s).1,(hv s).2]
  exact ⟨trivial,by rw [neg_sub,neg_sub_neg]⟩

theorem transform (a : Scale I lo) (h : Odd X)
    (A : LateSymbolLimit.Symbol lo (J F) (J F)) (hA : A.mask = LateSymbolLimit.wave)
    (hh : ∀ t k u, jet (both F) 1 (A.op t (-k) u) = A.op t k (jet (both F) 1 u) ∧
      sigma F 1 (A.op t (-k) u) = -A.op t k (sigma F 1 u)) : Even (A.act a X) := by
  filter_upwards [h,A.act_ae a X,LateSpace.ae_neg (A.act_ae a X)] with k hv hx hy
  intro s
  rw [hx,hy]
  have hs : -k ∈ A.mask ↔ k ∈ A.mask := by
    rw [hA]; simp only [LateSymbolLimit.wave,mem_ofPred_eq,abs_neg]
  by_cases hk : k ∈ A.mask
  · rw [A.path_eq a hk,A.path_eq a (hs.mpr hk)]
    obtain ⟨hr,he⟩ := hh (a.val s) k (X (-k) s)
    rw [(hv s).1] at hr
    rw [(hv s).2] at he
    exact ⟨hr,he⟩
  rw [A.path_out a hk,A.path_out a (mt hs.mp hk)]
  simp

theorem even (a : Scale I lo) (hx : Odd X) (hy : Odd Y) :
    Even (linear ha h1 hd hlo hf a X Y) := by
  refine Even.sub (Even.add (transform a hx _ rfl ?_) (transform a hy _ rfl ?_))
    (transform a hy _ rfl ?_)
  · intro t k u
    change jet (both F) 1 (discrepancy ha h1 hd F (t * -k) u) = _ ∧
      sigma F 1 (discrepancy ha h1 hd F (t * -k) u) = _
    rw [mul_neg]
    exact SourceLinearReflection.discrepancy ha h1 hd F (t*k) u
  · intro t k u
    change jet (both F) 1 (SlowSymbol.symbol ha h1 hd F 1 (t * -k) u) = _ ∧
      sigma F 1 (SlowSymbol.symbol ha h1 hd F 1 (t * -k) u) = _
    rw [mul_neg]
    exact SourceLinearReflection.finite ha h1 hd F (t*k) u
  intro t k u
  obtain ⟨hr,he⟩ := SourceLinearReflection.full ha h1 F (f*k) u
  change jet (both F) 1 ((f/t) • full ha h1 F (f * -k) u) =
    (f/t) • full ha h1 F (f*k) (jet (both F) 1 u) ∧
    sigma F 1 ((f/t) • full ha h1 F (f * -k) u) =
    -((f/t) • full ha h1 F (f*k) (sigma F 1 u))
  rw [mul_neg,map_smul,hr,LinearMap.map_smul_of_tower,he,smul_neg]
  exact ⟨rfl,rfl⟩

theorem synthesized {b : ℝ → J F} (hb : Integrable b mixed)
    (he : ∀ᵐ k ∂mixed, jet (both F) 1 (b (-k)) = b k ∧ sigma F 1 (b (-k)) = -b k)
    (x : ℝ) (y : both F) :
    conj (coordCLM _ _ 0 y (synth mixed b x)) = coordCLM _ _ 0 y (synth mixed b x) ∧
    coordCLM _ _ 0 (reflect y) (synth mixed b (-x)) = coordCLM _ _ 0 y (synth mixed b x) := by
  have hr : jet (both F) 1 (synth mixed b x) = synth mixed b x := by
    rw [← LateSourceSymmetry.synth_jet hb]
    apply integral_congr_ae
    filter_upwards [he] with k hk
    rw [hk.1]
  have hm : -mirror F (synth mixed b (-x)) = synth mixed b x := by
    rw [← LateSourceSymmetry.synth_mirror hb]
    apply integral_congr_ae
    filter_upwards [he] with k hk
    simp only [Pi.neg_apply,show mirror F (b (-k)) = -b k from hk.2,neg_neg]
  have hr' := WaveSymmetry.jet_apply F 1 (synth mixed b x) y.val
  have hm' := WaveSymmetry.sigma_apply F 1 (synth mixed b (-x)) y.val
  change -sigma F 1 (synth mixed b (-x)) = _ at hm
  have hσ : sigma F 1 (synth mixed b (-x)) = -(synth mixed b x) := by
    rw [← hm,neg_neg]
  rw [hr,WaveKernel.value,Compactness.rep_of_mem _ y.property] at hr'
  rw [hσ,WaveSymmetry.value_neg,neg_inj,WaveKernel.value,WaveKernel.value,
    Compactness.rep_of_mem _ y.property,
    Compactness.rep_of_mem _ ((WaveSymmetry.face F).mpr y.property)] at hm'
  exact ⟨hr'.symm,hm'.symm⟩

open LateExteriorBounds (sample sample_joint sample_integrable)

section Slab
variable (p : Params)

def field (V : Space p.I (J F)) : LateSourceScale.Field F p := fun t x y => value (sample p V) t x y

theorem realizes (V : Space p.I (J F)) : Realizes p (sample p V) (field p V) :=
  ⟨sample_joint V,fun t => sample_integrable V t,fun _ _ _ => rfl⟩

theorem field_symmetry {V : Space p.I (J F)} (hv : Even V)
    (t : Icc p.a 0) (x : ℝ) (y : both F) :
    conj (field p V t x y) = field p V t x y ∧
      field p V t (-x) (reflect y) = field p V t x y :=
  synthesized (sample_integrable V t)
    (hv.mono fun _ h => h (p.clamp t)) x y

theorem linear_symmetry (a : Scale p.I lo) {U V : Space p.I (J F)}
    (hu : Odd U) (hv : Odd V) (t : Icc p.a 0) (x : ℝ) (y : both F) :
    let W := field p (linear ha h1 hd hlo hf a U V)
    conj (W t x y) = W t x y ∧ W t (-x) (reflect y) = W t x y :=
  field_symmetry p (even ha h1 hd hlo hf a hu hv) t x y

theorem field_add (U V : Space p.I (J F)) :
    field p (U+V) = field p U + field p V := by
  funext t x y
  simp only [field,LateExteriorBounds.sample_value,map_add,Pi.add_apply]

theorem field_sub (U V : Space p.I (J F)) :
    field p (U-V) = field p U - field p V := by
  funext t x y
  simp only [field,LateExteriorBounds.sample_value,Pi.sub_apply]
  exact map_sub (LateExteriorLimit.eval x (p.clamp t) y) U V

theorem field_linear (a : Scale p.I lo) (U V : Space p.I (J F)) :
    field p (linear ha h1 hd hlo hf a U V) =
      field p ((waveCut ha h1 hd F hlo).act a U) +
      field p ((waveFinite ha h1 hd F hlo).act a V) -
      field p ((waveFrozen ha h1 hd F hlo hf).act a V) := by
  rw [linear,field_sub,field_add]

end Slab

section First
variable {a : Scale p.I lo} {U : Space p.I (J F)} {lam B b : ℝ → ℝ}
    {z : ℝ → J F}

def Matches (p : Params) (U : Space p.I (J F)) (z : ℝ → J F) : Prop :=
  ∀ t : Icc p.a 0, (fun k => sample p U k t) =ᵐ[mixed] modes z t

def Follows (p : Params) (a : Scale p.I lo) (lam : ℝ → ℝ) : Prop :=
  ∀ t : Icc p.a 0, a.val (p.clamp t) = lam t

theorem Matches.integrable (h : Matches p U z) (t : Icc p.a 0) :
    Integrable (modes z t) mixed :=
  (sample_integrable (p := p) U t).congr (h t)

theorem first_cut (hs : Follows p a lam) (hu : Matches p U z) (t : Icc p.a 0) :
    (fun k => sample p ((waveCut ha h1 hd F hlo).act a U) k t) =ᵐ[mixed]
      fun k => discrepancy ha h1 hd F (lam t*k) (modes z t k) := by
  let A := waveCut ha h1 hd F hlo
  filter_upwards [A.act_ae a U,hu t] with k h h'
  change A.act a U k (p.clamp t) = _
  change U k (p.clamp t) = _ at h'
  rw [h]
  by_cases hk : 1 ≤ |k|
  · rw [A.path_eq a hk,h']
    change discrepancy ha h1 hd F (a.val (p.clamp t)*k) _ = _
    rw [hs t]
  have hp : k ≠ 1 := fun he => hk (by simp [he])
  have hn : k ≠ -1 := fun he => hk (by simp [he])
  rw [A.path_out a hk]
  simp [modes,hp,hn]

def mismatch (p : Params) (B b : ℝ → ℝ) (z : ℝ → J F) : LateSourceScale.Field F p :=
  fun t x y => ((B t - b t : ℝ) : ℂ) * (y : ℂ) *
    coordCLM _ 1 0 y (synth mixed (modes z t) x)

def axis (F : Front) (c : ℝ) : J F →L[ℂ] J F :=
  (c:ℂ) • prodCLM (both F) 1 (GraphFront.axis F 1)

theorem axis_coord (c : ℝ) (v : J F) (y : both F) :
    coordCLM _ 1 0 y (axis F c v) = (c:ℂ) * (y:ℂ) * coordCLM _ 1 0 y v := by
  simp only [axis,smul_apply,map_smul,VerticalJet.coordCLM_apply,VerticalJet.coord_zero_prod,
    mul_apply,GraphFront.axis,GraphExistence.coord_restrictProfile,smul_eq_mul]
  simp [mul_assoc]

theorem first_synthesis (hs : Follows p a lam) (hu : Matches p U z)
    (B b : ℝ → ℝ) (t : Icc p.a 0) :
    Integrable (fun k => fundamental ha h1 hd lam B b z k t) mixed ∧
    ∀ x y, value (fundamental ha h1 hd lam B b z) t x y =
      (field p ((waveCut ha h1 hd F hlo).act a U)+mismatch p B b z) t x y := by
  let H := axis F (B t - b t)
  let g := fun k => sample p ((waveCut ha h1 hd F hlo).act a U) k t
  let u := fun k => fundamental ha h1 hd lam B b z k t
  have hi : Integrable g mixed := sample_integrable (p := p) _ _
  have hj := H.integrable_comp (hu.integrable t)
  have he : u =ᵐ[mixed] g + H ∘ modes z t := by
    filter_upwards [first_cut ha h1 hd hlo hs hu t] with k hk
    change _ = sample p _ k t + _
    rw [hk]
    rfl
  refine ⟨(hi.add hj).congr he.symm,?_⟩
  intro x y
  have h₁ : synth mixed u x = synth mixed g x + H (synth mixed (modes z t) x) := by
    rw [← StarProduct.synth_map H (hu.integrable t)]
    unfold synth
    rw [← integral_add (Push.integrable_phase (S := fun k => k) hi measurable_id x)
      (Push.integrable_phase (S := fun k => k) hj measurable_id x)]
    apply integral_congr_ae
    filter_upwards [he] with k hk
    rw [hk,Pi.add_apply,smul_add]
    rfl
  change coordCLM _ 1 0 y (synth mixed u x) = _
  rw [h₁,map_add]
  exact congrArg (_ + ·) (axis_coord _ _ y)

/-- The linear cutoff price from LateSourceParts.uniform_cutoff
controls the potential after adding the physical shear mismatch. -/
theorem initial (hs : Follows p a lam) (hu : Matches p U z)
    (hl : ContinuousOn lam (Icc p.a 0)) (hp : ∀ t ∈ Icc p.a 0, 0 < lam t)
    (hB : ContinuousOn B (Icc p.a 0)) (hb : ContinuousOn b (Icc p.a 0))
    (hz : ContinuousOn z (Icc p.a 0))
    (hr : Residual p lam (fundamental ha h1 hd lam B b z)) :
    Initial p lam (field p ((waveCut ha h1 hd F hlo).act a U)+mismatch p B b z) := by
  have hi := first_synthesis ha h1 hd hlo hs hu B b
  refine ⟨_,⟨?_,fun t => (hi t).1,fun t x y =>
    congrArg₂ (·-·) ((hi t).2 x y) ((hi t).2 0 y)⟩,hr⟩
  apply LateSourceSymmetry.joint (fun t ht => (hi ⟨t,ht⟩).1.aestronglyMeasurable)
  filter_upwards with k
  by_cases hk : k = 0
  · subst k
    apply (continuousOn_const (c := (0 : J F))).congr
    intro t _
    simp only [fundamental,WaveVarying.modes_zero,SourceCutoff.first,map_zero,smul_zero,add_zero]
  exact SourceCutoff.first_continuous ha h1 hd hl hp hB hb hk
    (SourceCutoff.modes_continuous hz k)

end First

end Gsqg.LateLinearPotential
