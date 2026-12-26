module

public import Gsqg.LateSelection

@[expose] public section

/-!
# The real correction space for the ordinary strip

The ambient space, all three terms of the physical norm and the two endpoint
conditions are the ones in LateSpace and LateSelection. Reality pairs the two
frequency signs. No reflection in the vertical label is required. The old
space embeds isometrically, with image characterized by the extra symmetry.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal NNReal Topology

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open VerticalJet (Jet)
open Mixed (mixed)
open StripLinearLow (fv)
open StripLinearSplit (fi val)
open StripLinearNorm (output slots)
open LateSpace (Params J Ambient ae_neg coeff coeff_zero coeff_add coeff_smul coeff_meas
  encode decode encode_cont decode_cont encode_decode decode_encode decode_norm
  en en_norm proj density density_encode bot)
open LateSpace.Ambient (toModel toModel_inj toModel_sub)
open LateSelection (Problem Source)
open LateContraction (Model)

set_option maxRecDepth 6000
set_option maxHeartbeats 500000

variable {F : Front} {p : Params}

/-- Same exceptional set for every time, including both ends of the slab. -/
structure Valid (k : ℝ) (x y : LateSpace.Path F p) : Prop where
  zero : k = 0 → ∀ t, x t = 0
  real : ∀ t, GraphNegative.jet (both F) 1 (y t) = x t
  ext : ∀ t, x (p.join t) = x t

namespace Valid
variable {k : ℝ} {x y u v : LateSpace.Path F p}

theorem zero_pair (k : ℝ) : Valid k (0 : LateSpace.Path F p) 0 := by
  constructor <;> intros <;> simp

theorem add (h : Valid k x y) (g : Valid k u v) : Valid k (x+u) (y+v) := by
  constructor
  · intro hk t; simp [h.zero hk,g.zero hk]
  · intro t; simp [h.real,g.real]
  · intro t; simp [h.ext,g.ext]

theorem smul (h : Valid k x y) (c : ℝ) : Valid k (c • x) (c • y) := by
  constructor
  · intro hk t; simp [h.zero hk]
  · intro t; simp [h.real]
  · intro t; simp [h.ext]

theorem limit {X Y : ℕ → LateSpace.Path F p} (h : ∀ n, Valid k (X n) (Y n))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) : Valid k x y := by
  have hx' (t : p.I) := ((continuous_eval_const t).tendsto x).comp hx
  have hy' (t : p.I) := ((continuous_eval_const t).tendsto y).comp hy
  constructor
  · intro hk t
    exact tendsto_nhds_unique_of_eventuallyEq (hx' t) tendsto_const_nhds
      (Eventually.of_forall fun n => (h n).zero hk t)
  · intro t
    exact tendsto_nhds_unique_of_eventuallyEq
      (((GraphNegative.jet (both F) 1).continuous.tendsto _).comp (hy' t)) (hx' t)
      (Eventually.of_forall fun n => (h n).real t)
  · intro t
    exact tendsto_nhds_unique_of_eventuallyEq (hx' (p.join t)) (hx' t)
      (Eventually.of_forall fun n => (h n).ext t)

end Valid

def subspace (F : Front) (p : Params) : Submodule ℝ (Ambient F p) where
  carrier := {u | ∀ᵐ k ∂mixed, Valid k (coeff u k) (coeff u (-k))}
  zero_mem' := by
    have h := coeff_zero (F := F) (p := p)
    filter_upwards [h,ae_neg h] with k hk hn
    rw [hk,hn]
    exact Valid.zero_pair _
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv,coeff_add u v,ae_neg (coeff_add u v)] with k hk hl hm hn
    rw [hm,hn]
    exact hk.add hl
  smul_mem' := by
    intro c u hu
    filter_upwards [hu,coeff_smul c u,ae_neg (coeff_smul c u)] with k hk hm hn
    rw [hm,hn]
    exact hk.smul c

set_option maxHeartbeats 360000 in
theorem closed (F : Front) (p : Params) : IsClosed (subspace F p : Set (Ambient F p)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x y hx hy
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((Ambient.lip (F := F) (p := p)).continuous.tendsto _).comp hy)).exists_seq_tendsto_ae
  have hh : ∀ᵐ k ∂mixed, Tendsto (fun n => coeff (x (σ n)) k) atTop (𝓝 (coeff y k)) := by
    filter_upwards [hσ] with k hk
    exact (decode_cont.tendsto (k,toModel y k)).comp
      (tendsto_const_nhds.prodMk_nhds hk)
  have hg : ∀ᵐ k ∂mixed, ∀ n, Valid k (coeff (x n) k) (coeff (x n) (-k)) :=
    ae_all_iff.mpr hx
  filter_upwards [hg,hh,ae_neg hh] with k h hk hl
  exact Valid.limit (fun n => h (σ n)) hk hl

abbrev Space (F : Front) (p : Params) := ↥(subspace F p)

instance : CompleteSpace (Space F p) := (closed F p).completeSpace_coe

/-- Choose a representative on all of ℝ. Invalid pairs are set to zero
together. This changes no atom and no member of the L¹ class. -/
def rep (z : Space F p) (k : ℝ) : LateSpace.Path F p := by
  classical
  exact if Valid k (coeff z.val k) (coeff z.val (-k)) ∧
      Valid (-k) (coeff z.val (-k)) (coeff z.val k) then coeff z.val k else 0

theorem rep_ae (z : Space F p) : rep z =ᵐ[mixed] coeff z.val := by
  have h : ∀ᵐ k ∂mixed, Valid k (coeff z.val k) (coeff z.val (-k)) := z.property
  filter_upwards [h,ae_neg h] with k hk hn
  rw [neg_neg] at hn
  exact ite_eq_left ⟨hk,hn⟩

theorem rep_valid (z : Space F p) (k : ℝ) : Valid k (rep z k) (rep z (-k)) := by
  unfold rep
  split
  next h => rw [neg_neg,ite_eq_left h.symm]; exact h.1
  next h => rw [neg_neg,ite_eq_right (mt And.symm h)]; exact Valid.zero_pair _

theorem rep_meas (z : Space F p) : AEStronglyMeasurable (rep z) mixed :=
  (coeff_meas _).congr (rep_ae z).symm

theorem rep_integrable (z : Space F p) : Integrable (rep z) mixed := by
  refine (L1.integrable_coeFn (toModel z.val)).mono (rep_meas _) ?_
  filter_upwards [rep_ae z] with k hk
  rw [hk]
  exact decode_norm _ _

def raw (z : Space F p) (k t : ℝ) := rep z k (p.clamp t)

theorem raw_eq (z : Space F p) (k : ℝ) (t : p.I) :
    raw z k (max p.a t) = rep z k t := by
  rw [raw,p.clamp_max,(rep_valid z k).ext]

theorem raw_zero (z : Space F p) (t : ℝ) : raw z 0 t = 0 :=
  (rep_valid z 0).zero rfl _

theorem raw_real (z : Space F p) (k t : ℝ) :
    GraphNegative.jet (both F) 1 (raw z (-k) t) = raw z k t :=
  (rep_valid z k).real _

theorem raw_continuous (z : Space F p) (k : ℝ) : Continuous (raw z k) :=
  (rep z k).continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

theorem raw_sub (x y : Space F p) :
    ∀ᵐ k ∂mixed, ∀ t, raw (x-y) k t = raw x k t - raw y k t := by
  filter_upwards [rep_ae (x-y),rep_ae x,rep_ae y,Lp.coeFn_sub (toModel x.val)
    (toModel y.val)] with k hu hv hw hk
  intro t
  rw [raw,raw,raw,hu,hv,hw,Submodule.coe_sub,coeff,coeff,coeff,toModel_sub,hk,Pi.sub_apply]
  exact smul_sub _ _ _

theorem fv_nonneg (z : Space F p) :
    ∀ᵐ k ∂mixed, 0 ≤ fv p.Q p.a p.T p.h p.r₀ p.ω |k| p.ρ (raw z k) :=
  Eventually.of_forall fun _ => (StripLinearNorm.nonneg_slots (zero_lt_one.trans_le p.w.large)
    p.w.pos p.w.amp p.w.omega _ _ _ _ p.n₇ _ _).1

theorem fi_nonneg (z : Space F p) (i : Fin 2) :
    ∀ᵐ k ∂mixed, 0 ≤ fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ i p.ρ (raw z k) :=
  Eventually.of_forall fun _ => Real.iSup_nonneg fun _ =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (p.w.denom_pos _ _).le

theorem fv_meas (z : Space F p) :
    AEMeasurable (fun k => fv p.Q p.a p.T p.h p.r₀ p.ω |k| p.ρ (raw z k)) mixed := by
  have he : Continuous (GraphBounds.weightedNorm (m := 1) (E := both F) (GraphFront.phi F)) := by
    rw [← funext (en_norm (F := F))]
    exact (en F).continuous.norm
  exact StripLinearNorm.measurable_slot he p.w.omega (fun t _ => p.w.low t)
    (fun t ht => (p.radius t ht).2) (rep z) (rep_meas z)
    (Eventually.of_forall fun k t => (raw_eq z k t).symm)

theorem fi_meas (z : Space F p) (i : Fin 2) :
    AEMeasurable (fun k => fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ i p.ρ (raw z k)) mixed := by
  have he : Continuous (val (F := F) i) := (proj F i).continuous.norm
  exact StripLinearNorm.measurable_slot he (p.deriv i).pos (fun t _ => (p.deriv i).ge t)
    (fun t ht => (p.radius t ht).2) (rep z) (rep_meas z)
    (Eventually.of_forall fun k t => (raw_eq z k t).symm)

theorem density_ae (z : Space F p) : ∀ᵐ k ∂mixed, density k (toModel z.val k) =
    (1+|k|) * slots p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (raw z k) p.L k := by
  filter_upwards [rep_ae z] with k hk
  have he := density_encode k (rep z k) (raw z k) (fun t => (raw_eq z k t).symm)
  rw [hk,coeff,encode_decode] at he
  exact he

theorem output_eq (z : Space F p) :
    output p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (raw z) p.L = ENNReal.ofReal ‖z‖ := by
  change _ = ENNReal.ofReal (∫ k, density k (toModel z.val k) ∂mixed)
  rw [output,ofReal_integral_eq_lintegral_ofReal (density.integrable _)
    (Eventually.of_forall (fun _ => density.nonneg _ _))]
  apply lintegral_congr_ae
  filter_upwards [density_ae z] with k hk
  rw [hk]

set_option maxHeartbeats 360000 in
/-- Existence in the Banach space from exactly the integrated bound and
the path constraints. No Bochner norm estimate is required of the caller. -/
theorem ofRaw (x : ℝ → LateSpace.Path F p) (f : ℝ → ℝ → J F)
    (hm : AEStronglyMeasurable x mixed)
    (hv : ∀ᵐ k ∂mixed, Valid k (x k) (x (-k)))
    (he : ∀ᵐ k ∂mixed, ∀ t : p.I, x k t = f k (max p.a t))
    (hf : output p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ f p.L < ∞) :
    ∃ z : Space F p, rep z =ᵐ[mixed] x := by
  let y (k : ℝ) := encode k (x k)
  have hy : AEStronglyMeasurable y mixed :=
    encode_cont.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hm)
  have hd : Integrable (fun k => density k (y k)) mixed := by
    refine ⟨(density.measurable hy).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun k =>
        density.nonneg k (y k))).mpr ?_⟩
    apply lt_of_eq_of_lt _ hf
    apply lintegral_congr_ae
    filter_upwards [he] with k hk
    exact congrArg ENNReal.ofReal (density_encode k (x k) (f k) hk)
  have hi : Integrable y mixed :=
    (hd.const_mul (bot p)).mono' hy (Eventually.of_forall fun k => density.lower k (y k))
  let u : Ambient F p := hi.toL1 y
  have hu : coeff u =ᵐ[mixed] x := by
    filter_upwards [hi.coeFn_toL1] with k hk
    change decode k (hi.toL1 y k) = x k
    rw [hk]
    exact decode_encode _ _
  have hs : u ∈ subspace F p := by
    filter_upwards [hv,hu,ae_neg hu] with k hk hk₁ hk₂
    rw [hk₁,hk₂]; exact hk
  exact ⟨⟨u,hs⟩,(rep_ae ⟨u,hs⟩).trans hu⟩

theorem ext {x y : Space F p} (h : ∀ᵐ k ∂mixed, ∀ t ∈ Icc p.a 0, raw x k t = raw y k t) :
    x = y := by
  apply Subtype.ext
  apply toModel_inj
  apply Lp.ext
  filter_upwards [h,rep_ae x,rep_ae y] with k hk hx hy
  have ht : rep x k = rep y k := by
    apply ContinuousMap.ext
    intro t
    rw [← raw_eq,← raw_eq]
    exact hk _ ⟨le_max_left _ _,max_le p.ha.2 t.property.2⟩
  rw [hx,hy,coeff,coeff] at ht
  have hu := congrArg (encode k) ht
  rw [encode_decode,encode_decode] at hu
  exact hu

/-- Uniform control of the unweighted L¹ time-supremum distance on the
fixed slab. The jump multipliers enter only the comparison constant. -/
theorem rep_distance (x y : Space F p) :
    (∫ k, ‖rep x k - rep y k‖ ∂mixed) ≤ bot p * ‖x-y‖ := by
  apply le_trans _ (Ambient.lower (x-y).val)
  rw [L1.norm_eq_integral_norm]
  apply integral_mono_ae ((rep_integrable x).sub (rep_integrable y)).norm
    (L1.integrable_coeFn _).norm
  filter_upwards [rep_ae x,rep_ae y,Lp.coeFn_sub (toModel x.val) (toModel y.val)] with k hx hy hk
  simp only [Pi.sub_apply,hx,hy,coeff,Submodule.coe_sub,toModel_sub,hk]
  have he : decode k (toModel x.val k - toModel y.val k) =
      decode k (toModel x.val k) - decode k (toModel y.val k) :=
    ContinuousMap.ext fun t => smul_sub _ _ _
  rw [← he]
  exact decode_norm _ _

/-- The larger space has the same norm on symmetric corrections. -/
def embed : LateSpace.Space F p →ₗᵢ[ℝ] Space F p where
  toFun z := ⟨z.val, by
    have h : ∀ᵐ k ∂mixed, LateSpace.Valid k (coeff z.val k) (coeff z.val (-k)) := z.property
    exact h.mono fun _ hk => ⟨hk.zero, hk.real, hk.ext⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem rep_embed (z : LateSpace.Space F p) :
    rep (embed z) =ᵐ[mixed] LateSpace.rep z :=
  (rep_ae _).trans (LateSpace.rep_ae z).symm

theorem mem_range_embed (z : Space F p) :
    z ∈ range embed ↔ ∀ᵐ k ∂mixed, ∀ t,
      WaveSymmetry.sigma F 1 (rep z (-k) t) = rep z k t := by
  constructor
  · rintro ⟨u,rfl⟩
    filter_upwards [rep_embed u, ae_neg (rep_embed u)] with k hk hn
    rw [hk,hn]
    exact (LateSpace.rep_valid u k).odd
  intro h
  have hz : z.val ∈ LateSpace.subspace F p := by
    change ∀ᵐ k ∂mixed, LateSpace.Valid k (coeff z.val k) (coeff z.val (-k))
    filter_upwards [h, rep_ae z, ae_neg (rep_ae z)] with k ho hk hn
    rw [← hk, ← hn]
    have hv := rep_valid z k
    exact ⟨hv.zero, hv.real, ho, hv.ext⟩
  exact ⟨⟨z.val,hz⟩,rfl⟩

/-- The zero atom and the same conjugation law hold for the actual output
of the old spectral selector at every frequency and every time. -/
theorem result_valid (S : Problem F p) (N : Source F) (k : ℝ) :
    Valid k (S.result N k) (S.result N (-k)) :=
  ⟨fun h _ => by rw [h, S.zero]; rfl, S.real N k, S.extend N k⟩

theorem model (F : Front) (p : Params) :
    Model p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (raw (F := F) (p := p)) :=
  ⟨output_eq, fv_meas, fv_nonneg, fun z => (fi_nonneg z 0).and (fi_nonneg z 1)⟩

theorem rep_sub (x y : Space F p) :
    rep (x-y) =ᵐ[mixed] fun k => rep x k - rep y k := by
  filter_upwards [raw_sub x y] with k hk
  refine ContinuousMap.ext fun t => ?_
  change rep (x-y) k t = rep x k t - rep y k t
  rw [← raw_eq, ← raw_eq, ← raw_eq, hk]

theorem rep_inj {x y : Space F p} (h : rep x =ᵐ[mixed] rep y) : x = y := by
  apply ext
  filter_upwards [h] with k hk
  intro t _
  rw [raw,raw,hk]

end Gsqg.Plane.RealStrip.Correction
