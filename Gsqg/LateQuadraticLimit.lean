module

public import Gsqg.LateProductLimit
public import Gsqg.LateRadiusLimit
public import Gsqg.LateSymbolLimit
public import Gsqg.LateShearLimit
public import Gsqg.LateExteriorBounds

@[expose] public section

/-!
# The full nonlinear internal source in the primed norm

The common time interval includes the constant extensions to the left.
At degree one in the vertical jet, the fixed positive radius controls
each horizontal input weight. Only limit data need the small mass bound.
The clock multiplies each individual jet at its own time before summation.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Gsqg.LateQuadraticLimit
open Weighted (Front both)
open VerticalJet (Jet domain)
open SlowProjection (front)
open EarlySpectral (Scale Fourier Primed)
open Mixed (mixed)
open LateProductLimit (Data J)
open LateRadiusLimit (Analytic)
open scoped GraphFront

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {I : Set ℝ} [CompactSpace I] {B : Front}

abbrev Input (I : Set ℝ) [CompactSpace I] (e : ℝ) := LateRadiusLimit.Path I (Jet (domain e) 1)

abbrev Output (I : Set ℝ) [CompactSpace I] (B : Front) := LateRadiusLimit.Path I (J B)

def backward (B : Front) : Input I B.ε →L[ℂ] Output I B :=
  ((front B 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLeftContinuous ℂ I).compLpL 1 mixed

theorem backward_ae (B : Front) (f : Input I B.ε) :
    ∀ᵐ k ∂mixed, ∀ t : I, backward (I := I) B f k t = (front B 1).symm (f k t) := by
  let W := (front B 1).symm.toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [(W.compLeftContinuous ℂ I).coeFn_compLpL f] with k hk
  intro t
  exact congrArg (fun x : C(I,J B) => x t) hk

theorem norm_backward (B : Front) (f : Input I B.ε) : ‖backward (I := I) B f‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [backward_ae B f] with k hk
  simp only [ContinuousMap.norm_eq_iSup_norm,hk,LinearIsometryEquiv.norm_map]

variable {e : ℝ} {ρ C : ℝ} {L : C(I,ℝ)} {M : ℕ → C(I,ℝ)}

def weight (L : C(I,ℝ)) (f : Input I e) : Input I e := by
  classical
  exact if h : ∃ u, LateRadiusLimit.Weighted L u f then h.choose else 0

theorem weighted {f : Input I e} (hρ : 0 < ρ) (hf : Analytic ρ C f) (L : C(I,ℝ)) :
    LateRadiusLimit.Weighted L (weight L f) f := by
  unfold weight
  rw [dite_eq_left (hf.exists_weighted hρ L)]
  exact (hf.exists_weighted hρ L).choose_spec

def Small (L : C(I,ℝ)) (f : Input I e) :=
  (∫ k, ⨆ t : I, (1+L t*|k|) * ‖f k t‖ ∂mixed) ≤ 1/64
section Terms

variable (P : Data B) {f : Input I B.ε} {g : ℕ → Input I B.ε}

def Q (L : C(I,ℝ)) (f : Input I B.ε) : Output I B :=
  P.Q L (backward (I := I) B (weight L f))

theorem small_norm (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t) (hs : Small L f) :
    ‖backward (I := I) B (weight L f)‖ ≤ 1/64 := by
  rw [norm_backward,(weighted hρ hf L).norm_eq hl]
  exact hs

theorem limit (hρ : 0 < ρ) (hf : Analytic ρ C f) (hg : ∀ n, Analytic ρ C (g n))
    (hu : Tendsto g atTop (𝓝 f)) (hL : Tendsto M atTop (𝓝 L))
    (hl : ∀ t, 0 ≤ L t) (hs : Small L f) :
    Tendsto (fun n => Q P (M n) (g n)) atTop (𝓝 (Q P L f)) := by
  have h₀ := small_norm (B := B) hρ hf hl hs
  have hw : Tendsto (fun n => weight (M n) (g n)) atTop (𝓝 (weight L f)) :=
    (weighted hρ hf L).tendsto (fun n => weighted hρ (hg n) (M n)) hρ hf hg hu hL
  have hv := ((backward (I := I) B).continuous.tendsto _).comp hw
  exact P.limit hL (h₀.trans (by norm_num))
    (hv.norm.eventually (ge_mem_nhds (h₀.trans_lt (by norm_num)))) hv

theorem synthesis (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t) (hs : Small L f) :
    ∃ U : ℕ → Output I B, HasSum U (Q P L f) ∧
      ∀ j (t : I) (x : ℝ), StarProduct.synth mixed (U j) x t =
        ∫ k, Multilinear.phase ((∑ i, k i)*x) •
          P.atom (n := j+2) (by omega) k (L t).toNNReal (fun i => backward (I := I) B f (k i) t)
          ∂LatePush.tuples (j+2) := by
  have h₀ := small_norm (B := B) hρ hf hl hs
  refine ⟨(P.expansion L).term (backward (I := I) B (weight L f)),
    ((P.expansion L).summable (P.major_summable L) (h₀.trans (by norm_num))).hasSum,
    P.term_synth hl ?_⟩
  filter_upwards [backward_ae B (weight L f),backward_ae B f,weighted hρ hf L] with k hu hv he
  intro t
  rw [hu,hv,he]
  exact (front B 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.map_smul_of_tower _ _

end Terms
section Sections

variable {R : ℝ} {X : Type*} {x : X} {s : ℕ → X}

/-- Fourier families before quotienting the mixed-frequency measure. -/
structure Part (R e : ℝ) (X : Type*) where
  raw : X → Fourier R e
  mem : ∀ y, Integrable (raw y) mixed

namespace Part
variable (U V : Part R e X)

def path (y : X) : Input (Scale R) e := (U.mem y).toL1 (U.raw y)

theorem path_ae (y : X) : U.path y =ᵐ[mixed] U.raw y := (U.mem y).coeFn_toL1

def add : Part R e X := ⟨U.raw + V.raw, fun y => (U.mem y).add (V.mem y)⟩

theorem add_path (y : X) : (U.add V).path y = U.path y + V.path y :=
  Integrable.toL1_add _ _ _ _

theorem primed (hu : Primed U.raw x s) (hv : Primed V.raw x s) :
    Primed (U.add V).raw x s := EarlySpectral.Primed.add U.mem V.mem hu hv

theorem continuous (hu : Primed U.raw x s) :
    Tendsto (fun n => U.path (s n)) atTop (𝓝 (U.path x)) :=
  (EarlySpectral.primed_iff U.mem).mp hu

def Uniform (ρ : ℝ) := ∃ C, ∀ y, Analytic ρ C (U.path y)

theorem uniform (hu : U.Uniform ρ) (hv : V.Uniform ρ) : (U.add V).Uniform ρ := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨D,hD⟩ := hv
  refine ⟨C+D,fun y => ?_⟩
  rw [add_path]
  exact (hC y).add (hD y)

def SmallAt (x : X) (L : C(Scale R,ℝ)) :=
  (∫ k, ⨆ t : Scale R, (1+L t*|k|) * ‖U.raw x k t‖ ∂mixed) ≤ 1/64

theorem smallAt {l : C(Scale R,ℝ)} (h : U.SmallAt x l) : Small l (U.path x) := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [U.path_ae x] with k hk
  rw [hk]

theorem limit_primed (W : Part R B.ε X) (P : Data B)
    {A : X → C(Scale R,ℝ)}
    (hρ : 0 < ρ) (ha : W.Uniform ρ) (hu : Primed W.raw x s)
    (hA : Tendsto (fun n => A (s n)) atTop (𝓝 (A x)))
    (hl : ∀ t, 0 ≤ A x t) (hs : W.SmallAt x (A x)) :
    Tendsto (fun n => Q P (A (s n)) (W.path (s n))) atTop
      (𝓝 (Q P (A x) (W.path x))) := by
  obtain ⟨C,hC⟩ := ha
  exact limit P hρ (hC x) (fun n => hC (s n)) (W.continuous hu) hA hl (W.smallAt hs)

end Part
end Sections
section Physical
open WaveTrace (Strip Converges)
open LateSymbolLimit (clock ratio timesL)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {R T Λ l α : ℝ} {X : Type*} {x : X} {s : ℕ → X}
  (he : B.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (d : ℝ)

def finite : Data B where
  thin := he
  α := α
  pos := ha
  lt := h1
  χ := fun r => GevreyBump.ρ (r/d)
  measurable := SourceTuple.cut_measurable d GevreyBump.measurable
  bound := SourceTuple.cut_bound d GevreyBump.range

def whole : Data B where
  thin := he
  α := α
  pos := ha
  lt := h1
  χ := fun _ => 1
  measurable := measurable_const
  bound _ := by norm_num

def frozen (R l : ℝ) : C(Scale R,ℝ) := ContinuousMap.const _ l

def source (w : Strip T R Λ l) (u b v : Input (Scale R) B.ε) : Output (Scale R) B :=
  Q (finite he ha h1 d) (clock w).val u - Q (finite he ha h1 d) (clock w).val b -
    timesL B (ratio w) (Q (whole he ha h1) (frozen R l) v)
set_option maxHeartbeats 2000000 in
/-- Both clocks in the subtracted frozen graph have been extended from
their own starting point. Every product and both full-kernel terms
are formed prior to the output zero-frequency projection. -/
theorem source_primed {w : X → Strip T R Λ l} (hw : Converges (fun n => w (s n)) (w x))
    (b r u : Part R B.ε X) (hρ : 0 < ρ)
    (hb : Primed b.raw x s) (hr : Primed r.raw x s) (hu : Primed u.raw x s)
    (ab : b.Uniform ρ) (ar : r.Uniform ρ) (au : u.Uniform ρ)
    (sb : b.SmallAt x (clock (w x)).val) (sr : r.SmallAt x (frozen R l))
    (su : u.SmallAt x (clock (w x)).val) :
    Tendsto (fun n => source he ha h1 d (w (s n)) (u.path (s n))
      (b.path (s n)) (r.path (s n))) atTop
      (𝓝 (source he ha h1 d (w x) (u.path x) (b.path x) (r.path x))) := by
  have hL := tendsto_subtype_rng.mp (LateSymbolLimit.clocks hw).1
  have hp (t : Scale R) : 0 ≤ (clock (w x)).val t :=
    (w x).data.frequency.le.trans ((clock (w x)).property t)
  have hb' := b.limit_primed (finite he ha h1 d) (A := fun y => (clock (w y)).val)
    hρ ab hb hL hp sb
  have hu' := u.limit_primed (finite he ha h1 d) (A := fun y => (clock (w y)).val)
    hρ au hu hL hp su
  have hr' := r.limit_primed (whole he ha h1) (A := fun _ => frozen R l)
    hρ ar hr tendsto_const_nhds (fun _ => (w x).data.frequency.le) sr
  exact (hu'.sub hb').sub (LateShearLimit.times_tendsto (LateSymbolLimit.ratio_tendsto hw) hr')
def total (b e' tail z : Part R e X) := ((b.add e').add tail).add z

/-- In (st:N), the five paths are f_b, ℓ, ζ₂, z and rZ₁.
Uniformity of the analytic mass is only at one fixed positive radius. -/
theorem source_four {w : X → Strip T R Λ l} (hw : Converges (fun n => w (s n)) (w x))
    (b e' tail z r : Part R B.ε X) (hρ : 0 < ρ)
    (hb : Primed b.raw x s) (he' : Primed e'.raw x s)
    (ht : Primed tail.raw x s) (hz : Primed z.raw x s) (hr : Primed r.raw x s)
    (ab : b.Uniform ρ) (ae' : e'.Uniform ρ) (at' : tail.Uniform ρ)
    (az : z.Uniform ρ) (ar : r.Uniform ρ)
    (sb : b.SmallAt x (clock (w x)).val) (sr : (r.add tail).SmallAt x (frozen R l))
    (su : (total b e' tail z).SmallAt x (clock (w x)).val) :
    let y := fun i => source he ha h1 d (w i) ((total b e' tail z).path i)
      (b.path i) ((r.add tail).path i)
    Tendsto (fun n => y (s n)) atTop (𝓝 (y x)) :=
  source_primed he ha h1 d hw b (r.add tail) (total b e' tail z) hρ
    hb (r.primed tail hr ht)
    (((b.add e').add tail).primed z ((b.add e').primed tail (b.primed e' hb he') ht) hz)
    ab (r.uniform tail ar at')
    (((b.add e').add tail).uniform z ((b.add e').uniform tail (b.uniform e' ab ae') at') az)
    sb sr su

end Physical
section Identification
open LateExteriorLimit (eval)
open VerticalJet (coordCLM coordCLM_apply)
open Multilinear (phase)
open GraphFront (signed)

variable (P : Data B) {f : Input I B.ε}

theorem value_symm (B : Front) (a : Jet (domain B.ε) 1) :
    Data.value ((front B 1).symm a) = GraphIncrement.profile a := by
  obtain ⟨u,rfl⟩ := (front B 1).surjective a
  rw [LinearIsometryEquiv.symm_apply_apply,GraphIncrement.profile]
  exact (SlowProjection.reindex_rep (SlowProjection.both_eq B) u 0).symm

theorem eval_op {n : ℕ} (A : LatePush.Kernel I n (J B)) (V : Fin n → Output I B)
    (t : I) (x : ℝ) (y : both B) :
    eval x t y (A.op V) = ∫ k, phase ((∑ i, k i)*x) *
      coordCLM (both B) 1 0 y (A.A k t (fun i => V i (k i) t))
      ∂LatePush.tuples n := by
  let T := (coordCLM (both B) 1 0 y).comp (ContinuousMap.evalCLM ℂ (M := J B) t)
  have hm : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  change T (StarProduct.synth mixed (LatePush.addition (A.lifted V)) x) = _
  rw [LatePush.Kernel.lifted,LatePush.addition_apply,
    ← T.integral_comp_comm (Push.integrable_phase (A.integrable V) hm x)]
  apply integral_congr_ae
  filter_upwards with k
  rw [map_smul,smul_eq_mul,mul_comm _ Complex.I]
  rfl

theorem scaled_mode {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (y : both B)
    (j : ℕ) (k : Fin (j+2) → ℝ) (a : Fin (j+2) → J B)
    (g : ℝ → Jet (domain B.ε) 1)
    (hk : ∀ i, (1+r*|k i|)⁻¹ • a i = (front B 1).symm (g (k i))) :
    phase ((∑ i, k i)*x) * coordCLM (both B) 1 0 y
      (P.scaled (n := j+2) (by omega) k r.toNNReal a) =
    KernelTaylor.modeTerm P.α (HeatKernel.coefficient P.α) P.χ (signed B) r x y g j k := by
  rw [Data.scaled_apply,Data.linear_apply,coordCLM_apply,Data.apply_zero]
  simp only [Real.coe_toNNReal _ hr,hk,KernelTaylor.modeTerm,
    Multilinear.spectral,Multilinear.mode,Data.entry,Data.difference,value_symm,
    show j+2-1 = j+1 by omega]

theorem weighted_point (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t)
    (t : I) : ∀ᵐ k ∂mixed, (1+L t*|k|)⁻¹ • backward (I := I) B (weight L f) k t =
      (front B 1).symm (f k t) := by
  let U := backward (I := I) B (weight L f)
  have hpoint : ∀ᵐ k ∂mixed, (1+L t*|k|)⁻¹ • U k t = (front B 1).symm (f k t) := by
    filter_upwards [backward_ae B (weight L f), weighted hρ hf L] with k hu hw
    have he : U k t = (1+L t*|k|) • (front B 1).symm (f k t) := by
      unfold U
      rw [hu,hw]
      exact (front B 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.map_smul_of_tower _ _
    have := hl t
    rw [he,inv_smul_smul₀ (by positivity)]
  exact hpoint

theorem tuples (n : ℕ) {q : ℝ → Prop} (h : ∀ᵐ k ∂mixed, q k) :
    ∀ᵐ k ∂LatePush.tuples n, ∀ i, q (k i) :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => mixed) i).ae h

set_option maxHeartbeats 1100000 in
theorem form_raw (U : Output I B) (hl : ∀ t, 0 ≤ L t)
    (t : I) (x : ℝ) (y : both B) (j : ℕ)
    (hpoint : ∀ᵐ k ∂mixed, (1+L t*|k|)⁻¹ • U k t = (front B 1).symm (f k t)) :
    eval x t y ((P.expansion L).term U j) =
      KernelExpansion.form mixed P.α (HeatKernel.coefficient P.α) P.χ (signed B)
        (L t) x y (fun k => f k t) j := by
  unfold SlowStrip.Series.term Data.expansion
  rw [eval_op,KernelExpansion.form]
  have hprod := tuples (j+2) hpoint
  apply integral_congr_ae
  filter_upwards [hprod] with k hk
  simp only [Data.kernel]
  exact scaled_mode P (hl t) x y j k (fun i => U (k i) t) (fun l => f l t) hk

theorem form_term (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t)
    (t : I) (x : ℝ) (y : both B) (j : ℕ) :
    eval x t y ((P.expansion L).term (backward (I := I) B (weight L f)) j) =
      KernelExpansion.form mixed P.α (HeatKernel.coefficient P.α) P.χ (signed B)
        (L t) x y (fun k => f k t) j := by
  exact form_raw P _ hl t x y j (weighted_point hρ hf hl t)
theorem physical (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t) (hs : Small L f)
    (t : I) (x : ℝ) (y : both B) :
    HasSum (KernelExpansion.form mixed P.α (HeatKernel.coefficient P.α) P.χ
      (signed B) (L t) x y (fun k => f k t)) (eval x t y (Q P L f)) := by
  have h₀ := small_norm (B := B) hρ hf hl hs
  have ht := (eval x t y).hasSum ((P.expansion L).summable (P.major_summable L)
    (h₀.trans (by norm_num))).hasSum
  exact ht.congr_fun fun j => (form_term P hρ hf hl t x y j).symm

theorem physical_raw {u : ℝ → C(I,Jet (domain B.ε) 1)} (hu : f =ᵐ[mixed] u)
    (hρ : 0 < ρ) (hf : Analytic ρ C f) (hl : ∀ t, 0 ≤ L t) (hs : Small L f)
    (t : I) (x : ℝ) (y : both B) :
    HasSum (KernelExpansion.form mixed P.α (HeatKernel.coefficient P.α) P.χ
      (signed B) (L t) x y (fun k => u k t)) (eval x t y (Q P L f)) := by
  have h := physical P hρ hf hl hs t x y
  refine h.congr_fun (fun j => ?_)
  apply integral_congr_ae
  have hprod : ∀ᵐ k ∂LatePush.tuples (j+2), ∀ i, f (k i) = u (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => mixed) i).ae hu
  filter_upwards [hprod] with k hk
  simp only [KernelTaylor.modeTerm,Multilinear.spectral,Multilinear.mode,hk]
end Identification
section SourceIdentification

open LateExteriorLimit (eval project)
open GraphFront (signed)
open WaveTrace (Strip)
open LateSymbolLimit (clock ratio)
open VerticalJet (coordCLM)

variable {R T Λ l α : ℝ}
    (he : B.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (d : ℝ)
    (w : Strip T R Λ l) (u b v : Input (Scale R) B.ε)

def potential (B : Front) (α : ℝ) (χ : ℝ → ℝ) (L : C(Scale R,ℝ))
    (f : Input (Scale R) B.ε) (x : ℝ) (t : Scale R) (y : both B) :=
  ∑' j, KernelExpansion.form mixed α (HeatKernel.coefficient α) χ (signed B)
    (L t) x y (fun k => f k t) j

def expression (B : Front) (α d : ℝ) (w : Strip T R Λ l)
    (u b v : Input (Scale R) B.ε) (x : ℝ) (t : Scale R) (y : both B) :=
  potential B α (fun r => GevreyBump.ρ (r/d)) (clock w).val u x t y -
    potential B α (fun r => GevreyBump.ρ (r/d)) (clock w).val b x t y -
    (ratio w t : ℂ) * potential B α (fun _ => 1) (frozen R l) v x t y

variable {D H : ℝ} (hρ : 0 < ρ)
    (hu : Analytic ρ C u) (hb : Analytic ρ D b) (hv : Analytic ρ H v)
    (su : Small (clock w).val u) (sb : Small (clock w).val b) (sv : Small (frozen R l) v)

include hρ hu hb hv su sb sv in
theorem eval_source (x : ℝ) (t : Scale R) (y : both B) :
    eval x t y (source he ha h1 d w u b v) = expression B α d w u b v x t y := by
  have hp (s : Scale R) : 0 ≤ (clock w).val s := w.data.frequency.le.trans ((clock w).property s)
  have hz (s : Scale R) : 0 ≤ frozen R l s := w.data.frequency.le
  rw [source,map_sub,map_sub,LateShearLimit.eval_times,
    ← (physical (finite he ha h1 d) hρ hu hp su t x y).tsum_eq,
    ← (physical (finite he ha h1 d) hρ hb hp sb t x y).tsum_eq,
    ← (physical (whole he ha h1) hρ hv hz sv t x y).tsum_eq]
  rfl

def selected := project (source he ha h1 d w u b v)

theorem selected_zero : selected he ha h1 d w u b v 0 = 0 := LateExteriorLimit.project_zero _

include hρ hu hb hv su sb sv in
theorem source_slice (t : Scale R) {g : ℝ → J B} (hg : Integrable g mixed)
    (h : ∀ x (y : both B), coordCLM (both B) 1 0 y (StarProduct.synth mixed g x) =
      expression B α d w u b v x t y) :
    (fun k => selected he ha h1 d w u b v k t) =ᵐ[mixed] Mixed.nonzero g :=
  LateShearLimit.slice hg t (fun x y =>
    (eval_source he ha h1 d w u b v hρ hu hb hv su sb sv x t y).trans (h x y).symm)


/-- The final projection is performed after the three series have
converged. There is no exclusion of the input frequency zero. -/
theorem selected_limit {wn : ℕ → Strip T R Λ l}
    {un bn vn : ℕ → Input (Scale R) B.ε}
    (h : Tendsto (fun n => source he ha h1 d (wn n) (un n) (bn n) (vn n)) atTop
      (𝓝 (source he ha h1 d w u b v))) :
    Tendsto (fun n => selected he ha h1 d (wn n) (un n) (bn n) (vn n)) atTop
      (𝓝 (selected he ha h1 d w u b v)) :=
  (LateExteriorLimit.project_continuous.tendsto _).comp h

end SourceIdentification

open LateExteriorBounds (sample sample_joint sample_integrable centered)

theorem realizes {p : LateSpace.Params} {T Λ l α C D H : ℝ}
    (he : B.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (d : ℝ)
    (w : WaveTrace.Strip T p.Q Λ l) (u b v : Input p.I B.ε) (hρ : 0 < ρ)
    (hu : Analytic ρ C u) (hb : Analytic ρ D b) (hv : Analytic ρ H v)
    (su : Small (LateSymbolLimit.clock w).val u)
    (sb : Small (LateSymbolLimit.clock w).val b) (sv : Small (frozen p.Q l) v) :
    LateSourceScale.Realizes p (sample p (selected he ha h1 d w u b v))
      (fun t x y => expression B α d w u b v x (p.clamp t) y) := by
  refine ⟨sample_joint _,fun _ => sample_integrable _ _,?_⟩
  intro t x y
  rw [selected,centered,eval_source he ha h1 d w u b v hρ hu hb hv su sb sv,
    eval_source he ha h1 d w u b v hρ hu hb hv su sb sv]
end Gsqg.LateQuadraticLimit
