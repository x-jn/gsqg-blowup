module

public import Gsqg.WaveTrace
public import Gsqg.SourceWindows
public import Gsqg.SlowFixedContinuous

@[expose] public section

/-!
# Linear sources on the common late interval, §5.11 Step 3(b)

Multipliers act on time paths inside the mixed L¹ norm. The rank-one
term is stored with min(1,|k|) already applied. At the zero atom we
extend outputs by zero before any evaluation of the singular symbol.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
namespace Gsqg.LateSymbolLimit

open Mixed (mixed)
open Weighted (Front both)
open SourceCutoff (J Op full discrepancy remainder singular rank mean)
open GraphFront (kernel)

abbrev Space (I : Set ℝ) [CompactSpace I] (X : Type*) [NormedAddCommGroup X] :=
  ℝ →₁[mixed] C(I,X)

abbrev Scale (I : Set ℝ) [CompactSpace I] (lo : ℝ) :=
  {a : C(I,ℝ) // ∀ t, lo ≤ a t}

variable {I : Set ℝ} [CompactSpace I] {lo : ℝ}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The frequency masks are applied to the outputs of linear terms.
The two cases are k≠0 for z and |k|≥1 for wave inputs. -/
structure Symbol (lo : ℝ) (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  mask : Set ℝ
  measurable : MeasurableSet mask
  nonzero : ∀ k ∈ mask, k ≠ 0
  op : ℝ → ℝ → X →L[ℂ] Y
  regular : Continuous (fun z : Ici lo × mask => op z.1 z.2)
  size : ℝ
  nonneg : 0 ≤ size
  bound : ∀ l k, lo ≤ l → k ∈ mask → ∀ u, ‖op l k u‖ ≤ size * ‖u‖

namespace Symbol

variable (A : Symbol lo X Y)

def chart (a : Scale I lo) (k : A.mask) : C(I,X →L[ℂ] Y) :=
  ⟨fun s => A.op (a.val s) k,
    A.regular.comp ((a.val.continuous.subtype_mk a.property).prodMk (continuous_const (y := k)))⟩

theorem chart_continuous : Continuous
    (fun p : Scale I lo × A.mask => A.chart p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact A.regular.comp (((continuous_fst.fst.subtypeVal.eval continuous_snd).subtype_mk
    (fun p : (Scale I lo × A.mask) × I => p.1.1.property p.2)).prodMk continuous_fst.snd)

open Classical in
def coeff (a : Scale I lo) (k : ℝ) : C(I,X →L[ℂ] Y) :=
  if hk : k ∈ A.mask then A.chart a ⟨k,hk⟩ else 0

private theorem strong {D : Type*} [NormedAddCommGroup D]
    {K : Set ℝ} {h : K → D} (hc : Continuous h) : StronglyMeasurable h := hc.stronglyMeasurable

theorem coeff_meas (a : Scale I lo) : StronglyMeasurable (A.coeff a) := by
  classical
  have hc : Continuous (A.chart a) := A.chart_continuous.comp (continuous_const.prodMk continuous_id)
  exact StronglyMeasurable.dite (f := A.chart a) (g := fun _ => 0)
    (strong hc)
    stronglyMeasurable_const A.measurable

theorem coeff_cont (k : ℝ) : Continuous (fun a : Scale I lo => A.coeff a k) := by
  by_cases hk : k ∈ A.mask
  · simp only [coeff,dite_eq_left hk]
    exact A.chart_continuous.comp (continuous_id.prodMk continuous_const)
  · simp only [coeff,dite_eq_right hk]
    exact continuous_const

def point (c : C(I,X →L[ℂ] Y)) (u : C(I,X)) : C(I,Y) :=
  ⟨fun s => c s (u s),c.continuous.clm_apply u.continuous⟩

theorem point_cont : Continuous (fun p : C(I,X →L[ℂ] Y) × C(I,X) => point p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.fst.eval continuous_snd).clm_apply (continuous_fst.snd.eval continuous_snd)

def path (a : Scale I lo) (k : ℝ) (u : C(I,X)) := point (A.coeff a k) u

theorem path_cont (k : ℝ) (u : C(I,X)) : Continuous (fun a : Scale I lo => A.path a k u) :=
  point_cont.comp ((A.coeff_cont k).prodMk continuous_const)

theorem path_eq (a : Scale I lo) {k : ℝ} (hk : k ∈ A.mask) (u : C(I,X)) (s : I) :
    A.path a k u s = A.op (a.val s) k (u s) := by
  unfold path coeff
  rw [dite_eq_left hk]
  rfl

theorem path_out (a : Scale I lo) {k : ℝ} (hk : k ∉ A.mask) (u : C(I,X)) :
    A.path a k u = 0 := by
  unfold path coeff
  rw [dite_eq_right hk]
  ext t
  rfl

theorem path_le (a : Scale I lo) (k : ℝ) (u : C(I,X)) :
    ‖A.path a k u‖ ≤ A.size * ‖u‖ := by
  by_cases hk : k ∈ A.mask
  · refine (ContinuousMap.norm_le _ (mul_nonneg A.nonneg (norm_nonneg _))).mpr fun s => ?_
    rw [A.path_eq a hk]
    exact (A.bound _ _ (a.property s) hk _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) A.nonneg)
  · rw [A.path_out a hk,norm_zero]
    exact mul_nonneg A.nonneg (norm_nonneg _)

theorem integrable (a : Scale I lo) (u : Space I X) :
    Integrable (fun k => A.path a k (u k)) mixed := by
  have h := point_cont.comp_aestronglyMeasurable ((A.coeff_meas a).aestronglyMeasurable.prodMk
    (Lp.aestronglyMeasurable u))
  exact ((L1.integrable_coeFn u).norm.const_mul A.size).mono' h
    (Eventually.of_forall fun k => A.path_le a k _)

def act (a : Scale I lo) (u : Space I X) : Space I Y := (A.integrable a u).toL1 _

theorem act_ae (a : Scale I lo) (u : Space I X) :
    A.act a u =ᵐ[mixed] fun k => A.path a k (u k) := (A.integrable a u).coeFn_toL1

theorem zero (a : Scale I lo) (u : Space I X) : A.act a u 0 = 0 := by
  have h := (Mixed.ae_mixed_iff.mp (A.act_ae a u)).2 0
  simpa only [Int.cast_zero] using h.trans
    (A.path_out a (fun hm => A.nonzero _ hm (Int.cast_zero)) _)

theorem dist_le (a : Scale I lo) (u v : Space I X) :
    dist (A.act a u) (A.act a v) ≤ A.size * dist u v := by
  rw [L1.dist_eq_integral_dist,L1.dist_eq_integral_dist,← integral_const_mul]
  simp only [dist_eq_norm]
  refine integral_mono_ae (((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm)
    ((((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm).const_mul A.size) ?_
  filter_upwards [A.act_ae a u,A.act_ae a v] with k hu hv
  have he : A.path a k (u k - v k) = A.path a k (u k) - A.path a k (v k) := by
    ext t
    exact map_sub (A.coeff a k t) (u k t) (v k t)
  rw [hu,hv,← he]
  exact A.path_le ..

/-- At fixed input the only majorant needed is twice its path norm
times the operator bound. -/
theorem moving (u : Space I X) : Continuous (fun a : Scale I lo => A.act a u) := by
  apply continuous_iff_seqContinuous.mpr
  intro a b ha
  rw [tendsto_iff_dist_tendsto_zero]
  have he (n : ℕ) : dist (A.act (a n) u) (A.act b u) =
      ∫ k, ‖A.path (a n) k (u k) - A.path b k (u k)‖ ∂mixed := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [A.act_ae (a n) u,A.act_ae b u] with k hu hv
    rw [hu,hv,dist_eq_norm]
  simp only [Function.comp_apply,he]
  have hi := (L1.integrable_coeFn u).norm.const_mul A.size
  have h := tendsto_integral_of_dominated_convergence (μ := mixed)
    (F := fun n k => ‖A.path (a n) k (u k) - A.path b k (u k)‖) (f := fun _ => (0:ℝ))
    (fun k => A.size * ‖u k‖ + A.size * ‖u k‖)
    (fun n => ((A.integrable (a n) u).sub (A.integrable b u)).norm.1)
    (hi.add hi) (fun n => Eventually.of_forall fun k => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (A.path_le ..) (A.path_le ..)))
    (Eventually.of_forall fun k =>
      tendsto_iff_norm_sub_tendsto_zero.mp (((A.path_cont k (u k)).tendsto b).comp ha))
  simpa only [integral_zero] using h

theorem joint : Continuous (fun p : Scale I lo × Space I X => A.act p.1 p.2) :=
  SlowFixedContinuous.varying (A := fun p : Scale I lo × Space I X => A.act p.1)
    (K := A.size) (fun u => (A.moving u).comp continuous_fst)
    (fun _ => A.dist_le _) continuous_snd

end Symbol

section Cutoff

variable {α d : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (hlo : 0 < lo) {T : Type*} [TopologicalSpace T]

def active : Set ℝ := {k | k ≠ 0}
def wave : Set ℝ := {k | 1 ≤ |k|}

theorem wave_nonzero (k : ℝ) (hk : k ∈ wave) : k ≠ 0 := by
  exact abs_pos.mp (zero_lt_one.trans_le hk)

theorem frequency {K : Set ℝ} (hK : ∀ k ∈ K, k ≠ 0) (z : Ici lo × K) :
    0 < lo → z.1.val*z.2.val ≠ 0 :=
  fun h => mul_ne_zero (h.trans_le z.1.property).ne' (hK _ z.2.property)

theorem kernel_cont {u : T → ℝ} (hu : Continuous u) (hn : ∀ t, u t ≠ 0) :
    Continuous (fun t => (kernel ha h1 |u t|).restrict GraphExistence.Window) := by
  rw [continuous_iff_continuousAt]
  intro t
  have ht := abs_pos.mpr (hn t)
  let K := Icc (|u t|/2) (|u t|+1)
  have hk : K ∈ 𝓝 |u t| := Icc_mem_nhds (by linarith) (by linarith)
  have h := GraphFront.kernel_continuousOn ha h1 (κ := id)
    (a := |u t|/2) (b := |u t|+1) (fun _ hy => lt_of_lt_of_le (by positivity) hy.1)
    continuousOn_id
  exact (h.continuousAt hk).comp (f := fun t => |u t|) hu.abs.continuousAt

theorem full_cont {u : T → ℝ} (hu : Continuous u) (hn : ∀ t, u t ≠ 0) :
    Continuous (fun t => full ha h1 F (u t)) :=
  ((SlowSymbol.convolution F 1).continuous.comp (kernel_cont ha h1 hu hn)).sub continuous_const

include ha h1 hd in
theorem singular_cont {u : T → ℝ} (hu : Continuous u) (hn : ∀ t, u t ≠ 0) :
    Continuous (fun t => (singular α d (u t) : ℂ)) := by
  have hc := ((SlowSymbol.kernel ha h1 hd).continuous.comp hu).sub (kernel_cont ha h1 hu hn)
  simp_rw [SourceCutoff.singular_eval ha h1 hd]
  exact hc.eval continuous_const

theorem regular_cont {u : T → ℝ} (hu : Continuous u) (hn : ∀ t, u t ≠ 0) :
    Continuous (fun t => remainder ha h1 hd F (u t)) := by
  have hc := ((SlowSymbol.kernel ha h1 hd).continuous.comp hu).sub (kernel_cont ha h1 hu hn)
  have hs := singular_cont ha h1 hd hu hn
  have hconst : Continuous (fun t => ContinuousMap.const GraphExistence.Window
      (singular α d (u t) : ℂ)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hs.comp continuous_fst
  exact ((SlowSymbol.convolution F 1).continuous.comp (hc.sub hconst)).sub continuous_const

def meanCLM : J F →L[ℂ] ℂ :=
  let y : both F := ⟨1,Or.inl ⟨by linarith [F.small.1],by linarith [F.small.1]⟩⟩
  (ContinuousMap.evalCLM ℂ y).comp
    ((VerticalJet.coord (both F) 1 0).comp
      (SlowSymbol.convolution F 1 (ContinuousMap.const _ 1)))

theorem meanCLM_eq (u : J F) : meanCLM F u = SourceCutoff.mean F u := by
  simp only [meanCLM,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
    ← SourceCutoff.mean_eq,GraphDuhamel.constant_value]

def scalarOp (α d : ℝ) (l k : ℝ) : J F →L[ℂ] ℂ :=
  (min 1 |k|) • ((singular α d (l*k) : ℂ) • meanCLM F)

theorem scalar_eq (α d l k : ℝ) (u : J F) :
    scalarOp F α d l k u = min 1 |k| • rank (α := α) (d := d) F (l*k) u := by
  simp only [scalarOp,smul_apply,meanCLM_eq,smul_eq_mul,rank]

include ha h1 hd hlo in
theorem common_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l k, lo ≤ l → ∀ u : J F,
      ‖remainder ha h1 hd F (l*k) u‖ + ‖scalarOp F α d l k u‖ ≤ C * ‖u‖ := by
  obtain ⟨K,hK,h⟩ := SourceCutoff.all_frequencies ha h1 F hlo
  have hp : 0 < d := by linarith
  refine ⟨K * d ^ (-α),by positivity,?_⟩
  intro l k hl u
  have hl' := hlo.trans_le hl
  rw [scalar_eq,norm_smul,Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))) (h d hd l k hl u)

def regular (hlo : 0 < lo) : Symbol lo (J F) (J F) where
  mask := active
  measurable := (measurableSet_singleton (0:ℝ)).compl
  nonzero := fun _ hk => hk
  op := fun l k => remainder ha h1 hd F (l*k)
  regular := regular_cont ha h1 hd F (by fun_prop) (fun z => frequency
    (K := active) (fun _ hk => hk) z hlo)
  size := (common_bound ha h1 hd F hlo).choose
  nonneg := (common_bound ha h1 hd F hlo).choose_spec.1
  bound := fun l k hl _ u => (le_add_of_nonneg_right (norm_nonneg _)).trans
    ((common_bound ha h1 hd F hlo).choose_spec.2 l k hl u)

def scalar (hlo : 0 < lo) : Symbol lo (J F) ℂ where
  mask := active
  measurable := (measurableSet_singleton (0:ℝ)).compl
  nonzero := fun _ hk => hk
  op := scalarOp F α d
  regular := by
    have h := singular_cont ha h1 hd
      (u := fun z : Ici lo × active => z.1.val*z.2.val) (by fun_prop)
      (fun z => frequency (fun _ hk => hk) z hlo)
    exact (continuous_const.min continuous_snd.subtypeVal.abs).smul (h.smul continuous_const)
  size := (common_bound ha h1 hd F hlo).choose
  nonneg := (common_bound ha h1 hd F hlo).choose_spec.1
  bound := fun l k hl _ u => (le_add_of_nonneg_left (norm_nonneg _)).trans
    ((common_bound ha h1 hd F hlo).choose_spec.2 l k hl u)

/-- On the wave support the same weight is identically one. -/
def waveCut : Symbol lo (J F) (J F) where
  mask := wave
  measurable := measurableSet_le measurable_const (show Measurable (fun k : ℝ => |k|) by fun_prop)
  nonzero := wave_nonzero
  op := fun l k => discrepancy ha h1 hd F (l*k)
  regular := by
    have hc : Continuous (fun z : Ici lo × wave => z.1.val*z.2.val) := by fun_prop
    exact ((SlowSymbol.symbol ha h1 hd F 1).continuous.comp hc).sub
      (full_cont ha h1 F hc (fun z => frequency wave_nonzero z hlo))
  size := (common_bound ha h1 hd F hlo).choose
  nonneg := (common_bound ha h1 hd F hlo).choose_spec.1
  bound := by
    intro l k hl hk u
    rw [SourceCutoff.split]
    refine (norm_add_le _ _).trans ?_
    have h := (common_bound ha h1 hd F hlo).choose_spec.2 l k hl u
    rw [scalar_eq,min_eq_left (show 1 ≤ |k| from hk),one_smul] at h
    rw [GraphDuhamel.constant_norm]
    exact h

include ha h1 hd hlo in
theorem wave_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l k, lo ≤ l → k ∈ wave → ∀ u : J F,
      ‖SlowSymbol.symbol ha h1 hd F 1 (l*k) u‖ ≤ C * ‖u‖ := by
  obtain ⟨A,hA,h⟩ := SlowSymbol.symbol_bound ha h1 F 1
  refine ⟨A*(1+lo^(α-1)),by positivity,?_⟩
  intro l k hl hk u
  have hl' := hlo.trans_le hl
  have hk' : lo ≤ |l*k| := by
    rw [abs_mul, abs_of_pos hl']
    exact hl.trans (le_mul_of_one_le_right hl'.le hk)
  refine ((SlowSymbol.symbol ha h1 hd F 1 (l*k)).le_opNorm u).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (h d hd (l*k) (mul_ne_zero hl'.ne' (wave_nonzero k hk))).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.rpow_le_rpow_of_nonpos hlo hk' (by linarith))) hA

def waveFinite : Symbol lo (J F) (J F) where
  mask := wave
  measurable := measurableSet_le measurable_const (show Measurable (fun k : ℝ => |k|) by fun_prop)
  nonzero := wave_nonzero
  op := fun l k => SlowSymbol.symbol ha h1 hd F 1 (l*k)
  regular := (SlowSymbol.symbol ha h1 hd F 1).continuous.comp (by fun_prop)
  size := (wave_bound ha h1 hd F hlo).choose
  nonneg := (wave_bound ha h1 hd F hlo).choose_spec.1
  bound := (wave_bound ha h1 hd F hlo).choose_spec.2

theorem full_bound (l k : ℝ) (hl : lo ≤ l) (hk : k ∈ wave) (u : J F) :
    ‖full ha h1 F (l*k) u‖ ≤
      ((waveFinite ha h1 hd F hlo).size + (waveCut ha h1 hd F hlo).size) * ‖u‖ := by
  have h : full ha h1 F (l*k) u =
      SlowSymbol.symbol ha h1 hd F 1 (l*k) u - discrepancy ha h1 hd F (l*k) u := by
    rw [discrepancy,sub_apply,sub_sub_cancel]
  rw [h,add_mul]
  exact (norm_sub_le ..).trans (add_le_add
    ((waveFinite ha h1 hd F hlo).bound l k hl hk u)
    ((waveCut ha h1 hd F hlo).bound l k hl hk u))

/-- Includes the factor λ_f/λ in (st:N). -/
def waveFrozen {f : ℝ} (hf : lo ≤ f) : Symbol lo (J F) (J F) where
  mask := wave
  measurable := measurableSet_le measurable_const (show Measurable (fun k : ℝ => |k|) by fun_prop)
  nonzero := wave_nonzero
  op := fun l k => (f/l) • full ha h1 F (f*k)
  regular := by
    have hp := hlo.trans_le hf
    have hc : Continuous (fun z : Ici lo × wave => f*z.2.val) := by fun_prop
    have h := full_cont ha h1 F hc (fun z => mul_ne_zero hp.ne' (wave_nonzero _ z.2.property))
    exact (continuous_const.div continuous_fst.subtypeVal
      (fun z => (hlo.trans_le z.1.property).ne')).smul h
  size := f/lo * ((waveFinite ha h1 hd F hlo).size + (waveCut ha h1 hd F hlo).size)
  nonneg := mul_nonneg (div_nonneg (hlo.le.trans hf) hlo.le)
    (add_nonneg (waveFinite ha h1 hd F hlo).nonneg (waveCut ha h1 hd F hlo).nonneg)
  bound := by
    intro l k hl hk u
    have hp := hlo.le.trans hf
    have hp' := hlo.trans_le hl
    rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_left hp hlo hl)
      (full_bound ha h1 hd F hlo f k hf hk u) (norm_nonneg _) (by positivity)

end Cutoff

section Sum

variable {α d f : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (hlo : 0 < lo) (hf : lo ≤ f)

/-- The four components are the extended scale, z, ℓ and ζ₂. -/
abbrev Data (I : Set ℝ) [CompactSpace I] (lo : ℝ) (F : Front) :=
  Scale I lo × Space I (J F) × Space I (J F) × Space I (J F)

def main (x : Data I lo F) : Space I (J F) :=
  (regular ha h1 hd F hlo).act x.1 x.2.1 +
    (waveCut ha h1 hd F hlo).act x.1 x.2.2.1 +
    (waveFinite ha h1 hd F hlo).act x.1 x.2.2.2 -
    (waveFrozen ha h1 hd F hlo hf).act x.1 x.2.2.2

def weighted (x : Data I lo F) : Space I ℂ :=
  (scalar ha h1 hd F hlo).act x.1 x.2.1

set_option maxHeartbeats 1200000 in
theorem joint :
    Continuous (fun x : Data I lo F => (main ha h1 hd F hlo hf x,weighted ha h1 hd F hlo x)) := by
  have h₁ : Continuous (fun x : Data I lo F => (x.1,x.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have h₂ : Continuous (fun x : Data I lo F => (x.1,x.2.2.1)) :=
    continuous_fst.prodMk continuous_snd.snd.fst
  have h₃ : Continuous (fun x : Data I lo F => (x.1,x.2.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd.snd
  have hU := ((regular ha h1 hd F hlo).joint (I := I)).comp h₁
  have hV := ((waveCut ha h1 hd F hlo).joint (I := I)).comp h₂
  have hW := ((waveFinite ha h1 hd F hlo).joint (I := I)).comp h₃
  have hZ := ((waveFrozen ha h1 hd F hlo hf).joint (I := I)).comp h₃
  have hS := ((scalar ha h1 hd F hlo).joint (I := I)).comp h₁
  simp only [Function.comp_def] at hU hV hW hZ hS
  unfold main weighted
  exact (((hU.add hV).add hW).sub hZ).prodMk hS

theorem zero (x : Data I lo F) :
    main ha h1 hd F hlo hf x 0 = 0 ∧ weighted ha h1 hd F hlo x 0 = 0 := by
  let U := (regular ha h1 hd F hlo).act x.1 x.2.1
  let V := (waveCut ha h1 hd F hlo).act x.1 x.2.2.1
  let W := (waveFinite ha h1 hd F hlo).act x.1 x.2.2.2
  let Z := (waveFrozen ha h1 hd F hlo hf).act x.1 x.2.2.2
  have h (g h : Space I (J F)) : (g+h) 0 = g 0 + h 0 := by
    simpa only [Int.cast_zero,Pi.add_apply] using
      (Mixed.ae_mixed_iff.mp (Lp.coeFn_add g h)).2 0
  have he : (U+V+W-Z) 0 = (U+V+W) 0 - Z 0 := by
    simpa only [Int.cast_zero,Pi.sub_apply] using
      (Mixed.ae_mixed_iff.mp (Lp.coeFn_sub (U+V+W) Z)).2 0
  refine ⟨?_,(scalar ha h1 hd F hlo).zero ..⟩
  change (U+V+W-Z) 0 = 0
  rw [he,h,h]
  simp only [U,V,W,Z,Symbol.zero,add_zero,sub_self]

def WaveSupport (x : Data I lo F) :=
  ∀ᵐ k ∂mixed, |k| < 1 → x.2.2.1 k = 0 ∧ x.2.2.2 k = 0

/-- The high-frequency masks do not alter either wave term. -/
theorem formula (x : Data I lo F) (hx : WaveSupport F x) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ t : I,
      main ha h1 hd F hlo hf x k t =
        remainder ha h1 hd F (x.1.val t*k) (x.2.1 k t) +
        discrepancy ha h1 hd F (x.1.val t*k) (x.2.2.1 k t) +
        SlowSymbol.symbol ha h1 hd F 1 (x.1.val t*k) (x.2.2.2 k t) -
        (f/x.1.val t) • full ha h1 F (f*k) (x.2.2.2 k t) ∧
      weighted ha h1 hd F hlo x k t =
        min 1 |k| • rank (α := α) (d := d) F (x.1.val t*k) (x.2.1 k t) := by
  let U := (regular ha h1 hd F hlo).act x.1 x.2.1
  let V := (waveCut ha h1 hd F hlo).act x.1 x.2.2.1
  let W := (waveFinite ha h1 hd F hlo).act x.1 x.2.2.2
  let Z := (waveFrozen ha h1 hd F hlo hf).act x.1 x.2.2.2
  filter_upwards [Lp.coeFn_add U V,Lp.coeFn_add (U+V) W,Lp.coeFn_sub (U+V+W) Z,
    (regular ha h1 hd F hlo).act_ae x.1 x.2.1,
    (waveCut ha h1 hd F hlo).act_ae x.1 x.2.2.1,
    (waveFinite ha h1 hd F hlo).act_ae x.1 x.2.2.2,
    (waveFrozen ha h1 hd F hlo hf).act_ae x.1 x.2.2.2,
    (scalar ha h1 hd F hlo).act_ae x.1 x.2.1,hx] with k hUV hW hZ hu hv hw hz hs h
  intro hk t
  refine ⟨?_,?_⟩
  · change (U+V+W-Z) k t = _
    rw [hZ,Pi.sub_apply,hW,Pi.add_apply,hUV,Pi.add_apply]
    unfold U V W Z
    rw [hu,hv,hw,hz,sub_apply,add_apply,add_apply,
      (regular ha h1 hd F hlo).path_eq x.1 hk]
    by_cases h' : 1 ≤ |k|
    · rw [(waveCut ha h1 hd F hlo).path_eq x.1 h',
        (waveFinite ha h1 hd F hlo).path_eq x.1 h',
        (waveFrozen ha h1 hd F hlo hf).path_eq x.1 h']
      rfl
    · obtain ⟨h₁,h₂⟩ := h (lt_of_not_ge h')
      rw [(waveCut ha h1 hd F hlo).path_out x.1 h',
        (waveFinite ha h1 hd F hlo).path_out x.1 h',
        (waveFrozen ha h1 hd F hlo hf).path_out x.1 h',h₁,h₂]
      simp only [zero_apply,map_zero,smul_zero]
      rfl
  · unfold weighted
    rw [hs,(scalar ha h1 hd F hlo).path_eq x.1 hk]
    exact scalar_eq ..

end Sum

section Local
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Take the supremum of the sum, not the sum of two suprema. -/
def cost (u : C(I,X)) (v : C(I,Y)) :=
  ‖(⟨fun t => ‖u t‖ + ‖v t‖,u.continuous.norm.add v.continuous.norm⟩ : C(I,ℝ))‖

theorem cost_cont : Continuous (fun z : C(I,X) × C(I,Y) => cost z.1 z.2) := by
  unfold cost
  apply Continuous.norm
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.fst.eval continuous_snd).norm.add
    (continuous_fst.snd.eval continuous_snd).norm

theorem cost_le (u : C(I,X)) (v : C(I,Y)) : cost u v ≤ ‖u‖ + ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  change ‖‖u t‖ + ‖v t‖‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_le_add (u.norm_coe_le_norm _) (v.norm_coe_le_norm _)

theorem le_cost (u : C(I,X)) (v : C(I,Y)) (t : I) : ‖u t‖ + ‖v t‖ ≤ cost u v := by
  let c : C(I,ℝ) := ⟨fun t => ‖u t‖ + ‖v t‖,u.continuous.norm.add v.continuous.norm⟩
  exact (le_abs_self (c t)).trans (c.norm_coe_le_norm _)

def distance (u v : Space I X × Space I Y) (k : ℝ) :=
  cost (u.1 k - v.1 k) (u.2 k - v.2 k)

set_option maxHeartbeats 1000000 in
theorem integrable (u v : Space I X × Space I Y) : Integrable (distance u v) mixed := by
  have h := (L1.integrable_coeFn u.1).sub (L1.integrable_coeFn v.1)
  have h' := (L1.integrable_coeFn u.2).sub (L1.integrable_coeFn v.2)
  have hm := (cost_cont (I := I) (X := X) (Y := Y)).comp_aestronglyMeasurable
    (h.1.prodMk h'.1)
  simp only [Pi.sub_apply] at hm
  unfold distance
  refine (h.norm.add h'.norm).mono' hm (Eventually.of_forall fun k => ?_)
  simp only [Pi.add_apply,Pi.sub_apply]
  have hp : 0 ≤ cost (u.1 k - v.1 k) (u.2 k - v.2 k) := norm_nonneg _
  rw [Real.norm_of_nonneg hp]
  exact cost_le ..

theorem integral_le (u v : Space I X × Space I Y) (K : Set ℝ) :
    (∫ k in K, distance u v k ∂mixed) ≤ dist u.1 v.1 + dist u.2 v.2 := by
  refine (setIntegral_le_integral (integrable u v)
    (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
  rw [L1.dist_eq_integral_dist,L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  have h := ((L1.integrable_coeFn u.1).sub (L1.integrable_coeFn v.1)).norm
  have h' := ((L1.integrable_coeFn u.2).sub (L1.integrable_coeFn v.2)).norm
  refine le_trans ?_ (integral_add h h').le
  exact integral_mono (integrable u v) (h.add h') fun k => cost_le ..

theorem converge {u : Space I X × Space I Y} {v : ℕ → Space I X × Space I Y}
    (h : Tendsto v atTop (𝓝 u)) (K : Set ℝ) :
    Tendsto (fun n => ∫ k in K, distance (v n) u k ∂mixed) atTop (𝓝 0) := by
  have h₁ := tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto u).comp h)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((continuous_snd.tendsto u).comp h)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => integral_le (v n) u K) (by simpa only [add_zero,Function.comp_apply] using h₁.add h₂)

end Local

variable {α d f : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (hlo : 0 < lo) (hf : lo ≤ f)

def pair (x : Data I lo F) :=
  (main ha h1 hd F hlo hf x, weighted ha h1 hd F hlo x)

/-- Convergence on every bounded mixed interval. The bound in fact
works on any measurable frequency window, including the full line. -/
theorem linear_sources {x : Data I lo F} {v : ℕ → Data I lo F}
    (h : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => pair ha h1 hd F hlo hf (v n)) atTop
        (𝓝 (pair ha h1 hd F hlo hf x)) ∧
    ∀ K : Set ℝ, Tendsto (fun n => ∫ k in K,
      distance (pair ha h1 hd F hlo hf (v n)) (pair ha h1 hd F hlo hf x) k ∂mixed)
        atTop (𝓝 0) := by
  have he := ((joint (I := I) ha h1 hd F hlo hf).tendsto x).comp h
  exact ⟨he,converge he⟩



section Shear
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

/-- Multiplication by a time path commutes with the frequency quotient. -/
def times (b : C(I,ℝ)) (u : C(I,J F)) : C(I,J F) :=
  ⟨fun t => b t • u t,b.continuous.smul u.continuous⟩

def product : C(I,ℝ) →ₗ[ℝ] C(I,J F) →ₗ[ℝ] C(I,J F) where
  toFun b := {
    toFun := times F b
    map_add' := fun u v => ContinuousMap.ext fun t => smul_add (b t) (u t) (v t)
    map_smul' := fun c u => ContinuousMap.ext fun t => smul_comm (b t) c (u t) }
  map_add' := fun b c => LinearMap.ext fun u => ContinuousMap.ext fun t =>
    add_smul (b t) (c t) (u t)
  map_smul' := fun c b => LinearMap.ext fun u => ContinuousMap.ext fun t =>
    smul_assoc c (b t) (u t)

def productL : C(I,ℝ) →L[ℝ] C(I,J F) →L[ℝ] C(I,J F) :=
  (product F).mkContinuous₂ 1 fun b u => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖b t • u t‖ ≤ _
    exact (norm_smul_le ..).trans (mul_le_mul (b.norm_coe_le_norm _)
      (u.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def timesL : C(I,ℝ) →L[ℝ] Space I (J F) →L[ℝ] Space I (J F) :=
  (productL F).compLpL₂ 1 mixed

theorem timesL_apply (b : C(I,ℝ)) (u : Space I (J F)) :
    ∀ᵐ k ∂mixed, ∀ t : I, timesL F b u k t = b t • u k t := by
  filter_upwards [((productL F) b).coeFn_compLp u] with k hu
  intro t
  unfold timesL
  rw [ContinuousLinearMap.compLpL₂_apply_apply,hu]
  rfl

def axis : Op F := VerticalJet.prodCLM (both F) 1 (GraphFront.axis F 1)

def axisL : Space I (J F) →L[ℂ] Space I (J F) :=
  ((axis F).compLeftContinuous ℂ I).compLpL 1 mixed

def shear (b : C(I,ℝ)) (u : Space I (J F)) : Space I (J F) := timesL (I:=I) F b (axisL (I:=I) F u)

theorem shear_cont : Continuous (fun p : C(I,ℝ) × Space I (J F) => shear F p.1 p.2) :=
  ((timesL (I:=I) F).continuous.comp continuous_fst).clm_apply ((axisL (I:=I) F).continuous.comp continuous_snd)

theorem shear_ae (b : C(I,ℝ)) (u : Space I (J F)) :
    ∀ᵐ k ∂mixed, ∀ t : I, shear F b u k t = (b t : ℂ) • axis F (u k t) := by
  filter_upwards [((productL F) b).coeFn_compLp (axisL (I:=I) F u),
    ((axis F).compLeftContinuous ℂ I).coeFn_compLpL u] with k hu hv
  intro t
  unfold shear timesL
  rw [ContinuousLinearMap.compLpL₂_apply_apply,hu]
  unfold axisL
  rw [hv,Complex.coe_smul]
  rfl

/-- Includes the linear y(B-B̂)(ℓ+z) term in the regular source.
The inputs z, ℓ have zero atom, as in §5.11. -/
def linear (x : Data I lo F) (b : C(I,ℝ)) :=
  (main ha h1 hd F hlo hf x + shear F b (x.2.2.1+x.2.1),weighted ha h1 hd F hlo x)

theorem linear_cont :
    Continuous (fun p : Data I lo F × C(I,ℝ) => linear ha h1 hd F hlo hf p.1 p.2) := by
  have h := (joint (I := I) ha h1 hd F hlo hf).comp
    (continuous_fst (Y := C(I,ℝ)))
  have hb : Continuous (fun p : Data I lo F × C(I,ℝ) => (p.2,p.1.2.2.1+p.1.2.1)) :=
    continuous_snd.prodMk (continuous_fst.snd.snd.fst.add continuous_fst.snd.fst)
  have hs := (shear_cont (I := I) F).comp hb
  simp only [Function.comp_def] at h hs
  unfold linear
  exact (h.fst.add hs).prodMk h.snd

end Shear



section Clocks
open WaveTrace (Strip Converges)
variable {T Q Λ : ℝ}

abbrev Interval (Q : ℝ) := Icc (-(Q^2)) (0:ℝ)

def clock (w : Strip T Q Λ f) : Scale (Interval Q) f :=
  let m (s : Interval Q) := max w.start s.val
  have hm (s : Interval Q) : m s ∈ Icc w.start (0:ℝ) :=
    ⟨le_max_left ..,max_le w.data.start_neg.le s.property.2⟩
  ⟨⟨fun s => w.κ (m s),w.data.lip.choose_spec.continuousOn.comp_continuous
    (continuous_const.max continuous_subtypeVal) hm⟩,
    fun s => w.data.final.symm.trans_le (w.data.anti (hm s)
      (right_mem_Icc.mpr w.data.start_neg.le) (hm s).2)⟩

def background (w : Strip T Q Λ f) : C(Interval Q,ℝ) :=
  ⟨fun s => w.B (max w.start s.val),w.data.lipB.choose_spec.continuousOn.comp_continuous
    (continuous_const.max continuous_subtypeVal)
    (fun s => ⟨le_max_left ..,max_le w.data.start_neg.le s.property.2⟩)⟩

theorem clocks {w : Strip T Q Λ f} {wn : ℕ → Strip T Q Λ f} (h : Converges wn w) :
    Tendsto (fun i => clock (wn i)) atTop (𝓝 (clock w)) ∧
    Tendsto (fun i => background (wn i)) atTop (𝓝 (background w)) := by
  exact ⟨tendsto_subtype_rng.mpr (ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h.stretch)),
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h.shear)⟩


def ratio (w : Strip T Q Λ f) : C(Interval Q,ℝ) :=
  ⟨fun t => f/(clock w).val t,continuous_const.div (clock w).val.continuous
    (fun t => (w.data.frequency.trans_le ((clock w).property t)).ne')⟩

theorem ratio_tendsto {w : Strip T Q Λ f} {wn : ℕ → Strip T Q Λ f} (h : Converges wn w) :
    Tendsto (fun i => ratio (wn i)) atTop (𝓝 (ratio w)) := by
  let g (p : Scale (Interval Q) f) : C(Interval Q,ℝ) :=
    ⟨fun t => f/p.val t, continuous_const.div p.val.continuous
      (fun t => (w.data.frequency.trans_le (p.property t)).ne')⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.div (continuous_fst.subtypeVal.eval continuous_snd)
      (fun x : Scale (Interval Q) f × Interval Q =>
        (w.data.frequency.trans_le (x.1.property x.2)).ne')
  exact (hg.tendsto _).comp (clocks h).1

/-- The remaining convergence hypotheses are the wave paths from
Step 3(a), the comparison sequence zₙ → z and the extended B̂ from Step 1. -/
def sources (w : Strip T Q Λ f) (bhat : C(Interval Q,ℝ))
    (z ell tail : Space (Interval Q) (J F)) :=
  linear ha h1 hd F w.data.frequency le_rfl (clock w,z,ell,tail) (background w - bhat)

theorem step3b {w : Strip T Q Λ f} {wn : ℕ → Strip T Q Λ f} (h : Converges wn w)
    {b : C(Interval Q,ℝ)} {bn : ℕ → C(Interval Q,ℝ)} (hb : Tendsto bn atTop (𝓝 b))
    {z ell tail : Space (Interval Q) (J F)}
    {zn en un : ℕ → Space (Interval Q) (J F)}
    (hz : Tendsto zn atTop (𝓝 z)) (he : Tendsto en atTop (𝓝 ell))
    (hu : Tendsto un atTop (𝓝 tail)) :
    Tendsto (fun n => sources ha h1 hd F (wn n) (bn n) (zn n) (en n) (un n)) atTop
      (𝓝 (sources ha h1 hd F w b z ell tail)) ∧
    ∀ K : Set ℝ, Tendsto (fun n => ∫ k in K,
      distance (sources ha h1 hd F (wn n) (bn n) (zn n) (en n) (un n))
        (sources ha h1 hd F w b z ell tail) k ∂mixed) atTop (𝓝 0) := by
  have hx := (clocks h).1.prodMk_nhds (hz.prodMk_nhds (he.prodMk_nhds hu))
  have hp := hx.prodMk_nhds ((clocks h).2.sub hb)
  have hr := ((linear_cont (I := Interval Q) ha h1 hd F w.data.frequency le_rfl).tendsto
    ((clock w,z,ell,tail),background w-b)).comp hp
  exact ⟨hr,converge hr⟩

end Clocks
end Gsqg.LateSymbolLimit
