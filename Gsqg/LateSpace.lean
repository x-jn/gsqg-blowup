module

public import Gsqg.StripLinearNorm
public import Gsqg.WaveSymmetry
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Basic.Real.Pointwise

@[expose] public section

/-!
# The complete space of the late graph correction (st:z)

The ambient mixed Fourier transform is a Bochner L¹ of continuous jet paths.
Only the continuous factors (1+|k|)exp(ρ(s)|k|) are built into those paths.
The two jumping denominators stay inside their own time suprema. The actual
three-slot norm is equivalent to the Bochner norm for each fixed set of scales.
Reality, central oddness, deletion of the output atom and constant extension in
unweighted variables are closed real-linear conditions.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal NNReal Topology
namespace Gsqg.LateSpace

open Weighted (Front both)
open VerticalJet (Jet coord)
open StripLinearLow (weight slot fv)
open StripLinearSplit (fi denom val)
open StripLinearNorm (discount slots output)
open Mixed (mixed)
open EvolutionFrozen (radius radius_pos)

set_option maxRecDepth 4000
set_option maxHeartbeats 180000

structure Params where
  Q : ℝ
  μ : ℝ
  L : ℝ
  a : ℝ
  T : ℝ
  h : ℝ
  r₀ : ℝ
  ω : ℝ
  δ : ℝ
  R : ℝ
  n₆ : ℕ
  n₇ : ℕ
  ρ : ℝ → ℝ
  w : StripLinearSplit.Weights Q μ T h r₀ ω δ n₆ n₇
  hL : 1 ≤ L
  ha : a ∈ Icc (-(Q^2)) (0:ℝ)
  continuous : ContinuousOn ρ (Icc (-(Q^2)) (0:ℝ))
  radius : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 R

abbrev Params.I (p : Params) := Icc (-(p.Q^2)) (0:ℝ)
instance (p : Params) : Nonempty p.I := ⟨⟨p.a,p.ha⟩⟩
abbrev J (F : Front) := Jet (both F) 1
abbrev Path (F : Front) (p : Params) := C(p.I,J F)
abbrev Model (F : Front) (p : Params) : Type := ℝ →₁[mixed] Path F p

variable {F : Front} {p : Params}

/-- A scalar window may jump at the joining time. -/
structure Window (p : Params) where
  d : ℝ → ℝ
  lo : ℝ
  pos : 0 < lo
  ge : ∀ t, lo ≤ d t

namespace Window
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : Window p) (A : J F →L[ℝ] E) (x y : Path F p)

def cost := ⨆ t : p.I, ‖A (x t)‖ / b.d t

theorem nonneg : 0 ≤ b.cost A x :=
  Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (b.pos.le.trans (b.ge _))

theorem term (t : p.I) :
    ‖A (x t)‖ / b.d t ≤ (‖A‖ / b.lo) * ‖x‖ := by
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (x.norm_coe_le_norm _) A.opNorm_nonneg)) b.pos (b.ge _)

theorem upper : b.cost A x ≤ (‖A‖ / b.lo) * ‖x‖ := ciSup_le (b.term A x)

theorem point (t : p.I) : ‖A (x t)‖ ≤ b.d t * b.cost A x := by
  rw [mul_comm]
  exact (div_le_iff₀ (b.pos.trans_le (b.ge _))).mp
    (le_ciSup (show BddAbove (range fun u : p.I => ‖A (x u)‖ / b.d u)
      from ⟨_,forall_mem_range.mpr (b.term A x)⟩) t)

theorem add : b.cost A (x+y) ≤ b.cost A x + b.cost A y := by
  refine ciSup_le fun t => (div_le_iff₀ (b.pos.trans_le (b.ge _))).mpr ?_
  rw [add_apply,map_add,mul_comm, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (b.point A x t) (b.point A y t))

theorem smul (c : ℝ) : b.cost A (c • x) = ‖c‖ * b.cost A x := by
  rw [cost,cost,Real.mul_iSup_of_nonneg (norm_nonneg _)]
  exact iSup_congr fun t => by rw [smul_apply,map_smul,norm_smul,mul_div_assoc]

theorem continuous : Continuous (b.cost A) := by
  refine LipschitzWith.continuous (K := (‖A‖/b.lo).toNNReal) (LipschitzWith.of_dist_le_mul ?_)
  intro x y
  rw [Real.coe_toNNReal _ (div_nonneg (norm_nonneg A) b.pos.le),Real.dist_eq,
    abs_sub_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact sub_le_iff_le_add.mpr ((congrArg (b.cost A) (sub_add_cancel x y)).symm.le.trans
      ((b.add A (x-y) y).trans (add_le_add (b.upper A (x-y)) le_rfl)))
  · rw [dist_comm,dist_eq_norm]
    exact sub_le_iff_le_add.mpr ((congrArg (b.cost A) (sub_add_cancel y x)).symm.le.trans
      ((b.add A (y-x) x).trans (add_le_add (b.upper A (y-x)) le_rfl)))

end Window

namespace Params

variable (p : Params)

def energy : Window p where
  d := weight p.T p.h p.r₀ p.ω
  lo := p.ω
  pos := p.w.omega
  ge := p.w.low

def deriv (i : Fin 2) : Window p where
  d := denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val
  lo := p.Q^((1+i.val)*p.n₇)*EvolutionFrozen.radius p.h p.r₀ (-p.T)
  pos := mul_pos (pow_pos (zero_lt_one.trans_le p.w.large) _) (radius_pos p.w.amp _ _)
  ge := p.w.floor _

def ceiling (i : Fin 2) :=
  (p.r₀+p.ω) * ((p.μ^(3+2*i.val))⁻¹ + p.Q^((1+i.val)*p.n₇))

theorem ceiling_pos (i : Fin 2) : 0 < p.ceiling i := by
  have hr := p.w.amp
  have hω := p.w.omega
  have hμ := p.w.pos
  have hQ := zero_lt_one.trans_le p.w.large
  unfold ceiling
  positivity

theorem deriv_le (i : Fin 2) (t : p.I) : (p.deriv i).d t ≤ p.ceiling i := by
  have hr := p.w.amp
  have hω := p.w.omega
  have hμ := p.w.pos
  have hQ := zero_lt_one.trans_le p.w.large
  have he := radius_pos hr p.h (-p.T)
  have ht := radius_pos hr p.h t
  have hw : weight p.T p.h p.r₀ p.ω t ≤ p.r₀ + p.ω := by
    unfold weight
    split
    · exact le_add_of_nonneg_left hr.le
    exact add_le_add (by simpa [EvolutionFrozen.radius] using p.w.rad t.property.2) le_rfl
  unfold deriv ceiling
  simp only [denom]
  refine mul_le_mul hw ?_ ?_ (by positivity)
  · split
    · exact le_add_of_nonneg_left (by positivity)
    next h =>
      exact add_le_add le_rfl ((div_le_iff₀ ht).mpr
        (mul_le_mul_of_nonneg_left (p.w.rad (le_of_not_gt h)) (by positivity)))
  · unfold slot
    split <;> positivity

theorem discount_bounds (k : ℝ) : 0 ≤ discount p.L p.μ |k| ∧ discount p.L p.μ |k| ≤ 1 := by
  unfold discount
  split
  · exact ⟨inv_nonneg.mpr (pow_nonneg (zero_le_one.trans p.hL) _),
      inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)⟩
  exact ⟨zero_le_one,le_rfl⟩

end Params

def en (F : Front) : J F →L[ℝ] Weighted.Pair F :=
  Real.sqrt 2 • (GraphEnergy.iota F 1).restrictScalars ℝ

def proj (F : Front) (i : Fin 2) : J F →L[ℝ] C(↥(both F),ℂ) :=
  (coord (both F) 1 i).restrictScalars ℝ

theorem en_norm (u : J F) :
    ‖en F u‖ = GraphBounds.weightedNorm (GraphFront.phi F) u := by
  rw [en,smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    GraphEnergy.iota_norm]
  rfl

def density (k : ℝ) (x : Path F p) :=
  discount p.L p.μ |k| * p.energy.cost (en F) x +
    (p.deriv 0).cost (proj F 0) x + (p.deriv 1).cost (proj F 1) x

def top (F : Front) (p : Params) :=
  ‖en F‖ / p.energy.lo + ‖proj F 0‖ / (p.deriv 0).lo + ‖proj F 1‖ / (p.deriv 1).lo

def bot (p : Params) := p.ceiling 0 + p.ceiling 1

theorem bot_pos (p : Params) : 0 < bot p := add_pos (p.ceiling_pos _) (p.ceiling_pos _)

theorem top_nonneg (F : Front) (p : Params) : 0 ≤ top F p := by
  have ha := p.energy.pos
  have hb := (p.deriv 0).pos
  have hc := (p.deriv 1).pos
  unfold top
  positivity

namespace density
variable (k : ℝ) (x y : Path F p)

theorem nonneg : 0 ≤ density k x :=
  add_nonneg (add_nonneg (mul_nonneg (p.discount_bounds _).1 (Window.nonneg _ _ _))
    (Window.nonneg _ _ _)) (Window.nonneg _ _ _)

theorem upper : density k x ≤ top F p * ‖x‖ := by
  rw [density,top,add_mul,add_mul]
  exact add_le_add (add_le_add ((mul_le_of_le_one_left (Window.nonneg _ _ _)
    (p.discount_bounds _).2).trans (Window.upper _ _ _)) (Window.upper _ _ _))
    (Window.upper _ _ _)

theorem lower : ‖x‖ ≤ bot p * density k x := by
  have hv := mul_nonneg (p.discount_bounds k).1 (p.energy.nonneg (en F) x)
  have hn (i : Fin 2) := (p.deriv i).nonneg (proj F i) x
  refine (ContinuousMap.norm_le _ (mul_nonneg (bot_pos _).le (nonneg _ _))).mpr fun t => ?_
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,bot,add_mul]
  have hb (i : Fin 2) (hi : (p.deriv i).cost (proj F i) x ≤ density k x) :
      ‖coord (both F) 1 i (x t)‖ ≤ p.ceiling i * density k x :=
    ((p.deriv i).point (proj F i) x t).trans
      (mul_le_mul (p.deriv_le i t) hi (hn _) (p.ceiling_pos _).le)
  exact add_le_add (hb 0 (by unfold density; linarith only [hv,hn 1]))
    (hb 1 (by unfold density; linarith only [hv,hn 0]))

theorem smul (c : ℝ) : density k (c • x) = ‖c‖ * density k x := by
  simp only [density, Window.smul]
  ring

theorem add : density k (x+y) ≤ density k x + density k y := by
  unfold density
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Window.add _ _ _ _)
    (p.discount_bounds _).1) (Window.add _ _ _ _)) (Window.add _ _ _ _)).trans_eq (by ring)

theorem measurable {u : ℝ → Path F p} (hu : AEStronglyMeasurable u mixed) :
    AEMeasurable (fun k => density k (u k)) mixed := by
  have hd : Measurable (fun k : ℝ => discount p.L p.μ |k|) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  exact ((hd.aemeasurable.mul ((p.energy.continuous (en F)).comp_aestronglyMeasurable
    hu).aemeasurable).add (((p.deriv 0).continuous (proj F 0)).comp_aestronglyMeasurable
    hu).aemeasurable).add (((p.deriv 1).continuous (proj F 1)).comp_aestronglyMeasurable
    hu).aemeasurable

theorem integrable (u : Model F p) : Integrable (fun k => density k (u k)) mixed := by
  refine ((L1.integrable_coeFn u).norm.const_mul (top F p)).mono'
    (measurable (Lp.aestronglyMeasurable u)).aestronglyMeasurable ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (nonneg _ _)]
  exact upper _ _

end density

/-- The new norm is the integral of the exact slot sum. -/
def Ambient (F : Front) (p : Params) : Type := Model F p

namespace Ambient

instance : AddCommGroup (Ambient F p) := inferInstanceAs (AddCommGroup (Model F p))
instance : Module ℝ (Ambient F p) := inferInstanceAs (Module ℝ (Model F p))

def toModel (u : Ambient F p) : Model F p := u

theorem toModel_inj : Function.Injective (toModel (F := F) (p := p)) := fun _ _ h => h
theorem toModel_surj : Function.Surjective (toModel (F := F) (p := p)) := fun x => ⟨x,rfl⟩
theorem toModel_zero : toModel (0 : Ambient F p) = 0 := rfl
theorem toModel_add (u v : Ambient F p) : toModel (u+v) = toModel u + toModel v := rfl
theorem toModel_sub (u v : Ambient F p) : toModel (u-v) = toModel u - toModel v := rfl
theorem toModel_smul (c : ℝ) (u : Ambient F p) : toModel (c • u) = c • toModel u := rfl

instance : Norm (Ambient F p) := ⟨fun u => ∫ k, density k (toModel u k) ∂mixed⟩

variable (u v : Ambient F p)

theorem nonneg : 0 ≤ ‖u‖ := integral_nonneg (fun _ => density.nonneg _ _)

theorem lower : ‖toModel u‖ ≤ bot p * ‖u‖ := by
  change ‖toModel u‖ ≤ bot p * ∫ k, density k (toModel u k) ∂mixed
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  exact integral_mono (L1.integrable_coeFn _).norm ((density.integrable _).const_mul _)
    (fun k => density.lower _ _)

theorem upper : ‖u‖ ≤ top F p * ‖toModel u‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  exact integral_mono (density.integrable _) ((L1.integrable_coeFn _).norm.const_mul _)
    (fun k => density.upper _ _)

theorem core : NormedSpace.Core ℝ (Ambient F p) where
  norm_nonneg := nonneg
  norm_eq_zero_iff x := by
    constructor
    · intro h
      apply toModel_inj
      rw [toModel_zero,← norm_eq_zero]
      exact le_antisymm ((lower x).trans_eq (by rw [h,mul_zero])) (norm_nonneg _)
    · rintro rfl
      exact le_antisymm ((upper _).trans_eq (by rw [toModel_zero,norm_zero,mul_zero])) (nonneg _)
  norm_smul c x := by
    change (∫ k, density k (toModel (c • x) k) ∂mixed) =
      ‖c‖ * ∫ k, density k (toModel x k) ∂mixed
    rw [toModel_smul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c (toModel x)] with k hk
    rw [hk,Pi.smul_apply,density.smul]
  norm_triangle x y := by
    change (∫ k, density k (toModel (x+y) k) ∂mixed) ≤
      (∫ k, density k (toModel x k) ∂mixed) + (∫ k, density k (toModel y k) ∂mixed)
    rw [toModel_add,← integral_add (density.integrable _) (density.integrable _)]
    apply integral_mono_ae (density.integrable _) ((density.integrable _).add (density.integrable _))
    filter_upwards [Lp.coeFn_add (toModel x) (toModel y)] with k hk
    rw [hk,Pi.add_apply]
    exact density.add _ _ _

instance : NormedAddCommGroup (Ambient F p) := .ofCore core
instance : NormedSpace ℝ (Ambient F p) := .ofCore core

theorem lip : LipschitzWith (bot p).toNNReal (toModel (F := F) (p := p)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,← toModel_sub,Real.coe_toNNReal _ (bot_pos _).le]
  exact lower _

theorem anti : AntilipschitzWith (top F p).toNNReal (toModel (F := F) (p := p)) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,← toModel_sub,Real.coe_toNNReal _ (top_nonneg _ _)]
  exact upper _

set_option maxHeartbeats 360000 in
instance : CompleteSpace (Ambient F p) :=
  (((anti (F := F) (p := p)).isUniformInducing (lip (F := F) (p := p)).uniformContinuous).completeSpace_congr
    (toModel_surj (F := F) (p := p))).mpr (inferInstanceAs (CompleteSpace (Model F p)))

end Ambient

namespace Params
variable (p : Params)

/-- Jointly continuous analytic and horizontal weight, without the jump. -/
def factor (k : ℝ) (t : p.I) := (1+|k|)*Real.exp (p.ρ t * |k|)

theorem factor_one (k : ℝ) (t : p.I) : 1 ≤ p.factor k t :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
    (Real.one_le_exp_iff.mpr (mul_nonneg (p.radius _ t.property).1 (abs_nonneg _)))

theorem factor_pos (k : ℝ) (t : p.I) : 0 < p.factor k t :=
  zero_lt_one.trans_le (p.factor_one k t)

theorem factor_cont : Continuous (Function.uncurry p.factor) := by
  have hρ : Continuous (fun t : p.I => p.ρ t) := continuousOn_iff_continuous_domRestrict.mp p.continuous
  exact (continuous_const.add continuous_fst.abs).mul
    (((hρ.comp continuous_snd).mul continuous_fst.abs).rexp)

def join (t : p.I) : p.I := ⟨max p.a t,p.ha.1.trans (le_max_left _ _),
  max_le p.ha.2 t.property.2⟩

def clamp (s : ℝ) : p.I := ⟨max p.a (min s 0),p.ha.1.trans (le_max_left _ _),
  max_le p.ha.2 (min_le_right _ _)⟩

theorem clamp_eq (t : p.I) : p.clamp t = p.join t := by
  apply Subtype.ext
  simp only [clamp,join,min_eq_left t.property.2]

theorem clamp_max (t : p.I) : p.clamp (max p.a t) = p.join t := by
  apply Subtype.ext
  simp only [clamp,join,min_eq_left (max_le p.ha.2 t.property.2),max_eq_right (le_max_left p.a (t:ℝ))]

end Params

def decode (k : ℝ) (x : Path F p) : Path F p where
  toFun t := (p.factor k t)⁻¹ • x t
  continuous_toFun := ((p.factor_cont.comp (continuous_const.prodMk continuous_id)).inv₀
    (fun t => (p.factor_pos k t).ne')).smul x.continuous

def encode (k : ℝ) (x : Path F p) : Path F p where
  toFun t := p.factor k t • x t
  continuous_toFun := (p.factor_cont.comp (continuous_const.prodMk continuous_id)).smul x.continuous

theorem decode_encode (k : ℝ) (x : Path F p) : decode k (encode k x) = x :=
  ContinuousMap.ext fun t => inv_smul_smul₀ (p.factor_pos k t).ne' _

theorem encode_decode (k : ℝ) (x : Path F p) : encode k (decode k x) = x :=
  ContinuousMap.ext fun t => smul_inv_smul₀ (p.factor_pos k t).ne' _

theorem decode_cont : Continuous (Function.uncurry (decode (F := F) (p := p))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((p.factor_cont.comp ((continuous_fst.fst).prodMk continuous_snd)).inv₀
    (fun z => (p.factor_pos z.1.1 z.2).ne')).smul
      (continuous_fst.snd.eval continuous_snd)

theorem encode_cont : Continuous (Function.uncurry (encode (F := F) (p := p))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (p.factor_cont.comp ((continuous_fst.fst).prodMk continuous_snd)).smul
    (continuous_fst.snd.eval continuous_snd)

theorem decode_norm (k : ℝ) (x : Path F p) : ‖decode k x‖ ≤ ‖x‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  change ‖(p.factor k t)⁻¹ • x t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.factor_pos k t).le)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (p.factor_one _ _))).trans (x.norm_coe_le_norm _)

theorem ae_neg {P : ℝ → Prop} (h : ∀ᵐ k ∂mixed, P k) : ∀ᵐ k ∂mixed, P (-k) := by
  rw [Mixed.ae_mixed_iff] at h ⊢
  exact ⟨(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h.1,
    fun n => by simpa only [Int.cast_neg] using h.2 (-n)⟩

theorem sigma_cont (F : Front) : Continuous (WaveSymmetry.sigma F 1) := by
  apply AddMonoidHomClass.continuous_of_bound (WaveSymmetry.sigma F 1) 1
  intro x
  rw [one_mul,VerticalJet.norm_eq_sum,VerticalJet.norm_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖WaveSymmetry.mirror F (coord (both F) 1 i x) i.val‖ ≤ _
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => ?_
  simp only [WaveSymmetry.mirror,ContinuousMap.coe_mk,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul]
  exact ContinuousMap.norm_coe_le_norm _ _

/-- Same exceptional set for every time, including both ends of the slab. -/
structure Valid (k : ℝ) (x y : Path F p) : Prop where
  zero : k = 0 → ∀ t, x t = 0
  real : ∀ t, GraphNegative.jet (both F) 1 (y t) = x t
  odd : ∀ t, WaveSymmetry.sigma F 1 (y t) = x t
  ext : ∀ t, x (p.join t) = x t

namespace Valid
variable {k : ℝ} {x y u v : Path F p}

theorem zero_pair (k : ℝ) : Valid k (0 : Path F p) 0 := by
  constructor <;> intros <;> simp

theorem add (h : Valid k x y) (g : Valid k u v) : Valid k (x+u) (y+v) := by
  constructor
  · intro hk t; simp [h.zero hk,g.zero hk]
  · intro t; simp [h.real,g.real]
  · intro t; simp [h.odd,g.odd]
  · intro t; simp [h.ext,g.ext]

theorem smul (h : Valid k x y) (c : ℝ) : Valid k (c • x) (c • y) := by
  constructor
  · intro hk t; simp [h.zero hk]
  · intro t; simp [h.real]
  · intro t; rw [smul_apply,smul_apply,LinearMap.map_smul_of_tower,h.odd]
  · intro t; simp [h.ext]

theorem limit {X Y : ℕ → Path F p} (h : ∀ n, Valid k (X n) (Y n))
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
    exact tendsto_nhds_unique_of_eventuallyEq
      (((sigma_cont F).tendsto _).comp (hy' t)) (hx' t)
      (Eventually.of_forall fun n => (h n).odd t)
  · intro t
    exact tendsto_nhds_unique_of_eventuallyEq (hx' (p.join t)) (hx' t)
      (Eventually.of_forall fun n => (h n).ext t)

end Valid

open Ambient (toModel toModel_inj toModel_add toModel_zero toModel_sub toModel_smul)

def coeff (u : Ambient F p) (k : ℝ) := decode k (toModel u k)

private theorem meas_cont {X : Type*} [NormedAddCommGroup X] (g : ℝ → X → X)
    (hg : Continuous (Function.uncurry g)) (f : ℝ → X) (hf : AEStronglyMeasurable f mixed) :
    AEStronglyMeasurable (fun k => g k (f k)) mixed := by
  have hm : AEStronglyMeasurable (fun k : ℝ => (k,f k)) mixed :=
    continuous_id.aestronglyMeasurable.prodMk hf
  exact hg.comp_aestronglyMeasurable hm

private theorem lim_cont {X : Type*} [NormedAddCommGroup X] (g : ℝ → X → X)
    (hg : Continuous (Function.uncurry g)) (k : ℝ) (x : ℕ → X) (y : X)
    (hx : Tendsto x atTop (𝓝 y)) : Tendsto (fun n => g k (x n)) atTop (𝓝 (g k y)) :=
  (hg.tendsto (k,y)).comp (tendsto_const_nhds.prodMk_nhds hx)

theorem coeff_meas (u : Ambient F p) : AEStronglyMeasurable (coeff u) mixed :=
  meas_cont (X := Path F p) decode decode_cont (toModel u) (Lp.aestronglyMeasurable _)

theorem coeff_add (u v : Ambient F p) :
    ∀ᵐ k ∂mixed, coeff (u+v) k = coeff u k + coeff v k := by
  unfold coeff
  rw [toModel_add]
  filter_upwards [Lp.coeFn_add (toModel u) (toModel v)] with k hk
  rw [hk,Pi.add_apply]
  exact ContinuousMap.ext fun t => smul_add _ _ _

theorem coeff_smul (c : ℝ) (u : Ambient F p) :
    ∀ᵐ k ∂mixed, coeff (c • u) k = c • coeff u k := by
  unfold coeff
  rw [toModel_smul]
  filter_upwards [Lp.coeFn_smul c (toModel u)] with k hk
  rw [hk,Pi.smul_apply]
  exact ContinuousMap.ext fun t => smul_comm (p.factor k t)⁻¹ c (toModel u k t)

theorem coeff_zero : ∀ᵐ k ∂mixed, coeff (0 : Ambient F p) k = 0 := by
  unfold coeff
  rw [toModel_zero]
  filter_upwards [Lp.coeFn_zero (Path F p) 1 mixed] with k hk
  rw [hk,Pi.zero_apply]
  exact ContinuousMap.ext fun t => smul_zero _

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
    exact lim_cont (X := Path F p) decode decode_cont k
      (fun n => toModel (x (σ n)) k) (toModel y k) hk
  have hg : ∀ᵐ k ∂mixed, ∀ n, Valid k (coeff (x n) k) (coeff (x n) (-k)) :=
    ae_all_iff.mpr hx
  filter_upwards [hg,hh,ae_neg hh] with k h hk hl
  exact Valid.limit (fun n => h (σ n)) hk hl

abbrev Space (F : Front) (p : Params) := ↥(subspace F p)

instance : CompleteSpace (Space F p) := (closed F p).completeSpace_coe

/-- Choose a representative on all of ℝ. Invalid pairs are set to zero
together. This changes no atom and no member of the L¹ class. -/
def rep (z : Space F p) (k : ℝ) : Path F p := by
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

theorem raw_odd (z : Space F p) (k t : ℝ) :
    WaveSymmetry.sigma F 1 (raw z (-k) t) = raw z k t :=
  (rep_valid z k).odd _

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

theorem density_encode (k : ℝ) (x : Path F p) (f : ℝ → J F)
    (hx : ∀ t : p.I, x t = f (max p.a t)) :
    density k (encode k x) =
      (1+|k|) * slots p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ f p.L k := by
  have hk : 0 ≤ 1+|k| := by positivity
  have hv : p.energy.cost (en F) (encode k x) =
      (1+|k|) * fv p.Q p.a p.T p.h p.r₀ p.ω |k| p.ρ f := by
    rw [Window.cost,fv,Real.mul_iSup_of_nonneg hk]
    apply iSup_congr
    intro t
    change ‖en F (p.factor k t • x t)‖ / weight p.T p.h p.r₀ p.ω t = _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (p.factor_pos k t).le,en_norm,hx,Params.factor,
      mul_assoc,mul_div_assoc]
  have hi (i : Fin 2) : (p.deriv i).cost (proj F i) (encode k x) =
      (1+|k|) * fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ i p.ρ f := by
    rw [Window.cost,fi,Real.mul_iSup_of_nonneg hk]
    apply iSup_congr
    intro t
    change ‖proj F i (p.factor k t • x t)‖ / denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val t = _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (p.factor_pos k t).le,hx,Params.factor,
      mul_assoc,mul_div_assoc]
    rfl
  rw [density,hv,hi,hi,slots]
  ring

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
theorem ofRaw (x : ℝ → Path F p) (f : ℝ → ℝ → J F)
    (hm : AEStronglyMeasurable x mixed)
    (hv : ∀ᵐ k ∂mixed, Valid k (x k) (x (-k)))
    (he : ∀ᵐ k ∂mixed, ∀ t : p.I, x k t = f k (max p.a t))
    (hf : output p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ f p.L < ∞) :
    ∃ z : Space F p, rep z =ᵐ[mixed] x := by
  let y (k : ℝ) := encode k (x k)
  have hy : AEStronglyMeasurable y mixed := meas_cont (X := Path F p) encode encode_cont x hm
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


namespace Params
open StripLinearHigh (analytic analytic_bounds)

variable {Q μ L a T h r₀ ω δ l CΛ : ℝ} {n₆ n₇ : ℕ} {lam B : ℝ → ℝ}

/-- The two-slope radius of §5.7 gives the required path weight on
the entire fixed interval, also to the left of the physical start. -/
def physical (s : EvolutionPhysical.Slab a T Q CΛ l lam B)
    (w : StripLinearSplit.Weights Q μ T h r₀ ω δ n₆ n₇) (hL : 1 ≤ L) (hT : 0 < T) :
    Params where
  Q := Q
  μ := μ
  L := L
  a := a
  T := T
  h := h
  r₀ := r₀
  ω := ω
  δ := δ
  R := l/16
  n₆ := n₆
  n₇ := n₇
  ρ := analytic Q T l
  w := w
  hL := hL
  ha := ⟨(abs_le.mp s.duration).1,s.start_neg.le⟩
  continuous := by unfold analytic; fun_prop
  radius := by
    intro t ht
    have hq : T ≤ Q^2 := by linarith only [(abs_le.mp s.duration).1,s.join.1]
    have hu := analytic_bounds (zero_lt_one.trans_le w.large) hT hq s.frequency ht
    exact ⟨(by linarith only [hu.1,s.frequency]),hu.2⟩

end Params

end Gsqg.LateSpace
