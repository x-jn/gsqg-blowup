module

public import Gsqg.FirstMass
public import Gsqg.LateContraction
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# The first remainder, Proposition 5.13, Step 4

Each frequency carries the three exact weighted suprema in (st:lin1).
The frequency norm is a sum. The selected graph will be constructed on
a closed real subspace with no horizontal output at zero.
-/

noncomputable section
open Set Filter MeasureTheory
open Gsqg.Weighted (Front both W)
open Gsqg.VerticalJet (Jet coord)
open Gsqg.FirstAnalytic (fv rho)
open Gsqg.FirstLinearSplit (fi)
open Gsqg.FirstLinear (freq)
open Gsqg.FirstMass (p nm Family Scalar Admissible Symmetric Control Small Source)
open Gsqg.StripLinearNorm (discount)
open scoped Topology Gsqg.GraphFront ENNReal NNReal ComplexConjugate

namespace Gsqg.FirstRemainder

set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option synthInstance.maxHeartbeats 120000

structure Scale where
  L : ℝ
  l : ℝ
  m : ℕ
  level : 1 ≤ L
  weight : 0 < l
  grid : 0 < m

namespace Scale
variable (s : Scale)
abbrev T := s.L^40
abbrev μ := s.T⁻¹
abbrev r := (s.L^78)⁻¹
abbrev k (j : ℤ) := p s.m j
abbrev I := Icc (-s.T) (0:ℝ)

theorem pos : 0 < s.L := zero_lt_one.trans_le s.level
theorem time : 0 < s.T := pow_pos s.pos _
theorem small : 0 < s.μ := inv_pos.mpr s.time
theorem radius : 0 < s.r := inv_pos.mpr (pow_pos s.pos _)
theorem kn (j : ℤ) : 0 ≤ s.k j := abs_nonneg _
theorem dn (j : ℤ) : 0 ≤ discount s.L s.μ (s.k j) := by
  have := s.pos
  unfold discount
  split <;> positivity

end Scale

variable {F : Front} {s : Scale}
abbrev J (F : Front) := Jet (both F) 1
abbrev Path (F : Front) (s : Scale) := C(s.I,J F)
abbrev Triple (F : Front) (s : Scale) :=
  WithLp 1 (WithLp 1 (C(s.I,W F) × C(s.I,C(both F,ℂ))) × C(s.I,C(both F,ℂ)))

def extend (u : Path F s) (t : ℝ) : J F :=
  if h : t ∈ s.I then u ⟨t,h⟩ else 0

theorem extend_in (u : Path F s) {t : ℝ} (ht : t ∈ s.I) :
    extend u t = u ⟨t,ht⟩ := dite_eq_left ht

theorem extend_cont (u : Path F s) : ContinuousOn (extend u) s.I := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun t => (extend_in u t.2).symm

section Pack

variable (s : Scale) (j : ℤ)

def amp (d : ℝ) : C(s.I,ℝ) :=
  ⟨fun t => Real.exp (rho s.l s.T t * s.k j) / d, by
    have := FirstAnalytic.continuous_rho s.l s.T
    fun_prop⟩

def slot (j : ℤ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : ℝ) (B : J F →L[ℂ] E) : Path F s →L[ℝ] C(s.I,E) where
  toFun u := amp s j d • (B.restrictScalars ℝ).compLeftContinuous ℝ s.I u
  map_add' u v := by rw [map_add,smul_add]
  map_smul' a u := by
    ext t
    change amp s j d t • (B.restrictScalars ℝ) (a • u t) = a • (amp s j d t • (B.restrictScalars ℝ) (u t))
    rw [map_smul,smul_comm]
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : Path F s × s.I => amp s j d v.2 • B (v.1 v.2))
    exact ((amp s j d).continuous.comp continuous_snd).smul
      (B.continuous.comp (continuous_fst.eval continuous_snd))

theorem slot_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℝ} (hd : 0 < d) (B : J F →L[ℂ] E) (u : Path F s) :
    ‖slot s j d B u‖ = ⨆ t : s.I,
      Real.exp (rho s.l s.T t * s.k j) * ‖B (extend u t)‖ / d := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t => ?_
  change ‖(Real.exp (rho s.l s.T t * s.k j) / d) • B (u t)‖ = _
  rw [extend_in u t.2,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div]

def pair {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] A) (b : E →L[ℝ] B) : E →L[ℝ] WithLp 1 (A × B) :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ A B).symm.toContinuousLinearMap.comp (a.prod b)

theorem pair_norm {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] A) (b : E →L[ℝ] B) (u : E) :
    ‖pair a b u‖ = ‖a u‖ + ‖b u‖ := WithLp.prod_norm_eq_of_L1 _

def d (i : Fin 2) := s.r * (s.μ ^ (3+2*i.val))⁻¹
theorem dp (i : Fin 2) : 0 < d s i := mul_pos s.radius (inv_pos.mpr (pow_pos s.small _))

def pack (j : ℤ) (F : Front) : Path F s →L[ℝ] Triple F s :=
  (1 + s.k j) • pair
    (pair (discount s.L s.μ (s.k j) • slot s j s.r (GraphEnergy.embed F 1))
      (slot (F := F) s j (d s 0) (coord (both F) 1 0)))
    (slot (F := F) s j (d s 1) (coord (both F) 1 1))

theorem triple_norm {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E →L[ℝ] A) (y z : E →L[ℝ] B) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : E) :
    ‖(b • pair (pair (a • x) y) z) u‖ = b * (a * ‖x u‖ + ‖y u‖ + ‖z u‖) := by
  change ‖b • pair (pair (a • x) y) z u‖ = _
  rw [norm_smul,Real.norm_of_nonneg hb,pair_norm,pair_norm]
  change b * (‖a • x u‖ + ‖y u‖ + ‖z u‖) = _
  rw [norm_smul,Real.norm_of_nonneg ha]

set_option maxHeartbeats 2400000 in
theorem pack_norm (u : Path F s) :
    ‖pack s j F u‖ = FirstMass.size s.L s.l (s.k j) (extend u) := by
  have hk := s.kn j
  refine (triple_norm (E := Path F s) (A := C(s.I,W F)) (B := C(s.I,C(both F,ℂ)))
    (slot (F := F) s j s.r (GraphEnergy.embed F 1))
    (slot (F := F) s j (d s 0) (coord (both F) 1 0)) (slot (F := F) s j (d s 1) (coord (both F) 1 1))
    (s.dn j) (show 0 ≤ 1 + s.k j by positivity) u).trans ?_
  have hv : ‖slot s j s.r (GraphEnergy.embed F 1) u‖ = fv s.l s.T (s.k j) s.r (extend u) := by
    refine (slot_norm s j s.radius (GraphEnergy.embed F 1) u).trans ?_
    simp only [fv,GraphEnergy.norm_embed]
  have hi (i : Fin 2) : ‖slot s j (d s i) (coord (both F) 1 i) u‖ =
      fi s.l s.T (s.k j) s.r s.μ i (extend u) :=
    slot_norm s j (dp s i) (coord (both F) 1 i) u
  exact congrArg (fun a => (1+s.k j)*a) (congrArg₂ (·+·) (congrArg₂ (·+·)
    (congrArg (fun a => discount s.L s.μ (s.k j) * a) hv) (hi 0)) (hi 1))

theorem lower (u : Path F s) :
    ‖u‖ ≤ (d s 0 + d s 1) * ‖pack s j F u‖ := by
  have ht (i : Fin 2) (v : s.I) :
      ‖coord (both F) 1 i (u v)‖ ≤ d s i * ‖pack s j F u‖ := by
    have hh := (FirstAnalytic.bounds s.weight s.time v.2).1
    have he := Real.one_le_exp_iff.mpr
      (mul_nonneg (show 0 ≤ rho s.l s.T v from by linarith [s.weight]) (s.kn j))
    have hv := FirstLinearSplit.value_bound (extend_cont u) s.radius s.small s.l (s.k j) i v.2
    rw [extend_in u v.2] at hv
    refine (le_mul_of_one_le_left (norm_nonneg _) he).trans (hv.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (dp s i).le
    rw [pack_norm]
    have hv' := mul_nonneg (s.dn j)
      (FirstLinearSplit.fv_nonneg s.time.le (extend_cont u) s.radius s.l (s.k j))
    have hi := FirstLinearSplit.fi_nonneg s.time.le (extend_cont u) s.radius s.small s.l (s.k j)
    unfold FirstMass.size
    dsimp only
    refine le_trans ?_ (le_mul_of_one_le_left (by linarith [hi 0,hi 1])
      (le_add_of_nonneg_right (s.kn j)))
    fin_cases i
    · exact (le_add_of_nonneg_left hv').trans (le_add_of_nonneg_right (hi 1))
    · exact le_add_of_nonneg_left (add_nonneg hv' (hi 0))
  have := dp s 0
  have := dp s 1
  apply (ContinuousMap.norm_le u (by positivity)).mpr
  intro v
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,add_mul]
  exact add_le_add (ht 0 v) (ht 1 v)

def lowerCost : ℝ≥0 := ⟨d s 0+d s 1, (add_pos (dp s 0) (dp s 1)).le⟩

theorem lower_bound (F : Front) : AntilipschitzWith (lowerCost s) (pack s j F) :=
  (pack s j F).antilipschitz_of_bound (lower s j)

abbrev Fiber (F : Front) := (pack s j F).range

instance completeFiber (F : Front) : CompleteSpace (Fiber s j F) :=
  (lower_bound s j F).completeSpace_range_clm

def encode (F : Front) : Path F s ≃L[ℝ] Fiber s j F :=
  (pack s j F).equivRange (lower_bound s j F).injective
    ((lower_bound s j F).isClosed_range (pack s j F).uniformContinuous)

theorem encode_norm (u : Path F s) :
    ‖encode s j F u‖ = FirstMass.size s.L s.l (s.k j) (extend u) := pack_norm s j u

end Pack

/-- Absolute summability over the actual counting grid. -/
abbrev Ambient (F : Front) (s : Scale) := lp (fun j => Fiber s j F) 1

def value (F : Front) (s : Scale) (j : ℤ) (t : ℝ) : Ambient F s →L[ℝ] J F :=
  if ht : t ∈ s.I then
    (ContinuousMap.evalCLM ℝ (⟨t,ht⟩ : s.I)).comp
      ((encode s j F).symm.toContinuousLinearMap.comp
        (lp.evalCLM ℝ (fun i => Fiber s i F) 1 j))
  else 0

def read (F : Front) (s : Scale) : Ambient F s →ₗ[ℝ] Family F where
  toFun x j t := value F s j t x
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

theorem read_apply (x : Ambient F s) (j : ℤ) :
    read F s x j = extend ((encode s j F).symm (x j)) := by
  funext t
  change value F s j t x = _
  unfold value extend
  split <;> rfl

theorem read_cont (x : Ambient F s) (j : ℤ) : ContinuousOn (read F s x j) s.I := by
  rw [read_apply]
  exact extend_cont _

theorem read_out (x : Ambient F s) (j : ℤ) (t : ℝ) (ht : t ∉ s.I) :
    read F s x j t = 0 := by
  rw [read_apply,extend,dite_eq_right ht]

theorem read_norm (x : Ambient F s) : nm s.L s.l s.m (read F s x) = ENNReal.ofReal ‖x‖ := by
  have hs : Summable (fun j => ‖x j‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using x.memℓp.summable (by simp)
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one]
  refine Eq.trans ?_ (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs).symm
  refine tsum_congr fun j => ?_
  rw [read_apply,← encode_norm,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem read_injective (F : Front) (s : Scale) : Function.Injective (read F s) := by
  intro x y he
  have h := read_norm (x-y)
  rw [map_sub,he,sub_self,← map_zero (read F s),read_norm,norm_zero,ENNReal.ofReal_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ENNReal.ofReal_eq_zero.mp h.symm))

theorem read_exists {g : Family F} (hc : ∀ j, ContinuousOn (g j) s.I)
    (ho : ∀ j t, t ∉ s.I → g j t = 0) (hs : nm s.L s.l s.m g ≠ ∞) :
    ∃ x : Ambient F s, read F s x = g := by
  let u (j : ℤ) : Path F s := ⟨s.I.domRestrict (g j),continuousOn_iff_continuous_domRestrict.mp (hc j)⟩
  have ue (j : ℤ) : extend (u j) = g j := by
    funext t
    by_cases h : t ∈ s.I
    · rw [extend_in _ h]; rfl
    rw [extend,dite_eq_right h,ho j t h]
  let v (j : ℤ) := encode s j F (u j)
  have hs' : Summable (fun j => ‖v j‖) := by
    apply (ENNReal.summable_toReal hs).congr
    intro j
    change (ENNReal.ofReal (FirstMass.size s.L s.l (s.k j) (g j))).toReal = _
    rw [← ue j, ← encode_norm]
    exact ENNReal.toReal_ofReal (norm_nonneg (v j))
  have hv : Memℓp v 1 := memℓp_gen (by simpa only [ENNReal.toReal_one,Real.rpow_one] using hs')
  refine ⟨⟨v,hv⟩,?_⟩
  funext j
  rw [read_apply]
  change extend ((encode s j F).symm (encode s j F (u j))) = g j
  rw [ContinuousLinearEquiv.symm_apply_apply,ue]

def full (F : Front) (s : Scale) (j : ℤ) (t : ℝ) :
    Ambient F s →L[ℝ] Weighted.Pair F :=
  ((GraphEnergy.iota F 1).restrictScalars ℝ).comp (value F s j t)

/-- Real Fourier coefficients, odd simultaneous reflection and zero
output average are pointwise closed real linear equations. -/
def kernel (F : Front) (s : Scale) : Submodule ℝ (Ambient F s) where
  carrier := {x | (∀ t, value F s 0 t x = 0) ∧
    (∀ j : ℤ, 0 < j → ∀ t, value F s (-j) t x =
      GraphNegative.jet (both F) 1 (value F s j t x)) ∧
    ∀ j : ℤ, 0 < j → ∀ t ∈ s.I, GraphSymmetry.reflect F (full F s j t x) = full F s j t x}
  zero_mem' := by
    exact ⟨fun _ => map_zero _,fun _ _ _ => by rw [map_zero,map_zero,map_zero],
      fun _ _ _ _ => by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩
    exact ⟨fun t => by rw [map_add,h₀ t,h₃ t,add_zero],
      fun j hj t => by rw [map_add,h₁ j hj t,h₄ j hj t,map_add,map_add],
      fun j hj t ht => by rw [map_add,map_add,h₂ j hj t ht,h₅ j hj t ht]⟩
  smul_mem' := by
    rintro c x ⟨h₀,h₁,h₂⟩
    exact ⟨fun t => by rw [map_smul,h₀ t,smul_zero],
      fun j hj t => by rw [map_smul,h₁ j hj t,map_smul,map_smul],
      fun j hj t ht => by rw [map_smul,map_smul,h₂ j hj t ht]⟩

theorem kernel_closed (F : Front) (s : Scale) :
    IsClosed (kernel F s : Set (Ambient F s)) := by
  change IsClosed {x : Ambient F s | (∀ t, value F s 0 t x = 0) ∧
    (∀ j : ℤ, 0 < j → ∀ t, value F s (-j) t x =
      GraphNegative.jet (both F) 1 (value F s j t x)) ∧
    ∀ j : ℤ, 0 < j → ∀ t ∈ s.I, GraphSymmetry.reflect F (full F s j t x) = full F s j t x}
  simp only [ofPred_and,ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
    (.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ?_ ?_) (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ ?_))
  all_goals fun_prop

abbrev Space (F : Front) (s : Scale) := ↥(kernel F s)

instance completeSpace (F : Front) (s : Scale) : CompleteSpace (Space F s) :=
  (kernel_closed F s).completeSpace_coe

def data (F : Front) (s : Scale) : Space F s →ₗ[ℝ] Family F :=
  (read F s).comp (kernel F s).subtype

theorem data_nm (x : Space F s) :
    nm s.L s.l s.m (data F s x) = ENNReal.ofReal ‖x‖ := read_norm x.val

theorem data_injective (F : Front) (s : Scale) : Function.Injective (data F s) :=
  fun _ _ h => Subtype.ext (read_injective F s h)

theorem data_mem {x : Space F s} (h : ‖x‖ ≤ (s.L^250)⁻¹) :
    Admissible s.L s.l s.m (data F s x) := by
  obtain ⟨hz,hr,ho⟩ := x.property
  refine ⟨read_cont x.val,read_out x.val,funext hz,fun j hj => funext (hr j hj),?_,?_⟩
  · intro j hj t ht
    rw [← GraphSymmetry.graph_iff,← GraphSymmetry.fixed_iff]
    exact ho j hj t ht
  rw [data_nm]
  exact ENNReal.ofReal_le_ofReal h

theorem data_surj {g : Family F} (h : Admissible s.L s.l s.m g) :
    ∃ x : Space F s, ‖x‖ ≤ (s.L^250)⁻¹ ∧ data F s x = g := by
  obtain ⟨x,hx⟩ := read_exists (s := s) h.cont h.outside (h.ball.trans_lt ENNReal.ofReal_lt_top).ne
  subst g
  have ha : x ∈ kernel F s := by
    refine ⟨congrFun h.zero,fun j hj => congrFun (h.real j hj),?_⟩
    intro j hj t ht
    exact (GraphSymmetry.fixed_iff _ _).mpr
      ((GraphSymmetry.graph_iff _ _ _).mpr (h.odd j hj t ht))
  refine ⟨⟨x,ha⟩,?_,rfl⟩
  have hb := h.ball
  rw [read_norm] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by have := s.pos; positivity)).mp hb


section Selection
open CriticalBand (Thin)
open CriticalWindow (critical)
open FirstLinear (Ready Vertical energy coeff)
open GraphEnergy (iota)

variable {α C Z U D : ℝ} {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
    {N : Family F} {z : Scalar}

structure Selected (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (N : Family F) (z : Scalar) (g : Family F) : Prop where
  cont : ∀ j, ContinuousOn (g j) s.I
  outside : ∀ j t, t ∉ s.I → g j t = 0
  graph : ∀ j, EqOn (fun t => iota F 1 (g j t))
    (energy ha h1 hf s.l (freq s.m j) s.μ s.T (N j) (z j)) s.I

theorem Selected.unique {f g : Family F}
    (h : Selected s ha h1 hf N z f) (h' : Selected s ha h1 hf N z g) : f = g := by
  funext j t
  by_cases ht : t ∈ s.I
  · exact FirstLinear.unique (h.graph j) (h'.graph j) ht
  rw [h.outside _ _ ht,h'.outside _ _ ht]

theorem Selected.zero {g : Family F}
    (h : Selected s ha h1 hf N z g) : g 0 = 0 := by
  funext t
  by_cases ht : t ∈ s.I
  · apply GraphEnergy.iota_injective F 1
    have he := h.graph 0 ht
    simpa [freq,FirstLinear.energy_zero] using he
  exact h.outside _ _ ht

theorem strong_congr {A : ℝ → J F →L[ℝ] J F} {u v b : ℝ → J F}
    (h : GraphExistence.Solves A b (-s.T) 0 (-s.T) (u (-s.T)) u)
    (he : EqOn u v s.I) :
    GraphExistence.Solves A b (-s.T) 0 (-s.T) (v (-s.T)) v := by
  refine ⟨h.1.congr (by rw [uIcc_of_le (neg_nonpos.mpr s.time.le)]; exact he),rfl,?_⟩
  filter_upwards [h.2.2,Measure.ae_ne volume (-s.T),Measure.ae_ne volume (0:ℝ)] with t hd ha hb
  intro ht
  have hn : s.I ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ha)) (lt_of_le_of_ne ht.2 hb)
  rw [← he ht]
  exact (hd ht).congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem hn)

theorem equation_congr {u v : ℝ → J F} {j : ℤ}
    (h : StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T) (fun _ => s.l)
      (fun _ => 0) (N j) (z j) u)
    (he : EqOn u v s.I) :
    StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T) (fun _ => s.l)
      (fun _ => 0) (N j) (z j) v := by
  unfold StripLinearHigh.Equation at *
  by_cases hpos : 0 < freq s.m j
  · rw [ite_eq_left hpos] at h ⊢
    exact strong_congr h he
  rw [ite_eq_right hpos] at h ⊢
  exact strong_congr h he

theorem size_congr {u v : ℝ → J F} (he : EqOn u v s.I) (k : ℝ) :
    FirstMass.size s.L s.l k u = FirstMass.size s.L s.l k v := by
  have h : ∀ t : s.I, u t = v t := fun t => he t.2
  simp only [FirstMass.size,fv,fi,h]

structure Linear (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (C Z U D : ℝ) : Prop where
  ready : Ready ha h1 hf Z C U s.L s.l s.μ s.T
  vertical : Vertical ha h1 F D U s.L s.l s.μ s.T
  positive : 0 ≤ Z

variable (w : Linear s ha h1 hf C Z U D)
include w

theorem selection {V V₀ V₁ : ℤ → ℝ}
    (h : Control s.L s.l s.m N z V V₀ V₁) :
    ∃ g : Family F, Selected s ha h1 hf N z g ∧
      (∀ j : ℤ, j ≠ 0 → StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T)
        (fun _ => s.l) (fun _ => 0) (N j) (z j) (g j)) ∧
      nm s.L s.l s.m g ≤ FirstMass.factor (coeff (critical ha h1 hf 0) C) Z D *
        FirstMass.cost s.L s.m V V₀ V₁ := by
  obtain ⟨f,hf₀,hh⟩ := FirstLinear.lattice w.ready w.vertical s.radius s.grid N z V V₀ V₁
    h.zero h.raw
  let g : Family F := fun j => s.I.indicator (f j)
  have he (j : ℤ) : EqOn (g j) (f j) s.I := fun t ht => indicator_of_mem ht _
  refine ⟨g,⟨fun j => (hh j).2.1.congr (he j),fun _ _ ht => indicator_of_notMem ht _,
    fun j t ht => ?_⟩,fun j hj => equation_congr (N := N) (z := z) ((hh j).1 hj) (he j).symm,?_⟩
  · change iota F 1 (g j t) = _
    rw [he j ht]
    exact (hh j).2.2.1 ht
  have hm : nm s.L s.l s.m g = nm s.L s.l s.m f :=
    tsum_congr fun j => congrArg ENNReal.ofReal (size_congr (he j) _)
  rw [hm]
  let X (j : ℤ) := fv s.l s.T (s.k j) s.r (f j)
  let Y (j : ℤ) := fi s.l s.T (s.k j) s.r s.μ 0 (f j)
  let Y₁ (j : ℤ) := fi s.l s.T (s.k j) s.r s.μ 1 (f j)
  have hz : X 0 = 0 ∧ Y 0 = 0 ∧ Y₁ 0 = 0 := by
    simp only [X,Y,Y₁,hf₀,FirstLinearSplit.fv_zero s.time.le,FirstLinearSplit.fi_zero s.time.le,
      and_self]
  apply StripLinearNorm.st_lin1 (C := coeff (critical ha h1 hf 0) C) (D := D) (X := X)
    (Y := Y) (Z₁ := Y₁) (v := V) (v₀ := V₀) (v₁ := V₁) s.grid s.level w.positive hz
  intro j hj
  have hj' : j ≠ 0 := by
    intro he
    subst j
    simp at hj
  have u := h.raw j hj'
  have hc := (hh j).2.1
  have hb := (hh j).2.2.2
  exact ⟨FirstLinearSplit.fv_nonneg s.time.le hc s.radius _ _,
    FirstLinearSplit.fi_nonneg s.time.le hc s.radius s.small _ _ _,u.v,u.v₀,u.v₁,
    hb.energy,hb.zero,hb.first⟩

theorem estimate {g : Family F} {b : ℝ≥0∞} (hg : Selected s ha h1 hf N z g)
    (h : Small s.L s.l s.m (coeff (critical ha h1 hf 0) C) Z D N z b) :
    nm s.L s.l s.m g ≤ b := by
  obtain ⟨_,_,_,h,hc⟩ := h
  obtain ⟨u,hu,_,hm⟩ := selection w h
  rw [hg.unique hu]
  exact hm.trans hc

theorem sub {N' : Family F} {z' : Scalar} {f g : Family F}
    {V V₀ V₁ V' V₀' V₁' : ℤ → ℝ}
    (h : Control s.L s.l s.m N z V V₀ V₁) (h' : Control s.L s.l s.m N' z' V' V₀' V₁')
    (hf' : Selected s ha h1 hf N z f) (hg : Selected s ha h1 hf N' z' g) :
    Selected s ha h1 hf (N-N') (z-z') (f-g) := by
  refine ⟨fun j => (hf'.cont j).sub (hg.cont j),?_,?_⟩
  · intro j t ht
    rw [Pi.sub_apply,Pi.sub_apply,hf'.outside j t ht,hg.outside j t ht,sub_zero]
  intro j t ht
  change iota F 1 (f j t-g j t) = energy ha h1 hf s.l (freq s.m j) s.μ s.T
    (N j-N' j) (z j-z' j) t
  by_cases hj : j = 0
  · subst j
    simp [freq,FirstLinear.energy_zero,hf'.zero,hg.zero]
  rw [map_sub]
  refine (congrArg₂ (· - ·) (hf'.graph j ht) (hg.graph j ht)).trans ?_
  exact (FirstLinear.energy_sub w.ready ht (h.raw j hj) (h'.raw j hj)).symm

theorem admissible {g : Family F} {V V₀ V₁ : ℤ → ℝ}
    (h : Control s.L s.l s.m N z V V₀ V₁) (hs : Symmetric s.L N z)
    (hg : Selected s ha h1 hf N z g)
    (hb : nm s.L s.l s.m g ≤ ENNReal.ofReal ((s.L^250)⁻¹)) :
    Admissible s.L s.l s.m g := by
  have hp (j : ℤ) (hj : 0 < j) : 0 < freq s.m j :=
    div_pos (by exact_mod_cast hj) (by exact_mod_cast s.grid)
  refine ⟨hg.cont,hg.outside,hg.zero,?_,?_,hb⟩
  · intro j hj
    have hn := hg.graph (-j)
    rw [show freq s.m (-j) = -freq s.m j by simp [freq, neg_div],hs.real j hj,hs.scalar j hj] at hn
    funext t
    by_cases ht : t ∈ s.I
    · exact FirstLinear.graph_conj (hp j hj) (hg.graph j) hn ht
    rw [StripLinearHigh.reflect,hg.outside (-j) t ht,hg.outside j t ht,map_zero]
  intro j hj
  have hh := h.raw j hj.ne'
  rw [p,abs_of_pos (hp j hj)] at hh
  have he := hg.graph j
  rw [energy,ite_eq_right (hp j hj).ne',ite_eq_left (hp j hj)] at he
  exact FirstLinear.odd w.ready (hp j hj) (hh.input s.weight s.time (hp j hj)) he (hs.even j hj)

variable {H : Family F → Family F} {b : Family F → Scalar}

def ball (s : Scale) := (s.L^250)⁻¹

omit w in
theorem ball_pos (s : Scale) : 0 < ball s := inv_pos.mpr (pow_pos s.pos _)

variable (h : Source s.L s.l s.m (coeff (critical ha h1 hf 0) C) Z D H b)
include h

theorem comparison {x y : Space F s} (hx : ‖x‖ ≤ ball s) (hy : ‖y‖ ≤ ball s)
    {u v : Family F}
    (hu : Selected s ha h1 hf (H (data F s x)) (b (data F s x)) u)
    (hv : Selected s ha h1 hf (H (data F s y)) (b (data F s y)) v) :
    nm s.L s.l s.m (u-v) ≤ ENNReal.ofReal (‖x-y‖/4) := by
  have hx' := data_mem hx
  have hy' := data_mem hy
  obtain ⟨_,_,_,hm⟩ := h.controls _ hx'
  obtain ⟨_,_,_,hn⟩ := h.controls _ hy'
  have hs := estimate w (sub w hm hn hu hv) (h.diff _ _ hx' hy')
  rw [← map_sub,data_nm] at hs
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  exact hs

theorem base {u : Family F}
    (hu : Selected s ha h1 hf (H (data F s 0)) (b (data F s 0)) u) :
    nm s.L s.l s.m u ≤ ENNReal.ofReal (ball s/4) := by
  rw [map_zero] at hu
  exact estimate w hu h.base

theorem maps {x : Space F s} (hx : ‖x‖ ≤ ball s) {u : Family F}
    (hu : Selected s ha h1 hf (H (data F s x)) (b (data F s x)) u) :
    Admissible s.L s.l s.m u := by
  have hz : ‖(0 : Space F s)‖ ≤ ball s := by rw [norm_zero]; exact (ball_pos s).le
  obtain ⟨_,_,_,hc⟩ := h.controls _ (data_mem hx)
  obtain ⟨_,_,_,hc'⟩ := h.controls _ (data_mem hz)
  obtain ⟨v,hv,_⟩ := selection w hc'
  have h₀ := base w h hv
  have h₁ := comparison w h hx hz hu hv
  rw [sub_zero] at h₁
  have hsub := sub w hc hc' hu hv
  obtain ⟨p,hp⟩ := read_exists (s := s) hv.cont hv.outside (h₀.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨q,hq⟩ := read_exists (s := s) hsub.cont hsub.outside (h₁.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← hp,read_norm] at h₀
  rw [← hq,read_norm] at h₁
  have hp' := (ENNReal.ofReal_le_ofReal_iff (by have := ball_pos s; positivity)).mp h₀
  have hq' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h₁
  have he : read F s (q+p) = u := by rw [map_add,hp,hq,sub_add_cancel]
  apply admissible w hc (h.symm _ (data_mem hx)) hu
  rw [← he,read_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_add_le q p).trans
    (show ‖q‖+‖p‖ ≤ ball s by linarith [ball_pos s]))

/-- Extend the selection by zero on inputs outside the small ball.
Only the values on that ball are ever constrained by the source bounds. -/
theorem operator :
    ∃ K : Space F s → Space F s, ∀ x : Space F s, ‖x‖ ≤ ball s →
      Selected s ha h1 hf (H (data F s x)) (b (data F s x)) (data F s (K x)) := by
  refine Classical.axiomOfChoice (r := fun x y : Space F s => ‖x‖ ≤ ball s →
    Selected s ha h1 hf (H (data F s x)) (b (data F s x)) (data F s y)) ?_
  intro x
  by_cases hx : ‖x‖ ≤ ball s
  · obtain ⟨_,_,_,hc⟩ := h.controls _ (data_mem hx)
    obtain ⟨u,hu,_⟩ := selection w hc
    obtain ⟨y,_,he⟩ := data_surj (s := s) (maps w h hx hu)
    exact ⟨y,fun _ => he.symm ▸ hu⟩
  exact ⟨0,fun he => (hx he).elim⟩

theorem fixed :
    ∃! x : Family F, Admissible s.L s.l s.m x ∧ Selected s ha h1 hf (H x) (b x) x := by
  obtain ⟨K,hK⟩ := operator w h
  have hz : ‖(0 : Space F s)‖ ≤ ball s := by rw [norm_zero]; exact (ball_pos s).le
  have h₀ := base w h (hK 0 hz)
  rw [data_nm] at h₀
  have hp : ‖K 0‖ ≤ ball s/4 :=
    (ENNReal.ofReal_le_ofReal_iff (by have := ball_pos s; positivity)).mp h₀
  have hd (x y : Space F s) (hx : ‖x‖ ≤ ball s) (hy : ‖y‖ ≤ ball s) :
      ‖K x-K y‖ ≤ ‖x-y‖/4 := by
    have hh := comparison w h hx hy (hK x hx) (hK y hy)
    rw [← map_sub,data_nm] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  obtain ⟨x,⟨hx,he⟩,hu⟩ := LateContraction.exists_unique (ball_pos s).le K hp hd
  have hf' := hK x hx
  rw [he] at hf'
  refine ⟨data F s x,⟨data_mem hx,hf'⟩,?_⟩
  rintro y ⟨hy,hs⟩
  obtain ⟨a,ha',rfl⟩ := data_surj (s := s) hy
  have hh := data_injective F s ((hK a ha').unique hs)
  exact congrArg (data F s) (hu a ⟨ha',hh⟩)

/-- The same fixed point solves the signed graph equation at every
nonzero lattice mode, and its initial correction has finite support. -/
theorem solver :
    ∃! x : Family F, Admissible s.L s.l s.m x ∧ Selected s ha h1 hf (H x) (b x) x ∧
      (Function.support fun j => x j (-s.T)).Finite ∧
      ∀ j : ℤ, j ≠ 0 → StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T)
        (fun _ => s.l) (fun _ => 0) (H x j) (b x j) (x j) := by
  obtain ⟨x,⟨hx,hs⟩,hu⟩ := fixed w h
  obtain ⟨_,_,_,hc⟩ := h.controls _ hx
  obtain ⟨f,hf',he,_⟩ := selection w hc
  refine ⟨x,⟨hx,hs,FirstLinear.finite_trace w.ready s.grid hs.graph,?_⟩,
    fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  exact (hf'.unique hs) ▸ he

omit w h in
/-- Uniform choice of all constants before the first-strip scale.
The remaining input concerns only the nonlinear source on this ball. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ e →
    ∃ C > 0, ∃ U > 0, ∃ D > 0, ∀ κ₂ c A,
    ∀ R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (EvolutionFrozen.branchRate ha h1 hf (le_refl 0)),
    ∀ᶠ L : ℝ in atTop,
      ∃ s : Scale, s.L = L ∧ s.l = R.frequency (L^40)⁻¹ ∧
        s.m = FirstScale.waveCount α L ∧ Linear s ha h1 hf C Z U D := by
  obtain ⟨e,he,Z,hZ,hh⟩ := FirstLinear.uniform ha h1
  refine ⟨e,he,Z,hZ,?_⟩
  intro F hf hF
  obtain ⟨C,hC,U,hU,D,hD,hu⟩ := hh F hf hF
  refine ⟨C,hC,U,hU,D,hD,?_⟩
  intro κ₂ c A R
  filter_upwards [hu κ₂ c A R,eventually_ge_atTop (2:ℝ)] with L hs hL
  have hm := (FirstScale.first_amplitude_pos ha h1 hL hs.1.weight).1
  exact ⟨⟨L,_,_,hs.1.level,hs.1.weight,hm⟩,rfl,rfl,rfl,hs.1,hs.2,hZ.le⟩

end Selection
end Gsqg.FirstRemainder
