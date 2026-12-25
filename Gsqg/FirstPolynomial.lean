module

public import Gsqg.FirstAnalyticMajorant
public import Gsqg.CompositionSeries
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The polynomial factor of the nonlinear periodic image (st:E1)

A C¹ jet in y depends continuously on the horizontal displacement r
and the source point t. The divided difference of two powers is a
polynomial even when their arguments coincide. We bound it before
inserting the difference of the profiles, so the last factor can still
be measured in the energy norm or in either of the two vertical norms.
-/

noncomputable section
namespace Gsqg.FirstPolynomial
open Set MeasureTheory
open scoped ENNReal Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (Jet coord coordCLM prodCLM)
open GraphDuhamel (constant constant_value constant_norm)
open StarProduct (synth)
open Wiener (star starPow)
open Mixed (first spike)

abbrev Cell (P : ℝ) := Icc (-(P/2)) (P/2)
abbrev J (F : Front) := Jet (both F) 1
abbrev Y (F : Front) (P : ℝ) := ↥(Cell P) × ↥(both F)
abbrev X (F : Front) (P : ℝ) := C(Y F P, J F)

variable {F : Front} {P l : ℝ} {N : ℕ} {hN : 0 < N} {μ : Measure ℝ}

def value (z : Y F P) (y : both F) : X F P →L[ℂ] ℂ :=
  (coordCLM (both F) 1 0 y).comp (ContinuousMap.evalCLM ℂ z)

@[simp] theorem value_apply (z : Y F P) (y : both F) (u : X F P) :
    value z y u = coord (both F) 1 0 (u z) y := rfl

def pair (u v : X F P) : X F P :=
  ⟨fun z => prodCLM (both F) 1 (u z) (v z),
   ((prodCLM (both F) 1).continuous.comp u.continuous).clm_apply v.continuous⟩

set_option maxHeartbeats 600000 in
theorem pair_le (u v : X F P) : ‖pair u v‖ ≤ 3 * ‖u‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  change ‖prodCLM (both F) 1 (u z) (v z)‖ ≤ _
  refine (VerticalJet.norm_prodCLM_le _ _ (u z) (v z)).trans ?_
  rw [show (2:ℝ)^(1+1)-1=3 by norm_num]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm z) (by norm_num))
    (v.norm_coe_le_norm z) (norm_nonneg _) (by positivity)

def prod (F : Front) (P : ℝ) : X F P →L[ℂ] X F P →L[ℂ] X F P :=
  let T := LinearMap.mk₂ ℂ (pair (F := F) (P := P))
    (by intro x y z; ext t : 1; simp [pair, map_add])
    (by intro a x y; ext t : 1; simp [pair, map_smul])
    (by intro x y z; ext t : 1; simp [pair, map_add])
    (by intro a x y; ext t : 1; simp [pair, map_smul])
  T.mkContinuous₂ 3 pair_le

theorem value_prod (z : Y F P) (y : both F) (u v : X F P) :
    value z y (prod F P u v) = value z y u * value z y v :=
  VerticalJet.coordCLM_zero_prod (both F) 1 y (u z) (v z)

def unit (F : Front) (P : ℝ) : X F P :=
  ContinuousMap.const _ (constant F 1)

theorem value_unit (z : Y F P) (y : both F) : value z y (unit F P) = 1 :=
  constant_value 1 y

theorem norm_unit (F : Front) (P : ℝ) : ‖unit F P‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => ?_
  exact (constant_norm (F := F) 1).trans_le (by simp)

section Lattice
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]

theorem measurable_grid (hN : 0 < N) (f : ℝ → ℝ≥0∞) : AEMeasurable f (first N hN) :=
  aemeasurable_sum_measure_iff.mpr fun _ => aemeasurable_dirac

omit [NormedSpace ℂ D] [CompleteSpace D] in
theorem strong_grid (hN : 0 < N) (f : ℝ → D) : AEStronglyMeasurable f (first N hN) :=
  aestronglyMeasurable_sum_measure_iff.mpr fun _ => aestronglyMeasurable_dirac

theorem scale_star (hN : 0 < N) (a b : ℝ≥0∞) (g h : ℝ → ℝ≥0∞) :
    star (first N hN) (fun k => a*g k) (fun k => b*h k) =ᵐ[first N hN]
      fun k => (a*b)*star (first N hN) g h k := by
  apply Mixed.ae_atoms_iff.mpr
  intro i
  dsimp only
  rw [Mixed.firstGrid_apply,FirstAnalyticMajorant.grid_star,FirstAnalyticMajorant.grid_star,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_mul_mul_comm _ _ _ _

omit [CompleteSpace D] in
theorem synth_add {f g : ℝ → D} (hf : Integrable f μ) (hg : Integrable g μ) (x : ℝ) :
    synth μ (f+g) x = synth μ f x + synth μ g x := by
  simp only [synth,Pi.add_apply,smul_add]
  exact integral_add (Push.integrable_phase (S := id) hf measurable_id x)
    (Push.integrable_phase (S := id) hg measurable_id x)

theorem synth_spike (hN : 0 < N) (u : D) (x : ℝ) : synth (first N hN) (spike u) x = u := by
  refine Eq.trans ?_ (Mixed.integral_spike (Mixed.first_zero N hN) _)
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  simp [Mixed.spike_ne _ hk]

end Lattice

section Powers
variable {U V : ℝ → X F P} {b : ℝ → ℝ≥0∞}

/-- A coefficient bound by a convolution power, with its constant
factored out. -/
structure Power (hN : 0 < N) (b : ℝ → ℝ≥0∞) (n : ℕ) (U : ℝ → X F P) : Prop where
  integrable : Integrable U (first N hN)
  bound : ∀ᵐ k ∂first N hN, ‖U k‖ₑ ≤ (12:ℝ≥0∞)^n * starPow (first N hN) b n k

theorem power_zero (hN : 0 < N) (b : ℝ → ℝ≥0∞) :
    Power hN b 0 (spike (unit F P)) := by
  refine ⟨Mixed.integrable_spike (Mixed.first_zero N hN) _,?_⟩
  filter_upwards [CompositionSeries.power_zero (Mixed.first_zero N hN) b] with k hk
  rw [pow_zero, one_mul, ← hk]
  by_cases h : k = 0
  · rw [h,Mixed.spike_zero,Mixed.spike_zero,← ofReal_norm,ENNReal.ofReal_le_one]
    exact norm_unit F P
  rw [Mixed.spike_ne _ h,Mixed.spike_ne _ h,← ofReal_norm,norm_zero, ENNReal.ofReal_zero]

theorem multiply {n : ℕ} (hu : Power hN b n U) (hv : Integrable V (first N hN))
    (hb : ∀ᵐ k ∂first N hN, ‖V k‖ₑ ≤ 2*b k) :
    ∃ W : ℝ → X F P, Integrable W (first N hN) ∧
      (∀ x, synth (first N hN) W x =
        prod F P (synth (first N hN) U x) (synth (first N hN) V x)) ∧
      ∀ᵐ k ∂first N hN, ‖W k‖ₑ ≤ 6*12^n * starPow (first N hN) b (n+1) k := by
  obtain ⟨W,hW,he,hp⟩ := StarProduct.product (Wiener.first_conv_ac N hN) (prod F P)
    hu.integrable hv
  refine ⟨W,hW,he,?_⟩
  let a := fun k => 3 * 12^n * starPow (first N hN) b n k
  let c := fun k => 2 * b k
  have hw := hp (normSeminorm ℝ _) continuous_norm a c (measurable_grid _ _)
    (measurable_grid _ _) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.bound, Measure.quasiMeasurePreserving_snd.ae hb]
        with z hz hw
      change ENNReal.ofReal ‖pair (U z.1) (V z.2)‖ ≤ a z.1 * c z.2
      refine (ENNReal.ofReal_le_ofReal (pair_le _ _)).trans ?_
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
        ofReal_norm,ofReal_norm]
      unfold a c
      rw [mul_assoc 3 (12^n)]
      norm_num
      exact mul_le_mul' (mul_le_mul_right hz _) hw)
  filter_upwards [hw, scale_star hN (3*12^n) 2 (starPow (first N hN) b n) b] with k h₁ h₂
  change ENNReal.ofReal ‖W k‖ ≤ star _ _ _ k at h₁
  rw [ofReal_norm] at h₁
  refine (h₁.trans_eq h₂).trans_eq ?_
  rw [starPow]
  ring

theorem divided (hN : 0 < N)
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hb : ∀ᵐ k ∂first N hN, ‖U k‖ₑ ≤ 2*b k) (hc : ∀ᵐ k ∂first N hN, ‖V k‖ₑ ≤ 2*b k)
    (n : ℕ) :
    ∃ A D : ℝ → X F P, Power hN b n A ∧ Power hN b n D ∧
      ∀ x (z : Y F P) (y : both F),
      let a := value z y (synth (first N hN) U x)
      let v := value z y (synth (first N hN) V x)
      value z y (synth (first N hN) A x) = a^n ∧
      value z y (synth (first N hN) D x) * (a-v) = a^(n+1)-v^(n+1) := by
  induction n with
  | zero =>
    refine ⟨spike (unit F P),spike (unit F P),power_zero hN b,power_zero hN b,?_⟩
    intro x z y a v
    rw [synth_spike, value_unit,pow_zero,pow_one,pow_one,one_mul]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨A,D,ha,hd,he⟩ := ih
    obtain ⟨R,hR,hx,hr⟩ := multiply ha hu hb
    obtain ⟨S,hS,hy,hs⟩ := multiply hd hv hc
    have hsum (k : ℝ) :
        6*12^n * starPow (first N hN) b (n+1) k + 6*12^n * starPow (first N hN) b (n+1) k =
          12^(n+1)*starPow (first N hN) b (n+1) k := by ring
    refine ⟨R,R+S,⟨hR,?_⟩,⟨hR.add hS,?_⟩,?_⟩
    · filter_upwards [hr] with k hk using hk.trans (le_add_right le_rfl |>.trans_eq (hsum k))
    · filter_upwards [hr,hs] with k hk hv
      exact (eNorm_add_le (R k) (S k)).trans ((add_le_add hk hv).trans_eq (hsum k))
    intro x z y a v
    have hw := (he x z y).1
    have hz := (he x z y).2
    rw [synth_add hR hS,hx,hy,map_add,value_prod,value_prod,hw]
    constructor
    · exact (pow_succ a n).symm
    change (_ + _ * v) * (a-v) = a^(n+1+1) - v^(n+1+1)
    dsimp only [a,v]
    linear_combination value z y (synth (first N hN) V x) * hz

end Powers

section Graph

variable {U V : ℝ → J F}

def shift (l k r : ℝ) : ℂ := Complex.exp (↑(-k*l*r) * Complex.I)

theorem shift_norm (l k r : ℝ) : ‖shift l k r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def delta (P l k : ℝ) (u : J F) : X F P :=
  ⟨fun z => u - constant F (shift l k z.1 * coord (both F) 1 0 u z.2), by
    apply continuous_const.sub
    apply (constant F).continuous.comp
    exact (show Continuous (fun z : Y F P => shift l k z.1) by unfold shift; fun_prop).mul
      ((coord (both F) 1 0 u).continuous.comp continuous_snd)⟩

theorem delta_le (P l k : ℝ) (u : J F) : ‖delta P l k u‖ ≤ 2*‖u‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
  change ‖u - constant F _‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [constant_norm,norm_mul,shift_norm,one_mul,two_mul]
  exact add_le_add le_rfl (VerticalJet.norm_coordCLM_le (both F) 1 0 z.2 u)

theorem delta_integrable (hN : 0 < N) (hu : Integrable U (first N hN)) (P l : ℝ) :
    Integrable (fun k => delta P l k (U k)) (first N hN) :=
  (hu.norm.const_mul 2).mono' (strong_grid hN _) (ae_of_all _ fun k => delta_le P l k (U k))

theorem delta_sub (P l k : ℝ) (u v : J F) :
    delta P l k (u-v) = delta P l k u - delta P l k v := by
  ext z : 1
  simp only [delta, map_sub,ContinuousMap.coe_mk,sub_apply,mul_sub]
  abel

theorem small (y : both F) : |(y:ℝ)| ≤ 5/4 := by
  have h := GraphFront.both_small F y.property
  exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

theorem axis_bound (F : Front) : ‖GraphFront.axis F 1‖ ≤ 5/4+1 := by
  rw [VerticalJet.norm_eq_sum, Fin.sum_univ_two]
  refine add_le_add ((ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 5/4)).mpr ?_)
    ((ContinuousMap.norm_le _ zero_le_one).mpr ?_)
  · intro y
    rw [GraphFront.axis,GraphExistence.coord_restrictProfile,Fin.val_zero,
        iteratedDeriv_zero,Complex.norm_real,Real.norm_eq_abs]
    exact small y
  intro y
  rw [GraphFront.axis,GraphExistence.coord_restrictProfile,Fin.val_one,iteratedDeriv_one]
  have h : deriv (fun z : ℝ => (z:ℂ)) y = 1 := by
    simpa using ((hasDerivAt_id' (y:ℝ)).ofReal_comp).deriv
  rw [h,norm_one]

def affine (F : Front) (P : ℝ) : X F P :=
  ⟨fun z => GraphFront.axis F 1 - constant F z.2,
    continuous_const.sub ((constant F).continuous.comp
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd)))⟩

theorem affine_le (F : Front) (P : ℝ) : ‖affine F P‖ ≤ 6 := by
  refine (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 6)).mpr fun z => ?_
  refine (norm_sub_le (GraphFront.axis F 1) (constant F z.2)).trans ?_
  rw [constant_norm,Complex.norm_real,Real.norm_eq_abs]
  linarith [small z.2, axis_bound F]

def graph (P l : ℝ) (U : ℝ → J F) :=
  spike (affine F P) + (fun k => delta P l k (U k))

theorem graph_integrable (hN : 0 < N) (hu : Integrable U (first N hN)) (P l : ℝ) :
    Integrable (graph P l U) (first N hN) :=
  (Mixed.integrable_spike (Mixed.first_zero N hN) _).add (delta_integrable hN hu P l)

def major (U V : ℝ → J F) (k : ℝ) : ℝ≥0∞ := spike 3 k + 2*(‖U k‖ₑ + ‖V k‖ₑ)

set_option maxHeartbeats 600000 in
theorem graph_bound (P l : ℝ) (U V : ℝ → J F) (k : ℝ) :
    ‖graph P l U k‖ₑ ≤ 2*major U V k := by
  have ha : ‖spike (affine F P) k‖ₑ ≤ 2*spike (3:ℝ≥0∞) k := by
    by_cases hk : k = 0
    · rw [hk,Mixed.spike_zero,Mixed.spike_zero,← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (affine_le F P)).trans_eq (by norm_num)
    rw [Mixed.spike_ne _ hk,Mixed.spike_ne _ hk,← ofReal_norm,norm_zero, ENNReal.ofReal_zero,mul_zero]
  have hb : ‖delta P l k (U k)‖ₑ ≤ 2*‖U k‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (delta_le P l k _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
  rw [graph,Pi.add_apply,major,mul_add]
  refine (eNorm_add_le _ _).trans (add_le_add ha (hb.trans ?_))
  exact mul_le_mul_right (le_trans (le_add_right le_rfl)
    (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 2))) _

theorem major_swap (U V : ℝ → J F) : major U V = major V U := by
  ext k
  rw [major,major,add_comm ‖U k‖ₑ]

theorem graph_sub (P l : ℝ) (U V : ℝ → J F) :
    graph P l U - graph P l V = fun k => delta P l k (U k - V k) := by
  ext k : 1
  simp only [graph,Pi.sub_apply,Pi.add_apply,delta_sub,add_sub_add_left_eq_sub]

theorem synth_sub {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f g : ℝ → D} (hf : Integrable f μ) (hg : Integrable g μ) (x : ℝ) :
    synth μ (f-g) x = synth μ f x - synth μ g x := by
  simp only [synth,Pi.sub_apply,smul_sub]
  exact integral_sub (Push.integrable_phase (S := id) hf measurable_id x)
    (Push.integrable_phase (S := id) hg measurable_id x)

def height (μ : Measure ℝ) (U : ℝ → J F) (l x : ℝ) (z : Y F P) (y : both F) :=
  ((y:ℝ):ℂ) - ((z.2:ℝ):ℂ) + (coordCLM (both F) 1 0 y (synth μ U x) -
    coordCLM (both F) 1 0 z.2 (synth μ U (x-l*z.1)))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 60000 in
theorem synth_graph (hN : 0 < N) (hu : Integrable U (first N hN)) (l x : ℝ)
    (z : Y F P) (y : both F) :
    value z y (synth (first N hN) (graph P l U) x) = height (first N hN) U l x z y := by
  have hd := delta_integrable hN hu P l
  rw [graph, synth_add (Mixed.integrable_spike (Mixed.first_zero N hN) _) hd,
    synth_spike,map_add,height]
  refine congrArg₂ (·+·) ?_ ?_
  · change coord _ 1 0 (GraphFront.axis F 1 - constant F z.2) y = _
    rw [map_sub,sub_apply,constant_value,GraphFront.axis,
      GraphExistence.coord_restrictProfile, Fin.val_zero,iteratedDeriv_zero]
  rw [← StarProduct.synth_map (E := X F P) (F := ℂ) (value z y) hd,
    ← StarProduct.synth_map (E := J F) (F := ℂ) (coordCLM (both F) 1 0 y) hu,
    ← StarProduct.synth_map (E := J F) (F := ℂ) (coordCLM (both F) 1 0 z.2) hu]
  unfold synth
  refine Eq.trans ?_ (integral_sub
    (Push.integrable_phase (S := id)
      ((coordCLM (both F) 1 0 y).integrable_comp hu) measurable_id x)
    (Push.integrable_phase (S := id)
      ((coordCLM (both F) 1 0 z.2).integrable_comp hu) measurable_id (x-l*z.1)))
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have he : Complex.exp (↑(k*(x-l*z.1)) * Complex.I) =
      Complex.exp (↑(k*x) * Complex.I) * shift l k z.1 := by
    rw [shift,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [value_apply,delta,ContinuousMap.coe_mk,map_sub,sub_apply,
    constant_value,VerticalJet.coordCLM_apply,smul_eq_mul,he]
  ring

end Graph

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- Fourier representation of the divided power. This is an identity
without a nonvanishing condition on the graph difference. -/
theorem divided_graph (hN : 0 < N) {U V : ℝ → J F}
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (P l : ℝ) (n : ℕ) :
    ∃ D : ℝ → X F P, Power hN (major U V) n D ∧
      ∀ x (z : Y F P) (y : both F),
        value z y (synth (first N hN) D x) *
          value z y (synth (first N hN) (fun k => delta P l k (U k - V k)) x) =
          height (first N hN) U l x z y ^ (n+1) - height (first N hN) V l x z y ^ (n+1) := by
  have hi := graph_integrable hN hu P l
  have hj := graph_integrable hN hv P l
  obtain ⟨_,D,_,hd,he⟩ := divided hN hi hj
    (ae_of_all _ (graph_bound P l U V))
    (ae_of_all _ (fun k => by rw [major_swap]; exact graph_bound P l V U k)) n
  refine ⟨D,hd,fun x z y => ?_⟩
  rw [← graph_sub P l U V, synth_sub hi hj, (value z y).map_sub, ← synth_graph hN hu, ← synth_graph hN hv]
  exact (he x z y).2

end Gsqg.FirstPolynomial
