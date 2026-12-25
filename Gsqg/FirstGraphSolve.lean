module

public import Gsqg.FirstAdmissible
public import Gsqg.FirstGraphPotential
public import Gsqg.FirstGraphEquation
public import Gsqg.FirstWaveInitial
public import Gsqg.FirstRemainder
public import Gsqg.FirstWaveGrid
public import Gsqg.StripWaveEquation
public import Gsqg.FirstParity

@[expose] public section

/-!
# Synthesis of the first graph, Proposition 5.13, Step 4

The remainder lives on the whole fractional grid. The prescribed wave
uses only the integer subgrid. Analytic weights are used before taking
the supremum over the closed time interval.
-/

noncomputable section
open Set Filter MeasureTheory
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet coord)
open Gsqg.FirstAnalytic (fv rho)
open Gsqg.FirstLinearSplit (fi)
open Gsqg.FirstLinear (freq)
open Gsqg.FirstMass (nm Family Scalar Admissible Control Small Source)
open Gsqg.FirstRemainder (Scale J Selected Linear)
open Gsqg.StripLinearNorm (discount loss)
open Gsqg.Multilinear (phase norm_phase)
open scoped Topology Gsqg.GraphFront ENNReal NNReal ComplexConjugate

namespace Gsqg.FirstGraphSolve

set_option maxHeartbeats 800000
set_option maxRecDepth 2500

variable {F : Front} {s : Scale} {u v : Family F}

/-- A common majorant for every time in the closed interval. -/
def Moments (s : Scale) (u : Family F) : Prop :=
  ∀ n : ℕ, ∃ b : ℤ → ℝ, Summable b ∧ ∀ j : ℤ, ∀ t ∈ s.I,
    |freq s.m j|^n * ‖u j t‖ ≤ b j

theorem Moments.atTime (h : Moments s u) {t} (ht : t ∈ s.I) :
    Summable (fun j => ‖u j t‖) := by
  obtain ⟨b,hb,he⟩ := h 0
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => by simpa only [pow_zero,one_mul] using he j t ht) hb

theorem Moments.add (hu : Moments s u) (hv : Moments s v) : Moments s (u+v) := by
  intro n
  obtain ⟨a,ha,he⟩ := hu n
  obtain ⟨b,hb,hf⟩ := hv n
  refine ⟨a+b,ha.add hb,fun j t ht => ?_⟩
  simp only [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (he j t ht) (hf j t ht)

theorem from_exp {b : ℤ → ℝ} (hb : Summable b)
    (h : ∀ j, ∀ t ∈ s.I, Real.exp (rho s.l s.T t*s.k j) * ‖u j t‖ ≤ b j) :
    Moments s u := by
  let r := s.l/16/2
  have hr : 0 < r := by unfold r; have := s.weight; positivity
  intro n
  refine ⟨_,hb.mul_left ((r^n)⁻¹ * (n.factorial:ℝ)),fun j t ht => ?_⟩
  have hk := s.kn j
  have he : (r * s.k j)^n ≤ (n.factorial : ℝ) * Real.exp (rho s.l s.T t * s.k j) := by
    rw [mul_comm (n.factorial:ℝ),← div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))]
    exact (Real.pow_div_factorial_le_exp _ (mul_nonneg hr.le hk) n).trans
      (Real.exp_monotone (mul_le_mul_of_nonneg_right
        (FirstAnalytic.bounds s.weight s.time ht).1 hk))
  change s.k j ^ n * _ ≤ _
  rw [mul_assoc,le_inv_mul_iff₀ (pow_pos hr n),← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j t ht) (by positivity)

open FirstRemainder (d dp)

theorem coefficient (h : Admissible s.L s.l s.m u) (j : ℤ) {t : ℝ} (ht : t ∈ s.I) :
    Real.exp (rho s.l s.T t*s.k j) * ‖u j t‖ ≤
      (d s 0 + d s 1) * FirstMass.size s.L s.l (s.k j) (u j) := by
  have hi (i : Fin 2) : Real.exp (rho s.l s.T t*s.k j) * ‖coord (both F) 1 i (u j t)‖ ≤
      d s i * FirstMass.size s.L s.l (s.k j) (u j) := by
    have hv := FirstLinearSplit.value_bound (h.cont j) s.radius s.small s.l (s.k j) i ht
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (dp s i).le)
    have hv' := mul_nonneg (s.dn j)
      (FirstLinearSplit.fv_nonneg s.time.le (h.cont j) s.radius s.l (s.k j))
    have hi := FirstLinearSplit.fi_nonneg s.time.le (h.cont j) s.radius s.small s.l (s.k j)
    unfold FirstMass.size
    dsimp only
    refine le_trans ?_ (le_mul_of_one_le_left (by linarith [hi 0,hi 1])
      (le_add_of_nonneg_right (s.kn j)))
    fin_cases i
    · exact (le_add_of_nonneg_left hv').trans (le_add_of_nonneg_right (hi 1))
    · exact le_add_of_nonneg_left (add_nonneg hv' (hi 0))
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,mul_add,add_mul]
  exact add_le_add (hi 0) (hi 1)

def charge (s : Scale) (u : Family F) (j : ℤ) := FirstMass.size s.L s.l (s.k j) (u j)

theorem charge_norm (h : Admissible s.L s.l s.m u) :
    Summable (charge s u) ∧ (∑' j, charge s u j) ≤ (s.L^250)⁻¹ := by
  have hn (j : ℤ) : 0 ≤ charge s u j := by
    have h₀ := FirstLinearSplit.fi_nonneg s.time.le (h.cont j) s.radius s.small s.l (s.k j)
    have h₁ := FirstLinearSplit.fv_nonneg s.time.le (h.cont j) s.radius s.l (s.k j)
    exact mul_nonneg (add_nonneg zero_le_one (s.kn j)) (add_nonneg
      (add_nonneg (mul_nonneg (s.dn j) h₁) (h₀ 0)) (h₀ 1))
  have hb : ∑' j, ENNReal.ofReal (charge s u j) ≤ ENNReal.ofReal ((s.L^250)⁻¹) := h.ball
  have ht := ENNReal.summable_toReal (hb.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : Summable (charge s u) := ht.congr fun j => ENNReal.toReal_ofReal (hn j)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hb
  exact ⟨hs,(ENNReal.ofReal_le_ofReal_iff (by have := s.pos; positivity)).mp hb⟩

theorem analytic (h : Admissible s.L s.l s.m u) : Moments s u :=
  from_exp ((charge_norm h).1.mul_left (d s 0 + d s 1)) fun j _ ht => coefficient h j ht

theorem gap (s : Scale) {j : ℤ} (hj : j ≠ 0) :
    1 / (s.m:ℝ) ≤ min 1 (s.k j) := by
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.grid
  refine le_min ((div_le_iff₀ hm).mpr (by rw [one_mul]; exact_mod_cast s.grid)) ?_
  unfold Scale.k FirstMass.p freq
  rw [abs_div,abs_of_pos hm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hj) hm.le

def assembled (N : Family F) (z : Scalar) : Family F :=
  fun j t => if j = 0 then 0 else N j t + GraphDuhamel.constant F (z j t)

variable {C Z D U α : ℝ} {N : Family F} {b : Scalar}

theorem source_cost {V V₀ V₁ : ℤ → ℝ} (h : Control s.L s.l s.m N b V V₀ V₁)
    (hc : FirstMass.cost s.L s.m V V₀ V₁ ≠ ∞) :
    Summable (fun j => V₀ j + V₁ j) := by
  let a (j : ℤ) := (1+s.k j) * (loss s.L s.μ (s.k j)* V j +
    (s.L^37)⁻¹ * (V₀ j + V₁ j))
  change ∑' j, ENNReal.ofReal (a j) ≠ ∞ at hc
  have hp := s.pos
  have he (j : ℤ) : 0 ≤ V j ∧ 0 ≤ V₀ j ∧ 0 ≤ V₁ j := by
    by_cases hj : j = 0
    · subst j
      simp [h.zero.1,h.zero.2.1,h.zero.2.2]
    exact ⟨(h.raw j hj).v,(h.raw j hj).v₀,(h.raw j hj).v₁⟩
  refine Summable.of_nonneg_of_le (fun j => add_nonneg (he j).2.1 (he j).2.2) ?_
    ((ENNReal.summable_toReal hc).mul_left (s.L^37))
  intro j
  obtain ⟨hv,h₀,h₁⟩ := he j
  have hl : 0 ≤ loss s.L s.μ (s.k j) := by unfold loss; split <;> positivity
  have hk := s.kn j
  have hp' : 0 ≤ a j := by unfold a; positivity
  rw [← inv_mul_le_iff₀ (pow_pos hp 37),ENNReal.toReal_ofReal hp']
  exact (le_add_of_nonneg_left (mul_nonneg hl hv)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (s.kn j)))

theorem assembled_le {V V₀ V₁ : ℤ → ℝ} (h : Control s.L s.l s.m N b V V₀ V₁)
    (j : ℤ) {t : ℝ} (ht : t ∈ s.I) :
    Real.exp (rho s.l s.T t*s.k j) * ‖assembled N b j t‖ ≤
      s.m * (s.r^2*(s.μ^3)⁻¹ + s.r^2*(s.μ^5)⁻¹) * (V₀ j + V₁ j) := by
  by_cases hj : j = 0
  · subst j
    simp [assembled,h.zero.2.1,h.zero.2.2]
  have u := h.raw j hj
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.grid
  have hm' : 1 ≤ (s.m:ℝ) := by exact_mod_cast s.grid
  have hk := (div_le_iff₀' hm).mp (gap s hj)
  have hz : ‖assembled N b j t‖ ≤ s.m * (‖N j t‖ + min 1 (s.k j)*‖b j t‖) := by
    rw [assembled,ite_eq_right hj,mul_add,← mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add
      (le_mul_of_one_le_left (norm_nonneg _) hm') ?_)
    rw [GraphDuhamel.constant_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) hk
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc (s.m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,add_right_comm,mul_add]
  refine (add_le_add (u.zero t ht) (u.first t ht)).trans ?_
  have := u.v₀
  have := u.v₁
  have := s.small
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right u.v₁) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left u.v₀) (by positivity))

theorem small_moments {q : ℝ≥0∞} (h : Small s.L s.l s.m C Z D N b q) (hq : q < ∞) :
    Moments s (assembled N b) := by
  obtain ⟨V,V₀,V₁,h,hb⟩ := h
  have hf : FirstMass.cost s.L s.m V V₀ V₁ ≠ ∞ := by
    intro he
    have hp : FirstMass.factor C Z D ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num)
        (zero_lt_one.trans_le (StripLinearNorm.constant_one _ _ _ one_pos)))).ne'
    rw [he,ENNReal.mul_top hp] at hb
    exact hq.ne (top_unique hb)
  exact from_exp ((source_cost (s := s) h hf).mul_left _)
    (fun j _ ht => assembled_le (s := s) h j ht)

theorem source_moments {H : Family F → Family F} {B : Family F → Scalar}
    (h : Source s.L s.l s.m C Z D H B) (hu : Admissible s.L s.l s.m u) :
    Moments s (assembled (H u) (B u)) := by
  have hz : Admissible s.L s.l s.m (0 : Family F) := by
    simpa only [map_zero] using FirstRemainder.data_mem (s := s) (x := (0 : FirstRemainder.Space F s))
      (by rw [norm_zero]; have := s.pos; positivity)
  have hd := h.diff u 0 hu hz
  rw [sub_zero u] at hd
  have h' := (small_moments (s := s) hd
    (ENNReal.div_lt_top (hu.ball.trans_lt ENNReal.ofReal_lt_top).ne (by norm_num))).add
    (small_moments (s := s) h.base ENNReal.ofReal_lt_top)
  convert h' using 1
  funext j t
  by_cases hj : j = 0
  · simp [assembled,hj]
  simp only [assembled,hj,ite_false,Pi.add_apply,Pi.sub_apply,map_sub]
  abel

open FirstGraphEquation (graph du)

def term (s : Scale) (n : ℕ) (u : Family F) (j : ℤ) (t x : ℝ) : J F :=
  (phase (freq s.m j*x) * (Complex.I * (freq s.m j : ℂ))^n) • u j t

theorem term_norm (s : Scale) (n : ℕ) (u : Family F) (j : ℤ) (t x : ℝ) :
    ‖term s n u j t x‖ = |freq s.m j|^n * ‖u j t‖ := by
  rw [term,norm_smul,norm_mul,norm_phase,one_mul,norm_pow,norm_mul,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem term_deriv (s : Scale) (n : ℕ) (u : Family F) (j : ℤ) (t x : ℝ) :
    HasDerivAt (term s n u j t) (term s (n+1) u j t x) x := by
  have hr := ((hasDerivAt_id' x).const_mul (freq s.m j)).ofReal_comp
  convert (((hr.const_mul Complex.I).cexp.mul_const
    ((Complex.I * (freq s.m j : ℂ))^n)).smul_const (u j t)) using 1
  · rfl
  unfold term phase
  congr 1
  push_cast
  rw [pow_succ]
  ring

theorem term_sum (h : Moments s u) (n : ℕ) {t} (ht : t ∈ s.I) (x : ℝ) :
    Summable (fun j => term s n u j t x) := by
  obtain ⟨a,ha,he⟩ := h n
  exact Summable.of_norm_bounded ha fun j => (term_norm ..).trans_le (he j t ht)

def ContinuousCoeffs (s : Scale) (u : Family F) := ∀ j, ContinuousOn (u j) s.I

theorem horizontal (h : Moments s u) (n : ℕ) {t} (ht : t ∈ s.I) (x : ℝ) :
    HasDerivAt (graph s n u t) (graph s (n+1) u t x) x := by
  obtain ⟨a,ha,he⟩ := h (n+1)
  exact hasDerivAt_tsum (g := fun j => term s n u j t) (g' := fun j => term s (n+1) u j t)
    ha (fun j => term_deriv s n u j t) (fun j _ => (term_norm ..).trans_le (he j t ht))
    (y₀ := 0) (term_sum h n ht 0) x

theorem scaled {X : Type*} [TopologicalSpace X] {I : Set X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : X → ℂ} {v : X → E} (ha : ContinuousOn a I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t => a t • v t) I := ha.smul hv

theorem scaled_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : ℝ → E} (a : ℂ) (hv : ContinuousOn v s.I) :
    ContinuousOn (fun t => a • v t) s.I := scaled continuousOn_const hv

set_option maxHeartbeats 2000000 in
theorem joint (h : Moments s u) (hc : ContinuousCoeffs s u) (n : ℕ) :
    ContinuousOn (fun p : ℝ×ℝ => graph s n u p.1 p.2) (s.I ×ˢ univ) := by
  obtain ⟨a,ha,he⟩ := h n
  change ContinuousOn (fun p : ℝ×ℝ => ∑' j, term s n u j p.1 p.2) _
  refine continuousOn_tsum (s := s.I ×ˢ (univ : Set ℝ)) (f := fun j (p : ℝ×ℝ) => term s n u j p.1 p.2) ?_ ha
    (fun j p hp => (term_norm ..).trans_le (he j _ hp.1))
  intro j
  have hc' : ContinuousOn (fun p : ℝ×ℝ => u j p.1) (s.I ×ˢ univ) :=
    (hc j).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hm : Continuous (fun p : ℝ×ℝ => phase (freq s.m j*p.2) *
      (Complex.I * (freq s.m j : ℂ))^n) := by unfold phase; fun_prop
  exact scaled (I := s.I ×ˢ (univ : Set ℝ)) hm.continuousOn hc'

theorem close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ r ∈ Ioo a b, HasDerivAt f (g r) r) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (g t) (Icc a b) t := by
  have hsub : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  have hl : Tendsto (fun r => deriv f r) (𝓝[Ioo a b] t) (𝓝 (g t)) := by
    apply ((hg t ht).mono hsub).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hd r hr).deriv.symm
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt,← closure_Ioo hab.ne]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (convex_Ioo ..) isOpen_Ioo ?_ ?_
  · rw [closure_Ioo hab.ne]
    exact fun r hr => (hf r hr).mono hsub
  simp only [toSpanSingleton_deriv.symm]
  exact ((StrongDual.smulRightL ℝ ℝ E 1).continuous.tendsto (g t)).comp hl

structure Regular (s : Scale) (u v : Family F) : Prop where
  cont : ∀ n, ContinuousOn (fun p : ℝ×ℝ => graph s n u p.1 p.2) (s.I ×ˢ univ)
  hor : ∀ n t, t ∈ s.I → ∀ x, HasDerivAt (graph s n u t) (graph s (n+1) u t x) x
  time : ∀ n t, t ∈ s.I → ∀ x, HasDerivWithinAt (fun r => graph s n u r x)
    (graph s n v t x) s.I t
  dt : ∀ n, ContinuousOn (fun p : ℝ×ℝ => graph s n v p.1 p.2) (s.I ×ˢ univ)

def Diff (s : Scale) (u v : Family F) :=
  ∀ j, ∀ t ∈ s.I, HasDerivWithinAt (u j) (v j t) s.I t

theorem Diff.cont (hd : Diff s u v) : ContinuousCoeffs s u :=
  fun j t ht => (hd j t ht).continuousWithinAt

theorem regular (h : Moments s u) (h' : Moments s v) (hc : ContinuousCoeffs s v)
    (hd : Diff s u v) : Regular s u v := by
  refine ⟨joint h hd.cont,fun n _ ht x => horizontal h n ht x,?_,joint h' hc⟩
  intro n t ht x
  have hm : MapsTo (fun r => (r,x)) s.I (s.I ×ˢ (univ : Set ℝ)) :=
    fun _ hr => ⟨hr,mem_univ _⟩
  refine close (neg_lt_zero.mpr s.time)
    ((joint h hd.cont n).comp (by fun_prop) hm) ((joint h' hc n).comp (by fun_prop) hm) ?_ ht
  intro r hr
  obtain ⟨a,ha,he⟩ := h' n
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun j t => term s n u j t x) (g' := fun j t => term s n v j t x)
    ha isOpen_Ioo (convex_Ioo (-s.T) 0).isPreconnected ?_ ?_ hr
    (term_sum h n (Ioo_subset_Icc_self hr) x) hr
  · intro j t ht
    exact ((hd j t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).const_smul (phase (freq s.m j*x) *
        (Complex.I * (freq s.m j : ℂ))^n)
  exact fun j _ ht => (term_norm ..).trans_le (he j _ (Ioo_subset_Icc_self ht))

variable {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}

theorem lower (s : Scale) {j : ℤ} (hj : j ≠ 0) :
    s.l / s.m ≤ |s.l * freq s.m j| := by
  rw [abs_mul,abs_of_pos s.weight,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((gap s hj).trans (min_le_right _ _)) s.weight.le

theorem du_moments (ha : 0 < α) (h1 : α < 1) (hu : Moments s u)
    (h₀ : u 0 = 0) (hv : Moments s v) : Moments s (du s ha h1 u v) := by
  intro n
  obtain ⟨a,ha',ha₁⟩ := hu (n+1)
  obtain ⟨b,hb,hb₁⟩ := hv (n+1)
  let c := WaveEndpoint.cost F ha h1 1 (s.l/s.m)
  have hc : 0 ≤ c := WaveEndpoint.cost_nonneg ..
  have hp := s.weight
  refine ⟨_,(ha'.mul_left (c*s.l)).add (hb.mul_left s.l),?_⟩
  intro j t ht
  have hn : ‖WaveResolvent.linear F ha h1 1 (s.l*freq s.m j) (u j t)‖ ≤
      c * (|s.l*freq s.m j| * ‖u j t‖) := by
    by_cases hj : j = 0
    · simp [hj,h₀]
    exact WaveEndpoint.signed_bound F ha h1 1
      (div_pos hp (by exact_mod_cast s.grid)) (lower s hj) _
  rw [du]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hn le_rfl)) (by positivity)).trans ?_
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos hp]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ha₁ j t ht) (mul_nonneg hc hp.le))
    (mul_le_mul_of_nonneg_left (hb₁ j t ht) hp.le))
  exact le_of_eq (by ring)

theorem strong {A : J F →L[ℝ] J F} {f g : ℝ → J F}
    (hf : GraphExistence.Solves (fun _ => A) g (-s.T) 0 (-s.T) (f (-s.T)) f)
    (hc : ContinuousOn g s.I) (t : ℝ) (ht : t ∈ s.I) :
    HasDerivWithinAt f (A (f t) + g t) s.I t := by
  have h₀ := neg_nonpos.mpr s.time.le
  have hs := left_mem_Icc.mpr h₀
  have hm := (GraphExistence.solves_iff_mild continuousOn_const
    (hc.intervalIntegrable_of_Icc h₀) hs).mp hf
  have h := (A.continuous.comp_continuousOn hm.1).add hc
  have hi := (h.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
  have : Fact (t ∈ Icc (-s.T) 0) := ⟨ht⟩
  let : SecondCountableTopologyEither ℝ (J F) := ⟨Or.inl inferInstance⟩
  have hd : HasDerivWithinAt (fun v => f (-s.T) + ∫ r in -s.T..v, A (f r) + g r)
      (A (f t) + g t) (Icc (-s.T) 0) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)).const_add _
  exact hd.congr_of_mem (fun r hr => hm.2 r hr) ht

theorem du_cont (ha : 0 < α) (h1 : α < 1)
    (h : ContinuousCoeffs s u) (hg : ContinuousCoeffs s v) :
    ContinuousCoeffs s (du s ha h1 u v) := by
  intro j
  exact ((WaveResolvent.linear F ha h1 1 (s.l*freq s.m j)).continuous.comp_continuousOn
    (h j)).add (scaled_const (Complex.I * ((s.l*freq s.m j : ℝ):ℂ)) (s := s) (hg j))

theorem signed {j : ℤ} (hj : j ≠ 0)
    (h : StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T) (fun _ => s.l)
      (fun _ => 0) (N j) (b j) (u j))
    (hc : ContinuousOn (fun t => N j t + GraphDuhamel.constant F (b j t)) s.I)
    (t : ℝ) (ht : t ∈ s.I) :
    HasDerivWithinAt (u j) (du s ha h1 u (assembled N b) j t) s.I t := by
  rw [du,assembled,ite_eq_right hj,WaveResolvent.linear]
  rcases lt_or_gt_of_ne (FirstLinear.freq_ne s.grid hj) with hn|hp
  · rw [StripLinearHigh.Equation,ite_eq_right (not_lt.mpr hn.le),abs_of_neg hn,
      mul_neg,Complex.ofReal_neg,neg_mul_neg] at h
    rw [ite_eq_right (not_lt.mpr (mul_neg_of_pos_of_neg s.weight hn).le)]
    exact strong (s := s) h (scaled_const (s := s) (Complex.I * ((s.l*freq s.m j : ℝ):ℂ)) hc) t ht
  rw [StripLinearHigh.Equation,ite_eq_left hp,abs_of_pos hp] at h
  rw [ite_eq_left (mul_pos s.weight hp)]
  exact strong (s := s) (A := GraphFront.graphOperator F ha h1 1 (s.l * freq s.m j) 0)
    (g := fun r => (Complex.I * ((s.l * freq s.m j : ℝ):ℂ)) •
      (N j r + GraphDuhamel.constant F (b j r))) h (scaled_const (s := s) (Complex.I * ((s.l*freq s.m j : ℝ):ℂ)) hc) t ht

def CSource (s : Scale) (N : Family F) (b : Scalar) :=
  ∀ j : ℤ, j ≠ 0 → ContinuousOn (fun t => N j t + GraphDuhamel.constant F (b j t)) s.I

theorem CSource.cont (hc : CSource s N b) : ContinuousCoeffs s (assembled N b) := by
  intro j
  unfold assembled
  by_cases hj : j = 0
  · simp only [hj,ite_true]
    exact continuousOn_const
  simp only [ite_eq_right hj]
  exact hc j hj

structure Dynamics (s : Scale) (ha : 0 < α) (h1 : α < 1) (u v : Family F) : Prop where
  moments : Moments s u
  velocity : Moments s (du s ha h1 u v)
  cont : ContinuousCoeffs s (du s ha h1 u v)
  diff : Diff s u (du s ha h1 u v)

theorem Dynamics.regular (h : Dynamics s ha h1 u v) : Regular s u (du s ha h1 u v) :=
  FirstGraphSolve.regular h.moments h.velocity h.cont h.diff

theorem Dynamics.add {u' v' : Family F} (h : Dynamics s ha h1 u v)
    (h' : Dynamics s ha h1 u' v') : Dynamics s ha h1 (u+u') (v+v') := by
  have he : du s ha h1 (u+u') (v+v') = du s ha h1 u v + du s ha h1 u' v' := by
    funext j t
    simp only [du,Pi.add_apply,map_add,smul_add]
    abel
  constructor
  · exact h.moments.add h'.moments
  · rw [he]
    exact h.velocity.add h'.velocity
  · rw [he]
    exact fun j => (h.cont j).add (h'.cont j)
  rw [he]
  exact fun j t ht => (h.diff j t ht).add (h'.diff j t ht)

variable {H : Family F → Family F} {B : Family F → Scalar}

theorem remainder (hs : Source s.L s.l s.m C Z D H B) (hu : Admissible s.L s.l s.m u)
    (hc : CSource s (H u) (B u))
    (he : ∀ j : ℤ, j ≠ 0 → StripLinearHigh.Equation ha h1 (freq s.m j) (-s.T)
      (fun _ => s.l) (fun _ => 0) (H u j) (B u j) (u j)) :
    Dynamics s ha h1 u (assembled (H u) (B u)) := by
  have hm := analytic (s := s) hu
  refine ⟨hm,du_moments ha h1 hm hu.zero (source_moments hs hu),
    du_cont ha h1 hu.cont hc.cont,?_⟩
  intro j t ht
  by_cases hj : j = 0
  · subst j
    simp only [du,hu.zero,Pi.zero_apply,map_zero,assembled,ite_true,smul_zero,add_zero]
    exact hasDerivWithinAt_const t s.I (0 : J F)
  exact signed hj (he j hj) (hc j hj) t ht

/-- At positive frequency the coefficient at the left endpoint is
literally the scalar times the growing mode in the strictly split
case, and zero otherwise. Conjugacy fixes all negative frequencies. -/
theorem trace {j : ℤ} (hj : 0 < j) (h : Selected s ha h1 hf N b u) :
    let k := freq s.m j
    let P := Dispersion.input ha h1 (le_refl 0) (s.l*k)
    let τ := EvolutionFrozen.branchRate ha h1 hf (le_refl 0) (s.l*k)
    let a := Dispersion.modes F P
    let q := FirstLinear.forcing s.l k (N j) (b j)
    GraphEnergy.iota F 1 (u j (-s.T)) =
      if s.l*s.μ < s.l*k*τ then
        (-(∫ t in -s.T..0, FirstTrace.scalar F P a τ s.T q t)) •
          ModeScale.eigenmode F a τ Complex.I
      else 0 := by
  intro k P τ a q
  have hk : 0 < k := div_pos (by exact_mod_cast hj) (by exact_mod_cast s.grid)
  have hh := h.graph j (left_mem_Icc.mpr (neg_nonpos.mpr s.time.le))
  refine hh.trans ?_
  change FirstLinear.energy ha h1 hf s.l k s.μ s.T (N j) (b j) (-s.T) = _
  rw [FirstLinear.energy,ite_eq_right hk.ne',ite_eq_left hk]
  have hp : P.κ = s.l*k := FirstLinear.input_eq ha h1 s.weight hk
  change EvolutionFrozen.solution F P a τ (s.l*s.μ) s.T q (-s.T) = _
  rw [← hp]
  split
  next hd =>
    rw [EvolutionFrozen.solution,ite_eq_left hd]
    exact FirstTrace.split_initial (EvolutionComparison.strict_mode ha h1 hf
      (x := s.l*k) (le_refl 0) (mul_pos s.weight s.small).le hd) _ _
  next hd => exact FirstTrace.initial_zero (le_of_not_gt hd) _ _ _

section Wave
open StripWave (amplitude amplitude_deriv amplitude_le amplitude_pos)
open WaveCoefficients (Coeff window)
open WaveSummation (series)
open WaveBootstrap (weight)
open FirstWaveInitial (price margin)
open FirstWaveGrid (put extend)

variable {A : Coeff (J F)} {R : ℝ} {he : F.ε ≤ 1/10}

/-- Only the already constructed integer wave enters here. The
coefficient support is the one produced by WaveHigh.Series.support. -/
structure Prescribed (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (R : ℝ) (A : Coeff (J F)) : Prop where
  start : A 0 = 0
  support : ∀ n, Function.support (A n) ⊆ ↑(window n)
  solves : WaveSummation.Solves F he ha h1 s.l s.μ s.weight.le R A
  margin : 2*s.r ≤ R

def a (s : Scale) := amplitude s.L s.l

def wave (s : Scale) (A : Coeff (J F)) : Family F :=
  fun j t => extend (series A (a s t)) (freq s.m j)

def nonlin (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (A : Coeff (J F)) (t : ℝ) (k : ℤ) :=
  ∑' i, WaveSummation.expansion (WaveKernel.matrix F he ha h1 s.l s.weight.le 1 le_rfl)
    (series A (a s t)) k i

def waveSource (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (A : Coeff (J F)) : Family F :=
  fun j t => extend (nonlin s he ha h1 A t) (freq s.m j)

def radial (s : Scale) (A : Coeff (J F)) (k : ℤ) (n : ℕ) (t : ℝ) :=
  (a s t)^n • A n k

def rate (s : Scale) (A : Coeff (J F)) (k : ℤ) (n : ℕ) (t : ℝ) :=
  ((n:ℝ) * (a s t)^n) • A n k

def density (s : Scale) (A : Coeff (J F)) (R : ℝ) (k : ℤ) (n : ℕ) :=
  WaveSummation.joint (weight s.l) A R (n,k)

theorem growth_pos (s : Scale) : 0 < FirstScale.growth s.l s.L := div_pos s.weight s.time

theorem radial_deriv (s : Scale) (A : Coeff (J F)) (k : ℤ) (n : ℕ) (t : ℝ) :
    HasDerivAt (radial s A k n) (FirstScale.growth s.l s.L • rate s A k n t) t := by
  have h : HasDerivAt (a s) (FirstScale.growth s.l s.L * a s t) t := amplitude_deriv _ _ _
  refine (((h.pow n).smul_const (A n k))).congr_deriv ?_
  unfold rate
  rw [smul_smul]
  congr 1
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

theorem powers (s : Scale) (hR : 2*s.r ≤ R)
    (i n : ℕ) {t} (ht : t ∈ s.I) :
    (n:ℝ)^i * a s t ^ n ≤ price 1 i * R^n := by
  have hm := margin (k := (n:ℤ)) (one_pos : (0:ℝ)<1).le
    (amplitude_pos s.pos s.l t).le ((mul_le_mul_of_nonneg_left
      (amplitude_le s.pos s.weight ht.2) (by norm_num : (0:ℝ)≤2)).trans hR) i n
    (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
  simpa only [a,one_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] using hm

variable (p : Prescribed s he ha h1 R A)
include p

theorem Prescribed.pos : 0 < R := (mul_pos (by norm_num) s.radius).trans_le p.margin

theorem Prescribed.total :
    Summable (WaveSummation.joint (weight s.l) A R) ∧
      (∑' q, WaveSummation.joint (weight s.l) A R q) ≤ 1/32 :=
  p.solves.weight_sum R ⟨p.pos.le,le_rfl⟩

theorem Prescribed.density_sum (k : ℤ) : Summable (density s A R k) :=
  p.total.1.prod_symm.prod_factor k

theorem Prescribed.all_sum : Summable (fun k => ∑' n, density s A R k n) :=
  p.total.1.prod_symm.prod

theorem Prescribed.mode (k : ℤ) (n : ℕ) (hn : A n k ≠ 0) :
    |(k:ℝ)| ≤ n := by
  exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp (p.support n hn))

theorem radial_le (i : ℕ) (k : ℤ) (n : ℕ) {t : ℝ} (ht : t ∈ s.I) :
    |(k:ℝ)|^i * ‖radial s A k n t‖ ≤ price 1 i * density s A R k n := by
  by_cases hn : A n k = 0
  · simp [radial,density,WaveSummation.joint,hn]
  have ht' : 0 < a s t := amplitude_pos s.pos _ _
  rw [radial,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,
    density,WaveSummation.joint,← mul_assoc (price 1 i)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (p.mode k n hn) i) (pow_nonneg ht'.le n)).trans
    (powers s p.margin i n ht))
    (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one s.weight.le k))
    (norm_nonneg _) (mul_nonneg (FirstWaveInitial.price_nonneg zero_le_one _) (pow_nonneg p.pos.le _))

theorem rate_le (i : ℕ) (k : ℤ) (n : ℕ) {t : ℝ} (ht : t ∈ s.I) :
    |(k:ℝ)|^i * ‖rate s A k n t‖ ≤ price 1 (i+1) * density s A R k n := by
  by_cases hn : A n k = 0
  · simp [rate,density,WaveSummation.joint,hn]
  have ht' : 0 < a s t := amplitude_pos s.pos _ _
  rw [rate,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,
    density,WaveSummation.joint,← mul_assoc (price 1 (i+1))]
  refine mul_le_mul ?_
    (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one s.weight.le k))
    (norm_nonneg _) (mul_nonneg (FirstWaveInitial.price_nonneg zero_le_one _) (pow_nonneg p.pos.le _))
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (p.mode k n hn) i)
      (Nat.cast_nonneg n)) (pow_nonneg ht'.le n)).trans (by rw [← pow_succ]; exact powers s p.margin _ _ ht)

theorem radial_norm (k : ℤ) {t} (ht : t ∈ s.I) :
    Summable (fun n => ‖radial s A k n t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    simpa only [pow_zero,one_mul] using radial_le p 0 k n ht)
    ((p.density_sum k).mul_left (price 1 0))

theorem rate_norm (k : ℤ) {t} (ht : t ∈ s.I) :
    Summable (fun n => ‖rate s A k n t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    simpa only [pow_zero,one_mul] using rate_le p 0 k n ht)
    ((p.density_sum k).mul_left (price 1 1))

def timeRow (s : Scale) (A : Coeff (J F)) (k : ℤ) (t : ℝ) :=
  FirstScale.growth s.l s.L • ∑' n, rate s A k n t

omit p in
theorem timeRow_eq (k : ℤ) (t : ℝ) :
    timeRow s A k t = ∑' n, FirstScale.growth s.l s.L • rate s A k n t :=
  by rw [timeRow,tsum_const_smul'']

theorem timeRow_bound (i : ℕ) (k : ℤ) {t} (ht : t ∈ s.I) :
    |(k:ℝ)|^i * ‖timeRow s A k t‖ ≤
      (FirstScale.growth s.l s.L * price 1 (i+1)) * ∑' n, density s A R k n := by
  rw [timeRow,norm_smul,Real.norm_of_nonneg (growth_pos s).le,mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (growth_pos s).le
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (rate_norm p k ht))
    (by positivity : 0 ≤ |(k:ℝ)|^i)).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => rate_le p i k n ht)
    ((rate_norm p k ht).mul_left _) ((p.density_sum k).mul_left _)

theorem series_bound (i : ℕ) (k : ℤ) {t} (ht : t ∈ s.I) :
    |(k:ℝ)|^i * ‖series A (a s t) k‖ ≤ price 1 i * ∑' n, density s A R k n := by
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (radial_norm p k ht))
    (by positivity : 0 ≤ |(k:ℝ)|^i)).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => radial_le p i k n ht)
    ((radial_norm p k ht).mul_left _) ((p.density_sum k).mul_left _)

theorem row_c (k : ℤ) : ContinuousOn (timeRow s A k) s.I := by
  refine ContinuousOn.const_smul (g := fun t => ∑' n, rate s A k n t) ?_ (FirstScale.growth s.l s.L)
  refine continuousOn_tsum (f := rate s A k) (fun n => ?_)
    ((p.density_sum k).mul_left (price 1 1))
    (fun n _ ht => by simpa only [pow_zero,one_mul] using rate_le p 0 k n ht)
  unfold rate a amplitude
  fun_prop

theorem series_deriv (k : ℤ) {t} (ht : t ∈ s.I) :
    HasDerivWithinAt (fun r => series A (a s r) k) (timeRow s A k t) s.I t := by
  have hc : ContinuousOn (fun r => series A (a s r) k) s.I := by
    refine continuousOn_tsum (f := radial s A k) (fun n => ?_)
      ((p.density_sum k).mul_left (price 1 0))
      (fun n _ ht => by simpa only [pow_zero,one_mul] using radial_le p 0 k n ht)
    exact (continuous_iff_continuousAt.mpr (fun t => (radial_deriv s A k n t).continuousAt)).continuousOn
  refine close (neg_lt_zero.mpr s.time) hc (row_c p k) ?_ ht
  intro t ht
  rw [timeRow_eq]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := radial s A k) (g' := fun n r => FirstScale.growth s.l s.L • rate s A k n r)
    (((p.density_sum k).mul_left (price 1 1)).mul_left (FirstScale.growth s.l s.L))
    isOpen_Ioo (convex_Ioo (-s.T) 0).isPreconnected (fun n r _ => radial_deriv s A k n r)
    ?_ ht (radial_norm p k (Ioo_subset_Icc_self ht)).of_norm ht
  intro n r hr
  rw [norm_smul,Real.norm_of_nonneg (growth_pos s).le]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [pow_zero,one_mul] using rate_le p 0 k n (Ioo_subset_Icc_self hr))
    (growth_pos s).le

theorem field_eq (k : ℤ) {t} (ht : t ∈ s.I) :
    WaveSummation.field F he ha h1 s.l s.weight.le (series A (a s t)) k = timeRow s A k t := by
  have heq : a s = fun t => s.r * Real.exp (s.l*s.μ*t) := by
    funext r
    simp only [a,amplitude,FirstScale.growth,div_eq_mul_inv]
    rfl
  have hu (r : ℝ) (hr : r ∈ s.I) : s.r * Real.exp (s.l*s.μ*r) ≤ R := by
    rw [← congrFun heq r]
    have hr' : a s r ≤ s.r := amplitude_le s.pos s.weight hr.2
    linarith [s.radius,p.margin]
  have hd := (p.solves.time k s.r t s.radius.le (hu t ht)).mono hu
  simp only [← congrFun heq] at hd
  have hi := uniqueDiffOn_Icc (neg_lt_zero.mpr s.time) t ht
  exact (HasDerivWithinAt.derivWithin hd hi).symm.trans ((series_deriv p k ht).derivWithin hi)

omit p in
theorem put_freq (s : Scale) (k : ℤ) : freq s.m (put s.m k) = k :=
  FirstWaveGrid.at_put s.grid k

omit p in
theorem lift_moments {f : ℝ → ℤ → J F}
    (h : ∀ i : ℕ, ∃ b : ℤ → ℝ, Summable b ∧ ∀ k : ℤ, ∀ t ∈ s.I,
      |(k:ℝ)|^i * ‖f t k‖ ≤ b k) :
    Moments s (fun j t => extend (f t) (freq s.m j)) := by
  intro i
  obtain ⟨b,hb,h⟩ := h i
  refine ⟨fun j => extend b (freq s.m j),?_,?_⟩
  · rw [← (FirstWaveGrid.put_injective s.grid).summable_iff]
    · simpa only [Function.comp_def,put_freq,FirstWaveGrid.extend_int] using hb
    exact fun j hj => FirstWaveGrid.extend_off s.grid b hj
  intro j t ht
  by_cases hj : j ∈ range (put s.m)
  · obtain ⟨k,rfl⟩ := hj
    simpa only [put_freq,FirstWaveGrid.extend_int] using h k t ht
  simp only [show freq s.m j = Mixed.firstGrid s.m s.grid j by rfl,FirstWaveGrid.extend_off s.grid _ hj,
    norm_zero,mul_zero,le_refl]

theorem wave_moments : Moments s (wave s A) := by
  apply lift_moments (f := fun t => series A (a s t))
  exact fun i => ⟨_,p.all_sum.mul_left (price 1 i),fun k _ ht => series_bound p i k ht⟩

def dw (s : Scale) (A : Coeff (J F)) : Family F :=
  fun j t => extend (fun k => timeRow s A k t) (freq s.m j)

theorem dw_moments : Moments s (dw s A) := by
  apply lift_moments (f := fun t k => timeRow s A k t)
  exact fun i => ⟨_,p.all_sum.mul_left (FirstScale.growth s.l s.L * price 1 (i+1)),
    fun k _ ht => timeRow_bound p i k ht⟩

theorem dw_eq (j : ℤ) {t} (ht : t ∈ s.I) :
    du s ha h1 (wave s A) (waveSource s he ha h1 A) j t = dw s A j t := by
  by_cases hj : j ∈ range (put s.m)
  · obtain ⟨k,rfl⟩ := hj
    simp only [du,wave,waveSource,dw,put_freq,FirstWaveGrid.extend_int]
    exact field_eq p k ht
  simp only [du,wave,waveSource,dw,show freq s.m j = Mixed.firstGrid s.m s.grid j by rfl,
    FirstWaveGrid.extend_off s.grid _ hj,map_zero,smul_zero,add_zero]

theorem wave_dynamics : Dynamics s ha h1 (wave s A) (waveSource s he ha h1 A) := by
  refine ⟨wave_moments p,?_,?_,?_⟩
  · intro n
    obtain ⟨b,hb,he⟩ := dw_moments p n
    refine ⟨b,hb,fun j t ht => ?_⟩
    rw [dw_eq p j ht]
    exact he j t ht
  · intro j
    refine ContinuousOn.congr (f := dw s A j) ?_ (fun _ ht => dw_eq p j ht)
    by_cases hj : j ∈ range (put s.m)
    · obtain ⟨k,rfl⟩ := hj
      unfold dw
      simp only [put_freq,FirstWaveGrid.extend_int]
      exact row_c p k
    unfold dw
    simp only [show freq s.m j = Mixed.firstGrid s.m s.grid j by rfl,
      FirstWaveGrid.extend_off s.grid _ hj]
    exact continuousOn_const
  intro j t ht
  rw [dw_eq p j ht]
  by_cases hj : j ∈ range (put s.m)
  · obtain ⟨k,rfl⟩ := hj
    unfold wave dw
    simp only [put_freq,FirstWaveGrid.extend_int]
    exact series_deriv p k ht
  unfold wave dw
  simp only [show freq s.m j = Mixed.firstGrid s.m s.grid j by rfl,
    FirstWaveGrid.extend_off s.grid _ hj]
  exact hasDerivWithinAt_const _ _ _

theorem wave_mass {t} (ht : t ∈ s.I) :
    (∑' j, (1+s.l*s.k j) * ‖wave s A j t‖) ≤ 1/64 := by
  let f (r : ℝ) := (1+s.l*|r|) * ‖extend (series A (a s t)) r‖
  have he (r : ℝ) (hr : r ∉ range Mixed.integers) : f r = 0 := by
    simp only [f,FirstWaveGrid.extend_out _ hr,norm_zero,mul_zero]
  change (∑' j, f (Mixed.firstGrid s.m s.grid j)) ≤ _
  rw [FirstWaveGrid.tsum_grid s.grid he]
  have hb (k : ℤ) : f k ≤ 1/2 * ∑' n, density s A R k n := by
    rw [show f k = weight s.l k * ‖series A (a s t) k‖ by
      unfold f; rw [FirstWaveGrid.extend_int]; rfl]
    have hw := zero_le_one.trans (WaveSummation.weight_one s.weight.le k)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (radial_norm p k ht)) hw).trans ?_
    rw [← tsum_mul_left,← tsum_mul_left]
    refine Summable.tsum_le_tsum ?_ ((radial_norm p k ht).mul_left _) ((p.density_sum k).mul_left _)
    intro n
    cases n with
    | zero => simp [radial,p.start,density,WaveSummation.joint]
    | succ n =>
      have ht' : 0 ≤ a s t := (amplitude_pos s.pos _ _).le
      have hq : a s t ≤ s.r := amplitude_le s.pos s.weight ht.2
      have hr : a s t ≤ 1/2*R := by linarith [p.margin]
      have hh : (a s t)^(n+1) ≤ 1/2 * R^(n+1) := by
        rw [pow_succ',pow_succ' R,← mul_assoc]
        exact mul_le_mul hr (pow_le_pow_left₀ ht' (by linarith [p.pos]) _)
          (pow_nonneg ht' n) (by have := p.pos; positivity)
      rw [radial,norm_smul,Real.norm_of_nonneg (pow_nonneg ht' _),
        density,WaveSummation.joint,mul_left_comm,← mul_assoc (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_right hh (mul_nonneg hw (norm_nonneg _))

  have hn (k : ℤ) : 0 ≤ f k := by unfold f; have := s.weight; positivity
  have hs := p.all_sum.mul_left (1/2:ℝ)
  refine ((Summable.of_nonneg_of_le hn hb hs).tsum_le_tsum hb hs).trans ?_
  rw [tsum_mul_left]
  have hsum : (∑' k, ∑' n, density s A R k n) =
      ∑' w, WaveSummation.joint (weight s.l) A R w :=
    p.total.1.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm ℤ ℕ).tsum_eq _)
  rw [hsum]
  linarith [p.total.2]

end Wave
end Gsqg.FirstGraphSolve
