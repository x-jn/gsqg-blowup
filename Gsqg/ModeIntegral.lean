module

public import Gsqg.ModeLeibniz
public import Gsqg.KernelFubini
public import Gsqg.VerticalJet

@[expose] public section

/-!
# Vertical differentiation of the frequency integral

For §3, (nl:leibf), the original mode and the terms of its top
derivative have independent integrable bounds. On the two intervals
this suffices for integration of the entire derivative array in C^m.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology Interval
open Gsqg.VerticalJet Gsqg.ModeLeibniz
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.ModeIntegral

section Interpolation

variable {E : Set ℝ} {ε h : ℝ}

/-- Even at an endpoint we can take a chord of any length up to ε
without leaving the same interval. -/
theorem chord_Icc {a b x : ℝ} (hh : 0 < h) (hl : 2*h ≤ b-a) (hx : x ∈ Icc a b) :
    ∃ y, uIcc x y ⊆ Icc a b ∧ |y-x| = h := by
  by_cases h' : x + h ≤ b
  · exact ⟨x+h,uIcc_subset_Icc hx ⟨by linarith [hx.1],h'⟩,by simp [abs_of_pos hh]⟩
  · refine ⟨x-h,uIcc_subset_Icc hx ⟨by linarith,by linarith [hx.2]⟩,?_⟩
    rw [show x-h-x = -h by ring,abs_neg,abs_of_pos hh]

theorem chord (hh : 0 < h) (hl : h ≤ ε) (hE : E = profile ε) {x : ℝ} (hx : x ∈ E) :
    ∃ y, uIcc x y ⊆ E ∧ |y-x| = h := by
  subst E
  rcases hx with hx|hx
  · obtain ⟨y,hy,he⟩ := chord_Icc hh (by linarith : 2*h ≤ (1+ε)-(1-ε)) hx
    exact ⟨y,hy.trans subset_union_left,he⟩
  · obtain ⟨y,hy,he⟩ := chord_Icc hh (by linarith : 2*h ≤ (-1+ε)-(-1-ε)) hx
    exact ⟨y,hy.trans subset_union_right,he⟩

variable [CompactSpace E]

theorem bound_rep (f : C(E,ℂ)) {x : ℝ} (hx : x ∈ E) : ‖rep f x‖ ≤ ‖f‖ := by
  rw [rep_of_mem _ hx]
  exact f.norm_coe_le_norm _

/-- Taylor's first-order remainder controlled by the supremum of the
second derivative on the chord. -/
theorem chord_error {f g d : C(E,ℂ)} (hg : Pair E f g) (hd : Pair E g d)
    {x y : ℝ} (hs : uIcc x y ⊆ E) :
    ‖rep f y - rep f x - (y-x) • rep g x‖ ≤ ‖d‖ * |y-x| * |y-x| := by
  let K := uIcc x y
  have hc : Convex ℝ K := convex_Icc ..
  have hx : x ∈ K := left_mem_uIcc
  have hy : y ∈ K := right_mem_uIcc
  have h₀ := hg K hs isCompact_uIcc hc
  have h₁ := hd K hs isCompact_uIcc hc
  have hb (t : ℝ) (ht : t ∈ K) : ‖rep g t - rep g x‖ ≤ ‖d‖ * |y-x| := by
    refine (hc.norm_image_sub_le_of_norm_hasDerivWithin_le h₁
      (fun _ hu => bound_rep d (hs hu)) hx ht).trans ?_
    rw [Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases mem_uIcc.mp ht with ht|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr (ht.1.trans ht.2))]
      linarith [ht.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr (ht.1.trans ht.2))]
      linarith [ht.1]
  have hder (t : ℝ) (ht : t ∈ K) :
      HasDerivWithinAt (fun u => rep f u - (u-x) • rep g x) (rep g t - rep g x) K t := by
    have h := ((hasDerivAt_id' t).sub_const x).smul_const (rep g x)
    simpa only [Pi.sub_def,one_smul] using (h₀ t ht).sub h.hasDerivWithinAt
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hx hy
  simpa only [sub_self,zero_smul,sub_zero,sub_right_comm,Real.norm_eq_abs] using h

/-- A flexible adjacent-derivative estimate, uniform up to the endpoints. -/
theorem neighbor {f g d : C(E,ℂ)} (hg : Pair E f g) (hd : Pair E g d)
    (hE : E = profile ε) (hh : 0 < h) (hl : h ≤ ε) :
    ‖g‖ ≤ 2/h * ‖f‖ + h * ‖d‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  obtain ⟨y,hs,he⟩ := chord hh hl hE x.property
  have hy := hs right_mem_uIcc
  have ht := chord_error hg hd hs
  have h₁ : ‖rep f y - rep f x‖ ≤ ‖f‖ + ‖f‖ :=
    (norm_sub_le ..).trans (add_le_add (bound_rep f hy) (bound_rep f x.property))
  have h₂ := (norm_sub_le (rep f y - rep f x)
    (rep f y - rep f x - (y-(x:ℝ)) • rep g x)).trans (add_le_add h₁ ht)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,he,rep_of_mem _ x.property] at h₂
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hh.ne']
  linarith

variable {m : ℕ}

/-- Interpolation at any adjacent pair of orders. The adjustable
coefficient lets the previous derivative be absorbed. -/
theorem adjacent (hE : E = profile ε) (he : 0 < ε)
    {r : ℕ} (hr : r < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Jet E m,
      ‖component E m r u‖ ≤ C * ‖component E m 0 u‖ + δ * ‖component E m (r+1) u‖ := by
  induction r generalizing δ with
  | zero =>
    exact ⟨1,zero_le_one,fun _ => by rw [one_mul]; exact le_add_of_nonneg_right (by positivity)⟩
  | succ r ih =>
    let h := min ε (δ/2)
    have hh : 0 < h := lt_min he (by positivity)
    obtain ⟨C,hC,hb⟩ := ih (by omega) (δ := h/4) (by positivity)
    refine ⟨4/h*C,by positivity,fun u => ?_⟩
    have h₁ := neighbor (pair_component E m u (by omega : r < m))
      (pair_component E m u hr) hE hh (min_le_left ..)
    have h₂ := mul_le_mul_of_nonneg_left (hb u) (by positivity : 0 ≤ 2/h)
    have h₃ := mul_le_mul_of_nonneg_right (min_le_right ε (δ/2))
      (norm_nonneg (component E m (r+1+1) u))
    have h₄ : 2/h * (h/4) = 1/2 := by field_simp; norm_num
    rw [mul_add, ← mul_assoc (2/h) (h/4), h₄] at h₂
    rw [show 4/h = 2*(2/h) by ring]
    change h * _ ≤ _ at h₃
    linarith only [h₁,h₂,h₃]

/-- Bound any intermediate coordinate by the two endpoint orders. -/
theorem coordinate_bound (hE : E = profile ε) (he : 0 < ε) (r : ℕ) (hr : r ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Jet E m,
      ‖component E m r u‖ ≤ C * (‖component E m 0 u‖ + ‖component E m m u‖) := by
  induction hr using Nat.decreasingInduction with
  | self =>
    exact ⟨1,zero_le_one,fun _ => by rw [one_mul]; exact le_add_of_nonneg_left (norm_nonneg _)⟩
  | of_succ r hr ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := adjacent hE he hr (by norm_num : (0:ℝ) < 1)
    refine ⟨C+D,add_nonneg hC hD,fun u => ?_⟩
    linarith only [hd u, hb u, mul_nonneg hD (norm_nonneg (component E m m u))]

/-- The C^m norm estimate used after (nl:leibf), including all
derivatives in the sum defining the norm in §3.1. -/
theorem interpolation (hE : E = profile ε) (he : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Jet E m,
      ‖u‖ ≤ C * (‖component E m 0 u‖ + ‖component E m m u‖) := by
  choose C hC h using fun r : Fin (m+1) => coordinate_bound hE he r (Nat.le_of_lt_succ r.isLt)
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),fun u => ?_⟩
  rw [norm_eq_sum E m, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by simpa only [component_val] using h i u

end Interpolation

section Endpoints

variable {E : Set ℝ} [CompactSpace E] {ε : ℝ} {m : ℕ}
    {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Endpoint orders determine the entire jet by a continuous inverse.
Consequently strong measurability does not require assumptions on
intermediate derivative integrals. -/
theorem embedding (hE : E = profile ε) (he : 0 < ε) (m : ℕ) :
    Topology.IsEmbedding (fun u : Jet E m => (component E m 0 u, component E m m u)) := by
  obtain ⟨C,hC,hb⟩ := interpolation hE he m
  let F := fun u : Jet E m => (component E m 0 u, component E m m u)
  have hL : AntilipschitzWith ⟨2*C,by positivity⟩ F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    refine (hb (u-v)).trans ?_
    simp only [F, map_sub, Prod.mk_sub_mk, Prod.norm_def]
    set a := ‖component E m 0 u - component E m 0 v‖
    set b := ‖component E m m u - component E m m v‖
    change C * (a+b) ≤ 2*C*max a b
    linarith only [mul_le_mul_of_nonneg_left (le_max_left a b) hC,
      mul_le_mul_of_nonneg_left (le_max_right a b) hC]
  exact hL.isEmbedding ((component E m 0).continuous.prodMk (component E m m).continuous)

/-- Bochner integrability of the C^m-valued coefficient using precisely
the undifferentiated and the top-order bounds. -/
theorem integrable_of_endpoints (hE : E = profile ε) (he : 0 < ε)
    {F : X → Jet E m}
    (h₀ : Integrable (fun x => component E m 0 (F x)) ν)
    (hm : Integrable (fun x => component E m m (F x)) ν) : Integrable F ν := by
  obtain ⟨C,hC,hb⟩ := interpolation hE he m
  refine ((h₀.norm.add hm.norm).const_mul C).mono' ?_ (Eventually.of_forall (fun x => hb (F x)))
  exact (embedding hE he m).aestronglyMeasurable_comp_iff.mp
    (h₀.aestronglyMeasurable.prodMk hm.aestronglyMeasurable)

/-- Componentwise integration including evaluation at a profile point. -/
theorem component_integral {F : X → Jet E m} (hi : Integrable F ν) (r : ℕ) (y : E) :
    component E m r (∫ x, F x ∂ν) y = ∫ x, component E m r (F x) y ∂ν := by
  rw [← (component E m r).integral_comp_comm hi,
    ContinuousMap.integral_apply ((component E m r).integrable_comp hi)]

end Endpoints

section Jets

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem derivative_component (hp : LocalPieces E) (u : Jet E m) {r : ℕ} (hr : r < m)
    {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (rep (component E m r u)) (rep (component E m (r+1) u) y) E y := by
  rw [component_eq E m hr.le, component_eq E m hr]
  exact VerticalJet.deriv E m hp u ⟨r,hr⟩ y hy

/-- Jet coordinates agree with ordinary iterated within-derivatives. -/
theorem component_derivative (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    (u : Jet E m) {r : ℕ} (hr : r ≤ m) :
    EqOn (iteratedDerivWithin r (rep (component E m 0 u)) E) (rep (component E m r u)) E := by
  induction r with
  | zero => simp; exact fun _ _ => rfl
  | succ r ih =>
    intro y hy
    have he := ih (by omega)
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hy)]
    exact (derivative_component hp u hr hy).derivWithin (hu y hy)

theorem contDiff_component (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    (u : Jet E m) : ContDiffOn ℝ m (rep (component E m 0 u)) E := by
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu]
  constructor
  · intro r hr
    refine ContinuousOn.congr ?_ (component_derivative hp hu u hr)
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : E.domRestrict (rep (component E m r u)) = ⇑(component E m r u) := by
      funext t
      exact rep_of_mem _ t.property
    rw [h]
    exact (component E m r u).continuous
  · intro r hr
    exact (show DifferentiableOn ℝ (rep (component E m r u)) E from
      fun _ hy => (derivative_component hp u hr hy).differentiableWithinAt).congr
      (fun _ hy => component_derivative hp hu u hr.le hy)

/-- From a classical C^m profile to the Banach space of derivative
coordinates used by the frequency integral. -/
def pack (hu : UniqueDiffOn ℝ E) {f : ℝ → ℂ} (hf : ContDiffOn ℝ m f E) : Jet E m :=
  let A : Fin (m+1) → C(E,ℂ) := fun i =>
    ⟨E.domRestrict (iteratedDerivWithin i.val f E),
      (hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
        hu).domRestrict⟩
  VerticalJet.mk E m A (by
    intro i y hy
    have he (j : Fin (m+1)) (t : ℝ) (ht : t ∈ E) :
        rep (A j) t = iteratedDerivWithin j.val f E t := by
      rw [rep_of_mem _ ht]
      rfl
    rw [he _ _ hy, Fin.val_succ, iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr i.isLt) hu y hy)
      |>.hasDerivWithinAt.congr (he i.castSucc) (he i.castSucc y hy))

theorem pack_apply (hu : UniqueDiffOn ℝ E) {f : ℝ → ℂ} (hf : ContDiffOn ℝ m f E)
    {r : ℕ} (hr : r ≤ m) (y : E) :
    component E m r (pack hu hf) y = iteratedDerivWithin r f E y := by
  rw [component_eq E m hr]
  rfl

end Jets

open Gsqg.Multilinear (frequencies spectral mode phase)
open Gsqg.CauchyKernel (coefficient)

/-- A common input family for the vertical identity. The mixed
frequency measure is a special case of any σ-finite μ. -/
structure Family (ι : Type*) [Fintype ι] (E : Set ℝ) [CompactSpace E] (m : ℕ) where
  α : ℝ
  c : ℝ
  ε : ℝ
  lambda : ℝ
  χ : ℝ → ℝ
  q : ℝ → ℂ
  A : ι → ℝ → Jet E m
  alpha_pos : 0 < α
  alpha_lt : α < 1
  scale : 0 ≤ lambda
  small : 0 < ε
  upper : ε ≤ 1/10
  shape : E = profile ε
  nonneg : 0 ≤ c
  card : 2 ≤ Fintype.card ι
  order : 1 ≤ m
  cutoff : Measurable χ
  cutoff_bound : ∀ r, |χ r| ≤ 1
  regular : ContDiff ℝ m q
  support : ∀ t ∉ E, q t = 0
  measurable : ∀ i, StronglyMeasurable (A i)

namespace Family

variable {ι : Type*} [Fintype ι] {E : Set ℝ} [CompactSpace E] {m : ℕ}
    (P : Family ι E m)

include P in
theorem pieces : LocalPieces E := by
  rw [P.shape]
  refine localPieces_union isCompact_Icc isCompact_Icc (convex_Icc ..) (convex_Icc ..) ?_
  exact disjoint_left.mpr fun _ hu hv => by
    have h := Multilinear.profile_separation P.upper hu hv
    norm_num at h

include P in
theorem unique : UniqueDiffOn ℝ E := by
  rw [P.shape]
  exact ModeLeibniz.unique P.small

theorem support_iterated {r : ℕ} (hr : r ≤ m) {y : ℝ} (hy : y ∉ E) :
    iteratedDeriv r P.q y = 0 := by
  apply weight_vanishes (ε := P.ε) P.regular _ hr
  · intro hi
    exact hy (P.shape.symm ▸ interior_subset hi)
  · intro t ht
    exact P.support t (by rwa [P.shape])

/-- One tuple of frequencies, with all input regularity supplied
by the derivative arrays. -/
def data (k : ι → ℝ) : ModeLeibniz.Data ι m where
  α := P.α
  c := P.c
  ε := P.ε
  lambda := P.lambda
  χ := P.χ
  k := k
  q := P.q
  g := fun i => rep (component E m 0 (P.A i (k i)))
  alpha_pos := P.alpha_pos
  alpha_lt := P.alpha_lt
  scale := P.scale
  small := P.small
  upper := P.upper
  nonneg := P.nonneg
  card := P.card
  order := P.order
  cutoff := P.cutoff
  cutoff_bound := P.cutoff_bound
  regular := P.regular
  support := fun t ht => P.support t (by rwa [P.shape])
  inputs := fun i => (contDiff_component P.pieces P.unique (P.A i (k i))).mono P.shape.ge

/-- The summand without the combinatorial multiplicity. -/
def term (a : Option ι → ℕ) (x : ℝ) (k : ι → ℝ) (y : ℝ) : ℂ :=
  spectral (coefficient (Fintype.card ι-1) P.α P.c P.χ (iteratedDeriv (a none) P.q) y)
    P.lambda y (fun i t => rep (component E m (a (some i)) (P.A i t))) x k

def base (k : ι → ℝ) := (P.data k).M P.q (P.data k).g

theorem base_eq (x : ℝ) (k : ι → ℝ) (y : ℝ) :
    P.term 0 x k y = phase ((∑ i, k i) * x) * P.base k y := by
  simp only [term, Pi.zero_apply, iteratedDeriv_zero]
  rfl

variable [DecidableEq ι]

theorem regular_base (k : ι → ℝ) : ContDiffOn ℝ m (P.base k) E :=
  ((P.data k).vertical.1).mono P.shape.le

/-- Package the scalar mode and all its derivatives in the Banach space. -/
def coefficientJet (x : ℝ) (k : ι → ℝ) : Jet E m :=
  phase ((∑ i, k i) * x) • pack P.unique (P.regular_base k)

theorem coefficientJet_apply {r : ℕ} (hr : r ≤ m) (x : ℝ) (k : ι → ℝ) (y : E) :
    component E m r (P.coefficientJet x k) y =
      phase ((∑ i, k i) * x) * iteratedDerivWithin r (P.base k) E y := by
  rw [coefficientJet, map_smul, smul_apply, pack_apply _ _ hr]
  rfl

theorem coefficientJet_zero (x : ℝ) (k : ι → ℝ) (y : E) :
    component E m 0 (P.coefficientJet x k) y = P.term 0 x k y := by
  rw [P.coefficientJet_apply (Nat.zero_le m),iteratedDerivWithin_zero,P.base_eq]

/-- Identify every coordinate of the jet with its finite sum of modes.
Crucially, the orders inside the coefficients are relative derivatives
on E, including all endpoints. -/
theorem coefficientJet_leibniz {r : ℕ} (hr : r ≤ m) (x : ℝ) (k : ι → ℝ) (y : E) :
    component E m r (P.coefficientJet x k) y =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) r,
        (Nat.multinomial Finset.univ a : ℂ) * P.term a x k y := by
  rw [P.coefficientJet_apply hr, congrArg (iteratedDerivWithin r (P.base k)) P.shape]
  have hy : (y:ℝ) ∈ profile P.ε := P.shape.le y.property
  have h := (P.data k).vertical.2 r hr y hy
  rw [show iteratedDerivWithin r (P.base k) (profile P.ε) y = _ from h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht (j : Option ι) := (degree_le a j).trans
    ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)
  rw [mul_left_comm]
  apply congrArg (fun z : ℂ => (Nat.multinomial Finset.univ a : ℂ) * z)
  unfold term spectral
  apply congrArg (fun z : ℂ => phase ((∑ i, k i) * x) * z)
  have hh (i : ι) :
      EqOn (iteratedDerivWithin (a (some i)) ((P.data k).g i) (profile P.ε))
        (rep (component E m (a (some i)) (P.A i (k i)))) E := by
    have he := component_derivative P.pieces P.unique (P.A i (k i)) (ht (some i))
    rw [congrArg (iteratedDerivWithin (a (some i)) ((P.data k).g i)) P.shape.symm]
    exact he
  exact ModeContinuity.mode_congr _ P.α P.c P.lambda k P.χ
    (fun _ ht' => P.support_iterated (ht none) ht') hh y.property

variable {μ : Measure ℝ} [SigmaFinite μ]

/-- The domain check at a given derivative distribution, permitting a
different choice of free indices for each term. No mixed integral or
intermediate derivative is assumed to converge. -/
def Domain (μ : Measure ℝ) (a : Option ι → ℕ) : Prop :=
  ∃ s : Finset ι, s.card + 2 = Fintype.card ι ∧
    (∀ i ∈ s, a (some i) < m) ∧
    (∀ i ∉ s, Integrable (fun k => ‖component E m (a (some i)) (P.A i k)‖) μ) ∧
    (∀ i ∈ s, Integrable (fun k => (1+P.lambda*|k|) *
      (‖component E m (a (some i)) (P.A i k)‖ +
       ‖component E m (a (some i)+1) (P.A i k)‖)) μ)

theorem term_integrable (x : ℝ) {a : Option ι → ℕ} (ha : (∑ j, a j) ≤ m)
    (h : P.Domain μ a) :
    ∃ f : (ι → ℝ) → C(E,ℂ), (∀ k y, f k y = P.term a x k y) ∧
      Integrable f (frequencies ι μ) := by
  obtain ⟨s,hs,hd,hf,hw⟩ := h
  have hg : KernelFubini.Geometry E (plus P.ε) (minus P.ε) :=
    KernelFubini.geometry_intervals P.small P.upper rfl rfl P.shape
  have : Nonempty E := ⟨⟨1,P.shape.ge (Or.inl ⟨by linarith [P.small],by linarith [P.small]⟩)⟩⟩
  have hr := (degree_le a none).trans ha
  exact KernelFubini.term_integrable (m := fun _ => m) P.A (fun i => a (some i)) x
    hg hs hd P.scale P.measurable hf hw P.alpha_pos P.alpha_lt P.nonneg P.cutoff P.cutoff_bound
    (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr))
    (fun _ ht => P.support_iterated hr ht)

theorem term_evaluation (x : ℝ) {a : Option ι → ℕ} (ha : (∑ j, a j) ≤ m)
    (h : P.Domain μ a) (y : E) :
    Integrable (fun k => P.term a x k y) (frequencies ι μ) := by
  obtain ⟨f,hf,hi⟩ := P.term_integrable x ha h
  have he : Integrable (fun k => f k y) (frequencies ι μ) :=
    (ContinuousMap.evalCLM ℂ y).integrable_comp hi
  exact he.congr (Eventually.of_forall (fun k => hf k y))

/-- For any order whose summands satisfy the separate domain
conditions, integration of that coordinate is a finite sum of
absolutely convergent integrals of modes. -/
theorem coordinate_integrable (x : ℝ) {r : ℕ} (hr : r ≤ m)
    (h : ∀ a : Option ι → ℕ, (∑ j, a j) = r → P.Domain μ a) :
    Integrable (fun k => component E m r (P.coefficientJet x k)) (frequencies ι μ) := by
  let S := Finset.piAntidiag (Finset.univ : Finset (Option ι)) r
  choose! f hf hi using fun a (ha : a ∈ S) =>
    P.term_integrable x ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)
      (h a (Finset.mem_piAntidiag.mp ha).1)
  have he : (fun k => component E m r (P.coefficientJet x k)) =
      fun k => ∑ a ∈ S, (Nat.multinomial Finset.univ a : ℂ) • f a k := by
    funext k
    ext y
    rw [P.coefficientJet_leibniz hr, sum_apply]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [smul_apply, smul_eq_mul, hf a ha]
  rw [he]
  exact integrable_finsetSum S (f := fun a k => (Nat.multinomial Finset.univ a : ℂ) • f a k)
    fun a ha => (hi a ha).smul (Nat.multinomial Finset.univ a : ℂ)

/-- Strong measurability and absolute integrability of the full
C^m-valued coefficient, assuming only the two endpoint orders. -/
theorem coefficientJet_integrable (x : ℝ)
    (h₀ : P.Domain μ 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → P.Domain μ a) :
    Integrable (P.coefficientJet x) (frequencies ι μ) := by
  refine integrable_of_endpoints P.shape P.small ?_ (P.coordinate_integrable x le_rfl hm)
  obtain ⟨f,hf,hi⟩ := P.term_integrable x (a := 0) (by simp) h₀
  have he : (fun k => component E m 0 (P.coefficientJet x k)) = f := by
    funext k
    ext y
    rw [P.coefficientJet_zero, hf]
  rwa [he]

/-- The differentiated terms of (nl:Dn), with zero giving the original
integral. -/
def form (μ : Measure ℝ) [SigmaFinite μ] (a : Option ι → ℕ) (x y : ℝ) : ℂ :=
  ∫ k, P.term a x k y ∂frequencies ι μ

/-- The vertical identity (nl:leibf), obtained by integrating the
actual modes in C^m(E). The conditions are precisely the original
term and every term of the target order. -/
theorem vertical (x : ℝ)
    (h₀ : P.Domain μ 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → P.Domain μ a) :
    ContDiffOn ℝ m (P.form μ 0 x) E ∧
      ∀ y ∈ E, iteratedDerivWithin m (P.form μ 0 x) E y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) m,
          (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y := by
  have hi := P.coefficientJet_integrable x h₀ hm
  let U := ∫ k, P.coefficientJet x k ∂frequencies ι μ
  have he : EqOn (P.form μ 0 x) (rep (component E m 0 U)) E := by
    intro y hy
    rw [rep_of_mem _ hy]
    unfold U
    rw [component_integral hi]
    exact integral_congr_ae (Eventually.of_forall fun k => (P.coefficientJet_zero x k ⟨y,hy⟩).symm)
  refine ⟨(contDiff_component P.pieces P.unique U).congr (fun _ hy => he hy), ?_⟩
  intro y hy
  rw [iteratedDerivWithin_congr he hy, component_derivative P.pieces P.unique U le_rfl hy,
    rep_of_mem _ hy]
  unfold U
  rw [component_integral hi]
  simp_rw [P.coefficientJet_leibniz le_rfl]
  have hterm (a : Option ι → ℕ) (ha : a ∈ Finset.piAntidiag Finset.univ m) :
      Integrable (fun k => (Nat.multinomial Finset.univ a : ℂ) * P.term a x k y)
        (frequencies ι μ) := by
    have h := (Finset.mem_piAntidiag.mp ha).1
    exact (P.term_evaluation x h.le (hm a h) ⟨y,hy⟩).const_mul _
  rw [integral_finsetSum _ hterm]
  simp_rw [integral_const_mul]
  rfl

end Family



section Horizontal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Set ℝ} [CompactSpace E]
    {n : ι → ℕ} {l : ℝ} {μ : Measure ℝ} [SigmaFinite μ]

/-- The horizontal profile may have a different vertical order in
each slot. In particular the free slots may have order zero. -/
def applied (A : ∀ i, ℝ → Jet E (n i)) (j : ι) (t : ℝ) : ℝ → ℂ :=
  rep (component E (n j) 0 (A j t))

/-- Insert λ∂x into one slot by the Fourier rule for that slot. -/
def insertX (l : ℝ) (A : ∀ i, ℝ → Jet E (n i)) (i j : ι) (t : ℝ) : Jet E (n j) :=
  (if j = i then Complex.I * (l : ℂ) * t else 1) • A j t

omit [Fintype ι] in
theorem insert_measurable {A : ∀ i, ℝ → Jet E (n i)}
    (h : ∀ i, StronglyMeasurable (A i)) (l : ℝ) (i j : ι) :
    StronglyMeasurable (insertX l A i j) := by
  have hc : Continuous (fun t : ℝ => if j = i then Complex.I * (l : ℂ) * t else 1) := by
    by_cases h : j = i <;> simp only [h, ite_true, ite_false] <;> fun_prop
  exact hc.stronglyMeasurable.smul (h j)

/-- Each modified mode equals the original mode multiplied by the
appropriate frequency. -/
theorem insert_mode {K : ℝ × ℝ → ℂ} (A : ∀ i, ℝ → Jet E (n i))
    (i : ι) (k : ι → ℝ) (y : ℝ) :
    mode K l y (applied (insertX l A i)) k =
      Complex.I * (l : ℂ) * k i * mode K l y (applied A) k := by
  unfold mode
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  let D := fun j => applied A j (k j) y -
    phase (-(l * k j * z.1)) * applied A j (k j) (y-z.2)
  let C := fun j => if j = i then Complex.I * (l : ℂ) * k j else 1
  have he (j : ι) :
      applied (insertX l A i) j (k j) y -
        phase (-(l * k j * z.1)) * applied (insertX l A i) j (k j) (y-z.2) = C j * D j := by
    unfold applied insertX C D
    simp only [applied, map_smul, rep_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hC : (∏ j, C j) = Complex.I * (l : ℂ) * k i :=
    Fintype.prod_ite_eq' i (fun j => Complex.I * (l : ℂ) * k j)
  simp_rw [he]
  rw [Finset.prod_mul_distrib,hC]
  unfold D
  ring

theorem insert_derivative (K : ℝ × ℝ → ℂ) (A : ∀ i, ℝ → Jet E (n i))
    (k : ι → ℝ) (y x : ℝ) :
    HasDerivAt (fun u => (l : ℂ) * spectral K l y (applied A) u k)
      (∑ i, spectral K l y (applied (insertX l A i)) x k) x := by
  have hd := (Multilinear.spectral_derivative (K := K) (lambda := l)
    (y := y) (a := applied A) x k).const_mul (l : ℂ)
  rw [Multilinear.spectral_sum] at hd
  have he :
      (∑ i, spectral K l y (applied (insertX l A i)) x k) =
      (l : ℂ) * (Complex.I * (↑(∑ j, k j) : ℂ) * spectral K l y (applied A) x k) := by
    simp only [spectral, insert_mode, ← Finset.mul_sum, ← Finset.sum_mul, Complex.ofReal_sum]
    ring
  rw [he]
  exact hd

omit [SigmaFinite μ] in
/-- Direct spectral version of the horizontal exchange rule. -/
theorem horizontal_exchange {K : ℝ × ℝ → ℂ} (A : ∀ i, ℝ → Jet E (n i))
    (y x : ℝ)
    (h : ∀ u, Integrable (spectral K l y (applied A) u) (frequencies ι μ))
    (hi : ∀ i, Integrable (spectral K l y (applied (insertX l A i)) x) (frequencies ι μ)) :
    HasDerivAt (fun u => (l : ℂ) * ∫ k, spectral K l y (applied A) u k ∂frequencies ι μ)
      (∑ i, ∫ k, spectral K l y (applied (insertX l A i)) x k ∂frequencies ι μ) x := by
  let F := fun u k => (l : ℂ) * spectral K l y (applied A) u k
  let D := fun u k => ∑ i, spectral K l y (applied (insertX l A i)) u k
  have hsum : Integrable (D x) (frequencies ι μ) := integrable_finsetSum _ (fun i _ => hi i)
  have hnorm (u : ℝ) (k : ι → ℝ) : ‖D u k‖ ≤ ‖D x k‖ := by
    unfold D
    simp only [spectral, ← Finset.mul_sum, norm_mul, Multilinear.norm_phase,one_mul,le_refl]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := x) (s := univ) univ_mem
    (Eventually.of_forall fun u => ((h u).const_mul (l:ℂ)).aestronglyMeasurable)
    ((h x).const_mul _) hsum.aestronglyMeasurable
    (Eventually.of_forall fun k u _ => hnorm u k) hsum.norm
    (Eventually.of_forall fun k u _ => insert_derivative (l := l) K A k y u)).2
  unfold F D at hd
  simp_rw [integral_const_mul] at hd
  rw [integral_finsetSum _ (f := fun i => spectral K l y (applied (insertX l A i)) x)
    (fun i _ => hi i)] at hd
  exact hd

variable {Jp Jm : Set ℝ} [Nonempty E] {q : ℝ → ℂ} {χ : ℝ → ℝ} {α c : ℝ}

/-- The exact two-free-slot integrability condition for the horizontal
identity. The two slots need not be the same for different summands. -/
def HorizontalDomain (μ : Measure ℝ) (l : ℝ) (A : ∀ i, ℝ → Jet E (n i)) : Prop :=
  ∃ s : Finset ι, s.card + 2 = Fintype.card ι ∧
    (∀ i ∈ s, 0 < n i) ∧
    (∀ i ∉ s, Integrable (fun k => ‖component E (n i) 0 (A i k)‖) μ) ∧
    (∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (n i) 0 (A i k)‖ + ‖component E (n i) 1 (A i k)‖)) μ)

theorem horizontal_integrability (A : ∀ i, ℝ → Jet E (n i)) (y : E) (x : ℝ)
    (geom : KernelFubini.Geometry E Jp Jm) (hl : 0 ≤ l)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0)
    (hA : ∀ i, StronglyMeasurable (A i)) (h : HorizontalDomain μ l A) :
    Integrable (spectral (coefficient (Fintype.card ι-1) α c χ q y) l y (applied A) x)
      (frequencies ι μ) := by
  obtain ⟨s,hn,hd,hf,hw⟩ := h
  obtain ⟨f,he,hi⟩ := KernelFubini.term_integrable A (fun _ => 0) x geom hn hd hl hA hf hw
    h₀ h₁ hc hχ hχb hq hs
  have hev : Integrable (fun k => f k y) (frequencies ι μ) :=
    (ContinuousMap.evalCLM ℂ y).integrable_comp hi
  exact hev.congr (Eventually.of_forall fun k => he k y)

/-- The horizontal identity of (nl:leibf), including differentiability
of the form before multiplication by the positive scale λ. -/
theorem horizontal (A : ∀ i, ℝ → Jet E (n i)) (y : E) (x : ℝ)
    (geom : KernelFubini.Geometry E Jp Jm) (hl : 0 < l)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0)
    (hA : ∀ i, StronglyMeasurable (A i)) (h : HorizontalDomain μ l A)
    (hi : ∀ i, HorizontalDomain μ l (insertX l A i)) :
    let K := coefficient (Fintype.card ι-1) α c χ q y
    let form := fun u => ∫ k, spectral K l y (applied A) u k ∂frequencies ι μ
    DifferentiableAt ℝ form x ∧ (l : ℂ) * deriv form x =
      ∑ i, ∫ k, spectral K l y (applied (insertX l A i)) x k ∂frequencies ι μ := by
  have hd := horizontal_exchange A y x
    (fun u => horizontal_integrability A y u geom hl.le h₀ h₁ hc hχ hχb hq hs hA h)
    (fun i => horizontal_integrability _ y x geom hl.le h₀ h₁ hc hχ hχb hq hs
      (insert_measurable hA l i) (hi i))
  have hd' := hd.deriv
  rw [deriv_const_mul_field] at hd'
  refine ⟨?_,hd'⟩
  have hne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have H := (hd.const_mul (l : ℂ)⁻¹).differentiableAt
  simpa only [inv_mul_cancel_left₀ hne] using H

end Horizontal

end Gsqg.ModeIntegral
