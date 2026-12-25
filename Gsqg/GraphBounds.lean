module

public import Gsqg.GraphExistence

@[expose] public section

/-!
# Graph bounds in the actual C^m(E) space of Lemma 4.7

This file works directly with the jets of the solution. No extension of f
through a gap or across an endpoint is used. The only global derivative
needed is that of the product pf, whose zero extension is proved C^m.
-/

noncomputable section

open MeasureTheory Set Filter
open Gsqg.GraphExistence Gsqg.VerticalJet
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphBounds

variable {E : Set ℝ} [CompactSpace E] {m n : ℕ}

section FlatExtension

variable {u : Jet E m} (hE : LocalPieces E) (hu : Flat u)

include hu in
theorem flat_component (hn : n ≤ m) :
    Continuous (rep (component E m n u)) := by
  rw [component_eq E m hn]
  exact rep_continuous (isCompact_iff_compactSpace.mpr inferInstance).isClosed _ (hu _)

include hE hu in
theorem flat_derivative (hn : n < m) (x : ℝ) :
    HasDerivAt (rep (component E m n u)) (rep (component E m (n+1) u) x) x := by
  rw [component_eq E m hn.le, component_eq E m hn]
  exact rep_derivative (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    (VerticalJet.deriv E m hE u ⟨n,hn⟩) (hu _) (hu _) x

include hE hu in
theorem flat_iterated (hn : n ≤ m) :
    iteratedDeriv n (rep (coord E m 0 u)) = rep (component E m n u) := by
  induction n with
  | zero => rw [iteratedDeriv_zero, component_eq E m (Nat.zero_le _)]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (Nat.le_of_lt hn)]
    exact funext fun x => (flat_derivative hE hu hn x).deriv

include hE hu in
/-- The zero extension has the claimed global regularity, including at
all endpoints. -/
theorem flat_contDiff : ContDiff ℝ m (rep (coord E m 0 u)) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  constructor
  · intro n hn
    rw [flat_iterated hE hu hn]
    exact flat_component hu hn
  · intro n hn x
    rw [flat_iterated hE hu hn.le]
    exact (flat_derivative hE hu hn x).differentiableAt

theorem support_rep (f : C(E,ℂ)) : tsupport (rep f) ⊆ E :=
  closure_minimal (fun _ hx => by_contra fun hn => hx (rep_out f hn))
    (isCompact_iff_compactSpace.mpr inferInstance).isClosed

include hE hu in
theorem shift_derivative (hn : n < m) (hsub : E ⊆ Icc (-5/4) (5/4))
    (G : C(ℝ,ℂ)) {K : ℝ → ℂ} (hK : ∀ v, v ≠ 0 → HasDerivAt G (K v) v)
    (hint : IntegrableOn K Window) (y : E) :
    Graph.graphConvolution G (rep (component E m (n+1) u)) y =
      ∫ v in Window, K v * rep (component E m n u) (y-v) := by
  have hc := (flat_contDiff hE hu).of_le (Nat.cast_le.mpr (show n+1 ≤ m from hn))
  have h := Graph.differentiated_convolution n G.continuous hK hint
    ((support_rep _).trans hsub) hc (hsub y.property)
  rw [Graph.convolution_jet _ G.continuous (rep_hasCompactSupport _) hc,
    flat_iterated hE hu hn, flat_iterated hE hu hn.le] at h
  exact h

end FlatExtension

section Product

theorem product_component (u f : Jet E m) (hn : n ≤ m) (y : E) :
    component E m n (prodCLM E m u f) y =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) *
        component E m (n-j) u y * component E m j f y := by
  rw [component_eq E m hn, coord_prod, sum_apply, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj', Nat.choose_symm hj',
    smul_apply, mul_apply, smul_eq_mul, mul_assoc]

theorem product_bound {P B : ℝ} (p f : Jet E m) (hn : n ≤ m) (y : E)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hp : ∀ i ≤ n, ‖component E m i p y‖ ≤ P)
    (hf : ∀ i ≤ n, ‖component E m i f y‖ ≤ B) :
    ‖component E m n (prodCLM E m p f) y‖ ≤ 2^n * P * B := by
  rw [product_component _ _ hn]
  exact Graph.leibniz_bound n (n+1) le_rfl (u := fun j => component E m j p y)
    (f := fun j => component E m j f y) hP hB
    (fun _ _ => hp _ (Nat.sub_le _ _)) (fun _ hj => hf _ (Nat.le_of_lt_succ hj))

/-- The order n term cancels exactly. No bound on the undifferentiated
drift nor the top derivative of f enters the estimate. -/
theorem drift_bound {A B : ℝ} (U f : Jet E m) (hn : n ≤ m) (y : E)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ i ≤ n, 0 < i → ‖component E m i U y‖ ≤ A)
    (hf : ∀ i < n, ‖component E m i f y‖ ≤ B) :
    ‖component E m n (prodCLM E m U f) y - coord E m 0 U y * component E m n f y‖ ≤
      2^n * A * B := by
  rw [product_component _ _ hn, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    component_eq E m (Nat.zero_le m), show (⟨0,Nat.zero_lt_succ m⟩ : Fin (m+1)) = 0 from rfl,
    add_sub_cancel_right]
  exact Graph.leibniz_bound n n (Nat.le_succ _)
    (u := fun j => component E m j U y) (f := fun j => component E m j f y) hA hB
    (fun _ hj => hU _ (Nat.sub_le _ _) (Nat.sub_pos_of_lt hj)) hf

end Product

section Residual

/-- The graph field after extracting the diagonal phase at order i. -/
def residual (κ : ℝ) (G : C(ℝ,ℂ)) (p U f : Jet E m) (i : ℕ) (y : E) : ℂ :=
  Complex.I * (κ : ℂ) *
    (Graph.graphConvolution G (rep (component E m i (prodCLM E m p f))) y -
      (component E m i (prodCLM E m U f) y - coord E m 0 U y * component E m i f y))

/-- The signed profile ψ = jφ is used in the norm, so that p = φψ.
Its modulus agrees with that of φ on the faces. -/
def weightedNorm (ψ : ℝ → ℂ) (f : Jet E m) : ℝ :=
  Real.sqrt (∫ z, ‖ψ z * rep (coord E m 0 f) z‖ ^ 2)

theorem rep_norm (f : Jet E m) (z : ℝ) :
    ‖rep (coord E m 0 f) z‖ ≤ ‖f‖ := by
  by_cases hz : z ∈ E
  · rw [rep_of_mem _ hz]
    exact norm_coordCLM_le E m 0 _ _
  rw [rep_out _ hz, norm_zero]
  exact norm_nonneg _

theorem weighted_mem {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) (f : Jet E m) :
    MemLp (ψ * rep (coord E m 0 f)) 2 volume := by
  refine hψ.of_le_mul (c := ‖f‖) (hψ.aestronglyMeasurable.mul
    (rep_integrable _).aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (rep_norm _ _) (norm_nonneg _)

theorem weighted_continuousOn {ψ : ℝ → ℂ} {a b : ℝ} {f : ℝ → Jet E m}
    (hψ : MemLp ψ 2 volume) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => weightedNorm ψ (f t)) (Icc a b) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hψ' : Integrable (fun z => ‖ψ z‖^2) := by
    apply MemLp.integrable_norm_pow _ (by norm_num)
    simpa using hψ
  unfold weightedNorm
  apply ContinuousOn.sqrt
  refine continuousOn_of_dominated (bound := fun z => ‖ψ z‖^2 * B^2)
    (fun t _ => by
      have h := (weighted_mem hψ (f t)).aestronglyMeasurable.norm
      simp only [sq]
      exact h.mul h)
    (fun t ht => .of_forall fun z => ?_) (hψ'.mul_const _) (.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((rep_norm _ _).trans (hB t ht)) _) (sq_nonneg _)
  · by_cases hz : z ∈ E
    · simp only [rep_of_mem _ hz]
      exact (continuousOn_const.mul
        ((coordCLM E m 0 ⟨z,hz⟩).continuous.comp_continuousOn hf)).norm.pow _
    · simp only [rep_out _ hz]
      exact continuousOn_const

theorem residual_zero (G : C(ℝ,ℂ)) (p U f : Jet E m) {φ ψ : ℝ → ℂ}
    {g κ α : ℝ} (hg : 0 ≤ g) (hκ : 0 < κ)
    (hG : ∀ v, ‖G v‖ ≤ g * κ ^ (α-1))
    (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume)
    (hmass : ∫ z, ‖φ z‖ ^ 2 = 2) (hp : rep (coord E m 0 p) = φ * ψ) (y : E) :
    ‖residual κ G p U f 0 y‖ ≤ g * Real.sqrt 2 * κ ^ α * weightedNorm ψ f := by
  have h₀ : component E m 0 = coord E m 0 := component_eq E m (Nat.zero_le _)
  simp only [residual, h₀, coord_zero_prod, rep_mul, mul_apply, sub_self, sub_zero]
  exact Graph.graph_zeroth_estimate y hg hκ G.continuous hG hφ (weighted_mem hψ f)
    hmass (by rw [hp, mul_assoc]; rfl)

theorem residual_succ {p : Jet E m} (U f : Jet E m) (hn : n < m)
    (hE : LocalPieces E) (hsub : E ⊆ Icc (-5/4) (5/4)) (hp : Flat p)
    {A B L κ : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ i ≤ n+1, 0 < i → ∀ y : E, ‖component E m i U y‖ ≤ A)
    (hf : ∀ i ≤ n, ‖component E m i f‖ ≤ B)
    (G : C(ℝ,ℂ)) {K : ℝ → ℂ} (hK : ∀ v, v ≠ 0 → HasDerivAt G (K v) v)
    (hint : IntegrableOn K Window) (hL : ∫ v in Window, ‖K v‖ ≤ L) (y : E) :
    ‖residual κ G p U f (n+1) y‖ ≤ κ * ((L * 2^n * ‖p‖ + 2^(n+1) * A) * B) := by
  let H := prodCLM E m p f
  have hc := flat_component (flat_prod hp f) hn.le
  have hD : ∀ v, ‖rep (component E m n H) (y-v)‖ ≤ 2^n * ‖p‖ * B := by
    intro v
    by_cases hv : (y:ℝ)-v ∈ E
    · rw [rep_of_mem _ hv]
      apply product_bound p f hn.le _ (norm_nonneg _) hB
      · exact fun _ _ => ((component E m _ p).norm_coe_le_norm _).trans
          (norm_component_le E m _ p)
      · exact fun i hi => ((component E m i f).norm_coe_le_norm _).trans (hf i hi)
    rw [rep_out _ hv, norm_zero]
    positivity
  have hd := drift_bound U f hn y hA hB (fun i hi hi' => hU i hi hi' y)
    (fun i hi => ((component E m i f).norm_coe_le_norm _).trans (hf i (Nat.le_of_lt_succ hi)))
  have hk := (Graph.positive_convolution (D := fun v => rep (component E m n H) (y-v))
    hκ (by positivity : 0 ≤ 2^n * ‖p‖ * B) hint hL
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (.of_forall hD)).2
  rw [residual, shift_derivative hE (flat_prod hp f) hn hsub G hK hint y, mul_sub]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add hk (show _ ≤ κ * (2^(n+1) * A * B) from ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hd hκ
  · ring

end Residual

section DifferentialEquation

theorem convolution_eq (hsub : E ⊆ Icc (-5/4) (5/4)) (G : C(ℝ,ℂ)) (f : C(E,ℂ))
    (y : E) : Graph.graphConvolution G (rep f) y =
      ∫ z in E, extend (G.restrict Window) (y-z) * rep f z := by
  unfold Graph.graphConvolution
  rw [← integral_sub_left_eq_self _ volume (y:ℝ)]
  simp only [sub_sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E)
    (f := fun z => G (y-z) * rep f z) (by intro z hz; rw [rep_out _ hz, mul_zero])]
  refine setIntegral_congr_fun
    (isCompact_iff_compactSpace.mpr (by infer_instance : CompactSpace E)).measurableSet ?_
  intro z hz
  simp only [extend_diff hsub _ y.property hz]

variable {a b s : ℝ} {κ : ℝ → ℝ} {G : ℝ → C(ℝ,ℂ)} {U N f : ℝ → Jet E m}
    {p x : Jet E m} {hp : Flat p} {hE : LocalPieces E}

theorem residual_eq (hsub : E ⊆ Icc (-5/4) (5/4))
    (hU : ∀ t ∈ Icc a b, ∀ y : E, (coord E m 0 (U t) y).im = 0)
    (hf : GraphSolution hE hp κ (fun t => (G t).restrict Window) U N a b s x f)
    (hn : n ≤ m) (y : E) :
    ∀ᵐ t, t ∈ Icc a b →
      HasDerivAt (fun r => component E m n (f r) y)
        (-((κ t * (coord E m 0 (U t) y).re : ℝ) : ℂ) * Complex.I * component E m n (f t) y +
          (residual (κ t) (G t) p (U t) (f t) n y +
            Complex.I * (κ t : ℂ) * component E m n (N t) y)) t := by
  filter_upwards [hf.coord_eq] with t ht ht'
  have hR : ((coord E m 0 (U t) y).re : ℂ) = coord E m 0 (U t) y := by
    apply Complex.ext <;> simp [hU t ht' y]
  rw [residual, convolution_eq hsub, component_eq E m hn, Complex.ofReal_mul, hR]
  convert ht ht' ⟨n,Nat.lt_succ_of_le hn⟩ y using 1
  ring

/-- The C^n sum norm of a C^m jet, for n at most m. -/
def size (n : ℕ) (u : Jet E m) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ‖component E m i u‖

theorem size_nonneg (n : ℕ) (u : Jet E m) : 0 ≤ size n u :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem size_zero (u : Jet E m) : size 0 u = ‖coord E m 0 u‖ := by
  simp [size, component]

theorem size_eq_norm (u : Jet E m) : size m u = ‖u‖ := by
  rw [size, norm_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [component_val]

theorem size_ge (u : Jet E m) {i : ℕ} (hi : i ≤ n) : ‖component E m i u‖ ≤ size n u :=
  Finset.single_le_sum (f := fun j => ‖component E m j u‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem continuous_size (n : ℕ) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => size n (f t)) (Icc a b) :=
  continuousOn_finsetSum _ fun i _ => ((component E m i).continuous.comp_continuousOn hf).norm

theorem integrable_source_norm (i : ℕ) (hN : IntervalIntegrable N volume a b)
    (hκ : ContinuousOn κ (uIcc a b)) :
    IntervalIntegrable (fun t => κ t * ‖component E m i (N t)‖) volume a b := by
  have h : IntervalIntegrable (fun t => component E m i (N t)) volume a b :=
    ⟨(component E m i).integrable_comp hN.1, (component E m i).integrable_comp hN.2⟩
  exact h.norm.continuousOn_mul hκ

end DifferentialEquation

section Bounds

/-- Quantitative inputs from the profile and the kernel bounds in §2.
Here d(t) corresponds to 1+B(t). The two kernel hypotheses concern its
values and its ordinary derivative away from the origin, respectively. -/
structure Control (a b : ℝ) (p : Jet E m) (κ : ℝ → ℝ)
    (G : ℝ → C(ℝ,ℂ)) (U : ℝ → Jet E m) where
  φ : ℝ → ℂ
  ψ : ℝ → ℂ
  K : ℝ → ℝ → ℂ
  d : ℝ → ℝ
  α : ℝ
  g : ℝ
  C : ℝ
  A : ℝ
  sub : E ⊆ Icc (-5/4) (5/4)
  φ_mem : MemLp φ 2 volume
  ψ_mem : MemLp ψ 2 volume
  mass : ∫ z, ‖φ z‖ ^ 2 = 2
  factor : rep (coord E m 0 p) = φ * ψ
  alpha_lt : α < 1
  g_nonneg : 0 ≤ g
  C_nonneg : 0 ≤ C
  A_nonneg : 0 ≤ A
  d_ge : ∀ t ∈ Icc a b, 1 ≤ d t
  d_cont : ContinuousOn d (Icc a b)
  k_pos : ∀ t ∈ Icc a b, 0 < κ t
  k_cont : ContinuousOn κ (Icc a b)
  G_bound : ∀ t ∈ Icc a b, ∀ v, ‖G t v‖ ≤ g * κ t ^ (α-1)
  K_deriv : ∀ t ∈ Icc a b, ∀ v, v ≠ 0 → HasDerivAt (G t) (K t v) v
  K_meas : ∀ t ∈ Icc a b, AEStronglyMeasurable (K t) (volume.restrict Window)
  K_bound : ∀ t ∈ Icc a b, ∀ v : ℝ, v ≠ 0 → ‖K t v‖ ≤ C * |v| ^ (-α)
  U_real : ∀ t ∈ Icc a b, ∀ y : E, (coord E m 0 (U t) y).im = 0
  U_bound : ∀ t ∈ Icc a b, ∀ i ≤ m, 0 < i → ∀ y : E, ‖component E m i (U t) y‖ ≤ A * d t

variable {a b s c r : ℝ} {κ : ℝ → ℝ} {G : ℝ → C(ℝ,ℂ)} {U N f : ℝ → Jet E m}
    {p x : Jet E m} {hp : Flat p} {hE : LocalPieces E}

namespace Control
variable (H : Control a b p κ G U)

def kernelCost : ℝ := H.C * (∫ v in Window, |v| ^ (-H.α))

def coeff (i : ℕ) : ℝ := H.kernelCost * 2^(i-1) * ‖p‖ + 2^i * H.A

def low (f : ℝ → Jet E m) (t : ℝ) : ℝ :=
  H.g * Real.sqrt 2 * κ t ^ H.α * weightedNorm H.ψ (f t)

def high (f : ℝ → Jet E m) (t : ℝ) : ℝ :=
  κ t * H.d t * size (m-1) (f t)

theorem kernelCost_nonneg : 0 ≤ H.kernelCost :=
  mul_nonneg H.C_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem low_cont (hf : ContinuousOn f (Icc a b)) : ContinuousOn (H.low f) (Icc a b) :=
  (continuousOn_const.mul (H.k_cont.rpow_const fun t ht => Or.inl (H.k_pos t ht).ne')).mul
    (weighted_continuousOn H.ψ_mem hf)

theorem high_cont (hf : ContinuousOn f (Icc a b)) : ContinuousOn (H.high f) (Icc a b) :=
  (H.k_cont.mul H.d_cont).mul (continuous_size _ hf)

theorem bound_succ (hp : Flat p) (hE : LocalPieces E)
    (f : ℝ → Jet E m) (hn : n < m) {t : ℝ} (ht : t ∈ Icc a b) (y : E) :
    ‖residual (κ t) (G t) p (U t) (f t) (n+1) y‖ ≤
      H.coeff (n+1) * (κ t * H.d t * size n (f t)) := by
  obtain ⟨hi, hL⟩ := Graph.kernel_l1 H.alpha_lt (H.K_meas t ht) (H.K_bound t ht)
  have hkn := (H.k_pos t ht).le
  have hdn := H.d_ge t ht
  have h := residual_succ (U t) (f t) hn hE H.sub hp hkn
    (mul_nonneg H.A_nonneg (zero_le_one.trans hdn)) (size_nonneg n (f t))
    (fun i hi => H.U_bound t ht i (hi.trans hn)) (fun _ hj => size_ge _ hj)
    (G t) (H.K_deriv t ht) hi hL y
  have hk := H.kernelCost_nonneg
  refine h.trans ?_
  calc
    _ ≤ κ t * ((H.kernelCost * 2^n * ‖p‖ * H.d t + 2^(n+1) * (H.A * H.d t)) *
        size n (f t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add_left (le_mul_of_one_le_right (by positivity) hdn) _)
        (size_nonneg _ _)) hkn
    _ = _ := by simp only [coeff, Nat.add_sub_cancel]; ring

theorem bound (hp : Flat p) (hE : LocalPieces E) (f : ℝ → Jet E m)
    (hn : n ≤ m) {t : ℝ} (ht : t ∈ Icc a b) (y : E) :
    ‖residual (κ t) (G t) p (U t) (f t) n y‖ ≤
      Graph.graphCost (H.low f) (H.high f) H.coeff n t := by
  cases n with
  | zero =>
    exact residual_zero (G t) p (U t) (f t) H.g_nonneg (H.k_pos t ht) (H.G_bound t ht)
      H.φ_mem H.ψ_mem H.mass H.factor y
  | succ n =>
    have hdn := zero_le_one.trans (H.d_ge t ht)
    have hκ := H.k_pos t ht
    have hc : 0 ≤ H.coeff (n+1) :=
      add_nonneg (mul_nonneg (mul_nonneg H.kernelCost_nonneg (by positivity)) (norm_nonneg _))
        (mul_nonneg (by positivity) H.A_nonneg)
    refine (H.bound_succ hp hE f hn ht y).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : n+1 ≤ m-1+1)) (fun _ _ _ => norm_nonneg _))
      (mul_nonneg hκ.le hdn)) hc


include H in
theorem integrable_cost (hN : IntervalIntegrable N volume a b)
    (hc : c ∈ Icc a b) (hr : r ∈ Icc a b) {M : ℝ → ℝ} (hM : ContinuousOn M (Icc a b))
    (i : ℕ) :
    IntervalIntegrable (fun t => M t + κ t * ‖component E m i (N t)‖) volume c r :=
  (hM.mono (uIcc_subset_Icc hc hr)).intervalIntegrable.add
    (integrable_source_norm i
      (hN.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hr)))
      (H.k_cont.mono (uIcc_subset_Icc hc hr)))

variable [Nonempty E]
variable (hf : GraphSolution hE hp κ (fun t => (G t).restrict Window) U N a b s x f)
    (hN : IntervalIntegrable N volume a b) (hc : c ∈ Icc a b) (hr : r ∈ Icc a b) (hcr : c ≤ r)

include H hf hN hc hr hcr in
theorem one_order (hn : n ≤ m) {M : ℝ → ℝ} (hM : ContinuousOn M (Icc a b))
    (hres : ∀ t ∈ Icc a b, ∀ y : E, ‖residual (κ t) (G t) p (U t) (f t) n y‖ ≤ M t) :
    |‖component E m n (f r)‖ - ‖component E m n (f c)‖| ≤
      ∫ t in c..r, M t + κ t * ‖component E m n (N t)‖ := by
  apply Graph.order_estimate hcr (F := fun t => component E m n (f t))
    (N := fun t => component E m n (N t))
    (ω := fun t y => κ t * (coord E m 0 (U t) y).re)
    (W := fun t => residual (κ t) (G t) p (U t) (f t) n)
    (M := M) (κ := κ) _ (H.integrable_cost hN hc hr hM n)
  · exact fun t ht => (H.k_pos t (Icc_subset_Icc hc.1 hr.2 ht)).le
  · intro y
    filter_upwards [residual_eq H.sub H.U_real hf hn y] with t ht ht'
    have h := Icc_subset_Icc hc.1 hr.2 ht'
    exact ⟨ht h, hres t h y⟩
  · intro y
    rw [component_eq E m hn]
    exact (hf.coord_ac _ y).mono (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hr))

include hf hN hc hr hcr in
/-- (4.14), forward and backward, with the weighted L² term. -/
theorem zero_order :
    |‖coord E m 0 (f r)‖ - ‖coord E m 0 (f c)‖| ≤
      ∫ t in c..r, H.low f t + κ t * ‖coord E m 0 (N t)‖ := by
  have h := H.one_order hf hN hc hr hcr (Nat.zero_le m) (H.low_cont hf.continuousOn)
    (fun t ht y => H.bound hp hE f (Nat.zero_le m) ht y)
  rwa [show component E m 0 = coord E m 0 from component_eq E m (Nat.zero_le _)] at h

include hf hN hc hr hcr in
/-- All positive orders use the strict lower jet. -/
theorem succ_order (hn : n < m) :
    |‖component E m (n+1) (f r)‖ - ‖component E m (n+1) (f c)‖| ≤
      ∫ t in c..r, H.coeff (n+1) * (κ t * H.d t * size n (f t)) +
        κ t * ‖component E m (n+1) (N t)‖ :=
  H.one_order hf hN hc hr hcr hn
    (continuousOn_const.mul ((H.k_cont.mul H.d_cont).mul (continuous_size n hf.continuousOn)))
    (fun _ ht => H.bound_succ hp hE f hn ht)

include hf hN hc hr hcr in
/-- (4.15) requires m ≥ 1, and the lower norm is precisely order zero. -/
theorem first_order (hm : 1 ≤ m) :
    |‖component E m 1 (f r)‖ - ‖component E m 1 (f c)‖| ≤
      ∫ t in c..r, H.coeff 1 * (κ t * H.d t * ‖coord E m 0 (f t)‖) +
        κ t * ‖component E m 1 (N t)‖ := by
  simpa only [size_zero] using H.succ_order hf hN hc hr hcr (n := 0) hm

include hf hN hc hr hcr in
/-- (4.16), with the low-frequency term kept separately. At m=0 the
positive-order sum is empty. The absolute difference covers both time
directions on every closed subinterval. -/
theorem all_orders :
    |‖f r‖ - ‖f c‖| ≤
      ∫ t in c..r, H.low f t + (∑ i ∈ Finset.range m, H.coeff (i+1)) *
        H.high f t + κ t * ‖N t‖ := by
  have h : |size m (f r) - size m (f c)| ≤
      ∫ t in c..r, H.low f t + (∑ i ∈ Finset.range m, H.coeff (i+1)) *
        H.high f t + κ t * size m (N t) := by
    refine Graph.graph_estimate hcr m
      (F := fun i t => component E m i (f t)) (N := fun i t => component E m i (N t))
      (ω := fun t y => κ t * (coord E m 0 (U t) y).re)
      (W := fun i t => residual (κ t) (G t) p (U t) (f t) i)
      (C := H.coeff) (low := H.low f) (high := H.high f) (κ := κ) ?_ ?_ ?_ ?_
    · intro i hi y
      rw [component_eq E m hi]
      exact (hf.coord_ac _ y).mono (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hr))
    · intro i _
      apply H.integrable_cost hN hc hr _ i
      cases i with
      | zero => exact H.low_cont hf.continuousOn
      | succ i => exact continuousOn_const.mul (H.high_cont hf.continuousOn)
    · exact fun t ht => (H.k_pos t (Icc_subset_Icc hc.1 hr.2 ht)).le
    · intro i hi y
      filter_upwards [residual_eq H.sub H.U_real hf hi y] with t ht ht'
      have h := Icc_subset_Icc hc.1 hr.2 ht'
      exact ⟨ht h, H.bound hp hE f hi h y⟩
  simpa only [size_eq_norm] using h

end Control
end Bounds
end Gsqg.GraphBounds
