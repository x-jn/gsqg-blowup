module

public import Gsqg.GraphBounds
public import Gsqg.Weighted
public import Gsqg.VerticalSmooth
public import Gsqg.FrozenDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Lemma 4.7(i) for the actual frozen front

The positive and negative closed faces and the signed profile are those
of §2.1. The two-sided kernel estimates below use evenness and the
monotonicity statements of Lemma 2.1.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Gsqg.GraphExistence Gsqg.GraphBounds Gsqg.VerticalJet
open Gsqg.Weighted (Front plus both)
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphFront

section Profile
variable (F : Front)

theorem both_eq :
    both F = Icc (-(1+F.ε)) (-(1-F.ε)) ∪ Icc (1-F.ε) (1+F.ε) := by
  rw [Weighted.both, Weighted.plus, union_comm]
  congr 1
  ext y
  simp only [mem_preimage, mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem both_compact : IsCompact (both F) := by
  rw [both_eq]
  exact isCompact_Icc.union isCompact_Icc

scoped instance : CompactSpace (both F) := isCompact_iff_compactSpace.mp (both_compact F)

scoped instance : Nonempty (both F) :=
  ⟨⟨1-F.ε, Or.inl (left_mem_Icc.mpr (Weighted.left_lt_right F).le)⟩⟩

theorem both_local : LocalPieces (both F) := by
  rw [both_eq]
  exact localPieces_two_intervals (by linarith [Weighted.left_pos F])

theorem both_small : both F ⊆ Icc (-5/4) (5/4) := by
  rw [both_eq]
  rintro y (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith [F.small.2]

theorem phi_out {y : ℝ} (hy : y ∉ both F) : F.φ y = 0 := by
  apply F.vanishes
  intro h
  apply hy
  rcases le_total 0 y with hz | hz
  · exact Or.inl (by rwa [abs_of_nonneg hz] at h)
  · exact Or.inr (by rw [abs_of_nonpos hz] at h; exact h)

def phi (y : ℝ) : ℂ := F.φ y

def psi (y : ℝ) : ℂ := (Real.sign y : ℂ) * phi F y

def signed (y : ℝ) : ℂ := Weighted.p F y

theorem factor : signed F = phi F * psi F := by
  ext1 y
  simp only [signed, Weighted.p, phi, psi, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

theorem smooth_phi : ContDiff ℝ ∞ (phi F) :=
  Complex.ofRealCLM.contDiff.comp F.smooth

theorem smooth_psi : ContDiff ℝ ∞ (psi F) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_trichotomy y 0 with h|h|h
  · refine ((smooth_phi F).neg.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    simp [psi, Real.sign_of_neg hz]
  · subst y
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos (Weighted.left_pos F)) (Weighted.left_pos F)]
      with z hz
    have ho : z ∉ both F := by
      rintro (h|h)
      · exact (not_le.mpr hz.2) h.1
      · have ha : 1-F.ε ≤ -z := h.1
        linarith [hz.1]
    simp [psi, phi, phi_out F ho]
  · refine (smooth_phi F).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [psi, Real.sign_of_pos hz]

theorem smooth_signed : ContDiff ℝ ∞ (signed F) := by
  rw [factor]
  exact (smooth_phi F).mul (smooth_psi F)

theorem support_phi : tsupport (phi F) ⊆ both F := by
  refine closure_minimal (fun z hz => by_contra fun h => hz ?_) (both_compact F).isClosed
  simp [phi, phi_out F h]

theorem support_psi : tsupport (psi F) ⊆ both F :=
  tsupport_mul_subset_right.trans (support_phi F)

theorem support_signed : tsupport (signed F) ⊆ both F := by
  rw [factor]
  exact tsupport_mul_subset_left.trans (support_phi F)

theorem phi_mem : MemLp (phi F) 2 volume :=
  (smooth_phi F).continuous.memLp_of_hasCompactSupport
    ((both_compact F).of_isClosed_subset isClosed_closure (support_phi F))

theorem psi_mem : MemLp (psi F) 2 volume :=
  (smooth_psi F).continuous.memLp_of_hasCompactSupport
    ((both_compact F).of_isClosed_subset isClosed_closure (support_psi F))

theorem mass : ∫ z, ‖phi F z‖^2 = 2 := by
  have he : ∀ z, ‖phi F z‖^2 = F.φ z ^ 2 := fun z => by
    rw [phi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
    (f := fun z => F.φ z ^ 2) (by intro z hz; simp [phi_out F hz])]
  change (∫ z, F.φ z ^ 2 ∂Weighted.ν F) = 2
  rw [Weighted.measure_split, integral_add_measure (Weighted.phi_sq_integrable F) _,
    measurableEmbedding_neg.integral_map]
  · simp_rw [F.even]
    rw [show (∫ z, F.φ z ^ 2 ∂Weighted.μ F) = 1 from F.mass]
    norm_num
  · rw [measurableEmbedding_neg.integrable_map_iff]
    simpa only [Function.comp_def, F.even] using Weighted.phi_sq_integrable F

variable (m : ℕ)

def profile : Jet (both F) m :=
  restrictProfile (both F) m (show ContDiff ℝ m (signed F) from (smooth_signed F).of_le (by simp))

theorem profile_flat : Flat (profile F m) :=
  flat_restrictProfile (both F) m _ (support_signed F)

theorem profile_eq : rep (coord (both F) m 0 (profile F m)) = signed F := by
  funext z
  by_cases hz : z ∈ both F
  · rw [rep_of_mem _ hz, profile, coord_restrictProfile]
    simp
  rw [rep_out _ hz]
  exact (image_eq_zero_of_notMem_tsupport (fun h => hz (support_signed F h))).symm

end Profile

section Kernel
open FrozenKernel
variable {α k l : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- Only nonnegative frequencies are used. The max gives a continuous
spatial kernel even at times outside the specified interval. -/
def kernel (k : ℝ) : C(ℝ,ℂ) :=
  ⟨fun v => (G α (max k 0) v : ℂ),
    Complex.continuous_ofReal.comp (G_continuous hα h1 (le_max_right _ _))⟩

theorem kernel_apply (hk : 0 ≤ k) (v : ℝ) :
    kernel hα h1 k v = (G α k v : ℂ) := by
  change (G α (max k 0) v : ℂ) = _
  rw [max_eq_left hk]

include hα h1 in
theorem kernel_order (hk : 0 < k) (hkl : k ≤ l) (v : ℝ) :
    |G α k v - G α l v| ≤ |g α * k ^ (α-1) - g α * l ^ (α-1)| := by
  have hl := hk.trans_le hkl
  have h := (G_frequency_strictAntiOn h1 v).antitoneOn hk hl hkl
  have hd := G_diff_antitone hα h1 le_rfl (abs_nonneg v)
    (mem_Ici.mpr hk.le) (mem_Ici.mpr hl.le) hkl
  simp only [G_abs] at hd
  rw [abs_of_nonneg (sub_nonneg.mpr h), ← G_zero h1 hk, ← G_zero h1 hl]
  exact (show G α k v - G α l v ≤ G α k 0 - G α l 0 by linarith).trans (le_abs_self _)

/-- A uniform frequency modulus. Its right side is a scalar function,
independently of the spatial window. -/
theorem kernel_norm (hk : 0 < k) (hl : 0 < l) :
    ‖(kernel hα h1 k).restrict Window - (kernel hα h1 l).restrict Window‖ ≤
      |g α * k ^ (α-1) - g α * l ^ (α-1)| := by
  rw [ContinuousMap.norm_le _ (abs_nonneg _)]
  intro v
  change ‖kernel hα h1 k v - kernel hα h1 l v‖ ≤ _
  rw [kernel_apply hα h1 hk.le, kernel_apply hα h1 hl.le, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_total k l with h|h
  · exact kernel_order hα h1 hk h _
  rw [abs_sub_comm, abs_sub_comm (g α * _)]
  exact kernel_order hα h1 hl h _

theorem kernel_continuousOn {a b : ℝ} {κ : ℝ → ℝ}
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b)) :
    ContinuousOn (fun t => (kernel hα h1 (κ t)).restrict Window) (Icc a b) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let c (t : ℝ) := g α * κ t ^ (α-1)
  have h : ContinuousOn c (Icc a b) :=
    continuousOn_const.mul (hc.rpow_const fun t ht => Or.inl (hk t ht).ne')
  have hd : Tendsto (fun r => |c r - c t|) (𝓝[Icc a b] t) (𝓝 0) := by
    have h₀ : ContinuousOn (fun r => |c r - c t|) (Icc a b) :=
      (h.sub continuousOn_const).abs
    simpa only [sub_self, abs_zero] using (h₀ t ht).tendsto
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact kernel_norm hα h1 (hk r hr) (hk t ht)

end Kernel

section Velocity

variable (F : Front) (m : ℕ) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- The restriction of the convolution U = G₀ * p. -/
def base : Jet (both F) m :=
  let K := (kernel hα h1 0).restrict Window
  VerticalJet.mk (both F) m
    (fun i => smearCLM (both F) K (coord (both F) m i (profile F m)))
    (fun i => smear_diff K (VerticalJet.deriv _ _ (both_local F) (profile F m) i)
      (profile_flat F m i.castSucc) (profile_flat F m i.succ))

def axis : Jet (both F) m :=
  restrictProfile (both F) m (show ContDiff ℝ m (fun z : ℝ => (z : ℂ)) from
    Complex.ofRealCLM.contDiff)

def field (B : ℝ) : Jet (both F) m :=
  base F m hα h1 + (B : ℂ) • axis F m

theorem field_continuous : Continuous (field F m hα h1) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

theorem base_eq (y : both F) :
    coord (both F) m 0 (base F m hα h1) y =
      ((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v)) : ℝ) := by
  change smear ((kernel hα h1 0).restrict Window) (coord (both F) m 0 (profile F m)) y = _
  rw [smear_apply, ← convolution_eq (both_small F), profile_eq,
    Graph.graphConvolution, ← integral_complex_ofReal]
  simp only [kernel_apply hα h1 le_rfl, signed, Complex.ofReal_mul]

theorem field_eq (B : ℝ) (y : both F) :
    coord (both F) m 0 (field F m hα h1 B) y =
      ((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v)) + B * y : ℝ) := by
  rw [field, map_add, map_smul, add_apply, smul_apply, base_eq, axis, coord_restrictProfile]
  simp

theorem field_bound (B : ℝ) (hB : 0 ≤ B) (i : ℕ) (y : both F) :
    ‖component (both F) m i (field F m hα h1 B) y‖ ≤
      (‖base F m hα h1‖ + ‖axis F m‖) * (1+B) := by
  refine ((component (both F) m i (field F m hα h1 B)).norm_coe_le_norm y).trans
    ((norm_component_le _ _ _ _).trans ?_)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
  nlinarith [norm_nonneg (axis F m), norm_nonneg (base F m hα h1)]

end Velocity

section Slope
open FrozenKernel
variable {α k v : ℝ} (hα : 0 < α) (h1 : α < 1)

include hα h1 in
theorem slope_right (hk : 0 ≤ k) (hv : 0 < v) :
    HasDerivAt (G α k) (deriv (G α k) v) v ∧
    |deriv (G α k) v| ≤ (1-α) * C α * v ^ (-α) := by
  refine ⟨(G_deriv hα h1 hk hv).differentiableAt.hasDerivAt, ?_⟩
  rw [abs_of_neg (neg_pos.mp (G_slope_pos hα h1 hk hv)), ← G_slope_zero hα h1 hv]
  exact G_slope_antitone hα h1 hv (mem_Ici.mpr le_rfl) (mem_Ici.mpr hk) hk

include hα h1 in
theorem slope_both (hk : 0 ≤ k) (hv : v ≠ 0) :
    HasDerivAt (G α k) (deriv (G α k) v) v ∧
    |deriv (G α k) v| ≤ (1-α) * C α * |v| ^ (-α) := by
  rcases lt_or_gt_of_ne hv with h|h
  · obtain ⟨hd, hb⟩ := slope_right hα h1 hk (neg_pos.mpr h)
    have he : HasDerivAt (G α k) (-deriv (G α k) (-v)) v := by
      simpa only [Function.comp_def, G_even, mul_neg, mul_one] using
        hd.comp v (hasDerivAt_id' v).neg
    rw [he.deriv, abs_neg, abs_of_neg h]
    exact ⟨he,hb⟩
  · rw [abs_of_pos h]
    exact slope_right hα h1 hk h

theorem kernel_deriv (hk : 0 ≤ k) (hv : v ≠ 0) :
    HasDerivAt (kernel hα h1 k) (deriv (kernel hα h1 k) v) v ∧
    ‖deriv (kernel hα h1 k) v‖ ≤ (1-α) * C α * |v| ^ (-α) := by
  obtain ⟨hd,hb⟩ := slope_both hα h1 hk hv
  have he : HasDerivAt (kernel hα h1 k) ((deriv (G α k) v : ℝ) : ℂ) v := by
    rw [show ⇑(kernel hα h1 k) = fun w => (G α k w : ℂ) from funext (kernel_apply hα h1 hk)]
    exact hd.ofReal_comp
  rw [he.deriv, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨he,hb⟩

end Slope

section Equation

variable (F : Front) (m : ℕ) {α a b s : ℝ} (hα : 0 < α) (h1 : α < 1)
    {κ B : ℝ → ℝ} (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))

/-- Realization of every quantitative condition for the heat kernel, the
signed front and the time-dependent drift. The constants are independent
of positive κ and nonnegative B. -/
def control :
    Control a b (profile F m) κ (fun t => kernel hα h1 (κ t))
      (fun t => field F m hα h1 (B t)) where
  φ := phi F
  ψ := psi F
  K t := deriv (kernel hα h1 (κ t))
  d t := 1 + B t
  α := α
  g := FrozenKernel.g α
  C := (1-α) * FrozenKernel.C α
  A := ‖base F m hα h1‖ + ‖axis F m‖
  sub := both_small F
  φ_mem := phi_mem F
  ψ_mem := psi_mem F
  mass := mass F
  factor := (profile_eq F m).trans (factor F)
  alpha_lt := h1
  g_nonneg := (FrozenKernel.g_pos h1).le
  C_nonneg := mul_nonneg (sub_nonneg.mpr h1.le) (FrozenKernel.C_pos hα h1).le
  A_nonneg := add_nonneg (norm_nonneg _) (norm_nonneg _)
  d_ge t ht := le_add_of_nonneg_right (hB t ht)
  d_cont := continuousOn_const.add hBc
  k_pos := hk
  k_cont := hc
  G_bound t ht v := by
    rw [kernel_apply hα h1 (hk t ht).le, Complex.norm_real, Real.norm_eq_abs]
    exact FrozenKernel.G_high hα h1 (hk t ht) v
  K_deriv t ht _ hv := (kernel_deriv hα h1 (hk t ht).le hv).1
  K_meas t _ := (measurable_deriv _).aestronglyMeasurable
  K_bound t ht _ hv := (kernel_deriv hα h1 (hk t ht).le hv).2
  U_real t _ y := by rw [field_eq, Complex.ofReal_im]
  U_bound t ht i _ _ y := field_bound F m hα h1 (B t) (hB t ht) i y

/-- The concrete initial value problem of Lemma 4.7(i). -/
def Solution (κ B : ℝ → ℝ) (N : ℝ → Jet (both F) m) (a b s : ℝ)
    (x : Jet (both F) m) (f : ℝ → Jet (both F) m) : Prop :=
  GraphSolution (both_local F) (profile_flat F m) κ
    (fun t => (kernel hα h1 (κ t)).restrict Window)
    (fun t => field F m hα h1 (B t)) N a b s x f

variable {N : ℝ → Jet (both F) m} (hN : IntervalIntegrable N volume a b)

include hk hc hBc hN in
/-- Existence, continuity and uniqueness for the actual coefficients,
including the zero drift parameter. -/
theorem exists_unique (hs : s ∈ Icc a b) (x : Jet (both F) m) :
    ∃ f, Solution F m hα h1 κ B N a b s x f ∧ ContinuousOn f (Icc a b) ∧
      ∀ g, Solution F m hα h1 κ B N a b s x g → EqOn f g (Icc a b) := by
  obtain ⟨f, hf, hu⟩ := graph_exists_unique (both_local F) (profile_flat F m)
    hc (kernel_continuousOn hα h1 hk hc)
    ((field_continuous F m hα h1).comp_continuousOn hBc) hN hs x
  exact ⟨f, hf, hf.continuousOn, hu⟩

end Equation

section Restrict

variable (F : Front) {m n : ℕ} {α : ℝ} (hα : 0 < α) (h1 : α < 1)

theorem unique_diff : UniqueDiffOn ℝ (both F) := by
  rw [both_eq]
  exact uniqueDiffOn_two_intervals (neg_lt_neg (Weighted.left_lt_right F))
    (Weighted.left_lt_right F)

/-- Regard an m-jet as an n-jet, with n ≤ m. -/
def lower (h : n ≤ m) : Jet (both F) m →L[ℂ] Jet (both F) n :=
  derivativeCLM (both F) m (j := 0) (n := n) (by simpa)

theorem lower_zero (h : n ≤ m) (u : Jet (both F) m) :
    coord (both F) n 0 (lower F h u) = coord (both F) m 0 u := rfl

theorem lower_component (h : n ≤ m) (u : Jet (both F) m) (i : ℕ) (hi : i ≤ n) :
    component (both F) n i (lower F h u) = component (both F) m i u := by
  rw [component_eq _ _ hi, component_eq _ _ (hi.trans h), lower, coord_derivativeCLM]
  congr 2
  exact Fin.ext (Nat.zero_add _)

def graphOperator (m : ℕ) (k B : ℝ) :
    Jet (both F) m →L[ℝ] Jet (both F) m :=
  generator (both_local F) (prodCLM (both F) m (profile F m)) (flat_prod (profile_flat F m))
    k ((kernel hα h1 k).restrict Window) (prodCLM (both F) m (field F m hα h1 B))

theorem graphOperator_zero (m : ℕ) (k B : ℝ) (u : Jet (both F) m) (y : both F) :
    coord (both F) m 0 (graphOperator F hα h1 m k B u) y =
      Complex.I * (k : ℂ) *
      ((∫ z in both F, extend ((kernel hα h1 k).restrict Window) (y-z) *
        (signed F z * rep (coord (both F) m 0 u) z)) -
      (((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v)) + B * y : ℝ) : ℂ) *
        coord (both F) m 0 u y) := by
  simp only [graphOperator, generator_apply, map_smul, map_sub, smul_apply, sub_apply,
    coord_convolveJetCLM, coord_zero_prod, rep_mul, profile_eq, Pi.mul_apply, mul_apply,
    field_eq, smul_eq_mul]

/-- The generators commute with loss of vertical regularity. Checking only
order zero is sufficient since vertical derivatives are unique on each
of the closed, non-degenerate faces. -/
theorem lower_operator (h : n ≤ m) (k B : ℝ) (u : Jet (both F) m) :
    lower F h (graphOperator F hα h1 m k B u) =
      graphOperator F hα h1 n k B (lower F h u) := by
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [lower_zero, graphOperator_zero, graphOperator_zero, lower_zero]

variable {F hα h1}
    {κ B : ℝ → ℝ} {a b s : ℝ} {N f : ℝ → Jet (both F) m} {x : Jet (both F) m}

theorem Solution.lower_order (hf : Solution F m hα h1 κ B N a b s x f) (h : n ≤ m) :
    Solution F n hα h1 κ B (fun t => lower F h (N t)) a b s (lower F h x)
      (fun t => lower F h (f t)) := by
  have h' := intertwine
    (A := fun t => graphOperator F hα h1 m (κ t) (B t))
    (B := fun t => graphOperator F hα h1 n (κ t) (B t))
    (g := fun t => (Complex.I * (κ t : ℂ)) • N t)
    (u := f) (a := a) (b := b) (s := s) (x := x)
    ((lower F h).restrictScalars ℝ) (fun _ _ => lower_operator F hα h1 h _ _) hf
  have hs : (fun t => (lower F h).restrictScalars ℝ ((Complex.I * (κ t : ℂ)) • N t)) =
      fun t => (Complex.I * (κ t : ℂ)) • lower F h (N t) :=
    funext fun t => map_smul (lower F h) _ _
  rw [hs] at h'
  exact h'

end Restrict

section Estimates
variable (F : Front) (m : ℕ) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- Explicit constants for each positive order, independent of time and
frequency. Use m = 1 for the first-order inequality. -/
def cost (i : ℕ) : ℝ :=
  ((1-α) * FrozenKernel.C α * (∫ v in Window, |v| ^ (-α))) * 2^(i-1) * ‖profile F m‖ +
    2^i * (‖base F m hα h1‖ + ‖axis F m‖)

theorem norm_weight (u : Jet (both F) m) :
    weightedNorm (psi F) u = weightedNorm (phi F) u := by
  unfold weightedNorm
  congr 1
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  rcases lt_trichotomy z 0 with h|h|h
  · simp [psi, Real.sign_of_neg h]
  · subst z
    have hz : (0:ℝ) ∉ both F := by
      rw [both_eq]
      rintro (h|h)
      · linarith [h.2, Weighted.left_pos F]
      · linarith [h.1, Weighted.left_pos F]
    simp [rep_out _ hz]
  · simp [psi, Real.sign_of_pos h]

variable {F m hα h1} {a b s c r : ℝ} {κ B : ℝ → ℝ}
    {N f : ℝ → Jet (both F) m} {x : Jet (both F) m}
    (hf : Solution F m hα h1 κ B N a b s x f)
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hN : IntervalIntegrable N volume a b)
    (hw : c ∈ Icc a b) (hr : r ∈ Icc a b) (hcr : c ≤ r)

include hf hk hc hB hBc hN hw hr hcr

/-- The zeroth-order estimate (4.14) with the unsigned weighted L² norm. -/
theorem Solution.zero_order :
    |‖coord (both F) m 0 (f r)‖ - ‖coord (both F) m 0 (f c)‖| ≤
      ∫ t in c..r, FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * weightedNorm (phi F) (f t)
        + κ t * ‖coord (both F) m 0 (N t)‖ := by
  have h := (control F m hα h1 hk hc hB hBc).zero_order hf hN hw hr hcr
  simp only [Control.low, control, norm_weight] at h
  exact h

/-- The first-order estimate (4.15). Restricting to the first jet removes
any dependence of the constant on the number of higher orders retained. -/
theorem Solution.first_order (hm : 1 ≤ m) :
    |‖component (both F) m 1 (f r)‖ - ‖component (both F) m 1 (f c)‖| ≤
      ∫ t in c..r, cost F 1 hα h1 1 * (κ t * (1+B t) * ‖coord (both F) m 0 (f t)‖)
        + κ t * ‖component (both F) m 1 (N t)‖ := by
  have hN' : IntervalIntegrable (fun t => lower F hm (N t)) volume a b :=
    ⟨(lower F hm).integrable_comp hN.1, (lower F hm).integrable_comp hN.2⟩
  have h := (control F 1 hα h1 hk hc hB hBc).first_order
    (hf.lower_order hm) hN' hw hr hcr le_rfl
  simp only [lower_zero, lower_component _ _ _ 1 le_rfl] at h
  exact h

/-- The summed estimate (4.16). The zeroth term does not disappear,
including for arbitrarily small positive frequencies. -/
theorem Solution.all_orders :
    |‖f r‖ - ‖f c‖| ≤
      ∫ t in c..r, FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * weightedNorm (phi F) (f t)
        + (∑ i ∈ Finset.range m, cost F m hα h1 (i+1)) *
          (κ t * (1+B t) * size (m-1) (f t)) + κ t * ‖N t‖ := by
  have h := (control F m hα h1 hk hc hB hBc).all_orders hf hN hw hr hcr
  simp only [Control.low, control, norm_weight] at h
  exact h

end Estimates
end Gsqg.GraphFront
