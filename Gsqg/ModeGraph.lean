module

public import Gsqg.ModeDerivative
public import Gsqg.WeightedGroup
public import Gsqg.CriticalBand
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# The graph of the growing and decaying modes

The unsigned rate τ is positive. In Lemma 2.6(iii), t denotes either
τ or −τ, so the corresponding eigenvalue is κt. The sign in the graph
changes only in the imaginary part, whereas reflection exchanges the
two fronts and reverses the real part.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder ComplexConjugate ContDiff Topology

namespace Gsqg.ModeGraph

open Weighted WeightedBlock ModeScale ModeSmooth WeightedConjugacy

variable (F : Front) (P : Data) (v : H F × H F) (τ t : ℝ)

def rightGraph (x : ℝ) : ℂ :=
  (first F P τ v x : ℂ) + Complex.I * t * (second F P τ v x : ℂ)

def leftGraph (x : ℝ) : ℂ :=
  Complex.I * t * (second F P τ v (-x) : ℂ) - (first F P τ v (-x) : ℂ)

def graph (x : ℝ) : ℂ :=
  if 0 < x then rightGraph F P v τ t x else leftGraph F P v τ t x

def source (x : ℝ) := (p F x : ℂ) * graph F P v τ t x

def potential := conv F P.G (source F P v τ t)

lemma right_near {x : ℝ} (hx : x ∈ plus F) :
    graph F P v τ t =ᶠ[𝓝 x] rightGraph F P v τ t := by
  filter_upwards [Ioi_mem_nhds ((left_pos F).trans_le hx.1)] with y hy
  exact ite_eq_left hy

lemma left_near {x : ℝ} (hx : x ∈ plus F) :
    graph F P v τ t =ᶠ[𝓝 (-x)] leftGraph F P v τ t := by
  filter_upwards [Iio_mem_nhds (neg_neg_of_pos ((left_pos F).trans_le hx.1))] with y hy
  exact ite_eq_right (not_lt_of_ge hy.le)

lemma right_of_mem {x : ℝ} (hx : x ∈ plus F) :
    graph F P v τ t x = (first F P τ v x : ℂ) + Complex.I * t * (second F P τ v x : ℂ) :=
  (right_near F P v τ t hx).eq_of_nhds

lemma left_of_mem {x : ℝ} (hx : x ∈ plus F) :
    graph F P v τ t (-x) = Complex.I * t * (second F P τ v x : ℂ) - (first F P τ v x : ℂ) := by
  rw [(left_near F P v τ t hx).eq_of_nhds,leftGraph,neg_neg]

lemma on_branches {q : ℝ → Prop} (h₁ : ∀ x ∈ plus F, q x) (h₂ : ∀ x ∈ plus F, q (-x)) :
    ∀ x ∈ both F, q x := by
  rintro x (hx | hx)
  · exact h₁ x hx
  · simpa using h₂ (-x) hx

variable {τ t d c C k L N δ : ℝ}

theorem smooth_graph (hr : Representatives F P τ v N δ) (t : ℝ) :
    ∀ x ∈ both F, ContDiffAt ℝ ∞ (graph F P v τ t) x := by
  have h₁ := Complex.ofRealCLM.contDiff.comp hr.smooth₁
  have h₂ := Complex.ofRealCLM.contDiff.comp hr.smooth₂
  have hR : ContDiff ℝ ∞ (rightGraph F P v τ t) :=
    h₁.add (contDiff_const.mul h₂)
  have hL : ContDiff ℝ ∞ (leftGraph F P v τ t) :=
    (contDiff_const.mul (h₂.comp contDiff_id.neg)).sub (h₁.comp contDiff_id.neg)
  exact on_branches F (fun _ hx => hR.contDiffAt.congr_of_eventuallyEq (right_near F P v τ t hx))
    (fun _ hx => hL.contDiffAt.congr_of_eventuallyEq (left_near F P v τ t hx))

/-- Equality of the explicit smooth graph with the original weighted
class, for both branches. -/
theorem represents_energy (hr : Representatives F P τ v N δ) (t : ℝ) :
    graph F P v τ t =ᵐ[ν F] ⇑(energy F (eigenmode F v t Complex.I)) := by
  let e := eigenmode F v t Complex.I
  obtain ⟨h₁,h₂⟩ := energy_formula F e
  have hm := Lp.coeFn_smul (Complex.I * t) v.2
  change ∀ᵐ y ∂ν F, graph F P v τ t y = energy F e y
  rw [ae_split]
  constructor
  · filter_upwards [h₁,hm,hr.represents₁,hr.represents₂,ae_plus F,ae_pos F]
      with x h he hξ hη hx hp
    rw [right_of_mem _ _ _ _ _ hx,h]
    change _ = (v.1 x + ((Complex.I * t) • v.2 : H F) x) / F.φ x
    rw [he, Pi.smul_apply,smul_eq_mul,hξ,hη,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hp.2.ne']
  · filter_upwards [h₂,hm,hr.represents₁,hr.represents₂,ae_plus F,ae_pos F]
      with x h he hξ hη hx hp
    rw [left_of_mem _ _ _ _ _ hx,h]
    change _ = (((Complex.I * t) • v.2 : H F) x - v.1 x) / F.φ x
    rw [he,Pi.smul_apply,smul_eq_mul,hξ,hη,Complex.ofReal_mul,Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hp.2.ne']

theorem source_eq (hr : Representatives F P τ v N δ) (t : ℝ) :
    source F P v τ t =ᵐ[ν F] fun y => (p F y : ℂ) * energy F (eigenmode F v t Complex.I) y := by
  filter_upwards [represents_energy F P v hr t] with x hx
  rw [source,hx]

theorem source_integrable (hr : Representatives F P τ v N δ) (t : ℝ) :
    Integrable (source F P v τ t) (ν F) :=
  (source_mem F _).congr (source_eq F P v hr t).symm

theorem potential_eq (hr : Representatives F P τ v N δ) (t x : ℝ) :
    potential F P v τ t x = conv F P.G
      (fun y => (p F y : ℂ) * energy F (eigenmode F v t Complex.I) y) x := by
  rw [potential,conv,conv]
  apply integral_congr_ae
  have h := (ae_restrict_iff' (both_measurable F)).mp (source_eq F P v hr t)
  filter_upwards [h] with y hy
  by_cases hmem : y ∈ both F
  · rw [indicator_of_mem hmem, indicator_of_mem hmem,hy hmem]
  · rw [indicator_of_notMem hmem,indicator_of_notMem hmem]

lemma row_smul (G : Kernel) (s : ℝ) (w : H F) (a : ℂ) (x : ℝ) :
    row F (kernel F G s) (a • w) x = a * row F (kernel F G s) w x := by
  rw [row,row,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a w] with y hy
  rw [mulProfile,hy,Pi.smul_apply,smul_eq_mul,mulProfile]
  ring

/-- An algebraic identity common to both reflected equations. -/
lemma factor {u t τ g h : ℝ} (he : t^2 = τ^2) :
    (((u*g + τ^2*h : ℝ) : ℂ) + Complex.I*t*((u*h-g : ℝ) : ℂ) =
      ((u : ℂ) - Complex.I*t) * ((g : ℂ) + Complex.I*t*(h : ℂ))) ∧
    (((u*g + τ^2*h : ℝ) : ℂ) - Complex.I*t*((u*h-g : ℝ) : ℂ) =
      (-(u : ℂ) - Complex.I*t) * (Complex.I*t*(h : ℂ) - (g : ℂ))) := by
  rw [← he]
  push_cast
  constructor <;> ring_nf <;> simp [Complex.I_sq]

/-- The pointwise convolution identity includes all four endpoints. -/
theorem potential_identity (hr : Representatives F P τ v N δ)
    (hp : RealPair F P τ v) (ht : 0 < τ) (he : t^2 = τ^2) :
    ∀ x ∈ both F, potential F P v τ t x =
      (background F P x - Complex.I*t) * graph F P v τ t x := by
  refine on_branches F ?_ ?_
  · intro x hx
    rw [potential_eq F P v hr,conv_pos F P _ hx,background_pos,right_of_mem F P v τ t hx]
    change row F (kernel F P.G 1) v.1 x + row F (kernel F P.G (-1)) ((Complex.I*t) • v.2) x = _
    obtain ⟨h₁,h₂⟩ := system F P v ht x
    rw [row_smul, real_row F _ _ hp.2.1,real_row F _ _ hp.2.2,← h₁,← h₂]
    exact (factor he).1
  · intro x hx
    rw [potential_eq F P v hr,conv_neg F P _ hx,background_neg,left_of_mem F P v τ t hx]
    change row F (kernel F P.G 1) v.1 x - row F (kernel F P.G (-1)) ((Complex.I*t) • v.2) x = _
    obtain ⟨h₁,h₂⟩ := system F P v ht x
    rw [row_smul, real_row F _ _ hp.2.1,real_row F _ _ hp.2.2,← h₁,← h₂]
    exact (factor he).2

theorem equation (hr : Representatives F P τ v N δ) (hp : RealPair F P τ v)
    (ht : 0 < τ) (he : t^2 = τ^2) (x : ℝ) (hx : x ∈ both F) :
    ((P.κ*t : ℝ) : ℂ) * graph F P v τ t x =
      Complex.I*P.κ * (-background F P x * graph F P v τ t x + potential F P v τ t x) ∧
    graph F P v τ t x = potential F P v τ t x / (background F P x - Complex.I*t) := by
  have hn : t ≠ 0 := by intro h; rw [h] at he; nlinarith
  have hd : background F P x - Complex.I*t ≠ 0 := by
    intro hz
    rw [background_pos] at hz
    have h := congrArg Complex.im hz
    simp at h
    exact hn h
  rw [potential_identity F P v hr hp ht he x hx, Complex.ofReal_mul]
  constructor
  · ring_nf
    simp [Complex.I_sq]
  · rw [mul_div_cancel_left₀ _ hd]

/-- At zero the odd part of the density cancels. -/
theorem potential_zero (hr : Representatives F P τ v N δ)
    (hp : RealPair F P τ v) (t : ℝ) :
    potential F P v τ t 0 =
      ((2 * ∫ y, P.G.V y * F.φ y * (v.1 y).re ∂μ F : ℝ) : ℂ) := by
  let e := eigenmode F v t Complex.I
  rw [potential_eq F P v hr, conv_split F P.G _ (source_mem F (energy F e)),← integral_const_mul,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [(energy_source F e).1, (energy_source F e).2, hp.2.1] with y h₁ h₂ hy
  rw [h₁,h₂,zero_add,zero_sub,P.G.even]
  have h : ((v.1 y).re : ℂ) = v.1 y := Complex.ext rfl hy.symm
  push_cast
  rw [h]
  change _ * (_ * (v.1 y + _)) + _ * (_ * (v.1 y - _)) = _
  ring

theorem origin_positive (r : Regime) (hr : Representatives F (physical r) τ v N δ) :
    0 < ∫ y, (physical r).G.V y * F.φ y * (v.1 y).re ∂μ F := by
  let g := first F (physical r) τ v
  let f := fun y => FrozenKernel.G r.α r.κ y * F.φ y * (F.φ y * g y)
  have he : (fun y => (physical r).G.V y * F.φ y * (v.1 y).re) =ᵐ[μ F] f := by
    filter_upwards [hr.represents₁] with y hy
    rw [hy,Complex.ofReal_re]
    rfl
  have hf : Integrable f (μ F) :=
    (((FrozenKernel.G_continuous r.hα r.h1 r.hk.le).mul F.smooth.continuous).mul
      (F.smooth.continuous.mul hr.smooth₁.continuous)).integrableOn_Icc
  have hpos (y : ℝ) (hy : y ∈ Ioo (1-F.ε) (1+F.ε)) : 0 < f y :=
    mul_pos (mul_pos (FrozenKernel.G_pos r.h1 r.hk _) (F.pos _ hy)) (hr.interior y hy).1
  rw [integral_congr_ae he]
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_interior F).mono fun y hy => (hpos y hy).le) hf).mpr ?_
  refine lt_of_lt_of_le ?_ (measure_mono
    (show Ioo (1-F.ε) (1+F.ε) ⊆ Function.support f from fun y hy => (hpos y hy).ne'))
  rw [μ,plus,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Icc_self]
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr (left_lt_right F)

theorem potential_positive (r : Regime) (hr : Representatives F (physical r) τ v N δ)
    (hp : RealPair F (physical r) τ v) (t : ℝ) :
    0 < potential F (physical r) v τ t 0 := by
  rw [potential_zero F _ v hr hp,Complex.zero_lt_real]
  exact mul_pos (by norm_num) (origin_positive F v r hr)

theorem signed_mode (hp : RealPair F P τ v) (he : t ^ 2 = τ ^ 2) :
    RealPair F P t v := by simpa only [RealPair,he] using hp

theorem mode_eigen (hp : RealPair F P τ v) (he : t ^ 2 = τ ^ 2) :
    Ablock F P (v.1, (Complex.I * t) • v.2) =
      ((P.κ*t : ℝ) : ℂ) • (v.1, (Complex.I * t) • v.2) :=
  congrArg (coords F) (WeightedGroup.mode_eigen F P (signed_mode F P v hp he))

/-- Algebraic simplicity identifies every vector of the relevant
eigenspace with a scalar multiple of the explicit pair. -/
theorem proportional (hp : RealPair F P τ v) (ht : Unstable F P d c C τ)
    (he : t = τ ∨ t = -τ) {w : H F × H F}
    (hw : Ablock F P w = ((P.κ*t : ℝ) : ℂ) • w) :
    ∃ a : ℂ, w = a • (v.1, (Complex.I * t) • v.2) := by
  let z := ((P.κ*t : ℝ) : ℂ)
  have hz : z ∈ spectrum ℂ (Ablock F P) := by
    apply (ht.real _).mpr
    rcases he with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_neg _ _)
  obtain ⟨u,_,_,hu⟩ := ht.algebraic _ hz
  have h₁ (x : H F × H F) (h : Ablock F P x = z • x) : ∃ q : ℂ, x = q • u := by
    apply hu 1
    rw [pow_one]
    change Ablock F P x - z • x = 0
    rw [h,sub_self]
  have he' : t^2 = τ^2 := he.elim (congrArg (· ^ 2)) (fun h => by rw [h,neg_sq])
  obtain ⟨a,ha⟩ := h₁ _ (mode_eigen F P v hp he')
  obtain ⟨b,hb⟩ := h₁ w hw
  have hne : a ≠ 0 := by
    intro h
    have hx := congrArg Prod.fst ha
    simp [h] at hx
    have hn := hp.1.2.2.1
    rw [hx,inner_zero_left] at hn
    exact zero_ne_one hn
  exact ⟨b/a,by rw [ha,smul_smul,div_mul_cancel₀ _ hne,hb]⟩

/-- The positive-overlap normalization fixes the phase. This gives
the pointwise sign of representatives of every eigenvector satisfying
the normalization, for both rates. -/
theorem normalized_sign (hr : Representatives F P τ v N δ)
    (hp : RealPair F P τ v) (ht : Unstable F P d c C τ)
    (he : t = τ ∨ t = -τ) {w : H F × H F}
    (hw : Ablock F P w = ((P.κ*t : ℝ) : ℂ) • w)
    (ha : 0 < ⟪profile F,w.1⟫_ℂ) :
    ∃ (q : H F) (a : ℝ), 0 < a ∧ K F P q = w.1 ∧ w.2 = (Complex.I*t) • q ∧
      Represents F w.1 (fun x => a * first F P τ v x) ∧
      Represents F q (fun x => a * second F P τ v x) ∧
      ∀ x ∈ Ioo (1-F.ε) (1+F.ε), 0 < F.φ x * (a * first F P τ v x) ∧
        0 < F.φ x * (a * second F P τ v x) := by
  obtain ⟨b,rfl⟩ := proportional F P v hp ht he hw
  obtain ⟨a,ha',hinner⟩ := hp.1.2.2.2
  change 0 < ⟪profile F, b • v.1⟫_ℂ at ha
  rw [inner_smul_right,hinner] at ha
  obtain ⟨h₁,h₂⟩ := Complex.lt_def.mp ha
  simp [Complex.mul_re] at h₁
  simp [Complex.mul_im,ha'.ne'] at h₂
  have hb : b = (b.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h₂)
  have hpos : 0 < b.re := pos_of_mul_pos_left h₁ ha'.le
  refine ⟨b • v.2,b.re,hpos,?_,?_,?_,?_,fun x hx => ?_⟩
  · rw [map_smul,hp.1.1]
    rfl
  · exact smul_comm b _ v.2
  · filter_upwards [Lp.coeFn_smul b v.1,hr.represents₁] with x hs h
    change (b • v.1 : H F) x = _
    rw [hs,Pi.smul_apply,smul_eq_mul,h]
    push_cast
    conv_lhs => lhs; rw [hb]
    ring
  · filter_upwards [Lp.coeFn_smul b v.2,hr.represents₂] with x hs h
    rw [hs,Pi.smul_apply,smul_eq_mul,h]
    push_cast
    conv_lhs => lhs; rw [hb]
    ring
  · rw [mul_left_comm _ b.re,mul_left_comm (F.φ x) b.re]
    exact ⟨mul_pos hpos (hr.interior x hx).1,mul_pos hpos (hr.interior x hx).2⟩

section Derivatives

lemma complex_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => (f y : ℂ)) x = ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,funext ih]
    exact ((hf.differentiable_iteratedDeriv n (by simp) x).hasDerivAt.ofReal_comp).deriv

lemma branch_norm (hr : Representatives F P τ v N δ) (t : ℝ) (n : ℕ) (x : ℝ) :
    let b := |iteratedDeriv n (first F P τ v) x| + |t| * |iteratedDeriv n (second F P τ v) x|
    ‖iteratedDeriv n (rightGraph F P v τ t) x‖ ≤ b ∧
      ‖iteratedDeriv n (leftGraph F P v τ t) (-x)‖ ≤ b := by
  intro b
  let f := fun x => (first F P τ v x : ℂ)
  let g := fun x => (second F P τ v x : ℂ)
  let h := fun x => Complex.I * t * g x
  have hf : ContDiff ℝ n f := (Complex.ofRealCLM.contDiff.comp hr.smooth₁).of_le (by simp)
  have hg : ContDiff ℝ n g := (Complex.ofRealCLM.contDiff.comp hr.smooth₂).of_le (by simp)
  have hh : ContDiff ℝ n h := contDiff_const.mul hg
  have hf' : ‖iteratedDeriv n f x‖ = |iteratedDeriv n (first F P τ v) x| := by
    dsimp only [f]
    rw [complex_derivative hr.smooth₁,Complex.norm_real,Real.norm_eq_abs]
  have hh' : ‖iteratedDeriv n h x‖ = |t| * |iteratedDeriv n (second F P τ v) x| := by
    dsimp only [h,g]
    rw [iteratedDeriv_const_mul_field,complex_derivative hr.smooth₂,norm_mul,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · change ‖iteratedDeriv n (f+h) x‖ ≤ _
    rw [iteratedDeriv_add hf.contDiffAt hh.contDiffAt]
    exact (norm_add_le _ _).trans_eq (congrArg₂ (· + ·) hf' hh')
  · change ‖iteratedDeriv n (fun y => (h-f) (-y)) (-x)‖ ≤ _
    rw [iteratedDeriv_comp_neg,neg_neg,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      iteratedDeriv_sub hh.contDiffAt hf.contDiffAt]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [hh',hf',add_comm]

lemma sum_bound (t : ℝ) :
    ‖v.1‖ + |t| * ‖v.2‖ ≤ 2 * ‖eigenmode F v t Complex.I‖ := by
  have h := eigenmode_sq (F := F) (p := v) (τ := t) Complex.norm_I
  have h₁ : ‖v.1‖ ≤ ‖eigenmode F v t Complex.I‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : |t| * ‖v.2‖ ≤ ‖eigenmode F v t Complex.I‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [h,mul_pow,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  linarith only [h₁,h₂]

/-- A bound on each real derivative on the positive branch bounds the
same derivative on the whole closed graph, with the Hilbert product norm. -/
theorem graph_derivative (hr : Representatives F P τ v N δ) (t : ℝ) (n : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hn : ∀ x ∈ plus F,
      |iteratedDeriv n (first F P τ v) x| ≤ M * ‖v.1‖ ∧
      |iteratedDeriv n (second F P τ v) x| ≤ M * ‖v.2‖) :
    ∀ x ∈ both F, ‖iteratedDeriv n (graph F P v τ t) x‖ ≤ 2 * M * ‖eigenmode F v t Complex.I‖ := by
  have h (x : ℝ) (hx : x ∈ plus F) :
      |iteratedDeriv n (first F P τ v) x| + |t| * |iteratedDeriv n (second F P τ v) x| ≤
        2 * M * ‖eigenmode F v t Complex.I‖ := by
    refine (add_le_add (hn x hx).1 (mul_le_mul_of_nonneg_left (hn x hx).2 (abs_nonneg t))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (sum_bound F v t) hM]
  refine on_branches F ?_ ?_
  · intro x hx
    rw [(right_near F P v τ t hx).iteratedDeriv_eq n]
    exact (branch_norm F P v hr t n x).1.trans (h x hx)
  · intro x hx
    rw [(left_near F P v τ t hx).iteratedDeriv_eq n]
    exact (branch_norm F P v hr t n x).2.trans (h x hx)

end Derivatives

section Scale

/-- Convert the Hilbert product energy to the norm of its first coordinate
without using a lower cutoff in κ. -/
theorem norm_scale (hc : 0 < c) (hC : 0 < C)
    (ht : Unstable F P d c C τ) (hs : Sizes F P v c C k δ) (he : t^2 = τ^2) :
    ‖eigenmode F v t Complex.I‖ ≤ √(1 + 8*C / c^2) *
      √(1 + |m F P| / θ P) * ‖v.1‖ := by
  have hθ := θ_pos P
  have h₁ := pow_le_pow_left₀ (by positivity) (hs.lower.trans hs.width.1) 2
  rw [mul_pow,div_pow,Real.sq_sqrt hc.le, Real.sq_sqrt hθ.le] at h₁
  have h₂ := pow_le_pow_left₀ (by positivity) hs.height.2 2
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hθ.le] at h₂
  have h₃ : t^2 * ‖v.2‖^2 ≤ (2*C / c) * |m F P| := by
    rw [he]
    refine (mul_le_mul_of_nonneg_right ht.upper (sq_nonneg _)).trans ?_
    rw [le_div_iff₀ hc] at h₂
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*C * |m F P| by positivity)]
  have h₄ : (2*C / c) * |m F P| ≤ (8*C / c^2) * (|m F P| / θ P) * ‖v.1‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    field_simp
    norm_num [mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [eigenmode_sq Complex.norm_I,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have hA : 0 ≤ (8*C / c^2) * ‖v.1‖ ^ 2 := by positivity
  have hB : 0 ≤ (|m F P| / θ P) * ‖v.1‖ ^ 2 := by positivity
  linarith only [hA,hB,h₃.trans h₄]

/-- A uniform upper bound for κ on the unstable region, and the size of
the negative part of m. These are the only frequency inputs used below. -/
lemma unstable_window {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ F : Front, error α F.ε ≤ d₀ α →
      ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        r.κ ≤ R ∧ |m F (physical r)| ≤ 2 * FrozenKernel.g α * r.κ ^ (α-1) := by
  obtain ⟨R,hR,hb⟩ := CriticalBand.high_scale ha h1
  refine ⟨max 1 R,le_max_left _ _,?_⟩
  intro F hε r hr hm
  subst α
  have hi : Dispersion.input ha h1 r.hB r.κ = physical r := by
    simp [Dispersion.input, Dispersion.regime, r.hk]
  have hl := CriticalBand.m_lower ha h1 r.hB F hε r.hk
  rw [hi] at hl
  have hd := d₀_pos ha h1
  have hB := r.hB
  constructor
  · refine le_trans ?_ (le_max_right _ _)
    by_contra! hx
    linarith only [hl, hm, hb _ hx.le, mul_nonneg hd.le hB]
  · rw [abs_of_neg hm]
    linarith only [hl, hd, mul_nonneg hd.le hB]

lemma weighted_power {α κ R : ℝ} (ha : 0 < α) (hk : 0 < κ) (hR : 1 ≤ R)
    (h : κ ≤ R) :
    κ ^ (1+α) ≤ R ^ (1+α) * min 1 (κ ^ (1+α)) := by
  have hα : 0 ≤ 1+α := by linarith
  rcases le_total 1 (κ ^ (1+α)) with hp | hp
  · rw [min_eq_left hp,mul_one]
    exact Real.rpow_le_rpow hk.le h hα
  · rw [min_eq_right hp]
    exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hk _).le (Real.one_le_rpow hR hα)

lemma scaled_window {R : ℝ} (hR : 1 ≤ R) (r : Regime)
    (hk : r.κ ≤ R) (hm : |m F (physical r)| ≤ 2 * FrozenKernel.g r.α * r.κ ^ (r.α-1)) :
    √(1 + |m F (physical r)| / θ (physical r)) ≤
      √(R^2 + 2 * FrozenKernel.g r.α * R ^ (1+r.α)) / r.κ := by
  let P := physical r
  have hθ := θ_pos P
  have hg := FrozenKernel.g_pos r.h1
  have hκ := r.hk
  have hp : 0 < R := by linarith
  have hl : min 1 (r.κ ^ (1+r.α)) ≤ θ P := le_add_of_nonneg_left r.hB
  have h₁ := (weighted_power r.hα hκ hR hk).trans
    (mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hp _).le)
  have h₂ : r.κ ^ 2 * |m F P| ≤ 2 * FrozenKernel.g r.α * (R ^ (1+r.α) * θ P) := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg r.κ)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hκ,
      show (↑(2:ℕ) : ℝ) + (r.α - 1) = 1 + r.α by push_cast; ring]
  have h₃ : |m F P| / θ P * r.κ ^ 2 ≤ 2 * FrozenKernel.g r.α * R ^ (1+r.α) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hθ,mul_comm |m F P|,mul_assoc (2 * FrozenKernel.g r.α)]
    exact h₂
  change √(1 + |m F P| / θ P) ≤ _
  rw [le_div_iff₀ hκ]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [h₃,pow_le_pow_left₀ hκ.le hk 2]

theorem uniform_scale {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : Front, error α F.ε ≤ d₀ α →
      ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        √(1 + |m F (physical r)| / θ (physical r)) ≤ A / r.κ := by
  obtain ⟨R,hR,h⟩ := unstable_window ha h1
  have hp : 0 < R := by linarith
  have hg := FrozenKernel.g_pos h1
  refine ⟨√(R^2 + 2 * FrozenKernel.g α * R ^ (1+α)),by positivity,?_⟩
  intro F hε r hr hm
  subst α
  obtain ⟨hk,hb⟩ := h F hε r rfl hm
  exact scaled_window F hR r hk hb

end Scale

theorem unique_both : UniqueDiffOn ℝ (both F) := by
  rintro x (hx | hx)
  · exact (uniqueDiffOn_Icc (left_lt_right F) _ hx).mono subset_union_left
  · have h : -x ∈ Icc (1-F.ε) (1+F.ε) := hx
    have hx' : x ∈ Icc (-(1+F.ε)) (-(1-F.ε)) := by
      constructor <;> linarith [h.1,h.2]
    refine (uniqueDiffOn_Icc (neg_lt_neg (left_lt_right F)) _ hx').mono ?_
    intro y hy
    right
    change -y ∈ Icc (1-F.ε) (1+F.ε)
    constructor <;> linarith [hy.1,hy.2]

/-- The graph conclusions of (fr:smooth)(iii), for a common choice of
the two real modes. The bounds on individual derivatives pass from those
two modes by graph_derivative. -/
structure Branch (τ t A B : ℝ) : Prop where
  eigen : Ablock F P (v.1, (Complex.I * t) • v.2) =
    ((P.κ*t : ℝ) : ℂ) • (v.1, (Complex.I * t) • v.2)
  weighted : graph F P v τ t =ᵐ[ν F] ⇑(energy F (eigenmode F v t Complex.I))
  smooth : ∀ x ∈ both F, ContDiffAt ℝ ∞ (graph F P v τ t) x
  law : ∀ x ∈ both F, ((P.κ*t : ℝ) : ℂ) * graph F P v τ t x =
      Complex.I*P.κ * (-background F P x * graph F P v τ t x + potential F P v τ t x) ∧
      graph F P v τ t x = potential F P v τ t x / (background F P x - Complex.I*t)
  center : potential F P v τ t 0 =
      ((2 * ∫ y, P.G.V y * F.φ y * (v.1 y).re ∂μ F : ℝ) : ℂ)
  positive : 0 < potential F P v τ t 0
  scale : ‖eigenmode F v t Complex.I‖ ≤ A * √(1 + |m F P| / θ P) * ‖v.1‖
  frequency : √(1 + |m F P| / θ P) ≤ B / P.κ

theorem build_branch (r : Regime) (hc : 0 < c) (hC : 0 < C)
    (ht : Unstable F (physical r) d c C τ) (hp : RealPair F (physical r) τ v)
    (hr : Representatives F (physical r) τ v N δ)
    (hs : Sizes F (physical r) v c C k δ) {B : ℝ}
    (hB : √(1 + |m F (physical r)| / θ (physical r)) ≤ B / r.κ) (he : t ^ 2 = τ^2) :
    Branch F (physical r) v τ t (√(1 + 8*C / c^2)) B :=
  ⟨mode_eigen F _ v hp he,represents_energy F _ v hr _,smooth_graph F _ v hr _,
   equation F _ v hr hp ht.positive he, potential_zero F _ v hr hp t,
   potential_positive F v r hr hp t,norm_scale F _ v hc hC ht hs he,hB⟩

theorem physical_graphs {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C A B N ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧ 0 < N ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
          ∀ v, RealPair F (physical r) τ v →
            Representatives F (physical r) τ v N (error α F.ε) ∧
            Branch F (physical r) v τ τ A B ∧ Branch F (physical r) v τ (-τ) A B := by
  obtain ⟨c,C,k,L,N,ε,hc,hC,_,_,hN,hε,hε',h⟩ := physical_representatives ha h1
  obtain ⟨ε',he,_,hsmall⟩ := admissible_thickness ha h1
  obtain ⟨B,hB,hfreq⟩ := uniform_scale ha h1
  refine ⟨c,C,√(1 + 8*C / c^2),B,N,min ε ε',hc,hC,by positivity,hB,hN,
    lt_min hε he,(min_le_left _ _).trans hε',?_⟩
  intro F hf r hr hm
  obtain ⟨τ,ht,hv⟩ := h F (hf.trans (min_le_left _ _)) r hr hm
  have hbound := hfreq F (hsmall F.ε ⟨F.small.1,hf.trans (min_le_right _ _)⟩) r hr hm
  refine ⟨τ,ht,fun v hp => ?_⟩
  obtain ⟨hs,hrp⟩ := hv v hp
  exact ⟨hrp,build_branch F v r hc hC ht hp hrp hs.sizes hbound rfl,
    build_branch F v r hc hC ht hp hrp hs.sizes hbound (neg_sq τ)⟩

/-- Quantitative form with all vertical derivatives on the closed front,
including the four one-sided jets. -/
structure GraphBounds (τ t A B M : ℝ) (n : ℕ) : Prop where
  jets : ∀ j ≤ n, ∀ x ∈ both F, ‖iteratedDerivWithin j (graph F P v τ t) (both F) x‖ ≤
    M * ‖eigenmode F v t Complex.I‖
  energy : M * ‖eigenmode F v t Complex.I‖ ≤ M*A * √(1 + |m F P| / θ P) * ‖v.1‖
  frequency : M*A * √(1 + |m F P| / θ P) * ‖v.1‖ ≤ M*A*B / P.κ * ‖v.1‖

theorem jets {A B M : ℝ} {n : ℕ} (hr : Representatives F P τ v N δ)
    (hb : Branch F P v τ t A B) (hA : 0 < A) (hM : 0 < M)
    (hn : ∀ j ≤ n, ∀ x ∈ plus F,
      |iteratedDeriv j (first F P τ v) x| ≤ M * ‖v.1‖ ∧
      |iteratedDeriv j (second F P τ v) x| ≤ M * ‖v.2‖) :
    GraphBounds F P v τ t A B (2*M) n := by
  constructor
  · intro j hj x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv (unique_both F)
      ((hb.smooth x hx).of_le (by simp)) hx]
    exact graph_derivative F P v hr t j hM.le (hn j hj) x hx
  · linarith only [mul_le_mul_of_nonneg_left hb.scale (show 0 ≤ 2*M by positivity)]
  · rw [mul_div_assoc (2*M*A) B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.frequency
      (by positivity)) (norm_nonneg _)

/-- Consolidate the finitely many constants with the same derivative cutoff. -/
lemma common_constant {Q : ℕ → ℝ → Prop} (h : ∀ n, ∃ M, 0 < M ∧ Q n M)
    (hmono : ∀ n, ∀ a b, a ≤ b → Q n a → Q n b) (n : ℕ) :
    ∃ M, 0 < M ∧ ∀ j ≤ n, Q j M := by
  induction n with
  | zero =>
    obtain ⟨M,hM,hq⟩ := h 0
    exact ⟨M,hM,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hq⟩
  | succ n ih =>
    obtain ⟨M,hM,hq⟩ := ih
    obtain ⟨M',hM',hq'⟩ := h (n+1)
    refine ⟨max M M',hM.trans_le (le_max_left _ _),fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|ht
    · exact hmono _ _ _ (le_max_right _ _) hq'
    · exact hmono _ _ _ (le_max_left _ _) (hq _ (Nat.le_of_lt_succ ht))

/-- The indicator in the weighted convolution is redundant here, since
the physical density already vanishes off both fronts. -/
theorem source_support (τ t : ℝ) (y : ℝ) (hy : y ∉ both F) :
    source F P v τ t y = 0 := by
  have hz : F.φ y = 0 := by
    apply F.vanishes
    intro hm
    apply hy
    rcases le_total 0 y with h|h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hm)
    · exact Or.inr (by rw [abs_of_nonpos h] at hm; exact hm)
  simp [source,p,hz]

theorem convolution (hr : Representatives F P τ v N δ) (t x : ℝ) :
    Integrable (fun y => (P.G.V (x-y) : ℂ) * ((p F y : ℂ) * graph F P v τ t y)) ∧
      potential F P v τ t x =
        ∫ y, (P.G.V (x-y) : ℂ) * ((p F y : ℂ) * graph F P v τ t y) := by
  have hi := convolution_mem F P.G _ (source_integrable F P v hr t) x
  constructor
  · have hi' := (integrable_indicator_iff (both_measurable F)).mpr hi
    refine hi'.congr ?_
    filter_upwards with y
    by_cases hm : y ∈ both F
    · rw [indicator_of_mem hm]
      rfl
    · change _ = (P.G.V (x-y) : ℂ) * source F P v τ t y
      rw [indicator_of_notMem hm,source_support F P v τ t _ hm,mul_zero]
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hm : y ∈ both F
    · rw [indicator_of_mem hm]
      rfl
    · change _ = (P.G.V (x-y) : ℂ) * source F P v τ t y
      rw [indicator_of_notMem hm,source_support F P v τ t _ hm]

/-- For the inverse notation in (iii), K⁻¹ is the actual inverse unit
of the bounded operator. -/
theorem inverse_formula (h : IsUnit (K F P)) {w q : H F} (he : K F P q = w) :
    (↑h.unit⁻¹ : H F →L[ℂ] H F) w = q := by
  rw [← he]
  exact congrArg (fun a : H F →L[ℂ] H F => a q) h.unit.inv_mul

/-- A common derivative bound for the real modes suffices for every
order through n on either side of the graph. -/
def RealBounds (F : Front) (α : ℝ) (j : ℕ) (M : ℝ) : Prop :=
  ∀ r : Regime, r.α = α → m F (physical r) < 0 → ∀ τ : ℝ, 0 < τ →
    ∀ v, RealPair F (physical r) τ v → ∀ x ∈ plus F,
      |iteratedDeriv j (first F (physical r) τ v) x| ≤ M * ‖v.1‖ ∧
      |iteratedDeriv j (second F (physical r) τ v) x| ≤ M * ‖v.2‖

lemma realBounds_mono (α : ℝ) (j : ℕ) (a b : ℝ) (hab : a ≤ b)
    (h : RealBounds F α j a) : RealBounds F α j b := by
  intro r hr hm τ ht v hv x hx
  obtain ⟨h₁,h₂⟩ := h r hr hm τ ht v hv x hx
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

/-- Lemma 2.6(iii) on the actual front. A single admissible thickness is
selected before every derivative order. The factors A, B and the constants
in the spectral and sign bounds depend only on α. Only M may depend on F
and n. See normalized_sign for arbitrary representatives of the two simple
eigenlines and convolution for the full-line integral. -/
theorem uniform {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C A B N ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < A ∧ 0 < B ∧ 0 < N ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ F : Front, F.ε ≤ ε → ∃ M : ℕ → ℝ, (∀ n, 0 < M n) ∧
      ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
          ∀ v, RealPair F (physical r) τ v →
            Representatives F (physical r) τ v N (error α F.ε) ∧
            ∀ t : ℝ, t = τ ∨ t = -τ →
              Branch F (physical r) v τ t A B ∧ ∀ n, GraphBounds F (physical r) v τ t A B (M n) n := by
  obtain ⟨c,C,A,B,N,ε,hc,hC,hA,hB,hN,hε,hε',hp⟩ := physical_graphs ha h1
  obtain ⟨η,hη,hD⟩ := ModeDerivative.uniform ha h1
  refine ⟨c,C,A,B,N,min ε η,hc,hC,hA,hB,hN,lt_min hε hη,(min_le_left _ _).trans hε',?_⟩
  intro F hf
  choose M hM hjet using common_constant (Q := RealBounds F α)
    (hD F (hf.trans (min_le_right _ _))) (realBounds_mono F α)
  refine ⟨fun n => 2*M n,fun n => mul_pos (by norm_num) (hM n),?_⟩
  intro r hr hm
  obtain ⟨τ,ht,hv⟩ := hp F (hf.trans (min_le_left _ _)) r hr hm
  refine ⟨τ,ht,fun v h => ?_⟩
  obtain ⟨hs,hg,hd⟩ := hv v h
  refine ⟨hs,fun t ht' => ?_⟩
  have hb : Branch F (physical r) v τ t A B := by
    rcases ht' with rfl|rfl
    · exact hg
    · exact hd
  exact ⟨hb,fun n => jets F _ v hs hb hA (hM n) (fun j hj => hjet n j hj r hr hm τ ht.positive v h)⟩

end Gsqg.ModeGraph
