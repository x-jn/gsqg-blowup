module

public import Gsqg.ModeGraph
public import Gsqg.ModeRowDiff
public import Gsqg.CriticalWindow
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# The normalized growing mode near the zero-shear crossing

Lemma 2.6(iv). The reference state is fixed at the zero of the bottom of
the spectrum of D at B = 0. The projection estimate is in complex L²,
with the sign of the real representatives fixed before normalization.
-/

noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ContDiff Topology

namespace Gsqg.ModeAsymptotic

open Weighted WeightedBlock ModeScale ModeSmooth Coercivity CriticalBand CriticalWindow

variable (F : Front) (r₀ r : Regime) {w : H F} {g : ℝ → ℝ}
  {α d c C δ τ S T E N : ℝ} {v : H F × H F}

/-- Data at the reference frequency. The pointwise identity holds also at
the endpoints where it would be invalid to divide directly by φ. -/
structure Base (w : H F) (g : ℝ → ℝ) : Prop where
  shear : r₀.B = 0
  unit : ‖w‖ = 1
  nonneg : Nonnegative F w
  kernel : D F (physical r₀) w = 0
  gap : Gap (D F (physical r₀)) (innerSL ℂ w) (3*d₀ r₀.α)
  rep : Represents F w g
  smooth : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x
  positive : ∀ x ∈ plus F, 1/2 ≤ g x
  field : ∀ x ∈ plus F, d₀ r₀.α ≤ (U F (physical r₀)).value x
  eqn : ∀ x ∈ plus F, (U F (physical r₀)).value x * g x =
    R F (physical r₀).G 1 w x

theorem base (hb : Bounds F (physical r₀) (d₀ r₀.α) c C δ)
    (hδ : 8 * δ ≤ d₀ r₀.α) (hB : r₀.B = 0) (hz : m F (physical r₀) = 0) :
    ∃ w g, Base F r₀ w g := by
  have hd := hb.hd
  obtain ⟨w,g,hw,hn,he,hg,hg'⟩ := positive_ground F r₀ hb (by rw [hz,hB]; positivity) hδ
  have hgap := FrozenGround.ground_gap F r₀ hb (by rw [hz,hB]; positivity) w hw he
  rw [hB,add_zero,mul_one] at hgap
  rw [hz,Complex.ofReal_zero,zero_smul] at he
  refine ⟨w,g,hB,hw,hn,he,hgap,hg,fun x hx => (hg' x hx).1,
    fun x hx => (hg' x hx).2.2,?_,?_⟩
  · intro x hx
    refine le_trans ?_ (U_lower F _ hb x hx)
    change _ ≤ 4 * d₀ r₀.α * (1+r₀.B)
    rw [hB]
    linarith
  · have hc : ContinuousOn g (plus F) :=
      fun x hx => (hg' x hx).1.continuousAt.continuousWithinAt
    change EqOn (fun x => (U F (physical r₀)).value x * g x)
      (R F (physical r₀).G 1 w) (plus F)
    refine Measure.eqOn_Icc_of_ae_eq volume (left_lt_right F).ne ?_
      ((U_smooth F r₀).continuous.continuousOn.mul hc)
      (R_continuous F _ _ _).continuousOn
    filter_upwards [difference_ae F (physical r₀) 1 w, hg, ae_pos F,
      Lp.coeFn_zero ℂ 2 (μ F)] with x h h' hx hzero
    change (D F (physical r₀) w x).re = _ at h
    rw [he,hzero,Pi.zero_apply,Complex.zero_re,h',Complex.ofReal_re] at h
    apply mul_left_cancel₀ hx.2.ne'
    linarith only [h]

/-- Fix the sign using nonnegative representatives, including for a
complex ambient Hilbert space. -/
lemma overlap {p : H F} (hw : Nonnegative F w) (hp : Nonnegative F p) :
    ∃ a : ℝ, 0 ≤ a ∧ ⟪w,p⟫_ℂ = a := by
  refine ⟨∫ x, (w x).re * (p x).re ∂μ F,?_,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [hw,hp] with x hx hy
    exact mul_nonneg hx.1 hy.1
  · rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hw,hp] with x hx hy
    rw [RCLike.inner_apply]
    apply Complex.ext <;> simp [hx.2,hy.2,mul_comm]

lemma lower_norm {A : H F →L[ℂ] H F} {p : H F}
    (hp : d * ‖p‖ ^ 2 ≤ form A p) : d * ‖p‖ ≤ ‖A p‖ := by
  by_cases h : p = 0
  · simp [h]
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
  exact le_trans (le_of_eq (by ring : ‖p‖ * (d * ‖p‖) = d * ‖p‖^2))
    (hp.trans (re_inner_le_norm (𝕜 := ℂ) _ _))

theorem distance {p : H F} (h : Base F r₀ w g) (hu : ‖p‖ = 1)
    (hp : Nonnegative F p) :
    3*d₀ r₀.α * ‖p-w‖ ≤ 2 * ‖D F (physical r₀) p‖ := by
  have hd := d₀_pos r₀.hα r₀.h1
  have hcut := lower_norm F
    (h.gap (cut w p) (cut_perp h.unit p))
  rw [cut_apply,map_sub,map_smul,h.kernel,smul_zero,sub_zero] at hcut
  obtain ⟨a,ha,he⟩ := overlap F h.nonneg hp
  rw [he] at hcut
  have hα : ‖(a : ℂ) • w‖ = a := by
    rw [norm_smul,h.unit,mul_one,Complex.norm_real,Real.norm_of_nonneg ha]
  have hb := abs_norm_sub_norm_le ((a : ℂ) • w) p
  rw [hα,hu,norm_sub_rev] at hb
  have hc := norm_sub_le_norm_sub_add_norm_sub p ((a : ℂ) • w) w
  rw [show (a : ℂ) • w - w = ((a : ℂ) -1) • w by rw [sub_smul,one_smul],norm_smul,h.unit,mul_one,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hc
  linarith only [hcut,mul_le_mul_of_nonneg_left (hc.trans (add_le_add le_rfl hb)) hd.le]

/-- The positive null state and its closed-face quotient are unique. -/
theorem Base.unique {w' : H F} {g' : ℝ → ℝ}
    (h : Base F r₀ w g) (h' : Base F r₀ w' g') :
    w' = w ∧ EqOn g' g (plus F) := by
  have hd := distance F r₀ h h'.unit h'.nonneg
  rw [h'.kernel,norm_zero,mul_zero] at hd
  have he : w' = w := by
    by_contra hne
    exact (mul_pos (mul_pos (by norm_num) (d₀_pos r₀.hα r₀.h1))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hd
  refine ⟨he,ModeSmooth.unique F (show Represents F w g' by rw [← he]; exact h'.rep) h.rep ?_ ?_⟩
  · exact fun x hx => (h'.smooth x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h.smooth x hx).continuousAt.continuousWithinAt

lemma Base.interior (h : Base F r₀ w g) {x : ℝ} (hx : x ∈ Ioo (1-F.ε) (1+F.ε)) :
    0 < F.φ x * g x :=
  mul_pos (F.pos _ hx) (lt_of_lt_of_le (by norm_num) (h.positive x ⟨hx.1.le,hx.2.le⟩))

/-- The compact rectangle stays away from zero frequency, including at
zero shear. Hence the operator bound holds uniformly on the whole window. -/
theorem operator_shift (hB : r₀.B = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ / 2 ≤ r.κ →
      r.κ ≤ r₀.κ → r.B ≤ 1 →
      ‖D F (physical r₀) - D F (physical r)‖ ≤ L * (r₀.κ - r.κ + r.B) := by
  let box := Icc (r₀.κ/2) r₀.κ ×ˢ Icc (0 : ℝ) 1
  have hc : ContDiffOn ℝ 1 (FrozenParam.family F r₀.hα r₀.h1 1) box := by
    intro x hx
    exact (FrozenParam.family_analytic F r₀.hα r₀.h1 1
      (show 0 < x.1 from (half_pos r₀.hk).trans_le hx.1.1)).contDiffAt.contDiffWithinAt
  obtain ⟨L,hL⟩ := hc.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨L+1,by positivity,?_⟩
  intro r hr hhalf hk hb
  have h := hL.dist_le_mul _ (show (r₀.κ,r₀.B) ∈ box from
    ⟨⟨half_le_self r₀.hk.le, le_rfl⟩,by rw [hB]; exact ⟨le_rfl,zero_le_one⟩⟩)
    _ (show (r.κ,r.B) ∈ box from ⟨⟨hhalf,hk⟩,r.hB,hb⟩)
  have hi : FrozenParam.family F r₀.hα r₀.h1 1 (r.κ,r.B) = D F (physical r) := by
    rw [← show FrozenParam.family F r.hα r.h1 1 (r.κ,r.B) = D F (physical r) from
      FrozenParam.family_physical F r 1]
    congr 1
    exact hr.symm
  rw [dist_eq_norm,FrozenParam.family_physical,hi,Prod.dist_eq,Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hk),hB,zero_sub,abs_neg,abs_of_nonneg r.hB] at h
  exact h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (max_le (le_add_of_nonneg_right r.hB) (le_add_of_nonneg_left (sub_nonneg.mpr hk)))
    (le_max_of_le_right r.hB) (by positivity))

def scale (v : H F × H F) : ℝ := ‖v.1‖⁻¹

/-- The growing vector in the normalization of part (iv). -/
def P (v : H F × H F) : H F := (scale F v : ℂ) • v.1

def eta (v : H F × H F) : H F := (scale F v : ℂ) • v.2

def Q (τ : ℝ) (v : H F × H F) : H F := (Complex.I * τ) • eta F v

def p (τ : ℝ) (v : H F × H F) (x : ℝ) := scale F v * first F (physical r) τ v x

def e (τ : ℝ) (v : H F × H F) (x : ℝ) := scale F v * second F (physical r) τ v x

def q (τ : ℝ) (v : H F × H F) (x : ℝ) : ℂ := Complex.I * τ * e F r τ v x

def ψ (τ : ℝ) (v : H F × H F) (g : ℝ → ℝ) (x : ℝ) := p F r τ v x - g x

def size := r₀.κ - r.κ + r.B

lemma unit (hv : RealPair F (physical r) τ v) : ‖P F v‖ = 1 := by
  have h : v.1 ≠ 0 := fun hn => by
    have := hv.1.2.2.1
    rw [hn,inner_zero_left] at this
    exact zero_ne_one this
  rw [P,norm_smul,Complex.norm_real,scale,Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

lemma equations (hv : RealPair F (physical r) τ v) :
    K F (physical r) (eta F v) = P F v ∧
    D F (physical r) (P F v) = ((-τ^2 : ℝ) : ℂ) • eta F v := by
  unfold P eta
  rw [map_smul,hv.1.1,map_smul,hv.1.2.1,smul_comm]
  exact ⟨rfl,rfl⟩

lemma p_rep (hr : Representatives F (physical r) τ v N δ) :
    Represents F (P F v) (p F r τ v) := by
  filter_upwards [hr.represents₁,Lp.coeFn_smul (scale F v : ℂ) v.1] with x ha hb
  simp only [P,hb,Pi.smul_apply,smul_eq_mul,ha,p,Complex.ofReal_mul]
  ring

lemma p_nonneg (hr : Representatives F (physical r) τ v N δ) :
    Nonnegative F (P F v) := by
  filter_upwards [p_rep F r hr,ae_plus F,ae_pos F] with x ha hx hx'
  rw [ha,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨mul_nonneg hx'.2.le (mul_nonneg (by unfold scale; positivity) (hr.positive x hx).le),rfl⟩

lemma q_rep (hr : Representatives F (physical r) τ v N δ) :
    ∀ᵐ x ∂μ F, Q F τ v x = (F.φ x : ℂ) * q F r τ v x := by
  filter_upwards [hr.represents₂,Lp.coeFn_smul (scale F v : ℂ) v.2,
    Lp.coeFn_smul (Complex.I * τ) (eta F v)] with x ha hb hc
  rw [Q,hc,Pi.smul_apply,smul_eq_mul,eta,hb,Pi.smul_apply,smul_eq_mul,ha,q,e]
  simp only [Complex.ofReal_mul]
  ring

lemma ψ_rep (h : Base F r₀ w g) (hr : Representatives F (physical r) τ v N δ) :
    Represents F (P F v - w) (ψ F r τ v g) := by
  filter_upwards [p_rep F r hr,h.rep,Lp.coeFn_sub (P F v) w] with x ha hb hc
  simp only [hc,Pi.sub_apply,ha,hb,ψ,mul_sub,Complex.ofReal_sub]

lemma operator_residual (hv : RealPair F (physical r) τ v) :
    ‖D F (physical r₀) (P F v)‖ ≤
      ‖D F (physical r₀) - D F (physical r)‖ + τ^2 * ‖eta F v‖ := by
  let A := D F (physical r₀) - D F (physical r)
  have h : D F (physical r₀) (P F v) =
      A (P F v) + ((-τ^2 : ℝ) : ℂ) • eta F v := by
    rw [← (equations F r hv).2]
    exact (sub_add_cancel _ _).symm
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [unit F r hv,mul_one] using A.le_opNorm (P F v)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg τ)]

lemma eta_bound (hb : Bounds F (physical r) d c C δ)
    (hr : r.α = r₀.α) (hk : r₀.κ / 2 ≤ r.κ) (hv : RealPair F (physical r) τ v) :
    ‖eta F v‖ ≤ 1 / (c * min 1 ((r₀.κ/2) ^ (1+r₀.α))) := by
  have hh : 0 < r₀.κ/2 := half_pos r₀.hk
  have hc := hb.hc
  have hθ : min 1 ((r₀.κ/2) ^ (1+r₀.α)) ≤ θ (physical r) := by
    change _ ≤ r.B + min 1 (r.κ ^ (1+r.α))
    rw [hr]
    exact (min_le_min le_rfl (Real.rpow_le_rpow hh.le hk
      (add_nonneg zero_le_one r₀.hα.le))).trans (le_add_of_nonneg_left r.hB)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have h := lower_norm F (K_lower F _ hb (eta F v))
  rw [(equations F r hv).1,unit F r hv] at h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ hc.le) (norm_nonneg _)).trans h

/-- A uniform rate bound obtained from the spectral crossing, keeping
κc(B) rather than replacing it by the larger zero-shear threshold. -/
theorem rate (ha : 0 < α) (h1 : α < 1) (h : Thin α F)
    (hC : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ ∀ r : Regime, r.α = α → critical ha h1 h 0 / 2 ≤ r.κ →
      r.κ < critical ha h1 h r.B → r.B ≤ 1 →
      m F (physical r) < 0 ∧ ∀ d c τ, Unstable F (physical r) d c C τ →
        τ^2 ≤ T * (critical ha h1 h r.B - r.κ) := by
  let a := critical ha h1 h 0 / 2
  have h0 := critical_spec ha h1 h (le_refl 0)
  have hh : 0 < a := half_pos h0.pos
  have hu := upper_pos h1
  refine ⟨2*C * (upper α * (a ^ (α-1) / a)) * 2,by positivity,?_⟩
  intro r hr hk hl hb
  subst α
  have hs := critical_spec ha h1 h r.hB
  have hc := (critical_decreases ha h1 h).antitoneOn
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show r.B ∈ Ici 0 from r.hB) r.hB
  have hi : Dispersion.input ha h1 r.hB r.κ = physical r := by
    simp [Dispersion.input,Dispersion.regime,r.hk]
  have hm := hs.left r.κ ⟨r.hk,hl⟩
  have hμ := (near_bounds hs hh (show r.κ ∈ Icc a _ from ⟨hk,hl.le.trans hc⟩)
    ⟨hk.trans hl.le,hc⟩).2
  rw [hi] at hm hμ
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl.le)] at hμ
  refine ⟨hm,?_⟩
  intro d c τ ht
  have hθ : θ (physical r) ≤ 2 := by
    change r.B + min 1 _ ≤ 2
    exact (add_le_add hb (min_le_left _ _)).trans (by norm_num)
  refine ht.upper.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hμ (by positivity)) hθ
    (θ_pos _).le (mul_nonneg (by positivity) ((abs_nonneg _).trans hμ))).trans ?_)
  exact le_of_eq (by ring)

/-- All the zeroth order Hilbert-space estimates needed below. -/
structure Near (w : H F) (r : Regime) (τ : ℝ) (v : H F × H F) (S T E : ℝ) : Prop where
  exponent : r.α = r₀.α
  half : r₀.κ/2 ≤ r.κ
  below : r.κ ≤ r₀.κ
  negative : m F (physical r) < 0
  positive : 0 < τ
  pair : RealPair F (physical r) τ v
  rep : ∃ N δ, Representatives F (physical r) τ v N δ
  eta_norm : ‖eta F v‖ ≤ S
  square : τ^2 ≤ T * size r₀ r
  residual : ‖P F v - w‖ ≤ E * size r₀ r

lemma size_nonneg (h : Near F r₀ w r τ v S T E) : 0 ≤ size r₀ r :=
  add_nonneg (sub_nonneg.mpr h.below) r.hB

theorem near (h : Base F r₀ w g) (hT : 0 < T) (hc : 0 < c) :
    ∃ S E : ℝ, 0 < S ∧ 0 < E ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ / 2 ≤ r.κ →
      r.κ ≤ r₀.κ → r.B ≤ 1 → ∀ d C δ, Bounds F (physical r) d c C δ →
      m F (physical r) < 0 → ∀ τ, 0 < τ → τ^2 ≤ T * size r₀ r →
      ∀ v, RealPair F (physical r) τ v → ∀ N δ', Representatives F (physical r) τ v N δ' →
      Near F r₀ w r τ v S T E := by
  obtain ⟨L,hL,hop⟩ := operator_shift F r₀ h.shear
  let S := 1 / (c * min 1 ((r₀.κ/2) ^ (1+r₀.α)))
  have hh := half_pos r₀.hk
  have hS : 0 < S := by unfold S; positivity
  have hd := d₀_pos r₀.hα r₀.h1
  refine ⟨S,2 * (L+T*S) / (3*d₀ r₀.α),hS,by positivity,?_⟩
  intro r hr hk hl hb d C δ hbound hm τ ht ht' v hv N δ' hv'
  have he := eta_bound F r₀ r hbound hr hk hv
  refine ⟨hr,hk,hl,hm,ht,hv,⟨N,δ',hv'⟩,he,ht',?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  have hd' := distance F r₀ h (unit F r hv) (p_nonneg F r hv')
  refine hd'.trans ((mul_le_mul_of_nonneg_left ((operator_residual F r₀ r hv).trans
    (add_le_add (hop r hr hk hl hb) (mul_le_mul ht' he (norm_nonneg _)
      ((sq_nonneg _).trans ht')))) (by norm_num : (0:ℝ)≤2)).trans ?_)
  exact le_of_eq (by unfold size S; ring)

/-- Real forms of the two normalized quotients. -/
lemma p_smooth (h : Near F r₀ w r τ v S T E) : ContDiff ℝ ∞ (p F r τ v) :=
  contDiff_const.mul (smooth F v r h.positive h.pair).1

lemma e_smooth (h : Near F r₀ w r τ v S T E) : ContDiff ℝ ∞ (e F r τ v) :=
  contDiff_const.mul (smooth F v r h.positive h.pair).2

lemma ψ_smooth (h : Base F r₀ w g) (h' : Near F r₀ w r τ v S T E) :
    ∀ x ∈ plus F, ContDiffAt ℝ ∞ (ψ F r τ v g) x :=
  fun x hx => (p_smooth F r₀ r h').contDiffAt.sub (h.smooth x hx)

lemma quotient_bounds {j : ℕ} {A : ℝ} (h : Near F r₀ w r τ v S T E) (ha : 0 < A)
    (hb : ModeGraph.RealBounds F r₀.α j A) {x : ℝ} (hx : x ∈ plus F) :
    |iteratedDeriv j (p F r τ v) x| ≤ A ∧
    |iteratedDeriv j (e F r τ v) x| ≤ A*S := by
  obtain ⟨hf,hg⟩ := hb r h.exponent h.negative τ h.positive v h.pair x hx
  have hu := unit F r h.pair
  have he := h.eta_norm
  rw [P,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hu
  rw [eta,norm_smul,Complex.norm_real,Real.norm_eq_abs] at he
  unfold p e
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,abs_mul,abs_mul]
  constructor
  · refine (mul_le_mul_of_nonneg_left hf (abs_nonneg _)).trans ?_
    rw [mul_left_comm,hu,mul_one]
  · refine (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he ha.le

lemma q_bound {j : ℕ} {A : ℝ} (h : Near F r₀ w r τ v S T E) (ha : 0 < A)
    (hb : ModeGraph.RealBounds F r₀.α j A) {x : ℝ} (hx : x ∈ plus F) :
    ‖iteratedDeriv j (q F r τ v) x‖ ≤ A*S*τ := by
  unfold q
  rw [iteratedDeriv_const_mul_field,ModeGraph.complex_derivative (e_smooth F r₀ r h),
    norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.positive,mul_comm]
  exact mul_le_mul_of_nonneg_right (quotient_bounds F r₀ r h ha hb hx).2 h.positive.le

/-- Exact subtraction before differentiation. -/
lemma shift_field (hB : r₀.B = 0) (hr : r.α = r₀.α) (x : ℝ) :
    (U F (physical r)).value x = (U F (physical r₀)).value x + r.B * x := by
  have he : (physical r).G₀ = (physical r₀).G₀ := by
    simp [physical,physicalKernel,hr]
  change r.B*x + average F (M (physical r).G₀ (-1) x) =
    (r₀.B*x + average F (M (physical r₀).G₀ (-1) x)) + r.B*x
  rw [he,hB,zero_mul,zero_add,add_comm]

lemma row_diff {x : ℝ} (hx : x ∈ plus F) (G : Kernel) (v : H F × H F) (w : H F) :
    R F G 1 (P F v - w) x = scale F v * R F G 1 v.1 x - R F G 1 w x := by
  let A := kernel F G 1
  have he : row F A (P F v - w) x = row F A (P F v) x - row F A w x := by
    rw [row,row,row,← integral_sub (row_integrable F A _ hx) (row_integrable F A _ hx)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (P F v) w] with y hy
    simp only [mulProfile,hy,Pi.sub_apply,mul_sub]
  unfold R
  rw [he,Complex.sub_re,P,ModeGraph.row_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

lemma identity (h : Base F r₀ w g) (h' : Near F r₀ w r τ v S T E) :
    EqOn ((U F (physical r₀)).value * ψ F r τ v g)
      (fun y => R F (physical r).G 1 (P F v - w) y +
        (R F (physical r).G 1 w y - R F (physical r₀).G 1 w y) -
        r.B * ((id : ℝ → ℝ) * p F r τ v) y - τ^2 * e F r τ v y) (plus F) := by
  intro y hy
  dsimp only
  rw [row_diff F hy,← h.eqn y hy,← (system F (physical r) v h'.positive y).1,
    shift_field F r₀ r h.shear h'.exponent]
  simp only [Pi.mul_apply,id_eq,ψ,p,e]
  ring

lemma derivative_identity (h : Base F r₀ w g) (h' : Near F r₀ w r τ v S T E)
    (n : ℕ) {x : ℝ} (hx : x ∈ plus F) :
    iteratedDeriv n ((U F (physical r₀)).value * ψ F r τ v g) x =
      iteratedDeriv n (R F (physical r).G 1 (P F v - w)) x +
      iteratedDeriv n (fun y => R F (physical r).G 1 w y - R F (physical r₀).G 1 w y) x -
      r.B * iteratedDeriv n ((id : ℝ → ℝ) * p F r τ v) x - τ^2 * iteratedDeriv n (e F r τ v) x := by
  obtain ⟨_,_,hv⟩ := h'.rep
  have hg := ψ_smooth F r₀ r h h'
  have hd : ContDiff ℝ n (R F (physical r).G 1 (P F v - w)) :=
    (R_gain F r (n := n) (ψ_rep F r₀ r h hv)
      (fun y hy => (hg y hy).of_le (by simp)) r.hk.le 1).of_le (by simp)
  have hw (s : Regime) : ContDiff ℝ n (R F (physical s).G 1 w) :=
    (R_gain F s (n := n) h.rep (fun y hy => (h.smooth y hy).of_le (by simp))
      s.hk.le 1).of_le (by simp)
  have hu : ContDiff ℝ n (U F (physical r₀)).value := (U_smooth F r₀).of_le (by simp)
  have ha := (hw r).contDiffAt (x:=x) |>.sub ((hw r₀).contDiffAt (x:=x))
  have hb : ContDiffAt ℝ n ((id : ℝ → ℝ) * p F r τ v) x :=
    contDiffAt_id.mul ((p_smooth F r₀ r h').contDiffAt.of_le (by simp))
  have hc : ContDiffAt ℝ n (e F r τ v) x :=
    (e_smooth F r₀ r h').contDiffAt.of_le (by simp)
  have h₁ := hd.contDiffAt.add ha
  have h₂ := h₁.sub ((contDiffAt_const (c := r.B)).mul hb)
  have he := ModeDerivative.jet_eq F (n:=n) hx
    (hu.contDiffAt.mul ((hg x hx).of_le (by simp)))
    (h₂.sub ((contDiffAt_const (c := τ^2)).mul hc)) (identity F r₀ r h h')
  rw [iteratedDeriv_fun_sub h₂ (contDiffAt_const.mul hc),
    iteratedDeriv_fun_sub h₁ (contDiffAt_const.mul hb),
    iteratedDeriv_fun_add hd.contDiffAt ha,iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field] at he
  exact he

lemma row_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ r : Regime, r.α = r₀.α → r₀.κ/2 ≤ r.κ →
      ∀ z : H F, ∀ x : ℝ, |R F (physical r).G 1 z x| ≤ A * ‖z‖ := by
  have hh := half_pos r₀.hk
  have hg := FrozenKernel.g_pos r₀.h1
  let A := FrozenKernel.g r₀.α * (r₀.κ/2) ^ (r₀.α-1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A+A,by positivity,?_⟩
  intro r hr hk z x
  have h (v : ℝ) : |(physical r).G.V v| ≤ A := by
    refine (FrozenKernel.G_high r.hα r.h1 r.hk v).trans ?_
    rw [hr]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hk (sub_nonpos.mpr r₀.h1.le)) hg.le
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_integral_le_of_norm_le ((weighted_L1 F z).norm.const_mul (A+A)) ?_).trans ?_
  · filter_upwards with y
    simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,M,one_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add (h _) (h _))) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weighted_L1_le F z) (by positivity)

lemma id_product {f : ℝ → ℝ} {A x : ℝ} (n : ℕ) (hx : x ∈ plus F)
    (hf : ContDiff ℝ ∞ f) (ha : 0 < A) (hb : ∀ j ≤ n, |iteratedDeriv j f x| ≤ A) :
    |iteratedDeriv n (id * f) x| ≤ (2^n + 2) * A := by
  have hx' : |id x| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := slab F hx
    exact abs_le.mpr ⟨by change _ ≤ x; linarith,by change x ≤ _; linarith⟩
  have hl := mul_le_mul hx' (hb n le_rfl) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hl
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero,Pi.mul_apply] at hl ⊢
    linarith
  | succ n =>
    have h := ModeDerivative.lower_product (n := n) (x := x)
      (f:=id) contDiffAt_id ((hf.of_le (by simp)).contDiffAt)
      zero_le_one ha.le (by
        intro i hi _
        rw [iteratedDeriv_id,ite_eq_right hi.ne']
        split <;> norm_num) (fun j hj => hb j (Nat.le_succ_of_le hj))
    have hh := (abs_sub_abs_le_abs_sub _ _).trans h
    linarith only [hl,hh]

/-- Uniform Cⁿ bounds for all terms on the right-hand side other than
the row of the difference. This is the step where the kernel difference
is applied to the fixed null state. -/
lemma product_bound (h : Base F r₀ w g) (hS : 0 < S) (hT : 0 < T)
    (n : ℕ) {A : ℝ} (ha : 0 < A) (hb : ∀ j ≤ n, ModeGraph.RealBounds F r₀.α j A) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, ∀ τ v, Near F r₀ w r τ v S T E →
      ∀ x ∈ plus F, |iteratedDeriv n ((U F (physical r₀)).value * ψ F r τ v g) x| ≤
        |iteratedDeriv n (R F (physical r).G 1 (P F v - w)) x| + L * size r₀ r := by
  obtain ⟨D,hD,hd⟩ := ModeRowDiff.uniform F r₀ h.rep h.smooth n
  refine ⟨D + (2^n+2)*A + T*(A*S),by positivity,?_⟩
  intro r τ v h' x hx
  have h₁ := (hd r h'.exponent h'.half h'.below x).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right r.hB) hD.le)
  have h₂ : |r.B * iteratedDeriv n (id * p F r τ v) x| ≤ (2^n+2)*A * size r₀ r := by
    rw [abs_mul,abs_of_nonneg r.hB,mul_comm]
    exact mul_le_mul (id_product F n hx (p_smooth F r₀ r h') ha
      (fun j hj => (quotient_bounds F r₀ r h' ha (hb j hj) hx).1))
      (le_add_of_nonneg_left (sub_nonneg.mpr h'.below)) r.hB (by positivity)
  have h₃ : |τ^2 * iteratedDeriv n (e F r τ v) x| ≤ T*(A*S) * size r₀ r := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg τ),mul_right_comm T]
    exact mul_le_mul h'.square (quotient_bounds F r₀ r h' ha (hb n le_rfl) hx).2
      (abs_nonneg _) ((sq_nonneg _).trans h'.square)
  have tri (a b c d : ℝ) : |a+b-c-d| ≤ |a|+|b|+|c|+|d| := by
    rw [sub_eq_add_neg,sub_eq_add_neg]
    simpa only [abs_neg] using (abs_add_le (a+b+ -c) (-d)).trans
      (add_le_add ( (abs_add_le (a+b) (-c)).trans (add_le_add (abs_add_le a b) le_rfl)) le_rfl)
  rw [derivative_identity F r₀ r h h' n hx]
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃).trans ?_)
  exact le_of_eq (by unfold size; ring)

lemma divide_field (h : Base F r₀ w g) {x y b z : ℝ} (hx : x ∈ plus F)
    (hy : |(U F (physical r₀)).value x * y| ≤ b * z) :
    |y| ≤ b / d₀ r₀.α * z := by
  have hd := d₀_pos r₀.hα r₀.h1
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  rw [abs_mul,abs_of_pos (hd.trans_le (h.field x hx))] at hy
  exact (mul_le_mul_of_nonneg_right (h.field x hx) (abs_nonneg _)).trans hy

/-- The full induction on a closed face. At order zero one uses the L²
residual directly. At higher orders the folded kernel gains one derivative,
and the commutator with the field sees only lower derivatives. -/
theorem derivatives (h : Base F r₀ w g) (hS : 0 < S) (hT : 0 < T) (hE : 0 < E)
    (hD : ∀ j, ∃ D, 0 < D ∧ ModeGraph.RealBounds F r₀.α j D) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : Regime, ∀ τ v, Near F r₀ w r τ v S T E →
      ∀ j ≤ n, ∀ x ∈ plus F, |iteratedDeriv j (ψ F r τ v g) x| ≤ B * size r₀ r := by
  have hδ := d₀_pos r₀.hα r₀.h1
  induction n with
  | zero =>
    obtain ⟨A,hA,ha⟩ := hD 0
    obtain ⟨L,hL,hl⟩ := product_bound F r₀ (E:=E) h hS hT 0 hA
      (fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ ha)
    obtain ⟨R₀,hR,hr⟩ := row_zero F r₀
    refine ⟨(R₀ * E + L) / d₀ r₀.α,by positivity,?_⟩
    intro r τ v h' j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    have he := hl r τ v h' x hx
    simp only [iteratedDeriv_zero,Pi.mul_apply] at he ⊢
    apply divide_field F r₀ h hx
    have hr' := (hr r h'.exponent h'.half (P F v - w) x).trans
      (mul_le_mul_of_nonneg_left h'.residual hR.le)
    exact he.trans ((add_le_add hr' le_rfl).trans (le_of_eq (by ring)))
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨A,hA,ha⟩ := ModeGraph.common_constant hD (ModeGraph.realBounds_mono F r₀.α) (n+1)
    obtain ⟨L,hL,hl⟩ := product_bound F r₀ (E:=E) h hS hT (n+1) hA ha
    obtain ⟨D,hD',hd⟩ := ModeDerivative.row_bound F r₀.hα r₀.h1 n
    obtain ⟨W,hW,hw⟩ := ModeDerivative.U_bound F r₀.hα r₀.h1 (n+1)
    refine ⟨max B ((D*B + L + 2^(n+1)*W*B) / d₀ r₀.α),lt_max_of_lt_left hB,?_⟩
    intro r τ v h' j hj x hx
    have hz := size_nonneg F r₀ r h'
    have hprev := hb r τ v h'
    rcases hj.eq_or_lt with rfl|hjl
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)
      apply divide_field F r₀ h hx
      obtain ⟨_,_,hv⟩ := h'.rep
      have hψ := ψ_smooth F r₀ r h h'
      have hr := hd r h'.exponent r.κ r.hk.le 1 (by norm_num) (P F v - w) (ψ F r τ v g)
        (ψ_rep F r₀ r h hv) hψ _ (mul_nonneg hB.le hz) hprev x hx
      have hu : ∀ i : ℕ, 0 < i → i ≤ n+1 →
          |iteratedDeriv i (U F (physical r₀)).value x| ≤ W := by
        intro i hi hi'
        simpa only [h.shear,add_zero,mul_one] using hw r₀ rfl i hi hi' x hx
      have ht := ModeDerivative.lower_product (n:=n)
        ((U_smooth F r₀).contDiffAt.of_le (by simp)) ((hψ x hx).of_le (by simp))
        hW.le (mul_nonneg hB.le hz) hu (fun i hi => hprev i hi x hx)
      have hv' := (hl r τ v h' x hx).trans (add_le_add hr le_rfl)
      rw [abs_sub_comm] at ht
      have hres := (abs_sub_abs_le_abs_sub _ _).trans ht
      linarith only [hres,hv']
    · exact (hprev j (Nat.le_of_lt_succ hjl) x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)

/-- Quotient bounds through order n. The last line keeps the linear
estimate in τ and distinguishes its constant from the square-root rate. -/
structure Jets (g : ℝ → ℝ) (r : Regime) (τ : ℝ) (v : H F × H F)
    (n : ℕ) (A B κc : ℝ) : Prop where
  difference : ∀ j ≤ n, ∀ x ∈ plus F,
    |iteratedDeriv j (ψ F r τ v g) x| ≤ A * size r₀ r
  imaginary : ∀ j ≤ n, ∀ x ∈ plus F, ‖iteratedDeriv j (q F r τ v) x‖ ≤ A * τ
  square_root : A * τ ≤ B * Real.sqrt (κc - r.κ)

/-- The quotients of the actual normalized eigenpair, in L² and at the
closed faces. The inverse in Q is the bounded operator inverse. -/
structure Normalized (w : H F) (g : ℝ → ℝ) (r : Regime)
    (τ : ℝ) (v : H F × H F) : Prop where
  norm : ‖P F v‖ = 1
  nonnegative : Nonnegative F (P F v)
  inverse : ∃ hu : IsUnit (K F (physical r)),
    Q F τ v = (Complex.I * τ) • (↑hu.unit⁻¹ : H F →L[ℂ] H F) (P F v)
  eigen : Ablock F (physical r) (P F v,Q F τ v) = ((r.κ * τ : ℝ) : ℂ) • (P F v,Q F τ v)
  real_rep : Represents F (P F v - w) (ψ F r τ v g)
  complex_rep : ∀ᵐ x ∂μ F, Q F τ v x = (F.φ x : ℂ) * q F r τ v x
  real_smooth : ∀ x ∈ plus F, ContDiffAt ℝ ∞ (ψ F r τ v g) x
  complex_smooth : ContDiff ℝ ∞ (q F r τ v)

theorem normalized (h : Base F r₀ w g) (h' : Near F r₀ w r τ v S T E)
    (hu : IsUnit (K F (physical r))) : Normalized F w g r τ v := by
  obtain ⟨N,δ,hv⟩ := h'.rep
  refine ⟨unit F r h'.pair,p_nonneg F r hv,⟨hu,?_⟩,?_,ψ_rep F r₀ r h hv,
    q_rep F r hv,ψ_smooth F r₀ r h h',contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (e_smooth F r₀ r h'))⟩
  · rw [ModeGraph.inverse_formula F _ hu (equations F r h'.pair).1]
    rfl
  · have he := ModeGraph.mode_eigen F (physical r) v h'.pair (t := τ) rfl
    have he' : (P F v,Q F τ v) =
        (scale F v : ℂ) • (v.1,(Complex.I * τ) • v.2) := by
      apply Prod.ext
      · rfl
      · exact smul_comm _ _ _
    rw [he',map_smul,he,smul_comm]
    rfl

theorem jets (h : Base F r₀ w g) (hS : 0 < S) (hT : 0 < T) (hE : 0 < E)
    (hD : ∀ j, ∃ D, 0 < D ∧ ModeGraph.RealBounds F r₀.α j D) (n : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ r : Regime, ∀ τ v, Near F r₀ w r τ v S T E →
      ∀ κc, τ^2 ≤ T * (κc - r.κ) → Jets F r₀ g r τ v n A B κc := by
  obtain ⟨a,ha,hp⟩ := derivatives F r₀ h hS hT hE hD n
  obtain ⟨b,hb,hq⟩ := ModeGraph.common_constant hD (ModeGraph.realBounds_mono F r₀.α) n
  let A := max a (b*S)
  have hA : 0 < A := lt_max_of_lt_left ha
  refine ⟨A,A * Real.sqrt T,hA,by positivity,?_⟩
  intro r τ v h' κc ht
  refine ⟨?_,?_,?_⟩
  · intro j hj x hx
    exact (hp r τ v h' j hj x hx).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (size_nonneg F r₀ r h'))
  · intro j hj x hx
    exact (q_bound F r₀ r h' hb (hq j hj) hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h'.positive.le)
  · have hz := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_sq h'.positive.le,Real.sqrt_mul hT.le] at hz
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz hA.le

/-- The reference frequency κ₀ is the zero of D at zero shear. -/
def reference (ha : 0 < α) (h1 : α < 1) (h : Thin α F) : Regime :=
  ⟨α,critical ha h1 h 0,0,ha,h1,(critical_spec ha h1 h (le_refl 0)).pos,le_rfl⟩

theorem reference_zero (ha : 0 < α) (h1 : α < 1) (h : Thin α F) :
    m F (physical (reference F ha h1 h)) = 0 := by
  have h₀ := critical_spec ha h1 h (le_refl 0)
  have hi : Dispersion.input ha h1 (le_refl 0) (critical ha h1 h 0) =
      physical (reference F ha h1 h) := by
    simp [Dispersion.input,Dispersion.regime,h₀.pos,reference]
  exact hi ▸ h₀.zero

/-- Lemma 2.6(iv). The null state, the thickness and every derivative
constant are independent of the varying shear and frequency. The single
pair furnished by the unstable spectrum is used at every order. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧
    ∀ F : Front, F.ε ≤ ε → ∃ h : Thin α F, ∃ w g, Base F (reference F ha h1 h) w g ∧
      ∃ A B : ℕ → ℝ, (∀ n, 0 < A n ∧ 0 < B n) ∧
      ∀ r : Regime, r.α = α → r.B ≤ 1 → critical ha h1 h 0 / 2 ≤ r.κ →
        r.κ < critical ha h1 h r.B →
        ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
          ∀ v, RealPair F (physical r) τ v → Normalized F w g r τ v ∧
            ∀ n, Jets F (reference F ha h1 h) g r τ v n (A n) (B n) (critical ha h1 h r.B) := by
  obtain ⟨c,C,k,L,N,ε,hc,hC,_,_,_,hε,hε',hrep⟩ := physical_representatives ha h1
  obtain ⟨η,hη,hD⟩ := ModeDerivative.uniform ha h1
  obtain ⟨ζ,hζ,_,hζ'⟩ := choose_thickness h1
    (div_pos (d₀_pos ha h1) (by norm_num : (0:ℝ)<8))
  obtain ⟨c',C',hc',_,hbound⟩ := uniform_bounds ha h1
  refine ⟨min ε (min η ζ),c,C,lt_min hε (lt_min hη hζ),
    (min_le_left _ _).trans hε',hc,hC,?_⟩
  intro F hF
  obtain ⟨hf,hf'⟩ := le_min_iff.mp hF
  obtain ⟨hf₁,hf₂⟩ := le_min_iff.mp hf'
  have h : Thin α F := by
    unfold Thin
    linarith only [hζ' F.ε ⟨F.small.1,hf₂⟩]
  let r₀ := reference F ha h1 h
  have hb := hbound F (h.small ha h1)
  obtain ⟨w,g,hg⟩ := base F r₀ (hb r₀ rfl) h rfl (reference_zero F ha h1 h)
  obtain ⟨T,hT,ht⟩ := rate F ha h1 h hC
  obtain ⟨S,E,hS,hE,hs⟩ := near F r₀ hg hT hc'
  choose A B hA hB hj using jets F r₀ hg hS hT hE (hD F hf₁)
  refine ⟨h,w,g,hg,A,B,fun n => ⟨hA n,hB n⟩,?_⟩
  intro r hr hB' hk hl
  have hdec := (critical_decreases ha h1 h).antitoneOn
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show r.B ∈ Ici 0 from r.hB) r.hB
  obtain ⟨hm,hμ⟩ := ht r hr hk hl hB'
  obtain ⟨τ,hτ,hv⟩ := hrep F hf r hr hm
  have hτ' := hμ _ _ _ hτ
  have ht' : τ^2 ≤ T * size r₀ r := hτ'.trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub hdec (le_refl r.κ)).trans (le_add_of_nonneg_right r.hB)) hT.le)
  refine ⟨τ,hτ,?_⟩
  intro v hp
  have hnear := hs r hr hk (hl.le.trans hdec) hB' _ _ _ (hb r hr)
    hm τ hτ.positive ht' v hp _ _ (hv v hp).2
  exact ⟨normalized F r₀ r hg hnear (K_unit F _ (hb r hr)),fun n => hj n r τ v hnear _ hτ'⟩

end Gsqg.ModeAsymptotic
