module

public import Gsqg.StripVelocityMatrix
public import Gsqg.StripVelocityCore
public import Gsqg.ComparisonGeneral
public import Gsqg.AssignedStretch

@[expose] public section

/-!
# Late part of (S4) for the general strip

The field is evaluated on the physical graph. The graph error is
measured relative to the oriented mode of the selected spectral branch.
The time derivative is for the matrix pulled back by the inverse of
the clock starting at zero, including the closed endpoints.
-/

noncomputable section
namespace Gsqg.StripMatrixLate

open Set MeasureTheory Filter Real
open StripTimes TimeChange MovingFrame
open LevelVelocity (Kd slice)
open LevelGraph (bands W)
open WaveResolvent (Space)
open StripVelocityMatrix (matrix)
open scoped ContDiff NNReal Topology GraphFront

set_option maxRecDepth 8192

section Physical
variable {P : Weighted.Front} {v : Space P 0} {t : ℝ} {Z : LevelGraph.Point → ℝ}
  {I : Set ℝ} {lam p : ℝ → ℝ} {B : ℝ≥0}

/-- The first horizontal derivative does not cost any higher
vertical jet of the eigenvector. -/
theorem first_derivative (hn : ‖v‖ = 1) (x y : ℝ) (hy : y ∈ bands P.ε) :
    DifferentiableAt ℝ (fun u ↦ WavePhase.first P v u y) x ∧
      |deriv (fun u ↦ WavePhase.first P v u y) x| ≤ 2 := by
  rw [← LevelVelocity.both_eq] at hy
  let a := GraphEnergy.toFun P 0 v y
  let u (z : ℝ) := a * Complex.exp (Complex.I*z)
  have he : HasDerivAt u (a * (Complex.exp (Complex.I*x) * Complex.I)) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).cexp.const_mul a)
  have h := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x he).const_mul 2).neg
  refine ⟨h.differentiableAt,?_⟩
  erw [h.deriv,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul,norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I,one_mul,mul_one]
  exact StripVelocityMatrix.value_bound hn hy

theorem component_horizontal {a b R₀ : ℝ} (A : LevelGraph.Component I Z p a b)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hZ : ∀ X U y, y ∈ Icc a b →
      ‖Z ((t,lam t * X),y) - Z ((t,lam t * U),y)‖ ≤ R₀ * ‖X-U‖)
    {P : ℝ≥0} (hp : ∀ y, ‖p y‖ ≤ P) (X U Y : ℝ) :
    ‖W p lam Z ((t,X),Y) - W p lam Z ((t,U),Y)‖ ≤ 2*(P:ℝ)*R₀*‖X-U‖ := by
  let B := LevelGraph.physicalBand hi A.width hl A.smooth
    (by norm_num : (1/32 : ℝ≥0) < 1) A.vertical
  let R := fun z : MatrixContinuity.Plane ↦ ((t,z.1),z.2)
  have hm (z) : R z ∈ LevelGraph.cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  have he (z) : slice (LevelGraph.W p lam Z) t z = LevelGraph.tail p (B.invY (R z)) :=
    B.levels_eq (hm z) (fun y hy ↦ A.supp y (fun h ↦ hy (interior_subset h)))
  have htail : LipschitzWith P (LevelGraph.tail p) := by
    have hd := LevelGraph.tail_deriv A.int A.cont
    refine lipschitzWith_of_nnNorm_deriv_le (fun _ ↦ (hd _).differentiableAt) ?_
    intro y
    rw [(hd y).deriv,nnNorm_neg]
    exact hp y
  let x := (X,Y)
  let y := (U,Y)
  change ‖slice (W p lam Z) t x - slice (W p lam Z) t y‖ ≤ _
  rw [he,he,← dist_eq_norm]
  refine (htail.dist_le_mul _ _).trans ?_
  have h := (B.contract (hm y)).dist_le_of_fixedPoint (B.invY (R x))
    (y := B.invY (R y)) (B.fixed (hm y))
  have h₁ : dist (B.invY (R x)) (B.extH (R y,B.invY (R x))) ≤ R₀*‖X-U‖ := by
    let v := B.clip (B.invY (R x))
    have hf : Y - Z ((t,lam t*X),v) = B.invY (R x) := B.fixed (hm x)
    change dist (B.invY (R x)) (Y - Z ((t,lam t*U),v)) ≤ _
    rw [← hf,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev]
    exact hZ X U v (B.clip_mem _)
  have h₂ : dist (B.invY (R x)) (B.invY (R y)) ≤ 2 * (R₀*‖X-U‖) := by
    change _ ≤ _ / (1-((1/32 : ℝ≥0):ℝ)) at h
    norm_num at h
    linarith [dist_nonneg (x := B.invY (R x)) (y := B.invY (R y))]
  exact (mul_le_mul_of_nonneg_left h₂ P.coe_nonneg).trans_eq (by ring)

theorem gradient {e R : ℝ} (A : LevelGraph.Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hR : 0 ≤ R) (hR' : R ≤ 1/32)
    (hz : ∀ X U y, y ∈ bands e →
      ‖Z ((t,lam t*X),y) - Z ((t,lam t*U),y)‖ ≤ R * ‖X-U‖)
    (hp : ∀ y, ‖p y‖ ≤ B) (X Y : ℝ) :
    |deriv (fun x ↦ W p lam Z ((t,x),Y)) X| ≤ 4*(B:ℝ)*R ∧
    |deriv (fun y ↦ W p lam Z ((t,X),y)) Y| ≤ 4*(B:ℝ) := by
  have hpart (J : Set ℝ) (y : ℝ) : ‖J.indicator p y‖ ≤ B := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]; exact hp y
    · rw [indicator_of_notMem hy,norm_zero]; exact B.coe_nonneg
  have h₁ := component_horizontal (A.pos_component hi) hi hl ht
    (fun x u y hy ↦ hz x u y (Or.inl hy)) (hpart _)
  have h₂ := component_horizontal (A.neg_component hi) hi hl ht
    (fun x u y hy ↦ hz x u y (Or.inr hy)) (hpart _)
  have he (x : ℝ) : W p lam Z ((t,x),Y) =
      W ((LevelGraph.plus e).indicator p) lam Z ((t,x),Y) +
      W ((LevelGraph.minus e).indicator p) lam Z ((t,x),Y) :=
    A.W_split lam (show ((t,x),Y) ∈ LevelGraph.cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)
  have hx : LipschitzWith (4*B*R.toNNReal) (fun x ↦ W p lam Z ((t,x),Y)) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x u
    rw [he,he,add_sub_add_comm,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat,
      Real.coe_toNNReal _ hR]
    exact (norm_add_le _ _).trans ((add_le_add (h₁ x u Y) (h₂ x u Y)).trans_eq (by ring))
  have h := LevelVelocity.W_lip A hi hl ht
    (fun x u y hy ↦ (hz x u y hy).trans (mul_le_mul_of_nonneg_right hR' (norm_nonneg _))) hp
  have hy : LipschitzWith (4*B) (fun y ↦ W p lam Z ((t,X),y)) := by
    refine LipschitzWith.of_dist_le_mul fun y u ↦ ?_
    exact (h.dist_le_mul (X,y) (X,u)).trans_eq (by simp [Prod.dist_eq])
  constructor
  · simpa only [Real.norm_eq_abs,NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ hR]
      using norm_deriv_le_of_lipschitz (x₀ := X) hx
  · simpa only [Real.norm_eq_abs,NNReal.coe_mul,NNReal.coe_ofNat]
      using norm_deriv_le_of_lipschitz (x₀ := Y) hy

/-- Both pointwise estimates of the right part of (st:Zbd).
The reference wave must be the same as in the matrix variation. -/
def Right (P : Weighted.Front) (v : Space P 0) (l f S a T : ℝ)
    (ν lam : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) : Prop :=
  ∀ t ∈ Icc a T, clock T ν t ∈ Icc (-S) 0 →
    ∀ x, ∀ y ∈ bands P.ε,
      let r := Stretch.wave (nextScale l)⁻¹ f (clock T ν t)
      let E := fun u ↦ Z ((t,u),y) - r * WavePhase.first P v u y
      |E x| + |lam t * deriv E x| ≤ (nextScale l)⁻¹ ^ 75 * r + epsilon l ^ 2

/-- The graph estimate implies a physical Lipschitz bound at every
height on both closed bands. -/
theorem increment {a T l f S hi r δ : ℝ} {ν : ℝ → ℝ}
    (hn : ‖v‖ = 1) (ht : t ∈ Icc a T)
    (hs : clock T ν t ∈ Icc (-S) 0)
    (hl : |lam t| ≤ 2*hi)
    (hr : r = Stretch.wave (nextScale l)⁻¹ f (clock T ν t))
    (hd : δ = (nextScale l)⁻¹ ^ 75 * r + epsilon l ^ 2)
    (hZ : ContDiffOn ℝ 1 Z (LevelGraph.shape (Icc a T) (bands P.ε)))
    (hb : Right P v l f S a T ν lam Z)
    (X U y : ℝ) (hy : y ∈ bands P.ε) :
    ‖Z ((t,lam t*X),y) - Z ((t,lam t*U),y)‖ ≤ (δ + 4*hi*r)*‖X-U‖ := by
  have hpos : 0 ≤ r := by rw [hr]; unfold Stretch.wave; positivity
  let Z₀ := fun x ↦ Z ((t,x),y)
  have hz (x : ℝ) : DifferentiableAt ℝ Z₀ x := by
    let L := fun z : ℝ ↦ ((t,z),y)
    have hs : Differentiable ℝ L :=
      by unfold L; fun_prop
    exact differentiableWithinAt_univ.mp ((hZ.differentiableOn one_ne_zero (L x)
      ⟨⟨ht,trivial⟩,hy⟩).comp x (hs.differentiableOn x (mem_univ x))
      (fun _ _ ↦ ⟨⟨ht,trivial⟩,hy⟩))
  have hd' (x : ℝ) : |lam t * deriv Z₀ x| ≤ δ + 4*hi*r := by
    have h := hb t ht hs x y hy
    let g := fun u ↦ WavePhase.first P v u y
    have hg : DifferentiableAt ℝ g x ∧ |deriv g x| ≤ 2 := first_derivative hn x y hy
    have he : |lam t * deriv (fun u ↦ Z₀ u - r*g u) x| ≤ δ := by
      rw [hd,hr]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
    erw [deriv_sub (hz x) (hg.1.const_mul r),deriv_const_mul _ hg.1,mul_sub] at he
    have hh := abs_sub_abs_le_abs_sub (lam t * deriv Z₀ x) (lam t * (r * deriv g x))
    rw [abs_mul (lam t) (r * deriv g x),abs_mul r,abs_of_nonneg hpos] at hh
    have hh' := mul_le_mul hl (mul_le_mul_of_nonneg_left hg.2 hpos)
      (mul_nonneg hpos (abs_nonneg _)) ((abs_nonneg _).trans hl)
    linarith only [hh,he,hh']
  have hu (x : ℝ) : DifferentiableAt ℝ (fun u ↦ Z₀ (lam t * u)) x :=
    (hz _).comp x ((hasDerivAt_id' x).const_mul (lam t)).differentiableAt
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hu x) (fun x _ ↦ ?_) (mem_univ U) (mem_univ X)
  have he := (hz (lam t * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul (lam t))
  erw [he.deriv,Real.norm_eq_abs,mul_one,mul_comm]
  exact hd' _

end Physical

section Clock
variable {a T α H C c l lo hi f S : ℝ} {M : ℝ → Mat} {F : Frame T M} {b : ℝ → ℝ}

structure Clock (a T S lo hi : ℝ) (ν lam χ r : ℝ → ℝ) : Prop where
  window : ∀ t ∈ Icc 0 T, clock T ν t ∈ Icc (-S) 0 → a < t
  range : ∀ t ∈ Icc a T, clock T ν t ∈ Icc (-S) 0 →
    lam t ∈ Icc lo (2*hi) ∧ 1 ≤ ν t ∧ |χ t| ≤ ν t ∧ |r t| ≤ ν t
  back : MapsTo (physical 0 T ν) (Icc (-S) 0) (Icc a T)
  identity : ∀ s ∈ Icc (-S) 0, clock T ν (physical 0 T ν s) = s
  derivative : ∀ s ∈ Icc (-S) 0, HasDerivWithinAt (physical 0 T ν)
    (ν (physical 0 T ν s))⁻¹ (Icc (-S) 0) s

/-- The joined scalar uses the full inverse clock. Its restriction to
J also inverts the clock of the late graph. -/
theorem clock_bounds {K : ℝ} (hα : α < 1)
    (hl : 1 ≤ l) (hH : 1 ≤ H) (hc : 0 < c) (hC : 1 ≤ C) (hS : 0 < S)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hq : 2*C ≤ q l) (hq' : q l ^ (-(1/2):ℝ) ≤ lo)
    (h : ComparisonGeneral.Join F H α C l S f a b K)
    (h₂ : H2 a T c C H l (longitudinal F) b (transverse F)) :
    Clock a T S lo hi (speed α (q l * H) T F.g) (freq f T F.g)
      (longitudinal F) (transverse F) := by
  let ν := speed α (q l * H) T F.g
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hq₀ := q_pos l
  have hf' := hlo.trans_le hf.1
  have hT := h.start.trans h.stop
  have hT' := F.positive T (right_mem_Icc.mpr hT.le)
  have hfull : Change 0 T ν := TimeChange.change ⟨le_rfl,hT.le⟩
    (ComparisonGeneral.speed_cont F _ _ hT.le)
    (fun t ht ↦ speed_pos α (by positivity) hT' (F.positive _ ht))
  have ha : a ∈ Icc 0 T := ⟨h.start.le,h.stop.le⟩
  have hs : clock T ν a < -S := by
    have h' : clock T ν a < -2*S := h.late.coefficients.start
    linarith
  have hm : Icc (-S) 0 ⊆ span 0 T ν :=
    Icc_subset_Icc ((hfull.strict.monotoneOn (left_mem_Icc.mpr hT.le) ha h.start.le).trans hs.le)
      le_rfl
  have hlate (t : ℝ) (ht : t ∈ Icc 0 T) (ht' : clock T ν t ∈ Icc (-S) 0) : a < t :=
    (hfull.strict.lt_iff_lt ha ht).mp (hs.trans_le ht'.1)
  refine ⟨hlate,?_,?_,fun s hv ↦ hfull.right (hm hv),
    fun s hv ↦ (hfull.inverse_derivative s (hm hv)).mono hm⟩
  · intro t ht hv
    have hspan : clock T ν t ∈ span a T ν := ⟨hs.le.trans hv.1,hv.2⟩
    have hend : clock T ν t ∈ Icc (-2*S) 0 := ⟨by linarith [hv.1],hv.2⟩
    have he : physical a T ν (clock T ν t) = t := h.late.rescale.left ht
    have h₀ := h.late.coefficients
    have hf₀ : f ≤ freq f T F.g t := by
      have hh := h₀.monotone.1 hspan h.late.rescale.zero_mem hv.2
      rw [h₀.final,Function.comp_apply,he] at hh
      exact hh
    have hf₁ : freq f T F.g t ≤ 2*f := by
      have hh := h₀.terminal _ hend
      have hh' := (le_of_add_le_of_nonneg_left hh (h₀.pos _ hspan).2.le).trans hq'
      rw [Function.comp_apply,he] at hh'
      linarith only [(abs_le.mp hh').2,hf.1]
    have hν : C*H ≤ ν t := by
      have hratio : 1/2 ≤ f / freq f T F.g t :=
        (le_div_iff₀ (hf'.trans_le hf₀)).mpr (by linarith)
      refine le_trans ?_ (terminal_lower hα hf' (by positivity : 0 < q l * H) hT'
        (F.positive t ⟨h.start.le.trans ht.1,ht.2⟩) hf₀)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (by positivity))
      linarith only [mul_le_mul_of_nonneg_right hq hH'.le]
    obtain ⟨hχ,hχ'⟩ := h₂.strain_range hl hc hC hH ht
    have hr := h₂.shear t ht
    exact ⟨⟨hf.1.trans hf₀,hf₁.trans (by linarith [hf.2])⟩,(one_le_mul_of_one_le_of_one_le hC hH).trans hν,
      (abs_of_pos hχ).trans_le (hχ'.trans hν),
      (abs_of_pos (lt_of_lt_of_le (mul_pos hc hH') hr.1)).trans_le (hr.2.trans hν)⟩
  · intro s hv
    have ht := hfull.back (hm hv)
    exact ⟨(hlate _ ht (by rwa [hfull.right (hm hv)])).le,ht.2⟩

end Clock

section Scale
variable {x ε r β c K hi d D b : ℝ}

def remainder (x ε r : ℝ) := x^75*r + ε^2
def amplitude (x ε r : ℝ) := remainder x ε r + 2*r
def slope (x ε r hi : ℝ) := remainder x ε r + 4*hi*r

/-- All numerical losses are paid by powers independent of the order m
and of the strip index. The final two inequalities split the relative and
absolute errors in the non-diagonal entries. -/
structure Small (x ε β c K hi : ℝ) : Prop where
  pos : 0 < x
  unit : x ≤ 1
  noise : ε ∈ Icc 0 (x^400)
  cheap : 8*K*x ≤ β/4
  value : 4*x ≤ 1/32
  gradient : (2 + 4*hi)*x ≤ 1/32
  weight : 13*K*x ≤ c/2
  floor : 2*K*x^400 ≤ 1

lemma small_pow (h : Small x ε β c K hi) {n : ℕ} (hn : 1 ≤ n) : x^n ≤ x := by
  simpa only [pow_one] using pow_le_pow_of_le_one h.pos.le h.unit hn

theorem errors (h : Small x ε β c K hi) (hk : 0 ≤ K) (hhi : 0 ≤ hi)
    (hr : r ∈ Icc 0 (x^78)) :
    let η := amplitude x ε r
    let R := slope x ε r hi
    let δ := remainder x ε r
    η ∈ Icc 0 (4*x^78) ∧ η ≤ 1/32 ∧ R ∈ Icc 0 ((2+4*hi)*x^78) ∧ R ≤ 1/32 ∧
      K*(η+η^2) ≤ β/4 ∧ K*(η+η^2) ≤ 6*K*r + x^400 ∧
      K*(δ+η^2) ≤ c/2*r + x^400 := by
  intro η R δ
  have hx := h.pos
  have hr₀ := hr.1
  have he := h.noise.1
  have he' := h.noise.2
  have hε : ε^2 ≤ x^400 := (pow_le_of_le_one he
      (he'.trans (pow_le_one₀ hx.le h.unit)) (by norm_num : (2:ℕ) ≠ 0)).trans he'
  have h₇₈ := small_pow h (by norm_num : 1 ≤ (78:ℕ))
  have h₇₅ := small_pow h (by norm_num : 1 ≤ (75:ℕ))
  have hd : δ ≤ r + ε^2 := add_le_add_left (mul_le_of_le_one_left hr₀ (h₇₅.trans h.unit)) _
  have hd' : δ ≤ 2*x^78 := hd.trans (by
    linarith only [hr.2,hε,pow_le_pow_of_le_one hx.le h.unit (by norm_num : (78:ℕ) ≤ 400)])
  have hd₀ : 0 ≤ δ := by unfold δ remainder; positivity
  have hη : η = δ + 2*r := rfl
  have hη₀ : 0 ≤ η := by rw [hη]; positivity
  have hη₁ : η ≤ 4*x^78 := by linarith only [hr.2,hd',hη]
  have hη₂ : η ≤ 1/32 := by linarith only [hη₁,h₇₈,h.value]
  have hR : R = δ + 4*hi*r := rfl
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hR₁ : R ≤ (2+4*hi)*x^78 := by
    linarith only [mul_le_mul_of_nonneg_left hr.2 hhi,hR,hd']
  have hR₂ := hR₁.trans ((mul_le_mul_of_nonneg_left h₇₈ (by positivity)).trans h.gradient)
  have hu : η ≤ 1 := by linarith
  have hm : η^2 ≤ η := by nlinarith only [mul_le_of_le_one_left hη₀ hu]
  have hcost : 2*K*ε^2 ≤ x^400 := by
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he he' 2) (show 0 ≤ 2*K by positivity)
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right h.floor (pow_nonneg hx.le 400)])
  refine ⟨⟨hη₀,hη₁⟩,hη₂,⟨hR₀,hR₁⟩,hR₂,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hm,hη₁,h₇₈] :
      η+η^2 ≤ 8*x) hk).trans (by linarith only [h.cheap])
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hη,hd,hm] :
      η+η^2 ≤ 6*r+2*ε^2) hk).trans (by linarith only [hcost])
  · have h' : η^2 ≤ 12*x*r + ε^2 := by
      have hg : η ≤ 3*r+ε^2 := by linarith only [hη,hd]
      linarith only [mul_le_mul_of_nonneg_left hg hη₀,
        mul_le_mul_of_nonneg_right (show η ≤ 4*x by linarith only [hη₁,h₇₈]) hr₀,
        mul_le_mul_of_nonneg_right hu (sq_nonneg ε)]
    have hδ : δ ≤ x*r + ε^2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right h₇₅ hr₀) _
    exact (mul_le_mul_of_nonneg_left (by linarith only [hδ,h'] :
      δ+η^2 ≤ 13*x*r + 2*ε^2) hk).trans (by
        linarith only [hcost,mul_le_mul_of_nonneg_right h.weight hr₀])

theorem next_top : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)

theorem small_eventually (hβ : 0 < β) (hc : 0 < c) (K hi : ℝ) :
    ∀ᶠ l in atTop, Small (nextScale l)⁻¹ (epsilon l) β c K hi := by
  have ht : Tendsto (fun l ↦ (nextScale l)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp next_top
  have hbound (A B : ℝ) (hb : 0 < B) :
      ∀ᶠ l in atTop, A*(nextScale l)⁻¹ ≤ B :=
    (ht.const_mul A).eventually (ge_mem_nhds (by rwa [mul_zero]))
  have hh := (strip_comparisons (α := 1) zero_lt_one zero_lt_one 400 0)
  filter_upwards [next_top.eventually_ge_atTop 1,hh,
    hbound (8*K) (β/4) (by positivity),hbound 4 (1/32) (by norm_num),
    hbound (2+4*hi) (1/32) (by norm_num),hbound (13*K) (c/2) (by positivity),
    ((ht.pow 400).const_mul (2*K)).eventually (ge_mem_nhds (show 2*K*(0:ℝ)^400 < 1 by norm_num))]
    with l hl he h₁ h₂ h₃ h₄ h₅
  have hp := zero_lt_one.trans_le hl
  have hpow : nextScale l ^ (400:ℕ) ≤ q l := by
    rw [← Real.rpow_natCast,show ((400:ℕ):ℝ) = 400 by norm_num]
    exact he.1.trans (Real.rpow_le_self_of_one_le (q_ge_one l) (by norm_num))
  have hq := q_pos l
  refine ⟨by positivity,inv_le_one_of_one_le₀ hl,⟨(exp_pos _).le,?_⟩,h₁,h₂,h₃,h₄,h₅⟩
  rw [inv_pow]
  refine he.2.2.1.trans ?_
  rw [Real.rpow_neg hq.le]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (hpow.trans
    (Real.self_le_rpow_of_one_le (q_ge_one l) (by norm_num)))

def length (α M l : ℝ) := exp (α/100 * √l) / (100*q l ^ M)

theorem length_top {α : ℝ} (ha : 0 < α) (M : ℝ) :
    Tendsto (length α M) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have h := StripTimes.log_losses (log (max 1 b) + log 100) M 0
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by positivity : 0 < α/100)
  filter_upwards [h] with l hl
  have hq := q_pos l
  have hb := zero_lt_one.trans_le (le_max_left 1 b)
  refine (le_max_right 1 b).trans ?_
  rw [length,le_div_iff₀ (by positivity),← log_le_log_iff (by positivity) (by positivity),
    log_mul hb.ne' (by positivity),log_mul (by norm_num : (100:ℝ) ≠ 0) (by positivity),
    log_rpow hq,log_exp,Real.sqrt_eq_rpow]
  linarith

theorem duration_eventually {c₀ τ : ℝ} (hc₀ : 0 < c₀) (hτ : 0 < τ) (hi : ℝ) :
    ∀ᶠ l in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      0 < FirstScale.duration c₀ f (nextScale l) ∧
      2*τ*nextScale l^40 ≤ FirstScale.duration c₀ f (nextScale l) := by
  filter_upwards [next_top.eventually_gt_atTop 0,
    next_top.eventually_ge_atTop (2*τ*hi/c₀)] with l hl hh
  intro f hf hhi
  unfold FirstScale.duration FirstScale.growth
  refine ⟨by positivity,?_⟩
  rw [div_div_eq_mul_div,le_div_iff₀ hf,mul_right_comm (2*τ)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hhi (by positivity)).trans
    ((div_le_iff₀' hc₀).mp hh)) (by positivity)

end Scale

section Transport

def cost (D B hi : ℝ) := (5+D)*(4*B*(2+4*hi)) + (8*D*B+1)*(4*B)

/-- Only the active annulus needs the exterior field bounds. The
large horizontal variable is paid for by the first moment of DJ∇G. -/
theorem transport_size {χ r ν x y u ux uy D B h a : ℝ}
    {v V : Point} (hD : 0 ≤ D) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hy : |y| ≤ 23/20) (hν : 1 ≤ ν) (hχ : |χ| ≤ ν)
    (hr : |r| ≤ ν) (hv : ‖v‖ ≤ D) (hv' : |v.2| ≤ D*(2*B*(4*a))) (hV : ‖V‖ ≤ a)
    (hx : |ux| ≤ 4*B*((2+4*h)*a)) (hy' : |uy| ≤ 4*B)
    (ht : u + (2*χ*x + r*y + (ν • v + V).1)*ux + (ν • v + V).2*uy = 0) :
    |u * ν⁻¹| ≤ cost D B h * a * (1+|x|) := by
  have hp : 0 < ν := zero_lt_one.trans_le hν
  have hx₁ : |2*χ*x| ≤ ν*(2*|x|) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right hχ (abs_nonneg x)]
  have hx₂ : |r*y| ≤ ν*2 := by
    rw [abs_mul]
    exact mul_le_mul hr (by linarith) (abs_nonneg _) hp.le
  have hx₃ : |(ν • v + V).1| ≤ ν*(D+1) := by
    change |ν*v.1 + V.1| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hp,mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hv) hp.le)
      ((norm_fst_le _).trans (hV.trans (ha'.trans hν)))
  have hx₄ : |2*χ*x+r*y+(ν • v + V).1| ≤ ν*((5+D)*(1+|x|)) := by
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hx₁ hx₂)) hx₃).trans ?_)
    linarith only [show 0 ≤ ν*D*|x| by positivity,show 0 ≤ ν*|x| by positivity,hp]
  have hy₁ : |(ν • v + V).2| ≤ ν*((8*D*B+1)*a) := by
    change |ν*v.2 + V.2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hp]
    refine (add_le_add (mul_le_mul_of_nonneg_left hv' hp.le)
      (show |V.2| ≤ a from (norm_snd_le V).trans hV)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hν ha]
  have he : u = -((2*χ*x + r*y + (ν • v + V).1)*ux + (ν • v + V).2*uy) := by
    rw [eq_neg_iff_add_eq_zero,← add_assoc]
    exact ht
  rw [he,abs_mul,abs_neg,abs_inv,abs_of_pos hp,← div_eq_mul_inv,div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hx₄ hx (abs_nonneg _) (by positivity))
    (mul_le_mul hy₁ hy' (abs_nonneg _) (by positivity))).trans ?_
  unfold cost
  linarith only [show 0 ≤ ν*((8*D*B+1)*a)*(4*B)*|x| by positivity]

open ComparisonResidual (joined)
open ComparisonGeneral (scalar)
open GevreyBump (ρ)
variable {P : Weighted.Front} {v : Space P 0} {T : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {a α d l f S lo hi Q β c K D : ℝ} {Z : LevelGraph.Point → ℝ} {ν : ℝ → ℝ}
  {V : Velocity} {B : ℝ≥0}

def small_field (a T l : ℝ) (V : Velocity) : Prop :=
  ∀ t ∈ Icc a T, ∀ z : Point, |z.2| ∈ Icc (17/20:ℝ) (23/20) → ‖V t z‖ ≤ epsilon l

/-- Quantitative output from uniform velocity separation,
specialized to this front and the current cutoff. -/
def Control (P : Weighted.Front) (α d D : ℝ) : Prop :=
  ∀ {W : Field} {A : ℝ}, Continuous W → (∀ z, W z ∈ Icc (0:ℝ) 1) →
    (∀ z : Point, 115/100 ≤ |z.2| → W z = 0) →
    (∀ z, |W z - StripVelocityCore.background (Weighted.p P) z| ≤ A) →
    ∀ z, ‖Kd ρ α d W z‖ ≤ D ∧ |(Kd ρ α d W z).2| ≤ D*A

def time (a : ℝ) (p : LevelGraph.Point → ℝ) (t : ℝ) (z : Point) (T : ℝ) :=
  derivWithin (fun u ↦ slice p u z) (Icc a T) t

theorem scalar_time {w : LevelGraph.Point → ℝ} {t : ℝ}
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder (Icc a T))) (ht : t ∈ Icc a T) (z : Point) :
    HasDerivWithinAt (fun u ↦ slice w u z) (time a w t z T) (Icc a T) t := by
  have he := (hw.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    (t := LevelGraph.cylinder (Icc a T)) t
    ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
      (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h ↦ ⟨⟨h,trivial⟩,trivial⟩)
  exact he.differentiableWithinAt.hasDerivWithinAt

theorem scalar_flat (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (ha : a < T) {t : ℝ} (ht : t ∈ Icc a T) (z : Point)
    (hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|) :
    time a (scalar P F f Z) t z T = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, EqOn (fun u ↦ slice (scalar P F f Z) u z) (fun _ ↦ k) (Icc a T) := by
    rcases hz with h|h
    · exact ⟨1,fun u hu ↦ hw.profile.plateau u hu z (by linarith)⟩
    · exact ⟨0,fun u hu ↦ hw.profile.support u hu z (by linarith)⟩
  exact (derivWithin_congr hk (hk ht)).trans
    ((hasDerivAt_const t k).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha t ht))

theorem displacement {t r : ℝ} (hn : ‖v‖ = 1)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (ht : t ∈ Icc a T) (hs : clock T ν t ∈ Icc (-S) 0)
    (hr : r = Stretch.wave (nextScale l)⁻¹ f (clock T ν t))
    (x y : ℝ) (hy : y ∈ bands P.ε) :
    |Z ((t,x),y)| ≤ amplitude (nextScale l)⁻¹ (epsilon l) r ∧
      |Z ((t,x),y)-r * WavePhase.first P v x y| ≤ remainder (nextScale l)⁻¹ (epsilon l) r := by
  have hh : |Z ((t,x),y)-r * WavePhase.first P v x y| ≤
      remainder (nextScale l)⁻¹ (epsilon l) r := by
    rw [hr]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hb t ht hs x y hy)
  refine ⟨?_,hh⟩
  have hp : 0 ≤ r := by rw [hr]; unfold Stretch.wave; positivity
  have h := abs_sub_abs_le_abs_sub (Z ((t,x),y)) (r * WavePhase.first P v x y)
  rw [abs_mul r,abs_of_nonneg hp] at h
  unfold amplitude
  linarith only [h,hh,mul_le_mul_of_nonneg_left (StripVelocityCore.first_size hn x y hy) hp]

theorem wave_bound {x s : ℝ} (hx : 0 < x) (hf : 0 < f) (hs : s ≤ 0) :
    Stretch.wave x f s ∈ Icc (0:ℝ) (x^78) := by
  refine ⟨by unfold Stretch.wave; positivity,(Stretch.wave_mono hx hf hs).trans_eq ?_⟩
  simp [Stretch.wave]

set_option maxHeartbeats 700000 in
theorem time_estimate {t : ℝ} (hn : ‖v‖ = 1)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hZ : ContDiffOn ℝ 1 Z (LevelGraph.shape (Icc a T) (bands P.ε)))
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (hV : small_field a T l V)
    (ha : a < T) (ht : t ∈ Icc a T) (hs : clock T ν t ∈ Icc (-S) 0)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) β c K hi) (hK : 0 ≤ K)
    (hB : ∀ y, ‖Weighted.p P y‖ ≤ B) (hD : 0 ≤ D) (hd : Control P α d D)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (z : Point) :
    |time a (scalar P F f Z) t z T * (ν t)⁻¹| ≤
      cost D B hi * (nextScale l)⁻¹^78 * (1+|z.1|) := by
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  have hx := hsmall.pos
  by_cases hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|
  · rw [scalar_flat hw ha ht z hz,zero_mul,abs_zero]
    unfold cost
    positivity
  push Not at hz
  let r := Stretch.wave (nextScale l)⁻¹ f (clock T ν t)
  have hr := wave_bound hx (hlo.trans_le hf.1) hs.2
  obtain ⟨hη,_,hR,hR',_⟩ := errors hsmall hK hhi.le hr
  obtain ⟨hlam,hν,hχ,hshear⟩ := hclock.range t ht hs
  have hi' := uniqueDiffOn_Icc ha
  have hinc := increment hn ht hs
    ((abs_of_pos (hlo.trans_le hlam.1)).trans_le hlam.2) rfl rfl hZ hb
  have hg := gradient hw.admissible hi' hl ht hR.1 hR' hinc hB z.1 z.2
  have hgrad := hg.1.trans (mul_le_mul_of_nonneg_left hR.2 (by positivity : 0 ≤ 4*(B:ℝ)))
  have hpb (y : ℝ) : |Weighted.p P y| ≤ (B:ℝ) := by simpa [Real.norm_eq_abs] using hB y
  have hclose (z : Point) :
      |slice (scalar P F f Z) t z - StripVelocityCore.background (Weighted.p P) z| ≤
        2*(B:ℝ)*(4*(nextScale l)⁻¹^78) :=
    ComparisonLate.profile_bound (lam := freq f T F.g) hw.admissible ht hpb (by positivity) z
      (fun y hy ↦ (displacement hn hb ht hs rfl _ _ hy).1.trans hη.2)
  have hvel := hd (LevelVelocity.slice_smooth hw.smooth ht).continuous (hw.profile.range t ht)
    (hw.profile.support t ht) hclose z
  have hε := hsmall.noise.2.trans (pow_le_pow_of_le_one hx.le hsmall.unit
    (by norm_num : (78:ℕ) ≤ 400))
  exact transport_size (x := z.1) (y := z.2) hD B.coe_nonneg
    (pow_nonneg hx.le 78) (pow_le_one₀ hx.le hsmall.unit) hz.2.le hν hχ hshear
    hvel.1 hvel.2 ((hV t ht z ⟨hz.1.le,hz.2.le⟩).trans hε) hgrad hg.2 (hw.equation t ht z)

/-- Real matrix path with no condition on the early part. The entire
window J occurs strictly after the splice. -/
def path (α d : ℝ) (U : Path) (t : ℝ) : Mat := matrix ρ α d (U t)

theorem joined_eq (w : EarlyKernel.Domain a → ℝ) (p : LevelGraph.Point → ℝ)
    {t : ℝ} (ht : a < t) : joined w p t = slice p t :=
  ite_eq_right ht.not_ge

def Differentiation (α H : ℝ) : Prop :=
  ∀ {d u v M : ℝ} {U U' : ℝ → Point → ℝ}, 0 < d → 0 ≤ M →
    (∀ t ∈ Icc u v, Continuous (U t)) →
    (∀ t ∈ Icc u v, ∀ z, U t z ∈ Icc (0:ℝ) 1) →
    (∀ t ∈ Icc u v, ∀ z, |z.2| ≤ 17/20 → U t z = 1) →
    (∀ t ∈ Icc u v, ∀ z, HasDerivWithinAt (fun s ↦ U s z) (U' t z) (Icc u v) t) →
    (∀ t ∈ Icc u v, ∀ z, 23/20 < |z.2| → U' t z = 0) →
    (∀ t ∈ Icc u v, ∀ z, |U' t z| ≤ M*(1+|z.1|)) →
    FirstStretch.Regular (path α d U) (Icc u v) (H*M)

theorem differentiates (hα : 0 < α) (h1 : α < 1) :
    ∃ H, 0 ≤ H ∧ Differentiation α H := by
  obtain ⟨H,hH,h⟩ := StripVelocityMatrix.matrix_time GevreyBump.cutoff hα h1
  exact ⟨H,hH,fun hd hm h₀ h₁ h₂ h₃ h₄ h₅ ↦ (h hd hm h₀ h₁ h₂ h₃ h₄ h₅).1⟩

set_option maxHeartbeats 700000 in
theorem regular {H : ℝ} (h : Differentiation α H) (hstart : 0 < a)
    (hn : ‖v‖ = 1)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hZ : ContDiffOn ℝ 1 Z (LevelGraph.shape (Icc a T) (bands P.ε)))
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (hV : small_field a T l V)
    (ha : a < T) (hd₀ : 0 < d)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) β c K hi) (hK : 0 ≤ K)
    (hB : ∀ y, ‖Weighted.p P y‖ ≤ B) (hD : 0 ≤ D) (hd : Control P α d D)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (w : EarlyKernel.Domain a → ℝ) :
    FirstStretch.Regular
      (fun s ↦ path α d (joined w (scalar P F f Z)) (physical 0 T ν s)) (Icc (-S) 0)
      ((H*cost D B hi) * (nextScale l)⁻¹^78) := by
  let p := scalar P F f Z
  let t := physical 0 T ν
  let U := fun s ↦ joined w p (t s)
  let U' := fun s z ↦ time a p (t s) z T * (ν (t s))⁻¹
  have hs (s : ℝ) (hv : s ∈ Icc (-S) 0) : clock T ν (t s) ∈ Icc (-S) 0 := by
    rwa [show clock T ν (t s) = s from hclock.identity s hv]
  have he (s : ℝ) (hv : s ∈ Icc (-S) 0) : U s = slice p (t s) :=
    joined_eq w p (hclock.window _ ⟨hstart.le.trans (hclock.back hv).1,(hclock.back hv).2⟩ (hs s hv))
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  rw [mul_assoc H]
  refine h (U := U) (U' := U') hd₀ (by unfold cost; positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hv
    rw [he s hv]
    exact (LevelVelocity.slice_smooth hw.smooth (hclock.back hv)).continuous
  · intro s hv
    rw [he s hv]
    exact hw.profile.range _ (hclock.back hv)
  · intro s hv z hz
    rw [he s hv]
    exact hw.profile.plateau _ (hclock.back hv) z (by linarith)
  · intro s hv z
    have h' := (scalar_time hw.smooth (hclock.back hv) z).comp s
      (hclock.derivative s hv) hclock.back
    exact h'.congr (fun u hu ↦ congrFun (he u hu) z) (congrFun (he s hv) z)
  · intro s hv z hz
    unfold U'
    rw [scalar_flat hw ha (hclock.back hv) z (.inr hz.le),zero_mul]
  · exact fun s hv ↦ time_estimate hn hb hZ hw hV ha (hclock.back hv)
      (hs s hv) hclock hsmall hK hB hD hd hlo hf hl

end Transport

section Entries
open StripVelocityMatrix (Envelope kernel background)
open TruncatedDrift (Ud)
open GevreyBump (ρ)
open ComparisonGeneral (scalar)
open ComparisonResidual (joined)

variable {P : Weighted.Front} {v : Space P 0} {T : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {a α d l f S lo hi Q β c K A : ℝ} {Z : LevelGraph.Point → ℝ} {ν : ℝ → ℝ}
  {V : Velocity} {B : ℝ → ℝ}

def maxEntry (β c A K : ℝ) := max (4*β) (max (6*K) (A+c/2))

def minEntry (β c : ℝ) := min (β/4) (c/2)

def coefficient (P : Weighted.Front) (B : ℝ → ℝ) :=
  (∫ x, B x) * ∫ y, ‖Weighted.p P y‖

theorem shear_interval (hα : 0 < α) (h1 : α < 1) (he : P.ε ≤ 1/10)
    (W : ℝ) :
    let β := StripVelocityCore.beta α P.ε (Weighted.p P)
    ∀ᶠ l in atTop, deriv (Ud ρ α P.ε (length α W l) (Weighted.p P)) 0 ∈
      Icc (β/2) (2*β) := by
  intro β
  have hp := KernelProfile.Signed.front P he
  have hb : 0 < β := StripVelocityCore.beta_pos hα h1 hp
  let A := TruncatedDrift.errorConst α (Weighted.p P) 1
  have hc : Tendsto (fun l ↦ length α W l ^ (-1-α)) atTop (𝓝 0) := by
    rw [show -1-α = -(1+α) by ring]
    exact (tendsto_rpow_neg_atTop (by positivity)).comp (length_top hα W)
  filter_upwards [(length_top hα W).eventually_ge_atTop 8,
    (hc.const_mul A).eventually (ge_mem_nhds (show A*0 < β/2 by linarith))] with l hd hn
  have h' : |deriv (Ud ρ α P.ε (length α W l) (Weighted.p P)) 0 - β| ≤ β/2 :=
    (StripVelocityCore.drift_error hα h1 hp TruncatedDrift.gevrey_window hd).2.trans hn
  exact ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩

def entriesOn (cA CA T S L f : ℝ) (ν : ℝ → ℝ) (U : ℝ → Mat) : Prop :=
  ∀ t ∈ Icc 0 T, clock T ν t ∈ Icc (-S) 0 →
    FirstScale.entryBounds cA CA (Stretch.wave L⁻¹ f (clock T ν t))
      ((L⁻¹)^400) (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c

set_option maxHeartbeats 800000 in
theorem entries (hα : 0 < α) (h1 : α < 1) (he : P.ε ≤ 1/10)
    (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric P v)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hZ : ComparisonGeneral.Graph P F a α d f ν Z V)
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (ha : a < T) (hd : 8 ≤ d)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) β c (coefficient P B) hi)
    (hB : Envelope (kernel ρ α d) B)
    (hbase : deriv (Ud ρ α P.ε d (Weighted.p P)) 0 ∈ Icc (β/2) (2*β))
    (hbeta : ∀ z ∈ Icc lo (2*hi), StripVelocityMatrix.beta ρ α d z P v ∈ Icc c A)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (w : EarlyKernel.Domain a → ℝ) :
    entriesOn (minEntry β c) (maxEntry β c A (coefficient P B)) T S (nextScale l) f ν
      (path α d (joined w (scalar P F f Z))) := by
  intro t ht hs
  unfold path
  have hta := hclock.window t ht hs
  rw [joined_eq w _ hta]
  have ht' : t ∈ Icc a T := ⟨hta.le,ht.2⟩
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  have hr := wave_bound hsmall.pos (hlo.trans_le hf.1) hs.2
  have hk : 0 ≤ coefficient P B :=
    mul_nonneg (integral_nonneg hB.nonneg) (integral_nonneg (fun _ ↦ norm_nonneg _))
  obtain ⟨hη,hη',_,_,hclose,hdiag,herr⟩ := errors hsmall hk hhi.le hr
  have hdisp := displacement hn hb ht' hs rfl
  have hr₀ := hr.1
  have hx := hsmall.pos
  have hδ : 0 ≤ remainder (nextScale l)⁻¹ (epsilon l)
      (Stretch.wave (nextScale l)⁻¹ f (clock T ν t)) := by unfold remainder; positivity
  obtain ⟨h₁,h₂⟩ := StripVelocityMatrix.st_vel_error GevreyBump.cutoff GevreyBump.even
    hα h1 (by linarith : 0 < d) hn hv hB hw.admissible (uniqueDiffOn_Icc ha) ht' hl
    (hZ.odd t ht') hη.1 hη' (fun x y hy ↦ (hdisp x y hy).1) hδ (fun x y hy ↦ (hdisp x y hy).2)
  let b := deriv (Ud ρ α P.ε d (Weighted.p P)) 0
  have hshear : (matrix ρ α d (background (Weighted.p P)) (0,1)).1 = b := by
    have hh := StripVelocityCore.background_matrix GevreyBump.cutoff hα h1
      (KernelProfile.Signed.front P he) TruncatedDrift.gevrey_window hd (0,1)
    exact (congrArg Prod.fst hh).trans (mul_one _)
  have hh := StripVelocityMatrix.entries
    (StripVelocityMatrix.background_column ρ α d (Weighted.p P)) hshear h₁ h₂
    (hbeta _ (hclock.range t ht' hs).1) hr.1
    (hclose.trans (by unfold b; linarith only [hbase.1])) hdiag herr
  apply hh.weaken hr.1 _ _ le_rfl
  · exact min_le_min (by unfold b; linarith only [hbase.1]) le_rfl
  · exact max_le_max (by unfold b; linarith only [hbase.2]) le_rfl

end Entries

section Assigned
open StripSpace StripSource Scales ComparisonAssembly
open ComparisonResidual (weight joined)
open ComparisonGeneral (Constants scalar)
open EarlyKernel (Domain)

set_option maxHeartbeats 1800000 in
/-- The late inputs to AssignedStretch.Entries.of_S4. The constants
are fixed before the c₀, C, c and τ of the assigned frames. Neither
the cutoff threshold nor the matrix constants depend on the selected
order m. The witness w may be the same one used in the early estimate. -/
theorem uniform {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ C Cw c c₀ τ : ℝ, 1 ≤ C → 0 < c → 0 < c₀ → 0 < τ →
    ∀ᶠ l : ℝ in atTop, ∀ {k : Constants} {m : ℕ} {a : Parameters} {b CV γ : ℝ}
      {j : ℕ} {N : a.space → ℝ → Mat}
      {F : ∀ x, Frame (b^40) (N x)} {G : AssignedExterior.Geometry F j C γ}
      {v : Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
      {t₀ f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
    a.α = α → L b j = l → k.lo = lo →
    let S := FirstScale.duration c₀ f (nextScale l)
    ComparisonGeneral.Data P k m E x t₀ S f b₀ Z Y V₀ V₁ → f ≤ hi →
    H2 t₀ (b^40) c C (H b j) l (longitudinal (F x)) b₀ (transverse (F x)) →
    small_field t₀ (b^40) l (V₀+V₁) →
    WeightedBlock.m P (Dispersion.input hα h1 le_rfl f) < 0 →
    ∀ {u R G' z} (g : WaveCone.Frozen P hα h1 f u R G' z),
    let ν := weight (F x) α j
    Right P (WaveAssembly.seed g 0) l f S t₀ (b^40) ν (freq f (b^40) (F x).g) Z →
    ∀ w : Domain t₀ → ℝ,
    let A := path α (cutoffLength α b Cw j) (joined w (scalar P (F x) f Z))
    entriesOn cA CA (b^40) S (L b (j+1)) f ν A ∧
    FirstStretch.Regular (fun s ↦ A (physical 0 (b^40) ν s))
      (LaterStretch.lateRange τ (L b (j+1))) (CA * (L b (j+1))⁻¹^78) := by
  obtain ⟨εmax,hεmax,hphys⟩ := StripVelocityMatrix.beta_physical
    GevreyBump.cutoff TruncatedDrift.gevrey_window GevreyBump.even hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hhi
  obtain ⟨d₀,c₁,A,hd₀,hc₁,hA,hbeta⟩ := hphys P hε lo (2*hi) hlo (by linarith)
  obtain ⟨B,hB⟩ := StripVelocityMatrix.uniform_kernel GevreyBump.cutoff hα
  obtain ⟨D,hD,hvel⟩ := StripVelocityCore.measurable_velocity GevreyBump.cutoff hα h1
  obtain ⟨P₀,hP₀⟩ := LevelVelocity.front_bound P
  obtain ⟨J,hJ,hder⟩ := differentiates hα h1
  let K := coefficient P B
  let β := StripVelocityCore.beta α P.ε (Weighted.p P)
  have hp := KernelProfile.Signed.front P he
  have hβ : 0 < β := StripVelocityCore.beta_pos hα h1 hp
  have hk : 0 ≤ K := mul_nonneg (integral_nonneg (hB 1 zero_lt_one).nonneg)
    (integral_nonneg (fun _ ↦ norm_nonneg _))
  let cA := minEntry β c₁
  let CA := max (maxEntry β c₁ A K) (J*cost D P₀ hi)
  have hcA : 0 < cA := by unfold cA minEntry; positivity
  have hCA : cA ≤ CA := le_trans (min_le_left _ _)
    (le_trans (show β/4 ≤ 4*β by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨cA,CA,hcA,hCA,?_⟩
  intro C Cw c c₀ τ hC hc hc₀ hτ
  have hqlo : ∀ᶠ l in atTop, q l ^ (-(1/2):ℝ) ≤ lo :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_q).eventually
      (ge_mem_nhds hlo)
  filter_upwards [ComparisonGeneral.graph P he,small_eventually hβ hc₁ K hi,
    eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop (2*C),hqlo,
    (length_top hα (Cw+6)).eventually_ge_atTop d₀,
    duration_eventually hc₀ hτ hi,shear_interval hα h1 he (Cw+6)]
    with l hgraph hsmall hl hq hq' hd htime hbase
  intro k m a b CV γ j N F G v E x t₀ f b₀ Z Y V₀ V₁ ha hL hklo S h hf hh₂ hfield hm
    u R G' z g ν hb w U
  subst α l
  have hfreq : f ∈ Icc lo hi := ⟨hklo ▸ h.frequency,hf⟩
  have hf₀ := hlo.trans_le hfreq.1
  obtain ⟨hS,hwindow⟩ := htime f hf₀ hf
  have hclock := clock_bounds h1 hl (one_le_H b j) hc hC hS hlo hfreq hq hq' h.join hh₂
  have hnorm := StripVelocityMatrix.normalized_seed g
  have hstart := h.join.start
  have hstop := h.join.stop
  let d := cutoffLength a.α b Cw j
  have hd' : 8 ≤ d := hd₀.trans hd
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd'
  have hcont := ComparisonGeneral.matrix_cont G x
  have hw := hgraph hα h1 hdpos hf₀ hstart hstop hcont h.graph
  have hlam := (LevelVelocity.frequency (F x) hcont (hstart.trans hstop) hf₀
    (Icc_subset_Icc hstart.le (le_refl (b^40)))).1
  have hctrl : Control P a.α d D := fun hw hr hs hh ↦
    hvel hdpos hp hw.aestronglyMeasurable hr hs hh
  have he' := entries hα h1 he hnorm.1 hnorm.symm hb h.graph hw hstop hd' hclock hsmall
    (hB d hdpos) hbase (fun y hy ↦ hbeta f u R G' z g hfreq.1 hm d y hd hy) hlo hfreq hlam w
  have hr := regular hder hstart hnorm.1 hb h.graph.smooth hw hfield hstop hdpos hclock
    hsmall hk hP₀ hD.le hctrl hlo hfreq hlam w
  constructor
  · intro t ht hs
    exact (he' t ht hs).weaken (by unfold Stretch.wave; positivity) le_rfl (le_max_left _ _) le_rfl
  · have hi' : LaterStretch.lateRange τ (L b (j+1)) ⊆ Icc (-S) 0 :=
      Icc_subset_Icc (neg_le_neg hwindow) le_rfl
    exact (hr.restrict hi').weaken
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Assigned

end Gsqg.StripMatrixLate
