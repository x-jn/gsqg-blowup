module

public import Gsqg.StripNonempty
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The finite-order obstruction in Remark 6.11

On the same smooth periodic profile space as Lemma 6.10, keep the
plateau, support, range, symmetry and all bounds through order m.
Two disjoint translated thin ridges of height ε^m fit outside the
support of the central cutoff. Their derivatives through order m
obey the very same bounds as that cutoff. A bound on the next
derivative would force the height to be at most O(ε^(m+1)).
-/

noncomputable section

namespace Gsqg.FiniteOrderExample
open Set Real Filter Metric StripSpace StripSpace.Parameters
open scoped ContDiff Topology

set_option maxRecDepth 4096

variable {m : ℕ} {w r ε : ℝ} {g : ℝ → ℝ}

/-- Keep only the first m+1 inequalities of the scaled derivative list.
The existential bound R imposes no additional uniformity: each individual
smooth periodic lift has such a bound by compactness of the period cell. -/
def limited (m : ℕ) (w : ℝ) (D : ℕ → ℝ) (A B : Set Point) : Set Profile :=
  {p | (∃ R, p ∈ profiles R A B) ∧ ∀ k ≤ m, ∀ z, w^k * ‖p k z‖ ≤ D k}

private theorem descent {f : Field} (hf : ContDiff ℝ ∞ f) {y : Point}
    (hy : f =ᶠ[𝓝 y] fun _ => 0) (hr : 0 ≤ r) (n : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z ∈ closedBall y r, ‖iteratedFDeriv ℝ n f z‖ ≤ K) :
    ∀ z ∈ closedBall y r, ‖f z‖ ≤ K*r^n := by
  induction n generalizing K with
  | zero => simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hb
  | succ n ih =>
    have hv : iteratedFDeriv ℝ n f y = 0 := by
      rw [(hy.iteratedFDeriv ℝ n).eq_of_nhds]
      cases n with
      | zero => exact norm_eq_zero.mp (by rw [norm_iteratedFDeriv_zero,norm_zero])
      | succ k => rw [iteratedFDeriv_succ_const,Pi.zero_apply]
    have hd : ∀ z ∈ closedBall y r, ‖iteratedFDeriv ℝ n f z‖ ≤ K*r := by
      intro z hz
      have bound (u : Point) (hu : u ∈ closedBall y r) :
          ‖fderiv ℝ (iteratedFDeriv ℝ n f) u‖ ≤ K := by
        rw [norm_fderiv_iteratedFDeriv]
        exact hb u hu
      have h := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
        (fun u _ => hf.differentiable_iteratedFDeriv (m := n) (by simp) u)
        bound (mem_closedBall_self hr) hz
      rw [hv,sub_zero] at h
      rw [mem_closedBall,dist_eq_norm] at hz
      exact h.trans (mul_le_mul_of_nonneg_left hz hK)
    simpa only [pow_succ',← mul_assoc] using ih (mul_nonneg hK hr) hd

def offset (w : ℝ) := 9/8*w

/-- Witnesses in a given profile class at a single fixed strip width. -/
def Ridges (S : Set Profile) (w : ℝ) (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ w/16 → ∃ (f : Field) (hf : ContDiff ℝ ∞ f),
    ofSmooth f hf ∈ S ∧ Periodic f ∧ f (0,offset w) = ε^m ∧
    f =ᶠ[𝓝 ((0,offset w+2*ε) : Point)] fun _ => 0

/-- The very next derivative is unbounded already on the central cell. -/
theorem Ridges.unbounded {S : Set Profile} (h : Ridges S w m) (hw : 0 < w) (K : ℝ) :
    ∃ p ∈ S, ∃ z ∈ cell, K < ‖p (m+1) z‖ := by
  by_contra! hK
  let M := |K|+1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨ε,hε,hεs⟩ := exists_between (show 0 < min (w/16) (1/(M*2^(m+1))) by positivity)
  obtain ⟨f,hf,hmem,hper,hpeak,hzero⟩ := h ε hε (lt_min_iff.mp hεs).1.le
  have hu (z : Point) : ‖iteratedFDeriv ℝ (m+1) f z‖ ≤ M := by
    obtain ⟨k,hk⟩ := Plateau.reduce_to_cell z
    have hp := Plateau.periodic_derivative hper (m+1) (z-lattice k) k
    rw [sub_add_cancel] at hp
    rw [hp]
    exact (hK (ofSmooth f hf) hmem (z-lattice k) hk).trans
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  have hz : ((0,offset w) : Point) ∈ closedBall ((0,offset w+2*ε) : Point) (2*ε) := by
    rw [mem_closedBall,dist_eq_norm,Prod.norm_def]
    simp only [Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs]
    exact max_le (by positivity) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have H := descent hf hzero (by positivity : 0 ≤ 2*ε) (m+1) hM.le (fun z _ => hu z) _ hz
  rw [hpeak,Real.norm_of_nonneg (by positivity)] at H
  have hl := (lt_div_iff₀ (by positivity : 0 < M*2^(m+1))).mp (lt_min_iff.mp hεs).2
  have hh := mul_lt_mul_of_pos_left hl (pow_pos hε m)
  rw [mul_one] at hh
  apply hh.not_ge
  exact H.trans_eq (by rw [mul_pow,pow_succ ε]; ring)

/-- A compact family of smooth jets cannot contain ridges of this height
with a zero neighborhood only 2ε away, for arbitrarily small ε. -/
theorem obstruction {S : Set Profile} (hw : 0 < w) (h : Ridges S w m) : ¬ IsCompact S := by
  intro hs
  have hc : Continuous fun z : Profile × Point => z.1 (m+1) z.2 :=
    ((continuous_apply (m+1)).comp continuous_fst).eval continuous_snd
  obtain ⟨K,hK⟩ := (hs.prod (show IsCompact cell from isCompact_Icc)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨p,hp,z,hz,hlt⟩ := h.unbounded hw K
  exact hlt.not_ge (hK (p,z) ⟨hp,hz⟩)

def core (g : ℝ → ℝ) (w : ℝ) (z : Point) := g z.1 * Cutoff.bump w z.2

def shifted (g : ℝ → ℝ) (ε d : ℝ) (z : Point) := core g ε (z+(0,d))

def trial (g : ℝ → ℝ) (w ε : ℝ) (m : ℕ) (z : Point) :=
  core g w z + ε^m * (shifted g ε (-offset w) z + shifted g ε (offset w) z)

/-- The horizontal factor can be constant for the first strip, or the
actual periodic cutoff at the prescribed width for a subsequent strip. -/
structure Shape (g : ℝ → ℝ) (w : ℝ) (D : ℕ → ℝ) : Prop where
  pos : 0 < w
  small : w ≤ 1
  center : g 0 = 1
  range : ∀ t, g t ∈ Icc (0:ℝ) 1
  even : ∀ t, g (-t) = g t
  periodic : ∀ t, ∀ k : ℤ, g (t+2*π*k) = g t
  smooth : ∀ u, 0 < u → u ≤ w → ContDiff ℝ ∞ (core g u)
  bound : ∀ u, 0 < u → u ≤ w → ∀ k : ℕ, ∀ z, u^k * ‖iteratedFDeriv ℝ k (core g u) z‖ ≤ D k

variable {D : ℕ → ℝ}

theorem first_shape (hw : 0 < w) (hw' : w ≤ 1) :
    Shape (fun _ => 1) w Cutoff.bound := by
  have he (u : ℝ) : core (fun _ => 1) u = fun z => Cutoff.bump u z.2 := by
    funext z
    exact one_mul _
  refine ⟨hw,hw',rfl,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro u hu hu'
    rw [he u]
    exact (Cutoff.smooth hu (hu'.trans hw')).comp contDiff_snd
  · intro u hu hu' k z
    rw [he u]
    exact Cutoff.deriv_snd hu (hu'.trans hw') k z

theorem later_shape (hw : 0 < w) (hr : w ≤ r) (hr' : r ≤ 1) :
    Shape (Cutoff.bump r) w productBound := by
  have hp := hw.trans_le hr
  refine ⟨hw,hr.trans hr',Cutoff.one hp hr' (by rw [abs_zero]; positivity),
    Cutoff.range hp hr',Cutoff.even hp hr',Cutoff.periodic hp hr',?_,?_⟩
  · exact fun u hu hu' => smooth_productCut hp hr' hu (hu'.trans (hr.trans hr'))
  · exact fun u hu hu' => product_bound hu (hu'.trans hr) hr'

/-- The translated bumps can cross the edge of a chosen period cell.
Up to the indicated distance the adjacent copy is still zero. -/
private theorem cutoff_zero {u t : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (ht : u ≤ |t|) (ht' : |t| ≤ π+3/2) : Cutoff.bump u t = 0 := by
  by_cases h : |t| ≤ π
  · exact Cutoff.zero hu hu' ht h
  have he : Cutoff.bump u t = Cutoff.bump u |t| := by
    rcases le_total 0 t with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp,Cutoff.even hu hu']
  rw [he,← Cutoff.periodic hu hu' |t| (-1)]
  rw [Int.cast_neg, Int.cast_one]
  apply Cutoff.zero hu hu'
  · linarith [neg_le_abs (|t| + 2*π*(-1)),Real.pi_gt_three]
  · apply abs_le.mpr
    constructor <;> linarith [Real.pi_gt_three]

namespace Shape
variable (h : Shape g w D) (he : 0 < ε) (he' : ε ≤ w/16)
include h he he'

omit he in theorem small_ridge : ε ≤ w := he'.trans (div_le_self h.pos.le (by norm_num))

theorem smooth_shift (d : ℝ) : ContDiff ℝ ∞ (shifted g ε d) :=
  (h.smooth ε he (h.small_ridge he')).comp (contDiff_id.add contDiff_const)

theorem smooth_trial (m : ℕ) : ContDiff ℝ ∞ (trial g w ε m) :=
  (h.smooth w h.pos le_rfl).add
    (contDiff_const.mul ((h.smooth_shift he he' _).add (h.smooth_shift he he' _)))

theorem periodic_trial (m : ℕ) : Periodic (trial g w ε m) := by
  intro z k
  have hε := (h.small_ridge he').trans h.small
  simp only [trial,shifted,core,lattice,Prod.fst_add,Prod.snd_add,add_zero,h.periodic,
    Cutoff.periodic h.pos h.small]
  rw [add_right_comm z.2 _ (-offset w),add_right_comm z.2 _ (offset w),
    Cutoff.periodic he hε,Cutoff.periodic he hε]

theorem even_trial (m : ℕ) (z : Point) : trial g w ε m (-z) = trial g w ε m z := by
  have hε := (h.small_ridge he').trans h.small
  simp only [trial,shifted,core,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
    add_zero,h.even,Cutoff.even h.pos h.small]
  rw [show -z.2 + -offset w = -(z.2+offset w) by ring,
    show -z.2 + offset w = -(z.2 + -offset w) by ring,
    Cutoff.even he hε,Cutoff.even he hε]
  ring

private theorem near_center (m : ℕ) {z : Point} (hz : |z.2| < 17/16*w) :
    trial g w ε m =ᶠ[𝓝 z] core g w := by
  have hε := (h.small_ridge he').trans h.small
  have hu := h.small
  filter_upwards [(continuous_snd.abs.continuousAt (x := z)).eventually (gt_mem_nhds hz)]
    with x hx
  have hx' := abs_lt.mp (show |x.2| < 17/16*w from hx)
  have hl : Cutoff.bump ε (x.2 + -offset w) = 0 := by
    apply Cutoff.zero he hε
    · unfold offset; linarith [neg_le_abs (x.2 + -(9/8*w))]
    · unfold offset; exact abs_le.mpr ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  have hr : Cutoff.bump ε (x.2 + offset w) = 0 := by
    apply Cutoff.zero he hε
    · unfold offset; linarith [le_abs_self (x.2+9/8*w)]
    · unfold offset; exact abs_le.mpr ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  simp [trial,shifted,core,hl,hr]

private theorem near_top (m : ℕ) {z : Point} (hz : w < z.2) (hz' : z.2 < π+1/8) :
    trial g w ε m =ᶠ[𝓝 z] ε^m • shifted g ε (-offset w) := by
  have hε := (h.small_ridge he').trans h.small
  have hu := h.small
  filter_upwards [(continuous_snd.continuousAt (x := z)).eventually (Ioo_mem_nhds hz hz')] with x hx
  obtain ⟨hxl,hxr⟩ := show x.2 ∈ Ioo w (π+1/8) from hx
  have hc : Cutoff.bump w x.2 = 0 := by
    apply cutoff_zero h.pos h.small (hxl.le.trans (le_abs_self _))
    exact abs_le.mpr ⟨by linarith [pi_gt_three],by linarith⟩
  have hr : Cutoff.bump ε (x.2+offset w) = 0 := by
    apply cutoff_zero he hε
    · unfold offset; linarith [le_abs_self (x.2+9/8*w)]
    · unfold offset; exact abs_le.mpr ⟨by linarith [pi_gt_three],by linarith⟩
  simp [trial,shifted,core,hc,hr]

private theorem near_bottom (m : ℕ) {z : Point} (hz : z.2 < -w) (hz' : -(π+1/8) < z.2) :
    trial g w ε m =ᶠ[𝓝 z] ε^m • shifted g ε (offset w) := by
  have hε := (h.small_ridge he').trans h.small
  have hu := h.small
  filter_upwards [(continuous_snd.continuousAt (x := z)).eventually
    (Ioo_mem_nhds hz' hz)] with x hx
  obtain ⟨hxl,hxr⟩ := show x.2 ∈ Ioo (-(π+1/8)) (-w) from hx
  have hc : Cutoff.bump w x.2 = 0 := by
    apply cutoff_zero h.pos h.small
    · linarith [neg_le_abs x.2]
    · exact abs_le.mpr ⟨by linarith,by linarith [pi_gt_three]⟩
  have hl : Cutoff.bump ε (x.2 + -offset w) = 0 := by
    apply cutoff_zero he hε
    · unfold offset; linarith [neg_le_abs (x.2 + -(9/8*w))]
    · unfold offset; exact abs_le.mpr ⟨by linarith,by linarith [pi_gt_three]⟩
  simp [trial,shifted,core,hc,hl]

/-- At every point the function is locally exactly one of the three terms.
In particular the derivative bound does not have to be tripled. -/
theorem local_form (m : ℕ) {z : Point} (hz : |z.2| ≤ π) :
    (trial g w ε m =ᶠ[𝓝 z] core g w) ∨
      ∃ d, trial g w ε m =ᶠ[𝓝 z] ε^m • shifted g ε d := by
  have hm := abs_le.mp hz
  by_cases ht : w < z.2
  · exact .inr ⟨_,h.near_top he he' m ht (by linarith)⟩
  by_cases hb : z.2 < -w
  · exact .inr ⟨_,h.near_bottom he he' m hb (by linarith)⟩
  exact .inl (h.near_center he he' m (abs_lt.mpr ⟨by linarith,by linarith⟩))

theorem vanish_top (m : ℕ) {z : Point} (hz : offset w + ε < z.2) (hz' : z.2 < π+1/8) :
    trial g w ε m =ᶠ[𝓝 z] fun _ => 0 := by
  have hε := (h.small_ridge he').trans h.small
  have htop := h.near_top he he' m (z := z) (by unfold offset at hz; linarith) hz'
  filter_upwards [htop,(continuous_snd.continuousAt (x := z)).eventually
    (Ioo_mem_nhds hz hz')] with x hx hi
  obtain ⟨hxl,hxr⟩ := show x.2 ∈ Ioo (offset w + ε) (π+1/8) from hi
  have hl : Cutoff.bump ε (x.2 + -offset w) = 0 := by
    apply cutoff_zero he hε
    · linarith [le_abs_self (x.2 + -offset w)]
    · unfold offset at hxl ⊢
      exact abs_le.mpr ⟨by linarith [pi_gt_three],by linarith⟩
  simp [hx,shifted,core,hl]

theorem range_trial (m : ℕ) (z : Point) : trial g w ε m z ∈ Icc (0:ℝ) 1 := by
  have hc {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (x : Point) : core g u x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := h.range x.1
    obtain ⟨hc,hd⟩ := Cutoff.range hu hu' x.2
    exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_left hc hb).trans hd⟩
  obtain ⟨k,hk⟩ := Plateau.reduce_to_cell z
  have hp := h.periodic_trial he he' m (z-lattice k) k
  rw [sub_add_cancel] at hp
  rw [hp]
  rcases h.local_form he he' m (z := z-lattice k) (abs_le.mpr ⟨hk.1.2,hk.2.2⟩) with hv|⟨d,hv⟩
  · rw [hv.eq_of_nhds]
    exact hc h.pos h.small _
  · rw [hv.eq_of_nhds]
    have hε := (h.small_ridge he').trans h.small
    obtain ⟨hl,hu⟩ := hc he hε (z-lattice k+(0,d))
    exact ⟨mul_nonneg (pow_nonneg he.le _) hl,
      (mul_le_of_le_one_left hl (pow_le_one₀ he.le hε)).trans hu⟩

theorem deriv_trial (m : ℕ) (k : ℕ) (hk : k ≤ m) (z : Point) :
    w^k * ‖iteratedFDeriv ℝ k (trial g w ε m) z‖ ≤ D k := by
  obtain ⟨l,hl⟩ := Plateau.reduce_to_cell z
  have hp := Plateau.periodic_derivative (h.periodic_trial he he' m) k (z-lattice l) l
  rw [sub_add_cancel] at hp
  rw [hp]
  rcases h.local_form he he' m (z := z-lattice l) (abs_le.mpr ⟨hl.1.2,hl.2.2⟩) with hv|⟨d,hv⟩
  · rw [(hv.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h.bound w h.pos le_rfl k _
  · have hs : ContDiff ℝ k (shifted g ε d) := (h.smooth_shift he he' d).of_le (by simp)
    rw [(hv.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_smul_apply hs.contDiffAt,
      norm_smul,Real.norm_of_nonneg (pow_nonneg he.le _)]
    unfold shifted
    rw [iteratedFDeriv_comp_add_right,← mul_assoc]
    refine le_trans ?_ (h.bound ε he (h.small_ridge he') k (z-lattice l+(0,d)))
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_of_le_one_left (pow_nonneg he.le _) (pow_le_one₀ h.pos.le h.small)).trans
      (pow_le_pow_of_le_one he.le ((h.small_ridge he').trans h.small) hk)

theorem one (m : ℕ) {z : Point} (hx : g z.1 = 1) (hy : |z.2| ≤ 3/4*w) :
    trial g w ε m z = 1 := by
  rw [(h.near_center he he' m (z := z) (by linarith)).eq_of_nhds,
    core,hx,Cutoff.one h.pos h.small hy,one_mul]

theorem zero (m : ℕ) {z : Point} (hz : |z.2| ≤ π) (hy : 5/4*w ≤ |z.2|) :
    trial g w ε m z = 0 := by
  rcases le_total 0 z.2 with hp | hp
  · rw [abs_of_nonneg hp] at hy hz
    exact (h.vanish_top he he' m (z := z) (by unfold offset; linarith) (by linarith)).eq_of_nhds
  · rw [abs_of_nonpos hp] at hy hz
    rw [← h.even_trial he he' m z]
    exact (h.vanish_top he he' m (z := -z) (by rw [Prod.snd_neg]; unfold offset; linarith)
      (by rw [Prod.snd_neg]; linarith)).eq_of_nhds

theorem peak (m : ℕ) : trial g w ε m (0,offset w) = ε^m := by
  have hl : w < offset w := by unfold offset; linarith
  have hu : offset w < π+1/8 := by unfold offset; linarith [h.small,pi_gt_three]
  have hx := h.near_top he he' m (z := (0,offset w)) hl hu
  have h0 := Cutoff.one he ((h.small_ridge he').trans h.small) (t := 0)
    (by rw [abs_zero]; positivity)
  simp [hx.eq_of_nhds,shifted,core,h.center,h0]

theorem ridge_zero (m : ℕ) :
    trial g w ε m =ᶠ[𝓝 ((0,offset w+2*ε) : Point)] fun _ => 0 := by
  apply h.vanish_top he he' m
  · change offset w + ε < offset w+2*ε
    linarith
  · change offset w + 2*ε < π+1/8
    unfold offset
    linarith [h.small,pi_gt_three]

omit he he' in
/-- Failure of compactness at every finite derivative order with all
geometric tests retained. Uniform enlargement of any of these bounds is
allowed, independently for each order. -/
theorem ridges (m : ℕ) {A B : Set Point} {E : ℕ → ℝ}
    (ha : ∀ z ∈ A, g z.1 = 1 ∧ |z.2| ≤ 3/4*w)
    (hb : ∀ z ∈ B, g z.1 = 0 ∨ (|z.2| ≤ π ∧ 5/4*w ≤ |z.2|))
    (hD : ∀ k ≤ m, D k ≤ E k) : Ridges (limited m w E A B) w m := by
  intro ε he he'
  have hs := h.smooth_trial he he' m
  have hp := h.periodic_trial he he' m
  choose R hR using Plateau.derivative_bound (q := trial g w ε m) ⟨hs,hp⟩
  refine ⟨trial g w ε m,hs,?_,hp,h.peak he he' m,h.ridge_zero he he' m⟩
  refine ⟨⟨R,ofSmooth_mem _ hs _ hR,hp,h.even_trial he he' m,h.range_trial he he' m,?_,?_⟩,
    fun k hk z => (h.deriv_trial he he' m k hk z).trans (hD k hk)⟩
  · intro z hz
    exact h.one he he' m (ha z hz).1 (ha z hz).2
  · intro z hz
    change trial g w ε m z = 0
    rcases hb z hz with hx|⟨hx,hy⟩
    · simp [trial,core,shifted,hx]
    · exact h.zero he he' m hx hy

end Shape

/-- The first strip with the original bounds imposed only up to order m. -/
def finiteFirst (a : Parameters) (m : ℕ) : Set Profile :=
  limited m a.δ (fun k => a.δ^k * a.fixedBound 0 k)
    {z | |z.2| ≤ 3/4*a.δ} {z | z ∈ cell ∧ 5/4*a.δ ≤ |z.2|}

/-- A later strip with the common bounds through the actual cap, and no
fixed-scale list of higher bounds. -/
def finiteLater (a : Parameters) (n : ℕ) : Set Profile :=
  limited (a.cap n) (a.width n) a.commonBound
    {z | |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n) ∧ |z.2| ≤ 3/4*a.width n}
    {z | z ∈ cell ∧ ¬ (|z.1| ≤ Plateau.horizontal a.α (a.L n) ∧ |z.2| ≤ 5/4*a.width n)}

theorem first_ridges (a : Parameters) (hw : 0 < a.δ) (hw' : a.δ ≤ 1) (m : ℕ) :
    Ridges (finiteFirst a.enlarge m) a.δ m := by
  apply (first_shape hw hw').ridges m
  · exact fun _ hz => ⟨rfl,hz⟩
  · exact fun _ hz => Or.inr ⟨abs_le.mpr ⟨hz.1.1.2,hz.1.2.2⟩,hz.2⟩
  · intro k _
    change Cutoff.bound k ≤ a.δ^k * a.enlarge.fixedBound 0 k
    rw [mul_comm,← div_le_iff₀ (pow_pos hw k)]
    apply le_trans _ (le_max_right _ _)
    rw [ite_eq_left rfl]

/-- At any actual index satisfying the width constraint of the nonempty
construction, the usual enlargement already suffices for noncompactness
if the all-order bounds are dropped. -/
theorem later_ridges (a : Parameters) (hα : 0 < a.α) (n : ℕ)
    (hr : Plateau.horizontal a.α (a.L n) ≤ 1) :
    Ridges (finiteLater a.enlarge n) (a.width n) (a.cap n) := by
  have hw : 0 < a.width n := exp_pos _
  have hs := a.width_le_horizontal hα n
  have hp := hw.trans_le hs
  apply (later_shape hw hs hr).ridges (a.enlarge.cap n)
  · intro z hz
    have hx : |z.1| ≤ 1/2*Plateau.horizontal a.α (a.L n) := hz.1
    exact ⟨Cutoff.one hp hr (by linarith),hz.2⟩
  · intro z hz
    by_cases hx : Plateau.horizontal a.α (a.L n) ≤ |z.1|
    · exact Or.inl (Cutoff.zero hp hr hx (abs_le.mpr ⟨hz.1.1.1,hz.1.2.1⟩))
    · exact Or.inr ⟨abs_le.mpr ⟨hz.1.1.2,hz.1.2.2⟩,
        le_of_not_ge (fun hy => hz.2 ⟨le_of_not_ge hx,hy⟩)⟩
  · exact fun _ _ => le_max_right _ _

theorem first_not_compact (a : Parameters) (hw : 0 < a.δ) (hw' : a.δ ≤ 1) (m : ℕ) :
    ¬ IsCompact (finiteFirst a.enlarge m) :=
  obstruction hw (first_ridges a hw hw' m)

theorem later_not_compact (a : Parameters) (hα : 0 < a.α) (n : ℕ)
    (hr : Plateau.horizontal a.α (a.L n) ≤ 1) :
    ¬ IsCompact (finiteLater a.enlarge n) :=
  obstruction (show 0 < a.width n from exp_pos _) (later_ridges a hα n hr)

/-- Equivalence with literally removing all fixed-scale bounds in
Parameters.later. The list on the right may be chosen anew for each p. -/
theorem finiteLater_iff (a : Parameters) (n : ℕ) (p : Profile) :
    p ∈ finiteLater a n ↔
      ∃ R : ℕ → ℝ, p ∈ ({a with fixedBound := fun _ => R} : Parameters).later n := by
  have hw : 0 < a.width n := exp_pos _
  constructor
  · rintro ⟨⟨R,hp⟩,h⟩
    refine ⟨fun k => a.width n^k * R k,⟨?_,hp.1.2⟩,hp.2⟩
    intro k z
    change ‖p k z‖ ≤ (if k ≤ a.cap n then
      min (a.width n^k * R k) (a.commonBound k) else a.width n^k * R k) / a.width n^k
    rw [le_div_iff₀ (pow_pos hw k),mul_comm]
    have hR := mul_le_mul_of_nonneg_left (hp.1.1 k z) (pow_nonneg hw.le k)
    split
    · exact le_min hR (h k ‹_› z)
    · exact hR
  · rintro ⟨R,hp⟩
    refine ⟨⟨({a with fixedBound := fun _ => R} : Parameters).laterBound n,hp⟩,?_⟩
    intro k hk z
    have hb := hp.1.1 k z
    change ‖p k z‖ ≤ (if k ≤ a.cap n then min (R k) (a.commonBound k) else R k) /
      a.width n^k at hb
    rw [ite_eq_left hk,le_div_iff₀ (pow_pos hw k),mul_comm] at hb
    exact hb.trans (min_le_right _ _)

/-- With the smoothness requirement retained, even a datum from the
larger space satisfies the single-datum version of Lemma 6.10(ii).
The auxiliary bounds R depend on the entire chosen datum. -/
theorem single_bounds (a : Parameters) {x : Data}
    (h₁ : x.1 ∈ finiteFirst a m)
    (h : ∀ n, (x.2 n).1 ∈ a.amps n ∧ (x.2 n).2 ∈ finiteLater a n) :
    Plateau.StripBounds a.α a.δ a.c a.C a.L a.threshold (a.amplitude x) (profile x) := by
  obtain ⟨R₀,h₀⟩ := h₁.1
  choose R hR using fun n => (finiteLater_iff a n _).mp (h n).2
  let b : Parameters := {a with fixedBound := fun j => Nat.casesOn (motive := fun _ => ℕ → ℝ) j R₀ R}
  have hx : x ∈ b.space := ⟨h₀,fun n _ => ⟨(h n).1,hR n⟩⟩
  exact b.stripBounds hx

/-- Pointwise smoothness survives removing the all-order bounds.
Compactness of the family does not. -/
theorem single_datum (a : Parameters) {x : Data}
    (hα : a.α < 1) (hδ : 0 < a.δ) (hc : 0 < a.c) (hL : 1 < a.L 0)
    (hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ))
    (h₁ : x.1 ∈ finiteFirst a m)
    (h : ∀ n, (x.2 n).1 ∈ a.amps n ∧ (x.2 n).2 ∈ finiteLater a n) :
    let q := Plateau.raw (a.amplitude x) (profile x)
    Datum (fun z => q z - mean q) :=
  Plateau.datum_of_strips hα hδ hc hL hstep (single_bounds a h₁ h)

/-- The first strip still has all the specified derivative inequalities
through m. Only the higher-order part of the list varies with p. -/
theorem finiteFirst_iff (a : Parameters) (hw : 0 < a.δ) (m : ℕ) (p : Profile) :
    p ∈ finiteFirst a m ↔ ∃ R : ℕ → ℝ,
      p ∈ ({a with fixedBound := fun _ k =>
        if k ≤ m then a.fixedBound 0 k else R k} : Parameters).first := by
  constructor
  · rintro ⟨⟨R,hp⟩,h⟩
    refine ⟨R,⟨?_,hp.1.2⟩,hp.2⟩
    intro k z
    change ‖p k z‖ ≤ if k ≤ m then a.fixedBound 0 k else R k
    split
    · exact le_of_mul_le_mul_left (h k ‹_› z) (pow_pos hw k)
    · exact hp.1.1 k z
  · rintro ⟨R,hp⟩
    refine ⟨⟨fun k => if k ≤ m then a.fixedBound 0 k else R k,hp⟩,?_⟩
    intro k hk z
    have hb := hp.1.1 k z
    change ‖p k z‖ ≤ if k ≤ m then a.fixedBound 0 k else R k at hb
    rw [ite_eq_left hk] at hb
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hw.le k)

/-- The product with just the finite lists of derivative bounds. -/
def finiteSpace (a : Parameters) (m : ℕ) : Set Data :=
  finiteFirst a m ×ˢ univ.pi fun n => a.amps n ×ˢ finiteLater a n

theorem replace_first (a : Parameters) {p : Profile} (hp : p ∈ finiteFirst a m)
    {x : Data} (hx : x ∈ a.space) : (p,x.2) ∈ finiteSpace a m := by
  refine ⟨hp,fun n _ => ⟨(hx.2 n (mem_univ _)).1,?_⟩⟩
  exact (finiteLater_iff a n _).mpr ⟨a.fixedBound (n+1),(hx.2 n (mem_univ _)).2⟩

theorem space_not_compact (a : Parameters) (hw : 0 < a.δ) (hw' : a.δ ≤ 1)
    (h : a.enlarge.space.Nonempty) (m : ℕ) :
    ¬ IsCompact (finiteSpace a.enlarge m) := by
  intro hs
  obtain ⟨x,hx⟩ := h
  have hp : Prod.fst '' finiteSpace a.enlarge m = finiteFirst a.enlarge m := by
    ext p
    constructor
    · rintro ⟨z,hy,rfl⟩
      exact hy.1
    · exact fun hy => ⟨(p,x.2),replace_first _ hy hx,rfl⟩
  apply first_not_compact a hw hw' m
  rw [← hp]
  exact hs.image continuous_fst

/-- Even the first summand denies the uniform-in-x bound in 6.10(ii)
at its first uncontrolled order. The entire tail is held fixed. -/
theorem no_uniform_first (a : Parameters) (hw : 0 < a.δ) (hw' : a.δ ≤ 1)
    {x : Data} (hx : x ∈ a.enlarge.space) (m : ℕ) (K : ℝ) :
    ∃ y ∈ finiteSpace a.enlarge m, y.2 = x.2 ∧ ∃ z ∈ cell,
      K < a.enlarge.amplitude y 0 * ‖iteratedFDeriv ℝ (m+1) (profile y 0) z‖ := by
  have hd : 0 < a.δ^a.α := Real.rpow_pos_of_pos hw _
  obtain ⟨p,hp,z,hz,hk⟩ := (first_ridges a hw hw' m).unbounded hw (K / a.δ^a.α)
  refine ⟨(p,x.2),replace_first _ hp hx,rfl,z,hz,?_⟩
  obtain ⟨_,hr⟩ := hp.1
  change K < a.δ^a.α * ‖iteratedFDeriv ℝ (m+1) (value p) z‖
  rw [value_derivatives hr.1 (m+1),mul_comm]
  exact (div_lt_iff₀ hd).mp hk

end Gsqg.FiniteOrderExample
