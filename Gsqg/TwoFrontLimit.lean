module

public import Gsqg.GrowthShift

@[expose] public section

/-!
# The two-front limit following Lemma 2.7

Both coefficients are approximated in operator norm on the current
front's Hilbert space. The limit of the unstable square can then be
read off from the product KD by testing its eigenmode against the
profile. This avoids comparing square roots on varying Hilbert spaces.
All the convergence statements use a filter on the full class of
smooth fronts, with no fixed shape or prescribed sequence of bumps.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.Dispersion Gsqg.CriticalBand
open Gsqg.CriticalWindow Gsqg.GrowthShift Gsqg.Coercivity
open Gsqg.FrozenKernel

namespace Gsqg.TwoFrontLimit

variable {α κ B s t : ℝ}

/-- The scalar a₀. -/
def base (α : ℝ) := FrozenKernel.C α * (2:ℝ) ^ (1-α)
def coefficient (α κ s : ℝ) := G α κ 0 + s * G α κ 2
def d (α κ : ℝ) := base α - coefficient α κ 1
def k (α κ : ℝ) := base α - coefficient α κ (-1)
def limit (α κ B : ℝ) := max 0 (-(d α κ + B) * (k α κ + B))

theorem base_pos (ha : 0 < α) (h1 : α < 1) : 0 < base α :=
  mul_pos (C_pos ha h1) (by positivity)

theorem base_eq (ha : 0 < α) (h1 : α < 1) : coefficient α 0 (-1) = base α := by
  rw [coefficient,G_zero_mode ha h1,G_zero_mode ha h1,abs_zero,
    Real.zero_rpow (sub_pos.mpr h1).ne',abs_of_pos zero_lt_two,base]
  ring

section Approximation

variable (F : Front) (r : Regime)

/-- Step from oscillation in the first argument to a constant kernel. -/
theorem constant_approx {x y : ℝ} (hκ : 0 ≤ κ) (hs : |s| ≤ 1)
    (hx : x ∈ plus F) (hy : y ∈ plus F) :
    |M (physicalKernel r hκ) s x y - coefficient r.α κ s| ≤ 2 * error r.α F.ε := by
  have he : M (physicalKernel r hκ) s 1 1 = coefficient r.α κ s := by
    norm_num [M,physicalKernel,coefficient]
  have h₁ := oscillation F r hκ hs hx y
  have h₂ := oscillation F r hκ hs hy 1
  rw [M_symm _ _ 1 y,he] at h₂
  rw [two_mul]
  exact (abs_sub_le _ (M (physicalKernel r hκ) s 1 y) _).trans (add_le_add h₁ h₂)

theorem base_approx {x : ℝ} (hx : x ∈ plus F) :
    |(U F (physical r)).value x - (base r.α + r.B)| ≤ (r.B+2) * error r.α F.ε := by
  have h := average_osc F (M_right (physical r).G₀ (-1) x)
    (show Continuous (fun _ : ℝ => coefficient r.α 0 (-1)) from continuous_const)
    (fun _ hy => constant_approx F r (le_refl 0) (s := -1) (by norm_num) hx hy)
  rw [average_const,base_eq r.hα r.h1] at h
  have ht : |x-1| ≤ error r.α F.ε := le_trans (abs_le.mpr
    ⟨by linarith only [show 1-F.ε ≤ x from hx.1],
      by linarith only [show x ≤ 1+F.ε from hx.2]⟩) (thin_error F r)
  change |r.B*x + average F (M (physical r).G₀ (-1) x) - _| ≤ _
  rw [add_comm (base r.α),add_sub_add_comm,← mul_sub_one,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg r.hB]
  exact add_le_add (mul_le_mul_of_nonneg_left ht r.hB) h

/-- The constant kernel gives exactly tΠ. -/
theorem kernel_deviation (A : BoundedKernel F) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, ‖A.M (x,y) - (t:ℂ)‖ ≤ δ) (f : H F) :
    ‖operator F A f - (t:ℂ) • operator F (oneKernel F) f‖ ≤ δ * ‖f‖ := by
  have hr (x : ℝ) (hx : x ∈ plus F) :
      ‖row F A f x - (t:ℂ) * row F (oneKernel F) f x‖ ≤ δ * ‖f‖ := by
    rw [row,row,← integral_const_mul,← integral_sub (row_integrable F A f hx)
      ((row_integrable F (oneKernel F) f hx).const_mul _)]
    refine (norm_integral_le_of_norm_le ((weighted_L1 F f).norm.const_mul δ) ?_).trans ?_
    · filter_upwards [ae_plus F] with y hy
      simp only [oneKernel,one_mul,← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (h x hx y hy) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (weighted_L1_le F f) hδ
  refine le_trans ?_ (show δ * ‖f‖ * ‖profile F‖ ≤ δ * ‖f‖ by rw [unit,mul_one])
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (operator F A f) ((t:ℂ) • operator F (oneKernel F) f),
    Lp.coeFn_smul (t:ℂ) (operator F (oneKernel F) f), operator_ae F A f,profile_ae F,
    operator_ae F (oneKernel F) f,ae_plus F] with x hsub hmul hi hp hj hx
  rw [hsub,Pi.sub_apply,hmul,Pi.smul_apply,smul_eq_mul,hi,hj,hp,mulProfile,mulProfile,
    mul_left_comm (t:ℂ),← mul_sub,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hr x hx) (norm_nonneg _)

/-- Scalar action a on the complement and a−t on the profile. -/
def model (a t : ℝ) : H F →L[ℂ] H F :=
  (a:ℂ) • ContinuousLinearMap.id ℂ (H F) - (t:ℂ) • operator F (oneKernel F)

theorem model_apply (a t : ℝ) (f : H F) :
    model F a t f = (a:ℂ) • f - (t:ℂ) • operator F (oneKernel F) f := rfl

theorem model_split (a t : ℝ) (v : H F) :
    model F a t v = (a:ℂ) • (v - ⟪profile F,v⟫_ℂ • profile F) +
      ((a-t:ℝ):ℂ) • (⟪profile F,v⟫_ℂ • profile F) := by
  rw [model_apply,one_projection,smul_sub,Complex.ofReal_sub,sub_smul]
  abel

theorem model_profile (a t : ℝ) :
    model F a t (profile F) = ((a-t:ℝ):ℂ) • profile F := by
  simp [model_apply,one_projection,inner_self_eq_norm_sq_to_K,unit,sub_smul]

def tolerance (r : Regime) (F : Front) := (r.B+4) * error r.α F.ε

theorem tolerance_pos : 0 < tolerance r F := by
  have := F.small.1.trans_le (thin_error F r)
  have := r.hB
  unfold tolerance
  positivity

theorem approximation (hs : |s| ≤ 1) :
    ‖difference F (U F (physical r)) (kernel F (physical r).G s) -
      model F (base r.α + r.B) (coefficient r.α r.κ s)‖ ≤ tolerance r F := by
  have ht := F.small.1.trans_le (thin_error F r)
  refine ContinuousLinearMap.opNorm_le_bound _ (tolerance_pos F r).le ?_
  intro f
  have hm := mult_oscillation F _ (fun _ hx => base_approx F r hx) f
  have hk := kernel_deviation F (kernel F (physical r).G s) (t := coefficient r.α r.κ s)
    (show 0 ≤ 2 * error r.α F.ε by positivity) (fun _ hx _ hy => by
      simp only [kernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact constant_approx F r r.hk.le hs hx hy) f
  change ‖mult F (U F (physical r)) f - operator F (kernel F (physical r).G s) f -
    model F (base r.α + r.B) (coefficient r.α r.κ s) f‖ ≤ _
  rw [model_apply,sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  unfold tolerance
  linarith only [hm,hk]

theorem D_approx :
    ‖D F (physical r) - model F (base r.α + r.B) (coefficient r.α r.κ 1)‖ ≤ tolerance r F :=
  approximation F r (by norm_num)

theorem K_approx :
    ‖K F (physical r) - model F (base r.α + r.B) (coefficient r.α r.κ (-1))‖ ≤ tolerance r F :=
  approximation F r (by norm_num)

theorem coefficient_pos : 0 < coefficient r.α r.κ 1 :=
  add_pos (G_pos r.h1 r.hk _) (mul_pos zero_lt_one (G_pos r.h1 r.hk _))

theorem model_norm (a t : ℝ) : ‖model F a t‖ ≤ |a| + |t| := by
  have hop := operator_le F (oneKernel F)
  change ‖operator F (oneKernel F)‖ ≤ 1 at hop
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have hh := (operator F (oneKernel F)).le_opNorm v
  rw [model_apply]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_of_le_one_left (norm_nonneg _) hop)) (abs_nonneg _))

theorem model_min (a : ℝ) (ht : 0 ≤ t) (v : H F) :
    (a-t) * ‖v‖^2 ≤ form (model F a t) v := by
  have hv := (operator F (oneKernel F)).le_opNorm v
  have hp : ‖operator F (oneKernel F)‖ ≤ 1 := operator_le F (oneKernel F)
  have hm : (⟪v,operator F (oneKernel F) v⟫_ℂ).re ≤ ‖v‖^2 := by
    rw [sq]
    exact (re_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left
      (hv.trans (mul_le_of_le_one_left (norm_nonneg _) hp)) (norm_nonneg _))
  rw [form,model_apply,inner_sub_right,inner_smul_right,inner_smul_right,
    Complex.sub_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_im,
    show (⟪v,v⟫_ℂ).re = ‖v‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm]
  linarith only [mul_le_mul_of_nonneg_left hm ht]

theorem model_test (a t : ℝ) : form (model F a t) (profile F) = a-t := by
  rw [form,model_profile,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im, show (⟪profile F,profile F⟫_ℂ).re = ‖profile F‖^2 from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (profile F)).symm,unit]
  ring

/-- The variational minimum converges even at the transition point. -/
theorem bottom_approx :
    |m F (physical r) - (d r.α r.κ + r.B)| ≤ tolerance r F := by
  let A := model F (base r.α+r.B) (coefficient r.α r.κ 1)
  let D' := WeightedBlock.D F (physical r)
  have he : ‖D'-A‖ ≤ tolerance r F := D_approx F r
  rw [abs_sub_le_iff]
  constructor
  · have hi := inf_test F (physical r) (unit F)
    have ht := variation D' A (profile F)
    rw [unit,one_pow,mul_one] at ht
    have ha : form A (profile F) = base r.α+r.B - coefficient r.α r.κ 1 := model_test F _ _
    unfold d
    linarith only [hi,ht,he,ha]
  · rw [sub_le_comm]
    refine (le_inf_iff (unit F) (D_sa F (physical r))).mpr ?_
    intro v
    have ha := model_min F (base r.α+r.B) (coefficient_pos r).le v
    have ht := variation A D' v
    rw [norm_sub_rev] at ht
    unfold d
    linarith only [ha,ht,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

theorem D_norm : ‖D F (physical r)‖ ≤
    |base r.α + r.B| + |coefficient r.α r.κ 1| + tolerance r F := by
  let A := model F (base r.α+r.B) (coefficient r.α r.κ 1)
  calc
    _ = ‖A + (D F (physical r) - A)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le ..).trans (add_le_add (model_norm F _ _) (D_approx F r))

theorem profile_approx (T : H F →L[ℂ] H F)
    (he : ‖T - model F (base r.α+r.B) t‖ ≤ tolerance r F) :
    ‖T (profile F) - ((base r.α+r.B-t : ℝ):ℂ) • profile F‖ ≤ tolerance r F := by
  have ht := (T - model F (base r.α+r.B) t).le_opNorm (profile F)
  change ‖T (profile F) - model F (base r.α+r.B) t (profile F)‖ ≤
    ‖T - model F (base r.α+r.B) t‖ * ‖profile F‖ at ht
  rw [model_profile,unit,mul_one] at ht
  exact ht.trans he

def product (r : Regime) := (d r.α r.κ + r.B) * (k r.α r.κ + r.B)

theorem product_residual :
    ‖D F (physical r) (K F (physical r) (profile F)) - (product r:ℂ) • profile F‖ ≤
    (‖D F (physical r)‖ + |k r.α r.κ + r.B|) * tolerance r F := by
  let u := profile F
  let D' := WeightedBlock.D F (physical r)
  let K' := K F (physical r)
  let b := k r.α r.κ + r.B
  let a := d r.α r.κ + r.B
  have hd : ‖D' u - (a:ℂ) • u‖ ≤ tolerance r F := by
    unfold a d
    rw [sub_add_eq_add_sub]
    exact profile_approx F r D' (D_approx F r)
  have hk : ‖K' u - (b:ℂ) • u‖ ≤ tolerance r F := by
    unfold b k
    rw [sub_add_eq_add_sub]
    exact profile_approx F r K' (K_approx F r)
  have he : D' (K' u) - (product r:ℂ) • u =
      D' (K' u - (b:ℂ) • u) + (b:ℂ) • (D' u - (a:ℂ) • u) := by
    change D' (K' u) - ((a*b : ℝ):ℂ) • u = _
    rw [map_sub,map_smul,smul_sub,smul_smul,Complex.ofReal_mul,mul_comm (a:ℂ)]
    abel
  change ‖D' (K' u) - (product r:ℂ) • u‖ ≤ (‖D'‖ + |b|) * _
  rw [he,add_mul]
  apply (norm_add_le ..).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((D'.le_opNorm _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _))


/-- Projection of the actual eigenvalue equation onto the profile.
The residual is DK u − d k u because the right eigenvector sees KD. -/
theorem mode_test {p : H F × H F} {τ c C X δ : ℝ}
    (hp : RealPair F (physical r) τ p)
    (hs : ModeScale.Sizes F (physical r) p c C X δ) :
    |τ^2 + product r| ≤ 2*(‖D F (physical r)‖ + |k r.α r.κ + r.B|) * tolerance r F := by
  let P := physical r
  let u := profile F
  let w := D F P (K F P u) - (product r:ℂ) • u
  have hK := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (K_sa F P)
  have he : ⟪w,p.1⟫_ℂ =
      ((-(τ^2 + product r) : ℝ):ℂ) * (ModeScale.amp F p.1 : ℂ) := by
    unfold w u
    rw [inner_sub_left,(D_symm F P).apply_clm,hK.apply_clm,hp.1.2.1,map_smul,hp.1.1,
      inner_smul_right,inner_smul_left,Complex.conj_ofReal,hs.first]
    push_cast
    ring
  have hh := norm_inner_le_norm (𝕜 := ℂ) w p.1
  rw [he,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_neg,abs_of_pos hs.pos] at hh
  apply (mul_le_mul_iff_left₀ hs.pos).mp
  apply hh.trans
  apply (mul_le_mul (product_residual F r) hs.width.2 (norm_nonneg _)
    ((norm_nonneg _).trans (product_residual F r))).trans
  exact le_of_eq (by ring)

end Approximation

theorem k_pos (ha : 0 < α) (h1 : α < 1) (hκ : 0 < κ) : 0 < k α κ := by
  obtain ⟨c,C,hc,_,hu⟩ := uniform_bounds ha h1
  obtain ⟨F,h⟩ := thin_front ha h1
  let r : Regime := ⟨α,κ,0,ha,h1,hκ,le_rfl⟩
  have hs := hu F (h.small ha h1) r rfl
  have hd := (hs.decay 1 (one_mem F) 1 (one_mem F)).1
  have he (x : ℝ) (hx : 0 ≤ x) : M (physicalKernel r hx) (-1) 1 1 = coefficient α x (-1) := by
    norm_num [M,physicalKernel,coefficient,r]
  have hl := (mul_pos hc (low_pos _)).trans_le hd
  change 0 < M (physicalKernel r (le_refl 0)) (-1) 1 1 -
    M (physicalKernel r hκ.le) (-1) 1 1 at hl
  rw [he,he,base_eq ha h1] at hl
  exact hl

/-- The limiting coefficient is computed for the physical equations,
and the branch is clipped to zero above its threshold. -/
def clipped (r : Regime) (F : Front) :=
  if m F (physical r) < 0 then square F (physical r) else 0

def factor (r : Regime) :=
  2 * (|base r.α + r.B| + |coefficient r.α r.κ 1| + 1 + |k r.α r.κ + r.B|)

/-- The error bound remains valid if the sign of m differs from the
sign of its limit. No exclusion of the exact threshold is needed. -/
theorem clipped_estimate (r : Regime) {F : Front} {c C z L : ℝ}
    (hc : ModeScale.Control F (physical r) (d₀ r.α) c C (error r.α F.ε) z L)
    (he : error r.α F.ε ≤ ModeScale.threshold (d₀ r.α) c C z L)
    (ht : tolerance r F ≤ 1) :
    |clipped r F - limit r.α r.κ r.B| ≤ factor r * tolerance r F := by
  have hp := (tolerance_pos F r).le
  have hk := add_pos_of_pos_of_nonneg (k_pos r.hα r.h1 r.hk) r.hB
  have hfac : |k r.α r.κ + r.B| ≤ factor r := by
    unfold factor
    linarith only [abs_nonneg (base r.α+r.B),abs_nonneg (coefficient r.α r.κ 1),
      abs_nonneg (k r.α r.κ + r.B)]
  have hfac' := (abs_nonneg _).trans hfac
  have hl : limit r.α r.κ r.B = max 0 (-product r) := by
    rw [limit,product,neg_mul]
  rw [hl,clipped]
  split
  · next hm =>
      obtain ⟨_,hpos,hu,hv⟩ := front_root hc.bounds hm
      have hs := mode_test F r hv (hc.estimates he hm hu hv).sizes
      rw [Real.sq_sqrt hpos.le] at hs
      have hq : 2*(‖D F (physical r)‖ + |k r.α r.κ + r.B|) ≤ factor r := by
        unfold factor
        linarith only [D_norm F r,ht]
      apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_right hq hp))
      rcases le_total 0 (-product r) with h | h
      · rw [max_eq_right h,sub_neg_eq_add]
      · rw [max_eq_left h,sub_zero,abs_of_pos hpos]
        exact le_trans (le_add_of_nonneg_right (neg_nonpos.mp h)) (le_abs_self _)
  · next hm =>
      rw [zero_sub,abs_neg,abs_of_nonneg (le_max_left ..)]
      apply max_le (mul_nonneg hfac' hp)
      have hd := (abs_sub_le_iff.mp (bottom_approx F r)).1
      have hh : -(d r.α r.κ + r.B) ≤ tolerance r F :=
        by linarith only [hd,le_of_not_gt hm]
      rw [product,← neg_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left hh hk.le).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hfac) hp)


/-- Shrinking supports with no control of the profile shape beyond
the hypotheses of §2.1. -/
def shrinking : Filter Front := comap Front.ε (𝓝[>] 0)

theorem shrinking_nonempty : shrinking.NeBot := by
  apply comap_neBot
  intro E hE
  obtain ⟨z,hz,hz'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ E from hE).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num))).exists
  obtain ⟨F,hF⟩ := front_exists z hz'.1 hz'.2.le
  exact ⟨F,by rw [hF]; exact hz⟩

theorem thickness : Tendsto Front.ε shrinking (𝓝 0) :=
  (show Tendsto Front.ε shrinking (𝓝[>] 0) from tendsto_comap).mono_right nhdsWithin_le_nhds

theorem error_limit (h1 : α < 1) :
    Tendsto (fun F : Front => error α F.ε) shrinking (𝓝 0) := by
  have hc : Continuous (error α) := continuous_id.add
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr h1.le))))
  have h0 : error α 0 = 0 := by simp [error,Real.zero_rpow (sub_pos.mpr h1).ne']
  simpa only [h0,Function.comp_def] using (hc.tendsto 0).comp thickness

theorem thin (ha : 0 < α) (h1 : α < 1) :
    ∀ᶠ F in shrinking, Thin α F := by
  filter_upwards [(error_limit h1).eventually (gt_mem_nhds (div_pos (d₀_pos ha h1)
    (show (0:ℝ)<8 by norm_num)))] with F hf
  unfold Thin
  linarith only [hf]

theorem tolerance_limit (r : Regime) : Tendsto (tolerance r) shrinking (𝓝 0) := by
  change Tendsto (fun F : Front => (r.B+4) * error r.α F.ε) shrinking (𝓝 0)
  simpa only [mul_zero] using (error_limit r.h1).const_mul (r.B+4)

/-- Quantitative convergence in operator norm, with no uniformity in
α requested. The estimate is independent of κ. -/
theorem operator_rate (r : Regime) (hs : |s| ≤ 1) (F : Front) :
    ‖difference F (U F (physical r)) (kernel F (physical r).G s) -
      model F (base r.α + r.B) (coefficient r.α r.κ s)‖ ≤
      (4*(1+2*FrozenKernel.C r.α)) * (1+r.B) * F.ε ^ (1-r.α) := by
  have he := ModeScale.error_bound r.hα F
  have hb := r.hB
  have hc := C_pos r.hα r.h1
  have hx := F.small.1
  apply (approximation F r hs).trans
  unfold tolerance
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ r.B+4)).trans
  linarith only [mul_nonneg hb (show 0 ≤ (1+2*FrozenKernel.C r.α)*F.ε ^ (1-r.α)
    by positivity)]

theorem bottom_limit (r : Regime) :
    Tendsto (fun F => m F (physical r)) shrinking (𝓝 (d r.α r.κ + r.B)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tolerance_limit r)
    (fun _ => dist_nonneg) (fun F => by rw [Real.dist_eq]; exact bottom_approx F r)

theorem rate_limit (r : Regime) :
    Tendsto (clipped r) shrinking (𝓝 (limit r.α r.κ r.B)) := by
  obtain ⟨c,C,z,L,hc,hC,_,_,hu⟩ := ModeScale.uniform_control r.hα r.h1
  have he := ModeScale.threshold_pos (d₀_pos r.hα r.h1) hc hC z L
  have hlim : Tendsto (fun F => factor r * tolerance r F) shrinking (𝓝 0) := by
    simpa using (tolerance_limit r).const_mul (factor r)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [(tolerance_limit r).eventually (gt_mem_nhds zero_lt_one),
    (error_limit r.h1).eventually (gt_mem_nhds he)] with F ht hd
  rw [Real.dist_eq]
  exact clipped_estimate r (hu F (hd.le.trans (min_le_left ..)) r rfl) hd.le ht.le

theorem clipped_eq {F : Front} (ha : 0 < α) (h1 : α < 1) (h : Thin α F)
    (hκ : 0 < κ) (hb : 0 ≤ B) :
    clipped ⟨α,κ,B,ha,h1,hκ,hb⟩ F = q ha h1 h hb κ := by
  let r : Regime := ⟨α,κ,B,ha,h1,hκ,hb⟩
  have hP : input ha h1 hb κ = physical r := by simp [input,regime,r,hκ]
  have hs := critical_spec ha h1 h hb
  rcases lt_or_ge κ (critical ha h1 h B) with hk | hk
  · have hm := hs.left κ ⟨hκ,hk⟩
    rw [hP] at hm
    obtain ⟨_,_,_,_,hu⟩ := uniform_bounds ha h1
    have hp := (front_root (hu F (h.small ha h1) r rfl) hm).2.1
    have hh : 0 ≤ physicalSquare ha h1 hb F κ := by rw [physicalSquare,hP]; exact hp.le
    rw [clipped,ite_eq_left hm,show q ha h1 h hb κ = physicalSquare ha h1 hb F κ from
      Band.rate_sq ⟨hκ,hk⟩ hh,physicalSquare,hP]
  · have hm : 0 ≤ m F (input ha h1 hb κ) := by
      rcases hk.eq_or_lt with rfl | hk'
      · exact hs.zero.ge
      · exact (hs.right κ hk').le
    rw [hP] at hm
    rw [clipped,ite_eq_right hm.not_gt,q_right hk]

section Scalar

theorem d_mono (h1 : α < 1) : StrictMonoOn (d α) (Ioi 0) := by
  intro x hx y hy hxy
  have h₁ : G α y 0 < G α x 0 := G_frequency_strictAntiOn h1 0 hx hy hxy
  have h₂ : G α y 2 < G α x 2 := G_frequency_strictAntiOn h1 2 hx hy hxy
  unfold d coefficient
  linarith only [h₁,h₂]

theorem d_cont (h1 : α < 1) : ContinuousOn (d α) (Ioi 0) := by
  intro x hx
  exact (continuousAt_const.sub ((G_frequency_deriv h1 hx 0).continuousAt.add
    (continuousAt_const.mul (G_frequency_deriv h1 hx 2).continuousAt))).continuousWithinAt

theorem d_left (h1 : α < 1) : Tendsto (d α) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro z
  have hl := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h1)).const_mul_atTop (g_pos h1)
  filter_upwards [self_mem_nhdsWithin,hl.eventually (eventually_ge_atTop (base α-z))] with x hx ht
  have hx' : 0 < x := hx
  change base α-z ≤ g α * x^(α-1) at ht
  rw [d,coefficient,G_zero h1 hx']
  linarith only [ht,G_pos h1 hx' 2]

theorem d_right (ha : 0 < α) (h1 : α < 1) : Tendsto (d α) atTop (𝓝 (base α)) := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr h1)
  rw [show -(1-α) = α-1 by ring] at ht
  have ht' : Tendsto (fun x => 2*(g α * x^(α-1))) atTop (𝓝 0) := by
    simpa using (ht.const_mul (g α)).const_mul 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : G α x 2 ≤ G α x 0 := G_antitoneOn ha h1 hx.le
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_two) zero_le_two
  rw [Real.dist_eq,d,sub_right_comm,sub_self,zero_sub,abs_neg,coefficient,
    abs_of_pos (add_pos (G_pos h1 hx _) (mul_pos zero_lt_one (G_pos h1 hx _))),
    ← G_zero h1 hx]
  linarith only [hs]

/-- The point at which the limiting derivative changes sign. -/
def turn (α : ℝ) : ℝ := (base α / g α) ^ ((α-1)⁻¹)

theorem turn_pos (ha : 0 < α) (h1 : α < 1) : 0 < turn α :=
  Real.rpow_pos_of_pos (div_pos (base_pos ha h1) (g_pos h1)) _

theorem turn_eq (ha : 0 < α) (h1 : α < 1) : G α (turn α) 0 = base α := by
  have hg := g_pos h1
  have hb := base_pos ha h1
  rw [G_zero h1 (turn_pos ha h1),turn,← Real.rpow_mul (div_pos hb hg).le,
    inv_mul_cancel₀ (sub_neg.mpr h1).ne,Real.rpow_one,mul_div_cancel₀ _ hg.ne']

theorem turn_unique (ha : 0 < α) (h1 : α < 1) (hκ : 0 < κ) :
    G α κ 0 = base α ↔ κ = turn α := by
  constructor
  · intro he
    exact (G_frequency_strictAntiOn h1 0).injOn hκ (turn_pos ha h1)
      (he.trans (turn_eq ha h1).symm)
  · rintro rfl
    exact turn_eq ha h1

theorem turn_negative (ha : 0 < α) (h1 : α < 1) : d α (turn α) < 0 := by
  rw [d,coefficient,turn_eq ha h1]
  linarith only [G_pos h1 (turn_pos ha h1) 2]

theorem zero_unique (ha : 0 < α) (h1 : α < 1) :
    ∃! x, x ∈ Ioi (0:ℝ) ∧ d α x = 0 := by
  have hp := turn_pos ha h1
  obtain ⟨y,hy,hy'⟩ := ((d_right ha h1).eventually (lt_mem_nhds (base_pos ha h1)) |>.and
    (eventually_gt_atTop (turn α))).exists
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo hy'.le
    ((d_cont h1).mono (fun _ hv => hp.trans_le hv.1)) ⟨turn_negative ha h1,hy⟩
  refine ⟨x,⟨hp.trans hx.1,hz⟩,?_⟩
  intro z hz'
  exact (d_mono h1).injOn hz'.1 (hp.trans hx.1) (hz'.2.trans hz.symm)

theorem limit_slope (ha : 0 < α) (h1 : α < 1) (hκ : 0 < κ) (hd : d α κ < 0) :
    HasDerivAt (limit α κ) (2*(G α κ 0-base α)) 0 := by
  have hv := ((hasDerivAt_id' (0:ℝ)).const_add (d α κ)).neg.mul
    ((hasDerivAt_id' (0:ℝ)).const_add (k α κ))
  change HasDerivAt (fun B => -(d α κ+B) * (k α κ+B))
    (-1 * (k α κ + 0) + -(d α κ + 0) * 1) 0 at hv
  have he : -1 * (k α κ + 0) + -(d α κ + 0) * 1 = 2*(G α κ 0-base α) := by
    unfold k d coefficient
    ring
  rw [he] at hv
  apply hv.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (neg_pos.mpr hd),lt_mem_nhds (neg_neg_of_pos (k_pos ha h1 hκ))]
    with B hb hb'
  change max 0 (-(d α κ+B) * (k α κ+B)) = -(d α κ+B) * (k α κ+B)
  exact max_eq_right (mul_nonneg (neg_nonneg.mpr (by linarith)) (by linarith))

theorem sign_change (ha : 0 < α) (h1 : α < 1) (hκ : 0 < κ) (hd : d α κ < 0) :
    (0 < deriv (limit α κ) 0 ↔ κ < turn α) ∧
    (deriv (limit α κ) 0 = 0 ↔ κ = turn α) ∧
    (deriv (limit α κ) 0 < 0 ↔ turn α < κ) := by
  rw [(limit_slope ha h1 hκ hd).deriv,← turn_eq ha h1]
  have hm := G_frequency_strictAntiOn h1 0
  have hp := turn_pos ha h1
  rcases lt_trichotomy κ (turn α) with h | h | h
  · have hh : G α (turn α) 0 < G α κ 0 := hm hκ hp h
    constructor
    · exact iff_of_true (by linarith) h
    · exact ⟨iff_of_false (by linarith) h.ne,iff_of_false (by linarith) h.not_gt⟩
  · simp [h]
  · have hh : G α κ 0 < G α (turn α) 0 := hm hp hκ h
    exact ⟨iff_of_false (by linarith) h.not_gt,iff_of_false (by linarith) h.ne',
      iff_of_true (by linarith) h⟩

end Scalar

section Threshold
variable (ha : 0 < α) (h1 : α < 1)

/-- The threshold is defined on the shrinking family. Its extension
beyond the thickness range is irrelevant to convergence. -/
def endpoint (F : Front) : ℝ := by
  classical
  exact if h : Thin α F then critical ha h1 h 0 else 0

theorem endpoint_eq {F : Front} (h : Thin α F) :
    endpoint ha h1 F = critical ha h1 h 0 := by simp [endpoint,h]

theorem bottom_zero_limit (hκ : 0 < κ) :
    Tendsto (fun F => m F (input ha h1 le_rfl κ)) shrinking (𝓝 (d α κ)) := by
  let r : Regime := ⟨α,κ,0,ha,h1,hκ,le_rfl⟩
  have he : input ha h1 le_rfl κ = physical r := by simp [input,regime,hκ,r]
  simp_rw [he]
  simpa only [r,add_zero] using bottom_limit r

theorem below (hκ : 0 < κ) (hd : d α κ < 0) :
    ∀ᶠ F in shrinking, κ < endpoint ha h1 F := by
  filter_upwards [thin ha h1,(bottom_zero_limit ha h1 hκ).eventually (gt_mem_nhds hd)]
    with F ht hm
  rw [endpoint_eq ha h1 ht]
  have hc := critical_spec ha h1 ht (le_refl 0)
  change m F (input ha h1 le_rfl κ) < 0 at hm
  by_contra! hh
  rcases hh.eq_or_lt with hh | hh
  · rw [← hh,hc.zero] at hm
    exact lt_irrefl _ hm
  · exact hm.not_ge (hc.right κ hh).le

theorem above (hκ : 0 < κ) (hd : 0 < d α κ) :
    ∀ᶠ F in shrinking, endpoint ha h1 F < κ := by
  filter_upwards [thin ha h1,(bottom_zero_limit ha h1 hκ).eventually (lt_mem_nhds hd)]
    with F ht hm
  rw [endpoint_eq ha h1 ht]
  have hc := critical_spec ha h1 ht (le_refl 0)
  change 0 < m F (input ha h1 le_rfl κ) at hm
  by_contra! hh
  rcases hh.eq_or_lt with hh | hh
  · rw [hh,hc.zero] at hm
    exact lt_irrefl _ hm
  · exact hm.not_ge (hc.left κ ⟨hκ,hh⟩).le

theorem endpoint_limit {z : ℝ} (hz : 0 < z) (hd : d α z = 0) :
    Tendsto (endpoint ha h1) shrinking (𝓝 z) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    rcases le_or_gt x 0 with hx' | hx'
    · filter_upwards [thin ha h1] with F ht
      rw [endpoint_eq ha h1 ht]
      exact hx'.trans_lt (critical_spec ha h1 ht (le_refl 0)).pos
    · exact below ha h1 hx' ((d_mono h1 hx' hz hx).trans_eq hd)
  · intro x hx
    have hp := hz.trans hx
    exact above ha h1 hp (hd.symm.trans_lt (d_mono h1 hz hp hx))

/-- The positive zero of d is the limiting threshold. The change of
sign in the derivative happens strictly below it, and below every
sufficiently thin profile's zero-shear threshold. -/
theorem thresholds :
    ∃ z > 0, d α z = 0 ∧ Tendsto (endpoint ha h1) shrinking (𝓝 z) ∧
      turn α < z ∧ ∀ᶠ F in shrinking, ∀ h : Thin α F, turn α < critical ha h1 h 0 := by
  obtain ⟨z,⟨hz,hd⟩,_⟩ := zero_unique ha h1
  refine ⟨z,hz,hd,endpoint_limit ha h1 hz hd,?_,?_⟩
  · by_contra! he
    have hh : d α z ≤ d α (turn α) := (d_mono h1).monotoneOn hz (turn_pos ha h1) he
    exact (turn_negative ha h1).not_ge (hd.symm.trans_le hh)
  · filter_upwards [below ha h1 (turn_pos ha h1) (turn_negative ha h1)] with F hh
    intro ht
    rwa [← endpoint_eq ha h1 ht]

end Threshold


section SquareRoot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Fix the real scalar structure induced by the complex Hilbert
space when applying the continuous functional calculus to L². -/
def rootOp (A : E →L[ℂ] E) := CFC.sqrt A

theorem root_data {A : E →L[ℂ] E} (hA : 0 ≤ A) :
    let S := rootOp A
    IsSelfAdjoint S ∧ S ∘L S = A ∧ ‖S‖ ^ 2 = ‖A‖ := by
  intro S
  have hs : IsSelfAdjoint S := .of_nonneg (CFC.sqrt_nonneg A)
  have he : S * S = A := CFC.sqrt_mul_sqrt_self A hA
  exact ⟨hs,he,by rw [CStarRing.norm_sq,hs.star_eq,he]⟩

theorem sqrt_residual {A : E →L[ℂ] E} (hA : 0 ≤ A) {b : ℝ} (hb : 0 < b) (u : E) :
    ‖rootOp A u - (Real.sqrt b : ℂ) • u‖ ≤ ‖A u - (b:ℂ) • u‖ / Real.sqrt b := by
  let S := CFC.sqrt A
  let z := Real.sqrt b
  let v := S u - (z:ℂ) • u
  have hs : 0 ≤ S := CFC.sqrt_nonneg A
  have hz : 0 < z := Real.sqrt_pos.mpr hb
  have he : S v + (z:ℂ) • v = A u - (b:ℂ) • u := by
    have he' : S (S u) = A u := congrArg (fun T : E →L[ℂ] E => T u)
      (CFC.sqrt_mul_sqrt_self A hA)
    unfold v
    rw [map_sub,map_smul,he',smul_sub,smul_smul,← Complex.ofReal_mul,← sq]
    rw [show z^2 = b from Real.sq_sqrt hb.le]
    abel
  change ‖v‖ ≤ ‖A u - (b:ℂ) • u‖ / z
  rw [← he,le_div_iff₀ hz]
  by_cases hv : v = 0
  · simp [hv]
  have hn := (ContinuousLinearMap.nonneg_iff_isPositive.mp hs).re_inner_nonneg_right v
  have hh := re_inner_le_norm (𝕜 := ℂ) v (S v + (z:ℂ) • v)
  rw [inner_add_right,inner_smul_right,RCLike.re_eq_complex_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,show (⟪v,v⟫_ℂ).re = ‖v‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm] at hh
  change 0 ≤ (⟪v,S v⟫_ℂ).re at hn
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp
  linarith only [hn,hh]

end SquareRoot

section Sandwich

variable (F : Front)

/-- A rank-one projection only tests the error on the vector u.
This commutator bound eliminates the need for polynomial approximation. -/
theorem model_commutator (S : H F →L[ℂ] H F) (hs : S.toLinearMap.IsSymmetric)
    (a t z : ℝ) :
    ‖model F a t ∘L S - S ∘L model F a t‖ ≤
      2 * |t| * ‖S (profile F) - (z:ℂ) • profile F‖ := by
  let u := profile F
  let w := S u - (z:ℂ) • u
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have he : (model F a t ∘L S - S ∘L model F a t) v =
      (t:ℂ) • (⟪u,v⟫_ℂ • w - ⟪w,v⟫_ℂ • u) := by
    change model F a t (S v) - S (model F a t v) = _
    unfold w u
    rw [model_apply,model_apply,one_projection,one_projection,map_sub,map_smul,map_smul,
      map_smul,inner_sub_left,inner_smul_left,Complex.conj_ofReal,hs.apply_clm,
      smul_sub ⟪profile F,v⟫_ℂ, sub_smul _ _ (profile F)]
    have hz : ⟪profile F,v⟫_ℂ • ((z:ℂ) • profile F) =
        ((z:ℂ) * ⟪profile F,v⟫_ℂ) • profile F := by rw [smul_smul,mul_comm]
    simp only [smul_sub,hz]
    abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (abs_nonneg t))
  rw [norm_smul,norm_smul,show ‖u‖ = 1 from unit F,mul_one]
  have hv := norm_inner_le_norm (𝕜 := ℂ) w v
  have hu : ‖⟪u,v⟫_ℂ‖ ≤ ‖v‖ := ModeScale.amplitude_bound F v
  have hh := add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg w)) hv
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg t)).trans_eq (by unfold w u; ring)

variable (r : Regime)

def normal (r : Regime) := |base r.α+r.B| + |coefficient r.α r.κ (-1)| + 1

def residualConstant (r : Regime) :=
  normal r + Real.sqrt (normal r) * (2 * |coefficient r.α r.κ 1| / Real.sqrt (k r.α r.κ + r.B))
    + (|base r.α + r.B| + |coefficient r.α r.κ 1|)

/-- The H estimate in the two-front computation. For fixed κ and B the
right side tends to zero on the varying family of spaces. -/
theorem sandwich_bound (ht : tolerance r F ≤ 1) (hk : 0 ≤ K F (physical r)) :
    ‖Hblock F (physical r) -
      model F (base r.α + r.B) (coefficient r.α r.κ (-1)) ∘L
        model F (base r.α + r.B) (coefficient r.α r.κ 1)‖ ≤
        residualConstant r * tolerance r F := by
  let P := physical r
  let S := rootOp (K F P)
  let A := model F (base r.α+r.B) (coefficient r.α r.κ (-1))
  let B := model F (base r.α+r.B) (coefficient r.α r.κ 1)
  let b := k r.α r.κ + r.B
  let δ := tolerance r F
  have hp := (tolerance_pos F r).le
  have hb : 0 < b := add_pos_of_pos_of_nonneg (k_pos r.hα r.h1 r.hk) r.hB
  obtain ⟨hs,he,hss⟩ := root_data hk
  have hn : ‖S‖ ^ 2 ≤ normal r := by
    apply hss.trans_le
    calc
      _ = ‖A + (K F P - A)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le ..).trans (add_le_add (model_norm F _ _) ((K_approx F r).trans ht))
  have hns := Real.le_sqrt_of_sq_le hn
  have hu : ‖K F P (profile F) - (b:ℂ) • profile F‖ ≤ δ := by
    unfold b k
    rw [sub_add_eq_add_sub]
    exact profile_approx F r _ (K_approx F r)
  have hw := (sqrt_residual hk hb (profile F)).trans
    (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _))
  have hd : ‖B ∘L S - S ∘L B‖ ≤ 2 * |coefficient r.α r.κ 1| * (δ / Real.sqrt b) :=
    (model_commutator F S (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs)
      (base r.α+r.B) (coefficient r.α r.κ 1) (Real.sqrt b)).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have heq : Hblock F P - A ∘L B =
      (S ∘L (D F P - B) ∘L S) + S ∘L (B ∘L S - S ∘L B) + (K F P - A) ∘L B := by
    apply ContinuousLinearMap.ext
    intro v
    have he' : S (S (B v)) = K F P (B v) := congrArg (fun T : H F →L[ℂ] H F => T (B v)) he
    change S (D F P (S v)) - A (B v) =
      S (D F P (S v) - B (S v)) + S (B (S v) - S (B v)) + (K F P (B v) - A (B v))
    rw [map_sub,map_sub,he']
    abel
  change ‖Hblock F P - A ∘L B‖ ≤ residualConstant r * δ
  rw [heq]
  have hd₁ : ‖S ∘L (D F P - B) ∘L S‖ ≤ normal r * δ := by
    have hh := ContinuousLinearMap.opNorm_comp_le S ((D F P - B) ∘L S)
    apply hh.trans
    have hj := (ContinuousLinearMap.opNorm_comp_le (D F P - B) S).trans
      (mul_le_mul_of_nonneg_right (D_approx F r) (norm_nonneg _))
    apply (mul_le_mul_of_nonneg_left hj (norm_nonneg S)).trans
    linarith only [mul_le_mul_of_nonneg_right hn hp]
  have hd₂ := (ContinuousLinearMap.opNorm_comp_le S (B ∘L S - S ∘L B)).trans
    (mul_le_mul hns hd (norm_nonneg _) (Real.sqrt_nonneg _))
  have hd₃ := (ContinuousLinearMap.opNorm_comp_le (K F P - A) B).trans
    (mul_le_mul (K_approx F r) (model_norm F (base r.α+r.B) (coefficient r.α r.κ 1))
      (norm_nonneg _) hp)
  apply (norm_add_le ..).trans
  have hh := add_le_add ((norm_add_le (S ∘L (D F P - B) ∘L S)
    (S ∘L (B ∘L S - S ∘L B))).trans (add_le_add hd₁ hd₂)) hd₃
  apply hh.trans
  unfold residualConstant
  unfold b
  exact le_of_eq (by ring)

theorem sandwich_limit :
    Tendsto (fun F => ‖Hblock F (physical r) -
      model F (base r.α + r.B) (coefficient r.α r.κ (-1)) ∘L
        model F (base r.α + r.B) (coefficient r.α r.κ 1)‖) shrinking (𝓝 0) := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hh : Tendsto (fun F => residualConstant r * tolerance r F) shrinking (𝓝 0) := by
    simpa using (tolerance_limit r).const_mul (residualConstant r)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [thin r.hα r.h1,(tolerance_limit r).eventually (gt_mem_nhds zero_lt_one)]
    with F hf ht
  exact sandwich_bound F r ht.le (K_nonneg F _ (hu F (hf.small r.hα r.h1) r rfl))

end Sandwich

end Gsqg.TwoFrontLimit
