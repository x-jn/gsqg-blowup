module

public import Gsqg.AnalyticGraph
public import Gsqg.CauchyKernel

@[expose] public section

/-!
# Small graph increments in the nonlinear expansion (Proposition 3.9)

The Fourier mass bound gives both controls on δ in the proof of (nl:exp).
The estimates include the two components of the vertical support and
require no smallness of the horizontal scale. We state them with the
maximum norm and also transfer them to the Euclidean radius of the
holomorphic Taylor expansion.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Gsqg.GraphIncrement
open Compactness VerticalJet StarProduct AnalyticGraph CauchyKernel

variable {ε x y t r L : ℝ} {μ : Measure ℝ} {m : ℕ}

/-- The scalar profile at a point of the vertical domain. -/
def profile (u : Jet (domain ε) m) : ℝ → ℂ := rep (coord (domain ε) m 0 u)

theorem norm_profile (u : Jet (domain ε) m) (hy : y ∈ domain ε) :
    ‖profile u y‖ ≤ ‖u‖ := by
  rw [profile, rep_of_mem _ hy]
  exact norm_coordCLM_le (domain ε) m 0 ⟨y,hy⟩ u

theorem norm_profile_sub (u v : Jet (domain ε) m) (hy : y ∈ domain ε) :
    ‖profile u y - profile v y‖ ≤ ‖u-v‖ := by
  rw [profile, profile, rep_of_mem _ hy, rep_of_mem _ hy]
  have he := norm_coordCLM_le (domain ε) m 0 ⟨y,hy⟩ (u-v)
  rw [map_sub] at he
  exact he

/-- A same-component increment only requires the first vertical derivative. -/
theorem piece_increment (u : Jet (domain ε) (m+1))
    {K : Set ℝ} (hK : K ⊆ domain ε) (hc : IsCompact K) (hv : Convex ℝ K)
    (hy : y ∈ K) (ht : t ∈ K) :
    ‖profile u y - profile u t‖ ≤ ‖u‖ * |y-t| := by
  let d := rep (coord (domain ε) (m+1) (0 : Fin (m+1)).succ u)
  have hd : ∀ z ∈ K, HasDerivWithinAt (profile u) (d z) K z :=
    deriv_piece (domain ε) (m+1) u 0 K hK hc hv
  have hb : ∀ z ∈ K, ‖d z‖ ≤ ‖u‖ := by
    intro z hz
    unfold d
    rw [rep_of_mem _ (hK hz)]
    exact norm_coordCLM_le _ _ _ ⟨z,hK hz⟩ _
  simpa only [Real.norm_eq_abs] using hv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ht hy

/-- The version used for a single frequency, including a crossing
between the two intervals. -/
theorem profile_difference (he : ε ≤ 1/10) (u : Jet (domain ε) (m+1))
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) :
    ‖profile u y - profile u t‖ ≤ 2 * |y-t| * ‖u‖ := by
  have hsame : ‖u‖ * |y-t| ≤ 2 * |y-t| * ‖u‖ := by
    nlinarith [show 0 ≤ ‖u‖ * |y-t| by positivity]
  have hcross (h : 1 ≤ |y-t|) : ‖profile u y - profile u t‖ ≤ 2 * |y-t| * ‖u‖ := by
    refine (norm_sub_le ..).trans ((add_le_add (norm_profile u hy) (norm_profile u ht)).trans ?_)
    nlinarith [norm_nonneg u]
  rcases hy with hy|hy <;> rcases ht with ht|ht
  · exact (piece_increment u subset_union_left isCompact_Icc (convex_Icc _ _) hy ht).trans hsame
  · exact hcross (by rw [abs_sub_comm]; exact Multilinear.profile_separation he ht hy)
  · exact hcross (Multilinear.profile_separation he hy ht)
  · exact (piece_increment u subset_union_right isCompact_Icc (convex_Icc _ _) hy ht).trans hsame

/-- The displacement in the physical operator at r, y and y'. -/
def delta (μ : Measure ℝ) (L : ℝ) (f : ℝ → Jet (domain ε) m) (x r y t : ℝ) : ℂ :=
  profile (synth μ f x) y - profile (synth μ f (x-L*r)) t

theorem delta_uniform {f : ℝ → Jet (domain ε) m} {a : ℕ} {ρ : ℝ}
    (hf : IsGraph μ a ρ L f) (hρ : 0 ≤ ρ) (hy : y ∈ domain ε) (ht : t ∈ domain ε) :
    ‖delta μ L f x r y t‖ ≤ 2 * (mass μ a ρ L f).toReal := by
  unfold delta
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add
    ((norm_profile _ hy).trans (hf.synth_bound hρ _))
    ((norm_profile _ ht).trans (hf.synth_bound hρ _)))

/-- The factor two is retained even when the two arguments are on
opposite components. In that case the uniform bound suffices. -/
theorem delta_linear {f : ℝ → Jet (domain ε) (m+1)} {a : ℕ} {ρ : ℝ}
    (he : ε ≤ 1/10) (hf : IsGraph μ (a+1) ρ L f) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) :
    ‖delta μ L f x r y t‖ ≤ 2 * (mass μ (a+1) ρ L f).toReal * ‖(r,y-t)‖ := by
  let M := (mass μ (a+1) ρ L f).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have h₁ : |r| ≤ ‖(r,y-t)‖ := by simp
  have h₂ : |y-t| ≤ ‖(r,y-t)‖ := by simp
  have hsame {K : Set ℝ} (hK : K ⊆ domain ε) (hc : IsCompact K) (hv : Convex ℝ K)
      (hy' : y ∈ K) (ht' : t ∈ K) :
      ‖delta μ L f x r y t‖ ≤ 2 * M * ‖(r,y-t)‖ := by
    unfold delta
    have hd := (norm_profile_sub (synth μ f x) (synth μ f (x-L*r)) ht).trans
      (hf.horizontal_increment hρ hL x r)
    have hv' := (piece_increment (synth μ f x) hK hc hv hy' ht').trans
      (mul_le_mul (hf.synth_bound hρ x) h₂ (abs_nonneg _) hM)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (profile (synth μ f x) t) _).trans ?_
    rw [two_mul, add_mul]
    exact add_le_add hv' (hd.trans (mul_le_mul_of_nonneg_left h₁ hM))
  have hcross (h : 1 ≤ |y-t|) : ‖delta μ L f x r y t‖ ≤ 2 * M * ‖(r,y-t)‖ :=
    (delta_uniform hf hρ hy ht).trans (le_mul_of_one_le_right (by positivity) (h.trans h₂))
  rcases hy with hy|hy <;> rcases ht with ht|ht
  · exact hsame subset_union_left isCompact_Icc (convex_Icc _ _) hy ht
  · exact hcross (by rw [abs_sub_comm]; exact Multilinear.profile_separation he ht hy)
  · exact hcross (Multilinear.profile_separation he hy ht)
  · exact hsame subset_union_right isCompact_Icc (convex_Icc _ _) hy ht

theorem abs_vertical (he : ε ≤ 1/10) (hy : y ∈ domain ε) : |y| ≤ 11/10 := by
  rcases hy with hy|hy <;> exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The estimates needed to enter the Taylor disc and to keep the
vertical cutoff inactive, with the actual 1/32 hypothesis. -/
theorem nl_N0_increment {f : ℝ → Jet (domain ε) 1}
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) (x r : ℝ) :
    ‖delta μ L f x r y t‖ ≤ 1/16 ∧
    ‖delta μ L f x r y t‖ ≤ ‖(r,y-t)‖ / 16 ∧
    ‖delta μ L f x r y t‖ ≤ radius r (y-t) / 16 ∧
    ‖(↑(y-t) : ℂ) + delta μ L f x r y t‖ ≤ 3 := by
  have h : 2 * (mass μ 1 0 L f).toReal ≤ 1/16 := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
    rw [ENNReal.toReal_ofReal (by norm_num)] at hb
    linarith
  have hu := (delta_uniform (x := x) (r := r) hf le_rfl hy ht).trans h
  have hd : ‖delta μ L f x r y t‖ ≤ ‖(r,y-t)‖ / 16 := by
    refine (delta_linear he hf le_rfl hL hy ht).trans ?_
    nlinarith [norm_nonneg (r,y-t)]
  refine ⟨hu, hd, hd.trans (div_le_div_of_nonneg_right (norm_le_radius _) (by norm_num)), ?_⟩
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_sub y t, abs_vertical he hy, abs_vertical he ht]


/-- The weaker bound in the definition of the regularized operator
already suffices to put the displacement inside the vertical cutoff. -/
theorem nl_Dreg_height {f : ℝ → Jet (domain ε) m}
    (he : ε ≤ 1/10) (hf : IsGraph μ 0 0 L f)
    (hsmall : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4))
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) (x r : ℝ) :
    ‖(↑(y-t) : ℂ) + delta μ L f x r y t‖ ≤ 3 := by
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
  rw [ENNReal.toReal_ofReal (by norm_num)] at hb
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [delta_uniform (x := x) (r := r) hf le_rfl hy ht,
    abs_sub y t, abs_vertical he hy, abs_vertical he ht]

/-- Bounds on the real displacement used in the Taylor series. -/
theorem nl_N0_real {f : ℝ → Jet (domain ε) 1}
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) (x r : ℝ) :
    |(delta μ L f x r y t).re| ≤ 1/16 ∧
    |(delta μ L f x r y t).re| ≤ ‖(r,y-t)‖ / 16 ∧
    |(delta μ L f x r y t).re| ≤ radius r (y-t) / 16 ∧
    |y-t+(delta μ L f x r y t).re| ≤ 3 := by
  obtain ⟨hu, hm, hd, hv⟩ := nl_N0_increment he hf hL hsmall hy ht x r
  refine ⟨(Complex.abs_re_le_norm _).trans hu, (Complex.abs_re_le_norm _).trans hm,
    (Complex.abs_re_le_norm _).trans hd, ?_⟩
  simpa only [Complex.add_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans hv

/-- A real-valued graph is a condition on synthesis. Individual
frequency coefficients may of course be complex. -/
def RealGraph (μ : Measure ℝ) (f : ℝ → Jet (domain ε) m) : Prop :=
  ∀ x, ∀ y ∈ domain ε, (profile (synth μ f x) y).im = 0

theorem RealGraph.delta_real {f : ℝ → Jet (domain ε) m} (hf : RealGraph μ f)
    (hy : y ∈ domain ε) (ht : t ∈ domain ε) (L x r : ℝ) :
    ((delta μ L f x r y t).re : ℂ) = delta μ L f x r y t := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  simp only [Complex.ofReal_im, delta, Complex.sub_im, hf x y hy, hf (x-L*r) t ht, sub_zero]

/-- Synthesis followed by evaluation agrees with the scalar inverse
transform in the multilinear integral, including its phase convention. -/
theorem inverse_profile {f : ℝ → Jet (domain ε) m} (hf : Integrable f μ)
    (hy : y ∈ domain ε) (x : ℝ) :
    Multilinear.inverse μ (fun k => profile (f k)) x y = profile (synth μ f x) y := by
  let T := coordCLM (domain ε) m 0 ⟨y,hy⟩
  have he : ∀ u : Jet (domain ε) m, profile u y = T u := fun _ => rep_of_mem _ hy
  unfold Multilinear.inverse
  simp_rw [he]
  rw [← synth_map T hf]
  unfold synth
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [Multilinear.phase, smul_eq_mul, mul_comm Complex.I]



/-- The Bochner inverse is continuous into the vertical norm. -/
theorem continuous_synth {f : ℝ → Jet (domain ε) m} (hf : Integrable f μ) :
    Continuous (synth μ f) := by
  refine continuous_of_dominated (F := fun x k => Complex.exp (↑(k*x) * Complex.I) • f k)
    (fun x => (Push.integrable_phase hf measurable_id x).1) ?_ hf.norm
    (ae_of_all _ fun k => by fun_prop)
  intro x
  refine ae_of_all _ fun k => ?_
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

/-- Moving the point of evaluation and extending the profile by zero
outside E gives a measurable height even at a boundary crossing. -/
theorem measurable_profile {f : ℝ → Jet (domain ε) m} (hf : Integrable f μ)
    (L x y : ℝ) : Measurable (fun z : ℝ × ℝ =>
      profile (synth μ f (x-L*z.1)) (y-z.2)) := by
  let S : Set (ℝ × ℝ) := {z | y-z.2 ∈ domain ε}
  have hS : MeasurableSet S :=
    (show Measurable (fun z : ℝ × ℝ => y-z.2) by fun_prop)
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (domain ε))).measurableSet
  apply measurable_of_restrict_of_restrict_compl hS
  · let t : S → domain ε := fun z => ⟨y-z.val.2,z.property⟩
    have ht : Continuous t := Continuous.subtype_mk (by fun_prop) _
    have hc : Continuous (fun z : S =>
        coord (domain ε) m 0 (synth μ f (x-L*z.val.1))) :=
      (coord (domain ε) m 0).continuous.comp ((continuous_synth hf).comp (by fun_prop))
    have h : Continuous (fun z : S =>
        coord (domain ε) m 0 (synth μ f (x-L*z.val.1)) (t z)) := hc.eval ht
    convert h.measurable using 1
    funext z
    exact rep_of_mem (coord (domain ε) m 0 (synth μ f (x-L*z.val.1)))
      (show y-z.val.2 ∈ domain ε from z.property)
  · convert (measurable_const (a := (0 : ℂ)) : Measurable (fun _ : (Sᶜ : Set (ℝ × ℝ)) => (0 : ℂ)))
      using 1
    funext z
    have hz : y - z.val.2 ∉ domain ε := z.property
    simp only [Set.domRestrict_apply, profile, rep, dite_eq_right hz]

/-- The real increment in (r,v) coordinates before restriction to
the support of p(y-v). -/
theorem measurable_delta {f : ℝ → Jet (domain ε) m} (hf : Integrable f μ)
    (L x y : ℝ) : Measurable (fun z : ℝ × ℝ => (delta μ L f x z.1 y (y-z.2)).re) :=
  Complex.continuous_re.measurable.comp
    (measurable_const.sub (measurable_profile hf L x y))

end Gsqg.GraphIncrement
