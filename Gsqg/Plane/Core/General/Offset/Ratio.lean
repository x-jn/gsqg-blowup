module

public import Gsqg.Plane.Core.Plan

/-!
# The two propagators of the wave offset

The pointwise comparison between successive stretches does not control
the forward propagator. We use the global ratio for the relative
stretch of the zero-residual prediction, including pairs of times
straddling the clock join.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.General.Offset

open Set Filter MovingFrame
open StripTimes (nextScale q)
open TimeChange (speed)
open EarlyStretch (update)
open StripSpace (Parameters)

variable {α τ c₀ β cA CA lo hi c C l T P Q f : ℝ}

/-- Uniform estimates needed to apply the relative comparison. -/
structure Scale (α τ c₀ β cA CA lo hi c C l : ℝ) : Prop where
  sizes : StretchClock.Sizes (nextScale l) (q l) C β
  constants : ∃ K κ : ℝ, EarlyStretch.Uniform cA CA K κ lo hi ∧
    EarlyStretch.Threshold cA CA K κ lo hi c₀ (nextScale l)
  lo_pos : 0 < lo
  clocks : ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) {M : ℝ → Mat} (F : Frame T M) (b : ℝ → ℝ),
    TimeChange.Data T P c C τ l (nextScale l) (q l) F b →
    0 ≤ T - τ*l^40/P →
    ∃ z, StretchClock.Ready z T (FirstScale.duration c₀ f (nextScale l)) (q l*P)
      (speed α (q l*P) T F.g)

/-- No reduction of the common stretching constants is needed. -/
theorem eventually_scale (hα : 0 < α) (hα' : α < 1) (hτ : 0 < τ)
    (hc₀ : 0 < c₀) (hβ : 0 ≤ β) (hcA : 0 < cA) (hCA : 0 < CA)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ l : ℝ in atTop, Scale α τ c₀ β cA CA lo hi c C l := by
  have hhi := hlo.trans_le hlh
  have hw : 0 < Stretch.window hi := by unfold Stretch.window; positivity
  obtain ⟨K,κ,hu⟩ := Stretch.choose_constants hcA hCA hw
    (show 0 < max 1 (1/lo) by positivity) (Real.exp_pos (-1))
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hq := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp StripTimes.tendsto_q
  filter_upwards [StretchClock.sizes_eventually C hβ,
    ht.eventually (EarlyStretch.large_scales (f₀ := lo) (f₁ := hi) hu hc₀),
    hq.eventually (gt_mem_nhds hlo),TimeChange.st_t hα hα' hc hC hlo hlh hτ hc₀]
    with l hs hth hsmall he
  refine ⟨hs,⟨K,κ,hu,hth⟩,hlo,?_⟩
  intro f hf T P M F b data ha
  obtain ⟨z,hz,_,_,_,_,_,hl⟩ := (he f hf T P F b data).joining
  have hH := mul_pos (StripTimes.q_pos l) (zero_lt_one.trans_le data.scale)
  have hL : 0 < nextScale l := lt_of_lt_of_le (by norm_num) hs.large
  have hS : 0 ≤ FirstScale.duration c₀ f (nextScale l) :=
    le_trans (by positivity) (FirstScale.duration_bounds hL hc₀ hlo hf.1 hf.2).1
  have hQ := le_trans (show q l ^ (-(1/2):ℝ) < lo from hsmall).le hf.1
  exact ⟨z,StretchClock.ready F hl (ha.trans hz.1.le) hS hH hα hα' (hlo.trans_le hf.1) hQ⟩

variable {M N U : ℝ → Mat}

/-- The scalar fundamental solutions are g ĝ and g / ĝ. The bounds have
opposite time orientations because the boundary conditions are split. -/
structure Control (Q : ℝ) (F : Frame T M) (G : Frame T N) : Prop where
  large : 16 ≤ Q
  time : T ≤ Q
  old : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ Q^4
  new : ∀ t ∈ Icc 0 T, ‖N t‖ ≤ Q^4
  forward : ∀ v w, 0 ≤ v → v ≤ w → w ≤ T →
    F.g w / G.g w ≤ 2 * (F.g v / G.g v)
  backward : ∀ v w, 0 ≤ v → v ≤ w → w ≤ T →
    F.g v * G.g v ≤ 4 * (F.g w * G.g w)

private theorem ratio_two {F : Frame T M} {s : ℝ → ℝ} {r : ℝ}
    (h : LaterStretch.Member c C τ l P r F s) (hr : r ≤ 2) :
    ∀ v w, 0 ≤ v → v ≤ w → w ≤ T → F.g v ≤ 2 * F.g w :=
  fun v w hv hvw hw => (h.ratio v w hv hvw hw).trans
    (mul_le_mul_of_nonneg_right hr (F.positive w ⟨hv.trans hvw,hw⟩).le)

set_option maxHeartbeats 600000 in
private theorem forward_of_relative (F : Frame T M) {ν : ℝ → ℝ} {U R : ℝ → Mat}
    (G : Frame T (update F ν U R))
    {v w L : ℝ} (hL : 16 ≤ L) (hv : v ∈ Icc 0 T) (hw : w ∈ Icc 0 T)
    (hr : EarlyStretch.relLength F G v ≤
      (1+(L⁻¹)^10)*EarlyStretch.relLength F G w) :
    F.g w / G.g w ≤ 2 * (F.g v / G.g v) := by
  have hrel (t) (ht : t ∈ Icc 0 T) :
      EarlyStretch.relLength F G t = G.g t / F.g t :=
    (eq_div_iff (F.positive _ ht).ne').mpr
      ((mul_comm _ _).trans (Stretch.relative_length F G ht).symm)
  rw [hrel v hv,hrel w hw] at hr
  have hp := pow_le_one₀ (inv_nonneg.mpr (by linarith : 0 ≤ L))
    (inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)) (n := 10)
  have h := hr.trans (mul_le_mul_of_nonneg_right (show 1+(L⁻¹)^10 ≤ 2 by linarith)
    (div_pos (G.positive _ hw) (F.positive _ hw)).le)
  rw [← mul_div_assoc,div_le_div_iff₀ (F.positive _ hv) (F.positive _ hw)] at h
  rw [← mul_div_assoc,div_le_div_iff₀ (G.positive _ hw) (G.positive _ hv)]
  linarith only [h]

variable {p : Plan} {a : Parameters} {n : ℕ} {F : Frame p.T M} {s : ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- The frame used here is the zero-residual prediction. It need not be
the updated physical frame, which is not available until recovery. -/
theorem control (hr : p.Ready a)
    (hs : Scale a.α p.τ p.c₀ p.β p.cA p.CA p.lo p.hi p.c p.C (Scales.L p.b n))
    (hf : f ∈ Icc p.lo p.hi)
    (old : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F s)
    (d : Matrix.Strip p.T (Scales.Q p.b (n+1)) (Scales.L p.b (n+1))
      (FirstScale.duration p.c₀ f (Scales.L p.b (n+1))) p.β p.cA p.CA f p.τ
      (speed a.α (Scales.H p.b (n+1)) p.T F.g) U) :
    ∃ G : Frame p.T (update F (speed a.α (Scales.H p.b (n+1)) p.T F.g) U 0),
      Control (Scales.Q p.b (n+1)) F G := by
  have h := hr.valid n
  have hL := Scales.L_pos hr.widths.base (n+1)
  have dz := d.zero hL.le (Scales.H p.b (n+1))
  obtain ⟨⟨G⟩,hG⟩ := (hr.transition n).next hr.large.le hr.widths.log hr.τpos.le
    hr.window hf old U 0 dz
  have new := (hG G).1
  have h₁ := ratio_two old (hr.p_bound n)
  have h₂ := ratio_two new (hr.p_bound (n+1))
  have data := old.data h.scale h.height h.limit h.window
    ((hr.p_bound n).trans ((by norm_num : (2:ℝ) ≤ 4).trans (hr.scale_large n)))
  obtain ⟨z,hz⟩ := hs.clocks f hf _ _ F s data h.start
  have he := hz.early dz.toStrip hs.sizes data h.alpha h.upper h₁ old.size
  obtain ⟨K,κ,hu,ht⟩ := hs.constants
  have hc₀ : p.c₀ ≤ 1 := h.hc₀'.trans (by linarith [h.hc₁'])
  have hm := StretchClock.assemble hz dz.toStrip hs.sizes data h.alpha h.upper h₁
    old.size hu ht hc₀ hs.lo_pos hf rfl G
  have hC : p.C ≤ Scales.Q p.b (n+1) := hs.sizes.old.trans hs.sizes.scale
  have hq := Scales.Q_pos p.b (n+1)
  have hbig : p.C * Scales.H p.b (n+1) ≤ Scales.Q p.b (n+1)^4 := by
    rw [show 4 = Nat.succ 3 by rfl, pow_succ']
    exact mul_le_mul hC h.height (Scales.H_pos _ _).le hq.le
  refine ⟨G,hs.sizes.large.trans hs.sizes.scale,
    h.limit.trans (hs.sizes.ge (by norm_num)),?_,fun t ht => (new.size t ht).trans hbig,?_,?_⟩
  · exact fun t ht => (old.size t ht).trans ((mul_le_mul_of_nonneg_left
      (Scales.H_le_succ _ _) (zero_le_one.trans hr.Cle)).trans hbig)
  · intro v w hv hvw hw
    exact forward_of_relative F G hs.sizes.large ⟨hv,hvw.trans hw⟩ ⟨hv.trans hvw,hw⟩
      (EarlyStretch.global_ratio F G he hz.inv hm hs.sizes.large hs.sizes.scale hv hvw hw)
  · intro v w hv hvw hw
    exact (mul_le_mul (h₁ _ _ hv hvw hw) (h₂ _ _ hv hvw hw)
      (G.positive _ ⟨hv,hvw.trans hw⟩).le
      (mul_nonneg (by norm_num) (F.positive _ ⟨hv.trans hvw,hw⟩).le)).trans_eq (by ring)

end Gsqg.Plane.Core.General.Offset
