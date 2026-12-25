module

public import Gsqg.LateRadiusParts
public import Gsqg.LateSymbolLimit
public import Gsqg.SourceCouplingSlow

@[expose] public section

/-!
# Joint mass on the extended clock

The threshold in the continuity argument is available for the whole
clock, with both signs of the difference of joining times allowed.
At each frequency all bounds are taken at one time before suprema.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Gsqg.LateQuadraticMass
open EarlySpectral (Scale Fourier)
open LateRadiusLimit (Analytic raw raw_cont)
open Mixed (mixed)
open Weighted (Front both)
open VerticalJet (Jet domain)
open scoped GraphFront

set_option maxHeartbeats 990000
set_option maxRecDepth 16000
variable {I : Set ℝ} [CompactSpace I] {B : Front} {R e : ℝ}

section Norm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : ℝ → C(I,E)} {A : C(I,ℝ)} {a b : ℝ}

def size (A : C(I,ℝ)) (U : ℝ → C(I,E)) (k : ℝ) := ‖raw A k (U k)‖

theorem size_ae (A : C(I,ℝ)) (hU : Integrable U mixed) :
    AEStronglyMeasurable (size A U) mixed :=
  ((raw_cont A).comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hU.1)).norm

theorem size_eq (hA : ∀ t, 0 ≤ A t) (U : ℝ → C(I,E)) (k : ℝ) :
    size A U k = ⨆ t : I, (1+A t*|k|)*‖U k t‖ := by
  rw [size,ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t => ?_
  have := hA t
  change ‖(1+A t*|k|) • U k t‖ = _
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
def Cost (A : C(I,ℝ)) (U : ℝ → C(I,E)) (a : ℝ) :=
  (∫⁻ k, ENNReal.ofReal (size A U k) ∂mixed) ≤ ENNReal.ofReal a

theorem Cost.add (hU : Integrable U mixed) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Cost A U a) (hv : Cost A V b) : Cost A (U+V) (a+b) := by
  rw [Cost, ENNReal.ofReal_add ha hb]
  refine le_trans ?_ (add_le_add hu hv)
  rw [← lintegral_add_left' (size_ae A hU).aemeasurable.ennreal_ofReal]
  refine lintegral_mono fun k => ?_
  unfold size
  have he : raw A k ((U+V) k) = raw A k (U k) + raw A k (V k) :=
    ContinuousMap.ext fun t => smul_add (1+A t*|k|) (U k t) (V k t)
  rw [he,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

theorem Cost.integral (hU : Integrable U mixed) (hA : ∀ t, 0 ≤ A t)
    (ha : 0 ≤ a) (hu : Cost A U a) :
    (∫ k, ⨆ t : I, (1+A t*|k|)*‖U k t‖ ∂mixed) ≤ a := by
  simp_rw [← size_eq hA]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun k => (show 0 ≤ size A U k from norm_nonneg _)) (size_ae A hU)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal ha)
theorem Cost.of_major {G : ℝ → ℝ≥0∞} (hA : ∀ t, 0 ≤ A t)
    (hm : (∫⁻ k, G k ∂mixed) ≤ ENNReal.ofReal a)
    (hu : ∀ t, ∀ᵐ k ∂mixed, ENNReal.ofReal ((1+A t*|k|)*‖U k t‖) ≤ G k) :
    Cost A U a := by
  refine le_trans (lintegral_mono_ae ?_) hm
  rcases isEmpty_or_nonempty I with h|h
  · exact ae_of_all _ fun k => by simp [size,Subsingleton.elim (raw A k (U k)) 0]
  let d := TopologicalSpace.denseSeq I
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hu (d n)] with k hk
  by_cases htop : G k = ⊤
  · rw [htop]; exact le_top
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  apply (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr
  let X := {t | ‖raw A k (U k) t‖ ≤ (G k).toReal}
  have hc : IsClosed X := isClosed_le (raw A k (U k)).continuous.norm continuous_const
  have hs : range d ⊆ X := by
    refine range_subset_iff.mpr (fun i => ?_)
    change ‖(1+A (d i)*|k|) • U k (d i)‖ ≤ _
    have := hA (d i)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (hk i)
  exact fun t => closure_minimal hs hc (TopologicalSpace.denseRange_denseSeq I t)

theorem Cost.congr (hu : Cost A U a) (he : V =ᵐ[mixed] U) : Cost A V a := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hu
  filter_upwards [he] with k hk
  simp only [size,hk]

theorem Cost.plus {u v : LateRadiusLimit.Path I E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Cost A u a) (hv : Cost A v b) : Cost A (u+v) (a+b) :=
  (hu.add (L1.integrable_coeFn u) ha hb hv).congr (Lp.coeFn_add u v)

end Norm
open SourceMajorant (moment Profile)
open LateSpace (Params Space)
open SourceCouplingInputs (Envelope FieldPath Packet mainSize tailSize)
open SourceCouplingWindows (W lateTail)
open SourceCouplingPrice (radiusBound Rates)
open SourceQuadraticWindows (cap)
open LateSymbolLimit (clock)
open WaveTrace (Strip)

variable {p : Params} {Λ m f M Y V N : ℝ} {lam : ℝ → ℝ}

def Tracks (p : Params) (u : FieldPath B) (F : Fourier p.Q B.ε) :=
  ∀ t : p.I, ∀ᵐ k ∂mixed, ‖F k t‖ = ‖u (p.join t) k‖

def Under (p : Params) (lam : ℝ → ℝ) (A : C(p.I,ℝ)) :=
  ∀ t, 0 ≤ A t ∧ A t ≤ lam (p.join t)

theorem join_mem (p : Params) (t : p.I) : (p.join t : ℝ) ∈ Icc p.a 0 :=
  ⟨le_max_left ..,(p.join t).property.2⟩

theorem under (w : Strip p.T p.Q Λ f) (hs : w.start = p.a) :
    Under p w.κ (clock w).val := by
  intro t
  have hd : (clock w).val t = w.κ (p.join t) := congrArg w.κ (congrArg (max · (t:ℝ)) hs)
  exact ⟨w.data.frequency.le.trans ((clock w).property t),hd.le⟩

theorem under_const (w : Strip p.T p.Q Λ f) (hs : w.start = p.a) :
    Under p w.κ (ContinuousMap.const _ f) :=
  fun t => ⟨w.data.frequency.le,((clock w).property t).trans ((under w hs t).2)⟩
section Windows
variable {A : C(p.I,ℝ)} {u : FieldPath B} {F : Fourier p.Q B.ε}
    {D a b : ℝ} {α β : ℝ → ℝ}

def upper (a : ℝ) (g : Profile) (k : ℝ) := ENNReal.ofReal a * ((1 + ‖k‖ₑ) * g k)

theorem upper_bound {g : Profile} (ha : 0 ≤ a) (hg : moment mixed g ≤ ENNReal.ofReal m) :
    (∫⁻ k, upper a g k ∂mixed) ≤ ENNReal.ofReal (a*m) := by
  rw [ENNReal.ofReal_mul ha]
  unfold upper
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hg _

theorem upper_meas (a : ℝ) {g : Profile} (hg : Measurable g) :
    Measurable (upper a g) :=
  measurable_const.mul ((measurable_const.add measurable_id.eNorm).mul hg)

omit [CompactSpace I] in
theorem point (hA : Under p lam A) (hF : Tracks p u F)
    (h : Envelope p I lam α u m) (t : p.I)
    (ht : (p.join t : ℝ) ∈ I) (ha : α (p.join t) ≤ a) :
    ∀ᵐ k ∂mixed, ENNReal.ofReal ((1+A t*|k|)*‖F k t‖) ≤ upper a h.profile k := by
  have hρ := (p.radius _ (p.join t).property).1
  have hl := (hA t).1.trans (hA t).2
  filter_upwards [hF t,(h.scaled _ ht).bound] with k he hk
  have hh : ENNReal.ofReal (1 + lam (p.join t) * |k|) =
      1 + Wiener.horizontal (lam (p.join t)) k := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
    rfl
  have h₁ : 1 ≤ Wiener.analytic (p.ρ (p.join t)) k :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hρ (abs_nonneg _)))
  rw [he,mul_comm,ENNReal.ofReal_mul (norm_nonneg _)]
  have hs : h.profile k ≤ (1 + ‖k‖ₑ) * h.profile k :=
    le_mul_of_one_le_left bot_le (le_add_of_nonneg_right bot_le)
  refine le_trans ?_ (hk.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) hs))
  simp only [Pi.mul_apply]
  refine le_trans ?_ (le_mul_of_one_le_left bot_le h₁)
  rw [KernelSeries.density,← ofReal_norm,← hh]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hA t).2 (abs_nonneg _)))) _

theorem one (hA : Under p lam A) (hF : Tracks p u F)
    (h : Envelope p (Icc p.a 0) lam α u m) (ha : 0 ≤ a)
    (hα : ∀ s ∈ Icc p.a 0, α s ≤ a) :
    Cost A F (a*m) :=
  Cost.of_major (fun t => (hA t).1) (upper_bound ha h.bound)
    (fun t => point hA hF h t (join_mem p t) (hα _ (join_mem p t)))

theorem two (hA : Under p lam A) (hF : Tracks p u F)
    (h : Envelope p (Icc p.a (-p.T)) lam α u m)
    (g : Envelope p (Icc (-p.T) 0) lam β u m) (hj : -p.T ∈ Icc p.a 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : ∀ s ∈ Icc p.a (-p.T), α s ≤ a)
    (hβ : ∀ s ∈ Icc (-p.T) 0, β s ≤ b) (hm : 0 ≤ m) :
    Cost A F ((a+b)*m) := by
  refine Cost.of_major (G := upper a h.profile + upper b g.profile) (fun t => (hA t).1) ?_ ?_
  · rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    have hm₁ := upper_meas a (h.scaled _ (right_mem_Icc.mpr hj.1)).right
    simp only [Pi.add_apply]
    rw [lintegral_add_left hm₁]
    exact add_le_add (upper_bound ha h.bound) (upper_bound hb g.bound)
  intro t
  simp only [Pi.add_apply]
  rcases le_total (p.join t : ℝ) (-p.T) with hs | hs
  · have hj' := And.intro (join_mem p t).1 hs
    exact (point hA hF h t hj' (hα _ hj')).mono fun _ hk => hk.trans le_self_add
  have hj' := And.intro hs (join_mem p t).2
  exact (point hA hF g t hj' (hβ _ hj')).mono fun _ hk => hk.trans le_add_self

end Windows
section Packet
open WaveVarying (modes)
open StripWaveAssembly (mode)
open SourceCouplingInputs (Slice)
open SourceCouplingPrice (radius_pos)

variable {u : FieldPath B} {z : ℝ → Slice B} {Z : ℕ → ℤ → Jet (both B) 2}
    {A : C(p.I,ℝ)} {F : Fourier p.Q B.ε}
    (h : Packet p lam u z Z f M Y V N)
    (r : Rates p Λ (SourceCouplingInputs.size M Y V N) 0)

include h r in
theorem slow (hA : Under p lam A) (hF : Tracks p u F) :
    Cost A F (radiusBound p * max M 0) :=
  one hA hF h.slow₀ (radius_pos p).le (fun _ _ => r.initial)

include h r in
theorem main (hj : -p.T ∈ Icc p.a 0) (hA : Under p lam A) (hF : Tracks p (modes z) F) :
    Cost A F ((radiusBound p + 2*radiusBound p) * mainSize Y V) := by
  have hp := radius_pos p
  refine two hA hF h.main₀ h.main₁ hj hp.le (by positivity)
    (fun _ _ => r.omega.trans r.tiny_scale) ?_ (zero_le_one.trans (le_max_left _ _))
  intro s hs
  have he := r.upper s hs
  rwa [inv_pow] at he

include h r in
theorem tail (hj : -p.T ∈ Icc p.a 0) (hA : Under p lam A)
    (hF : Tracks p (mode p.L f Z) F) :
    Cost A F ((radiusBound p + 2*radiusBound p) * tailSize Y N) := by
  have hp := radius_pos p
  refine two hA hF h.tail₀ h.tail₁ hj hp.le (by positivity)
    (fun _ _ => ?_) ?_ (zero_le_one.trans (le_max_left _ _))
  · exact (mul_le_of_le_one_left p.w.omega.le
      (pow_le_one₀ (Real.exp_pos _).le (SourceQuadraticWindows.Valid.tiny_one p))).trans
      (r.omega.trans r.tiny_scale)
  intro s hs
  have he := r.upper s hs
  rw [inv_pow] at he
  exact (r.tail s hs).trans he

end Packet
section Correction
open SourceQuadraticWindows (input input_bound width scale width_pos majorant majorant_eq
  majorant_mass Valid Interval cap_large)
open LateContraction (ball)

theorem correction (A : C(p.I,ℝ)) (hA : Under p lam A) (z : Space B p)
    (h : ∀ s : Interval p, scale p (lam s) s ≤ cap Y p.L) :
    Cost A (LateSynthesis.U z) (cap Y p.L * ‖z‖) := by
  have hc : 0 ≤ cap Y p.L := (by norm_num : (0:ℝ) ≤ 4).trans (cap_large _ p.hL)
  refine Cost.of_major (fun t => (hA t).1) (upper_bound hc (majorant_mass z)) ?_
  intro t
  let s : Interval p := ⟨p.join t,join_mem p t⟩
  have ha := (hA t).1
  have hl : 0 ≤ lam s := ha.trans (hA t).2
  have hρ : 0 ≤ p.ρ s := (p.radius _ (p.join t).property).1
  filter_upwards [majorant_eq z] with k hk
  have hn : ‖LateSynthesis.U z k t‖ = ‖LateSpace.raw z k s‖ := by
    rw [← LateSynthesis.row_eq,LateSynthesis.row,LinearIsometryEquiv.norm_map]
    change ‖LateSpace.raw z k t‖ = ‖LateSpace.raw z k (max p.a (t:ℝ))‖
    rw [LateSpace.raw,LateSpace.raw,p.clamp_eq,p.clamp_max]
  have hb : ‖LateSynthesis.U z k t‖ ≤ width p s * input z k := by
    rw [hn]
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
      (mul_nonneg hρ (abs_nonneg k)))).trans (input_bound z k s)
  have h₁ : 1 + A t * |k| ≤ (1+lam s)*(1+|k|) := by
    have ht : A t ≤ lam s := (hA t).2
    nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg k),abs_nonneg k]
  have hi := SourceQuadraticWindows.input_nonneg z k
  have hw : (1:ℝ≥0∞) + ENNReal.ofReal |k| = ENNReal.ofReal (1 + |k|) := by
    rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one]
  rw [upper,hk,← ofReal_norm,Real.norm_eq_abs,
    hw,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+|k|),← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul h₁ hb (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = scale p (lam s) s * ((1+|k|)*input z k) := by unfold scale; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h s) (by positivity)

end Correction
section Fundamental

theorem pair_mass (g : C(Scale R,Jet (both B) 1)) (hf : 0 ≤ f) :
    Cost (ContinuousMap.const _ f) (EarlyModes.pair g) ((1+f)*(2*‖g‖)) := by
  have hs (k : ℝ) : size (ContinuousMap.const _ f) (EarlyModes.pair g) k =
      (1+f)*‖EarlyModes.pair g k‖ := by
    have h : raw (ContinuousMap.const _ f) k (EarlyModes.pair g k) =
        (1+f*|k|) • EarlyModes.pair g k := rfl
    rw [size,h,norm_smul,Real.norm_of_nonneg (by positivity)]
    by_cases h₁ : k = 1
    · simp [h₁]
    by_cases h₂ : k = -1
    · simp [h₂]
    simp [EarlyModes.off g k h₁ h₂]
  rw [Cost,← LateRadiusParts.pair_integral g,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal
      ((EarlyModes.integrable g).norm.const_mul _) (ae_of_all _ fun _ => by positivity)]
  exact lintegral_mono fun k => (congrArg ENNReal.ofReal (hs k)).le

theorem factor_main (hY : 0 ≤ Y) (hV : 0 ≤ V) :
    2*(1+Y)*V ≤ mainSize Y V := by
  have h : 2*(1+Y) ≤ WaveVarying.loss Y :=
    (by linarith : 2*(1+Y) ≤ 4*(2+Y)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ Y/16)))
  exact (mul_le_mul h (le_add_of_nonneg_left zero_le_one) hV
    ((by positivity : 0 ≤ 2*(1+Y)).trans h)).trans (le_max_right _ _)

theorem first (g : C(Scale p.Q,Jet (both B) 1)) (hf : 0 ≤ f) (hu : f ≤ Y)
    (hV : 0 ≤ V) (hg : ‖g‖ ≤ radiusBound p*V) :
    Cost (ContinuousMap.const _ f) (EarlyModes.pair g) (radiusBound p * mainSize Y V) := by
  have hp := SourceCouplingPrice.radius_pos p
  refine le_trans (pair_mass g hf) (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (1+Y)*(2*(radiusBound p*V)) := mul_le_mul (by linarith)
        (by gcongr) (by positivity) (by linarith)
    _ = radiusBound p * (2*(1+Y)*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (factor_main (hf.trans hu) hV) hp.le

end Fundamental
open StripTimes (nextScale q)
open LateContraction (ball)
open SourceQuadraticWindows (Physical Budget)
open SourceCouplingSlow (loss)

def Prices (lo Y V N Λ c₀ : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
  ∀ {p : Params}, p.L = nextScale l → ∀ {f lam shear},
    Physical p c₀ f Λ n₆ n₇ lam shear →
    Rates p Λ (SourceCouplingInputs.size (loss lo) Y V N) 0 ∧
    Budget Y p.L 8 (2 * ball p.Q)

theorem prices {c₀ : ℝ} (hc : 0 < c₀) (lo Y V N Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Prices lo Y V N Λ c₀ n₆ n₇ l := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually (SourceCouplingPrice.rates hc n₆ n₇ Λ
    (SourceCouplingInputs.size (loss lo) Y V N) 0),
    SourceQuadraticWindows.budget Y (by norm_num : (0:ℝ) ≤ 8)] with l hr hb
  intro p hp f lam shear h
  refine ⟨hr hp h,?_⟩
  have hq : p.Q = q l := by rw [h.scale,hp]; rfl
  have h₀ : 0 < ball (q l) := Real.rpow_pos_of_pos (StripTimes.q_pos l) _
  rw [hp,hq]
  exact hb (by positivity) le_rfl
end Gsqg.LateQuadraticMass
