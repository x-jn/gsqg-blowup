module

public import Gsqg.ComparisonLate
public import Gsqg.StripWave
public import Gsqg.TruncatedDrift
public import Gsqg.WavePhase

@[expose] public section

/-!
# The unbounded strip in Lemma 5.11 and (S2)

Identify the exact horizontal component of the background shear with
the drift from §3. Absolute integrability for merely measurable profiles
justifies the subtraction in the vertical estimate. On the infinite
horizontal axis the vertical supremum is only required to be lower
semicontinuous. This retains the full domain used in the proof of S2.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped ContDiff Topology
namespace Gsqg.StripVelocityCore

open MatrixContinuity (Plane rotatedGradient turn)
open LevelVelocity (Kd Gd slice)
open LevelGraph (bands tail)
open KernelProfile (Signed)
open ModeLeibniz (profile)

variable {α d Cρ B e : ℝ} {ρ p : ℝ → ℝ}

def background (p : ℝ → ℝ) (z : Plane) : ℝ := tail p z.2

theorem profile_integrable (h : Signed e p) : Integrable p :=
  h.regular.continuous.integrable_of_hasCompactSupport (TruncatedDrift.profile_compact h)

theorem background_C1 (h : Signed e p) : ContDiff ℝ 1 (background p) := by
  have hi := profile_integrable h
  have hc := h.regular.continuous
  have hd : deriv (tail p) = fun y => -p y :=
    funext fun y => (LevelGraph.tail_deriv hi hc y).deriv
  have ht : ContDiff ℝ 1 (tail p) := by
    rw [contDiff_one_iff_deriv,hd]
    exact ⟨fun y => (LevelGraph.tail_deriv hi hc y).differentiableAt,hc.neg⟩
  exact ht.comp contDiff_snd

theorem background_gradient (h : Signed e p) (z : Plane) :
    rotatedGradient (background p) z = (p z.2,0) := by
  have hf : HasFDerivAt (background p)
      ((-p z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (LevelGraph.tail_deriv (profile_integrable h) h.regular.continuous z.2).comp_hasFDerivAt z
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change (-(fderiv ℝ (background p) z (0,1)),fderiv ℝ (background p) z (1,0)) = _
  rw [hf.fderiv]
  simp

/-- In particular the sign is positive in front of U_d, since b' = -p. -/
theorem shear (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (h : Signed e p) (z : Plane) :
    Kd ρ α d (background p) z = (TruncatedDrift.Ud ρ α e d p z.2,0) := by
  have hG := LevelVelocity.Gd_integrable hρ hα ha hd
  have hK := LevelVelocity.Kd_integrable hρ ha hd
  have hk : HasCompactSupport (Gd ρ α d) := LevelVelocity.compact hρ.support hd
  have hf := background_C1 h
  have hg : ∀ q : Plane, q ≠ 0 → DifferentiableAt ℝ (Gd ρ α d) q := by
    intro q hq
    exact ((MatrixContinuity.potential_smooth (hρ.smooth.of_le (by simp))).contDiffAt
      (isOpen_compl_singleton.mem_nhds hq)).differentiableAt (by norm_num)
  rw [LevelVelocity.Kd_eq,← LevelVelocity.transfer hG hk hg hK hf z]
  have hI := LevelVelocity.smul_right (g := rotatedGradient (background p)) hG hk
    (turn.continuous.comp (hf.continuous_fderiv one_ne_zero)) z
  apply Prod.ext
  · refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hI).symm.trans ?_
    have hi : Integrable (fun v : Plane => Gd ρ α d v * p (z.2-v.2)) :=
      LevelVelocity.smul_right hG hk (h.regular.continuous.comp continuous_snd) z
    simp only [background_gradient h,Prod.snd_sub]
    change (∫ v : Plane, Gd ρ α d v * p (z.2-v.2)) = TruncatedDrift.Ud ρ α e d p z.2
    rw [TruncatedDrift.Ud,Measure.volume_eq_prod,integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [← integral_sub_left_eq_self _ volume z.2,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
        rw [h.supported u hu,zero_mul])]
    simp only [sub_sub_cancel,LevelVelocity.Gd_eq]
    exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)
  · refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hI).symm.trans ?_
    simp [background_gradient h]

theorem background_support (h : Signed e p) (z : Plane) (hz : 5/4 < |z.2|) :
    background p z = 0 := by
  have hband (y : ℝ) (hy : y ∈ profile e) : -(5/4) < y ∧ y < 5/4 := by
    rcases hy with hy | hy <;> constructor <;> linarith [hy.1,hy.2,h.small.2]
  rw [background,tail]
  rcases lt_abs.mp hz with hh | hh
  · exact setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
      h.supported y fun hm => not_lt.mpr ((hband y hm).2.le.trans hh.le) hy
  · have hzero : (∫ y, p y) = 0 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero h.supported).symm.trans h.zero_mean
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,hzero]
    exact fun y hy => h.supported y fun hm => hy (show z.2 < y by linarith [(hband y hm).1])

/-- Even without horizontal integrability or continuity of W, the
kernel paired against it is absolutely integrable at every centre. -/
theorem measurable_pairing {g : Plane → Plane} (hg : Integrable g) {W : Field}
    (hw : AEStronglyMeasurable W volume) (hb : ∀ z, |W z| ≤ 1) (x : Plane) :
    Integrable (fun z => W (x-z) • g z) := by
  have h := hw.comp_quasiMeasurePreserving
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  exact hg.norm.mono' (h.smul hg.aestronglyMeasurable) (ae_of_all _ fun z => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _))

/-- Uniform bounds for arbitrary measurable W in Lemma 5.11(i),
also valid outside the central band. B is any uniform error bound. -/
theorem measurable_velocity (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d e B : ℝ} {p : ℝ → ℝ} {W : Field},
      0 < d → Signed e p → AEStronglyMeasurable W volume →
      (∀ z, W z ∈ Icc (0:ℝ) 1) → (∀ z : Plane, 115/100 ≤ |z.2| → W z = 0) →
      (∀ z, |W z - background p z| ≤ B) →
      ∀ z, ‖Kd ρ α d W z‖ ≤ D ∧ |(Kd ρ α d W z).2| ≤ D*B := by
  obtain ⟨D,hD,hK⟩ := EarlyVelocity.strip_gsqg hα ha (by norm_num : (0:ℝ) < 5/4)
    (HeatKernel.coefficient α) (hρ.smooth.of_le (by simp)) (fun t ht => hρ.support t ht.le)
  refine ⟨D,hD,?_⟩
  intro d e B p W hd hp hw hb hs herr z
  have hu (y) : |W y| ≤ 1 := (abs_of_nonneg (hb y).1).trans_le (hb y).2
  have hS (y : Plane) (hy : 5/4 < |y.2|) : W y = 0 := hs y (by linarith)
  have hk := hK d⁻¹ (inv_pos.mpr hd).le
  refine ⟨(hk W 1 zero_le_one hu hS z).trans_eq (mul_one D),?_⟩
  have h := hk (W - background p) B ((abs_nonneg _).trans (herr z)) herr
    (fun y hy => by rw [Pi.sub_apply,hS y hy,background_support hp y hy,sub_self]) z
  have he : Kd ρ α d (W - background p) z =
      Kd ρ α d W z - Kd ρ α d (background p) z := by
    have hi := LevelVelocity.Kd_integrable hρ ha hd
    have hc : HasCompactSupport (Gd ρ α d) := LevelVelocity.compact hρ.support hd
    have hv : HasCompactSupport (rotatedGradient (Gd ρ α d)) :=
      (hc.fderiv ℝ).comp_left (g := turn) (map_zero _)
    simp_rw [LevelVelocity.Kd_eq,Kernel.convolve,Pi.sub_apply,sub_smul]
    exact integral_sub (measurable_pairing hi hw hu z)
      (LevelVelocity.smul_left hi hv (background_C1 hp).continuous z)
  change ‖Kd ρ α d (W - background p) z‖ ≤ _ at h
  rw [he,shear hρ hα ha hd hp] at h
  simpa only [Prod.snd_sub,sub_zero,Real.norm_eq_abs] using (norm_snd_le _).trans h


section Supremum
open ComparisonResidual (Vertical Profile splice)
variable {a T A : ℝ} {V : Velocity} {u ν : ℝ → ℝ}

def central := {z : Plane | |z.2| ≤ 1/2}

def rate (V : Velocity) (t : ℝ) := ⨆ z : central, |(V t z).2|

theorem rate_le {t b : ℝ} (h : ∀ z : Plane, |z.2| ≤ 1/2 → |(V t z).2| ≤ b) :
    rate V t ≤ b := by
  have : Nonempty central := ⟨⟨(0,0),by change |(0:ℝ)| ≤ 1/2; norm_num⟩⟩
  exact ciSup_le fun z => h z z.property

/-- Unbounded X rules out the compact maximum argument. A bounded
pointwise supremum of continuous functions is lower semicontinuous. -/
theorem rate_lsc (hv : Continuous (fun q : Icc a T × Plane => V q.1 q.2))
    (hu : ∀ t ∈ Icc a T, ∀ z : Plane, |z.2| ≤ 1/2 → |(V t z).2| ≤ u t) :
    LowerSemicontinuous (fun t : Icc a T => rate V t) := by
  refine lowerSemicontinuous_ciSup
    (f := fun (z : central) (t : Icc a T) => |(V t z).2|) ?_ ?_
  · exact fun t => ⟨u t,forall_mem_range.mpr (fun z => hu t t.property z z.property)⟩
  · exact fun z =>
      (hv.comp (continuous_id.prodMk (continuous_const (y := z.val)))).snd.abs.lowerSemicontinuous

theorem rate_integral (ha : a ≤ T) (hv : Continuous (fun q : Icc a T × Plane => V q.1 q.2))
    (hi : IntervalIntegrable u volume a T) (hc : (∫ t in a..T, u t) ≤ A)
    (hu : ∀ t ∈ Icc a T, ∀ z : Plane, |z.2| ≤ 1/2 → |(V t z).2| ≤ u t) :
    IntervalIntegrable (rate V) volume a T ∧ (∫ t in a..T, rate V t) ≤ A := by
  have hm : AEStronglyMeasurable (rate V) (volume.restrict (Icc a T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (rate_lsc hv hu).measurable).aestronglyMeasurable
  have H : IntervalIntegrable (rate V) volume a T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha] at hi ⊢
    refine Integrable.mono' hi hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have H : BddAbove (range fun z : central => |(V t z).2|) :=
      ⟨u t,forall_mem_range.mpr (fun z => hu t ht z z.property)⟩
    let z₀ : central := ⟨(0,0),by change |(0:ℝ)| ≤ 1/2; norm_num⟩
    have hn : 0 ≤ rate V t := (abs_nonneg _).trans (le_ciSup H z₀)
    rw [Real.norm_of_nonneg hn]
    exact rate_le (hu t ht)
  exact ⟨H,(intervalIntegral.integral_mono_on ha H hi (fun t ht => rate_le (hu t ht))).trans hc⟩

def physical (k : Plane → Plane) (ν : ℝ → ℝ) (W : Path) : Velocity :=
  fun t z => ν t • Kernel.convolve k (W t) z

set_option maxHeartbeats 700000 in
theorem budget {τ B : ℝ} {k : Plane → Plane} {U W : Path} {u₁ : ℝ → ℝ}
    (ha : 0 ≤ τ) (ht : τ ≤ T) (he : U τ = W τ)
    (hv : Continuous (fun q : Icc 0 T × Plane => physical k ν (splice τ U W) q.1 q.2))
    (h₀ : Vertical 0 τ k ν U u A) (h₁ : Vertical τ T k ν W u₁ B) :
    IntervalIntegrable (rate (physical k ν (splice τ U W))) volume 0 T ∧
      (∫ t in (0:ℝ)..T, rate (physical k ν (splice τ U W)) t) ≤ A + B := by
  have H {r s : ℝ} (h : Icc r s ⊆ Icc 0 T) :
      Continuous (fun q : Icc r s × Plane => physical k ν (splice τ U W) q.1 q.2) :=
    by
      let ext : Icc r s × Plane → Icc 0 T × Plane := fun q => (Set.inclusion h q.1,q.2)
      have hce : Continuous ext :=
        ((continuous_inclusion h).comp continuous_fst).prodMk continuous_snd
      exact hv.comp hce
  have hE := rate_integral (V := physical k ν (splice τ U W)) ha (H (Icc_subset_Icc le_rfl ht)) h₀.integrable h₀.cost
    (fun t h z hz => by
      change |(ν t • Kernel.convolve k (splice τ U W t) z).2| ≤ _
      rw [ComparisonResidual.before U W h.2]
      exact h₀.bound t h z hz)
  have hL := rate_integral (V := physical k ν (splice τ U W)) ht (H (Icc_subset_Icc ha le_rfl)) h₁.integrable h₁.cost
    (fun t h z hz => by
      change |(ν t • Kernel.convolve k (splice τ U W t) z).2| ≤ _
      rw [ComparisonResidual.after he h.1]
      exact h₁.bound t h z hz)
  refine ⟨hE.1.trans hL.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hE.1 hL.1]
  exact add_le_add hE.2 hL.2

end Supremum

section Waves

open StripTimes (epsilon nextScale q)
open TimeChange (clock)
open ComparisonLate (Windows)
open WaveResolvent (Space)
open WavePhase (first)
open scoped GraphFront

variable {P : Weighted.Front} {l f S τ T : ℝ} {ν : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}

theorem first_size {v : Space P 0} (hv : ‖v‖ = 1) (x y : ℝ) (hy : y ∈ bands P.ε) :
    |first P v x y| ≤ 2 := by
  rw [← LevelVelocity.both_eq] at hy
  have h : ‖GraphEnergy.toFun P 0 v y‖ ≤ 1 := by
    rw [GraphEnergy.toFun,Compactness.rep_of_mem _ hy]
    exact (VerticalJet.norm_coordCLM_le _ _ 0 ⟨y,hy⟩ v).trans_eq hv
  rw [first,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_of_le_one_right (by norm_num)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]
  exact h

/-- The physical s-windows use the very same normalized leading mode
as the two-mode expansion in Proposition 4.6. No bound on its higher
derivatives enters the vertical estimate. -/
theorem windows {v : Space P 0} (hv : ‖v‖ = 1)
    (hi : ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (clock T ν τ) (-S) →
      ∀ x, ∀ y ∈ bands P.ε, |Z ((t,x),y)| ≤ epsilon l ^ 2)
    (hj : ∀ t ∈ Icc τ T, clock T ν t ∈ Icc (-S) 0 →
      ∀ x, ∀ y ∈ bands P.ε, let r := StripWave.amplitude (nextScale l) f (clock T ν t)
        |Z ((t,x),y) - r * first P v x y| ≤ (nextScale l ^ 75)⁻¹ * r + epsilon l ^ 2) :
    Windows l f S τ T 2 P.ε ν Z (first P v) := by
  refine ⟨first_size hv,hi,?_⟩
  simp only [StripWave.amplitude_eq,inv_pow] at hj ⊢
  exact hj

end Waves

section Joined
open ComparisonResidual (splice slab joined Profile)
open EarlyKernel (Domain)
open EarlyTransport (read read_at)
open LevelGraph (W)
open StripTimes (q nextScale)

variable {τ T lo γ A : ℝ} {ν : ℝ → ℝ}

theorem splice_cont {U F : Path} {k : Plane → Plane}
    (ha : 0 ≤ τ) (ht : τ ≤ T) (he : U τ = F τ) (hi : Integrable k)
    (h₀ : ContinuousOn U.uncurry (slab (Icc 0 τ))) (h₁ : ContinuousOn F.uncurry (slab (Icc τ T)))
    (hU : ∀ t ∈ Icc 0 τ, ∀ z, U t z ∈ Icc (0:ℝ) 1)
    (hF : ∀ t ∈ Icc τ T, ∀ z, F t z ∈ Icc (0:ℝ) 1)
    (hv : ContinuousOn ν (Icc 0 T)) :
    Continuous (fun q : Icc 0 T × Plane => physical k ν (splice τ U F) q.1 q.2) := by
  have hc : ContinuousOn (splice τ U F).uncurry (slab (Icc 0 T)) := by
    rw [← Icc_union_Icc_eq_Icc ha ht,slab,union_prod]
    exact (h₀.congr (fun q hq => congrFun (ComparisonResidual.before U F hq.1.2) q.2)
      ).union_of_isClosed
        (h₁.congr (fun q hq => congrFun (ComparisonResidual.after he hq.1.1) q.2))
        (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  have h : Continuous (fun q : Icc 0 T × Plane => splice τ U F q.1 q.2) :=
    hc.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd) (fun q => ⟨q.1.property,trivial⟩)
  have hb (t : Icc 0 T) (z) : splice τ U F t z ∈ Icc (0:ℝ) 1 := by
    rcases le_total (t:ℝ) τ with h|h
    · rw [ComparisonResidual.before U F h]
      exact hU t ⟨t.property.1,h⟩ z
    rw [ComparisonResidual.after he h]
    exact hF t ⟨h,t.property.2⟩ z
  exact ((continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_fst).smul
    (ComparisonField.smooth_cont (W := fun t : Icc 0 T => splice τ U F t) hi h hb)

/-- (S2) with X ranging over the entire line, as in the displayed
integral in its proof. The threshold is independent of the joining
time, graph, cutoff length, frame and choice of the early solution. -/
theorem st_S2 (P : Weighted.Front) (hα : 0 < α) (h1 : α < 1)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hlo : 0 < lo) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {τ T C C' c d f S Q : ℝ} {m : ℕ} {g b bstar ν χ r lam : ℝ → ℝ}
      {η : Point → ℝ} {V F : Domain τ → Point} {bg w : Domain τ → ℝ}
      {Z : LevelGraph.Point → ℝ} {Z₁ : ℝ → ℝ → ℝ},
      0 < τ → 1 ≤ m → 0 < d → lo ≤ f → EarlyFinal.Frame l C τ ν χ r lam →
      EarlyFinal.Solution m l c (VelocityPhysical.cutoff α ρ d) ν χ r η V F bg
        (slice (W (Weighted.p P) lam Z) τ) w →
      TimeChange.Late τ T α C' l (q l) S f g b bstar ν → ContinuousOn ν (Icc τ T) →
      LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z →
      ContDiffOn ℝ 1 (W (Weighted.p P) lam Z) (LevelGraph.cylinder (Icc τ T)) →
      Profile (Icc τ T) Q (slice (W (Weighted.p P) lam Z)) →
      ComparisonLate.Windows l f S τ T A P.ε ν Z Z₁ →
      let Vself := physical (VelocityPhysical.cutoff α ρ d) ν (joined w (W (Weighted.p P) lam Z))
      IntervalIntegrable (rate Vself) volume 0 T ∧
        (∫ t in (0:ℝ)..T, rate Vself t) ≤ (nextScale l)⁻¹ ^ 37 ∧
        (nextScale l)⁻¹ ^ 37 ≤ γ/8 := by
  filter_upwards [ComparisonLate.both P hα h1 hρ hlo hA hγ] with l h
  intro τ T C C' c d f S Q m g b bstar ν χ r lam η V F bg w Z Z₁
    hτ hm hd hf hframe hearly hc hv ha hw hp hz Vself
  obtain ⟨u₀,u₁,B₀,B₁,h₀,h₁,hb,hg⟩ := h hd hf hframe hearly hc hv ha hw hp hz
  have hT := hc.rescale.start
  have hν : ContinuousOn ν (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc hτ.le hT]
    exact hframe.nu.union_of_isClosed hv isClosed_Icc isClosed_Icc
  have hi : Integrable (VelocityPhysical.cutoff α ρ d) := Kernel.velocity_integrable α _
    hα h1 (hρ.smooth.of_le (by simp)) (fun _ hr => hρ.support _ hr.le) (inv_pos.mpr hd)
  have he : read w τ = slice (W (Weighted.p P) lam Z) τ := by
    let t : Icc 0 τ := ⟨τ,right_mem_Icc.mpr hτ.le⟩
    exact (funext (read_at w t)).trans (funext (hearly.final t rfl))
  have hs : ContinuousOn (slice (W (Weighted.p P) lam Z)).uncurry (slab (Icc τ T)) :=
    hw.continuousOn.comp ComparisonResidual.reorder.continuous.continuousOn
      (fun _ h => ⟨⟨h.1,trivial⟩,trivial⟩)
  have hu (t : ℝ) (ht : t ∈ Icc 0 τ) (z) : read w t z ∈ Icc (0:ℝ) 1 := by
    let u : Icc 0 τ := ⟨t,ht⟩
    rw [show read w t z = w (u,z) from read_at w u z]
    exact (hearly.profile u z).1
  have hv' := splice_cont hτ.le hT he hi (hearly.smooth hτ hm).continuousOn hs hu hp.range hν
  have hr := budget hτ.le hT he hv' h₀ h₁
  exact ⟨hr.1,hr.2.trans hb,hg⟩

end Joined


section Drift
open TruncatedDrift (U Ud g₀ U_fold)
open ModeLeibniz (plus)

def beta (α e : ℝ) (p : ℝ → ℝ) :=
  2 * (1-α) * g₀ α * ∫ u in plus e, p u * u ^ (-α)

theorem beta_pos (hα : 0 < α) (ha : α < 1) (hp : Signed e p) :
    0 < beta α e p := by
  let c := (11/10:ℝ) ^ (-α)
  have hc : 0 < c := by unfold c; positivity
  have hn (u : ℝ) (hu : u ∈ plus e) : 0 < u := by linarith [hp.small.2,hu.1]
  have hcont : ContinuousOn (fun u => p u * u ^ (-α)) (plus e) :=
    hp.regular.continuous.continuousOn.mul
      (continuousOn_id.rpow_const fun u hu => Or.inl (hn u hu).ne')
  have hle : c ≤ ∫ u in plus e, p u * u ^ (-α) := by
    calc
      c = ∫ u in plus e, p u * c := by rw [integral_mul_const,hp.mass,one_mul]
      _ ≤ _ := by
        refine setIntegral_mono_on (hp.regular.continuous.integrableOn_Icc.mul_const c)
          (hcont.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
        intro u hu
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hn u hu)
          (by linarith [hu.2,hp.small.2] : u ≤ 11/10) (neg_nonpos.mpr hα.le))
          (hp.nonnegative u hu)
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha))
    (TruncatedDrift.g₀_pos hα ha)) (hc.trans_le hle)

/-- The derivative at zero is computed on the positive branch where
both power functions have arguments bounded away from zero. -/
theorem beta_deriv (hα : 0 < α) (ha : α < 1) (hp : Signed e p) :
    HasDerivAt (U α e p) (beta α e p) 0 := by
  let S := Icc (-(1/4:ℝ)) (1/4)
  let F := fun y u : ℝ => p u * ((u+y) ^ (1-α) - (u-y) ^ (1-α))
  let D := fun y u : ℝ => (1-α) * p u * ((u+y) ^ (-α) + (u-y) ^ (-α))
  have hS : S ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hn (y : ℝ) (hy : y ∈ S) (u : ℝ) (hu : u ∈ plus e) :
      0 < u+y ∧ 0 < u-y := by
    constructor <;> linarith [hu.1,hp.small.2,hy.1,hy.2]
  have hd : ContinuousOn D.uncurry (S ×ˢ plus e) := by
    refine (continuousOn_const.mul (hp.regular.continuous.comp continuous_snd).continuousOn).mul
      (((continuous_snd.add continuous_fst).continuousOn.rpow_const ?_).add
        ((continuous_snd.sub continuous_fst).continuousOn.rpow_const ?_))
    · exact fun z hz => Or.inl (hn _ hz.1 _ hz.2).1.ne'
    · exact fun z hz => Or.inl (hn _ hz.1 _ hz.2).2.ne'
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hc := hp.regular.continuous.measurable
  have h₀ : F 0 = 0 := by funext u; simp [F]
  have hi : IntegrableOn (F 0) (plus e) := by rw [h₀]; exact integrable_zero _ _ _
  have hμ : MeasurableSet (plus e) := measurableSet_Icc
  have hder : HasDerivAt (fun y => ∫ u in plus e, F y u) (∫ u in plus e, D 0 u) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (bound := fun _ => C) hS (.of_forall fun _ => by unfold F; fun_prop) hi
      (by unfold D; fun_prop) ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_).2
    · filter_upwards [ae_restrict_mem hμ] with u hu y hy
      exact hC (y,u) ⟨hy,hu⟩
    · filter_upwards [ae_restrict_mem hμ] with u hu y hy
      have h₁ := ((hasDerivAt_id' y).const_add u).rpow_const (p := 1-α)
        (Or.inl (hn y hy u hu).1.ne')
      have h₂ := ((hasDerivAt_id' y).const_sub u).rpow_const (p := 1-α)
        (Or.inl (hn y hy u hu).2.ne')
      refine ((h₁.sub h₂).const_mul (p u)).congr_deriv ?_
      unfold D
      rw [show 1-α-1 = -α by ring]
      ring
  have heq : U α e p =ᶠ[𝓝 (0:ℝ)] fun y => g₀ α * ∫ u in plus e, F y u := by
    filter_upwards [hS] with y hy
    rw [U_fold hα ha hp]
    congr 1
    refine setIntegral_congr_fun hμ ?_
    intro u hu
    have h := hn y hy u hu
    dsimp only [F]
    rw [add_comm y u,abs_of_pos h.1,abs_sub_comm,abs_of_pos h.2]
  refine ((hder.const_mul (g₀ α)).congr_of_eventuallyEq heq).congr_deriv ?_
  have hD (u : ℝ) : D 0 u = (2*(1-α)) * (p u * u ^ (-α)) := by
    unfold D
    rw [add_zero,sub_zero]
    ring
  simp_rw [hD,integral_const_mul]
  unfold beta
  ring

/-- The §3 cutoff error estimate at the origin, which does not belong
to the profile bands. In particular no derivative within E is evaluated
at this point. -/
theorem drift_error (hα : 0 < α) (ha : α < 1) (hp : Signed e p)
    (hχ : TruncatedDrift.Window ρ) (hd : 8 ≤ d) :
    DifferentiableAt ℝ (Ud ρ α e d p) 0 ∧
      |deriv (Ud ρ α e d p) 0 - beta α e p| ≤ TruncatedDrift.errorConst α p 1 * d ^ (-1-α) := by
  have he : Ud ρ α e d p - U α e p =ᶠ[𝓝 (0:ℝ)]
      fun z => ∫ v, TruncatedDrift.tail ρ α d v * p (z-v) := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 3/2))] with z hz
    rw [Pi.sub_apply,(TruncatedDrift.cutoff_formula hα ha hp hχ hd hz).2]
    exact (convolution_mul_swap (f := TruncatedDrift.tail ρ α d) (g := p)
      (μ := volume) (x := z)).symm
  have hL := TruncatedDrift.tail_local hα ha hχ d
  have hc := TruncatedDrift.profile_compact hp
  have hs : ContDiff ℝ ∞ (fun z => ∫ v, TruncatedDrift.tail ρ α d v * p (z-v)) :=
    hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hL hp.regular
  have hb := beta_deriv hα ha hp
  have hu : DifferentiableAt ℝ (Ud ρ α e d p) 0 := by
    have h := ((hs.differentiable (by simp) 0).congr_of_eventuallyEq he).add hb.differentiableAt
    rw [sub_add_cancel] at h
    exact h
  refine ⟨hu,?_⟩
  have hj := FrontGainBounds.source_jet hL (hp.regular.of_le (by simp) : ContDiff ℝ (1:ℕ) p) hc
  have he' := he.iteratedDeriv_eq 1
  have he'' : deriv (Ud ρ α e d p) 0 - beta α e p =
      ∫ u, TruncatedDrift.tail ρ α d (0-u) * iteratedDeriv 1 p u := by
    rw [← hb.deriv,← deriv_sub hu hb.differentiableAt,← iteratedDeriv_one,he',hj]
    exact convolution_mul_swap (f := TruncatedDrift.tail ρ α d)
      (g := iteratedDeriv 1 p) (μ := volume) (x := 0)
  rw [he'',TruncatedDrift.errorConst,mul_right_comm,
    ← integral_const_mul,← Real.norm_eq_abs]
  have hs' := (FrontGainBounds.support_jet 1 p).trans (TruncatedDrift.profile_support hp)
  have hc' : HasCompactSupport (iteratedDeriv 1 p) :=
    (ModeLeibniz.compact e).of_isClosed_subset isClosed_closure hs'
  have hi : Integrable (iteratedDeriv 1 p) := (hp.regular.continuous_iteratedDeriv (m := 1) (by simp)
    ).integrable_of_hasCompactSupport hc'
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
  filter_upwards with u
  by_cases h : u ∈ profile e
  · have hv : |(0:ℝ)-u| ≤ 3 := by
      rw [zero_sub,abs_neg]
      exact (TruncatedDrift.profile_abs hp.small.2 h).trans (by norm_num)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (TruncatedDrift.tail_bound hα ha hχ hd hv) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport (fun hu => h (hs' hu)),mul_zero,norm_zero,mul_zero]

theorem background_matrix (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (ha : α < 1)
    (hp : Signed e p) (hχ : TruncatedDrift.Window ρ) (hd : 8 ≤ d) (v : Plane) :
    fderiv ℝ (Kd ρ α d (background p)) 0 v =
      (deriv (Ud ρ α e d p) 0 * v.2,0) := by
  have h := (drift_error hα ha hp hχ hd).1.hasDerivAt
  have hf := (h.comp_hasFDerivAt (0 : Plane) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    ).prodMk (hasFDerivAt_const (0:ℝ) (0:Plane))
  rw [funext (shear hρ hα ha (by linarith : 0 < d) hp)]
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) hf.fderiv

end Drift

end Gsqg.StripVelocityCore
