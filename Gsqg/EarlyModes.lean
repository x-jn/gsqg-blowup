module

public import Gsqg.EarlyWave
public import Gsqg.WaveTrace

@[expose] public section

/-!
# The two atoms of the varying wave (§5.11, Step 3a)

The positive coefficient is normalized by the same energy wave that
supplies the bounds in Lemma 5.6. The physical extension is constant
before the moving start, including at the endpoint. Passing to its
conjugate costs exactly a second copy of the positive path norm.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
namespace Gsqg.EarlyModes

open EarlySpectral (Scale Fourier Primed ordinate)
open GraphContinuity (Space)
open Weighted (Front both)
open Mixed (mixed mixed_singleton)
open SlowProjection (front)
open VerticalJet (coordCLM domain)
open StarProduct (synth)
open EvolutionContinuity (extend)
open WaveVarying (modes ell)

set_option maxRecDepth 8192
variable {F : Front} {Q : ℝ} {X : Type*} {a : X → ℝ}
    {z : X → ℝ → Space F 1}

private theorem integrate_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ → E} (hp : ∀ k, k ≠ 1 → k ≠ -1 → p k = 0) :
    Integrable p mixed ∧ (∫ k, p k ∂mixed) = p 1 + p (-1) := by
  have hp₁ : mixed {1} = 1 := by simpa using mixed_singleton 1
  have hp₂ : mixed {-1} = 1 := by simpa using mixed_singleton (-1)
  have h (a : ℝ) (ha : mixed {a} = 1) :
      Integrable (({a} : Set ℝ).indicator p) mixed := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_singleton a)
    exact integrableOn_singleton (by simp) (by simp [ha])
  have he : p = ({1} : Set ℝ).indicator p + ({-1} : Set ℝ).indicator p := by
    funext k
    by_cases h1 : k = 1
    · norm_num [h1]
    by_cases h2 : k = -1
    · norm_num [h2]
    simp [h1,h2,hp k h1 h2]
  have h₁ := h 1 hp₁
  have h₂ := h (-1) hp₂
  refine ⟨by rw [he]; exact h₁.add h₂,?_⟩
  calc
    _ = ∫ k, (({1} : Set ℝ).indicator p + ({-1} : Set ℝ).indicator p) k ∂mixed :=
      integral_congr_ae (Eventually.of_forall fun k => congrFun he k)
    _ = _ := by
      rw [integral_add' h₁ h₂,integral_indicator (measurableSet_singleton _),
        integral_indicator (measurableSet_singleton _),integral_singleton,integral_singleton]
      simp [measureReal_def,hp₁,hp₂]

def pair (p : C(Scale Q,Space F 1)) : Fourier Q F.ε :=
  fun k => ⟨fun t => front F 1 (modes (fun _ => p t) 0 k),by
    apply (front F 1).continuous.comp
    unfold modes
    split_ifs
    · exact p.continuous
    · exact (GraphNegative.jet (both F) 1).continuous.comp p.continuous
    · exact continuous_const⟩


theorem off (p : C(Scale Q,Space F 1)) (k : ℝ) (h : k ≠ 1) (h' : k ≠ -1) :
    pair p k = 0 := by
  ext t : 1
  simp only [pair,ContinuousMap.coe_mk,modes,ite_eq_right h,ite_eq_right h',map_zero,zero_apply]

theorem integrable (p : C(Scale Q,Space F 1)) : Integrable (pair p) mixed :=
  (integrate_two (off p)).1

theorem distance (p r : C(Scale Q,Space F 1)) :
    (∫ k, ‖pair p k - pair r k‖ ∂mixed) = 2 * ‖p - r‖ := by
  rw [(integrate_two (p := fun k => ‖pair p k - pair r k‖) (fun k h h' => by
    rw [off p k h h',off r k h h',sub_self,norm_zero])).2,two_mul]
  congr 1
  · rw [ContinuousMap.norm_eq_iSup_norm,ContinuousMap.norm_eq_iSup_norm]
    apply iSup_congr
    intro t
    simp only [sub_apply,pair,ContinuousMap.coe_mk,modes,ite_eq_left,
      ← map_sub,LinearIsometryEquiv.norm_map]
  · rw [ContinuousMap.norm_eq_iSup_norm,ContinuousMap.norm_eq_iSup_norm]
    apply iSup_congr
    intro t
    simp only [sub_apply,pair,ContinuousMap.coe_mk,modes,
      ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num),ite_eq_left,← map_sub,
      LinearIsometryEquiv.norm_map,GraphNegative.jet_norm]

def path (Q : ℝ) (ha : ∀ x, a x ≤ 0)
    (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0)) (x : X) : C(Scale Q,Space F 1) :=
  ⟨fun t => extend (a x) (z x) t,
    (hz x).comp_continuous (continuous_const.max continuous_subtypeVal)
      (fun t => ⟨le_max_left _ _,max_le (ha x) t.property.2⟩)⟩

def wave (Q : ℝ) (ha : ∀ x, a x ≤ 0)
    (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0)) (x : X) : Fourier Q F.ε :=
  pair (path Q ha hz x)

theorem extension (Q : ℝ) (ha : ∀ x, a x ≤ 0)
    (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0)) (x : X) :
    ∀ᵐ k ∂mixed, ∀ r t : Scale Q, r.val ≤ t.val → t.val = a x →
      wave Q ha hz x k r = wave Q ha hz x k t := by
  filter_upwards with k r t hr ht
  simp only [wave,pair,path,ContinuousMap.coe_mk,EvolutionContinuity.extend,max_eq_left (hr.trans_eq ht),ht,max_self]

theorem primed (Q : ℝ) (ha : ∀ x, a x ≤ 0) (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0))
    {u : ℕ → X} {x : X}
    (h : TendstoUniformlyOn (fun n => extend (a (u n)) (z (u n)))
      (extend (a x) (z x)) atTop (Scale Q)) :
    Primed (wave Q ha hz) x u := by
  have hp : Tendsto (fun n => path Q ha hz (u n)) atTop (𝓝 (path Q ha hz x)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp h)
  unfold Primed wave
  simp_rw [distance,norm_sub_rev (path Q ha hz x)]
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hp).const_mul (2:ℝ)

theorem synthesis (Q : ℝ) (ha : ∀ x, a x ≤ 0)
    (hz : ∀ x, ContinuousOn (z x) (Icc (a x) 0)) (x : X) (s : Scale Q) (u y : ℝ)
    (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (wave Q ha hz x) s u y =
      (ell (z x) (max (a x) s.val) u y).re := by
  have hm : y ∈ domain F.ε := by rwa [LevelVelocity.domain_eq]
  have hy' : y ∈ both F := (SlowProjection.both_eq F).ge hm
  let A := coordCLM (domain F.ε) 1 0 ⟨y,hm⟩
  let H := fun k => wave Q ha hz x k s
  have hi : Integrable H mixed := EarlySpectral.evaluated (integrable (path Q ha hz x)) s
  unfold ordinate GraphIncrement.profile
  rw [Compactness.rep_of_mem _ hm]
  change (A (synth mixed H u)).re = _
  rw [← StarProduct.synth_map A hi,← (WaveVarying.reconstruct (z x) (max (a x) s.val) u y).2]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with k
  change Complex.exp (↑(k*u) * Complex.I) • A (front F 1
    (modes (z x) (max (a x) s.val) k)) = _
  unfold A
  rw [VerticalJet.coordCLM_apply,SlowProjection.front_eq F _ _ hy',GraphEnergy.toFun,
    Compactness.rep_of_mem _ hy',smul_eq_mul,Complex.ofReal_mul,mul_comm]
  congr 2
  ring



open GraphEndpoint (Control coefficients)
open WaveTrace (Strip Spectral cutoff)
open WaveAssembly (Wave normal seed)
open StripWave (mu terminal)
open EvolutionFrozen (scaleQ)

section Positive

variable {T α f L Λ D K G : ℝ} {hα : 0 < α} {h₁ : α < 1}
    {g : WaveCone.Frozen F hα h₁ f (mu L) K G (WaveAssembly.pair F hα h₁ f)}

/-- These bounds are independent of the individual strip and the
choice of the varying wave. -/
def Regular (hα : 0 < α) (h₁ : α < 1) (F : Front) (L f : ℝ) : Prop :=
  ∃ R > 0, ∃ hc : Control hα h₁ F (1+1) R,
    (∃ R', Control hα h₁ F 1 R') ∧
      ∀ (T Λ : ℝ) (w : Strip T (scaleQ L) Λ f),
        Spectral hc (cutoff α (scaleQ L) Λ) (mu L) w

theorem regular_eventually {k r b c C ε t U : ℝ}
    (S : UniformSelection.Selection hα h₁ k r b c C ε t U) :
    ∃ η > 0, ∃ hη : η ≤ ε, ∀ᶠ L : ℝ in atTop,
      ∀ (F : Front) (hF : F.ε ≤ η) (hf : CriticalBand.Thin α F),
      Regular hα h₁ F L ((S.data F (hF.trans hη) hf).frequency (mu L)) := by
  obtain ⟨δ,hδ,hcontrol⟩ := GraphEndpoint.uniform hα h₁
  refine ⟨min δ ε,lt_min hδ S.slopes.thickness.1,min_le_right _ _,?_⟩
  filter_upwards [WaveTrace.spectral_eventually S] with L h
  intro F hF hf
  obtain ⟨R,hR,hc⟩ := hcontrol F (hF.trans (min_le_left _ _)) (1+1)
  obtain ⟨R',_,hc'⟩ := hcontrol F (hF.trans (min_le_left _ _)) 1
  exact ⟨R,hR,hc R le_rfl,⟨R',hc' R' le_rfl⟩,h F (hF.trans (min_le_right _ _)) 1 R (hc R le_rfl)⟩

def Positive (g : WaveCone.Frozen F hα h₁ f (mu L) K G (WaveAssembly.pair F hα h₁ f))
    (D : ℝ) (w : Strip T Q Λ f) (z : ℝ → Space F 1) : Prop :=
  ∃ h : EvolutionGrowth.Regime α Q w.start 0 (EvolutionSelected.degree α Λ) w.κ w.B,
    ∃ Y Z, Wave g (coefficients h) T Q (WaveAssembly.earlyCost α Λ) (terminal L) Y Z ∧
      ∃ x, WaveVarying.Graph F hα h₁ D Q L T w.start f w.κ w.B x (seed g 1) Z z

theorem Positive.continuous {w : Strip T Q Λ f} {y : ℝ → Space F 1} (h : Positive g D w y) :
    ContinuousOn y (Icc w.start 0) := by
  obtain ⟨_,_,_,_,_,hz⟩ := h
  exact hz.continuous


set_option maxHeartbeats 900000 in
/-- Positivity of the frozen normalization, together with the homogeneous
wave and its jet lift, identifies the varying coefficient canonically.
There is no continuity requirement on choices of these witnesses. -/
theorem stable {w : X → Strip T (scaleQ L) Λ f}
    (h : ∀ x, Positive g D (w x) (z x))
    (hL : 0 < L) (hn : 0 < normal g) (hreg : Regular hα h₁ F L f)
    {u : ℕ → X} {x : X} (hu : WaveTrace.Converges (fun n => w (u n)) (w x)) :
    TendstoUniformlyOn (fun n => extend (w (u n)).start (z (u n)))
      (extend (w x).start (z x)) atTop (Scale (scaleQ L)) := by
  obtain ⟨R,hR,hc,⟨R',hc'⟩,hs⟩ := hreg
  have hμ : 0 < mu L := by unfold mu; positivity
  have hr : 0 < terminal L := by unfold terminal; positivity
  let k := cutoff α (scaleQ L) Λ
  let r := -terminal L / normal g
  let U := fun y => WaveTrace.graph hc hμ k (w y) r
  have he (y : X) : GraphRegular.plusFunctional F 1 hα h₁ f (mu L)
      (WaveTrace.raw hc hμ k (w y) 0) ≠ 0 ∧
      EqOn (extend (w y).start (U y)) (extend (w y).start (z y)) (Scale (scaleQ L)) := by
    obtain ⟨Hq,Y,Z,hw,_,hz⟩ := h y
    obtain ⟨hne,heq⟩ := WaveTrace.normalized hc hμ (hs T Λ (w y)) hc' hr hn
      (Hq := Hq) hw
    refine ⟨hne,?_⟩
    intro t ht
    have hm : max (w y).start t ∈ Icc (w y).start 0 :=
      ⟨le_max_left _ _,max_le (w y).data.start_neg.le ht.2⟩
    exact GraphEnergy.iota_injective F 1 ((heq hm).symm.trans (hz.energy _ hm).symm)
  have hl := WaveTrace.stable hc hμ hR.le hu (hs T Λ (w x)) r (he x).1
    (fun n => (he (u n)).1)
  exact (hl.uniform.congr (Eventually.of_forall fun n => (he (u n)).2)).congr_right (he x).2

end Positive


section Assigned
open StripSpace StripSpace.Parameters StripSource StripMap FirstStretch MovingFrame
  Outer EarlyUniform
open ComparisonClock (Clock reference)
open Scales (L H Q_pos)
open TimeChange (clock physical freq)
open FirstScale (duration)
open StripTimes (exponent)

variable {d : Parameters} {γ c C τ c₀ lo hi CV Cw f : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n m : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {k : ComparisonGeneral.Constants}
  (b : Clock s c₀ lo hi f)
  (hL : 0 < L (d.L 0) (n+1)) (hc₀ : 0 < c₀) (hlo : 0 < lo)

/-- The same rescaled coefficients used in the inhomogeneous selector.
All field values outside the physical time interval are immaterial. -/
def strip (x : d.enlarge.space) :
    Strip (duration c₀ f (L (d.L 0) (n+1)))
      (Scales.Q (d.L 0) (n+1)) (2 * exponent d.α + 3) f := by
  have hT : 0 ≤ duration c₀ f (L (d.L 0) (n+1)) := by
    have hf := hlo.trans_le b.frequency.1
    unfold duration FirstScale.growth
    positivity
  have h := WaveVarying.slab (Q_pos (d.L 0) (n+1)).le hT
    (b.join x).late.coefficients
  exact ⟨clock (time (d.L 0)) (rate s x) (b.joining x),
    freq f (time (d.L 0)) (s.frame x).g ∘ physical (b.joining x) (time (d.L 0)) (rate s x),
    (fun t => reference s x t / rate s x t) ∘
      physical (b.joining x) (time (d.L 0)) (rate s x),h.1,h.2⟩

theorem converges {u : ℕ → d.enlarge.space} {x : d.enlarge.space}
    (hu : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => strip b hL hc₀ hlo (u i)) (strip b hL hc₀ hlo x) := by
  have h := b.limits hlo hu
  have e (y : d.enlarge.space) :
      extend (strip b hL hc₀ hlo y).start (strip b hL hc₀ hlo y).κ =
        ClockContinuity.pull d.α (H (d.L 0) (n+1)) s.frame b.joining
          (ClockContinuity.lam f s.frame) y := by
    funext t
    rw [EvolutionContinuity.extend,max_comm]
    rfl
  have e' (y : d.enlarge.space) :
      extend (strip b hL hc₀ hlo y).start (strip b hL hc₀ hlo y).B =
        ClockContinuity.ratio d.α (H (d.L 0) (n+1)) s.frame b.joining (reference s) y := by
    funext t
    rw [EvolutionContinuity.extend,max_comm]
    rfl
  refine ⟨h.initial,?_,?_⟩
  · simp_rw [e]
    exact h.frequency
  · simp_rw [e']
    exact h.B


variable (p : Profiles I F k m c₀ lo hi)
  {z : d.enlarge.space → ℝ → Space F 1}

def assigned (hz : ∀ x, ContinuousOn (z x) (Icc (EarlyWave.first p x) 0)) : Spectrum p :=
  wave (Scales.Q (d.L 0) (n+1)) (EarlyWave.first_nonpos p) hz

theorem assigned_value (hz : ∀ x, ContinuousOn (z x) (Icc (EarlyWave.first p x) 0))
    (x : d.enlarge.space) {r : ℝ} (hr : r ∈ Icc (p.clock.joining x) (time (d.L 0)))
    {t : Scale (Scales.Q (d.L 0) (n+1))} (ht : t.val = clock (time (d.L 0)) (rate s x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (assigned p hz x) t a y = (ell (z x) t a y).re := by
  have hs : EarlyWave.first p x ≤ t.val := by
    rw [ht]
    exact (p.clock.join x).late.rescale.strict.monotoneOn
      (left_mem_Icc.mpr (p.clock.join x).stop.le) hr hr.1
  rw [assigned,synthesis _ _ _ _ _ a y hy,max_eq_right hs]

variable {K G D : ℝ}

theorem part {g : WaveCone.Frozen F hα h₁ p.f (mu (L (d.L 0) (n+1))) K G
      (WaveAssembly.pair F hα h₁ p.f)}
    (hn : 0 < normal g) (hreg : Regular hα h₁ F (L (d.L 0) (n+1)) p.f)
    (h : ∀ x, Positive g D (strip p.clock hL hc₀ hlo x) (z x)) :
    Part p (assigned p (z := z) (fun x => (h x).continuous)) := by
  have hz (x : d.enlarge.space) : ContinuousOn (z x) (Icc (EarlyWave.first p x) 0) :=
    (h x).continuous
  refine ⟨fun x => integrable (path _ (EarlyWave.first_nonpos p) hz x),
    extension _ (EarlyWave.first_nonpos p) hz,?_⟩
  intro u x hu
  exact primed _ (EarlyWave.first_nonpos p) hz (stable h hL hn hreg
    (converges p.clock hL hc₀ hlo hu))

end Assigned

end Gsqg.EarlyModes
