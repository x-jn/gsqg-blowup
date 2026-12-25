module

public import Gsqg.WaveAssembly
public import Gsqg.TimeChange
public import Gsqg.StripLinearHigh
public import Gsqg.WavePhase

@[expose] public section

/-!
# Varying physical wave, Lemma 5.6(i)

The same energy and C¹ representatives of Proposition 4.6 satisfy the
varying graph estimates. No estimate of the varying solution is assumed.
-/
noncomputable section
open Set Filter MeasureTheory
open Gsqg.GraphFront
open Gsqg.GraphContinuity (Space)
open Gsqg.Weighted (Front Pair both)
open Gsqg.GraphEnergy (iota)
open Gsqg.StripTimes (nextScale)
open Gsqg.EvolutionFrozen (scaleQ)
open Gsqg.EvolutionSelected (degree)
open Gsqg.CriticalBand (Thin)
open Gsqg.StripWave (mu terminal amplitude)
open Gsqg.WaveAssembly (Wave pair seed normal traceCost earlyCost)

namespace Gsqg.WaveVarying

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {α c₀ Λ L m l U V W k r b a A ψ t : ℝ}
   {ha : 0 < α} {h1 : α < 1} {F : Front}

/-- Real-valued varying wave reconstructed from the positive mode. -/
def ell {F : Front} (z : ℝ → Space F 1) (s x y : ℝ) : ℂ :=
  StripWave.pair (GraphEnergy.toFun F 1 (z s)) x y

/-- The positive coefficient solves the strong jet evolution. Its two-mode
reconstruction obeys the potential equation pointwise on both closed faces.
The jet norm is the sum of the two sup norms by `StripWave.sum_norm`. -/
structure Graph (F : Front) (ha : 0 < α) (h1 : α < 1)
    (C Q L T s f : ℝ) (κ B : ℝ → ℝ) (x v : Space F 1)
    (X : ℝ → Pair F) (z : ℝ → Space F 1) : Prop where
  solution : Solution F 1 ha h1 κ B (fun _ => 0) s 0 s x z
  continuous : ContinuousOn z (Icc s 0)
  derivative : ∀ t ∈ Icc s 0, HasDerivWithinAt z
    (graphOperator F ha h1 1 (κ t) (B t) (z t)) (Icc s 0) t
  energy : ∀ t ∈ Icc s 0, iota F 1 (z t) = X t
  early : ∀ t ∈ Icc s (-T), ‖z t‖ ≤ Q^C * amplitude L f (-T)
  late : ∀ t ∈ Icc (-T) 0, ‖z t + amplitude L f t • v‖ ≤
    Q ^ (-(1/5) : ℝ) * amplitude L f t + Q^C * amplitude L f (-T)
  equation : ∀ t ∈ Icc s 0, ∀ u : ℝ, ∀ y ∈ both F,
    HasDerivWithinAt (fun τ => ell z τ u y)
      ((κ t:ℂ) * deriv (fun r =>
        StripWave.pair (StripWave.linearSymbol F α (κ t) (B t) (z t)) r y) u)
      (Icc s 0) t
  symmetry : ∀ t ∈ Icc s 0, ∀ u : ℝ, ∀ y ∈ both F,
    starRingEnd ℂ (ell z t u y) = ell z t u y ∧ ell z t (-u) (-y) = -ell z t u y

/-- The same normalized seed serves every path and therefore also fixes
the orientation of the high modes in part (ii). -/
def Physical (ha : 0 < α) (h1 : α < 1) (F : Front) (L c₀ Λ f C V : ℝ) : Prop :=
  let Q := scaleQ L
  let T := c₀ * L / (f * mu L)
  ∃ K G, ∃ g : WaveCone.Frozen F ha h1 f (mu L) K G (pair F ha h1 f),
    0 < normal g ∧ ‖seed g 0‖ = 1 ∧
    ∀ s κ B, EvolutionPhysical.Slab s T Q Λ f κ B → 0 < B 0 →
    ∃ h : EvolutionGrowth.Regime α Q s 0 (degree α Λ) κ B,
    ∃ Y X, Wave g (GraphEndpoint.coefficients h) T Q (earlyCost α Λ) (terminal L) Y X ∧
      ‖seed g 1‖ ≤ V ∧ ∃ x z, Graph F ha h1 C Q L T s f κ B x (seed g 1) X z
/-- Pass from the energy estimates to the physical wave. This works
for every sufficiently large real L, by undoing the scale change. -/
theorem of_wave (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (hΛ : 0 ≤ Λ) (hV : 0 ≤ V) (hl : 0 < l) (hU : 0 ≤ U) (hm : 0 < m)
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∀ f W : ℝ,
      WaveAssembly.AtScale ha h1 hf L c₀ Λ f l U m V W → Physical ha h1 F L c₀ Λ f C V := by
  obtain ⟨C,hC⟩ := StripWave.varying_estimate F ha h1 (earlyCost α Λ)
    (traceCost (degree α Λ)) hΛ hV hl hU hc₀
  have hr : Tendsto (fun L : ℝ => L ^ (4/5:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop 0,hr.eventually hC] with L hL he
  have hp : nextScale (L ^ (4/5:ℝ)) = L := by
    rw [nextScale,← Real.rpow_mul hL.le]
    norm_num
  unfold StripTimes.q at he
  rw [hp] at he
  intro f W hw
  obtain ⟨K,G,g,hn,h0,_,hw⟩ := hw
  refine ⟨K,G,g,hm.trans_le hn,h0,?_⟩
  intro s κ B w hb
  obtain ⟨_,_,_,h,Y,X,hx,x,hv⟩ := hw s κ B w hb
  have hv' := he s f κ B x (seed g 1) X
  rw [show FirstScale.duration c₀ f L = c₀ * L / (f * mu L) by
    rw [FirstScale.duration,FirstScale.growth,div_eq_mul_inv f,mu]] at hv'
  obtain ⟨z,hz,hc,hd,hi,hearly,hlate⟩ := hv' hv
  refine ⟨h,Y,X,hx,hv.smooth,x,z,hz,hc,hd,hi,hearly,hlate,?_,?_⟩
  · intro t ht u y hy
    exact StripWave.varying_equation hz (left_mem_Icc.mpr h.ab) h.pos
      h.lipκ.choose_spec.continuousOn h.lipB.choose_spec.continuousOn ht u hy
  · intro t ht u y hy
    have hr' := hx.real t ht
    rw [← hi t ht] at hr'
    exact StripWave.varying_symmetry (z t) hr' u hy

/-- Lemma 5.6(i) and the varying term in (iii), for the physical root
of Lemma 2.11 and arbitrary admissible strip paths. The exponent C₅
is selected once, before the scale L and before all choices of path. -/
theorem st_wave_i (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F, ∃ V > (0:ℝ),
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ), ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
        Physical ha h1 F L c₀ Λ ((S.data F (hF.trans hη) hf).frequency (mu L)) C V := by
  obtain ⟨η,hη,hψ,m,hm,h⟩ := WaveAssembly.wave S
  refine ⟨η,hη,hψ,?_⟩
  intro F hF hf
  obtain ⟨V,W,hV,_,hs⟩ := h F hF hf
  refine ⟨V,hV,?_⟩
  intro c₀ hc₀ Λ hΛ
  obtain ⟨C,hc⟩ := of_wave ha h1 hf (le_trans (by norm_num : (0:ℝ) ≤ 3) hΛ)
    hV.le (mul_pos (by norm_num : (0:ℝ) < 3/4) S.lower) S.upper.le hm hc₀.1
  refine ⟨C,?_⟩
  filter_upwards [hs c₀ hc₀ Λ,hc] with L he he'
  exact he' _ W he

/-- Nonvacuous family of slabs for every sufficiently thin sector. -/
theorem realized (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k r b a A ψ t U, ∃ S : UniformSelection.Selection ha h1 k r b a A ψ t U,
      ∃ F : Front, F.ε ≤ δ ∧ ∃ hf : Thin α F, ∃ he : F.ε ≤ ψ, ∃ V > (0:ℝ),
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ), ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
        let Q := scaleQ L
        let f := (S.data F he hf).frequency (mu L)
        let T := c₀ * L / (f * mu L)
        Physical ha h1 F L c₀ Λ f C V ∧
        EvolutionPhysical.Slab (-Q) T Q Λ f (fun _ => f) (fun s => (1-s)/Q^3) ∧
          ∀ s ∈ Icc (-Q) (0:ℝ), 0 < (1-s)/Q^3 := by
  obtain ⟨k,r,b,a,A,ψ,t,U,S⟩ := UniformSelection.selection ha h1
  obtain ⟨η,hη,_,h⟩ := st_wave_i S
  obtain ⟨F,hF,hψ,hf⟩ := S.compatible_front (lt_min hδ hη)
  obtain ⟨V,hV,hwv⟩ := h F (hF.trans (min_le_right _ _)) hf
  refine ⟨k,r,b,a,A,ψ,t,U,S,F,hF.trans (min_le_left _ _),hf,hψ,V,hV,?_⟩
  intro c₀ hc₀ Λ hΛ
  obtain ⟨C,hc⟩ := hwv c₀ hc₀ Λ hΛ
  have hw := EvolutionPhysical.eventually_slabs (ha := ha) (h1 := h1) (hf := hf) (S.data F hψ hf)
  refine ⟨C,?_⟩
  filter_upwards [hc,hw] with L hp hs
  exact ⟨hp,hs c₀ hc₀ Λ hΛ⟩

/-- Lemma 5.2 supplies all hypotheses of §4, including B(0)>0.
The bound in physical strip coordinates uses derivatives within the
closed interval. In its interior these give the ordinary derivatives
required in the energy estimates. -/
theorem slab {s Q T f : ℝ} {κ B : ℝ → ℝ} (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (h : TimeChange.Evolution s Q T f Λ κ B) :
    EvolutionPhysical.Slab s T Q Λ f κ B ∧ 0 < B 0 := by
  have hs : s ≤ 0 := by linarith [h.start]
  obtain ⟨hf,hb⟩ := h.pos _ (right_mem_Icc.mpr hs)
  obtain ⟨K,J,hK,hJ⟩ := h.lip
  rw [h.final] at hf
  refine ⟨⟨hT,by simpa only [neg_mul] using h.start,h.length,h.exponent_ge,hf,h.final,
    fun _ ht => (h.pos _ ht).2.le,⟨K,hK⟩,⟨J,hJ⟩,h.monotone.1,h.monotone.2,?_,
    by simpa only [neg_mul] using h.terminal⟩,hb⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h.bounds] with t ht
  intro hmem
  obtain ⟨x,y,hx,hy,_,h₀,h₁⟩ := ht (Ioo_subset_Icc_self hmem)
  have hn := Icc_mem_nhds hmem.1 hmem.2
  rw [(hx.hasDerivAt hn).deriv,(hy.hasDerivAt hn).deriv]
  refine ⟨h₁,?_⟩
  rw [Real.rpow_neg hQ,Real.rpow_ofNat,inv_eq_one_div] at h₀
  exact h₀

section Strip
open Gsqg.TimeChange
open Gsqg.MovingFrame (Frame Mat)
open Gsqg.StripTimes (q exponent)

variable {cH CH τ f C : ℝ}

/-- Both clocks come from one and the same frame. In particular the
joining time, the moving frequency and the shear in the wave equation
are the physical functions of Lemma 5.2. -/
def OnStrip (ha : 0 < α) (h1 : α < 1) (F : Front) (l c₀ f cH CH τ C V : ℝ) : Prop :=
  let L := nextScale l
  let Q := q l
  let Λ := 2 * exponent α + 3
  let S := FirstScale.duration c₀ f L
  ∃ K G, ∃ g : WaveCone.Frozen F ha h1 f (mu L) K G (pair F ha h1 f),
    0 < normal g ∧ ‖seed g 0‖ = 1 ∧
    ∀ (T P : ℝ) {M : ℝ → Mat} (A : Frame T M) (b : ℝ → ℝ),
      Data T P cH CH τ l L Q A b →
      ∃ a ∈ Ioo (T-τ*l^40/P) T, freq f T A.g a = Q ^ exponent α ∧
        let v := speed α (Q*P) T A.g
        let s := clock T v a
        let κ := freq f T A.g ∘ physical a T v
        let B := (fun t => b t / v t) ∘ physical a T v
        Late a T α CH l Q S f A.g b (transverse A) v ∧
        ∃ h : EvolutionGrowth.Regime α Q s 0 (degree α Λ) κ B,
        ∃ Y X, Wave g (GraphEndpoint.coefficients h) S Q (earlyCost α Λ) (terminal L) Y X ∧
          ‖seed g 1‖ ≤ V ∧ ∃ x z, Graph F ha h1 C Q L S s f κ B x (seed g 1) X z

/-- The clock-to-wave interface at one scale. -/
theorem onStrip {lo hi : ℝ}
    (hS : 0 ≤ FirstScale.duration c₀ f (nextScale l))
    (hp : Physical ha h1 F (nextScale l) c₀ (2*exponent α+3) f C V)
    (h : ∀ T P : ℝ, ∀ {M : ℝ → Mat} (A : Frame T M) (b : ℝ → ℝ),
      Data T P cH CH τ l (nextScale l) (q l) A b →
      Estimates T P α cH CH τ l (q l) (FirstScale.duration c₀ f (nextScale l)) lo hi f A b) :
    OnStrip ha h1 F l c₀ f cH CH τ C V := by
  obtain ⟨K,G,g,hg,hg',hp⟩ := hp
  refine ⟨K,G,g,hg,hg',?_⟩
  intro T P M A b hA
  obtain ⟨a,ha',heq,_,_,_,_,hl⟩ := (h T P A b hA).joining
  refine ⟨a,ha',heq,hl,?_⟩
  obtain ⟨hs,hb⟩ := slab (StripTimes.q_pos l).le hS hl.coefficients
  have he : c₀ * nextScale l / (f * mu (nextScale l)) =
      FirstScale.duration c₀ f (nextScale l) := by
    rw [FirstScale.duration,FirstScale.growth,div_eq_mul_inv f,mu]
  rw [he] at hp
  exact hp _ _ _ hs hb

/-- Uniform physical form of Lemma 5.6(i), with the original strip
parameters and the same front used to define the root λ_f. -/
theorem strip (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F, ∃ V > (0:ℝ),
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ cH > (0:ℝ), ∀ CH ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ C : ℝ, ∀ᶠ l : ℝ in atTop,
        OnStrip ha h1 F l c₀ ((S.data F (hF.trans hη) hf).frequency (mu (nextScale l)))
          cH CH τ C V := by
  obtain ⟨η,hη,hψ,h⟩ := st_wave_i S
  refine ⟨η,hη,hψ,?_⟩
  intro F hF hf
  obtain ⟨V,hV,hwv⟩ := h F hF hf
  refine ⟨V,hV,?_⟩
  intro c₀ hc₀ cH hcH CH hCH τ hτ
  have hΛ : 3 ≤ 2 * exponent α + 3 := by linarith [StripTimes.exponent_large ha h1]
  obtain ⟨C,hc⟩ := hwv c₀ hc₀ _ hΛ
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ U := by
    have htu := (S.span F hf).1.trans (S.span F hf).2
    linarith [S.lower]
  have ht := st_t ha h1 hcH hCH hlo hlh hτ hc₀.1
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hμ : Tendsto mu atTop (nhds 0) :=
    (tendsto_pow_atTop (by norm_num : (40:ℕ) ≠ 0)).inv_tendsto_atTop
  refine ⟨C,?_⟩
  filter_upwards [ht,hn.eventually hc,hn.eventually (hμ.eventually
    (gt_mem_nhds S.cutoff_mem.1)), hn.eventually (eventually_gt_atTop 0)] with l h₀ h₁ h₂ h₃
  have hτ' : mu (nextScale l) ∈ Ioc 0 (UniformSelection.cutoff r a) :=
    ⟨by unfold mu; positivity,h₂.le⟩
  obtain ⟨_,hlo',hhi',_⟩ := S.selected (hF.trans hψ) hf _ hτ'
  refine onStrip ?_ h₁ (h₀ _ ⟨hlo',hhi'⟩)
  have hfp := hlo.trans_le hlo'
  have hc₀' := hc₀.1
  unfold FirstScale.duration FirstScale.growth
  positivity

end Strip

section Mass
open scoped ENNReal
open Gsqg.Mixed (mixed mixed_singleton)
open Gsqg.GraphEnergy (toFun)
open Gsqg.StripLinearLow (weight)
open Gsqg.StripLinearHigh (analytic)
open Gsqg.FirstScale (growth)

variable {s T Q f C D : ℝ} {κ B ρ ω : ℝ → ℝ}
    {x v : Space F 1} {X : ℝ → Pair F} {z : ℝ → Space F 1}

private theorem unit_pos : mixed {1} = 1 := by simpa using mixed_singleton 1
private theorem unit_neg : mixed {-1} = 1 := by simpa using mixed_singleton (-1)

/-- Both atoms in the mixed measure, in the same jet norm used in the
strip source. There is no atom at zero and no continuous density. -/
def modes (z : ℝ → Space F 1) (t k : ℝ) : Space F 1 :=
  if k = 1 then z t else if k = -1 then GraphNegative.jet (both F) 1 (z t) else 0

theorem modes_zero (z : ℝ → Space F 1) (t : ℝ) : modes z t 0 = 0 := by
  simp [modes]

private theorem integrate_two {p : ℝ → ℂ} (hp : ∀ k, k ≠ 1 → k ≠ -1 → p k = 0) :
    Integrable p mixed ∧ (∫ k, p k ∂mixed) = p 1 + p (-1) := by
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
  have h₁ := h 1 unit_pos
  have h₂ := h (-1) unit_neg
  refine ⟨by rw [he]; exact h₁.add h₂,?_⟩
  calc
    _ = ∫ k, (({1} : Set ℝ).indicator p + ({-1} : Set ℝ).indicator p) k ∂mixed :=
      integral_congr_ae (Eventually.of_forall fun k => congrFun he k)
    _ = _ := by
      rw [integral_add' h₁ h₂,integral_indicator (measurableSet_singleton _),
        integral_indicator (measurableSet_singleton _),integral_singleton,integral_singleton]
      simp [measureReal_def,unit_pos,unit_neg]

theorem reconstruct (z : ℝ → Space F 1) (t x y : ℝ) :
    let p := fun k : ℝ => toFun F 1 (modes z t k) y * Complex.exp (Complex.I * k * x)
    Integrable p mixed ∧ (∫ k, p k ∂mixed) = ell z t x y := by
  let p := fun k : ℝ => toFun F 1 (modes z t k) y * Complex.exp (Complex.I * k * x)
  have h : ∀ k, k ≠ 1 → k ≠ -1 → p k = 0 := by
    intro k h₁ h₂
    by_cases hy : y ∈ both F
    · simp [p,modes,h₁,h₂,toFun,Compactness.rep_of_mem _ hy]
    simp [p,toFun,GraphExistence.rep_out _ hy]
  have he := integrate_two h
  refine ⟨he.1,he.2.trans ?_⟩
  norm_num [p,modes,ell,StripWave.pair,GraphNegative.toFun_jet]

/-- The analytic factor and the moving frequency are both evaluated at
the time of the coefficient. The time supremum precedes integration. -/
def mass (J : Set ℝ) (κ ρ ω : ℝ → ℝ) (z : ℝ → Space F 1) : ℝ≥0∞ :=
  ∫⁻ k, ⨆ t ∈ J, ENNReal.ofReal ((1+|k|) * (1+κ t*|k|) *
    Real.exp (ρ t*|k|) * ‖modes z t k‖ / ω t) ∂mixed

theorem mass_le {J : Set ℝ} (hD : 0 ≤ D) (hw : ∀ t ∈ J, 0 < ω t)
    (h : ∀ t ∈ J, 4*(1+κ t) * Real.exp (ρ t) * ‖z t‖ ≤ D * ω t) :
    mass J κ ρ ω z ≤ ENNReal.ofReal D := by
  let u := fun _ : ℝ => ENNReal.ofReal (D/2)
  have hu : Measurable u := measurable_const
  have hm : (∫⁻ k, ({1} : Set ℝ).indicator u k + ({-1} : Set ℝ).indicator u k ∂mixed) =
      ENNReal.ofReal D := by
    rw [lintegral_add_left (hu.indicator (measurableSet_singleton _))]
    unfold u
    rw [lintegral_indicator_const (measurableSet_singleton _),
      lintegral_indicator_const (measurableSet_singleton _),unit_pos,unit_neg,mul_one,
      ← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  rw [← hm]
  refine lintegral_mono fun k => iSup_le fun t => iSup_le fun ht => ?_
  have hb : ENNReal.ofReal ((1+1) * (1+κ t) * Real.exp (ρ t) * ‖z t‖ / ω t)
      ≤ ENNReal.ofReal (D/2) :=
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hw t ht)).mpr (by linarith only [h t ht]))
  by_cases h₁ : k = 1
  · subst k
    rw [abs_one,mul_one,mul_one,modes,ite_eq_left rfl,indicator_of_mem (mem_singleton (1:ℝ))]
    exact hb.trans (le_add_of_nonneg_right bot_le)
  by_cases h₂ : k = -1
  · subst k
    rw [abs_neg,abs_one,mul_one,mul_one,modes,ite_eq_right h₁,ite_eq_left rfl,
      GraphNegative.jet_norm,indicator_of_mem (mem_singleton (-1:ℝ))]
    exact hb.trans (le_add_of_nonneg_left bot_le)
  rw [modes,ite_eq_right h₁,ite_eq_right h₂,norm_zero,mul_zero,zero_div,ENNReal.ofReal_zero]
  exact bot_le

/-- The moving profile after subtraction of the first frozen row. -/
def error (z : ℝ → Space F 1) (L f : ℝ) (v : Space F 1) (t : ℝ) :=
  z t + amplitude L f t • v

def base (Q D L f T : ℝ) := Q^D * amplitude L f (-T)

def lateWeight (Q D L f T : ℝ) :=
  weight T (growth f L) (terminal L) (base Q D L f T)

lemma late_eq {t : ℝ} (ht : -T ≤ t) :
    lateWeight Q D L f T t = amplitude L f t + base Q D L f T := by
  rw [lateWeight,weight,ite_eq_right (not_lt.mpr ht)]
  rfl

def loss (U : ℝ) := 4 * (2+U) * Real.exp (U/16)

theorem Graph.late_error
    (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (hL : 0 < L) (hQ : 1 ≤ Q) (hD : C + 1/5 ≤ D)
    (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    ‖error z L f v t‖ ≤ Q^(-(1/5):ℝ) * lateWeight Q D L f T t := by
  rw [late_eq ht.1,mul_add,base,← mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hQ)]
  exact (h.late t ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))
      (StripWave.amplitude_pos hL f (-T)).le))

theorem Graph.late_size
    (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (hL : 0 < L) (hQ : 1 ≤ Q) (hD : C + 1/5 ≤ D) (hv : ‖v‖ ≤ V)
    (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    ‖z t‖ ≤ (1+V) * lateWeight Q D L f T t := by
  have hq := zero_lt_one.trans_le hQ
  have hpos := StripWave.amplitude_pos hL f t
  have hbase : 0 ≤ base Q D L f T := by
    have := StripWave.amplitude_pos hL f (-T)
    unfold base
    positivity
  have hle : amplitude L f t ≤ lateWeight Q D L f T t := by
    rw [late_eq ht.1]
    exact le_add_of_nonneg_right hbase
  calc
    _ = ‖error z L f v t - amplitude L f t • v‖ := by rw [error,add_sub_cancel_right]
    _ ≤ ‖error z L f v t‖ + ‖amplitude L f t • v‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul,Real.norm_of_nonneg hpos.le,add_mul,mul_comm (amplitude L f t)]
      exact add_le_add ((h.late_error hL hQ hD t ht).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hQ
          (by norm_num)) (hpos.le.trans hle))) (mul_le_mul hv hle hpos.le ((norm_nonneg v).trans hv))

private theorem late_mass (hQ : 1 ≤ Q) (hL : 0 < L)
    (w : EvolutionPhysical.Slab s T Q Λ f κ B) (hf : f ≤ U)
    (hr : ∀ t ∈ Icc s 0, ρ t ≤ U/16)
    {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ t ∈ Icc (-T) 0, ‖z t‖ ≤ R * lateWeight Q D L f T t) :
    mass (Icc (-T) 0) κ ρ (lateWeight Q D L f T) z ≤ ENNReal.ofReal (loss U * R) := by
  have hq := zero_lt_one.trans_le hQ
  have hu := w.frequency.trans_le hf
  have hw (t) (ht : t ∈ Icc (-T) 0) : 0 < lateWeight Q D L f T t := by
    rw [late_eq ht.1]
    exact add_pos (StripWave.amplitude_pos hL f _) (mul_pos
      (Real.rpow_pos_of_pos hq _) (StripWave.amplitude_pos hL f _))
  refine mass_le (by unfold loss; positivity) hw ?_
  intro t ht
  have hmem : t ∈ Icc s 0 := ⟨w.join.1.trans ht.1,ht.2⟩
  have hk : 1+κ t ≤ 2+U := by
    have h := (w.late _ (w.join_late ht)).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num))
    linarith [le_abs_self (κ t-f),w.nonnegative t hmem]
  calc
    _ ≤ 4*(2+U) * Real.exp (U/16) * ‖z t‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
          (Real.exp_le_exp.mpr (hr _ hmem)) (Real.exp_pos _).le (by positivity))
        (norm_nonneg _)
    _ ≤ _ := by
      rw [loss,mul_assoc (4*(2+U)*Real.exp (U/16)) R]
      exact mul_le_mul_of_nonneg_left (hz t ht) (by positivity)

private theorem early_mass (hQ : 1 ≤ Q) (hL : 0 < L)
    (w : EvolutionPhysical.Slab s T Q Λ f κ B)
    (hr : ∀ t ∈ Icc s 0, ρ t ≤ U/16)
    (hD : C + Λ + 2 ≤ D) (hlarge : 8 * Real.exp (U/16) ≤ Q^2)
    (h : Graph F ha h1 C Q L T s f κ B x v X z) :
    mass (Icc s (-T)) κ ρ (fun _ => base Q D L f T) z ≤ 1 := by
  have hq := zero_lt_one.trans_le hQ
  have he := StripWave.amplitude_pos hL f (-T)
  have hw : 0 < base Q D L f T := mul_pos (Real.rpow_pos_of_pos hq _) he
  have hupper := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
    w.lipB.choose_spec.continuousOn w.derivative
  rw [← ENNReal.ofReal_one]
  refine mass_le zero_le_one (fun _ _ => hw) ?_
  intro t ht
  have hmem : t ∈ Icc s 0 := ⟨ht.1,ht.2.trans w.join.2⟩
  have hk : 1 + κ t ≤ 2 * Q ^ Λ := by
    have hp := Real.one_le_rpow hQ (by linarith [w.large] : 0 ≤ Λ)
    linarith [hupper t hmem,w.nonnegative t hmem]
  calc
    _ ≤ 4 * (2 * Q^Λ) * Real.exp (U/16) * (Q^C * amplitude L f (-T)) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
          (Real.exp_le_exp.mpr (hr _ hmem)) (Real.exp_pos _).le (by positivity))
        (h.early t ht) (norm_nonneg _) (by positivity)
    _ = (Q^C * Q^Λ * (8 * Real.exp (U/16))) * amplitude L f (-T) := by ring
    _ ≤ (Q^C * Q^Λ * Q^2) * amplitude L f (-T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlarge (by positivity)) he.le
    _ ≤ _ := by
      rw [one_mul,base,← Real.rpow_add hq,← Real.rpow_ofNat (n := 2) Q,
        ← Real.rpow_add hq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ hD) he.le

/-- The two varying-wave bounds in (st:masses), including the joining
time in both intervals. The last inequality is the small first-row error
needed for the late nonlinear difference in r₅. -/
theorem Graph.masses
    (h : Graph F ha h1 C Q L T s f κ B x v X z)
    (w : EvolutionPhysical.Slab s T Q Λ f κ B)
    (hQ : 1 ≤ Q) (hL : 0 < L) (hT : 0 < T) (hf : f ≤ U)
    (hD : C + Λ + 2 ≤ D) (hv : ‖v‖ ≤ V)
    (hlarge : 8 * Real.exp (U/16) ≤ Q^2) :
    let ρ := analytic Q T f
    let I := Icc s (-T)
    let J := Icc (-T) 0
    let W := lateWeight Q D L f T
    mass I κ ρ (fun _ => base Q D L f T) z ≤ 1 ∧
    mass J κ ρ W z ≤ ENNReal.ofReal (loss U * (1+V)) ∧
    mass J κ ρ W (error z L f v) ≤ ENNReal.ofReal (loss U * Q^(-(1/5):ℝ)) := by
  have hq := zero_lt_one.trans_le hQ
  have ha : ∀ t ∈ Icc s 0, analytic Q T f t ≤ U/16 := by
    intro t ht
    have hs : -(Q^2) ≤ s := (abs_le.mp w.duration).1
    have hs' : T ≤ Q^2 := by linarith [w.join.1]
    exact (StripLinearHigh.analytic_bounds hq hT hs' w.frequency
      ⟨hs.trans ht.1,ht.2⟩).2.trans (by linarith)
  have hd : C + 1/5 ≤ D := by linarith [w.large]
  have hv' := (norm_nonneg _).trans hv
  exact ⟨early_mass hQ hL w ha hD hlarge h,
    late_mass hQ hL w hf ha (by positivity : 0 ≤ 1+V) (h.late_size hL hQ hd hv),
    late_mass hQ hL w hf ha (Real.rpow_pos_of_pos hq _).le (h.late_error hL hQ hd)⟩

/-- The sign of the frozen first row is negative. Thus the graph error
in the late source is the varying wave minus r times this real row. -/
theorem error_eq (z : ℝ → Space F 1) (L f : ℝ) (v : Space F 1) (t x y : ℝ) :
    ell (error z L f v) t x y =
      ell z t x y - (amplitude L f t:ℂ) * (WavePhase.first F v x y:ℂ) := by
  have he : toFun F 1 (error z L f v t) y =
      toFun F 1 (z t) y + (amplitude L f t:ℂ) * toFun F 1 v y := by
    simp only [← StripWave.evalJet_apply,error,map_add,map_smul,Complex.real_smul]
  unfold ell StripWave.pair
  rw [he,WavePhase.expansion,map_add,map_mul,Complex.conj_ofReal]
  ring

end Mass

end Gsqg.WaveVarying
