module

public import Gsqg.LateClock
public import Gsqg.ComparisonWaves
public import Gsqg.SourceTailWindows

@[expose] public section

/-! # The two moving fundamental modes as one physical graph

In st:wave(i) the positive jet is evolved on the rescaled clock. We
keep the two signed atoms together, pull back the closed slab, and
identify its time derivative with the horizontal derivative of the real
linear potential. The amplitude estimate uses the two windows in st:masses.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Gsqg.GraphFront ENNReal ComplexConjugate
namespace Gsqg.LateLeadingPiece
open Weighted (Front both)
open GraphContinuity (Space)
open StripWave (linearSymbol pair pair_real pair_differentiable amplitude terminal)
open WaveVarying (ell modes base lateWeight loss)
open LevelGraph (shape bands)
open TimeChange (clock Change)
open SlowProjection (front)
open VerticalJet (domain Jet)
open Mixed (mixed)

set_option maxRecDepth 12000
set_option maxHeartbeats 700000

variable {F : Front} {α a τ T f Q S Λ L D U V N : ℝ}
    {ha : 0 < α} {h1 : α < 1} {lam B ν phys : ℝ → ℝ} {z : ℝ → Space F 1}

def curve (z : ℝ → Space F 1) (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  (ell z (clock T ν u.1.1) u.1.2 u.2).re

def symbol (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ) (s : ℝ) :=
  linearSymbol F α (lam s) (B s) (z s)

def potential (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ)
    (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) : ℝ :=
  (pair (symbol z α lam B (clock T ν u.1.1)) u.1.2 u.2).re

def velocity (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ)
    (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  ν u.1.1 * lam (clock T ν u.1.1) *
    deriv (fun x => potential z α lam B T ν ((u.1.1,x),u.2)) u.1.2

theorem potential_real (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ)
    (T : ℝ) (ν : ℝ → ℝ) (t x y : ℝ) :
    (potential z α lam B T ν ((t,x),y) : ℂ) =
      pair (symbol z α lam B (clock T ν t)) x y :=
  Complex.conj_eq_iff_re.mp (pair_real ..)

theorem potential_diff (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ)
    (T : ℝ) (ν : ℝ → ℝ) (t x y : ℝ) :
    DifferentiableAt ℝ (fun r => potential z α lam B T ν ((t,r),y)) x :=
  Complex.reCLM.differentiableAt.comp x
    (pair_differentiable (symbol z α lam B (clock T ν t)) x y)

section Pair

theorem pair_deriv (A : ℝ → ℂ) (x y : ℝ) :
    deriv (fun r => pair A r y) x = pair (fun v => Complex.I * A v) x y := by
  have hx := ((hasDerivAt_id' x).ofReal_comp.const_mul Complex.I).cexp
  have hx' := ((hasDerivAt_id' x).ofReal_comp.const_mul (-Complex.I)).cexp
  have hd : deriv (fun r => pair A r y) x = _ :=
    ((hx.const_mul (A y)).add (hx'.const_mul (conj (A y)))).deriv
  rw [hd]
  simp only [pair,map_mul,Complex.conj_I,Complex.ofReal_one]
  ring

theorem pair_second (A : ℝ → ℂ) (x y : ℝ) :
    HasDerivAt (fun r => deriv (fun u => pair A u y) r) (-pair A x y) x := by
  simp_rw [pair_deriv]
  have hd := (pair_differentiable (fun v => Complex.I * A v) x y).hasDerivAt
  rw [pair_deriv] at hd
  apply hd.congr_deriv
  simp only [pair,← mul_assoc,Complex.I_mul_I,one_mul,map_neg,neg_mul,neg_add]

end Pair

section Dynamics
variable {x₀ v : Space F 1} {X : ℝ → Weighted.Pair F}
    (w : EvolutionPhysical.Slab a S Q Λ f lam B)
    (hz : WaveVarying.Graph F ha h1 D Q L S a f lam B x₀ v X z)
    (c : Change τ T ν) (hs : a = clock T ν τ)

theorem on_clock (c : Change τ T ν) (hs : a = clock T ν τ) :
    MapsTo (clock T ν) (Icc τ T) (Icc a 0) := by
  rw [hs,← TimeChange.span,← c.onto]
  exact mapsTo_image _ _

include w hz in
theorem symbol_even {s y : ℝ} (ht : s ∈ Icc a 0) (x : ℝ) (hy : y ∈ both F) :
    pair (symbol z α lam B s) (-x) (-y) = pair (symbol z α lam B s) x y := by
  let P := symbol z α lam B s
  have hm := (WaveSymmetry.face F).mpr hy
  have hd (u : ℝ) : deriv (fun r => pair P r (-y)) (-u) =
      -deriv (fun r => pair P r y) u := by
    have h := hz.equation s ht (-u) (-y) hm
    have hr : HasDerivWithinAt (fun r => -ell z r u y)
        ((lam s:ℂ) * deriv (fun r => pair P r (-y)) (-u)) (Icc a 0) s :=
      h.congr (fun t hu => (hz.symmetry t hu u y hy).2.symm) (hz.symmetry s ht u y hy).2.symm
    have hd := uniqueDiffOn_Icc w.start_neg _ ht
    have he := (hr.derivWithin hd).symm.trans
      ((hz.equation s ht u y hy).neg.derivWithin hd)
    apply mul_left_cancel₀ (show (lam s : ℂ) ≠ 0 from
      Complex.ofReal_ne_zero.mpr (LateTime.positive w ht).ne')
    rw [mul_neg]
    exact he
  have h₁ := (pair_second P (-x) (-y)).scomp x (hasDerivAt_id' x).neg
  have h₂ := (pair_second P x y).neg
  simp only [Function.comp_def,hd,neg_smul,one_smul,neg_neg] at h₁ h₂
  exact h₁.unique h₂

include w hz c hs in
theorem potential_even {t y : ℝ} (ht : t ∈ Icc τ T) (x : ℝ) (hy : y ∈ bands F.ε) :
    potential z α lam B T ν ((t,-x),-y) = potential z α lam B T ν ((t,x),y) :=
  congrArg Complex.re (symbol_even w hz (on_clock c hs ht) x ((LevelVelocity.both_eq F).ge hy))

include hz c hs in
theorem derivative {t y : ℝ} (ht : t ∈ Icc τ T) (x : ℝ) (hy : y ∈ bands F.ε) :
    HasDerivWithinAt (fun r => curve z T ν ((r,x),y))
      (velocity z α lam B T ν ((t,x),y)) (Icc τ T) t := by
  let s := clock T ν t
  let A := symbol z α lam B s
  have h := hz.equation _ (on_clock c hs ht) x y ((LevelVelocity.both_eq F).ge hy)
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h).scomp
    t (c.derivative t ht) (on_clock c hs)
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (pair_differentiable A x y).hasDerivAt
  have he : deriv (fun r => potential z α lam B T ν ((t,r),y)) x =
      (deriv (fun r => pair A r y) x).re := hx.deriv
  apply hd.congr_deriv
  change ν t * ((lam s : ℂ) * deriv (fun r => pair A r y) x).re =
    ν t * lam s * deriv (fun r => potential z α lam B T ν ((t,r),y)) x
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]

include w hz in
theorem jet_smooth :
    ContDiffOn ℝ 1 z (Icc a 0) := by
  have hi := uniqueDiffOn_Icc w.start_neg
  have hc := (LateTime.operator_cont (F := F) ha h1 w zero_lt_one).clm_apply hz.continuous
  simp only [mul_one] at hc
  exact (contDiffOn_one_iff_derivWithin hi).mpr
    ⟨fun s ht => (hz.derivative s ht).differentiableWithinAt,
      hc.congr fun s ht => (hz.derivative s ht).derivWithin (hi _ ht)⟩

include w hz in
theorem smooth :
    ContDiffOn ℝ 1 (fun u : LevelGraph.Point => (ell z u.1.1 u.1.2 u.2).re)
      (shape (Icc a 0) (bands F.ε)) := by
  let H := fun p : ℝ × ℝ => Complex.exp (Complex.I * p.2) • z p.1
  have he : ContDiff ℝ 1 (fun x : ℝ => Complex.exp (Complex.I * x)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hH : ContDiffOn ℝ 1 H (Icc a 0 ×ˢ (univ : Set ℝ)) :=
    (he.comp_contDiffOn contDiffOn_snd).smul
      ((jet_smooth w hz).comp contDiffOn_fst mapsTo_fst_prod)
  rw [← LevelVelocity.both_eq]
  have hh := SlowProfile.sheet_one (GraphFront.both_local F) (GraphFront.unique_diff F)
    ((uniqueDiffOn_Icc w.start_neg).prod uniqueDiffOn_univ) (j := 0) zero_lt_one hH
  apply ((contDiffOn_const (c := (2:ℝ))).mul hh).congr
  rintro ⟨⟨s,x⟩,y⟩ hu
  have hy : y ∈ both F := hu.2
  have hp := Complex.add_conj (GraphEnergy.toFun F 1 (z s) y * Complex.exp (Complex.I * x))
  rw [map_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal] at hp
  change (pair (GraphEnergy.toFun F 1 (z s)) x y).re =
    2 * SlowProfile.get (both F) 1 0 y (Complex.exp (Complex.I * x) • z s)
  rw [pair,hp,SlowProfile.get_mem hy,VerticalJet.component_eq _ _ (Nat.zero_le 1),
    map_smul,GraphEnergy.toFun,Compactness.rep_of_mem _ hy,mul_comm _ (Complex.exp _)]
  rw [Complex.ofReal_re]
  rfl

end Dynamics

section Synthesis

def modesAt (z : ℝ → Space F 1) (s k : ℝ) := front F 1 (modes z s k)

theorem modes_integrable (z : ℝ → Space F 1) (s : ℝ) : Integrable (modesAt z s) mixed := by
  let p : C(EarlySpectral.Scale 1,Space F 1) := ContinuousMap.const _ (z s)
  let r : EarlySpectral.Scale 1 := ⟨0,by constructor <;> norm_num⟩
  exact EarlySpectral.evaluated (EarlyModes.integrable p) r

theorem synthesis (z : ℝ → Space F 1) (s x y : ℝ) (hy : y ∈ bands F.ε) :
    GraphIncrement.profile (StarProduct.synth mixed (modesAt z s) x) y =
      ((ell z s x y).re : ℂ) := by
  have hm : y ∈ domain F.ε := (LevelVelocity.domain_eq _).ge hy
  have hy' : y ∈ both F := (LevelVelocity.both_eq F).ge hy
  let A := VerticalJet.coordCLM (domain F.ε) 1 0 ⟨y,hm⟩
  have he : ((ell z s x y).re : ℂ) = ell z s x y := Complex.conj_eq_iff_re.mp (pair_real ..)
  rw [he,GraphIncrement.profile,Compactness.rep_of_mem _ hm]
  change A (StarProduct.synth mixed (modesAt z s) x) = _
  rw [← StarProduct.synth_map A (modes_integrable z s),← (WaveVarying.reconstruct z s x y).2]
  apply integral_congr_ae
  filter_upwards with k
  change Complex.exp (↑(k*x) * Complex.I) • A (front F 1 (modes z s k)) = _
  unfold A
  rw [VerticalJet.coordCLM_apply,SlowProjection.front_eq F _ _ hy',GraphEnergy.toFun,
    Compactness.rep_of_mem _ hy',smul_eq_mul,Complex.ofReal_mul,mul_comm]
  congr 2
  ring


/-- The time supremum in st:masses uses the horizontal scale at the
same time as the jet. Taking a single time recovers the spectral mass. -/
theorem mass_at {I : Set ℝ} {ρ ω₁ : ℝ → ℝ} {s : ℝ} (ht : s ∈ I)
    (hw : 0 < ω₁ s) (hl : 0 ≤ lam s) (hr : 0 ≤ ρ s) :
    AnalyticGraph.mass mixed 1 0 (lam s) (modesAt z s) ≤
      ENNReal.ofReal (ω₁ s) * StripWaveAssembly.mass I lam ρ ω₁ (modes z) := by
  rw [AnalyticGraph.mass,StripWaveAssembly.mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun k => ?_
  have hu : 0 ≤ lam s*|k| := mul_nonneg hl (abs_nonneg _)
  have hh : 1 + ENNReal.ofReal (lam s*|k|) = ENNReal.ofReal (1+lam s*|k|) := by
    rw [ENNReal.ofReal_add zero_le_one hu,ENNReal.ofReal_one]
  rw [Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul,
    pow_one,Wiener.horizontal,← ofReal_norm,hh,← ENNReal.ofReal_mul (norm_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (ω₁ s) * ENNReal.ofReal ((1+|k|) * (1+lam s*|k|) *
        Real.exp (ρ s*|k|) * ‖modes z s k‖ / ω₁ s) := by
      rw [← ENNReal.ofReal_mul hw.le]
      apply ENNReal.ofReal_le_ofReal
      have hm : ‖modesAt z s k‖ = ‖modes z s k‖ := (front F 1).norm_map _
      rw [hm,mul_div_cancel₀ _ hw.ne',mul_comm]
      have h₁ := Real.one_le_exp_iff.mpr (mul_nonneg hr (abs_nonneg k))
      have h₂ : 1 + lam s*|k| ≤ (1+|k|) * (1+lam s*|k|) :=
        le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg k))
      exact mul_le_mul_of_nonneg_right (h₂.trans
        (le_mul_of_one_le_right (by positivity) h₁)) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_iSup₂_of_le s ht le_rfl) bot_le

end Synthesis


section Bounds

open StripTimes (nextScale q epsilon)
open FirstScale (duration)
open StripLinearHigh (analytic)

def Small (l c₀ Λ D U V : ℝ) : Prop :=
  ∀ f > (0 : ℝ),
    let W := base (q l) (D+Λ+2) (nextScale l) f (duration c₀ f (nextScale l))
    W ≤ 1/128 ∧ (terminal (nextScale l) + W) * max 1 (loss U * (1+V)) ≤ 1/128

/-- The early frequency cost is paid at the early (exponentially small)
radius. The late window only needs the final amplitude. -/
theorem uniform {c₀ : ℝ} (hc : 0 < c₀) (Λ D U V : ℝ) :
    ∀ᶠ l : ℝ in atTop, Small l c₀ Λ D U V := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have ht : Tendsto (fun l => terminal (nextScale l)) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (78:ℕ) ≠ 0) |>.comp hL).inv_tendsto_atTop
  let C := max 1 (loss U * (1+V))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hu : Tendsto (fun l => (terminal (nextScale l) + epsilon l) * C) atTop (𝓝 0) := by
    simpa using (ht.add SourceCutoff.epsilon_tends).mul_const C
  have hp : (0:ℝ) < 1/128 := by norm_num
  filter_upwards [hL.eventually_ge_atTop 1,
    SourceTailWindows.early_price hc zero_le_one (D+Λ+2),
    SourceCutoff.epsilon_tends.eventually (gt_mem_nhds hp),hu.eventually (gt_mem_nhds hp)]
    with l h₁ hw hε hcost
  intro f hf W
  have hpos : 0 < W :=
    mul_pos (Real.rpow_pos_of_pos (StripTimes.q_pos l) _)
      (StripWave.amplitude_pos (zero_lt_one.trans_le h₁) f _)
  have he : W ≤ epsilon l := by
    have h := hw f hf
    rw [one_mul,mul_assoc] at h
    exact (le_mul_of_one_le_left hpos.le (one_le_pow₀ h₁)).trans h
  exact ⟨he.trans hε.le,(mul_le_mul_of_nonneg_right (add_le_add_right he _) hC).trans hcost.le⟩

variable {l c₀ : ℝ} {A : ℕ → ℤ → Space F 2} {v : Space F 1}

theorem spectral (w : EvolutionPhysical.Slab a (duration c₀ f (nextScale l)) (q l) Λ f lam B)
    (hL : 0 < nextScale l) (hc : 0 < c₀)
    (hw : StripWaveAssembly.SourceReady a (duration c₀ f (nextScale l)) (q l) (nextScale l)
      f Λ U D V N (epsilon l) lam z v A)
    (h : Small l c₀ Λ D U V) {s : ℝ} (hs : s ∈ Icc a 0) :
    AnalyticGraph.mass mixed 1 0 (lam s) (modesAt z s) ≤ ENNReal.ofReal (1/128) := by
  let T₁ := duration c₀ f (nextScale l)
  let E := D+Λ+2
  let W := base (q l) E (nextScale l) f T₁
  let W' := lateWeight (q l) E (nextScale l) f T₁
  have hf := w.frequency
  have hp : 0 < T₁ := by unfold T₁ duration FirstScale.growth; positivity
  have hp' : T₁ ≤ q l ^ 2 := by linarith only [(abs_le.mp w.duration).1,w.join.1]
  have hρ : 0 ≤ analytic (q l) T₁ f s :=
    (show 0 ≤ f/16/2 by positivity).trans (StripLinearHigh.analytic_bounds
      (StripTimes.q_pos l) hp hp' hf ⟨(abs_le.mp w.duration).1.trans hs.1,hs.2⟩).1
  have hW : 0 < W := mul_pos (Real.rpow_pos_of_pos (StripTimes.q_pos l) E)
    (StripWave.amplitude_pos hL _ _)
  have hkap := (LateTime.positive w hs).le
  obtain ⟨hm,hn,_⟩ := hw E le_rfl
  obtain ⟨h₁,h₂⟩ := h f hf
  rcases le_total s (-T₁) with he|he
  · exact (mass_at (z := z) (ω₁ := fun _ => W)
      (show s ∈ Icc a (-T₁) from ⟨hs.1,he⟩) hW hkap hρ).trans
      ((mul_le_of_le_one_right bot_le hm).trans (ENNReal.ofReal_le_ofReal h₁))
  have heq : W' s = amplitude (nextScale l) f s + W := WaveVarying.late_eq he
  have hpos : 0 < W' s := heq.symm ▸ add_pos (StripWave.amplitude_pos hL _ _) hW
  refine (mass_at (z := z) (ω₁ := W') (show s ∈ Icc (-T₁) 0 from ⟨he,hs.2⟩)
    hpos hkap hρ).trans ((mul_le_mul_of_nonneg_left hn bot_le).trans ?_)
  rw [← ENNReal.ofReal_mul hpos.le]
  apply ENNReal.ofReal_le_ofReal
  have hu : W' s ≤ terminal (nextScale l) + W := heq.trans_le
    (add_le_add_left (StripWave.amplitude_le hL hf hs.2) _)
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) hpos.le).trans
    ((mul_le_mul_of_nonneg_right hu (zero_le_one.trans (le_max_left _ _))).trans h₂)

end Bounds

section Assembly

theorem piece {x₀ v : Space F 1} {X : ℝ → Weighted.Pair F}
    (w : EvolutionPhysical.Slab a S Q Λ f lam B)
    (hz : WaveVarying.Graph F ha h1 D Q L S a f lam B x₀ v X z)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (hs : a = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = lam (clock T ν t))
    (hm : ∀ s ∈ Icc a 0, AnalyticGraph.mass mixed 1 0 (lam s) (modesAt z s)
      ≤ ENNReal.ofReal (1/128)) :
    LateClock.Piece F τ T phys (curve z T ν) (velocity z α lam B T ν) (1/128) := by
  have ht : τ < T := c.start.lt_of_ne fun e => by
    have h := w.start_neg
    rw [hs,e,TimeChange.clock_final] at h
    exact lt_irrefl _ h
  refine ⟨by norm_num,LateClock.pull c ht hc hs (smooth w hz),?_,?_,?_⟩
  · intro t ht' x y hy
    exact (congrArg Complex.re (hz.symmetry _ (on_clock c hs ht') x y
      ((LevelVelocity.both_eq F).ge hy)).2).trans (Complex.neg_re _)
  · refine ⟨fun t => modesAt z (clock T ν t),fun _ _ => (modes_integrable ..).1,?_,?_⟩
    · intro t hu
      rw [hl t hu]
      exact hm _ (on_clock c hs hu)
    exact fun _ _ x y hy => synthesis z _ x y hy
  exact fun _ ht' x _ hy => derivative hz c hs ht' x hy

end Assembly
section Assigned
open StripSpace StripSource FirstStretch Outer
open ComparisonWaves (Waves)
open ComparisonClock (Clock)
open EarlyModes (strip)
open EarlyUniform (rate)
open TimeChange (freq)

variable {d : Parameters} {c C c₀ lo hi : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}
  {he : F.ε ≤ 1/10} {b : Clock s c₀ lo hi f}
  (w : Waves F he b U D V N) (x : d.enlarge.space)

theorem assigned (h : Small (Scales.L (d.L 0) n) c₀ (2*StripTimes.exponent d.α+3) D U V) :
    let r := strip b w.large w.coeff_pos w.lower x
    LateClock.Piece F (b.joining x) (time (d.L 0))
      (freq f (time (d.L 0)) (s.frame x).g)
      (curve (w.z x) (time (d.L 0)) (rate s x))
      (velocity (w.z x) d.α r.κ r.B (time (d.L 0)) (rate s x)) (1/128) := by
  intro r
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode x
  have hc : Change (b.joining x) (time (d.L 0)) (rate s x) := (b.join x).late.rescale
  refine piece r.data hz hc (b.join x).continuous rfl ?_ ?_
  · intro t ht
    exact congrArg (freq f (time (d.L 0)) (s.frame x).g) (hc.left ht).symm
  exact fun _ ht => spectral (l := Scales.L (d.L 0) n) (c₀ := c₀)
    r.data w.large w.coeff_pos (w.ready x) h ht

theorem assigned_even {t y : ℝ} (ht : t ∈ Icc (b.joining x) (time (d.L 0)))
    (u : ℝ) (hy : y ∈ bands F.ε) :
    let r := strip b w.large w.coeff_pos w.lower x
    let P := potential (w.z x) d.α r.κ r.B (time (d.L 0)) (rate s x)
    P ((t,-u),-y) = P ((t,u),y) := by
  intro r P
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode x
  have hc : Change (b.joining x) (time (d.L 0)) (rate s x) := (b.join x).late.rescale
  exact potential_even r.data hz hc rfl ht u hy

end Assigned

section PotentialSynthesis

theorem linear_mirror (α k B : ℝ) (u : Space F 1) (y : ℝ) :
    linearSymbol F α k B (GraphNegative.jet (both F) 1 u) y =
      conj (linearSymbol F α k B u y) := by
  rw [linearSymbol,linearSymbol,map_sub,map_mul,Complex.conj_ofReal,GraphNegative.toFun_jet,
    ← integral_conj]
  simp only [GraphNegative.toFun_jet,GraphFront.signed,map_mul,Complex.conj_ofReal]

theorem linear_zero (F : Front) (α k B y : ℝ) : linearSymbol F α k B 0 y = 0 := by
  have h (x : ℝ) : GraphEnergy.toFun F 1 0 x = 0 := by
    simp [GraphEnergy.toFun,Compactness.rep]
  simp [linearSymbol,h]

theorem potential_synth (z : ℝ → Space F 1) (α : ℝ) (lam B : ℝ → ℝ)
    (T : ℝ) (ν : ℝ → ℝ) (t x y : ℝ) (hl : 0 ≤ lam (clock T ν t)) :
    let s := clock T ν t
    let p := fun k => Multilinear.phase (k*x) * linearSymbol F α |lam s * k| (B s) (modes z s k) y
    Integrable p mixed ∧ (∫ k, p k ∂mixed) = (potential z α lam B T ν ((t,x),y) : ℂ) := by
  intro s p
  have h₁ : mixed {1} = 1 := by simpa using Mixed.mixed_singleton 1
  have h₂ : mixed {-1} = 1 := by simpa using Mixed.mixed_singleton (-1)
  have h (r : ℝ) (hr : mixed {r} = 1) :
      Integrable (({r} : Set ℝ).indicator p) mixed := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_singleton r)
    exact integrableOn_singleton (by simp) (by simp [hr])
  have he : p = ({1} : Set ℝ).indicator p + ({-1} : Set ℝ).indicator p := by
    funext k
    by_cases ht : k = 1
    · norm_num [ht]
    by_cases ht' : k = -1
    · norm_num [ht']
    simp [p,modes,ht,ht',linear_zero]
  refine ⟨by rw [he]; exact (h _ h₁).add (h _ h₂),?_⟩
  rw [he,integral_add' (h _ h₁) (h _ h₂),integral_indicator (measurableSet_singleton _),
    integral_indicator (measurableSet_singleton _),integral_singleton,integral_singleton,
    potential_real]
  have hkap : 0 ≤ lam s := hl
  simp only [measureReal_def,h₁,h₂,ENNReal.toReal_one,one_smul,p,modes,ite_true,
    show (-1:ℝ) ≠ 1 by norm_num,ite_false,Multilinear.phase,mul_neg,mul_one,one_mul,
    abs_neg,abs_of_nonneg hkap,neg_mul,Complex.ofReal_neg,linear_mirror,pair,symbol]
  exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)

end PotentialSynthesis

end Gsqg.LateLeadingPiece
