module

public import Gsqg.ComparisonForcingFamily
public import Gsqg.LateLinearPotential
public import Gsqg.LateLeadingPiece
public import Gsqg.LateTailPiece
public import Gsqg.LateQuadraticLimit

@[expose] public section

/-! # Reality and reflection of the four graphs entering st:N

The slow solution is given by a continuous Fourier density, whereas
the three wave terms are atomic. We identify the physical synthesis at
every time, including the constant extensions, before applying Fourier
uniqueness. A countable dense set of times gives a single exceptional
set of frequencies for each path, and neither symmetry drops the zero
atom.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.LateInputsOdd

open Weighted (Front both)
open LateSpace (J)
open EarlySpectral (Fourier Scale)
open LateLinearPotential (Odd)
open LateQuadraticLimit (Input backward backward_ae)
open SlowProjection (front project)
open Mixed (mixed)
open StarProduct (synth synth_injective_ae synth_map)
open LateSourceSymmetry (mirror flip_integrable synth_jet synth_flip)
open WaveSymmetry (sigma)
open WaveKernel (value)
open GraphNegative (jet)
open GraphIncrement (profile)
open VerticalJet (Jet domain)
open LevelGraph (bands)

set_option maxRecDepth 16000
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 150000

section Transfer
variable {F : Front} {I : Set ℝ} [CompactSpace I] {z : ℝ → J F}
    {H : ℝ → C(I,Jet (domain F.ε) 1)}

/-- Frequency uniqueness recovers both jet identities from complex-valued
physical traces on the two closed bands. -/
theorem coefficients (hi : Integrable z mixed)
    (h : ∀ x, ∀ y ∈ both F, conj (value F 1 (synth mixed z x) y) =
      value F 1 (synth mixed z x) y ∧ value F 1 (synth mixed z (-x)) (-y) =
      -value F 1 (synth mixed z x) y) :
    ∀ᵐ k ∂mixed, jet (both F) 1 (z (-k)) = z k ∧ sigma F 1 (z (-k)) = z k := by
  have hr : (fun k => jet (both F) 1 (z (-k))) =ᵐ[mixed] z := by
    apply synth_injective_ae ((jet (both F) 1).integrable_comp (flip_integrable hi)) hi
    funext x
    rw [synth_jet hi]
    apply WaveSymmetry.ext
    intro y hy
    rw [WaveSymmetry.jet_apply]
    exact (h x y hy).1
  have hm : (fun k => mirror F (z (-k))) =ᵐ[mixed] z := by
    apply synth_injective_ae ((mirror F).integrable_comp (flip_integrable hi)) hi
    funext x
    rw [synth_map (mirror F) (flip_integrable hi),synth_flip]
    apply WaveSymmetry.ext
    intro y hy
    change value F 1 (sigma F 1 _) y = _
    rw [WaveSymmetry.sigma_apply,(h x y hy).2,neg_neg]
  exact hr.and hm

theorem at_all_times {X : LateQuadraticLimit.Output I F}
    (h : ∀ t : I, ∀ᵐ k ∂mixed,
      jet (both F) 1 (X (-k) t) = X k t ∧ sigma F 1 (X (-k) t) = X k t) :
    LateLinearPotential.Odd X := by
  rcases isEmpty_or_nonempty I with hI|hI
  · exact Eventually.of_forall fun _ t => isEmptyElim t
  filter_upwards [ae_all_iff.mpr fun n => h (TopologicalSpace.denseSeq I n)] with k hk
  have hr := (TopologicalSpace.denseRange_denseSeq I).equalizer
    ((jet (both F) 1).continuous.comp (X (-k)).continuous) (X k).continuous
    (funext fun n => (hk n).1)
  have hm := (TopologicalSpace.denseRange_denseSeq I).equalizer
    ((mirror F).continuous.comp (X (-k)).continuous) (X k).continuous
    (funext fun n => (hk n).2)
  exact fun t => ⟨congrFun hr t,congrFun hm t⟩

theorem identify (hH : Integrable H mixed) :
    ∀ᵐ k ∂mixed, ∀ s : I, backward (I := I) F (hH.toL1 H) k s = (front F 1).symm (H k s) := by
  filter_upwards [backward_ae F (hH.toL1 H),hH.coeFn_toL1] with k hk he
  intro s
  rw [hk,he]

theorem identify_synthesis (hH : Integrable H mixed) (s : I) (x y : ℝ) :
    value F 1 (synth mixed (fun k => backward (I := I) F (hH.toL1 H) k s) x) y =
      profile (synth mixed (fun k => H k s) x) y := by
  let A := (front F 1).toContinuousLinearEquiv.toContinuousLinearMap
  let u : ℝ → J F := fun k => backward (I := I) F (hH.toL1 H) k s
  have hi : Integrable u mixed := EarlySpectral.evaluated
    (L1.integrable_coeFn (backward (I := I) F (hH.toL1 H))) s
  have he : A (synth mixed u x) = synth mixed (fun k => H k s) x := by
    rw [← synth_map A hi]
    apply integral_congr_ae
    filter_upwards [identify (F := F) hH] with k hk
    change Complex.exp (↑(k*x) * Complex.I) • front F 1
      (backward (I := I) F (hH.toL1 H) k s) = _
    rw [hk,(front F 1).apply_symm_apply]
  rw [← he]
  exact (congrFun (SlowProjection.reindex_rep (SlowProjection.both_eq F)
    (synth mixed u x) 0) y).symm

theorem odd_of_trace (X : LateQuadraticLimit.Output I F)
    (z : I → ℝ → ℝ → ℂ)
    (hs : ∀ s x, ∀ y ∈ both F, value F 1 (synth mixed (fun k => X k s) x) y = z s x y)
    (hz : ∀ s x, ∀ y ∈ both F, conj (z s x y) = z s x y ∧ z s (-x) (-y) = -z s x y) :
    LateLinearPotential.Odd X := by
  refine at_all_times (X := X) ?_
  intro s
  refine coefficients (F := F) (z := fun k => X k s)
    (EarlySpectral.evaluated (L1.integrable_coeFn X) s) ?_
  intro x y hy
  have A := hs s x y hy
  have B := hs s (-x) (-y) ((WaveSymmetry.face F).mpr hy)
  exact ⟨(congrArg (fun r : ℂ => conj r) A).trans ((hz s x y hy).1.trans A.symm),
    B.trans ((hz s x y hy).2.trans (congrArg Neg.neg A.symm))⟩

theorem transferred (hH : Integrable H mixed)
    (z : I → ℝ → ℝ → ℂ)
    (hs : ∀ s x, ∀ y ∈ bands F.ε,
      profile (synth mixed (fun k => H k s) x) y = z s x y)
    (hz : ∀ s x, ∀ y ∈ both F, conj (z s x y) = z s x y ∧ z s (-x) (-y) = -z s x y) :
    LateLinearPotential.Odd (backward (I := I) F (hH.toL1 H)) := by
  exact odd_of_trace (F := F) (I := I) (backward (I := I) F (hH.toL1 H)) z
    (fun s x y hy => (identify_synthesis (F := F) (I := I) hH s x y).trans
      (hs s x y ((LevelVelocity.both_eq F).le hy))) hz

end Transfer

section Cases

open ComparisonForcingRadius (firstPath first first_output)
open ComparisonForcingParts (Slow Selected leading tail weighted nonpos leading_output tail_output)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonTerminalAssembly (start)
open SlowFixedContinuous (retime forget_eq)
open WaveVarying (ell)
open StripWaveTail (zeta)
open StripWave (amplitude)

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}

theorem varying (w : Waves P he b U D V N) (x : a.enlarge.space) :
    LateLinearPotential.Odd (backward (I := Scale (Q (a.L 0) (n+1))) P (((leading_output w).integrable x).toL1 (leading w x))) := by
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode x
  refine transferred (F := P) ((leading_output w).integrable x)
    (fun t => ell (w.z x) (max (start b x) t.val)) ?_ ?_
  · intro t r y hy
    have eq : (fun k => leading w x k t) =
        LateLeadingPiece.modesAt (w.z x) (max (start b x) t.val) := by
      funext k
      change front P 1 (WaveVarying.modes (fun _ => w.z x (max (start b x) t.val)) 0 k) = _
      rfl
    rw [eq]
    exact (LateLeadingPiece.synthesis (w.z x) (max (start b x) t.val) r y hy).trans
      (Complex.conj_eq_iff_re.mp (StripWave.pair_real ..))
  intro t r y hy
  exact hz.symmetry (max (start b x) t.val) ⟨le_max_left _ _,max_le (nonpos b x) t.property.2⟩ r y hy

theorem tower (w : Waves P he b U D V N) (x : a.enlarge.space) :
    LateLinearPotential.Odd (backward (I := Scale (Q (a.L 0) (n+1))) P (((tail_output w).integrable x).toL1 (tail w x))) := by
  refine transferred (F := P) ((tail_output w).integrable x)
    (fun t => zeta w.tower (L (a.L 0) (n+1)) (max t.val (start b x))) ?_ ?_
  · intro t r y hy
    have ht := max_le t.property.2 (nonpos b x)
    exact (LateTailPiece.entry_profile w.tower w.large w.positive w.frozen.tail ht r hy).trans
      (Complex.conj_eq_iff_re.mp (w.frozen.tail.parity _ ht r y).1)
  intro t r y _
  exact w.frozen.tail.parity _ (max_le t.property.2 (nonpos b x)) r y

/-- The frozen first mode has the minus sign of Z₁. Real scaling keeps
the reflection identity of the normalized eigenfunction. -/
theorem first_symmetry (w : Waves P he b U D V N) (t : ℝ) :
    WavePhase.Symmetric P (firstPath w t) := by
  have hs : WavePhase.Symmetric P (WaveAssembly.seed w.g 1) := by
    rw [← w.frozen.lifts 0]
    exact WavePhase.lift_symmetry P (w.tower.lift 0) w.frozen.symmetry
  intro y hy
  have he := hs y hy
  simp only [← StripWave.evalJet_apply] at he
  simp only [← StripWave.evalJet_apply,firstPath,map_neg,map_smul,Complex.real_smul,
    he,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]

theorem frozen (w : Waves P he b U D V N) (x : a.enlarge.space) :
    LateLinearPotential.Odd (backward (I := Scale (Q (a.L 0) (n+1))) P (((first_output w).integrable x).toL1 (first w x))) := by
  refine transferred (F := P) ((first_output w).integrable x)
    (fun t => ell (firstPath w) (max (start b x) t.val)) ?_ ?_
  · intro t r y hy
    have eq : (fun k => first w x k t) =
        LateLeadingPiece.modesAt (firstPath w) (max (start b x) t.val) := by
      funext k
      change front P 1 (WaveVarying.modes (fun _ => firstPath w (max (start b x) t.val)) 0 k) = _
      rfl
    rw [eq]
    exact (LateLeadingPiece.synthesis (firstPath w) (max (start b x) t.val) r y hy).trans
      (Complex.conj_eq_iff_re.mp (StripWave.pair_real ..))
  intro t r y hy
  exact ⟨StripWave.pair_real ..,StripWave.pair_odd_at _ _ _ (first_symmetry w _ y hy)⟩

def read (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :=
  SlowRetime.path b.coefficients.change (fun y => (b.join y).start.le) x

def reduced (Z : a.enlarge.space → Clock (time (a.L 0)))
    (u : a.enlarge.space → WeightedSpace P m (time (a.L 0))) (x : a.enlarge.space) :=
  project (p := retime (Z x)) (show 1 ≤ m+2 by omega) (u x)

theorem slow_profile (x : a.enlarge.space) (t : Scale (Q (a.L 0) (n+1))) (r y : ℝ) :
    profile (synth mixed (fun k => weighted Z u b x k t) r) y =
      SlowSymmetry.value (reduced Z u x) (read b x t) r y := by
  let H := reduced Z u x
  have h := SlowRetime.recover (v := H) (forget_eq H) (read b x t) r
  exact congrArg (fun U => profile U y)
    ((SlowRetime.synthesis (SlowFixedContinuous.forget H) (read b x) t r).trans h)

theorem slow (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b)) (x : a.enlarge.space) :
    LateLinearPotential.Odd (backward (I := Scale (Q (a.L 0) (n+1))) P ((hs.integrable x).toL1 (weighted Z u b x))) := by
  have hv : SlowSymmetry.Valid (reduced Z u x) :=
    SlowProjection.valid_project _ (hy x).result.solution.1
  refine transferred (F := P) (hs.integrable x)
    (fun t => SlowSymmetry.value (reduced Z u x) (read b x t))
    (fun t r y _ => slow_profile x t r y) ?_
  intro t r y hy
  have h := hv (read b x t) r y ((LevelVelocity.both_eq P).le hy)
  exact ⟨Complex.conj_eq_iff_im.mpr h.1,h.2⟩

/-- The original slow graph on the fixed clock interval, with no atom
at any integer. The same full-measure set works for the full path. -/
theorem slow_rows (hs : Slow (P := P) b Y (weighted Z u b)) (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Scale (Q (a.L 0) (n+1)),
      backward (I := Scale (Q (a.L 0) (n+1))) P ((hs.integrable x).toL1 (weighted Z u b x)) k t =
        (front P 1).symm (Mixed.ofDensity (fun r => SlowStrip.Scales.Symbol.raw
          (reduced Z u x) r (read b x t)) k) := by
  have hi := identify (F := P) (hs.integrable x)
  rw [Mixed.ae_mixed_iff] at hi ⊢
  constructor
  · let H := reduced Z u x
    filter_upwards [hi.1, (countable_range Mixed.integers).ae_notMem volume,
      SlowRetime.values (SlowFixedContinuous.forget H) (read b x),
      forget_eq H] with k hk hm hv hr
    intro t
    rw [hk,Mixed.ofDensity,Mixed.assemble,dite_eq_right hm]
    exact congrArg ((front P 1).symm) ((hv t).trans (hr (read b x t)))
  intro j t
  simp only [hi.2 j,hs.atoms x,Mixed.ofDensity_int,zero_apply]

theorem ell_rows (w : Waves P he b U D V N) (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Scale (Q (a.L 0) (n+1)),
      backward (I := Scale (Q (a.L 0) (n+1))) P (((leading_output w).integrable x).toL1 (leading w x)) k t =
        WaveVarying.modes (w.z x) (max (start b x) t.val) k := by
  filter_upwards [identify (F := P) ((leading_output w).integrable x)] with k hk
  intro t
  exact (hk t).trans ((front P 1).symm_apply_apply _)

theorem tail_rows (w : Waves P he b U D V N) (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Scale (Q (a.L 0) (n+1)),
      backward (I := Scale (Q (a.L 0) (n+1))) P (((tail_output w).integrable x).toL1 (tail w x)) k t =
        StripWaveAssembly.mode (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower)
          (max t.val (start b x)) k := by
  filter_upwards [identify (F := P) ((tail_output w).integrable x)] with k hk
  intro t
  exact (hk t).trans ((front P 1).symm_apply_apply _)

theorem first_rows (w : Waves P he b U D V N) (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Scale (Q (a.L 0) (n+1)),
      backward (I := Scale (Q (a.L 0) (n+1))) P (((first_output w).integrable x).toL1 (first w x)) k t =
        WaveVarying.modes (firstPath w) (max (start b x) t.val) k := by
  filter_upwards [identify (F := P) ((first_output w).integrable x)] with k hk
  intro t
  exact (hk t).trans ((front P 1).symm_apply_apply _)

/-- Both Fourier symmetries simultaneously for the four actual input
graphs. The two exterior fields in the same background obey different
(even) reflection laws. -/
theorem assigned (w : Waves P he b U D V N) (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : LateExteriorSpectrum.Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    (x : a.enlarge.space) :
    let h := ComparisonForcingFamily.assigned w hs J x
    let back := backward (I := Scale (Q (a.L 0) (n+1))) P
    LateLinearPotential.Odd (back h.slow) ∧ LateLinearPotential.Odd (back h.ell) ∧
      LateLinearPotential.Odd (back h.tail) ∧ LateLinearPotential.Odd (back h.first) :=
  ⟨slow hy hs x,varying w x,tower w x,frozen w x⟩

theorem slow_ae (w : Waves P he b U D V N)
    (hs : Slow (P := P) b Y (weighted Z u b))
    (J : LateExteriorSpectrum.Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α)
    (x : a.enlarge.space) :
    ∀ᵐ k ∂mixed, ∀ t : Scale (Q (a.L 0) (n+1)),
      backward (I := Scale (Q (a.L 0) (n+1))) P
        (ComparisonForcingFamily.assigned w hs J x).slow k t =
        (front P 1).symm (Mixed.ofDensity (fun r => SlowStrip.Scales.Symbol.raw
          (reduced Z u x) r (read b x t)) k) :=
  slow_rows hs x

end Cases

end Gsqg.LateInputsOdd
