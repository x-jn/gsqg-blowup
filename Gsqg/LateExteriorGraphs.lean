module

public import Gsqg.LateExteriorIdentity
public import Gsqg.LateQuadraticLimit
public import Gsqg.ComparisonForcingParts
public import Gsqg.LateLeadingPiece
public import Gsqg.LateTailPiece
public import Gsqg.SourceTailWindows
public import Gsqg.KernelLinearCutoff

@[expose] public section

/-!
# Real graphs in the exterior potential

Recover the complex Fourier inversions, with vanishing imaginary parts,
for the slow trajectory, both travelling waves and the correction. The
Fourier representatives live on the common clock and the physical
formula holds from the actual joining time to the terminal time.
-/

noncomputable section
namespace Gsqg.LateExteriorGraphs

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open VerticalJet (domain Jet coordCLM)
open StarProduct (synth synth_map)
open Mixed (mixed)
open LateExteriorLimit (eval)
open LateExteriorIdentity (face)
open LateQuadraticLimit (Input backward backward_ae)
open GraphIncrement (profile)
open EarlySpectral (Scale Fourier)
open LateSpace (Params)
open StripSourceTransfer (Span)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (clock physical)
open EarlyUniform (rate)
open ComparisonTerminalAssembly (start decomposition)
open ComparisonForcingParts (leading tail weighted Selected Slow leading_output tail_output)
open ComparisonSpectral (Clock WeightedSpace)
open SlowFixedContinuous (retime forget_eq)
open SlowProjection (front project)
open LevelGraph (bands)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

section Eval

variable {F : Front} {R : ℝ} {p : Params}

theorem in_domain (y : both F) : (y:ℝ) ∈ domain F.ε :=
  (SlowProjection.both_eq F).le y.property

theorem in_bands (y : both F) : (y:ℝ) ∈ bands F.ε :=
  (LevelVelocity.both_eq F).le y.property

def read (F : Front) (x : ℝ) (t : Scale R) (y : both F) :=
  (eval x t y).comp (backward (I := Scale R) F)

theorem read_eq (x : ℝ) (t : Scale R) (y : both F) (U : Input (Scale R) F.ε) :
    read F x t y U = profile (synth mixed (fun k => U k t) x) y := by
  let A := (front F 1).toContinuousLinearEquiv.toContinuousLinearMap
  let u := fun k => backward (I := Scale R) F U k t
  have hi : Integrable u mixed := SourceShear.eval_int
    (L1.integrable_coeFn (backward (I := Scale R) F U)) t
  have he : A (synth mixed u x) = synth mixed (fun k => U k t) x := by
    rw [← synth_map A hi]
    apply integral_congr_ae
    filter_upwards [backward_ae (I := Scale R) F U] with k hk
    change _ • front F 1 (backward (I := Scale R) F U k t) = _
    rw [hk,(front F 1).apply_symm_apply]
  rw [read,ContinuousLinearMap.comp_apply,LateExteriorLimit.eval_eq,← he]
  unfold CompositionFirst.part
  rw [synth_map _ hi]
  have h := congrFun (SlowProjection.reindex_rep (SlowProjection.both_eq F)
    (synth mixed u x) 0) y
  rw [Compactness.rep_of_mem _ y.property] at h
  exact h.symm

theorem read_raw {U : Fourier R F.ε} (hi : Integrable U mixed)
    (x : ℝ) (t : Scale R) (y : both F) :
    read F x t y (hi.toL1 U) = profile (synth mixed (fun k => U k t) x) y := by
  rw [read_eq]
  have ha : synth mixed (fun k => hi.toL1 U k t) x = synth mixed (fun k => U k t) x := by
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toL1] with k hk
    simp only [hk]
  rw [ha]

theorem correction (z : LateSpace.Space F p) (x : ℝ) (t : Span p) (y : both F) :
    read F x (p.clamp t) y ((LateSynthesis.integrable z).toL1 (LateSynthesis.U z)) =
      ((profile (synth mixed (LateSynthesis.row z t) x) y).re : ℂ) := by
  rw [read_raw]
  exact Complex.ext rfl (LateSynthesis.real_graph z t x y (in_domain y))

end Eval

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  (w : Waves P he b U D V N)
  (i : a.enlarge.space)
  (r : Scale (Q (a.L 0) (n+1))) (hr : start b i ≤ r.val)

include hr in
theorem leading_eq (x : ℝ) (y : both P) :
    read P x r y (((leading_output w).integrable i).toL1 (leading w i)) =
      ((WaveVarying.ell (w.z i) r x y).re : ℂ) := by
  rw [read_raw]
  have h : (fun k => leading w i k r) = LateLeadingPiece.modesAt (w.z i) r := by
    funext k
    change front P 1 (WaveVarying.modes (fun _ => w.z i (max (start b i) r.val)) 0 k) = _
    rw [max_eq_right hr]
    rfl
  rw [h]
  exact LateLeadingPiece.synthesis _ _ _ _ (in_bands y)

include hr in
theorem tail_eq (x : ℝ) (y : both P) :
    read P x r y (((tail_output w).integrable i).toL1 (tail w i)) =
      ((StripWaveTail.zeta w.tower (L (a.L 0) (n+1)) r x y).re : ℂ) := by
  rw [read_raw]
  have h : (fun k => tail w i k r) =
      EarlyWave.entry (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) r := by
    change EarlyWave.entry (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower)
      (max r.val (start b i)) = _
    rw [max_eq_left hr]
  rw [h]
  exact LateTailPiece.entry_profile w.tower w.large w.positive w.frozen.tail r.property.2 x
    (in_bands y)

variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
    {Z : a.enlarge.space → Clock (time (a.L 0))}
    {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b))

def atTime (b : ComparisonClock.Clock s c₀ lo hi f) (i : a.enlarge.space)
    (r : Scale (Q (a.L 0) (n+1))) : Icc 0 (time (a.L 0)) :=
  SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i r

include hr in
theorem time_eq :
    (atTime b i r).val = physical (b.joining i) (time (a.L 0)) (rate s i) r :=
  LateExteriorIdentity.inverse_eq (fun x => (b.join x).start.le) b.coefficients i r hr

include hy in
theorem slow_eq (x : ℝ) (y : both P) :
    read P x r y ((hs.integrable i).toL1 (weighted Z u b i)) =
      (Y i ((atTime b i r,x),y) : ℂ) := by
  let h : 1 ≤ m + 2 := by omega
  let j := project (p := retime (Z i)) h (u i)
  let t : (retime (Z i)).I := atTime b i r
  have he := SlowRetime.recover (p := retime (Z i)) (v := j) (forget_eq (p := retime (Z i)) j) t x
  have hf := SlowRetime.synthesis (SlowSpectral.density Z h u i)
    (SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i) r x
  rw [read_raw]
  refine (congrArg (fun v => profile v y) (hf.trans he)).trans ?_
  change SlowSymmetry.value (p := retime (Z i)) j t x y = _
  rw [(hy i).graph]
  exact (SlowProjection.value_project (p := retime (Z i)) h (u i) t x y).trans
    ((hy i).result.solution.1.eq t x (in_bands y))

open ComparisonLateOn (params strip Λ)

variable {hf : CriticalBand.Thin a.α P} {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}
  (z : LateSpace.Space P (params data w i))
  (σ : Span (params data w i))

def added (extra : Input (Scale (Q (a.L 0) (n+1))) P.ε) :
    Input (Scale (Q (a.L 0) (n+1))) P.ε :=
  (hs.integrable i).toL1 (weighted Z u b i) +
    ((leading_output w).integrable i).toL1 (leading w i) +
    ((tail_output w).integrable i).toL1 (tail w i) +
    extra

include hy hr in
theorem read_added (extra : Input (Scale (Q (a.L 0) (n+1))) P.ε) (x : ℝ) (y : both P) :
    read P x r y (added w i hs extra) =
      (Y i ((atTime b i r,x),y) : ℂ) + ((WaveVarying.ell (w.z i) r x y).re : ℂ) +
        ((StripWaveTail.zeta w.tower (L (a.L 0) (n+1)) r x y).re : ℂ) +
        read P x r y extra := by
  rw [added,map_add,map_add,map_add,slow_eq i r hy hs,leading_eq w i r hr,tail_eq w i r hr]

def graph : Input (Scale (Q (a.L 0) (n+1))) P.ε :=
  added w i hs ((LateSynthesis.integrable z).toL1 (LateSynthesis.U z))

def current (b : ComparisonClock.Clock s c₀ lo hi f) (i : a.enlarge.space) :=
  physical (b.joining i) (time (a.L 0)) (rate s i)

theorem late_clock :
    clock (time (a.L 0)) (rate s i) (current b i σ) = σ :=
  (b.join i).late.rescale.right σ.property

theorem no_clamp :
    (atTime b i ((params data w i).clamp σ)).val = current b i σ := by
  have h : start b i ≤ ((params data w i).clamp σ).val :=
    le_max_left _ _
  rw [time_eq i _ h,LateExteriorIdentity.clamp_val]
  rfl

include hy in
theorem slow_eval (x : ℝ) (y : both P) :
    read (R := Q (a.L 0) (n+1)) P x ((params data w i).clamp σ) y ((hs.integrable i).toL1 (weighted Z u b i)) =
      (Y i ((current b i σ,x),y) : ℂ) := by
  have h := slow_eq i ((params data w i).clamp σ) hy hs x y
  rw [no_clamp w i σ] at h
  exact h

include hy in
theorem graph_eval (x : ℝ) (y : both P) :
    read (R := Q (a.L 0) (n+1)) P x ((params data w i).clamp σ) y (graph (data := data) (P := P) (a := a) (n := n) w i hs z) =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let t : Scale (Q (a.L 0) (n+1)) := (params data w i).clamp σ
  let extra : Input (Scale (Q (a.L 0) (n+1))) P.ε :=
    (LateSynthesis.integrable z).toL1 (LateSynthesis.U z)
  have h : start b i ≤ t.val := le_max_left _ _
  have hz : read P x t y extra =
      ((profile (synth mixed (LateSynthesis.row z σ) x) y).re : ℂ) := correction z x σ y
  have ht : (atTime b i t).val = current b i σ := no_clamp w i σ
  have hv : t.val = σ := LateExteriorIdentity.clamp_val σ
  refine (read_added w i t h hy hs extra x y).trans ?_
  rw [hz,ht,hv,decomposition,late_clock w i σ]
  simp only [Complex.ofReal_add]

include hy in
theorem graph_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => graph (data := data) (P := P) (a := a) (n := n) w i hs z k ((params data w i).clamp σ)) x) y =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let y' : both P := ⟨y,(SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := Q (a.L 0) (n+1)) x ((params data w i).clamp σ) y' (graph (data := data) w i hs z)).symm.trans
    (graph_eval w i hy hs z σ x y')

include hy in
theorem slow_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => (hs.integrable i).toL1 (weighted Z u b i) k
      ((params data w i).clamp σ)) x) y = (Y i ((current b i σ,x),y) : ℂ) := by
  let y' : both P := ⟨y,(SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := Q (a.L 0) (n+1)) x ((params data w i).clamp σ) y'
    ((hs.integrable i).toL1 (weighted Z u b i))).symm.trans (slow_eval w i hy hs σ x y')

section Travel

open StripSourceTransfer (re faces)
open StripSourceAverage (value)
open StripSourceResidual (wave reindex)

private theorem twice {A B C : Set ℝ} [CompactSpace A] [CompactSpace B] [CompactSpace C]
    (e : A = B) (f : B = C) (g : A = C) (v : Jet A 1) :
    reindex g v = SlowProjection.reindex f 1 (SlowProjection.reindex e 1 v) := by
  subst B C
  rfl

theorem travelling_coeff (t k : ℝ) :
    wave P (SourceTail.travel (w.z i) (L (a.L 0) (n+1)) f
      (StripWaveTail.coeff w.tower) t) k =
      re P.ε (LateLeadingPiece.modesAt (w.z i) t k +
        EarlyWave.entry (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) t k) := by
  have h := SourceTailWindows.actual_input w.tower (w.z i) t k
  rw [LateLeadingPiece.modesAt,EarlyWave.entry,← map_add,← h]
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [wave,Mixed.integers_apply,Mixed.assemble_int]
    exact twice (SlowProjection.both_eq P) (faces P.ε) (KernelProfile.both_eq P) _
  simp [wave,Mixed.assemble,hk]

theorem point_reindex {F : Front} {A : ℝ → Jet (domain F.ε) 1}
    (ha : Integrable A mixed) (x : ℝ) (y : both F) :
    value (fun k => re F.ε (A k)) x (face y) =
      profile (synth mixed A x) y := by
  let J := (re F.ε).toContinuousLinearEquiv.toContinuousLinearMap
  change VerticalJet.coord _ 1 0 (synth mixed (fun k => J (A k)) x) (face y) = _
  rw [synth_map J ha]
  have h := congrFun (SlowProjection.reindex_rep (faces F.ε) (synth mixed A x) 0) (face y)
  rw [Compactness.rep_of_mem _ (face y).property] at h
  exact h

def atoms (t : ℝ) := SourceTail.travel (w.z i) (L (a.L 0) (n+1)) f
    (StripWaveTail.coeff w.tower) t

theorem travelling_integrable {t : ℝ} (ht : t ≤ 0) :
    Integrable (wave P (atoms w i t)) mixed := by
  rw [atoms,funext (travelling_coeff w i t)]
  exact (re P.ε).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    ((LateLeadingPiece.modes_integrable (w.z i) t).add
      (LateTailPiece.entry_integrable w.tower w.large w.positive w.frozen.tail.major ht))

theorem travelling_profile {t : ℝ} (ht : t ≤ 0) (x : ℝ) (y : both P) :
    value (wave P (atoms w i t)) x (face y) =
      ((WaveVarying.ell (w.z i) t x y).re +
        (StripWaveTail.zeta w.tower (L (a.L 0) (n+1)) t x y).re : ℝ) := by
  have hi := LateLeadingPiece.modes_integrable (w.z i) t
  have hj := LateTailPiece.entry_integrable w.tower w.large w.positive w.frozen.tail.major ht
  have hadd (u v : Jet (domain P.ε) 1) :
      profile (u+v) y = profile u y + profile v y := by
    simp only [profile,Compactness.rep_of_mem _ (in_domain y)]
    exact map_add (coordCLM (domain P.ε) 1 0 ⟨y,in_domain y⟩) u v
  have hi' := hi.add hj
  have hsum : synth mixed (LateLeadingPiece.modesAt (w.z i) t +
      EarlyWave.entry (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) t) x =
      synth mixed (LateLeadingPiece.modesAt (w.z i) t) x +
      synth mixed (EarlyWave.entry (L (a.L 0) (n+1)) f (StripWaveTail.coeff w.tower) t) x :=
    KernelLinearCutoff.synth_add hi hj x
  rw [atoms,funext (travelling_coeff w i t)]
  refine (point_reindex hi' x y).trans ?_
  rw [hsum,hadd,
    LateLeadingPiece.synthesis _ _ _ _ (in_bands y),
    LateTailPiece.entry_profile w.tower w.large w.positive w.frozen.tail ht x (in_bands y),
    Complex.ofReal_add]


theorem travelling_real {t : ℝ} (ht : t ≤ 0) (x : ℝ) (y : ModeLeibniz.profile P.ε) :
    value (wave P (atoms w i t)) x y =
      ((value (wave P (atoms w i t)) x y).re : ℂ) := by
  let y' : both P := ⟨y,(KernelProfile.both_eq P).ge y.property⟩
  change value (wave P (atoms w i t)) x (face y') =
    ((value (wave P (atoms w i t)) x (face y')).re : ℂ)
  rw [travelling_profile w i ht,Complex.ofReal_re]

end Travel
end Gsqg.LateExteriorGraphs
