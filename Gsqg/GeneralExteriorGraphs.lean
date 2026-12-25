module

public import Gsqg.GeneralExteriorIdentity
public import Gsqg.GeneralEarlyModes
public import Gsqg.GeneralSlowPath
public import Gsqg.LateExteriorGraphs

@[expose] public section

/-!
# Reconstructing the graph arguments of the exterior source

The smooth background uses the inverse clock of each independent
datum. On the actual time slab, both of the extended waves and the
correction are read at the same time as this slow background. We also
identify the two real travelling contributions on the atomic grid.
-/

noncomputable section
namespace Gsqg.GeneralExteriorGraphs

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
open Weighted (Front both)
open VerticalJet (domain Jet coordCLM)
open StarProduct (synth)
open Mixed (mixed)
open LateExteriorGraphs (read read_eq read_raw in_domain in_bands correction point_reindex)
open LateExteriorIdentity (face)
open LateQuadraticLimit (Input)
open GraphIncrement (profile)
open EarlySpectral (Scale)
open StripSourceTransfer (Span)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves start decomposition params)
open GeneralSlowPath (Family)
open ComparisonLateOn (Λ)
open TimeChange (clock physical)
open SlowFixedContinuous (retime forget_eq)
open SlowProjection (front project)

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000

variable {s : Params} {lo hi f U D V N K : ℝ} {m : ℕ}
  {P : Front} {he : P.ε ≤ 1/10} {b : Clock s lo hi f}
  (w : Waves P he b U D V N)
  (i : GeneralInputs.Datum s)
  (r : Scale s.Q) (hr : start b i ≤ r.val)

include hr in
theorem leading_eq (x : ℝ) (y : both P) :
    read P x r y ((w.leading_part.integrable i).toL1 (w.leading i)) =
      ((WaveVarying.ell (w.z i) r x y).re : ℂ) := by
  rw [read_raw]
  have h : (fun k => w.leading i k r) = LateLeadingPiece.modesAt (w.z i) r := by
    funext k
    change front P 1 (WaveVarying.modes (fun _ => w.z i (max (start b i) r.val)) 0 k) = _
    rw [max_eq_right hr]
    rfl
  rw [h]
  exact LateLeadingPiece.synthesis _ _ _ _ (in_bands y)

include hr in
theorem tail_eq (x : ℝ) (y : both P) :
    read P x r y ((w.tail_part.integrable i).toL1 (w.tail i)) =
      ((StripWaveTail.zeta w.tower s.L r x y).re : ℂ) := by
  rw [read_raw]
  have h : (fun k => w.tail i k r) =
      EarlyWave.entry s.L f (StripWaveTail.coeff w.tower) r := by
    change EarlyWave.entry s.L f (StripWaveTail.coeff w.tower)
      (max r.val (start b i)) = _
    rw [max_eq_left hr]
  rw [h]
  exact LateTailPiece.entry_profile w.tower w.large w.positive w.frozen.tail r.property.2 x
    (in_bands y)

variable {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ} (hy : Family P m K b Y)

def atTime (b : Clock s lo hi f) (i : GeneralInputs.Datum s)
    (r : Scale s.Q) : Icc 0 s.T :=
  SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i r

include hr in
theorem time_eq :
    (atTime b i r).val = physical (b.joining i) s.T (rate i) r :=
  GeneralExteriorIdentity.inverse_eq b b.coefficients i r hr

theorem slow_eq (x : ℝ) (y : both P) :
    read P x r y ((hy.spectrum.represents.member i).toL1 (hy.fb i)) =
      (Y i ((atTime b i r,x),y) : ℂ) := by
  let h : 1 ≤ m + 2 := by omega
  let j := project (p := retime (hy.p i)) h (hy.u i)
  let t : (retime (hy.p i)).I := atTime b i r
  have he := SlowRetime.recover (p := retime (hy.p i)) (v := j) (forget_eq (p := retime (hy.p i)) j) t x
  have hf := SlowRetime.synthesis (SlowSpectral.density hy.p h hy.u i)
    (SlowRetime.path b.coefficients.change (fun x => (b.join x).start.le) i) r x
  rw [read_raw]
  refine (congrArg (fun v => profile v y) (hf.trans he)).trans ?_
  change SlowSymmetry.value (p := retime (hy.p i)) j t x y = _
  rw [(hy.witness i).graph]
  exact (SlowProjection.value_project (p := retime (hy.p i)) h (hy.u i) t x y).trans
    ((hy.witness i).result.solution.1.eq t x (in_bands y))

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α P} {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {data : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  (z : LateSpace.Space P (params data w i))
  (σ : Span (params data w i))

def added (extra : Input (Scale s.Q) P.ε) :
    Input (Scale s.Q) P.ε :=
  (hy.spectrum.represents.member i).toL1 (hy.fb i) +
    (w.leading_part.integrable i).toL1 (w.leading i) +
    (w.tail_part.integrable i).toL1 (w.tail i) +
    extra

include hr in
theorem read_added (extra : Input (Scale s.Q) P.ε) (x : ℝ) (y : both P) :
    read P x r y (added w i hy extra) =
      (Y i ((atTime b i r,x),y) : ℂ) + ((WaveVarying.ell (w.z i) r x y).re : ℂ) +
        ((StripWaveTail.zeta w.tower s.L r x y).re : ℂ) +
        read P x r y extra := by
  rw [added,map_add,map_add,map_add,slow_eq i r hy,leading_eq w i r hr,tail_eq w i r hr]

def graph : Input (Scale s.Q) P.ε :=
  added w i hy ((LateSynthesis.integrable z).toL1 (LateSynthesis.U z))

def current (b : Clock s lo hi f) (i : GeneralInputs.Datum s) :=
  physical (b.joining i) s.T (rate i)

theorem late_clock :
    clock s.T (rate i) (current b i σ) = σ :=
  (b.join i).late.rescale.right σ.property

theorem no_clamp :
    (atTime b i ((params data w i).clamp σ)).val = current b i σ := by
  have h : start b i ≤ ((params data w i).clamp σ).val :=
    le_max_left _ _
  rw [time_eq i _ h,LateExteriorIdentity.clamp_val]
  rfl

theorem slow_eval (x : ℝ) (y : both P) :
    read (R := s.Q) P x ((params data w i).clamp σ) y ((hy.spectrum.represents.member i).toL1 (hy.fb i)) =
      (Y i ((current b i σ,x),y) : ℂ) := by
  have h := slow_eq i ((params data w i).clamp σ) hy x y
  rw [no_clamp w i σ] at h
  exact h

theorem graph_eval (x : ℝ) (y : both P) :
    read (R := s.Q) P x ((params data w i).clamp σ) y (graph (data := data) (P := P) (s := s) w i hy z) =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let t : Scale s.Q := (params data w i).clamp σ
  let extra : Input (Scale s.Q) P.ε :=
    (LateSynthesis.integrable z).toL1 (LateSynthesis.U z)
  have h : start b i ≤ t.val := le_max_left _ _
  have hz : read P x t y extra =
      ((profile (synth mixed (LateSynthesis.row z σ) x) y).re : ℂ) := correction z x σ y
  have ht : (atTime b i t).val = current b i σ := no_clamp w i σ
  have hv : t.val = σ := LateExteriorIdentity.clamp_val σ
  refine (read_added w i t h hy extra x y).trans ?_
  rw [hz,ht,hv,decomposition,late_clock w i σ]
  simp only [Complex.ofReal_add]

theorem graph_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => graph (data := data) (P := P) (s := s) w i hy z k ((params data w i).clamp σ)) x) y =
      (decomposition w i (Y i) z (current b i σ) x y : ℂ) := by
  let y' : both P := ⟨y,(SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := s.Q) x ((params data w i).clamp σ) y' (graph (data := data) w i hy z)).symm.trans
    (graph_eval w i hy z σ x y')

theorem slow_synth (x : ℝ) (y : ℝ) (hy' : y ∈ domain P.ε) :
    profile (synth mixed (fun k => (hy.spectrum.represents.member i).toL1 (hy.fb i) k
      ((params data w i).clamp σ)) x) y = (Y i ((current b i σ,x),y) : ℂ) := by
  let y' : both P := ⟨y,(SlowProjection.both_eq P).ge hy'⟩
  exact (read_eq (R := s.Q) x ((params data w i).clamp σ) y'
    ((hy.spectrum.represents.member i).toL1 (hy.fb i))).symm.trans (slow_eval w i hy σ x y')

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
    wave P (SourceTail.travel (w.z i) s.L f
      (StripWaveTail.coeff w.tower) t) k =
      re P.ε (LateLeadingPiece.modesAt (w.z i) t k +
        EarlyWave.entry s.L f (StripWaveTail.coeff w.tower) t k) := by
  have h := SourceTailWindows.actual_input w.tower (w.z i) t k
  rw [LateLeadingPiece.modesAt,EarlyWave.entry,← map_add,← h]
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [wave,Mixed.integers_apply,Mixed.assemble_int]
    exact twice (SlowProjection.both_eq P) (faces P.ε) (KernelProfile.both_eq P) _
  simp [wave,Mixed.assemble,hk]

def atoms (t : ℝ) := SourceTail.travel (w.z i) s.L f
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
        (StripWaveTail.zeta w.tower s.L t x y).re : ℝ) := by
  have hi := LateLeadingPiece.modes_integrable (w.z i) t
  have hj := LateTailPiece.entry_integrable w.tower w.large w.positive w.frozen.tail.major ht
  have hadd (u v : Jet (domain P.ε) 1) :
      profile (u+v) y = profile u y + profile v y := by
    simp only [profile,Compactness.rep_of_mem _ (in_domain y)]
    exact map_add (coordCLM (domain P.ε) 1 0 ⟨y,in_domain y⟩) u v
  have hi' := hi.add hj
  have hsum : synth mixed (LateLeadingPiece.modesAt (w.z i) t +
      EarlyWave.entry s.L f (StripWaveTail.coeff w.tower) t) x =
      synth mixed (LateLeadingPiece.modesAt (w.z i) t) x +
      synth mixed (EarlyWave.entry s.L f (StripWaveTail.coeff w.tower) t) x :=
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

end Gsqg.GeneralExteriorGraphs
