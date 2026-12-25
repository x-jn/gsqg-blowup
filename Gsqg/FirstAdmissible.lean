module

public import Gsqg.FirstGraphInitial
public import Gsqg.FirstGraphEquation
public import Gsqg.FirstWaveInitial
public import Gsqg.FirstWaveGrid
public import Gsqg.FirstGraphTime

@[expose] public section

/-!
# Reading the first-strip graph in st:S1

Read the analytic horizontal synthesis as a real graph on the closed
physical slab. Time is shifted by T but the horizontal variable is still
x, before the change x = λ_f X in the reconstruction of W.
-/

noncomputable section
open Set MeasureTheory
open scoped Gsqg.GraphFront Real ContDiff
namespace Gsqg.FirstAdmissible

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

open Weighted (Front both)
open GraphEnergy (toFun)
open VerticalJet (Jet)
open LevelGraph (shape bands)
open SlowProfile (sheet get get_eq get_bound get_deriv)

abbrev Series (F : Front) := ℕ → ℝ → ℝ → Jet (both F) 1

structure Regular (F : Front) (T : ℝ) (g : Series F) (dg : ℝ → ℝ → Jet (both F) 1) :
    Prop where
  cont (n : ℕ) : ContinuousOn (fun p : ℝ × ℝ => g n p.1 p.2) (Icc (-T) 0 ×ˢ univ)
  hor (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-T) 0) (x : ℝ) :
    HasDerivAt (g n t) (g (n+1) t x) x
  time (t : ℝ) (ht : t ∈ Icc (-T) 0) (x : ℝ) :
    HasDerivWithinAt (fun r => g 0 r x) (dg t x) (Icc (-T) 0) t
  dt : ContinuousOn (fun p : ℝ × ℝ => dg p.1 p.2) (Icc (-T) 0 ×ˢ univ)

variable {F : Front} {T : ℝ} {g : Series F} {dg : ℝ → ℝ → Jet (both F) 1}

def field (T : ℝ) (g : Series F) (p : LevelGraph.Point) :=
  (toFun F 1 (g 0 (p.1.1 - T) p.1.2) p.2).re

theorem shift {t : ℝ} (ht : t ∈ Icc 0 T) : t-T ∈ Icc (-T) 0 :=
  ⟨by linarith [ht.1], sub_nonpos.mpr ht.2⟩

theorem at_shift (g : Series F) (T s x y : ℝ) :
    field T g ((s+T,x),y) = (toFun F 1 (g 0 s x) y).re := by
  simp only [field,add_sub_cancel_right]

theorem at_zero (g : Series F) (T x y : ℝ) :
    field T g ((0,x),y) = (toFun F 1 (g 0 (-T) x) y).re := by
  simp only [field,zero_sub]

theorem get_zero (u : Jet (both F) 1) (y : ℝ) :
    get (both F) 1 0 y u = (toFun F 1 u y).re := by
  rw [get_eq,VerticalJet.component_eq _ _ (Nat.zero_le 1)]
  rfl

theorem as_sheet :
    field T g = sheet 0 (fun p : ℝ × ℝ => g 0 (p.1-T) p.2) := by
  funext p
  exact (get_zero _ _).symm

theorem shifted_time (h : Regular F T g dg) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun u => g 0 (u-T) x) (dg (t-T) x) (Icc 0 T) t := by
  have hd := (h.time _ (shift ht) x).scomp t (h := fun u : ℝ => u-T) (s := Icc 0 T)
    ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt
    (fun _ hs => shift hs)
  simpa only [Function.comp_def,one_smul] using hd

theorem time_deriv (h : Regular F T g dg) (t : ℝ) (ht : t ∈ Icc 0 T) (x y : ℝ) :
    HasDerivWithinAt (fun u => field T g ((u,x),y)) (toFun F 1 (dg (t-T) x) y).re
      (Icc 0 T) t := by
  rw [as_sheet,← get_zero]
  exact (get (both F) 1 0 y).hasFDerivAt.comp_hasDerivWithinAt t (shifted_time h t ht x)

theorem horizontal_deriv (h : Regular F T g dg) (t : ℝ) (ht : t ∈ Icc 0 T) (x y : ℝ) :
    HasDerivAt (fun z => field T g ((t,z),y)) (toFun F 1 (g 1 (t-T) x) y).re x := by
  rw [as_sheet,← get_zero]
  exact (get (both F) 1 0 y).hasFDerivAt.comp_hasDerivAt x (h.hor 0 _ (shift ht) x)

theorem horizontal (h : Regular F T g dg) (t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ) (n : ℕ) :
    iteratedDeriv n (fun z => field T g ((t,z),y)) =
      fun z => (toFun F 1 (g n (t-T) z) y).re := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    simp_rw [← get_zero]
    exact ((get (both F) 1 0 y).hasFDerivAt.comp_hasDerivAt x
      (h.hor n _ (shift ht) x)).deriv

/-- Extend both derivative fields constantly at the time endpoints.
Only relative derivatives of the graph itself are used. -/
theorem joint (hT : 0 < T) (h : Regular F T g dg) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => g 0 (z.1-T) z.2) (Icc 0 T ×ˢ univ) := by
  let r (t : ℝ) := min 0 (max (-T) (t-T))
  have hr (t : ℝ) : r t ∈ Icc (-T) 0 :=
    ⟨le_min (neg_nonpos.mpr hT.le) (le_max_left _ _), min_le_left _ _⟩
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : r t = t-T := by
    unfold r
    rw [max_eq_right (shift ht).1,min_eq_right (shift ht).2]
  have hc : Continuous (fun z : ℝ × ℝ => (r z.1,z.2)) := by unfold r; fun_prop
  exact SlowSynthesis.joint hT (F := fun t => g 0 (t-T))
    (A := fun t => dg (r t)) (B := fun t => g 1 (r t))
    (h.dt.comp_continuous hc (fun z => ⟨hr z.1,trivial⟩))
    ((h.cont 1).comp_continuous hc (fun z => ⟨hr z.1,trivial⟩))
    (fun t ht x => by rw [he t ht]; exact shifted_time h t ht x)
    (fun t ht x => by rw [he t ht]; exact h.hor 0 _ (shift ht) x)

theorem smooth (hT : 0 < T) (h : Regular F T g dg) :
    ContDiffOn ℝ 1 (field T g) (shape (Icc 0 T) (bands F.ε)) := by
  rw [as_sheet,← LevelVelocity.both_eq]
  exact SlowProfile.sheet_one (GraphFront.both_local F) (GraphFront.unique_diff F)
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (j := 0) zero_lt_one (joint hT h)

theorem vertical (hT : 0 < T) (h : Regular F T g dg)
    (w : LevelGraph.Point) (hw : w ∈ shape (Icc 0 T) (bands F.ε)) :
    fderivWithin ℝ (field T g) (shape (Icc 0 T) (bands F.ε)) w ((0,0),1) =
      get (both F) 1 1 w.2 (g 0 (w.1.1-T) w.1.2) := by
  rcases w with ⟨⟨t,x⟩,y⟩
  have hd := ((smooth hT h).differentiableOn one_ne_zero _ hw).hasFDerivWithinAt.comp_hasDerivWithinAt
    (s := bands F.ε) y
    (((hasDerivAt_const y (t,x)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
    (fun _ hu => ⟨hw.1,hu⟩)
  have hy : y ∈ both F := by rw [LevelVelocity.both_eq]; exact hw.2
  have hv : HasDerivWithinAt (fun z => field T g ((t,x),z))
      (get (both F) 1 1 y (g 0 (t-T) x)) (bands F.ε) y := by
    rw [as_sheet,← LevelVelocity.both_eq]
    exact get_deriv (GraphFront.both_local F) (j := 0) zero_lt_one (g 0 (t-T) x) hy
  have hu := LevelGraph.unique_bands F.small.1 y hw.2
  exact (hd.derivWithin hu).symm.trans (hv.derivWithin hu)

theorem bounds (hT : 0 < T) (h : Regular F T g dg)
    (w : LevelGraph.Point) (hw : w ∈ shape (Icc 0 T) (bands F.ε)) :
    |field T g w| ≤ ‖g 0 (w.1.1-T) w.1.2‖ ∧
    ‖fderivWithin ℝ (field T g) (shape (Icc 0 T) (bands F.ε)) w ((0,0),1)‖ ≤
      ‖g 0 (w.1.1-T) w.1.2‖ := by
  have hy : w.2 ∈ both F := by rw [LevelVelocity.both_eq]; exact hw.2
  rw [vertical hT h w hw,Real.norm_eq_abs,as_sheet]
  exact ⟨get_bound _ _ hy,get_bound _ _ hy⟩

theorem quarter (hT : 0 < T) (h : Regular F T g dg)
    (hb : ∀ s ∈ Icc (-T) 0, ∀ x, ‖g 0 s x‖ ≤ 1/32)
    (w : LevelGraph.Point) (hw : w ∈ shape (Icc 0 T) (bands F.ε)) :
    |field T g w| + ‖fderivWithin ℝ (field T g) (shape (Icc 0 T) (bands F.ε))
      w ((0,0),1)‖ ≤ 1/4 := by
  obtain ⟨h₁,h₂⟩ := bounds hT h w hw
  linarith [hb _ (shift hw.1.1) w.1.2]

theorem admissible (he : F.ε ≤ 1/10) (hT : 0 < T) (h : Regular F T g dg)
    (hb : ∀ s ∈ Icc (-T) 0, ∀ x, ‖g 0 s x‖ ≤ 1/32) :
    LevelGraph.Admissible F.ε (Icc 0 T) (Weighted.p F) (field T g) :=
  ⟨F.small.1,he,(LevelVelocity.smooth_p F).continuous,Weighted.p_odd F,
   LevelVelocity.support_p F,smooth hT h,
   fun w hw => (bounds hT h w hw).1.trans (hb _ (shift hw.1.1) _),
   fun w hw => (bounds hT h w hw).2.trans (hb _ (shift hw.1.1) _)⟩


section Lattice

open FirstRemainder (Scale)
open FirstMass (Family)
open FirstLinear (freq)
open FirstGraphEquation (graph)
open StripWave (amplitude)
open WaveResolvent (Space)
open WaveCoefficients (Coeff)
open Multilinear (phase)
open scoped ComplexConjugate

variable {s : Scale} {u v : Family F} {t x y : ℝ}

/-- The integer wave is inserted only at multiples of the grid size. -/
def wave (s : Scale) (Z : Coeff (Space F 1)) : Family F := fun j t =>
  FirstWaveGrid.extend (WaveSummation.series Z (amplitude s.L s.l t)) (freq s.m j)

def synthesis (s : Scale) (u : Family F) : Series F := fun n => graph s n u

def actual (s : Scale) (u : Family F) := field s.T (synthesis s u)

theorem actual_eq (s : Scale) (u : Family F) (t x y : ℝ) :
    actual s u ((t,x),y) = FirstGraphEquation.Z s u ((t-s.T,x),y) := by
  simp only [actual,field,synthesis,FirstGraphEquation.Z,StripWave.evalJet_apply]

theorem series_eq (hy : y ∈ both F) (hu : Summable fun j => ‖u j (t-s.T)‖) (x : ℝ) :
    actual s u ((t,x),y) =
      (∑' j, phase (freq s.m j*x) * toFun F 1 (u j (t-s.T)) y).re := by
  rw [actual_eq]
  simp only [FirstGraphEquation.Z,FirstGraphEquation.eval_graph hy hu,StripWave.evalJet_apply]

theorem split (hu : Summable fun j => ‖u j (t-s.T)‖)
    (hv : Summable fun j => ‖v j (t-s.T)‖) (x y : ℝ) :
    actual s (u+v) ((t,x),y) = actual s u ((t,x),y) + actual s v ((t,x),y) := by
  have hh (f : Family F) (hf : Summable fun j => ‖f j (t-s.T)‖) :
      Summable fun j => phase (freq s.m j*x) • f j (t-s.T) :=
    hf.of_norm_bounded (by intro j; rw [norm_smul,Multilinear.norm_phase,one_mul])
  simp only [actual_eq,FirstGraphEquation.Z,graph,pow_zero,mul_one,Pi.add_apply,smul_add]
  rw [(hh _ hu).tsum_add (hh _ hv),map_add,Complex.add_re]

theorem period (s : Scale) (u : Family F) (t : ℝ) (_ht : t ∈ Icc 0 s.T)
    (x y : ℝ) (_hy : y ∈ bands F.ε) :
    actual s u ((t,x+s.l*(2*π/(s.l/s.m))),y) = actual s u ((t,x),y) := by
  have hl := s.weight
  have hp (j : ℤ) :
      phase (freq s.m j * (x+s.l*(2*π/(s.l/s.m)))) = phase (freq s.m j*x) := by
    have he : x+s.l*(2*π/(s.l/s.m)) = s.l * (x/s.l+2*π/(s.l/s.m)) := by field_simp
    rw [he,← FirstGraphInitial.phase]
    have h := FirstMultiplier.lattice s.grid hl (-j) (x/s.l)
    change FirstMultiplier.phase (FirstGraphInitial.shift s.l s.m j)
      (x/s.l+2*π/(s.l/s.m)) = FirstMultiplier.phase (FirstGraphInitial.shift s.l s.m j) (x/s.l) at h
    rw [h,FirstGraphInitial.phase,mul_div_cancel₀ _ hl.ne']
  simp only [actual,field,synthesis,graph,hp]

/-- Recover oddness from the selected remainder, including the zero mode. -/
theorem remainder_odd (hu : FirstMass.Admissible s.L s.l s.m u)
    (t : ℝ) (ht : t ∈ Icc 0 s.T) (x y : ℝ) :
    actual s u ((t,-x),-y) = -actual s u ((t,x),y) := by
  let X : s.I → FirstParity.Coeff F := fun τ =>
    Function.extend (Mixed.firstGrid s.m s.grid) (fun j => u j τ) 0
  have he (τ : s.I) (j : ℤ) : X τ (freq s.m j) = u j τ := by
    change X τ (Mixed.firstGrid s.m s.grid j) = _
    exact (Mixed.firstGrid s.m s.grid).injective.extend_apply _ _ _
  let τ : s.I := ⟨t-s.T,shift ht⟩
  have hx := FirstParity.admissible (X := X) s.grid hu he
  have hi : Integrable (X τ) (Mixed.first s.m s.grid) := by
    rw [Mixed.first,Mixed.integrable_atoms_iff]
    change Summable fun j => ‖X τ (freq s.m j)‖
    simp_rw [he]
    exact FirstGraphTime.coefficients hu τ
  have h := hx.field_odd τ hi x y
  simp only [FirstParity.field,FirstGraphTime.graph_synth hi τ (he τ)] at h
  simp only [actual,field,synthesis,graph,pow_zero,mul_one]
  exact (congrArg Complex.re h).trans (Complex.neg_re _)

theorem initial_remainder (hu : FirstMass.Admissible s.L s.l s.m u) (x : ℝ)
    (hy : y ∈ bands F.ε) :
    actual s u ((0,s.l*x),y) = FirstGraphInitial.graph s.l s.T s.m u (x,y) := by
  have hm : Summable fun j => ‖u j (0-s.T)‖ :=
    FirstGraphTime.coefficients hu ⟨_,shift (left_mem_Icc.mpr s.time.le)⟩
  rw [series_eq ((LevelVelocity.both_eq F).ge hy) hm,zero_sub]
  rfl

variable {α R C : ℝ} {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1}
    {E : Space F 0} {M : ℕ → ℝ}

theorem radius (hR : 2 * StripWave.terminal s.L ≤ R) (ht : t ∈ s.I) :
    amplitude s.L s.l t ∈ Icc 0 R := by
  have h := StripWave.amplitude_pos s.pos s.l t
  exact ⟨h.le,by linarith [StripWave.amplitude_le s.pos s.weight ht.2]⟩

variable (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E)
    (hb : WaveResolvent.Bounds F ha h1 s.l s.μ C M)
    (hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0))
    (hR : 2 * StripWave.terminal s.L ≤ R)

include hb hv hR in
theorem wave_sum (ht : t ∈ s.I) : Summable fun j => ‖wave s (V.Z 0) j t‖ := by
  have hr := radius hR ht
  have h : Summable (fun k => ‖WaveSummation.series (V.Z 0) (amplitude s.L s.l t) k‖) := by
    have hm := FirstWaveInitial.charge_summable s.weight.le hr.1
      (show 2*amplitude s.L s.l t ≤ R by
        linarith [StripWave.amplitude_le s.pos s.weight ht.2])
      (V.support hb 0) (hv.coefficients.weight_sum R ⟨hr.1.trans hr.2,le_rfl⟩).1 0
    exact hm.congr (fun k => by simp only [FirstWaveInitial.charge,pow_zero,one_mul])
  have hi := (FirstWaveGrid.integrable_iff s.grid _).mpr h
  rw [Mixed.first,Mixed.integrable_atoms_iff] at hi
  exact hi


include hb hv hR in
theorem wave_eq (ht : t ∈ Icc 0 s.T) (x : ℝ) (hy : y ∈ VerticalJet.domain F.ε) :
    actual s (wave s (V.Z 0)) ((t,x),y) =
      (WavePhysical.wave (V.Z 0) (amplitude s.L s.l (t-s.T)) x ⟨y,hy⟩).re := by
  have hy' : y ∈ both F := (WavePhysical.faces (F := F)).ge hy
  rw [series_eq hy' (wave_sum V hb hv hR (shift ht))]
  let W := WaveSummation.series (V.Z 0) (amplitude s.L s.l (t-s.T))
  let f (k : ℝ) := phase (k*x) * toFun F 1 (FirstWaveGrid.extend W k) y
  have hz (k : ℝ) (hk : k ∉ range Mixed.integers) : f k = 0 := by
    simp only [f,FirstWaveGrid.extend_out W hk,← FirstParity.sensor_apply,map_zero,mul_zero]
  apply congrArg Complex.re
  refine (FirstWaveGrid.tsum_grid s.grid hz).trans ?_
  apply tsum_congr
  intro k
  simp only [f,FirstWaveGrid.extend_int,WavePhysical.eval_eq]
  rfl

include hb hv hR in
theorem wave_odd (hs : WavePhase.Symmetric F E) (ht : t ∈ Icc 0 s.T)
    (x : ℝ) (hy : y ∈ bands F.ε) :
    actual s (wave s (V.Z 0)) ((t,-x),-y) = -actual s (wave s (V.Z 0)) ((t,x),y) := by
  have hy' : y ∈ both F := (LevelVelocity.both_eq F).ge hy
  have hpos := (WavePhysical.faces (F := F)).le hy'
  have hneg := (WavePhysical.faces (F := F)).le ((WaveSymmetry.face F).mpr hy')
  rw [wave_eq V hb hv hR ht (-x) hneg,wave_eq V hb hv hR ht x hpos]
  have hq := radius hR (shift ht)
  have hp := (hv.graph _ hq x ⟨y,hpos⟩).1
  have hm := (hv.graph _ hq (-x) ⟨-y,hneg⟩).1
  have ho := WavePhase.lift_symmetry F (V.lift 0) hs
  rw [← hm.tsum_eq,← hp.tsum_eq]
  simp only [WaveSymmetry.row_odd F 1 ha h1 he s.l s.weight.le le_rfl hb
    (V.formal 0) s.weight ho,smul_neg,tsum_neg,Complex.neg_re]

include hb hv hR in
theorem odd (hs : WavePhase.Symmetric F E) (hu : FirstMass.Admissible s.L s.l s.m u)
    (t : ℝ) (ht : t ∈ Icc 0 s.T) (x y : ℝ) (hy : y ∈ bands F.ε) :
    actual s (wave s (V.Z 0)+u) ((t,-x),-y) = -actual s (wave s (V.Z 0)+u) ((t,x),y) := by
  have hw := wave_sum V hb hv hR (shift ht)
  have hm := FirstGraphTime.coefficients hu ⟨_,shift ht⟩
  rw [split hw hm,split hw hm,remainder_odd hu t ht,wave_odd V hb hv hR hs ht x hy,neg_add]

include hb hv hR in
theorem physical (hu : FirstMass.Admissible s.L s.l s.m u)
    (ht : t ∈ Icc 0 s.T) :
    EqOn (FirstGraphTime.physical s (fun τ =>
      FirstWaveInitial.profile (V.Z 0) (amplitude s.L s.l τ) s.l) u ⟨_,shift ht⟩)
      (LevelComparison.rescale (actual s (wave s (V.Z 0)+u)) t s.l)
      (LevelComparison.domain F.ε) := by
  rintro ⟨x,y⟩ h
  have hy : y ∈ VerticalJet.domain F.ε := (LevelVelocity.domain_eq _).ge h.2
  have hm := FirstGraphTime.coefficients hu ⟨_,shift ht⟩
  simp only [LevelComparison.rescale,split (wave_sum V hb hv hR (shift ht)) hm,
    wave_eq V hb hv hR ht _ hy,FirstGraphTime.physical,FirstWaveInitial.profile_mem _ _ _ _ _ hy]
  simp only [actual,field,synthesis,graph,pow_zero,mul_one,FirstGraphTime.graph]

include hb hv hR in
theorem initial (hu : FirstMass.Admissible s.L s.l s.m u) :
    EqOn (FirstWaveInitial.profile (V.Z 0) (amplitude s.L s.l (-s.T)) s.l +
      FirstGraphInitial.graph s.l s.T s.m u)
      (LevelComparison.rescale (actual s (wave s (V.Z 0)+u)) 0 s.l)
      (LevelComparison.domain F.ε) := by
  rintro ⟨x,y⟩ h
  have ht : (0:ℝ) ∈ Icc 0 s.T := left_mem_Icc.mpr s.time.le
  have hy : y ∈ VerticalJet.domain F.ε := (LevelVelocity.domain_eq _).ge h.2
  have hm := FirstGraphTime.coefficients hu ⟨_,shift ht⟩
  simp only [LevelComparison.rescale,Pi.add_apply,split (wave_sum V hb hv hR (shift ht)) hm,
    initial_remainder hu x h.2,wave_eq V hb hv hR ht _ hy,zero_sub,
    FirstWaveInitial.profile_mem _ _ _ _ _ hy]

end Lattice
end Gsqg.FirstAdmissible
