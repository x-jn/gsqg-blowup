module

public import Gsqg.SlowStep
public import Gsqg.LateSlowPiece

@[expose] public section

/-!
# The slow graph on the independent ordinary strip

The exponent of M is the prescribed real number C_M, which need only
be at least one. The threshold is chosen before the duration, frame,
field and parameter space. One solution of order m+2 supplies the
physical profile, its lower jets and the entire Fourier path.
-/

noncomputable section
namespace Gsqg.GeneralSlow

open Set Filter Real MeasureTheory
open scoped Topology Gsqg.GraphFront
open Weighted (Front)
open MovingFrame (Mat Frame)
open StripProjection (Class)
open TimeChange (Data Estimates freq speed transverse longitudinal)
open StripTimes (q nextScale)
open SlowFixedContinuous (Space Time retime)
open VerticalJet (Jet domain)
open SlowProfile (output)

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {m : ℕ} {P : Front} {α T D M R CV CM c C τ l S f lo hi K : ℝ}

abbrev Clock (T : ℝ) := {p : SlowStrip.Scales // p.T = T}

abbrev WeightedSpace (P : Weighted.Front) (m : ℕ) (T : ℝ) :=
  Space T (Jet (domain P.ε) (m+2))

structure Witness (P : Weighted.Front) (m : ℕ) (l CM K : ℝ) (lam ν χ β : ℝ → ℝ)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (Y : LevelGraph.Point → ℝ)
    (p : Clock T) (u : WeightedSpace P m T) : Prop where
  fixed : (retime p).c = q l ^ (-(3*CM+1)) * D
  ratio : (retime p).L = l^2
  scale : ∀ t ∈ Icc 0 T,
    (retime p).scale t = lam t ∧ (retime p).bar t = SlowStrip.running lam t
  result : SlowResult.Result (p := retime p) P (D/(100*M)) l K ν χ β V u
  graph : Y = output (p := retime p) u

theorem Witness.slow {a K : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u) (ht : a ≤ T) :
    EarlyGraph.Slow m P l (m+2).factorial (Icc 0 T) Y lam ν χ β
      (VelocityPhysical.cutoff α GevreyBump.ρ (D/(100*M)))
      (fun z : EarlyKernel.Domain a =>
        ExteriorPotential.velocity (V (EarlyStability.incl ht z.1)) M z.2) := by
  rw [h.graph]
  exact ComparisonSlow.change_scale (h.result.early (Icc_subset_Icc_right ht))
    fun _ h' => (h.scale _ h').1

/-- Uniform over the frequency range and all continuous H3 paths. -/
def ExistsAt (P : Weighted.Front) (m : ℕ) (α C CV CM lo hi K l : ℝ) : Prop :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^CM
  ∀ {f T P₀ c τ S : ℝ} {A : ℝ → Mat} (F : Frame T A) (b : ℝ → ℝ),
      f ∈ Icc lo hi → 0 < T → ContinuousOn A (Icc 0 T) →
      (∀ t ∈ Icc 0 T, FirstStretch.Box (A t) (C*P₀)) →
      Data T P₀ c C τ l (nextScale l) Q F b →
      Estimates T P₀ α c C τ l Q S lo hi f F b →
      ∀ V : Icc 0 T → Class α D CV (D/(100*M)) (D*Q^1000), Continuous V →
        ∃ Y p u, Witness P m l CM K (freq f T F.g)
          (speed α (Q*P₀) T F.g) (longitudinal F) (transverse F) V Y p u

/-- The continuity assertion applies on noncompact first countable spaces. -/
def Limit (P : Weighted.Front) (m : ℕ) (α C CV CM lo hi l : ℝ) :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^CM
  ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X],
    ∀ f ∈ Icc lo hi, ∀ {T P₀ c τ K : ℝ} {A : X → ℝ → MovingFrame.Mat}
    (F : ∀ x, MovingFrame.Frame T (A x)) (b : X → ℝ → ℝ)
    (V : X → Time T → Class α D CV (D/(100*M)) (D*Q^1000)),
    Continuous (fun z : X × Time T => A z.1 z.2) →
    Continuous (Function.uncurry V) →
    (∀ x, ∀ t ∈ Icc 0 T, FirstStretch.Box (A x t) (C*P₀)) →
    (∀ x, TimeChange.Data T P₀ c C τ l (nextScale l) Q (F x) (b x)) →
    ∀ (Y : X → LevelGraph.Point → ℝ) (p : X → Clock T) (u : X → WeightedSpace P m T),
      (∀ x, Witness P m l CM K (freq f T (F x).g) (speed α (Q*P₀) T (F x).g)
        (longitudinal (F x)) (transverse (F x)) (V x) (Y x) (p x) (u x)) →
      Continuous u

def Local (P : Front) (m : ℕ) (α C CV CM lo hi l : ℝ) : Prop :=
  (∃ K ≥ (0:ℝ), ExistsAt P m α C CV CM lo hi K l) ∧ Limit P m α C CV CM lo hi l

theorem uniform (P : Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 1 ≤ CM)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ K ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
      ExistsAt P m α C CV CM lo hi K l ∧ Limit P m α C CV CM lo hi l := by
  obtain ⟨K,hK,hs⟩ := SlowResult.at_scales P he (m+2) (by omega) hα h₁ hw hC hV hlo hlh
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,SlowStep.st_slow_limit P he (m+2) (by omega) hα h₁ hw hC hV hlo hlh,
    eventually_gt_atTop 0] with l h ht hl
  constructor
  · intro f T P₀ c τ S A F b hf hp hA hb hd hc V hV'
    have hQ := StripTimes.q_pos l
    obtain ⟨p,rfl,hd',hL,hscale⟩ := SlowStrip.of_clock hc hp hl
      (show 0 < q l ^ (-(3*CM+1)) * exp (α/100 * √l) by positivity)
    obtain ⟨u,hu⟩ := h f hf p hd' hL P₀ c τ S F b hA hb hd hc
      (fun t => (hscale t t.property).1) V hV'
    exact ⟨output u,⟨p,rfl⟩,u,hd',hL,hscale,hu,rfl⟩
  intro X _ _ f hf T P₀ c τ K A F b V hA hV' hb hd Y p u hw'
  exact ht f hf T P₀ c τ A F b V hA hV' hb hd p
    (fun x => (hw' x).fixed) (fun x => (hw' x).ratio)
    (fun x => (hw' x).scale) u (fun x => (hw' x).result.solution)

theorem local_bounds (P : Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 1 ≤ CM)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop, Local P m α C CV CM lo hi l := by
  obtain ⟨K,hK,h⟩ := uniform P he m hα h₁ hC hV hw hlo hlh
  exact h.mono fun _ hh => ⟨⟨K,hK,hh.1⟩,hh.2⟩

/-- Algebraic change of label for the existing slow graph equation.
The parameter in `Spectral` occurs only through the sum with six.
No outer width restriction is imposed on this parameter. -/
theorem Witness.spectral {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u) :
    ComparisonSlow.Spectral P m l (CM-6) K lam ν χ β V Y := by
  refine ⟨retime p,rfl,u,?_,h.ratio,h.scale,h.result,h.graph⟩
  rw [sub_add_cancel]
  exact h.fixed

theorem Witness.piece {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u)
    (hl : StripTimes.epsilon l ^ 3 ≤ 1/128) (hτ : 0 ≤ τ) :
    LateClock.Piece P τ T lam Y
      (LateSlowPiece.force P α (D/(100*M)) lam ν β Y (LateSlowPiece.stream M V)) (1/128) :=
  LateSlowPiece.piece h.spectral hl hτ

section Sequences
open EarlySpectral (Scale Fourier Represents Primed)
open ClockContinuity (Regular first)
open SlowRetime (Slow path pull lifted)
open SlowProjection (project output_project)
open TimeChange (Change clock)
open Mixed (mixed)

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  {Q : ℝ} {ν : X → ℝ → ℝ} {a : X → ℝ} {Y : X → LevelGraph.Point → ℝ}

/-- Late Fourier realization on a fixed closed interval. It includes
the time supremum at every frequency before integrating the difference. -/
structure Spectrum (P : Front) (T Q : ℝ) (a : X → ℝ) (ν : X → ℝ → ℝ)
    (Y : X → LevelGraph.Point → ℝ) (Z : X → Fourier Q P.ε) : Prop where
  represents : Represents T Q P.ε a ν Y Z
  atoms : ∀ x, ∀ n : ℤ, Z x n = 0
  left : ∀ x, ∀ᵐ k ∂mixed, ∀ r s : Scale Q, r.val ≤ s.val →
    s.val = first T ν a x → Z x k r = Z x k s
  primed : ∀ x, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Primed Z x u

/-- Removing the weights and clamping to each datum's own joining
time retains the same graph on the entire closed late interval. -/
theorem spectrum {p : X → Clock T} {u : X → WeightedSpace P m T}
    (hU : Continuous u)
    (hb : Continuous (fun z : X × Time T => (retime (p z.1)).bar z.2))
    {d : ℝ} (hd : ∀ x, (retime (p x)).c = d)
    (hg : ∀ x, Y x = output (p := retime (p x)) (u x))
    (h : Regular T Q ν a) (ht : ∀ x, 0 ≤ a x) (hc : ∀ x, Change (a x) T (ν x))
    (hlo : ∀ x, -(Q^2) ≤ clock T (ν x) (a x)) :
    let U := SlowSpectral.density (e := P.ε) p (show 1 ≤ m+2 by omega) u
    Continuous U ∧
    Spectrum P T Q a ν Y (fun x => pull (U x) (path h ht x)) ∧
    Continuous (fun x => lifted (U x) (path h ht x)) := by
  intro U
  have hj : 1 ≤ m+2 := by omega
  have hU' : Continuous U := SlowSpectral.density_joint p hj hb hd hU
  obtain ⟨hr,ha,hl,hm,hw⟩ := SlowRetime.step_two (U := U) p
    (fun x => project (p := retime (p x)) hj (u x))
    (fun x => SlowFixedContinuous.forget_eq (p := retime (p x))
      (project (p := retime (p x)) hj (u x))) hU' h ht hc hlo
  refine ⟨hU',⟨?_,ha,hl,hm⟩,hw⟩
  have he : Y = fun x => output (p := retime (p x))
      (project (p := retime (p x)) hj (u x)) :=
    funext fun x => (hg x).trans (output_project (p := retime (p x)) hj (u x)).symm
  rw [he]
  exact hr

end Sequences

section Physical
open SlowFixedContinuous (forget forget_eq forget_continuous)
open SlowSynthesis (synthesis)

/-- The original density after removing the weight, at the full jet order. -/
def raw (P : Front) (m : ℕ) (p : Clock T) (u : WeightedSpace P m T) : WeightedSpace P m T :=
  forget (p := retime p) u

/-- Control the physical graph uniformly for all horizontal coordinates
and on the whole physical time slab, including the two endpoints. -/
theorem distance (P : Front) (m : ℕ) (p r : Clock T) (u v : WeightedSpace P m T)
    (t : Time T) (z : ℝ) :
    let A := synthesis (p := retime p) 0 u t z
    let B := synthesis (p := retime r) 0 v t z
    dist A B ≤ dist (raw P m p u) (raw P m r v) ∧
    ∀ y ∈ LevelGraph.bands P.ε, dist (output (p := retime p) u ((t,z),y))
      (output (p := retime r) v ((t,z),y)) ≤ dist A B := by
  constructor
  · have h := EarlySpectral.synth_path (L1.integrable_coeFn (raw P m p u))
      (L1.integrable_coeFn (raw P m r v)) z t
    have hp := SlowRetime.recover (p := retime p) (v := u) (U := raw P m p u)
        (forget_eq (p := retime p) u) t z
    have hr := SlowRetime.recover (p := retime r) (v := v) (U := raw P m r v)
        (forget_eq (p := retime r) v) t z
    refine (congrArg₂ dist hp.symm hr.symm).trans_le (h.trans_eq ?_)
    rw [L1.dist_eq_integral_dist]
    simp only [dist_eq_norm]
  intro y hy
  refine (congrArg₂ dist (SlowProfile.output_eq (p := retime p) u t z y)
    (SlowProfile.output_eq (p := retime r) v t z y)).trans_le ?_
  rw [Real.dist_eq,dist_eq_norm,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (GraphIncrement.norm_profile_sub _ _ (by rwa [LevelVelocity.domain_eq]))

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
  {Y : X → LevelGraph.Point → ℝ}

/-- Strong continuity of the physical path in the unweighted norm and
uniform convergence on the whole physical strip along arbitrary sequences. -/
theorem physical (P : Front) (m : ℕ) {p : X → Clock T} {u : X → WeightedSpace P m T}
    (hU : Continuous u) (hb : Continuous (fun z : X × Time T => (retime (p z.1)).bar z.2))
    {d : ℝ} (hd : ∀ x, (retime (p x)).c = d)
    (hg : ∀ x, Y x = output (p := retime (p x)) (u x)) :
    Continuous (fun x => raw P m (p x) (u x)) ∧
    ∀ x, ∀ w : ℕ → X, Tendsto w atTop (𝓝 x) →
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ z, ∀ y ∈ LevelGraph.bands P.ε,
      dist (Y x ((t,z),y)) (Y (w n) ((t,z),y)) < ε := by
  have h : Continuous (fun x => raw P m (p x) (u x)) := forget_continuous hb hd hU
  refine ⟨h,?_⟩
  intro x w hw ε hε
  have ht := tendsto_iff_dist_tendsto_zero.mp ((h.tendsto x).comp hw)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t ht z y hy
  have he := distance P m (p x) (p (w n)) (u x) (u (w n)) ⟨t,ht⟩ z
  rw [hg x,hg (w n)]
  exact ((he.2 y hy).trans he.1).trans_lt (by rw [dist_comm]; exact hn)

end Physical

end Gsqg.GeneralSlow
