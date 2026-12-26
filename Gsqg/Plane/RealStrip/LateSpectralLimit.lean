module

public import Gsqg.Plane.RealStrip.LateSpectralLimit.Space
public import Gsqg.Plane.RealStrip.LateSelectorBound
public import Gsqg.Plane.RealStrip.LateSelectorLimit
public import Gsqg.Plane.RealStrip.LateParameters

@[expose] public section

/-!
# Continuous dependence of real selected corrections

The signed selector acts on the closed correction ball for each slab.
Local convergence of the two source components and a fixed analytic
radius give convergence of one step in the primed norm. The common
contraction estimate passes this to the actual fixed points, with the
same coefficients used in the time evolution.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateSpectralLimit
open Set MeasureTheory Filter Topology
open scoped Gsqg.GraphFront NNReal
open Weighted (Front)
open LateSpace (Params)
open Correction (Space rep Estimates Input)
open Mixed (mixed)
open LateContraction (ball)
open Gsqg.Plane.RealStrip.LateSynthesis (U radiusOK)

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

variable {F : Front} {p : Params}

section Iteration
open LateContraction (Small cost)
open Correction (Selected)
open Function (IsFixedPt)

/-- Lift the actual a.e. selected rows to a map on each closed ball.
There is no need to define the selector outside the ball. -/
structure Iteration (κ : Space F p → ℝ → LateSpace.Path F p) where
  step : Disc F p → Disc F p
  rows : ∀ z, rep (step z).val =ᵐ[mixed] κ z.val
  contracts : ContractingWith (1/4) step

variable {κ : Space F p → ℝ → LateSpace.Path F p}

theorem Iteration.fixed (d : Iteration κ) (z : Disc F p)
    (hz : rep z.val =ᵐ[mixed] κ z.val) : IsFixedPt d.step z :=
  Subtype.ext (Correction.rep_inj ((d.rows z).trans hz.symm))

def centre (F : Front) (p : Params) : Disc F p :=
  ⟨0,Metric.mem_closedBall_self (ball_nonneg p)⟩

theorem iteration {C Z D b l c₀ A : ℝ} {n : ℕ}
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (s : Small p.L p.Q A (cost C Z D b) n) (e : Selected p C Z D A n κ) :
    Nonempty (Iteration κ) := by
  classical
  have h : ∀ u, ∃ z, ‖u‖ ≤ ball p.Q → rep z =ᵐ[mixed] κ u := by
    intro u
    by_cases hu : ‖u‖ ≤ ball p.Q
    · obtain ⟨z,hz⟩ := e.lift hc hb hl hZ hA hμ hT hr s.size u hu
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose K hk using h
  have e' := e.induced hk
  have m := Correction.model F p
  rw [hT,hμ,hr] at m e'
  obtain ⟨h₀,hK⟩ := LateContraction.contraction hc hb hl hZ hA p.ha.2 p.w.omega s m e'
  have hm (x : Disc F p) : K x.val ∈ Metric.closedBall 0 (ball p.Q) := by
    have hx := mem_closedBall_zero_iff.mp x.property
    have hu := hK x.val 0 hx (norm_zero.trans_le (ball_nonneg p))
    rw [sub_zero] at hu
    have ht := norm_add_le (K x.val - K 0) (K 0)
    rw [sub_add_cancel] at ht
    exact mem_closedBall_zero_iff.mpr (by linarith only [ht,hu,h₀,hx,ball_nonneg p])
  refine ⟨⟨fun x => ⟨K x.val,hm x⟩,fun x => hk x.val (mem_closedBall_zero_iff.mp x.property),
    by norm_num,LipschitzWith.of_dist_le_mul ?_⟩⟩
  intro x y
  change dist (K x.val) (K y.val) ≤ ((1/4 : ℝ≥0):ℝ) * dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  linarith only [hK x.val y.val (mem_closedBall_zero_iff.mp x.property)
    (mem_closedBall_zero_iff.mp y.property)]

end Iteration

section Family

variable {X : Type*} {a : X → p.I}
    {κ : ∀ x, Space F (moved p (a x)) → Regular F (moved p (a x))}
    {z : ∀ x, Disc F (moved p (a x))}

def spectrum (a : X → p.I) (z : ∀ x, Disc F (moved p (a x))) :
    X → Gsqg.EarlySpectral.Fourier p.Q F.ε := fun x => U (p := moved p (a x)) (z x).val

/-- The L¹ convergence in the comparison space is exactly the primed
convergence of the reindexed Fourier paths in the physical graph. -/
theorem primed_iff {x : X} {u : ℕ → X} :
    Gsqg.EarlySpectral.Primed (spectrum a z) x u ↔
      Tendsto (fun n => includePath (z (u n)).val) atTop (𝓝 (includePath (z x).val)) := by
  rw [Gsqg.EarlySpectral.Primed]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  have he (n : ℕ) : dist (includePath (z (u n)).val) (includePath (z x).val) =
      ∫ k, ‖spectrum a z x k - spectrum a z (u n) k‖ ∂mixed := by
    rw [dist_comm,distance]
    exact (LateSynthesis.distance_eq _ _).symm
  simp_rw [he]

/-- Lemma 5.12 for the same selected fixed points. Comparison of the
one-step images is required only on the individual closed balls. -/
theorem fixed (d : ∀ x, Iteration (κ x))
    (h : ∀ x, rep (z x).val =ᵐ[mixed] κ x (z x).val)
    {x : X} {u : ℕ → X}
    (hc : ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
      Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
      Tendsto (fun n => includePath ((d (u n)).step (w n)).val) atTop
        (𝓝 (includePath ((d x).step v).val))) :
    Gsqg.EarlySpectral.Primed (spectrum a z) x u := by
  let e : Option ℕ → X := fun i => i.elim x u
  let P := fun i => moved p (a (e i))
  let j : ∀ i, Disc F (P i) → Ambient F p := fun _ v => includePath v.val
  have hj (i) : LipschitzWith (LateSpace.bot p).toNNReal (j i) := embed_lipschitz
  have hstart (i) : j i (centre F (P i)) = 0 := embed_zero (p := P i)
  refine primed_iff.mpr (FixedPointLimit.tendsto_fixedPoints
    (X := fun i => Disc F (P i)) (R := ball p.Q) j hj (fun i => (d (e i)).step)
    (fun i => (d (e i)).contracts) (fun i => z (e i)) (fun i => centre F (P i))
    (fun i => (d (e i)).fixed _ (h _)) ?_ ?_ hc)
  · intro i
    exact Metric.mem_closedBall.mp (z (e i)).property
  · simp_rw [hstart]
    exact tendsto_const_nhds

end Family

section Selected
open Gsqg.Plane.RealStrip.LateSelectorBound (K K_congr bound K_nonneg)
open LateSelection (Problem Scale Source)

variable {v : Regular F p} {w : ℕ → Regular F p}
    {z : Scalar p} {y : ℕ → Scalar p} {a : ℕ → p.I} {b : p.I}
    {f : Source F} {g : ℕ → Source F}
    {Z C A lo c₀ : ℝ}
    {S : Problem F (moved p b)} {Sn : ∀ n, Problem F (moved p (a n))}
    {x : Disc F (moved p b)} {xn : ∀ n, Disc F (moved p (a n))}

/-- The required local bound is obtained from Lemma 5.7, including its
two jet slots, for the strip in each datum. -/
theorem row_bound (d : Scale S Z C A lo c₀)
    (hr : Correction.Regular (moved p b) f)
    (hf : Split (moved p b) f v z) (he : rep x.val =ᵐ[mixed] S.result f)
    (j : ℕ) : ∀ᵐ k ∂mixed.restrict (cut j), ‖rep x.val k‖ ≤
      K S Z C A lo j * (‖v k‖ + ‖tag z k‖) := by
  filter_upwards [ae_restrict_of_ae he,bound d hr hf j] with k he hb
  rw [he,tag_norm]
  exact hb

/-- A mixed L¹ limit of the split sources, and stability of selection
at individual frequencies, imply a global primed limit. The output
at the zero atom is handled directly. -/
theorem selected {r : ℝ} (hr : radiusOK p r)
    (d : Scale S Z C A lo c₀) (dn : ∀ n, Scale (Sn n) Z C A lo c₀)
    (hα : ∀ n, (Sn n).α = S.α) (hΛ : ∀ n, (Sn n).Λ = S.Λ)
    (hf : Split (moved p b) f v z)
    (hg : ∀ n, Split (moved p (a n)) (g n) (w n) (y n))
    (hfr : Correction.Regular (moved p b) f)
    (hgr : ∀ n, Correction.Regular (moved p (a n)) (g n))
    (hv : Local v w) (hz : Local (tag z) (fun n => tag (y n)))
    (he : rep x.val =ᵐ[mixed] S.result f)
    (hen : ∀ n, rep (xn n).val =ᵐ[mixed] (Sn n).result (g n))
    (hsel : ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      TendstoUniformlyOn (fun i r => g (σ i) k (max (a (σ i)).val r))
        (fun r => f k (max b.val r)) atTop p.I →
      Tendsto (fun i => (Sn (σ i)).result (g (σ i)) k) atTop (𝓝 (S.result f k))) :
    Tendsto (fun n => includePath (xn n).val) atTop (𝓝 (includePath x.val)) := by
  refine selection hr hv hz (K_nonneg d) (row_bound d hfr hf he) ?_ ?_
  · intro n j
    have hk : K (Sn n) Z C A lo = K S Z C A lo :=
      K_congr rfl rfl rfl rfl rfl rfl rfl (hα n) (hΛ n)
    rw [← hk]
    exact row_bound (dn n) (hgr n) (hg n) (hen n) j
  · filter_upwards [hsel,he,ae_all_iff.mpr hen,extended hf hg] with k hs he hen ht σ hσ h
    rw [he]
    by_cases hk : k = 0
    · subst k
      simp_rw [hen,Problem.zero]
      exact tendsto_const_nhds
    exact (hs σ hσ (ht hk σ h)).congr' (Eventually.of_forall fun i => (hen (σ i)).symm)

end Selected

theorem output {X : Type*} [TopologicalSpace X] {a : X → p.I}
    {z : ∀ x, Disc F (moved p (a x))}
    (h : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) →
      Gsqg.EarlySpectral.Primed (spectrum a z) x u) :
    Output (fun x => (a x).val) (spectrum a z) :=
  ⟨fun x => LateSynthesis.integrable (z x).val,
    fun x => LateSynthesis.extension (z x).val,h⟩

section Physical
open LateSelection (Problem Scale Source)

variable {Z C A lo c₀ B : ℝ}

/-- Data for one application of the selector on the whole closed ball.
The source is the same one used by Proposition 5.9. Its split is only
read at nonzero output frequencies. -/
structure Strip (F : Front) (p : Params) (Z C A lo c₀ B : ℝ) where
  S : Problem F p
  scale : Scale S Z C A lo c₀
  f : Space F p → Source F
  estimates : Estimates p S.lam B f
  nonneg : 0 ≤ B
  input : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u)
  small : LateContraction.Small p.L p.Q B (Scale.cost S A C Z lo) (Scale.powerCost S)
  reg : Disc F p → Regular F p
  scalar : Disc F p → Scalar p
  split : ∀ z, Split p (f z.val) (reg z) (scalar z)

namespace Strip
variable (d : Strip F p Z C A lo c₀ B)

theorem regular (z : Disc F p) : Correction.Regular p (d.f z.val) := by
  have h := mem_closedBall_zero_iff.mp z.property
  exact Correction.regular d.S d.estimates z.val h (d.input _ h)

def iterate : Iteration (fun u => d.S.result (d.f u)) :=
  Classical.choice (iteration d.scale.time d.scale.low d.scale.lower d.scale.rate d.nonneg
    d.scale.mu (by rw [d.scale.duration,d.scale.stretch]) d.scale.initial d.small
    (Correction.selected d.scale d.estimates d.input))

def Solves (z : Disc F p) : Prop := rep z.val =ᵐ[mixed] d.S.result (d.f z.val)

theorem exists_unique : ∃! z, d.Solves z := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := Correction.fixed d.scale d.estimates d.nonneg d.input d.small
  exact ⟨⟨z,mem_closedBall_zero_iff.mpr hz⟩,he,fun y hy =>
    Subtype.ext (hu y.val ⟨mem_closedBall_zero_iff.mp y.property,hy⟩)⟩

/-- The actual correction, unique as a Fourier class. -/
def solution : Disc F p := d.exists_unique.exists.choose

theorem solves : d.Solves d.solution := d.exists_unique.exists.choose_spec

end Strip
end Physical

section Steps
open Gsqg.Plane.RealStrip.LateSelectorLimit (Moving transfer)
variable {X : Type*} {a : X → p.I} {Z C A lo c₀ B : ℝ}
  (d : ∀ x, Strip F (moved p (a x)) Z C A lo c₀ B)

/-- Step 3(b). The analytic ball may change with the datum, and the
input convergence is measured in the unweighted physical path norm. -/
def Sources (x : X) (u : ℕ → X) : Prop :=
  ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
    Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
      Local ((d x).reg v) (fun n => (d (u n)).reg (w n)) ∧
      Local (tag ((d x).scalar v)) (fun n => tag ((d (u n)).scalar (w n)))

/-- Moving-slab data at the same physical parameters, with the same
canonical selector choices as in the pointwise limit. -/
def Varies (x : X) (u : ℕ → X) : Prop :=
  ∃ W : Moving (d x).S (fun n => a (u n)), ∀ n, W.problem n = (d (u n)).S

set_option maxHeartbeats 1200000 in
theorem step {x : X} {u : ℕ → X} {r : ℝ} (hr : radiusOK p r)
    (hs : Sources d x u) (hm : Varies d x u)
    (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x)))
    (hw : Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val))) :
    Tendsto (fun n => includePath ((d (u n)).iterate.step (w n)).val) atTop
      (𝓝 (includePath ((d x).iterate.step v).val)) := by
  obtain ⟨W,he⟩ := hm
  obtain ⟨hv,hz⟩ := hs w v hw
  have hd (n : ℕ) : LateSelection.Scale (W.problem n) Z C A lo c₀ := by
    rw [he]
    exact (d (u n)).scale
  refine selected (p := p) (a := fun n => a (u n)) (b := a x)
    (x := (d x).iterate.step v) (xn := fun n => (d (u n)).iterate.step (w n))
    hr (d x).scale hd (fun _ => rfl) (fun _ => rfl)
    ((d x).split v) (fun n => (d (u n)).split (w n))
    ((d x).regular v) (fun n => (d (u n)).regular (w n)) hv hz
    ((d x).iterate.rows v) ?_ ?_
  · intro n
    rw [he]
    exact (d (u n)).iterate.rows (w n)
  · exact transfer (N := (d x).f v.val) (Nn := fun n => (d (u n)).f (w n).val)
      W (fun n => (d (u n)).regular (w n)) ((d x).regular v)
      (fun n => ((d (u n)).split (w n)).continuous) ((d x).split v).continuous

/-- The same fixed point as in Proposition 5.9 converges, with convergence
in the full mixed primed norm. -/
theorem step_three {x : X} {u : ℕ → X} {r : ℝ} (hr : radiusOK p r)
    (hs : Sources d x u) (hm : Varies d x u)
    {z : ∀ x, Disc F (moved p (a x))} (hz : ∀ x, (d x).Solves (z x)) :
    Gsqg.EarlySpectral.Primed (spectrum a z) x u :=
  fixed (a := a) (z := z) (fun x => (d x).iterate) hz (step d hr hs hm)

theorem correction [TopologicalSpace X] {r : ℝ} (hr : radiusOK p r)
    (hs : ∀ x u, Tendsto u atTop (𝓝 x) → Sources d x u)
    (hm : ∀ x u, Tendsto u atTop (𝓝 x) → Varies d x u) :
    Output (fun x => (a x).val) (spectrum a (fun x => (d x).solution)) :=
  output (fun u x h => step_three d hr (hs x u h) (hm x u h) (fun x => (d x).solves))

theorem Sources.of_L1 {x : X} {u : ℕ → X}
    (h : ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
      Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
        ∃ (V : Ambient F p) (Vn : ℕ → Ambient F p)
          (Z₀ : ℝ →₁[mixed] C(p.I,ℂ)) (Zn : ℕ → ℝ →₁[mixed] C(p.I,ℂ)),
          V =ᵐ[mixed] (d x).reg v ∧ (∀ n, Vn n =ᵐ[mixed] (d (u n)).reg (w n)) ∧
          Z₀ =ᵐ[mixed] tag ((d x).scalar v) ∧
          (∀ n, Zn n =ᵐ[mixed] tag ((d (u n)).scalar (w n))) ∧
          Tendsto Vn atTop (𝓝 V) ∧ Tendsto Zn atTop (𝓝 Z₀)) :
    Sources d x u := by
  intro w v hw
  obtain ⟨_,_,_,_,hv,hv',hz,hz',hu,hu'⟩ := h w v hw
  exact ⟨(Local.of_L1 hu).congr hv hv',(Local.of_L1 hu').congr hz hz'⟩

end Steps

section Prepared

set_option maxHeartbeats 1350000

open Gsqg.LateParameters (Prepared)
open LateSelection (Source)
open StripTimes (q)

variable {α R x l Z C A b c₀ Λ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)

/-- The inputs for the prepared slow and rapid scales consist only of
the actual source, its estimates and its continuous path split. -/
structure Data (w : Frame x l c₀ Λ) where
  f : Space F (P.params w) → Source F
  estimates : Estimates (P.params w) w.κ B f
  input : ∀ u : Space F (P.params w), ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)
  reg : Disc F (P.params w) → Regular F (P.params w)
  scalar : Disc F (P.params w) → Scalar (P.params w)
  split : ∀ z : Disc F (P.params w), Split (P.params w) (f z.val) (reg z) (scalar z)

variable {P} {X : Type*} {w : X → Frame x l c₀ Λ}
    (D : ∀ i, Data P (w i))

def Data.strip {v : Frame x l c₀ Λ} (d : Data P v) :
    Strip F (P.params v) Z C A b c₀ B :=
  ⟨P.problem v,P.scale v,d.f,d.estimates,P.budget,d.input,P.small,d.reg,d.scalar,d.split⟩

def Data.solution {v : Frame x l c₀ Λ} (d : Data P v) : Space F (P.params v) :=
  d.strip.solution.val

/-- The continuous branch is the one used for the physical equation. -/
theorem Data.equation {v : Frame x l c₀ Λ} (d : Data P v) :
    ‖d.solution‖ ≤ ball (q x) ∧
    rep d.solution =ᵐ[mixed] (P.problem v).result (d.f d.solution) ∧
    LateTime.Data ha h1 hf v.data (StripLinearLow.tiny (StripTimes.nextScale x))
      d.solution (d.f d.solution) := by
  have hs : ‖d.solution‖ ≤ ball (q x) := mem_closedBall_zero_iff.mp d.strip.solution.property
  have he : rep d.solution =ᵐ[mixed] (P.problem v).result (d.f d.solution) := d.strip.solves
  have hc := (d.split d.strip.solution).continuous
  exact ⟨hs,he,hc,Correction.resolves_rep (P.problem v) (d.strip.regular d.strip.solution) he,
    LateParameters.integrated (Gsqg.LateParameters.Prepared.nonneg v) d.estimates hs⟩

def datum (i : X) (j : X) :
    Strip F (moved (P.params (w i)) (starts (P := P) w i j)) Z C A b c₀ B :=
  (D j).strip

theorem varies {i : X} {u : ℕ → X}
    (hw : WaveTrace.Converges (fun n => w (u n)) (w i)) :
    Varies (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u := by
  refine ⟨LateSelectorLimit.Moving.ofStrips (P.problem (w i)) hw (fun n => P.spectral (w (u n))),?_⟩
  intro n
  rfl

/-- Step 3(c) applied to Proposition 5.9 at the scales of the actual
family. No selector convergence or operator norm hypotheses remain. -/
theorem prepared {i : X} {u : ℕ → X}
    (hw : WaveTrace.Converges (fun n => w (u n)) (w i))
    (hs : Sources (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u) :
    Gsqg.EarlySpectral.Primed (Q := q x) (e := F.ε) (fun j => U (p := P.params (w j)) ((D j).solution)) i u :=
  step_three (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) (P.radius_lower (w i)) hs (varies D hw)
    (z := fun j => (D j).strip.solution) (fun j => (D j).strip.solves)

theorem prepared_output [TopologicalSpace X]
    (hw : ∀ i u, Tendsto u atTop (𝓝 i) → WaveTrace.Converges (fun n => w (u n)) (w i))
    (hs : ∀ i u, Tendsto u atTop (𝓝 i) →
      Sources (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u) :
    Output (Q := q x) (e := F.ε) (fun i => (w i).start)
      (fun i => U (p := P.params (w i)) ((D i).solution)) :=
  ⟨fun i => LateSynthesis.integrable ((D i).solution),
    fun i => LateSynthesis.extension ((D i).solution),
    fun u i h => prepared D (hw i u h) (hs i u h)⟩

end Prepared

end Gsqg.Plane.RealStrip.LateSpectralLimit
