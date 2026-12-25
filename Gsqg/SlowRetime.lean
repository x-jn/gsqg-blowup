module

public import Gsqg.EarlySpectral
public import Gsqg.SlowFamily
public import Gsqg.SlowProfile

@[expose] public section

/-!
# The slow solution on the common strip clock (§5.11, Steps 2 and 3a)

The physical Fourier coefficient belongs to L¹(dk; C([0,T]; C¹(E))).
Pulling back by the moving inverse time is a contraction for a fixed
clock. For a fixed input, varying the clock converges by dominated
convergence, with twice the physical sup norm as majorant. The embedding
of the result in the mixed measure kills every integer atom, including zero.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Gsqg.SlowRetime

open Mixed (mixed ofDensity assemble_ae integrable_ofDensity_iff)
open StarProduct (synth)

set_option maxRecDepth 4096

section General
variable {I J : Type*} [MetricSpace I] [CompactSpace I] [MetricSpace J] [CompactSpace J]
    {E : Type*} [NormedAddCommGroup E]

abbrev Input (I E : Type*) [MetricSpace I] [CompactSpace I] [NormedAddCommGroup E] :=
  ℝ →₁[volume] C(I,E)

def raw (u : Input I E) (p : C(J,I)) (k : ℝ) : C(J,E) :=
  (u k).comp p

def pull (u : Input I E) (p : C(J,I)) : ℝ → C(J,E) :=
  ofDensity (raw u p)

theorem comp_le (v : C(I,E)) (p : C(J,I)) : ‖v.comp p‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun t => v.norm_coe_le_norm (p t))

theorem raw_integrable (u : Input I E) (p : C(J,I)) : Integrable (raw u p) := by
  have hc : Continuous (fun v : C(I,E) => v.comp p) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.eval (p.continuous.comp continuous_snd)
  exact (L1.integrable_coeFn u).norm.mono' (hc.comp_aestronglyMeasurable
    (L1.integrable_coeFn u).1) (Eventually.of_forall fun k => comp_le (u k) p)

theorem member (u : Input I E) (p : C(J,I)) : Integrable (pull u p) mixed :=
  integrable_ofDensity_iff.mpr (raw_integrable u p)

theorem atoms (u : Input I E) (p : C(J,I)) (n : ℤ) : pull u p n = 0 :=
  Mixed.ofDensity_int _ _

theorem values (u : Input I E) (p : C(J,I)) :
    ∀ᵐ k ∂volume, ∀ s : J, pull u p k s = u k (p s) := by
  filter_upwards [assemble_ae (raw u p) 0] with k hk
  intro s
  exact congrArg (fun v : C(J,E) => v s) hk

def lifted (u : Input I E) (p : C(J,I)) : ℝ →₁[mixed] C(J,E) :=
  (member u p).toL1 _

theorem distance (u v : Input I E) (p q : C(J,I)) :
    dist (lifted u p) (lifted v q) = ∫ k, ‖raw u p k - raw v q k‖ := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  have h : (∫ k, ‖(lifted u p - lifted v q) k‖ ∂mixed) =
      ∫ k, ‖pull u p k - pull v q k‖ ∂mixed := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (lifted u p) (lifted v q), (member u p).coeFn_toL1,
      (member v q).coeFn_toL1] with k hk hu hv
    rw [hk,Pi.sub_apply,lifted,lifted,hu,hv]
  have hi : Integrable (fun k => ‖pull u p k - pull v q k‖) mixed :=
    ((member u p).sub (member v q)).norm
  rw [h,Mixed.integral_mixed hi]
  simp only [atoms,sub_self,norm_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [assemble_ae (raw u p) 0,assemble_ae (raw v q) 0] with k hu hv
  unfold pull ofDensity
  rw [hu,hv]

/-- Uniform with respect to the choice of the clock. -/
theorem contraction (u v : Input I E) (p : C(J,I)) :
    dist (lifted u p) (lifted v p) ≤ dist u v := by
  rw [distance,L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  refine integral_mono (((raw_integrable u p).sub (raw_integrable v p)).norm)
    (((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).norm) fun k => ?_
  exact comp_le (u k - v k) p

/-- Only the fixed limiting input appears in the DCT majorant. -/
theorem moving (u : Input I E) : Continuous (lifted u : C(J,I) → ℝ →₁[mixed] C(J,E)) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply,distance]
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n k => ‖raw u (p n) k - raw u q k‖) (f := fun _ => (0:ℝ))
    (fun k => ‖u k‖ + ‖u k‖)
    (fun n => ((raw_integrable u (p n)).sub (raw_integrable u q)).norm.1)
    ((L1.integrable_coeFn u).norm.add (L1.integrable_coeFn u).norm)
    (fun n => Eventually.of_forall fun k => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (comp_le _ _) (comp_le _ _)))
    (Eventually.of_forall fun k => by
      have hc : Continuous (fun r : C(J,I) => raw u r k) := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact (u k).continuous.comp (continuous_fst.eval continuous_snd)
      exact tendsto_iff_norm_sub_tendsto_zero.mp ((hc.tendsto q).comp hp))
  simpa only [integral_zero] using h

/-- Joint continuity in the physical L¹ coefficient and the clock.
The topology on clocks is uniform convergence on the extended slab. -/
theorem joint : Continuous
    (fun x : Input I E × C(J,I) => lifted x.1 x.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  have h₁ := tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto x).comp hu)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (((moving x.1).tendsto x.2).comp ((continuous_snd.tendsto x).comp hu))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (by simpa only [add_zero] using h₁.add h₂)
  exact (dist_triangle _ (lifted x.1 (u n).2) _).trans
    (add_le_add (contraction _ _ _) le_rfl)

theorem synthesis [NormedSpace ℂ E] [CompleteSpace E] (u : Input I E) (p : C(J,I))
    (s : J) (x : ℝ) :
    synth mixed (fun k => pull u p k s) x = synth volume (fun k => u k (p s)) x := by
  have hi : Integrable (fun k => pull u p k s) mixed :=
    (member u p).norm.mono'
      ((continuous_eval_const s).comp_aestronglyMeasurable (member u p).1)
      (Eventually.of_forall fun k => (pull u p k).norm_coe_le_norm _)
  unfold synth
  have hi' : Integrable (fun k : ℝ => Complex.exp (↑(k*x) * Complex.I) • pull u p k s) mixed :=
    Push.integrable_phase hi measurable_id x
  dsimp only
  rw [Mixed.integral_mixed hi']
  simp only [atoms,zero_apply,smul_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [values u p] with k hk
  rw [hk]

end General

section Clock
open Gsqg.ClockContinuity (Regular first inverse)
open Gsqg.TimeChange (clock Change)

variable {X : Type*} [TopologicalSpace X]
    {Q T : ℝ} {ν : X → ℝ → ℝ} {τ : X → ℝ}
    {I J : Type*} [MetricSpace I] [CompactSpace I] [MetricSpace J] [CompactSpace J]
    {E : Type*} [NormedAddCommGroup E]

theorem continuous {U : X → Input I E} {p : X → C(J,I)}
    (hU : Continuous U) (hp : Continuous (fun w : X × J => p w.1 w.2)) :
    Continuous (fun y => lifted (U y) (p y)) := by
  have hc := ContinuousMap.continuous_of_continuous_uncurry p hp
  exact joint.comp (hU.prodMk hc)

/-- Retime using the inverse clock, with the constant extension on the
left. The result takes values in physical time [0,T], including t₀. -/
def path (h : Regular T Q ν τ) (ht : ∀ x, 0 ≤ τ x) (x : X) :
    C(Icc (-(Q^2)) (0:ℝ),Icc (0:ℝ) T) where
  toFun s := ⟨inverse T ν τ x s, Icc_subset_Icc_left (ht x) (h.range x s s.property.2)⟩
  continuous_toFun := (h.back.comp (continuous_const.prodMk continuous_id)).subtype_mk _

theorem path_joint (h : Regular T Q ν τ) (ht : ∀ x, 0 ≤ τ x) :
    Continuous (fun w : X × Icc (-(Q^2)) (0:ℝ) => path h ht w.1 w.2) :=
  h.back.subtype_mk _

theorem path_eq (h : Regular T Q ν τ) (ht : ∀ x, 0 ≤ τ x)
    (hc : ∀ x, Change (τ x) T (ν x))
    (x : X) (t : ℝ) (hm : t ∈ Icc (τ x) T)
    (s : Icc (-(Q^2)) (0:ℝ)) (hs : max s.val (first T ν τ x) = clock T (ν x) t) :
    path h ht x s = ⟨t,Icc_subset_Icc_left (ht x) hm⟩ := by
  apply Subtype.ext
  change TimeChange.physical (τ x) T (ν x) (max s.val (first T ν τ x)) = t
  rw [hs]
  exact (hc x).left hm

theorem pull_eq (u : Input I E) {p : C(J,I)} {r s : J}
    (he : p r = p s) (k : ℝ) : pull u p k r = pull u p k s := by
  unfold pull ofDensity Mixed.assemble
  split
  · rfl
  exact congrArg (u k) he

theorem left (U : X → Input (Icc (0:ℝ) T) E) (h : Regular T Q ν τ)
    (ht : ∀ x, 0 ≤ τ x) (x : X) (k : ℝ) (r s : Icc (-(Q^2)) (0:ℝ))
    (hr : r.val ≤ s.val) (hs : s.val ≤ first T ν τ x) :
    pull (U x) (path h ht x) k r = pull (U x) (path h ht x) k s := by
  apply pull_eq
  exact Subtype.ext ((h.left x _ (hr.trans hs)).trans (h.left x _ hs).symm)

theorem extend_left (U : X → Input (Icc (0:ℝ) T) E) (h : Regular T Q ν τ)
    (ht : ∀ x, 0 ≤ τ x) :
    ∀ x, ∀ᵐ k ∂mixed, ∀ r s : Icc (-(Q^2)) (0:ℝ),
      r.val ≤ s.val → s.val = first T ν τ x →
        pull (U x) (path h ht x) k r = pull (U x) (path h ht x) k s :=
  fun x => Eventually.of_forall fun k r s hr hs => left U h ht x k r s hr hs.le

theorem inverse_synth [NormedSpace ℂ E] [CompleteSpace E]
    (U : X → Input (Icc (0:ℝ) T) E) (h : Regular T Q ν τ)
    (ht : ∀ x, 0 ≤ τ x) (hc : ∀ x, Change (τ x) T (ν x))
    (x : X) (t : ℝ) (hm : t ∈ Icc (τ x) T)
    (s : Icc (-(Q^2)) (0:ℝ)) (hs : max s.val (first T ν τ x) = clock T (ν x) t) (a : ℝ) :
    synth mixed (fun k => pull (U x) (path h ht x) k s) a =
      synth volume (fun k => U x k ⟨t,Icc_subset_Icc_left (ht x) hm⟩) a := by
  rw [synthesis,path_eq h ht hc x t hm s hs]

end Clock

section Graph
open EarlySpectral (Scale J Fourier Primed Represents ordinate)
open ClockContinuity (Regular first)
open TimeChange (clock Change)
open GraphIncrement (profile)
open LevelGraph (bands)

abbrev Slow (T e : ℝ) := Input (Icc (0:ℝ) T) (J e)

variable {X : Type*} [TopologicalSpace X] {Q T e : ℝ}
    {x : X} {u : ℕ → X} {U : X → Slow T e}
    {p : X → C(Scale Q,Icc (0:ℝ) T)}
    {τ : X → ℝ} {ν : X → ℝ → ℝ}

/-- The slow part of (a) in Step 3. Atoms, in particular the zero
frequency, are left free for the independent discrete waves. -/
theorem primed (hU : Continuous U)
    (hp : Continuous (fun w : X × Scale Q => p w.1 w.2))
    (hu : Tendsto u atTop (𝓝 x)) :
    Primed (fun y => pull (U y) (p y)) x u :=
  (EarlySpectral.primed_iff (fun y => member (U y) (p y))).mpr
    (((continuous hU hp).tendsto x).comp hu)

theorem clock_primed (hU : Continuous U) (h : Regular T Q ν τ)
    (ht : ∀ x, 0 ≤ τ x) (hu : Tendsto u atTop (𝓝 x)) :
    Primed (fun y => pull (U y) (path h ht y)) x u :=
  primed hU (path_joint h ht) hu

/-- Any physical synthesis satisfying the original slow formula gives
the desired representative on the entire moving interval, including
the joining point. -/
theorem represents {G : X → LevelGraph.Point → ℝ}
    (U : X → Slow T e) (h : Regular T Q ν τ)
    (ht : ∀ x, 0 ≤ τ x) (hc : ∀ x, Change (τ x) T (ν x))
    (hlo : ∀ x, -(Q^2) ≤ clock T (ν x) (τ x))
    (hg : ∀ x, ∀ t : ℝ, ∀ hm : t ∈ Icc (τ x) T, ∀ a, ∀ y ∈ bands e,
      G x ((t,a),y) =
        (profile (synth volume (fun k => U x k ⟨t,Icc_subset_Icc_left (ht x) hm⟩) a) y).re) :
    Represents T Q e τ ν G (fun y => pull (U y) (path h ht y)) := by
  refine ⟨fun x => member (U x) _,?_,?_⟩
  · intro x t hm
    have hr : clock T (ν x) t ∈ TimeChange.span (τ x) T (ν x) := by
      rw [← (hc x).onto]
      exact mem_image_of_mem _ hm
    exact ⟨(hlo x).trans hr.1,hr.2⟩
  intro x t hm s hs a y hy
  unfold ordinate
  rw [inverse_synth U h ht hc x t hm s hs,hg x t hm a y hy]

end Graph

section Physical
open SlowStrip (Scales)
open SlowStrip.Scales (Symbol)
open SlowFixedContinuous (retime)
open EarlySpectral (Scale J Primed Represents)
open ClockContinuity (Regular first)
open TimeChange (clock Change)
open VerticalJet (domain)

variable {X : Type*} [TopologicalSpace X] {Q T e : ℝ}
    {p : Scales} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {τ : X → ℝ} {ν : X → ℝ → ℝ}

/-- Identify the inverse Fourier transform after removing the weight
from the Bochner class of the slow solution. -/
theorem recover {v U : p.Space E}
    (hd : ∀ᵐ k : ℝ, ∀ t : p.I, U k t = Symbol.raw v k t) (t : p.I) (a : ℝ) :
    synth volume (fun k => U k t) a = SlowSynthesis.synthesis 0 v t a := by
  unfold synth SlowSynthesis.synthesis
  apply integral_congr_ae
  filter_upwards [hd] with k hk
  simp only [SlowSynthesis.wave,SlowSynthesis.factor,p.clamp_eq,hk t,pow_zero,mul_one]

variable {P : X → {p : Scales // p.T = T}} {U : X → Slow T e}

/-- The original graph is the synthesis of its retimed pure density;
all time endpoint conventions are inherited from Step 1. -/
theorem output (P : X → {p : Scales // p.T = T})
    (v : ∀ x, (retime (P x)).Fourier (domain e) 1)
    (hd : ∀ x, ∀ᵐ k : ℝ, ∀ t : (retime (P x)).I, U x k t = Symbol.raw (v x) k t)
    (h : Regular T Q ν τ) (ht : ∀ x, 0 ≤ τ x) (hc : ∀ x, Change (τ x) T (ν x))
    (hlo : ∀ x, -(Q^2) ≤ clock T (ν x) (τ x)) :
    Represents T Q e τ ν (fun x => SlowProfile.output (v x))
      (fun x => pull (U x) (path h ht x)) := by
  refine represents U h ht hc hlo ?_
  intro x t hm a y _
  rw [SlowProfile.output_eq]
  exact congrArg (fun z : J e => (GraphIncrement.profile z y).re)
    (recover (v := v x) (U := U x) (hd x)
      ⟨t,Icc_subset_Icc_left (ht x) hm⟩ a).symm

/-- The output of Step 2 and the first term of the background in
Step 3(a), including the physical representation, constant extension,
all zeroed atomic coefficients, and strong convergence in the full
time-supremum norm. The input continuity is for unweighted paths. -/
theorem step_two
    (P : X → {p : Scales // p.T = T})
    (v : ∀ x, (retime (P x)).Fourier (domain e) 1)
    (hd : ∀ x, ∀ᵐ k : ℝ, ∀ t : (retime (P x)).I, U x k t = Symbol.raw (v x) k t)
    (hU : Continuous U)
    (h : Regular T Q ν τ) (ht : ∀ x, 0 ≤ τ x) (hc : ∀ x, Change (τ x) T (ν x))
    (hlo : ∀ x, -(Q^2) ≤ clock T (ν x) (τ x)) :
    let Y := fun x => pull (U x) (path h ht x)
    Represents T Q e τ ν (fun x => SlowProfile.output (v x)) Y ∧
    (∀ x, ∀ n : ℤ, Y x n = 0) ∧
    (∀ x, ∀ᵐ k ∂mixed, ∀ r s : Scale Q,
      r.val ≤ s.val → s.val = first T ν τ x → Y x k r = Y x k s) ∧
    (∀ x, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Primed Y x u) ∧
    Continuous (fun x => lifted (U x) (path h ht x)) :=
  ⟨output P v hd h ht hc hlo,fun _ n => atoms _ _ n,extend_left U h ht,
    fun _ _ hu => clock_primed hU h ht hu,continuous hU (path_joint h ht)⟩

end Physical
end Gsqg.SlowRetime
