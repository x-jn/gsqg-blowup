module

public import Gsqg.FirstGraphInitial
public import Gsqg.FirstGraphBound
public import Gsqg.FirstRemainder
public import Gsqg.FirstPeriodize
public import Gsqg.FirstWaveInitial

@[expose] public section

/-!
# From the selected first-strip graph to the periodic initial scalar

All derivative bounds are chosen before the input forcing. The vertical
slope comes from the level-set admissibility at the initial time. High
derivatives can be large at the fixed first scale. We use the actual level
integral and the same graph that occurs in the evolution.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Real ContDiff

namespace Gsqg.FirstGraphResult

open Weighted (Front)
open FirstMass (Family Scalar)
open FirstRemainder (Scale Linear Selected)
open FirstGraphInitial (graph)
open LevelComparison (Bounded domain scalar rescale)
open LevelGraph (bands Admissible W)
open CriticalBand (Thin)
open StripSpace (Parameters)

set_option maxHeartbeats 600000
set_option maxRecDepth 2000

variable {F : Front} {m : ℕ} {α C Z U D t l P : ℝ} {s : Scale}
  {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
  {r u : Field} {I : Set ℝ} {G : LevelGraph.Point → ℝ}

theorem bounded_add (hr : Bounded (domain F.ε) m C r)
    (hu : Bounded (domain F.ε) m D u) :
    Bounded (domain F.ε) m (C+D) (r+u) := by
  refine ⟨hr.reg.add hu.reg,fun k hk x hx => ?_⟩
  have hs : UniqueDiffOn ℝ (domain F.ε) :=
    uniqueDiffOn_univ.prod (LevelGraph.unique_bands F.small.1)
  rw [iteratedFDerivWithin_add_apply ((hr.reg.of_le (by exact_mod_cast hk)) x hx)
    ((hu.reg.of_le (by exact_mod_cast hk)) x hx) hs hx]
  exact (norm_add_le _ _).trans (add_le_add (hr.bound k hk x hx) (hu.bound k hk x hx))

/-- The slope at the initial time is unchanged by horizontal scaling. -/
theorem small (h : Admissible F.ε I (Weighted.p F) G) (ht : t ∈ I)
    (hr : ContDiffOn ℝ 1 r (domain F.ε))
    (he : EqOn r (rescale G t l) (domain F.ε)) :
    FirstGraphBound.Small F.ε r := by
  rintro ⟨x,y⟩ hz
  have hz' : ((t,l*x),y) ∈ LevelGraph.shape I (bands F.ε) := ⟨⟨ht,trivial⟩,hz.2⟩
  have hd := (hr.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt.comp_hasDerivWithinAt
    (s := bands F.ε) y
    (((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
    (fun _ hy => ⟨trivial,hy⟩)
  have hd' := (h.smooth.differentiableOn one_ne_zero _ hz').hasFDerivWithinAt.comp_hasDerivWithinAt
    (s := bands F.ε) y
    (((hasDerivAt_const y (t,l*x)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
    (fun _ hy => ⟨⟨ht,trivial⟩,hy⟩)
  have H : HasDerivWithinAt (fun v => r (x,v))
      (fderivWithin ℝ G (LevelGraph.shape I (bands F.ε)) ((t,l*x),y) ((0,0),1))
      (bands F.ε) y := hd'.congr (fun v hv => he (show (x,v) ∈ domain F.ε from ⟨trivial,hv⟩))
        (he hz)
  have hy := LevelGraph.unique_bands h.positive y hz.2
  rw [← hd.derivWithin hy]
  change ‖derivWithin (fun v => r (x,v)) (bands F.ε) y‖ ≤ _
  rw [H.derivWithin hy]
  exact (h.slope _ hz').trans (by norm_num)

theorem periodic (hp : ∀ X Y, r (X+P,Y) = r (X,Y)) (p : ℝ → ℝ) (X Y : ℝ) :
    scalar p r (X+P,Y) = scalar p r (X,Y) := by
  apply integral_congr_ae
  filter_upwards with y
  change {v | Y-r (X+P,v) < v}.indicator p y = {v | Y-r (X,v) < v}.indicator p y
  simp only [hp]

/-- Off the closed bands the signed density vanishes, so the values of the
chosen representative there have no effect on the physical scalar. -/
theorem scalar_congr (he : EqOn r u (domain F.ε)) :
    scalar (Weighted.p F) r = scalar (Weighted.p F) u := by
  funext z
  apply integral_congr_ae
  filter_upwards with y
  change {v | z.2-r (z.1,v) < v}.indicator (Weighted.p F) y =
    {v | z.2-u (z.1,v) < v}.indicator (Weighted.p F) y
  by_cases hy : y ∈ bands F.ε
  · simp only [Set.indicator,mem_ofPred_eq,he (show (z.1,y) ∈ domain F.ε from ⟨trivial,hy⟩)]
  have hz := LevelVelocity.support_p F y (fun h =>
    hy (h.imp (fun a => interior_subset a) (fun a => interior_subset a)))
  simp only [Set.indicator,hz,ite_self]

/-- The constants come from one front thickness, common to all orders. -/
def Tower (ha : 0 < α) (h1 : α < 1) (F : Front) : Prop :=
  ∀ n : ℕ, ∃ R > 0, GraphEndpoint.Control ha h1 F (n+1) R

theorem tower (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∀ F : Front, F.ε ≤ e → Tower ha h1 F := by
  obtain ⟨e,he,h⟩ := GraphEndpoint.uniform ha h1
  refine ⟨e,he,fun F hF n => ?_⟩
  obtain ⟨R,hR,hr⟩ := h F hF (n+1)
  exact ⟨R,hR,hr _ le_rfl⟩

theorem correction (w : Linear s ha h1 hf C Z U D) (h : Tower ha h1 F) :
    ∃ B : ℕ → ℝ, ∀ {A : Family F} {b : Scalar} {f : Family F},
      FirstMass.Admissible s.L s.l s.m f → Selected s ha h1 hf A b f →
        ∀ n, Bounded (domain F.ε) n (B n) (graph s.l s.T s.m f) := by
  choose R hp hc using h
  have hL := s.pos
  exact ⟨fun n => 2^n * ((1+4*s.l)^n * (R n * ((s.L^73)⁻¹ * (s.L^250)⁻¹))),
    fun had hsel n =>
      FirstGraphInitial.difference w.ready hsel.graph (hc n) (hp n).le s.grid had.cont
        (by positivity) had.ball⟩

/-- The chosen physical bound already includes the inverse rescaling. -/
def data (s : Scale) (G : LevelGraph.Point → ℝ) (F : Front) (t : ℝ) :=
  FirstPeriodize.lift (s.l/s.m)
    (LevelVelocity.slice (W (Weighted.p F) (fun _ => s.l) G) t)

set_option maxHeartbeats 2400000 in
theorem result (he : F.ε ≤ 1/10) (hs : s.l/s.m ≤ 1) (B : ℕ → ℝ) :
    ∃ M : ℕ → ℝ, (∀ k, 0 < M k) ∧
    ∀ {a : Parameters}, s.l/s.m = a.δ → (∀ k, M k ≤ a.fixedBound 0 k) →
    ∀ {r : Field}, (∀ n, Bounded (domain F.ε) n (B n) r) →
      (∀ X Y, r (X+2*π/(s.l/s.m),Y) = r (X,Y)) →
    ∀ {I : Set ℝ} {G : LevelGraph.Point → ℝ} {t : ℝ}, UniqueDiffOn ℝ I → t ∈ I →
      Admissible F.ε I (Weighted.p F) G →
      (∀ x, ∀ y ∈ bands F.ε, G ((t,-x),-y) = -G ((t,x),y)) →
      EqOn r (rescale G t s.l) (domain F.ε) →
      StripMap.FirstResult a (data s G F t) := by
  obtain ⟨K,hK⟩ := FirstGraphBound.regular_vertical F he B
  have hd : 0 < s.l / s.m := div_pos s.weight (by exact_mod_cast s.grid)
  refine ⟨fun k => max 1 (((s.l/s.m)⁻¹)^k * K k),
    fun k => zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro a hδ hM r hr hp I G t hi ht hg ho heq
  obtain ⟨hsmooth,hb⟩ := hK r hr
    (small hg ht (by simpa only [Nat.cast_one] using (hr 1).reg) heq)
  have he' : scalar (Weighted.p F) r =
      LevelVelocity.slice (W (Weighted.p F) (fun _ => s.l) G) t :=
    (scalar_congr heq).trans (LevelComparison.scalar_eq _ _ _ (fun _ => s.l))
  have hper := periodic hp (Weighted.p F)
  rw [he'] at hsmooth hb hper
  have even (z : Point) : LevelVelocity.slice (W (Weighted.p F) (fun _ => s.l) G) t (-z) =
      LevelVelocity.slice (W (Weighted.p F) (fun _ => s.l) G) t z :=
    hg.W_even (lam := fun _ => s.l) hi ht z.1 z.2 ho
  unfold data
  refine FirstPeriodize.result' (C := K) (w := LevelVelocity.slice
      (W (Weighted.p F) (fun _ => s.l) G) t) hd hs hsmooth hper even ?_ hb
    (fun k => (le_max_right _ _).trans (hM k)) hδ
  intro z
  have hh := hg.W_bounds (lam := fun _ => s.l) hi ht z.1 z.2 ho
    (fun y hy => (LevelVelocity.positive_p F y hy).symm ▸ sq_nonneg _) (LevelVelocity.mass_p F)
  exact ⟨hh.1,fun hy => hh.2.1 (by linarith),fun hy => hh.2.2 (by linarith)⟩

/-- Fixed derivative constants are chosen uniformly in the source and
the steering data. The initial graph time may be written as s = −T or
as physical time zero. -/
def Yields (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (u : Field) : Prop :=
  ∃ M : ℕ → ℝ, (∀ k, 0 < M k) ∧
    ∀ {a : Parameters}, s.l/s.m = a.δ → (∀ k, M k ≤ a.fixedBound 0 k) →
    ∀ {A : Family F} {b : Scalar} {f : Family F},
      FirstMass.Admissible s.L s.l s.m f → Selected s ha h1 hf A b f →
    ∀ {I : Set ℝ} {G : LevelGraph.Point → ℝ} {t : ℝ}, UniqueDiffOn ℝ I → t ∈ I →
      Admissible F.ε I (Weighted.p F) G →
      (∀ x, ∀ y ∈ bands F.ε, G ((t,-x),-y) = -G ((t,x),y)) →
      EqOn (u + graph s.l s.T s.m f) (rescale G t s.l) (domain F.ε) →
      StripMap.FirstResult a (data s G F t)

theorem uniform (he : F.ε ≤ 1/10) (hs : s.l/s.m ≤ 1)
    (w : Linear s ha h1 hf C Z U D) (h : Tower ha h1 F)
    (hu : ∃ B : ℕ → ℝ, ∀ n, Bounded (domain F.ε) n (B n) u)
    (hp : ∀ X Y, u (X+2*π/(s.l/s.m),Y) = u (X,Y)) : Yields s ha h1 hf u := by
  obtain ⟨B,hB⟩ := hu
  obtain ⟨Q,hQ⟩ := correction w h
  obtain ⟨M,hM,hresult⟩ := result he hs (fun n => B n + Q n)
  refine ⟨M,hM,?_⟩
  intro a hδ hfix A b f had hsel I G t hi ht hg ho heq
  refine hresult hδ hfix (r := u + graph s.l s.T s.m f)
    (fun n => bounded_add (hB n) (hQ had hsel n)) ?_ hi ht hg ho heq
  intro X Y
  rw [Pi.add_apply,Pi.add_apply,hp,FirstGraphInitial.periodic s.weight s.grid]

open WaveBootstrap (shift)

set_option maxRecDepth 4096 in
/-- Specialize to the prescribed physical wave and its actual initial
amplitude. One family of constants works for all selected remainders. -/
theorem initial (he : F.ε ≤ 1/10) (hs : s.l/s.m ≤ 1)
    (w : Linear s ha h1 hf C Z U D) (h : Tower ha h1 F)
    {e : WaveResolvent.Space F 0} {R c : ℝ} {K B : ℕ → ℝ}
    (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le e)
    (hb : WaveResolvent.Bounds F ha h1 s.l s.μ c B)
    (hB : ∀ m, WaveRadius.Bound (shift (V.A m)) (shift (V.B m)) s.μ R (K m))
    (hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0))
    (hR : 2 * StripWave.terminal s.L ≤ R) :
    Yields s ha h1 hf
      (FirstWaveInitial.profile (V.Z 0) (StripWave.amplitude s.L s.l (-s.T)) s.l) := by
  obtain ⟨hhigh,_,hp⟩ := FirstWaveInitial.initial V hb hB hv
    s.pos s.time.le s.weight s.grid hR
  exact uniform he hs w h hhigh hp

end Gsqg.FirstGraphResult
