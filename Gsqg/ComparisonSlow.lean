module

public import Gsqg.ComparisonProfiles
public import Gsqg.SlowResult

@[expose] public section

/-!
# The slow graph for a realized outer stage

The extension of the running frequency in the Fourier construction agrees
with the physical frequency only on the closed time slab. Replace it on
that slab, including both endpoint derivatives, before restricting the
physical velocity to the moving joining time.
-/

noncomputable section
namespace Gsqg.ComparisonSlow

open Set Filter Real StripSpace StripSource StripProjection FirstStretch Scales
open Outer ComparisonAssembly ComparisonExterior
open ComparisonResidual (weight kernel)
open TimeChange (Data Estimates freq speed transverse longitudinal)
open LevelGraph (W cylinder)
open LevelVelocity (slice transport_differential)
open StripTimes (q nextScale)
open MovingFrame (Frame Mat)
open VerticalJet (Jet)
open SlowProfile (output)
open scoped Topology ContDiff

set_option maxRecDepth 16000

variable {m : ℕ} {P : Weighted.Front} {α T D M R CV Cw c C τ l S f lo hi : ℝ}

theorem change_scale {H a : ℝ} {I : Set ℝ} {Y : LevelGraph.Point → ℝ}
    {lam lam' ν χ β : ℝ → ℝ} {g : Point → Point} {V : EarlyKernel.Domain a → Point}
    (h : EarlyGraph.Slow m P l H I Y lam ν χ β g V)
    (hl : EqOn lam lam' I) : EarlyGraph.Slow m P l H I Y lam' ν χ β g V := by
  have hw : EqOn (W (Weighted.p P) lam' Y) (W (Weighted.p P) lam Y) (cylinder I) := by
    rintro ⟨⟨t,x⟩,y⟩ hx
    rw [LevelGraph.W_eq_profile,LevelGraph.W_eq_profile,hl hx.1.1]
  have hsm := h.smooth.congr hw
  refine ⟨h.sub,h.regular,h.admissible,h.odd,h.initial,?_,?_,hsm,?_⟩
  · intro t
    rw [← hl (h.sub t.property)]
    exact h.slices t
  · intro t
    rw [← hl (h.sub t.property)]
    exact h.size t
  · intro t x
    have ht := h.sub t.property
    have hs : slice (W (Weighted.p P) lam' Y) t = slice (W (Weighted.p P) lam Y) t :=
      funext fun z => hw (show ((t.val,z.1),z.2) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)
    have he := h.equation t x
    dsimp only at he ⊢
    rw [transport_differential h.smooth h.regular ht] at he
    rw [transport_differential hsm h.regular ht,hs,
      fderivWithin_congr' hw (show ((t.val,x.1),x.2) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)]
    exact he

def read (p : SlowStrip.Scales) (hp : p.T = T)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (t : p.I) : Class α D CV (D/(100*M)) R :=
  V ⟨t,t.property.1,t.property.2.trans_eq hp⟩

/-- The same Fourier solution with all its estimates and uniqueness
property is retained, including the running minimum. -/
def Spectral (P : Weighted.Front) (m : ℕ) (l Cw K : ℝ) (lam ν χ β : ℝ → ℝ)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (Y : LevelGraph.Point → ℝ) : Prop :=
  ∃ (p : SlowStrip.Scales) (hp : p.T = T) (u : p.Fourier (VerticalJet.domain P.ε) (m+2)),
    p.c = q l ^ (-(3*(Cw+6)+1)) * D ∧ p.L = l^2 ∧
    (∀ t ∈ Icc 0 T, p.scale t = lam t ∧ p.bar t = SlowStrip.running lam t) ∧
    SlowResult.Result P (D/(100*M)) l K ν χ β (read p hp V) u ∧ Y = output u

theorem Spectral.slow {a K : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    (h : Spectral P m l Cw K lam ν χ β V Y) (ht : a ≤ T) :
    EarlyGraph.Slow m P l (m+2).factorial (Icc 0 T) Y lam ν χ β
      (VelocityPhysical.cutoff α GevreyBump.ρ (D/(100*M)))
      (fun z : EarlyKernel.Domain a =>
        ExteriorPotential.velocity (V (EarlyStability.incl ht z.1)) M z.2) := by
  obtain ⟨p,rfl,u,_,_,he,hs,rfl⟩ := h
  exact change_scale (hs.early (Icc_subset_Icc_right ht)) fun _ h => (he _ h).1

/-- Local order-dependent estimates, before the choice of the physical
slab, frame, or exterior field. -/
def Local (P : Weighted.Front) (m : ℕ) (α C CV Cw lo hi l : ℝ) : Prop :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^(Cw+6)
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {f T P₀ c τ S R : ℝ} {A : ℝ → Mat} (F : Frame T A) (b : ℝ → ℝ),
      f ∈ Icc lo hi → 0 < T → R = Widths.Rb α l → ContinuousOn A (Icc 0 T) →
      (∀ t ∈ Icc 0 T, FirstStretch.Box (A t) (C*P₀)) →
      Data T P₀ c C τ l (nextScale l) Q F b →
      Estimates T P₀ α c C τ l Q S lo hi f F b →
      ∀ V : Icc 0 T → Class α D CV (D/(100*M)) R, Continuous V →
        ∃ Y, Spectral P m l Cw K (freq f T F.g)
          (speed α (Q*P₀) T F.g) (longitudinal F) (transverse F) V Y

theorem local_bounds (P : Weighted.Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 2 ≤ Cw)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop, Local P m α C CV Cw lo hi l := by
  obtain ⟨K,hK,h⟩ := SlowResult.at_scales P he (m+2) (by omega) hα h₁
    (show 1 ≤ Cw+6 by linarith) hC hV hlo hlh
  filter_upwards [h,eventually_gt_atTop 0] with l hs hl
  refine ⟨K,hK,?_⟩
  intro f T P₀ c τ S R A F b hf ht hR hA hb hd hc V hV
  subst R
  have hQ := StripTimes.q_pos l
  obtain ⟨p,rfl,hp,hL,hscale⟩ := SlowStrip.of_clock hc ht hl
    (show 0 < q l ^ (-(3*(Cw+6)+1)) * exp (α/100 * √l) by positivity)
  obtain ⟨u,hu⟩ := hs f hf p hp hL P₀ c τ S F b hA hb hd hc
    (fun t => (hscale t t.property).1) V hV
  exact ⟨output u,p,rfl,u,hp,hL,hscale,hu,rfl⟩

variable {a : Parameters} {γ c₀ : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {u : ComparisonClock.Clock s c₀ lo hi f} {x : a.enlarge.space}
  {Y : LevelGraph.Point → ℝ} {K : ℝ}

def Selection (P : Weighted.Front) (m : ℕ) (K : ℝ) (I : Inputs s γ GevreyBump.ρ CV Cw)
    (_u : ComparisonClock.Clock s c₀ lo hi f)
    (x : a.enlarge.space) (Y : LevelGraph.Point → ℝ) :=
  Spectral (M := ComparisonScales.depth (a.L 0) Cw n)
    P m (L (a.L 0) n) Cw K (freq f (time (a.L 0)) (s.frame x).g)
    (weight (s.frame x) a.α n) (longitudinal (s.frame x)) (transverse (s.frame x))
    (fun t => I.E.V (x,t)) Y

theorem Selection.slow (h : Selection P m K I u x Y) :
    ComparisonProfiles.Slow P m I u x Y := by
  unfold ComparisonProfiles.Slow
  rw [funext (V₀_restrict I.E x (u.join x).stop.le)]
  exact Spectral.slow h (u.join x).stop.le

set_option maxHeartbeats 700000 in
/-- Solve at one order for the entire domain of the outer map. The
higher order is chosen once, before specifying any point of this domain. -/
theorem realize (I : Inputs s γ GevreyBump.ρ CV Cw) (u : ComparisonClock.Clock s c₀ lo hi f)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (h : Local P m a.α C CV Cw lo hi (L (a.L 0) n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Y : a.enlarge.space → LevelGraph.Point → ℝ,
      ∀ x, Selection P m K I u x (Y x) := by
  obtain ⟨K,hK,h⟩ := h
  have hR : Widths.Rb a.α (a.L n) = Widths.Rb a.α (L (a.L 0) n) :=
    congrArg _ (congrFun I.G.scales n)
  refine ⟨K,hK,?_⟩
  have ex (x : a.enlarge.space) : ∃ Y, Selection P m K I u x Y :=
    h (s.frame x) (ComparisonClock.reference s x) u.frequency
      ((u.join x).start.trans (u.join x).stop) hR (s.valid x).cont
      (fun t ht => EarlyStretch.box_of_norm ((s.valid x).size t ht))
      (ComparisonClock.data s hb hlog hτ hτ' x) (u.estimates x)
      (fun t => I.E.V (x,t)) (I.E.V.continuous.comp (continuous_const.prodMk continuous_id))
  choose Y hY using ex
  exact ⟨Y,hY⟩

end Gsqg.ComparisonSlow
