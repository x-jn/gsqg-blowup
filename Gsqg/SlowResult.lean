module

public import Gsqg.SlowNumbers
public import Gsqg.SlowFlux

@[expose] public section

/-!
# Lemma 5.5 from the strip data

The analytic weights, the frequency multiplier and the projected velocity use
the same physical clock and the same exterior stream. The threshold is
uniform in the datum, the length of the time interval, and the final frequency
in its prescribed compact range.
-/

noncomputable section
open Set Filter MeasureTheory
namespace Gsqg.SlowResult
open VerticalJet SlowStrip
open StripTimes (q epsilon nextScale)
open TimeChange (Data Estimates speed freq transverse longitudinal)
open MovingFrame (Frame Mat)
open SlowProfile (output)
open SlowSymmetry (Valid Equation)
open SlowFlux (stream Realization)
open StripProjection (Class)
open Weighted (Front)
open LevelVelocity (Gd Kd slice transport)
open LevelGraph (W cylinder)
open LevelComparison (scalar)
open Partials (mixed)
open EarlyTrace (onTime)
open EarlyTensor (BddJet)
open GevreyBump (ρ)

variable {p : Scales} {m n : ℕ} {B : Front} {α D C₀ M R l K f d : ℝ}
    {ν β χ : ℝ → ℝ}
    {V : p.I → Class α D C₀ (D/(100*M)) R}
    {u : p.Fourier (domain B.ε) m}

def Solves (B : Front) (d l : ℝ) (ν β : ℝ → ℝ)
    (V : p.I → Class α D C₀ (D/(100*M)) R) (u : p.Fourier (domain B.ε) m) : Prop :=
  Valid u ∧ ‖u‖ ≤ epsilon l ^ 3 ∧ Equation B (Gd ρ α d) ν β (stream V) u

/-- Both the scalar transport equation and the Fourier equation refer to
the same vector. The norm in the late-time estimate is evaluated *after*
multiplication by the weight at that time. -/
structure Result (B : Front) (d l K : ℝ) (ν χ β : ℝ → ℝ)
    (V : p.I → Class α D C₀ (D/(100*M)) R) (u : p.Fourier (domain B.ε) m) : Prop where
  solution : Solves B d l ν β V u
  unique : ∀ g, Solves B d l ν β V g → g = u
  represents : Nonempty (Realization B p m α d (epsilon l ^ 3) ν β (stream V))
  gap : 3*p.L ≤ p.c
  small : epsilon l ^ 3 ≤ 1/32
  late : ∀ J : Set p.I,
    (∫⁻ k : ℝ, ⨆ t ∈ J, ENNReal.ofReal ((1 + p.scale t * |k|)^2 *
      Real.exp (p.scale p.T/16 * |k|) * ‖Scales.Symbol.raw u k t‖)) ≤ ENNReal.ofReal (epsilon l^3)
  admissible : LevelGraph.Admissible B.ε p.I (Weighted.p B) (output u)
  regular : ContDiffOn ℝ 1 (W (Weighted.p B) p.scale (output u)) (cylinder p.I)
  initial : slice (W (Weighted.p B) p.scale (output u)) 0 = scalar (Weighted.p B) 0
  profile : BddJet (m-1) K (onTime (T := p.T) (W (Weighted.p B) p.scale (output u)))
  bounds : ∀ t : p.I, ∀ i j : ℕ, i+j ≤ m → ∀ x,
    |mixed i j (slice (W (Weighted.p B) p.scale (output u)) t -
      scalar (Weighted.p B) 0) x| ≤ epsilon l^2
  equation : ∀ t : p.I, ∀ x : Point,
    let w := W (Weighted.p B) p.scale (output u)
    transport p.I w (χ t) (β t)
      (ν t • Kd ρ α d (slice w t) x + ExteriorPotential.velocity (V t) M x) t x.1 x.2 = 0

theorem Result.compatible {v : p.Fourier (domain B.ε) n}
    (h : Result B d l K ν χ β V u) (hn : m ≤ n)
    (h' : Solves B d l ν β V v) :
    SlowProjection.project hn v = u ∧ output v = output u := by
  obtain ⟨a⟩ := h.represents
  obtain ⟨hu,hh,he⟩ := h.solution
  exact SlowProjection.consistent h.admissible.narrow hn (by linarith [h.gap,p.L_pos])
    a.small a.representation h'.1 h'.2.1 h'.2.2 hu hh he

theorem Result.early {T : ℝ} {u : p.Fourier (domain B.ε) (n+2)}
    (h : Result B d l K ν χ β V u) (hs : Icc 0 T ⊆ p.I) :
    EarlyGraph.Slow n B l (n+2).factorial p.I (output u) p.scale ν χ β
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹))
      (fun z : EarlyKernel.Domain T =>
        ExteriorPotential.velocity (V ⟨z.1,hs z.1.property⟩) M z.2) := by
  have hg : p.L ≤ p.c := by linarith [h.gap,p.L_pos]
  have he : B.ε ≤ 1/10 := h.admissible.narrow
  obtain ⟨hu,hb,heq⟩ := h.solution
  exact ⟨hs,uniqueDiffOn_Icc p.time_pos,h.admissible,fun t x _ hy => hu.odd ⟨t,hs t.property⟩ x hy,
    fun x y hy => (heq x y hy).1,fun t => SlowProfile.spatial B.small.1 he hg ⟨t,hs t.property⟩,
    fun t => SlowProfile.physical B.small.1 he hg hb ⟨t,hs t.property⟩,h.regular,
    fun t => h.equation ⟨t,hs t.property⟩⟩

section Clock

variable {T P a c C τ S lo hi : ℝ} {A : ℝ → Mat} {Y : Frame T A} {b : ℝ → ℝ}

/-- The derivative is within the closed slab, including the endpoints. -/
theorem clock (hM : ContinuousOn A (Icc 0 T)) (hp : 0 < T)
    (h : Estimates T P α c C τ l (q l) S lo hi f Y b) {lam₀ : ℝ → ℝ}
    (he : ∀ t ∈ Icc 0 T, lam₀ t = freq f T Y.g t) :
    ContinuousOn (speed α (q l*P) T Y.g) (Icc 0 T) ∧
    ContinuousOn (transverse Y) (Icc 0 T) ∧
    ContDiffOn ℝ 1 lam₀ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt lam₀ (-2*longitudinal Y t*lam₀ t) (Icc 0 T) t := by
  have hR := Y.positive _ (right_mem_Icc.mpr hp.le)
  have hu : ContinuousOn Y.e (Icc 0 T) := fun t ht => (Y.de t ht).continuousWithinAt
  have hJ : ContinuousOn (fun t => MovingFrame.J (Y.e t)) (Icc 0 T) :=
    MovingFrame.J.continuous.comp_continuousOn hu
  have hdot {u v : ℝ → Point} (hi : ContinuousOn u (Icc 0 T))
      (hj : ContinuousOn v (Icc 0 T)) :
      ContinuousOn (fun t => MovingFrame.dot (u t) (A t (v t))) (Icc 0 T) :=
    (hi.fst.mul (hM.clm_apply hj).fst).add (hi.snd.mul (hM.clm_apply hj).snd)
  have hχ : ContinuousOn (longitudinal Y) (Icc 0 T) := hdot hu hu
  have hlam (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt lam₀ (-2*longitudinal Y t*lam₀ t) (Icc 0 T) t := by
    rw [he t ht]
    exact (h.derivative t ht).congr he (he t ht)
  have h₀ : ContinuousOn lam₀ (Icc 0 T) := fun t ht => (hlam t ht).continuousWithinAt
  refine ⟨fun t ht => (TimeChange.speed_derivative (χ := longitudinal Y) α _
    hR (Y.positive t ht) (Y.dg _ ht)).continuousWithinAt,
    (hdot hu hJ).add (hdot hJ hu),?_,hlam⟩
  have hi := uniqueDiffOn_Icc hp
  refine (contDiffOn_one_iff_derivWithin hi).mpr
    ⟨fun t ht => (hlam t ht).differentiableWithinAt,?_⟩
  exact ((continuousOn_const.mul hχ).mul h₀).congr (fun t ht => (hlam t ht).derivWithin (hi _ ht))

end Clock

set_option maxHeartbeats 1000000 in
theorem collect (B : Front) (he : B.ε ≤ 1/10) (m : ℕ) (hm : 1 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℝ in atTop,
      ∀ (p : Scales) (α D C₀ M R d : ℝ), 0 < α → α < 1 → 0 < d →
      2 ≤ R → 1 ≤ C₀ → 0 < D → 1 ≤ M → D/(100*M) ≤ R →
      3*p.L ≤ p.c → epsilon l ^ 3 ≤ 1/32 → ContDiffOn ℝ 1 p.scale p.I →
      ∀ (ν χ β : ℝ → ℝ) (V : p.I → Class α D C₀ (D/(100*M)) R),
      (∀ t ∈ p.I, HasDerivWithinAt p.scale (-2*χ t*p.scale t) p.I t) →
      Nonempty (Realization B p m α d (epsilon l ^ 3) ν β (stream V)) →
      (∃! u : p.Fourier (domain B.ε) m, Solves B d l ν β V u) →
      ∃ u : p.Fourier (domain B.ε) m, Result B d l K ν χ β V u := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨K,hK,h⟩ := SlowProfile.eventual_scalar B he n
    refine ⟨K,hK,?_⟩
    filter_upwards [h] with l hs
    intro p α D C₀ M R d hα ha hd hR hC hD hM hsize hgap hsmall hl ν χ β V hlam hr hu
    obtain ⟨u,hsol,hunique⟩ := hu
    obtain ⟨a⟩ := hr
    obtain ⟨hf,hb,heq⟩ := hsol
    have hg : p.L ≤ p.c := by linarith [p.L_pos]
    have hev := a.representation.evolves he hg hf hb heq
    obtain ⟨had,hreg,hinit,hjet,hmix⟩ := hs p a.flux u u hg hl hev hb
    refine ⟨u,⟨hf,hb,heq⟩,hunique,⟨a⟩,hgap,hsmall,fun J =>
      (SlowNumbers.integral hgap u J).trans (ENNReal.ofReal_le_ofReal hb),
      had,hreg,hinit,hjet,hmix,?_⟩
    have hh (t : p.I) : ContDiff ℝ 1 (stream V t) := by
      rw [stream,p.clamp_eq]
      exact (ExteriorPotential.smooth_real (V t) hR (by positivity) hsize hD hC hM).of_le (by simp)
    obtain ⟨_,ht⟩ := LevelVelocity.level (ν := ν) (β := β) GevreyBump.cutoff hα ha hd had
      (uniqueDiffOn_Icc p.time_pos) isClosed_Icc hl hlam
      (fun t ht => ((p.bar_pos t).trans_le (p.lower t ht)).ne')
      (Ψ := stream V) (fun t ht _ _ _ _ => (hh ⟨t,ht⟩).differentiable one_ne_zero _)
      (fun t ht x y hy => (heq x y hy).2 ⟨t,ht⟩)
    exact fun t x => ht t t.property x.1 x.2 _ (fun _ _ => SlowFlux.velocity V hh t x)

section Theorem

variable {a c C τ c₀ lo hi : ℝ}

set_option maxHeartbeats 1400000 in
/-- Lemma 5.5 for a clock already represented in the slow norm. All
auxiliary ODE, nonlinear estimates and external Taylor coefficients are
constructed inside the proof. -/
theorem at_scales (B : Front) (he : B.ε ≤ 1/10) (m : ℕ) (hm : 1 ≤ m)
    (hα : 0 < α) (ha : α < 1) (hA : 1 ≤ a) (hC : 1 ≤ C) (hV : 1 ≤ C₀)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℝ in atTop,
      let Q := q l
      let D := Real.exp (α/100*Real.sqrt l)
      let M := Q^a
      let d := D/(100*M)
      ∀ f ∈ Icc lo hi, ∀ p : Scales, p.c = Q^(-(3*a+1))*D → p.L = l^2 →
      ∀ (P c τ S : ℝ) {A : ℝ → Mat} (Y : Frame p.T A) (b : ℝ → ℝ),
      ContinuousOn A p.I → (∀ t ∈ p.I, FirstStretch.Box (A t) (C*P)) →
      Data p.T P c C τ l (nextScale l) Q Y b →
      Estimates p.T P α c C τ l Q S lo hi f Y b →
      (∀ t : p.I, p.scale t = freq f p.T Y.g t) →
      ∀ V : p.I → Class α D C₀ d (D*Q^1000), Continuous V →
      ∃ u : p.Fourier (domain B.ε) m, Result B d l K
        (speed α (Q*P) p.T Y.g) (longitudinal Y) (transverse Y) V u := by
  obtain ⟨K,hK,hout⟩ := collect B he m hm
  obtain ⟨L,_,hsolve⟩ := SlowFlux.physical B he hα ha m hm
  refine ⟨K,hK,?_⟩
  filter_upwards [hout,SlowNumbers.at_scales B m hα ha hA L,
    SlowExternal.at_scales m hα ha he hA hV hC hlo hlh,SlowNumbers.data hα ha C]
    with l ho hn hx hd
  intro Q D M d f hf p hc hl P c τ S A Y b hA' hM hdata hest heq V hV'
  obtain ⟨ht,hν,hβ⟩ := hd hM hdata
  obtain ⟨hr,hr₁,h8,h2,h1,hbound⟩ := hn
  obtain ⟨hgap,hnum⟩ := hbound p ht hl hc
  obtain ⟨hχ,hF,hY⟩ := hx f hf p hc Y hdata.size hdata.growth heq V hV'
  obtain ⟨hv,hb,hlam,hlam'⟩ := clock hA' p.time_pos hest
    (lam₀ := p.scale) (fun t ht => heq ⟨t,ht⟩)
  let v : C(p.I,ℝ) := ⟨fun t => speed α (Q*P) p.T Y.g t,continuousOn_iff_continuous_domRestrict.mp hv⟩
  let w : C(p.I,ℝ) := ⟨fun t => transverse Y t,continuousOn_iff_continuous_domRestrict.mp hb⟩
  have hp : 1 ≤ Q := StripTimes.q_ge_one l
  have hD : 0 < D := Real.exp_pos _
  have hsize : d ≤ D*Q^1000 :=
    (div_le_self hD.le (by linarith : 1 ≤ 100*M)).trans
      (le_mul_of_one_le_right hD.le (one_le_pow₀ hp))
  have hH : 0 ≤ Q^4 := by positivity
  have hv' (t : p.I) : ‖v t‖ ≤ Q^4 := hν t t.property
  have hw' (t : p.I) : ‖w t‖ ≤ Q^4 := hβ t t.property
  have hB := hnum (Q^4) hH le_rfl v w hv' hw'
  obtain ⟨u,hu⟩ := hsolve p d (Q^4) h8 hH v w hv' hw'
    (speed α (Q*P) p.T Y.g) (transverse Y) (fun _ => rfl) (fun _ => rfl)
    D M C₀ (D*Q^1000) h2 hV hD h1 V hχ hF _ _ _ hr hr₁
    (by linarith [p.L_pos]) hY hB
  exact ho p α D C₀ M (D*Q^1000) d hα ha (by linarith) h2 hV hD h1 hsize
    hgap hB.small hlam _ _ _ V hlam' u hu

set_option maxHeartbeats 800000 in
/-- Instantiate the clock, moving minimum and the analytic scale from
(H1)–(H2), then solve for every continuous exterior datum (H3). -/
theorem st_slow (B : Front) (he : B.ε ≤ 1/10) (m : ℕ) (hm : 1 ≤ m)
    (hα : 0 < α) (ha : α < 1) (hA : 1 ≤ a) (hc : 0 < c) (hC : 1 ≤ C)
    (hV : 1 ≤ C₀) (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ l : ℝ in atTop,
      let Q := q l
      let D := Real.exp (α/100*Real.sqrt l)
      let M := Q^a
      let d := D/(100*M)
      ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) {A : ℝ → Mat} (Y : Frame T A) (b : ℝ → ℝ),
      ContinuousOn A (Icc 0 T) → (∀ t ∈ Icc 0 T, FirstStretch.Box (A t) (C*P)) →
      Data T P c C τ l (nextScale l) Q Y b →
      ∃ p : Scales, p.T = T ∧ p.c = Q^(-(3*a+1))*D ∧ p.L = l^2 ∧
        p.scale T = f ∧
        (∀ t ∈ Icc 0 T, p.scale t = freq f T Y.g t ∧
          p.bar t = running (freq f T Y.g) t) ∧
        ∀ V : p.I → Class α D C₀ d (D*Q^1000), Continuous V →
        ∃ u : p.Fourier (domain B.ε) m, Result B d l K
          (speed α (Q*P) T Y.g) (longitudinal Y) (transverse Y) V u := by
  obtain ⟨K,hK,h⟩ := at_scales B he m hm hα ha hA hC hV hlo hlh
  refine ⟨K,hK,?_⟩
  filter_upwards [h,TimeChange.st_t hα ha hc hC hlo hlh hτ hc₀,eventually_gt_atTop 0]
    with l hsolve hclock hl
  intro Q D M d f hf T P A Y b hA' hM hdata
  have heq := hclock f hf T P Y b hdata
  have hp := zero_lt_one.trans_le hdata.scale
  have hT : 0 < T := (show 0 < τ*l^40/P by positivity).trans_le hdata.window
  have hQ : 0 < Q := StripTimes.q_pos _
  have hD : 0 < D := Real.exp_pos _
  obtain ⟨p,rfl,hp,hL,hs⟩ := of_clock heq hT hl
    (show 0 < Q^(-(3*a+1))*D by positivity)
  exact ⟨p,rfl,hp,hL,(hs _ (right_mem_Icc.mpr hT.le)).1.trans heq.terminal,hs,
    hsolve f hf p hp hL P c τ _ Y b hA' hM hdata heq (fun t => (hs t t.property).1)⟩

end Theorem

end Gsqg.SlowResult
