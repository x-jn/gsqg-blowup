module

public import Gsqg.OuterResponse
public import Gsqg.ComparisonExterior
public import Gsqg.StripVelocityEarly
public import Gsqg.StripMatrixLate
public import Gsqg.ComparisonProfiles

@[expose] public section

/-!
# The assigned matrices for (S4) and the outer response

All matrix bounds refer to the derivative of the joined scalar's velocity.
The thresholds work even when the order of the early construction grows
with the current scale. Both exterior terms are evaluated on the full
time interval and on the entire horizontal axis.
-/

noncomputable section
namespace Gsqg.StripMatrixAssigned

open Set Filter Real StripSpace StripSource Outer Scales FirstStretch MovingFrame
open StripVelocityCore (beta)
open StripVelocityEarly (st_S4_early continuous_trace)
open StripTimes (epsilon)
open ComparisonExterior (Fields V₀ V₁ roughCost)
open ComparisonGeneral (Constants)
open scoped Topology InnerProductSpace

set_option maxRecDepth 16000

variable {α γ c C τ c₀ lo hi CV Cw cA CA : ℝ} {P : Weighted.Front}
  {a : Parameters} {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {k : Constants} {m : ℕ}

/-- The growing mode itself gives a negative test vector for D. -/
theorem negative {hα : 0 < α} {h1 : α < 1} {f u K G : ℝ} {z}
    (g : WaveCone.Frozen P hα h1 f u K G z) :
    WeightedBlock.m P (Dispersion.input hα h1 le_rfl f) < 0 := by
  refine WeightedBlock.m_negative_of_test P _ z.1 ?_
  rw [Coercivity.form,g.eigen.1.2.1,inner_smul_right,g.eigen.1.2.2.1,mul_one,Complex.ofReal_re]
  exact neg_neg_of_pos (pow_pos g.pos 2)

theorem band_size {T K : ℝ} {V : Velocity}
    (h : EarlyGraph.BandField m K (ComparisonGeneral.restrict T V))
    {t : ℝ} (ht : t ∈ Icc 0 T) {z : Point} (hz : |z.2| ∈ Icc (17/20:ℝ) (23/20)) :
    ‖V t z‖ ≤ K := by
  have h' : z ∈ EarlyGraph.region := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  simpa only [norm_iteratedFDerivWithin_zero,ComparisonGeneral.restrict] using
    (h.bounds ⟨t,ht⟩).bound 0 (Nat.zero_le _) z h'

def cost (α c Cw l : ℝ) :=
  EarlyGraph.coarse α l (2^(0+1:ℕ)) (ExteriorPotential.exponent (Cw+6)) +
    EarlyGraph.rough α l (roughCost α 0) ((α*c/2)/2)

theorem cheap (hα : 0 < α) (hc : 0 < c) (Cw : ℝ) :
    ∀ᶠ l : ℝ in atTop, cost α c Cw l ≤ epsilon l :=
  EarlyGraph.cost hα (by positivity : 0 < (α*c/2)/2) _ _ _

theorem exterior (E : Fields I) (he : a.c = a.α*c/2)
    (h : cost a.α c Cw (L (a.L 0) n) ≤ epsilon (L (a.L 0) n))
    (x : a.enlarge.space) {t : ℝ} (ht : t ∈ Icc 0 (time (a.L 0)))
    (z : Point) (hz : |z.2| ∈ Icc (17/20:ℝ) (23/20)) :
    ‖(V₀ I.E x + V₁ E.u x) t z‖ ≤ epsilon (L (a.L 0) n) := by
  have h₀ := ComparisonExterior.analytic I.E x E.constant E.ready le_rfl 0
  have h₁ := ComparisonExterior.rough E.u x ha hu E.gap le_rfl 0
  have he' : a.enlarge.c = a.α*c/2 := he
  rw [he'] at h₁
  exact (norm_add_le _ _).trans ((add_le_add (band_size (z := z) h₀ ht hz)
    (band_size (z := z) h₁ ht hz)).trans h)

variable (p : Profiles I P k m c₀ lo hi)

theorem h2 (hb : 2 ≤ a.L 0) (hlog : 8 ≤ log (a.L 0)) (ht : 0 < τ) (ht' : τ ≤ 1)
    (x : a.enlarge.space) :
    TimeChange.H2 (p.clock.joining x) (time (a.L 0)) c C (H (a.L 0) n)
      (L (a.L 0) n) (TimeChange.longitudinal (s.frame x)) (ComparisonClock.reference s x)
      (TimeChange.transverse (s.frame x)) :=
  (ComparisonClock.data s hb hlog ht.le ht' x).h2.restrict (p.clock.interval x).1.le

structure Early (w : p.Section) : Prop where
  cont : ∀ x, Continuous fun t : Icc 0 (time (a.L 0)) => p.A w x t
  trace : ∀ x t, t ∈ Icc 0 (time (a.L 0)) → traceless (p.A w x t)
  bound : ∀ x t, t ∈ Icc 0 (time (a.L 0)) →
    TimeChange.clock (time (a.L 0)) (Profiles.ν (s := s) x) t ≤
      -FirstScale.duration c₀ p.f (L (a.L 0) (n+1)) →
    ‖p.A w x t - EarlyStretch.base (beta a.α P.ε (Weighted.p P))‖ ≤
      Q (a.L 0) (n+1) * (Q (a.L 0) (n+1))⁻¹ ^ 500

set_option maxHeartbeats 1400000 in
/-- The stability estimates hold for any strip order m. Only the
physical growth rate c₀, fixed before m, occurs in the threshold. -/
theorem early (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (hα : 0 < α) (h1 : α < 1) (hc₀ : 0 < c₀) (Cw : ℝ) :
    0 < beta α P.ε (Weighted.p P) ∧
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b →
    ∀ {γ c C τ CV lo hi η : ℝ} {ha : 0 < a.α} {hu : a.α < 1}
      {hd : StripData.Conclusions a.enlarge} {v : Family a.enlarge (time (a.L 0))}
      {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
      {I : Inputs s γ GevreyBump.ρ CV Cw} {k : Constants} {m : ℕ}
      (p : Profiles I P k m η lo hi), k.c = c₀ →
    ∀ w : p.Section, p.resolved he w → Early p w := by
  obtain ⟨hp,K,_,h⟩ := st_S4_early P he GevreyBump.cutoff TruncatedDrift.gevrey_window
    hα h1 hc₀ (Cw+6)
  have h' := h.and ((ComparisonGeneral.graph P he).and
    (StripTimes.tendsto_q.eventually_ge_atTop (K 500)))
  obtain ⟨l,hl⟩ := eventually_atTop.mp h'
  refine ⟨hp,?_⟩
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop 1] with b hb hb'
  intro a heq hL γ c C τ CV lo hi η ha hu hd v n s I k m p hk w hw
  subst α b
  obtain ⟨hbound,hgraph,hq⟩ := hl _ (hb.trans (initial_le_L hb' n))
  have hq' : K 500 ≤ Q (a.L 0) (n+1) := hq
  have hd' : 0 < ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n :=
    StripVelocityEarly.length_pos a.α (Cw+6) (L (a.L 0) n)
  have hr (x : a.enlarge.space) := continuous_trace hu hd'
    (hw x).comparison.smooth.continuousOn (hw x).comparison.profile
  refine ⟨fun x => continuousOn_iff_continuous_domRestrict.mp (hr x).1,fun x => (hr x).2,?_⟩
  intro x t ht hs
  have d := p.data x
  have hg := hgraph ha hu hd' (k.lo_pos.trans_le d.frequency) d.join.start d.join.stop
    (ComparisonGeneral.matrix_cont I.G x) d.graph
  obtain ⟨Z₁,hz⟩ := d.windows
  have hh := (hw x).bound
  rw [hk] at hh
  have hu' := (hw x).comparison.smooth.continuousOn
  have hv := hbound hh d.join.late.rescale hg.admissible hz hu' (hw x).comparison.profile
    t ht hs 500
  have := Q_pos (a.L 0) (n+1)
  exact hv.trans (mul_le_mul_of_nonneg_right hq' (by positivity))

/-- The three fields of Outer.Profiles.Control coming from (S4). -/
structure Matrices (w : p.Section) (cA CA : ℝ) : Prop where
  cont : ∀ x, Continuous fun t : Icc 0 (time (a.L 0)) => p.A w x t
  trace : ∀ x t, t ∈ Icc 0 (time (a.L 0)) → traceless (p.A w x t)
  entries : ∀ x,
    let l := L (a.L 0) (n+1)
    AssignedStretch.Entries (time (a.L 0)) (Q (a.L 0) (n+1)) l
      (FirstScale.duration c₀ p.f l) (beta a.α P.ε (Weighted.p P)) cA CA p.f τ
      (Profiles.ν (s := s) x) (p.A w x)

theorem control {w : p.Section} (h : Matrices p w cA CA)
    (hq : ∀ z, Continuous fun x => p.q w x z)
    (hA : Continuous fun x => UniformFun.ofFun (fun t : Icc 0 (time (a.L 0)) => p.A w x t)) :
    p.Control w cA CA (beta a.α P.ε (Weighted.p P)) :=
  ⟨hq,h.cont,hA,h.trace,h.entries⟩

def Oriented : Prop :=
  ∀ x : a.enlarge.space, ∃ u R G z, ∃ g : WaveCone.Frozen P ha hu p.f u R G z,
    StripMatrixLate.Right P (WaveAssembly.seed g 0) (L (a.L 0) n) p.f
      (FirstScale.duration c₀ p.f (L (a.L 0) (n+1))) (p.clock.joining x)
      (time (a.L 0)) (Profiles.ν (s := s) x)
      (TimeChange.freq p.f (time (a.L 0)) (s.frame x).g) (p.Z x)

open ComparisonProfiles (Rates Traces)

set_option maxHeartbeats 2100000 in
/-- The same phase, graph and early solution supply all entries. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, ∀ he : P.ε ≤ 1/10, P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ 0 < beta α P.ε (Weighted.p P) ∧
    ∀ C Cw c c₀ τ η : ℝ, 1 ≤ C → 0 < c → 0 < c₀ → 0 < τ → τ ≤ 1 → 0 < η →
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b → a.c = a.α*c/2 →
    ∀ {γ CV f : ℝ} {ha : 0 < a.α} {hu : a.α < 1}
      {hd : StripData.Conclusions a.enlarge} {v : Family a.enlarge (time (a.L 0))}
      {n : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
      {I : Inputs s γ GevreyBump.ρ CV Cw} {m : ℕ} {r : Rates (a.c/2) C lo hi}
      {d : Fields I} {u : ComparisonClock.Clock s c₀ lo hi f}
      {Z Y : a.enlarge.space → LevelGraph.Point → ℝ}
      (h : Traces P r m d u Z Y),
      r.perturbation = η → Oriented h.profiles →
      ∀ w : h.profiles.Section, h.profiles.resolved he w → Matrices h.profiles w cA CA := by
  obtain ⟨ε,hε,h⟩ := StripMatrixLate.uniform hα h1
  refine ⟨ε,hε,?_⟩
  intro P he he' lo hi hlo hhi
  obtain ⟨cA,CA,hcA,hCA,h⟩ := h P he he' lo hi hlo hhi
  refine ⟨cA,CA,hcA,hCA,StripVelocityCore.beta_pos hα h1 (KernelProfile.Signed.front P he),?_⟩
  intro C Cw c c₀ τ η hC hc hc₀ ht ht' hη
  obtain ⟨l,hbound⟩ := eventually_atTop.mp
    ((h C Cw c c₀ τ hC hc hc₀ ht).and (cheap hα hc Cw))
  filter_upwards [(early P he hα h1 hη Cw).2,eventually_ge_atTop l,
    eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 8] with b hb hl hb' hlog
  intro a heq hL hac γ CV f ha hu hd v n s I m r d u Z Y tr hk hg w hw
  subst α b
  have hr := hb (a := a) rfl rfl tr.profiles hk w hw
  have h₁ : 1 ≤ a.L 0 := by linarith
  obtain ⟨hlate,hcost⟩ := hbound _ (hl.trans (initial_le_L h₁ n))
  refine ⟨hr.cont,hr.trace,?_⟩
  intro x
  have hv : StripMatrixLate.small_field (u.joining x) (time (a.L 0)) (L (a.L 0) n)
      (V₀ I.E x + V₁ d.u x) :=
    fun t ht z hz => exterior d hac hcost x ⟨(u.join x).start.le.trans ht.1,ht.2⟩ z hz
  obtain ⟨a₀,R,G,z,g,hg'⟩ := hg x
  obtain ⟨hbnd,hreg⟩ := hlate (a := a.enlarge) (k := r.k a.α Cw m) rfl rfl rfl (tr.data x) u.frequency.2
    (h2 tr.profiles hb' hlog ht ht' x) hv (negative g) g hg' (w x)
  exact AssignedStretch.Entries.of_S4 le_rfl (hcA.le.trans hCA) (hr.bound x) hbnd hreg

end Gsqg.StripMatrixAssigned
