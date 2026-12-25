module

public import Gsqg.GraphTerminal
public import Gsqg.GraphContinuity
public import Gsqg.ModeGraph
public import Gsqg.ModeGroundDerivative
public import Gsqg.CriticalWindow

@[expose] public section

/-!
# Selection at both physical endpoints, Lemma 4.7(ii)

Choose the front thickness before the derivative order, and choose the
large-Q threshold before either frequency or shear. Apply the backward
graph estimate to the decaying mode at the final time and the normalized
ground state at the earlier joining time, using the actual branch test
of Definition 4.3. The wave has the same initial direction up to scale.
-/

noncomputable section
open Set MeasureTheory
open Gsqg.Weighted (Front H Pair both)
open Gsqg.WeightedBlock (Regime physical RealPair)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.GraphContinuity
open Gsqg.ModeGroundDerivative (Ground)
open Gsqg.HyperplaneGrowth (Terminal)
open Gsqg.Exceptional (Parameters Branch)

namespace Gsqg.GraphEndpoint

section Bounds
variable {α : ℝ} (ha : 0 < α) (h1 : α < 1)

/-- These estimates concern only frozen operators, with no reference to
the evolution, its length, its terminal value or a selected solution. -/
structure Control (F : Front) (n : ℕ) (Q : ℝ) : Prop where
  thin : CriticalBand.Thin α F
  threshold : GraphInitial.threshold F n ha h1 ≤ Q
  mode : ∀ r : Regime, r.α = α → WeightedBlock.m F (physical r) < 0 →
    ∀ τ : ℝ, 0 < τ → ∀ p, RealPair F (physical r) τ p →
    ∀ t : ℝ, ∃ x : Space F n, iota F n x = ModeScale.eigenmode F p t Complex.I ∧
      ‖x‖ ≤ Q * ‖ModeScale.eigenmode F p t Complex.I‖
  ground : ∀ r : Regime, r.α = α → WeightedBlock.m F (physical r) < 0 →
    (∃! v, Ground F r v) ∧ ∀ v, Ground F r v →
      ∃ x : Space F n, iota F n x = WithLp.toLp 2 (0,Complex.I • v) ∧
        ‖x‖ ≤ Q * ‖WithLp.toLp 2 ((0 : H F),Complex.I • v)‖

/-- Uniform cost of both terminal graphs. The same thickness works for
every order, and the same threshold works for every physical parameter. -/
theorem uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ n : ℕ,
      ∃ R : ℝ, 0 < R ∧ ∀ Q : ℝ, R ≤ Q → Control ha h1 F n Q := by
  obtain ⟨ε,hε,hm⟩ := ModeDerivative.uniform ha h1
  obtain ⟨η,hη,hg⟩ := ModeGroundDerivative.uniform ha h1
  obtain ⟨ζ,hζ,_,hs⟩ := ModeScale.choose_thickness h1
    (div_pos (WeightedBlock.d₀_pos ha h1) (by norm_num : (0:ℝ) < 8))
  refine ⟨min (min ε η) ζ,lt_min (lt_min hε hη) hζ,?_⟩
  intro F hfront n
  obtain ⟨hf,hf'⟩ := le_min_iff.mp hfront
  have hthin : CriticalBand.Thin α F := by
    unfold CriticalBand.Thin
    linarith only [hs F.ε ⟨F.small.1,hf'⟩]
  obtain ⟨M,hM,hjet⟩ := ModeGraph.common_constant (Q := ModeGraph.RealBounds F α)
    (hm F (hf.trans (min_le_left _ _))) (ModeGraph.realBounds_mono F α) n
  obtain ⟨L,hL,hl⟩ := hg F (hf.trans (min_le_right _ _))
  refine ⟨max (GraphInitial.threshold F n ha h1)
    (max (2 * (n+1 : ℝ) * M) ((n+1 : ℝ) * L n)), ?_, ?_⟩
  · exact lt_max_of_lt_right (lt_max_of_lt_left (by positivity))
  intro Q hQ
  obtain ⟨ht,hQ'⟩ := max_le_iff.mp hQ
  obtain ⟨hQm,hQg⟩ := max_le_iff.mp hQ'
  refine ⟨hthin,ht,?_,?_⟩
  · intro r hr hneg τ hτ p hp t
    refine ⟨_,GraphTerminal.modeJet_energy F n r hτ hp t,?_⟩
    exact (GraphTerminal.modeJet_norm F n r hτ hp t hM.le
      (fun i hi => hjet i hi r hr hneg τ hτ p hp)).trans
      (mul_le_mul_of_nonneg_right hQm (norm_nonneg _))
  · intro r hr hneg
    have hd := WeightedBlock.d₀_pos ha h1
    have hr' := r.hB
    obtain ⟨hu,hb⟩ := hl r hr (hneg.trans (by positivity))
    refine ⟨hu,?_⟩
    intro v hv
    obtain ⟨g,he,hb'⟩ := hb v hv
    exact GraphTerminal.ground_bound F n he.smooth he.represents hv.unit Complex.I
      (hL n).le (hb' n) hQg

end Bounds

section Directions
variable {F : Front} {n : ℕ} {α δ M a b s Q : ℝ} {d : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b}

/-- Polynomial factor from the backward iteration. -/
def factor (Q : ℝ) (d n : ℕ) := Q^((EvolutionGrowth.exponent d + 3) * (12*(n+1)))

/-- The energy of the auxiliary graph is the homogeneous solution on
the interval ending at the selected time. -/
theorem auxiliary_energy (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (ha : 0 < α) (h1 : α < 1) (hs : s ∈ Icc a b) (x : Space F n) :
    let Y t := iota F n (auxiliary ha h1 c hs x t)
    Indefinite.Solves (Indefinite.flat (H F)) c.κ
      (fun t => GraphInitial.diagonal F ha h1 (c.κ t) (c.B t)) Y a s ∧ Y s = iota F n x := by
  let Y t := iota F n (auxiliary ha h1 c hs x t)
  have he : GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
      (fun _ => 0) a s s (iota F n x) Y := by
    have hz : source F n (c.until hs.2).κ (fun _ => 0) = (fun _ => 0) := by
      funext t
      simp [source]
    rw [← hz]
    exact solve_energy ha h1 (c.until hs.2) intervalIntegrable_const (right_mem_Icc.mpr hs.1) x
  refine ⟨(h.restrict le_rfl hs.1 hs.2).solves_iff.mp ?_, he.2.1⟩
  exact ⟨he.1, rfl, he.2.2⟩

theorem direction (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b) {x : Space F n}
    (ht : Terminal F ha h1 (c.κ s) (c.B s) (iota F n x))
    (hx : ‖x‖ ≤ Q * ‖iota F n x‖)
    (z : Space F n) (hz : ∃ w : ℂ, iota F n z =
      w • (Indefinite.flat (H F)).op (iota F n (auxiliary ha h1 c hs x a))) :
    ‖z‖ ≤ factor Q d n * ‖iota F n z‖ := by
  obtain ⟨hY,he⟩ := auxiliary_energy h ha h1 hs x
  change iota F n (auxiliary ha h1 c hs x s) = iota F n x at he
  obtain ⟨g,hg,hb⟩ := GraphTerminal.selected_graph h hs hY (he.symm ▸ ht)
    ⟨x,he.symm,by rw [he]; exact hx⟩ hc.threshold (iota F n z) (fun _ => hz)
  rwa [iota_injective F n hg] at hb

/-- Apply the direction estimate simultaneously to the trace in
Definition 4.3 and to every normalization of the wave trace. -/
theorem both_traces (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b) {x : Space F n}
    (ht : Terminal F ha h1 (c.κ s) (c.B s) (iota F n x))
    (hx : ‖x‖ ≤ Q * ‖iota F n x‖) (N : ℝ → Space F n) :
    (let z := initial ha h1 c N hs x
     ‖z‖ ≤ factor Q d n * ‖iota F n z‖) ∧
    ∀ w : ℂ, let z := w • rawWave ha h1 c hs x a
             ‖z‖ ≤ factor Q d n * ‖iota F n z‖ := by
  constructor
  · apply direction h hc hs ht hx
    rw [initial, trace_energy, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    exact ⟨_,rfl⟩
  · intro w
    apply direction h hc hs ht hx
    have he : rawWave ha h1 c hs x a = waveMap F n (auxiliary ha h1 c hs x a) :=
      (solve_graph ha h1 c (N := fun _ => 0) intervalIntegrable_const
        (left_mem_Icc.mpr (hs.1.trans hs.2)) _).2.1
    rw [he, map_smul, waveMap_apply, smul_smul]
    exact ⟨_,rfl⟩

end Directions

section Physical
variable {F : Front} {n : ℕ} {α Q l h : ℝ} {ha : 0 < α} {h1 : α < 1}

def decay (F : Front) (r : Regime) (l : ℝ) : Pair F :=
  ModeScale.eigenmode F (Dispersion.modes F (physical r))
    (-Band.rate l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ) Complex.I

/-- The split branch uses the canonical real mode of the actual
dispersion law. The strict inequality is essential in this test. -/
theorem decay_jet (hc : Control ha h1 F n Q) (r : Regime) (hr : r.α = α)
    (hc' : CriticalBand.Crossing F r.hα r.h1 r.hB l)
    (hh : 0 ≤ h)
    (hg : h < Band.growth l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ) :
    ∃ x : Space F n, iota F n x = decay F r l ∧
      Terminal F r.hα r.h1 r.κ r.B (iota F n x) ∧ ‖x‖ ≤ Q * ‖iota F n x‖ := by
  have hlt : r.κ < l := lt_of_not_ge fun he => by
    rw [Band.growth_right he] at hg
    exact hg.not_ge hh
  have hx : r.κ ∈ Ioo 0 l := ⟨r.hk,hlt⟩
  have hm := hc'.left _ hx
  rw [HyperplaneGrowth.input_eq] at hm
  obtain ⟨_,_,_,_,hu⟩ := WeightedBlock.uniform_bounds r.hα r.h1
  have hb := hu F (hc'.thin.small r.hα r.h1) r rfl
  obtain ⟨_,_,ht,hp⟩ := Dispersion.front_root hb hm
  obtain ⟨x,he,hx'⟩ := hc.mode r hr hm _ ht.positive _ hp
    (-Band.rate l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ)
  refine ⟨x,he,?_,by rw [he]; exact hx'⟩
  rw [he]
  exact HyperplaneGrowth.growth_terminal F r hc' hh hg

/-- The same nonnegative unit vector is used in the terminal energy and
in the jet bound. Its phase and its graph are both uniquely determined. -/
theorem ground_jet (hc : Control ha h1 F n Q) (r : Regime) (hr : r.α = α)
    (hc' : CriticalBand.Crossing F r.hα r.h1 r.hB l) (hk : r.κ < l) :
    ∃ x : Space F n, (∃ v, Ground F r v ∧ iota F n x = WithLp.toLp 2 (0,Complex.I • v)) ∧
      (∀ z : Space F n, (∃ v, Ground F r v ∧ iota F n z = WithLp.toLp 2 (0,Complex.I • v)) →
        z = x) ∧
      Terminal F r.hα r.h1 r.κ r.B (iota F n x) ∧ ‖x‖ ≤ Q * ‖iota F n x‖ := by
  have hm := hc'.left _ ⟨r.hk,hk⟩
  rw [HyperplaneGrowth.input_eq] at hm
  obtain ⟨⟨v,hv,hu⟩,hb⟩ := hc.ground r hr hm
  obtain ⟨x,he,hx⟩ := hb v hv
  refine ⟨x,⟨v,hv,he⟩,?_,?_,by rw [he]; exact hx⟩
  · rintro z ⟨w,hw,hz⟩
    rw [hu w hw] at hz
    exact iota_injective F n (hz.trans he.symm)
  · rw [he]
    exact HyperplaneGrowth.ground_terminal F r hc'.thin hm v hv.unit hv.eigen

end Physical

section Branches
variable {F : Front} {n : ℕ} {α δ M a b s Q l k : ℝ} {d : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b} {D : Parameters}

/-- Freeze the actual paths, without an extension of the frequency or
shear outside the time interval. -/
def freeze (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Regime := ⟨α,c.κ t,c.B t,ha,h1,c.positiveκ t ht,c.nonnegativeB t ht⟩

/-- The frequency tests in Definition 4.3 use the final dispersion law
and the earlier critical frequency. -/
structure Tests (F : Front) (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (hs : s ∈ Icc a b) (D : Parameters) (k l : ℝ) : Prop where
  nonneg : 0 ≤ D.h
  early : CriticalBand.Crossing F ha h1 (c.nonnegativeB s hs) D.κe
  final : CriticalBand.Crossing F ha h1 (c.nonnegativeB b
    (right_mem_Icc.mpr (hs.1.trans hs.2))) l
  scale : D.stretchE * k = c.κ s
  growth : D.σ k = Band.growth l (Dispersion.physicalSquare ha h1
    (c.nonnegativeB b (right_mem_Icc.mpr (hs.1.trans hs.2))) F) (c.κ b)

/-- Only the energy data are specified. The graph class and its
derivatives are recovered from those data. -/
def Data (F : Front) (early final : Regime) (l : ℝ) (y : Pair F) : Branch → Prop
  | .zeroInitial => y = 0
  | .terminalZero => y = decay F final l
  | .terminalEarly => ∃ v, Ground F early v ∧ y = WithLp.toLp 2 (0,Complex.I • v)

def Cost (Q : ℝ) (early final : Regime) (x : Space F n) : Branch → Prop
  | .zeroInitial => x = 0
  | .terminalZero => Terminal F final.hα final.h1 final.κ final.B (iota F n x) ∧
      ‖x‖ ≤ Q * ‖iota F n x‖
  | .terminalEarly => Terminal F early.hα early.h1 early.κ early.B (iota F n x) ∧
      ‖x‖ ≤ Q * ‖iota F n x‖

theorem endpoint (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b)
    (ht : Tests F ha h1 c hs D k l) :
    let re := freeze ha h1 c hs
    let rf := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
    ∃ x : Space F n, Data F re rf l (iota F n x) (D.branch k) ∧
      (∀ z : Space F n, Data F re rf l (iota F n z) (D.branch k) → z = x) ∧
      Cost Q re rf x (D.branch k) := by
  let re := freeze ha h1 c hs
  let rf := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
  unfold Parameters.branch
  split
  · refine ⟨0,map_zero _,?_,rfl⟩
    intro z hz
    exact iota_injective F n (hz.trans (map_zero _).symm)
  next hn =>
    split
    next hg =>
      rw [ht.growth] at hg
      obtain ⟨x,he,hx⟩ := decay_jet hc rf rfl ht.final ht.nonneg hg
      exact ⟨x,he,fun z hz => iota_injective F n (hz.trans he.symm),hx⟩
    next =>
      have hk : D.stretchE * k < D.κe := lt_of_not_ge fun h => hn (Or.inr (Or.inr h))
      rw [ht.scale] at hk
      exact ground_jet hc re rfl ht.early hk



/-- The exact three choices of initial data. The zero choice does not
require any bound on κ⁻¹ or any auxiliary energy vector. -/
theorem selector_zero (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (hs : s ∈ Icc a b) (hz : D.branch k = .zeroInitial) {N : ℝ → Space F n}
    (hN : IntervalIntegrable N volume a b) (x : Space F n) :
    selector ha h1 c hN hs x D k a = 0 := by
  unfold selector
  rw [hz]
  exact (solve_graph ha h1 c hN (left_mem_Icc.mpr (hs.1.trans hs.2)) 0).2.1

theorem selected_bound (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b)
    {x : Space F n} (hx : Cost Q (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) x (D.branch k))
    {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b) :
    let z := selector ha h1 c hN hs x D k a
    ‖z‖ ≤ factor Q d n * ‖iota F n z‖ := by
  have he : selector ha h1 c hN hs x D k a = branchTrace ha h1 c N hs x (D.branch k) :=
    (solve_graph ha h1 c hN (left_mem_Icc.mpr (hs.1.trans hs.2)) _).2.1
  dsimp only
  rw [he]
  cases hb : D.branch k <;> rw [hb] at hx
  · simp [branchTrace]
  · exact (both_traces h hc (right_mem_Icc.mpr (hs.1.trans hs.2)) hx.1 hx.2 N).1
  · exact (both_traces h hc hs hx.1 hx.2 N).1

/-- Frequency one satisfying the first-mode spectral
inequalities uses the earlier endpoint. Every scalar normalization of the
raw wave obeys the same bound. -/
theorem wave_bound (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b)
    {x : Space F n} (hx : Cost Q (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) x (D.branch 1))
    {L : ℝ} (hspec : Exceptional.Spectral D L) (w : ℂ) :
    let z := w • rawWave ha h1 c hs x a
    ‖z‖ ≤ factor Q d n * ‖iota F n z‖ := by
  rw [hspec.first_branch] at hx
  exact (both_traces h hc hs hx.1 hx.2 (fun _ => 0)).2 w

/-- Use the actual frozen dispersion and both critical frequencies.
No sign test remains as a spectral hypothesis. -/
def parameters (F : Front) (ha : 0 < α) (h1 : α < 1) (h : CriticalBand.Thin α F)
    (c : Coeff δ M a b) (hs : s ∈ Icc a b) (k₁ μ lf le : ℝ) : Parameters :=
  Exceptional.frozen
    (Band.growth (CriticalWindow.critical ha h1 h (c.B b))
      (Dispersion.physicalSquare ha h1 (c.nonnegativeB b
        (right_mem_Icc.mpr (hs.1.trans hs.2))) F))
    k₁ μ lf le (CriticalWindow.critical ha h1 h (c.B s))

theorem physical_tests (h : CriticalBand.Thin α F) (ha : 0 < α) (h1 : α < 1)
    (hs : s ∈ Icc a b) (k₁ : ℝ) {μ lf le : ℝ} (hm : 0 ≤ μ) (hf : 0 ≤ lf)
    (hk : lf * k = c.κ b) (hk' : le * k = c.κ s) :
    Tests F ha h1 c hs (parameters F ha h1 h c hs k₁ μ lf le) k
      (CriticalWindow.critical ha h1 h (c.B b)) := by
  refine ⟨mul_nonneg hf hm,CriticalWindow.critical_spec ha h1 h _,
    CriticalWindow.critical_spec ha h1 h _,hk',?_⟩
  simp only [parameters, Exceptional.frozen, hk]

/-- The branch of the selected solution and the wave use the same
canonical terminal graph, chosen independently of the source. -/
theorem ev_graph_ii (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l) :
    let re := freeze ha h1 c hs
    let rf := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
    ∃ x : Space F n, Data F re rf l (iota F n x) (D.branch k) ∧
      (∀ u : Space F n, Data F re rf l (iota F n u) (D.branch k) → u = x) ∧
      (∀ N : ℝ → Space F n, ∀ hN : IntervalIntegrable N volume a b,
        let z := selector ha h1 c hN hs x D k a
        ‖z‖ ≤ factor Q d n * ‖iota F n z‖) ∧
      (D.branch k = .terminalEarly → ∀ w : ℂ,
        let z := w • rawWave ha h1 c hs x a
        ‖z‖ ≤ factor Q d n * ‖iota F n z‖) := by
  obtain ⟨x,hx,hu,hcost⟩ := endpoint hc hs ht
  refine ⟨x,hx,hu,fun _ hN => selected_bound h hc hs hcost hN,?_⟩
  intro he
  rw [he] at hcost
  exact (both_traces h hc hs hcost.1 hcost.2 (fun _ => 0)).2

end Branches


section Band
open scoped NNReal
variable {F : Front} {α Q a b s : ℝ} {ha : 0 < α} {h1 : α < 1}
    {κ B lam : ℝ → ℝ} {d n : ℕ}

/-- The lower frequency and shear bounds of the evolution regime give
precisely the compact box required by the graph selector. -/
def coefficients (h : EvolutionGrowth.Regime α Q a b d κ B) :
    Coeff (Q^d)⁻¹ (Q^d) a b where
  κ := κ
  B := B
  positive := inv_pos.mpr (pow_pos (zero_lt_two.trans_le h.q) d)
  contκ := h.lipκ.choose_spec.continuousOn
  contB := h.lipB.choose_spec.continuousOn
  inside t ht := ⟨⟨(inv_le_comm₀ (pow_pos (zero_lt_two.trans_le h.q) d)
    (h.pos t ht)).mpr (h.lower t ht),h.upper t ht⟩,h.B_nonneg t ht,h.B_upper t ht⟩

/-- In the nontrivial frequency range the hypotheses of Λ1 alone suffice
for the compact coefficient box and the power bounds. The threshold
μ enters the exact choice h = λ_f μ. -/
theorem of_Lambda1 {c k CΛ C₁ μ : ℝ} {M L : ℝ≥0}
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a 0) (hm : 0 ≤ μ)
    (ha₀ : a < 0) (hQ : EvolutionGrowth.threshold α ≤ Q) (hp : 0 < c) (hcQ : c⁻¹ ≤ Q)
    (hlam : c ≤ lam 0) (hk : Q ^ (-C₁) ≤ k) (hk' : k ≤ 7/2)
    (hB : ∀ t ∈ Icc a 0, 0 ≤ B t)
    (hlamL : LipschitzOnWith M lam (Icc a 0)) (hBL : LipschitzOnWith L B (Icc a 0))
    (hlamm : AntitoneOn lam (Icc a 0)) (hBm : AntitoneOn B (Icc a 0))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a 0),
      lam t + B t + |deriv lam t| + |deriv B t| ≤ Q ^ CΛ ∧ 1/Q^3 ≤ -deriv B t) :
    let d := max ⌈CΛ⌉₊ ⌈C₁⌉₊ + 1
    let paths := coefficients
      (EvolutionGrowth.Regime.of_Lambda1 ha₀ hQ hp hcQ hlam hk hk' hB hlamL hBL hlamm hBm hae)
    let D := parameters F ha h1 hc.thin paths hs (Q ^ (-C₁)) μ (lam 0) (lam s)
    let re := freeze ha h1 paths hs
    let rf := freeze ha h1 paths (right_mem_Icc.mpr ha₀.le)
    let l := CriticalWindow.critical ha h1 hc.thin (B 0)
    ∃ x : Space F n, Data F re rf l (iota F n x) (D.branch k) ∧
      (∀ u : Space F n, Data F re rf l (iota F n u) (D.branch k) → u = x) ∧
      (∀ N : ℝ → Space F n, ∀ hN : IntervalIntegrable N volume a 0,
        let z := selector ha h1 paths hN hs x D k a
        ‖z‖ ≤ factor Q d n * ‖iota F n z‖) ∧
      (D.branch k = .terminalEarly → ∀ w : ℂ,
        let z := w • rawWave ha h1 paths hs x a
        ‖z‖ ≤ factor Q d n * ‖iota F n z‖) := by
  have h := EvolutionGrowth.Regime.of_Lambda1 ha₀ hQ hp hcQ hlam hk hk' hB hlamL hBL hlamm hBm hae
  exact ev_graph_ii (c := coefficients h) h hc hs
    (physical_tests (k := k) (le := lam s) hc.thin ha h1 hs _ hm (hp.le.trans hlam) rfl rfl)

end Band
section Energy
open Indefinite (flat bracket correction target)
variable {F : Front} {α δ M a b s Q k l : ℝ} {d n : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b} {D : Parameters}
    {g X : ℝ → Pair F}

/-- The actual nonzero-direction cases of Definition 4.3, with the
homogeneous normal defined up to the chosen endpoint only. -/
def Projected (F : Front) (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (s : ℝ) (y : Pair F) (g X : ℝ → Pair F) : Prop :=
  ∃ Y : ℝ → Pair F, Indefinite.Solves (flat (H F)) c.κ
    (fun t => GraphInitial.diagonal F ha h1 (c.κ t) (c.B t)) Y a s ∧ Y s = y ∧
    GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t)) g a b a
      (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s 0 a)) X

/-- The three cases apply to arbitrary energy-valued forcing. A graph
representative of the source is unnecessary. -/
def Selected (F : Front) (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (s : ℝ) (y : Pair F) (branch : Branch) (g X : ℝ → Pair F) : Prop :=
  match branch with
  | .zeroInitial => GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
      g a b a 0 X
  | .terminalZero => Projected F ha h1 c b y g X
  | .terminalEarly => Projected F ha h1 c s y g X

theorem projected_exists (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b) {y : Pair F} (ht : Terminal F ha h1 (c.κ s) (c.B s) y)
    (hg : IntervalIntegrable g volume a b) :
    ∃ X, Projected F ha h1 c s y g X ∧
      (∀ V, Projected F ha h1 c s y g V → EqOn X V (Icc a b)) ∧
      bracket (flat (H F)) y (X s) = 0 := by
  obtain ⟨Y,X,hY,he,hu,hX,hv,hz,_⟩ := HyperplaneGrowth.selection h hs ht hg 0
  refine ⟨X,⟨Y,hY,he,hX⟩,?_,hz⟩
  rintro V ⟨W,hW,hw,hV⟩
  have e := hu W hW hw
  have et : target (flat (H F)) Y g s 0 a = target (flat (H F)) W g s 0 a := by
    unfold target
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro t ht
    exact congrArg (fun w => bracket (flat (H F)) w (g t)) (e ht)
  apply hv V
  rw [e (left_mem_Icc.mpr hs.1),et]
  exact hV

theorem projected_initial (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b) {x : Space F n}
    (ht : Terminal F ha h1 (c.κ s) (c.B s) (iota F n x))
    (hx : ‖x‖ ≤ Q * ‖iota F n x‖)
    (hX : Projected F ha h1 c s (iota F n x) g X) :
    ∃ f : Space F n, iota F n f = X a ∧ ‖f‖ ≤ factor Q d n * ‖X a‖ := by
  obtain ⟨Y,hY,he,hX⟩ := hX
  refine GraphTerminal.selected_graph h hs hY (by rw [he]; exact ht)
    ⟨x,he.symm,by rw [he]; exact hx⟩ hc.threshold (X a) ?_
  intro _
  rw [hX.2.1,correction]
  exact ⟨_,rfl⟩

/-- Outside the active frequency window there is no power hypothesis
on the inverse frequency and no need to construct an auxiliary solution. -/
theorem zero_exists (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) :
    ∃ X, GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t)) g a b a 0 X ∧
      (∀ V, GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
        g a b a 0 V → EqOn X V (Icc a b)) ∧
      X a = 0 ∧ ∀ n, iota F n 0 = X a := by
  have hA := generator_continuousOn F ha h1 c.positiveκ c.contκ c.nonnegativeB c.contB
  obtain ⟨X,hX,hu⟩ := GraphExistence.strong_exists_unique hA hg (left_mem_Icc.mpr hab) 0
  exact ⟨X,hX,hu,hX.2.1,fun n => (map_zero _).trans hX.2.1.symm⟩

/-- Existence, uniqueness on the closed interval, the terminal
constraint, and the graph estimate for every L¹ energy source. -/
theorem energy_selection (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h1 F n Q) (hs : s ∈ Icc a b)
    {x : Space F n} (hx : Cost Q (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) x (D.branch k))
    (hg : IntervalIntegrable g volume a b) :
    ∃ X, Selected F ha h1 c s (iota F n x) (D.branch k) g X ∧
      (∀ V, Selected F ha h1 c s (iota F n x) (D.branch k) g V → EqOn X V (Icc a b)) ∧
      (D.branch k = .terminalZero → bracket (flat (H F)) (iota F n x) (X b) = 0) ∧
      (D.branch k = .terminalEarly → bracket (flat (H F)) (iota F n x) (X s) = 0) ∧
      ∃ f : Space F n, iota F n f = X a ∧ ‖f‖ ≤ factor Q d n * ‖X a‖ := by
  cases hb : D.branch k <;> rw [hb] at hx
  · obtain ⟨X,hX,hu,he,hz⟩ := zero_exists ha h1 c h.ab hg
    exact ⟨X,hX,hu,by simp,by simp,0,hz n,by simp [he]⟩
  · have ht := right_mem_Icc.mpr h.ab
    obtain ⟨X,hX,hu,hz⟩ := projected_exists (c := c) h ht hx.1 hg
    exact ⟨X,hX,hu,fun _ => hz,by simp,projected_initial h hc ht hx.1 hx.2 hX⟩
  · obtain ⟨X,hX,hu,hz⟩ := projected_exists (c := c) h hs hx.1 hg
    exact ⟨X,hX,hu,by simp,fun _ => hz,projected_initial h hc hs hx.1 hx.2 hX⟩


theorem projected_selector (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (ha : 0 < α) (h1 : α < 1) (hs : s ∈ Icc a b)
    {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b) (x : Space F n) :
    Projected F ha h1 c s (iota F n x) (source F n c.κ N)
      (fun t => iota F n (selected ha h1 c hN hs x t)) := by
  obtain ⟨hY,he⟩ := auxiliary_energy h ha h1 hs x
  refine ⟨_,hY,he,?_⟩
  have hX := selected_energy ha h1 c hN hs x
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_inv, Complex.ofReal_pow] at hX
  rw [correction, target, zero_sub, div_eq_mul_inv, mul_smul]
  exact hX

/-- Definition 4.3 and the graph selector of Lemma 4.8 give the same
solution for every graph-valued source, including the zero branch. -/
theorem selector_energy (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (ha : 0 < α) (h1 : α < 1) (hs : s ∈ Icc a b)
    {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b)
    (x : Space F n) (D : Parameters) (k : ℝ) :
    Selected F ha h1 c s (iota F n x) (D.branch k) (source F n c.κ N)
      (fun t => iota F n (selector ha h1 c hN hs x D k t)) := by
  unfold selector
  cases D.branch k
  · have he := solve_energy ha h1 c hN (left_mem_Icc.mpr h.ab) 0
    rw [map_zero] at he
    exact he
  · exact projected_selector h ha h1 (right_mem_Icc.mpr h.ab) hN x
  · exact projected_selector h ha h1 hs hN x

end Energy
end Gsqg.GraphEndpoint
