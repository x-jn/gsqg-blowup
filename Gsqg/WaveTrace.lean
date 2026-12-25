module

public import Gsqg.WaveAssembly

@[expose] public section

/-!
# Continuous dependence at the prescribed wave normalization

Lemma 4.8 on the physical slabs of §4. The estimates on the terminal
jets depend on the derivative order, but are separate from the large
scale Q of the evolution. One graph field is used for nonexceptional
convergence and for the measurable family on all positive frequencies.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Gsqg.GraphFront
open Gsqg.Weighted (Front H Pair)
open Gsqg.GraphEndpoint (Control coefficients freeze)
open Gsqg.GraphEnergy (iota)
open Gsqg.GraphContinuity (Space Coeff Forcing Varies)
open Gsqg.GraphMeasurable (Frequencies TimeL1 TimeLinfty)
open Gsqg.EvolutionContinuity (StableFamily)
open Gsqg.GraphRegular (Scene Movement tests canonical first)
open Gsqg.EvolutionFrozen (scaleQ)
open Gsqg.StripWave (mu terminal)

namespace Gsqg.WaveTrace

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The start may move while the final and joining times stay fixed.
The positive final shear is essential for the strict fundamental test. -/
structure Strip (T Q Λ f : ℝ) where
  start : ℝ
  κ : ℝ → ℝ
  B : ℝ → ℝ
  data : EvolutionPhysical.Slab start T Q Λ f κ B
  positive : 0 < B 0

variable {T Q Λ f α R R' μ L k₁ c : ℝ} {F : Front} {n : ℕ}
    {ha : 0 < α} {h1 : α < 1}
    {w : Strip T Q Λ f} {wn : ℕ → Strip T Q Λ f}

namespace Strip

theorem start_bound (w : Strip T Q Λ f) : -(Q^2) ≤ w.start :=
  neg_le.mp ((neg_le_abs w.start).trans w.data.duration)

def scene (w : Strip T Q Λ f) : Scene f (Q^Λ) (-T) 0 := by
  have hc := w.data.lip.choose_spec.continuousOn
  have hd := w.data.lipB.choose_spec.continuousOn
  have hs := w.data.start_neg.le
  have htop := EvolutionSelected.upper w.data.start_neg hc hd w.data.derivative
  refine ⟨w.start,⟨w.κ,w.B,w.data.frequency,hc,hd,?_,?_⟩,w.data.join⟩
  · intro t ht
    exact ⟨w.data.final.symm.trans_le (w.data.anti ht (right_mem_Icc.mpr hs) ht.2),
      (le_add_of_nonneg_right (w.data.nonnegative t ht)).trans (htop t ht)⟩
  · intro t ht
    have hp := w.data.final_pos.le.trans (w.data.anti ht (right_mem_Icc.mpr hs) ht.2)
    exact ⟨w.data.nonnegative t ht,(le_add_of_nonneg_left hp).trans (htop t ht)⟩

/-- Eq. (Λ1) gives a common compact parameter box also at mode one.
This uses the original time functions without changing variables. -/
def coeff (w : Strip T Q Λ f) : Coeff f (Q^Λ) w.start 0 where
  κ := w.κ
  B := w.B
  positive := w.data.frequency
  contκ := w.scene.strip.stretch_cont
  contB := w.scene.strip.shear_cont
  inside _ ht := ⟨w.scene.strip.stretch_bounds ht,w.scene.strip.shear_bounds ht⟩

end Strip

/-- The moving starts and the two uniform limits in Lemma 4.8(ii). -/
structure Converges (wn : ℕ → Strip T Q Λ f) (w : Strip T Q Λ f) : Prop where
  time : Tendsto (fun i => (wn i).start) atTop (𝓝 w.start)
  stretch : TendstoUniformlyOn
    (fun i => EvolutionContinuity.extend (wn i).start (wn i).κ)
    (EvolutionContinuity.extend w.start w.κ) atTop (Icc (-(Q^2)) 0)
  shear : TendstoUniformlyOn
    (fun i => EvolutionContinuity.extend (wn i).start (wn i).B)
    (EvolutionContinuity.extend w.start w.B) atTop (Icc (-(Q^2)) 0)

theorem Converges.movement (h : Converges wn w) :
    Movement (fun i => (wn i).scene) w.scene :=
  GraphRegular.Movement.of_uniform w.start_bound h.time h.stretch h.shear

theorem Converges.varies (h : Converges wn w) :
    Varies (fun i => (wn i).coeff) w.coeff := by
  have hh (t : ℝ) (ht : t ∈ Ioc w.start 0) :=
    h.movement.eval t (Ioc_subset_Icc_self ht)
      ((h.time.eventually (gt_mem_nhds ht.1)).mono fun _ he => he.le)
  exact ⟨h.time,fun t ht => (hh t ht).1,fun t ht => (hh t ht).2⟩

def cutoff (α Q Λ : ℝ) := Q ^ (-EvolutionSelected.cutoff α Λ)

theorem cutoff_lt (α : ℝ) (hQ : 1 < Q) (hΛ : 3 ≤ Λ) :
    cutoff α Q Λ < 1 := by
  have h : 0 < EvolutionSelected.cutoff α Λ := by
    unfold EvolutionSelected.cutoff
    linarith only [hΛ,le_max_left (2*Λ+3) (Λ+3/α)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hQ (neg_neg_of_pos h)

variable (hc : Control ha h1 F (n+1) R) (hμ : 0 < μ)

/-- Spectral assumptions needed by all three clauses of Lemma 4.8. -/
def Spectral (hc : Control ha h1 F (n+1) R) (k₁ μ : ℝ) (w : Strip T Q Λ f) :=
  Exceptional.Spectral (tests hc w.scene k₁ μ)
    (CriticalWindow.critical ha h1 hc.thin (w.B 0) / f)

theorem spectral_eventually {k r b c C ε t U : ℝ}
    (S : UniformSelection.Selection ha h1 k r b c C ε t U) :
    ∀ᶠ L : ℝ in atTop, ∀ (F : Front) (hf : F.ε ≤ ε) (n : ℕ) (R : ℝ)
      (hc : Control ha h1 F (n+1) R),
      let f := (S.data F hf hc.thin).frequency (mu L)
      ∀ (T Λ : ℝ) (w : Strip T (scaleQ L) Λ f),
        Spectral hc (cutoff α (scaleQ L) Λ) (mu L) w := by
  filter_upwards [GraphRegular.strip_eventually S, EvolutionPhysical.tendsto_scale.eventually
    (eventually_gt_atTop 1)] with L h hQ
  intro F hf n R hc f T Λ w
  have hB := w.data.antiB w.data.join (right_mem_Icc.mpr w.data.start_neg.le) w.data.join.2
  have hκ := w.data.anti w.data.join (right_mem_Icc.mpr w.data.start_neg.le) w.data.join.2
  have hnear := w.data.late (-T) (w.data.join_late (left_mem_Icc.mpr w.data.join.2))
  have he : w.scene.strip.stretch 0 = f := w.data.final
  have hnear' : |w.scene.strip.stretch (-T) - w.scene.strip.stretch 0| +
      w.scene.strip.shear (-T) ≤ EvolutionFrozen.shearCap L := by
    rw [he]
    exact hnear
  have hs := h.2 F hf n R hc _ _ _ _ w.scene _ he w.positive hB
    (cutoff_lt α hQ w.data.large) hκ hnear'
  rw [he] at hs
  exact hs

/-- A representative of the selected graph, evaluated with the actual
canonical terminal jet for each branch. -/
def selected (w : Strip T Q Λ f) (k₁ : ℝ) (k : Frequencies) {M : ℝ}
    (N : Forcing F n M w.start 0) :=
  GraphContinuity.selector ha h1 (w.scene.coeff k) (N.integrable w.data.start_neg.le)
    w.data.join (canonical hc w.scene k₁ hμ k).low (tests hc w.scene k₁ μ) k.val

theorem forced {M : ℝ} (hR : 0 ≤ R) (h : Converges wn w) {k : Frequencies}
    (hr : k.val ∉ (tests hc w.scene k₁ μ).exceptional)
    {Nn : ∀ i, Forcing F n M (wn i).start 0} {N : Forcing F n M w.start 0}
    (hN : ∀ᵐ t ∂volume.restrict (Ioc w.start 0),
      Tendsto (fun i => (Nn i).N t) atTop (𝓝 (N.N t))) :
    StableFamily (-(Q^2)) 0
      (fun i => EvolutionContinuity.extend (wn i).start (selected hc hμ (wn i) k₁ k (Nn i)))
      (EvolutionContinuity.extend w.start (selected hc hμ w k₁ k N)) :=
  GraphRegular.ev_cont_ii hc k₁ hμ hR h.movement hr w.start_bound
    (fun i => (wn i).start_bound) (Nn := Nn) (N := N) hN

/-- All positive frequencies, with no requirement on the frequency-zero
component of a mixed Fourier family. -/
theorem measurable (hR : 0 ≤ R) (hs : Spectral hc k₁ μ w)
    {N : Frequencies → TimeL1 w.start 0 (Space F n)} (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.scene.strip
      w.data.join (tests hc w.scene k₁ μ)
      (fun p => (canonical hc w.scene k₁ hμ p).low) k (N k) :=
  GraphRegular.measurable_of_spectral hc k₁ hμ hR hs hN

/-- The canonical positive ground state used also in the selector. -/
def trace (k₁ : ℝ) (w : Strip T Q Λ f) : Space F n :=
  (canonical hc w.scene k₁ hμ first).low

theorem trace_ground (hs : Spectral hc k₁ μ w) :
    ∃ v : H F, ModeGroundDerivative.Ground F (freeze ha h1 w.coeff w.data.join) v ∧
      iota F n (trace hc hμ k₁ w) = WithLp.toLp 2 (0,Complex.I • v) := by
  let e := canonical hc w.scene k₁ hμ first
  have htag : e.tag = .terminalEarly := hs.first_branch
  obtain ⟨hv,hx⟩ := e.early_data htag
  have he : e.early = freeze ha h1 w.coeff w.data.join := by
    change freeze ha h1 (w.scene.coeff first) w.scene.join = _
    unfold freeze
    simp only [Scene.coeff,GraphContinuity.Slab.atMode,first,mul_one]
    rfl
  rw [he] at hv
  exact ⟨_,hv,e.image.trans hx⟩

theorem trace_limit (hR : 0 ≤ R) (h : Converges wn w) (hs : Spectral hc k₁ μ w) :
    Tendsto (fun i => trace hc hμ k₁ (wn i)) atTop (𝓝 (trace hc hμ k₁ w)) := by
  have hr : first.val ∉ (tests hc w.scene k₁ μ).exceptional := by
    simpa [first] using hs.integer 1
  exact (GraphRegular.terminal_converges hc k₁ hμ hR h.movement tendsto_const_nhds hr
    (by change (tests hc w.scene k₁ μ).branch 1 ≠ _; rw [hs.first_branch]; decide)).graph

def raw (k₁ : ℝ) (w : Strip T Q Λ f) : ℝ → Space F n :=
  GraphContinuity.rawWave ha h1 w.coeff w.data.join (trace hc hμ k₁ w)

def graph (k₁ : ℝ) (w : Strip T Q Λ f) (target : ℝ) (t : ℝ) : Space F n :=
  (target / GraphRegular.plusFunctional F n ha h1 f μ (raw hc hμ k₁ w 0)) • raw hc hμ k₁ w t

theorem stable (hR : 0 ≤ R) (h : Converges wn w) (hs : Spectral hc k₁ μ w)
    (target : ℝ)
    (hn : GraphRegular.plusFunctional F n ha h1 f μ (raw hc hμ k₁ w 0) ≠ 0)
    (hn' : ∀ i, GraphRegular.plusFunctional F n ha h1 f μ (raw hc hμ k₁ (wn i) 0) ≠ 0) :
    StableFamily (-(Q^2)) 0
      (fun i => EvolutionContinuity.extend (wn i).start (graph hc hμ k₁ (wn i) target))
      (EvolutionContinuity.extend w.start (graph hc hμ k₁ w target)) :=
  (GraphContinuity.stable_wave ha h1 h.varies w.data.join.2
    (fun i => ⟨(wn i).start_bound,(wn i).data.join.1⟩) ⟨w.start_bound,w.data.join.1⟩
    (trace_limit hc hμ hR h hs) (GraphRegular.plusFunctional F n ha h1 f μ) target hn hn').1

/-- Identify every selected graph, at exceptional frequencies as well,
with the unique energy solution for the actual forcing iκ ιN. -/
theorem identified {M : ℝ} (w : Strip T Q Λ f) (k₁ : ℝ) (k : Frequencies)
    (N : Forcing F n M w.start 0) :
    let e := canonical hc w.scene k₁ hμ k
    let D := tests hc w.scene k₁ μ
    let C := w.scene.coeff k
    let X := fun t => iota F n (selected hc hμ w k₁ k N t)
    let Sol := GraphEndpoint.Selected F ha h1 C (-T) (iota F n e.low) (D.branch k.val)
      (GraphEnergy.source F n C.κ N.N)
    GraphEndpoint.Data F e.early e.last e.threshold (iota F n e.low) (D.branch k.val) ∧
      Sol X ∧ ∀ V, Sol V → EqOn X V (Icc w.start 0) := by
  intro e D C X Sol
  exact ⟨GraphRegular.canonical_data hc w.scene k₁ hμ k,
    GraphRegular.selector_unique ha h1 C w.data.join (N.integrable w.data.start_neg.le)
      e.low D k.val⟩

/-- The statements at all frequencies in Lemma 4.8, leaving out only the
prescribed homogeneous wave, which is treated separately below. -/
structure Regular (hc : Control ha h1 F (n+1) R) (hμ : 0 < μ)
    (T Q Λ f k₁ : ℝ) : Prop where
  exceptions : ∀ w : Strip T Q Λ f,
    let D := tests hc w.scene k₁ μ
    D.exceptional.Finite ∧ (∀ z : ℤ, (z : ℝ) ∉ D.exceptional) ∧
      ∀ᵐ k ∂Mixed.mixed, k ∉ D.exceptional ∧ -k ∉ D.exceptional
  dependence : ∀ (wn : ℕ → Strip T Q Λ f) (w : Strip T Q Λ f), Converges wn w →
    ∀ k : Frequencies, k.val ∉ (tests hc w.scene k₁ μ).exceptional →
    ∀ (M : ℝ) (Nn : ∀ i, Forcing F n M (wn i).start 0) (N : Forcing F n M w.start 0),
    (∀ᵐ t ∂volume.restrict (Ioc w.start 0), Tendsto (fun i => (Nn i).N t) atTop (𝓝 (N.N t))) →
    StableFamily (-(Q^2)) 0
      (fun i => EvolutionContinuity.extend (wn i).start (selected hc hμ (wn i) k₁ k (Nn i)))
      (EvolutionContinuity.extend w.start (selected hc hμ w k₁ k N))
  integrable : ∀ (w : Strip T Q Λ f) (N : Frequencies → TimeL1 w.start 0 (Space F n)),
    StronglyMeasurable N →
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.scene.strip
      w.data.join (tests hc w.scene k₁ μ)
      (fun p => (canonical hc w.scene k₁ hμ p).low) k (N k)
  bounded : ∀ (w : Strip T Q Λ f) (N : Frequencies → TimeLinfty w.start 0 (Space F n)),
    StronglyMeasurable N →
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.scene.strip
      w.data.join (tests hc w.scene k₁ μ)
      (fun p => (canonical hc w.scene k₁ hμ p).low) k (GraphMeasurable.includeTime (N k))
  joint : ∀ (w : Strip T Q Λ f) (N : Frequencies → ℝ → Space F n),
    StronglyMeasurable (Function.uncurry N) →
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.scene.strip
      w.data.join (tests hc w.scene k₁ μ)
      (fun p => (canonical hc w.scene k₁ hμ p).low) k (GraphMeasurable.timeSlice w.start 0 (N k))

theorem regular (hR : 0 ≤ R) (hs : ∀ w : Strip T Q Λ f, Spectral hc k₁ μ w) :
    Regular hc hμ T Q Λ f k₁ where
  exceptions w := ⟨(hs w).finite, (hs w).integer, (hs w).ae_regular⟩
  dependence _ _ h _ hr _ _ _ hN := forced hc hμ hR h hr hN
  integrable w _ hN := measurable hc hμ hR (hs w) hN
  bounded w _ hN := GraphMeasurable.stronglyMeasurable_graph_inf ha h1 w.scene.strip w.data.join
    (hs w) (GraphRegular.nonnegative hc w.scene k₁ μ) (GraphRegular.regular hc k₁ hμ hR) hN
  joint w _ hN := GraphMeasurable.stronglyMeasurable_graph_joint ha h1 w.scene.strip w.data.join
    (hs w) (GraphRegular.nonnegative hc w.scene k₁ μ) (GraphRegular.regular hc k₁ hμ hR) hN

section Normalization

open WaveAssembly (Wave pair normal)
open WaveCone (Frozen)

variable {K G d ρ : ℝ} {D : ℕ} {Y X : ℝ → Pair F}
    {g : Frozen F ha h1 f μ K G (pair F ha h1 f)}

/-- Recover the prescribed energy solution from the actual early graph jet.
The terminal functional is evaluated at zero shear. In particular the
denominator for this graph trajectory is nonzero. -/
theorem normalized (hs : Spectral hc k₁ μ w) (hc' : Control ha h1 F n R')
    (hr : 0 < ρ) (hn : 0 < normal g)
    {Hq : EvolutionGrowth.Regime α Q w.start 0 D w.κ w.B}
    (hw : Wave g (coefficients Hq) T Q d ρ Y X) :
    GraphRegular.plusFunctional F n ha h1 f μ (raw hc hμ k₁ w 0) ≠ 0 ∧
    EqOn X (fun t => iota F n (graph hc hμ k₁ w (-ρ / normal g) t)) (Icc w.start 0) := by
  obtain ⟨v,hv,hx⟩ := trace_ground hc hμ hs
  have hv' : ModeGroundDerivative.Ground F (freeze ha h1 (coefficients Hq) hw.join) v := hv
  obtain ⟨hne,he⟩ := hw.raw hc' hr hn hv' hx
  refine ⟨hne,?_⟩
  intro t ht
  change X t = GraphContinuity.lift F n (graph hc hμ k₁ w (-ρ / normal g) t)
  rw [graph,map_smul]
  exact he ht

/-- At a single physical scale, all starts and paths share the same
frozen pair and the same normalization. The graph may be differentiated
to any fixed order. -/
structure Result (hc : Control ha h1 F (n+1) R) (hμ : 0 < μ)
    (T Q Λ f k₁ ρ : ℝ) : Prop where
  selector : Regular hc hμ T Q Λ f k₁
  homogeneous :
    ∃ K G, ∃ g : Frozen F ha h1 f μ K G (pair F ha h1 f), 0 < normal g ∧
      let Z := fun w : Strip T Q Λ f => graph hc hμ k₁ w (-ρ / normal g)
      (∀ w : Strip T Q Λ f,
        GraphRegular.plusFunctional F n ha h1 f μ (raw hc hμ k₁ w 0) ≠ 0 ∧
        ∃ Hq : EvolutionGrowth.Regime α Q w.start 0 (EvolutionSelected.degree α Λ) w.κ w.B,
        ∃ Y X, Wave g (coefficients Hq) T Q (WaveAssembly.earlyCost α Λ) ρ Y X ∧
          EqOn X (fun t => iota F n (Z w t)) (Icc w.start 0)) ∧
      ∀ (wn : ℕ → Strip T Q Λ f) (w : Strip T Q Λ f), Converges wn w →
        StableFamily (-(Q^2)) 0
          (fun i => EvolutionContinuity.extend (wn i).start (Z (wn i)))
          (EvolutionContinuity.extend w.start (Z w))

/-- Lemma 4.8 follows uniformly in the derivative order from the physical
wave theorem. No convergence or lower bound on the terminal vector or
its coefficient is assumed. -/
theorem of_wave {m c₀ l U V W : ℝ}
    (hR : 0 ≤ R) (hc' : Control ha h1 F n R') (hL : 0 < L) (hm : 0 < m)
    (h : WaveAssembly.AtScale ha h1 hc.thin L c₀ Λ f l U m V W) :
    Result hc (μ := mu L) (by unfold mu; positivity)
      (c₀ * L / (f * mu L)) (scaleQ L) Λ f (cutoff α (scaleQ L) Λ) (terminal L) := by
  let T := c₀ * L / (f * mu L)
  let Q := scaleQ L
  let k₁ := cutoff α Q Λ
  have hμ : 0 < mu L := by unfold mu; positivity
  have hr : 0 < terminal L := by unfold terminal; positivity
  obtain ⟨K,G,g,hn,_,_,hw⟩ := h
  have hn' := hm.trans_le hn
  have hs (w : Strip T Q Λ f) : Spectral hc k₁ (mu L) w := by
    have he : w.scene.strip.stretch 0 = f := w.data.final
    unfold Spectral GraphRegular.tests
    rw [he]
    exact (hw w.start w.κ w.B w.data w.positive).1
  refine ⟨regular hc hμ hR hs,K,G,g,hn',?_⟩
  intro Z
  have hfull (w : Strip T Q Λ f) :
      GraphRegular.plusFunctional F n ha h1 f (mu L) (raw hc hμ k₁ w 0) ≠ 0 ∧
      ∃ Hq : EvolutionGrowth.Regime α Q w.start 0 (EvolutionSelected.degree α Λ) w.κ w.B,
      ∃ Y X, Wave g (coefficients Hq) T Q (WaveAssembly.earlyCost α Λ) (terminal L) Y X ∧
        EqOn X (fun t => iota F n (Z w t)) (Icc w.start 0) := by
    obtain ⟨_,_,_,Hq,Y,X,hv,_⟩ := hw w.start w.κ w.B w.data w.positive
    obtain ⟨h₁,h₂⟩ := normalized (g := g) (Hq := Hq) hc hμ (hs w) hc' hr hn' hv
    exact ⟨h₁,Hq,Y,X,hv,h₂⟩
  exact ⟨hfull,fun wn w hconv => stable hc hμ hR hconv (hs w) (-terminal L / normal g)
    (hfull w).1 (fun i => (hfull (wn i)).1)⟩

end Normalization

/-- A nonempty family of physical slabs and the full conclusion for every
derivative order. The bounds used for compactness are chosen after n.
The same fundamental frequency, equation parameters and time scale
work simultaneously for all the orders. -/
def Complete (ha : 0 < α) (h1 : α < 1) (F : Front) (T L Λ f : ℝ) : Prop :=
  let Q := scaleQ L
  Nonempty (Strip T Q Λ f) ∧
    ∃ hμ : 0 < mu L, ∀ n : ℕ, ∃ R > 0, ∃ hc : Control ha h1 F (n+1) R,
      Result hc hμ T Q Λ f (cutoff α Q Λ) (terminal L)

/-- Lemma 4.8 with the front-independent thickness chosen once. Both
the scalar selection and the graph/energy identifications are physical. -/
theorem ev_cont {k r b a A ψ t U : ℝ}
    (S : UniformSelection.Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η,
      ∀ hf : CriticalBand.Thin α F, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ),
      ∀ᶠ L : ℝ in atTop,
        let f := (S.data F (hF.trans hη) hf).frequency (mu L)
        Complete ha h1 F (c₀ * L / (f * mu L)) L Λ f := by
  obtain ⟨ε,hε,hε',m,hm,hw⟩ := WaveAssembly.wave S
  obtain ⟨δ,hδ,hcontrol⟩ := GraphEndpoint.uniform ha h1
  refine ⟨min ε δ,lt_min hε hδ,(min_le_left _ _).trans hε',?_⟩
  intro F hF hf c₀ hc₀ Λ hΛ
  obtain ⟨hF',hF''⟩ := le_min_iff.mp hF
  obtain ⟨V,W,_,_,hscale⟩ := hw F hF' hf
  have hslabs := EvolutionPhysical.eventually_slabs (ha := ha) (h1 := h1) (hf := hf)
    (S.data F (hF'.trans hε') hf)
  filter_upwards [eventually_gt_atTop 0,hscale c₀ hc₀ Λ,hslabs] with L hL hs hsl
  intro f
  have hp : 0 < mu L := by unfold mu; positivity
  obtain ⟨w,hpos⟩ := hsl c₀ hc₀ Λ hΛ
  refine ⟨⟨⟨_,_,_,w,hpos _ (right_mem_Icc.mpr w.start_neg.le)⟩⟩,hp,?_⟩
  intro n
  obtain ⟨R,hR,hg⟩ := hcontrol F hF'' (n+1)
  obtain ⟨R',_,hg'⟩ := hcontrol F hF'' n
  exact ⟨R,hR,hg R le_rfl,of_wave (hg R le_rfl) hR.le (hg' R' le_rfl) hL hm hs⟩

/-- Simultaneously witness nonemptiness and any additional upper bound on
the profile thickness. -/
theorem realized (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k r b a A ψ t U, ∃ S : UniformSelection.Selection ha h1 k r b a A ψ t U,
      ∃ F : Front, F.ε ≤ δ ∧ ∃ hf : CriticalBand.Thin α F, ∃ he : F.ε ≤ ψ,
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ), ∀ᶠ L : ℝ in atTop,
        let f := (S.data F he hf).frequency (mu L)
        Complete ha h1 F (c₀ * L / (f * mu L)) L Λ f := by
  obtain ⟨k,r,b,a,A,ψ,t,U,S⟩ := UniformSelection.selection ha h1
  obtain ⟨η,hη,_,h⟩ := ev_cont S
  obtain ⟨F,hF,hψ,hf⟩ := S.compatible_front (lt_min hδ hη)
  exact ⟨k,r,b,a,A,ψ,t,U,S,F,hF.trans (min_le_left _ _),hf,hψ,
    h F (hF.trans (min_le_right _ _)) hf⟩

end Gsqg.WaveTrace
