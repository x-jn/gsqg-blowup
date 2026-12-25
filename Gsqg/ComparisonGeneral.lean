module

public import Gsqg.ComparisonLate

@[expose] public section

/-!
# Later-strip properties (S1)–(S3) from the selected graphs

Work on the actual assigned frame. The join time, the frequency
law and the speed are shared by both graphs. The late-graph equation
is required only on the two bands. The scalar transport equation, its
closed-slab traces, and the integral and initial estimates are outputs.
-/

noncomputable section
namespace Gsqg.ComparisonGeneral

open Set Filter MeasureTheory Real
open MovingFrame TimeChange
open LevelVelocity (slice Gd Kd transport)
open LevelGraph (W bands shape cylinder)
open ComparisonResidual (Profile)
open scoped Topology ContDiff

set_option maxRecDepth 8192

section Graph
open VerticalJet AnalyticGraph StarProduct GraphIncrement

variable {P : Weighted.Front} {T τ α d f l : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {ν : ℝ → ℝ} {Z : LevelGraph.Point → ℝ} {V : Velocity}

/-- Input from the late-graph construction. The spectral mass includes
the first derivative. The velocity-potential identity is local, so no
regularity is required of the rough velocity near its sources. -/
structure Graph (P : Weighted.Front) (F : Frame T M) (τ α d f : ℝ)
    (ν : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (V : Velocity) : Prop where
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands P.ε))
  odd : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,-x),-y) = -Z ((t,x),y)
  spectrum : ∃ (μ : Measure ℝ) (u : ℝ → ℝ → Jet (domain P.ε) 1),
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) μ) ∧
    (∀ t ∈ Icc τ T, mass μ 1 0 (freq f T F.g t) (u t) ≤ ENNReal.ofReal (1/32)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε, Z ((t,x),y) = (profile (synth μ (u t) x) y).re
  equation : ∃ Ψ : Path,
    (∀ t ∈ Icc τ T, ∀ X Y : ℝ, 3 / 4 < |Y| → |Y| < 5 / 4 →
      DifferentiableAt ℝ (Ψ t) (X,Y) ∧ V t (X,Y) = MatrixContinuity.rotatedGradient (Ψ t) (X,Y)) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands P.ε,
      HasDerivWithinAt (fun s => Z ((s,x),y))
        (freq f T F.g t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
          (Weighted.p P) (freq f T F.g) Z (ν t) (transverse F t) (Ψ t) t y) x) (Icc τ T) t

def scalar (P : Weighted.Front) (F : Frame T M) (f : ℝ) (Z : LevelGraph.Point → ℝ) :=
  W (Weighted.p P) (freq f T F.g) Z

structure Scalar (P : Weighted.Front) (F : Frame T M) (τ α d f L : ℝ)
    (ν : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (V : Velocity) : Prop where
  admissible : LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z
  smooth : ContDiffOn ℝ 1 (scalar P F f Z) (cylinder (Icc τ T))
  profile : Profile (Icc τ T) L (slice (scalar P F f Z))
  equation : ∀ t ∈ Icc τ T, ∀ z : Point,
    transport (Icc τ T) (scalar P F f Z) (longitudinal F t) (transverse F t)
      (ν t • Kd GevreyBump.ρ α d (slice (scalar P F f Z) t) z + V t z) t z.1 z.2 = 0

theorem graph (P : Weighted.Front) (he : P.ε ≤ 1/10) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {T τ α d f : ℝ} {M : ℝ → Mat} {F : Frame T M} {ν : ℝ → ℝ}
      {Z : LevelGraph.Point → ℝ} {V : Velocity},
    0 < α → α < 1 → 0 < d → 0 < f → 0 < τ → τ < T → ContinuousOn M (Icc 0 T) →
    Graph P F τ α d f ν Z V → Scalar P F τ α d f (StripTimes.q l) ν Z V := by
  obtain ⟨K,hK⟩ := LevelVelocity.front_gradient P he
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop (2*K)] with l hl
  intro T τ α d f M F ν Z V hα h1 hd hf hτ hT hM h
  obtain ⟨μ,u,hu,hb,hZ⟩ := h.spectrum
  obtain ⟨Ψ,hΨ,hlev⟩ := h.equation
  obtain ⟨hlam,hdlam,hpos⟩ := LevelVelocity.frequency F hM (hτ.trans hT) hf
    (show Icc τ T ⊆ Icc 0 T from Icc_subset_Icc hτ.le le_rfl)
  have hi := uniqueDiffOn_Icc hT
  have hg := LevelVelocity.of_mass P.small.1 he (LevelVelocity.smooth_p P).continuous
    (Weighted.p_odd P) (LevelVelocity.support_p P) h.smooth hu hb hZ
  obtain ⟨hw,hp,ht,_⟩ := LevelVelocity.front_level P (ν := ν) (β := transverse F)
    (χ := longitudinal F) (Ψ := Ψ) hα h1 hd he hi isClosed_Icc hlam hdlam
    (fun _ ht => (hpos _ ht).ne') h.smooth hu hb hZ h.odd
    (fun t ht X Y hy hy' => (hΨ t ht X Y hy hy').1) hlev
  have hgrad := hK (StripTimes.q l/2) (by linarith) hi hlam
    (fun _ ht => (hpos _ ht).le) h.smooth hu hb hZ
  refine ⟨hg,hw,Profile.of_late hp hgrad,?_⟩
  exact fun t ht' z => ht t ht' z.1 z.2 (V t z) (fun hy hy' => (hΨ t ht' _ _ hy hy').2)

end Graph

section Clock
open StripTimes

variable {T a P α c C τ l S lo hi f : ℝ} {M : ℝ → Mat} {F : Frame T M} {b : ℝ → ℝ}

def peakConstant (C lo hi : ℝ) := 2 + 2*C + hi + lo⁻¹

structure Join (F : Frame T M) (P α C l S f a : ℝ) (b : ℝ → ℝ) (K : ℝ) : Prop where
  start : 0 < a
  stop : a < T
  boundary : freq f T F.g a = q l ^ exponent α
  early : EarlyFinal.Frame l K a (speed α (q l * P) T F.g)
    (longitudinal F) (transverse F) (freq f T F.g)
  late : Late a T α C l (q l) S f F.g b (transverse F) (speed α (q l * P) T F.g)
  continuous : ContinuousOn (speed α (q l * P) T F.g) (Icc a T)

theorem speed_cont (F : Frame T M) (α P : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (speed α P T F.g) (Icc 0 T) :=
  fun t ht => (speed_derivative (χ := longitudinal F) α P
    (F.positive T (right_mem_Icc.mpr hT)) (F.positive t ht) (F.dg t ht)).continuousWithinAt

theorem join (hα : 0 < α) (hq : 4*C ≤ q l) (hM : ContinuousOn M (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, FirstStretch.Box (M t) (C*P))
    (h : Data T P c C τ l (nextScale l) (q l) F b)
    (hs : Estimates T P α c C τ l (q l) S lo hi f F b) :
    ∃ a ∈ Ioo (T-τ*l^40/P) T,
      Join F P α C l S f a b (peakConstant C lo hi) ∧
      ∀ u ∈ Icc (T-τ*l^40/P) T, freq f T F.g u = q l ^ exponent α → u = a := by
  obtain ⟨a,ha,he,hearly,hlate⟩ := EarlyFinal.frame_from_clock hα hq hM hb h hs
  have hp := (sub_nonneg.mpr h.window).trans_lt ha.1
  have hc := speed_cont F α (q l * P) (hp.trans ha.2).le
  refine ⟨a,ha,⟨hp,ha.2,he,hearly,hlate,hc.mono (Icc_subset_Icc hp.le le_rfl)⟩,?_⟩
  obtain ⟨t,_,_,hu,_⟩ := hs.joining
  exact fun u hU hfreq => (hu u hU hfreq).trans (hu a (Ioo_subset_Icc_self ha) he).symm

end Clock

open StripSpace StripSource Scales ComparisonScales ComparisonAssembly
open ComparisonResidual (weight kernel joined Result Approximation)
open EarlyKernel (Domain)
open EarlyTrace (onTime)
open Partials (mixed)

structure Constants where
  lo : ℝ
  A : ℝ
  Hs : ℝ
  K : ℝ
  C₆ : ℝ
  c : ℝ
  c₁ : ℝ
  coarse : ℝ
  loss : ℝ
  rough : ℝ
  D : ℝ
  lo_pos : 0 < lo
  mode : 0 ≤ A
  slow : 0 ≤ Hs
  peak : 0 ≤ K
  perturbation : 0 < c
  rate : c ≤ c₁ / 16
  coarse_nonneg : 0 ≤ coarse
  rough_nonneg : 0 ≤ rough

def restrict (τ : ℝ) (V : Velocity) (z : Domain τ) : Point := V z.1 z.2

variable {a : Parameters} {b C γ CV Cw : ℝ} {j : ℕ}
  {N : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry F j C γ} {v : Family a (b^40)}
  {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}

structure Data (P : Weighted.Front) (k : Constants) (m : ℕ)
    (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space)
    (τ S f : ℝ) (b₀ : ℝ → ℝ) (Z Y : LevelGraph.Point → ℝ)
    (V₀ V₁ : Velocity) : Prop where
  join : Join (F x) (H b j) a.α C (L b j) S f τ b₀ k.K
  frequency : k.lo ≤ f
  approximation : Approximation E x V₀ V₁
  analytic : EarlyGraph.BandField m (EarlyGraph.coarse a.α (L b j) k.coarse k.loss)
    (restrict τ V₀)
  rough : EarlyGraph.BandField m (EarlyGraph.rough a.α (L b j) k.rough k.c₁) (restrict τ V₁)
  slow : EarlyGraph.Slow m P (L b j) k.Hs (Icc 0 τ) Y
    (freq f (b^40) (F x).g) (weight (F x) a.α j) (longitudinal (F x)) (transverse (F x))
    (kernel a.α GevreyBump.ρ b Cw j) (restrict τ V₀)
  graph : Graph P (F x) τ a.α (cutoffLength a.α b Cw j) f (weight (F x) a.α j) Z (V₀+V₁)
  windows : ∃ Z₁, ComparisonLate.Windows (L b j) f S τ (b^40) k.A P.ε
    (weight (F x) a.α j) Z Z₁
  terminal : let error := LevelComparison.rescale Z τ 1 - LevelComparison.rescale Y τ 1
    ContDiffOn ℝ m error (LevelComparison.domain P.ε) ∧
    ∀ i j' : ℕ, i+j' ≤ m → ∀ z ∈ interior (LevelComparison.domain P.ε),
      |mixed i j' error z| ≤ Q b (j+1) ^ k.D * LevelComparison.errorWeight k.c k.C₆ (L b j)

def initial (α b Cw : ℝ) (j : ℕ) (τ : ℝ) (w : Domain τ → ℝ) : Field :=
  StripMollify.initial (Widths.Rb α (L b j)) (exp (-4*depth b Cw j)) (Widths.w (L b j))
    (EarlyTransport.read w 0)

theorem matrix_cont (G : AssignedExterior.Geometry F j C γ) (x : a.space) :
    ContinuousOn (N x) (Icc 0 (b^40)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (G.P.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).congr (G.matrix x)

/-- At fixed order, the early solution used for the initial mollifier is
the same one used in the joined scalar and in the strip comparison. -/
structure Output (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (m : ℕ)
    (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space)
    (τ f : ℝ) (Z Y : LevelGraph.Point → ℝ) (V₀ V₁ : Velocity) (w : Domain τ → ℝ) : Prop where
  early : EarlyFinal.Solution m (L b j) k.c (kernel a.α GevreyBump.ρ b Cw j)
    (weight (F x) a.α j) (longitudinal (F x)) (transverse (F x)) EarlyGraph.cutoff
    (restrict τ V₀) (restrict τ V₁) (onTime (scalar P (F x) f Y))
    (slice (scalar P (F x) f Z) τ) w
  bound : ∀ (t : Icc 0 τ) y,
    |w (t,y) - LevelComparison.scalar (Weighted.p P) 0 y| ≤
      EarlyNumerics.target (L b j) k.c + StripTimes.epsilon (L b j) ^ 2
  comparison : Result E x (joined w (scalar P (F x) f Z)) (initial a.α b Cw j τ w)
    m (EarlyFinal.referenceBound P he)

set_option maxHeartbeats 1200000 in
theorem uniform {α : ℝ} (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (n : ℕ)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hw : 2 ≤ Cw) :
    ∀ᶠ l : ℝ in atTop, ∀ {a : Parameters} {b C CV : ℝ} {j : ℕ} {N : a.space → ℝ → Mat}
      {F : ∀ x, Frame (b^40) (N x)} {G : AssignedExterior.Geometry F j C γ}
      {v : Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
      {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
      a.α = α → L b j = l → Data P k (n+2) E x τ S f b₀ Z Y V₀ V₁ →
      ∃ w, Output P he k (n+2) E x τ f Z Y V₀ V₁ w := by
  have hc₁ : 0 < k.c₁ := by linarith [k.rate,k.perturbation]
  obtain ⟨E',_,hext⟩ := EarlyGraph.of_bands (n+2) hα hc₁ k.coarse_nonneg k.loss k.rough_nonneg
  obtain ⟨B,_,hconstruct⟩ := EarlyGraph.of_graphs P he n hα h1 (HeatKernel.coefficient α)
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun x hx => GevreyBump.cutoff.support x hx.le)
    GevreyBump.even k.peak k.slow k.D E' k.C₆ k.perturbation k.rate
  filter_upwards [hext,hconstruct,graph P he,
    ComparisonLate.both P hα h1 GevreyBump.cutoff k.lo_pos k.mode hγ,
    StripTimes.tendsto_q.eventually_ge_atTop 2]
    with l hfield hconstruct hgraph hbudget hq
  intro a b C CV j N F G v E x τ S f b₀ Z Y V₀ V₁ heq hL h
  subst α l
  have hQ : 2 ≤ Q b (j+1) := hq
  have hd : 0 < cutoffLength a.α b Cw j := by
    unfold cutoffLength Scales.D depth
    have hpos : 0 < Q b (j+1) := lt_of_lt_of_le (by norm_num) hQ
    positivity
  have hp := h.join.start
  have ht := h.join.stop
  have hlate := hgraph hα h1 hd (k.lo_pos.trans_le h.frequency) hp ht (matrix_cont G x) h.graph
  have hfinal : EarlyGraph.Late (n+2) P (L b j) τ k.D k.C₆ k.c (Icc τ (b^40)) Z Y :=
    ⟨left_mem_Icc.mpr ht.le,uniqueDiffOn_Icc ht,hlate.admissible,
      h.graph.odd τ (left_mem_Icc.mpr ht.le),h.terminal.1,h.terminal.2⟩
  have hV := hfield _ _ h.analytic h.rough
  obtain ⟨_,w,hsol,heven,hgrad,hbound,hs₃⟩ := hconstruct τ _ hd _ _ _ _ h.join.early
    h.join.boundary _ _ _ hV _ _ _ _ h.slow hfinal
  obtain ⟨_,hz⟩ := h.windows
  obtain ⟨_,_,_,_,h₀,h₁,hcost,hsmall⟩ := hbudget hd h.frequency h.join.early hsol
    h.join.late h.join.continuous hlate.admissible hlate.smooth hlate.profile hz
  refine ⟨w,hsol,hbound,?_⟩
  refine ComparisonResidual.combine hα h1 GevreyBump.cutoff hQ (by linarith)
    (by omega) hp ht h.approximation hsol (fun _ _ => rfl) heven hgrad
    hlate.smooth hlate.equation hlate.profile h₀ h₁ (hcost.trans hsmall) ?_
  have h₃ := hs₃ _ _ (Cw+6) (one_le_radius hα b j) (Widths.w_pos (L b j)) (by linarith)
  unfold initial
  rw [show EarlyTransport.read w 0 = fun y => w (⟨0,left_mem_Icc.mpr hp.le⟩,y)
    from funext (EarlyTransport.read_at w ⟨0,left_mem_Icc.mpr hp.le⟩)]
  exact h₃


end Gsqg.ComparisonGeneral
