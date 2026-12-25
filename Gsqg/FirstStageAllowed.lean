module

public import Gsqg.FirstStageSolved
public import Gsqg.FirstStageContinuity
public import Gsqg.FirstCostUniform
public import Gsqg.UniformSelection

@[expose] public section

/-!
# Proposition 5.13 for independent exterior data

The input is the full metric subspace of continuous L¹ paths satisfying
the parity, support and size restrictions at each time. Neither a common
transport solution nor an outer fixed point is part of the definition.
The same graph family gives all five conclusions.
-/

noncomputable section
namespace Gsqg.FirstStageAllowed

open Real Set Filter MeasureTheory FirstStretch MovingFrame
open FirstTransport (first plane Shape)
open ExteriorRescaling (CellSource)
open HeatVelocity (kernel)
open FirstRemainder (Scale)
open FirstSolved (Bundle Output Problem)
open FirstNonlinear.Parameters (Allowed)
open FirstSourceFamily (physical shifted)
open FirstCorrectedTransport (stream outside restored)
open FirstMatrix (Graph Evolution)
open FirstStageSolution (mass)
open FirstVerticalBudget (Budget flow PeriodicGraph)
open ExteriorImages (period)
open GevreyBump (ρ)
open LevelVelocity (Gd Kd)
open MatrixContinuity (rotatedGradient)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

variable {α L f δ γ c₁ c C : ℝ} {s : Scale} {F : Weighted.Front}

/-- Exterior data in physical coordinates. All spatial conditions are a.e.
on a fundamental cell, and hold at each time including both endpoints. -/
abbrev Source (L δ γ c₁ : ℝ) :=
  {q : C(Icc (0:ℝ) (time L),CellSource) | ∀ t, FirstExteriorParity.symmetric (q t) ∧
    ∀ᵐ z ∂volume.restrict cell, |q t z| ≤ exp (-(c₁*L)) ∧
      (q t z ≠ 0 → |z.2| ≤ 2*γ*δ)}

theorem nonempty (L δ γ c₁ : ℝ) : Nonempty ↥(Source L δ γ c₁) := by
  have hz : (0 : CellSource) =ᵐ[volume.restrict cell] (fun _ => (0:ℝ)) :=
    Lp.coeFn_zero ℝ 1 (volume.restrict cell)
  refine ⟨⟨0,fun t => ⟨FirstExteriorParity.symmetric_of_ae hz (fun _ => rfl),?_⟩⟩⟩
  filter_upwards [hz] with y hy
  change |(0 : CellSource) y| ≤ _ ∧ ((0 : CellSource) y ≠ 0 → _)
  rw [hy,abs_zero]
  exact ⟨(exp_pos _).le,fun h => (h rfl).elim⟩

def clock (s : Scale) (γ c₁ : ℝ) :
    C(↥(Source s.L (s.l/s.m) γ c₁),C(s.I,CellSource)) :=
  ⟨fun q => q.val.comp (physical s),
    (FirstSourceFamily.translate_isometry s).continuous.comp continuous_subtypeVal⟩

theorem clock_allowed (q : Source s.L (s.l/s.m) γ c₁) :
    Allowed s.L s.l γ c₁ s.m (clock s γ c₁ q) :=
  ⟨(clock s γ c₁ q).continuous,fun t => (q.property (physical s t)).1,
    fun t => (q.property (physical s t)).2⟩

theorem clock_restore (q : Source s.L (s.l/s.m) γ c₁) (t : full s.L) :
    restored s (clock s γ c₁ q) t = q.val t := by
  rw [FirstCorrectedTransport.restored_eq s _ t.property]
  exact congrArg q.val (FirstSourceFamily.right s t)

section Input

variable (q : Source L δ γ c₁)

theorem size (t : full L) :
    ∀ᵐ y ∂volume.restrict cell, ‖q.val t y‖ ≤ exp (-(c₁*L)) := by
  filter_upwards [(q.property t).2] with y hy
  exact (Real.norm_eq_abs _).le.trans hy.1

theorem support (t : full L) :
    ∀ᵐ y ∂volume.restrict cell, q.val t y ≠ 0 → |y.2| ≤ 2*γ*δ :=
  ((q.property t).2).mono fun _ h => h.2

theorem band (hd : 0 < δ) (hg : γ ≤ 1/16) (t : full L) :
    FirstSmoothInput.Band δ (q.val t) := by
  filter_upwards [support q t] with y hy hne
  exact (hy hne).trans (by linarith [mul_le_mul_of_nonneg_right hg hd.le])

theorem small (ha : 0 < α) (h1 : α < 1) (t : full L) (z : Point) :
    ‖TorusKernel.velocity (kernel α) (q.val t) z‖ ≤ mass α * exp (-c₁*L) := by
  let u := fun y => if |q.val t y| ≤ exp (-(c₁*L)) then q.val t y else 0
  have hu (y : Point) : |u y| ≤ exp (-(c₁*L)) := by
    unfold u
    split
    · assumption
    · rw [abs_zero]; exact (exp_pos _).le
  have he : TorusKernel.velocity (kernel α) (q.val t) z =
      TorusKernel.velocity (kernel α) u z := by
    apply integral_congr_ae
    filter_upwards [(q.property t).2] with y hy
    rw [show u y = q.val t y from ite_eq_left hy.1]
  rw [he,neg_mul]
  exact FirstStageSolution.velocity_bound ha h1 hu z

theorem exterior (ha : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hP : 64 ≤ 2*π/δ)
    (hg : γ ≤ 1/16) (t : full L) (z : Point) (hlo : 3/4 < |z.2|) (hhi : |z.2| < 5/4) :
    DifferentiableAt ℝ (outside α (2*π/δ) hd (q.val t)) z ∧
    rotatedGradient (outside α (2*π/δ) hd (q.val t)) z =
      δ⁻¹ • TorusKernel.velocity (kernel α) (q.val t) (δ • z) := by
  have hb := size q t
  have hs := support q t
  have hsize : 16 ≤ 2*π/δ := by linarith
  have hm := FirstCorrectedTransport.mem_region hlo hhi
  exact ⟨(ExteriorRotation.stream_derivative ha h1 hd hsize hg hb hs hm).differentiableAt,
    ExteriorRotation.stream_velocity ha h1 hd hsize hg hb hs hm⟩

variable {w : WaveResolvent.Space F 0} {Z : LevelGraph.Point → ℝ}

theorem combined (hG : Graph F w L f Z) (hp : PeriodicGraph F L f δ Z)
    (ha : 0 < α) (h1 : α < 1) (hd : 0 < δ) (hP : 64 ≤ 2*π/δ)
    (hg : γ ≤ 1/16) (hL : 0 < L)
    {Q : ℝ → CellSource} (hQ : ∀ t : full L, Q t = q.val t)
    (t : full L) (z : Point) (hlo : 3/4 < |z.2|) (hhi : |z.2| < 5/4) :
    DifferentiableAt ℝ (stream α (2*π/δ) F f Z hd Q t) z ∧
    δ⁻¹ • (δ^α • TorusKernel.velocity (kernel α) (first F f δ Z t) (δ • z) +
      TorusKernel.velocity (kernel α) (q.val t) (δ • z)) =
    Kd ρ α (FirstMatrix.width δ) (plane F f Z t) z +
      rotatedGradient (stream α (2*π/δ) F f Z hd Q t) z := by
  obtain ⟨hc,hu⟩ := exterior q ha h1 hd hP hg t z hlo hhi
  have hδ : δ = 2*π/(2*π/δ) := by field_simp
  have hz : |z.2| < 3/2 := by linarith
  have near := FirstCorrectionFubini.near hG.levels t.property hz f ha h1 hP
  unfold stream
  rw [hQ t,smul_add,← mul_smul,show δ⁻¹ * δ^α = δ^(α-1) by
    rw [Real.rpow_sub_one hd.ne',div_eq_inv_mul],← hu]
  exact FirstCorrection.stream ha h1 hP hd hδ (hG.supported hL t.property)
    (FirstTransport.plane_period hG.levels hp t.property) hz near hc

end Input

/-- Proposition 5.13(i) with the physical velocity, including the
derivatives at the two endpoints. -/
structure Solution (α : ℝ) (q : Source L δ γ c₁) (W : Path) : Prop where
  shape : Shape δ (full L) W
  smooth : ∀ t ∈ full L, SmoothPeriodic (W t)
  equation : ∀ t : full L, ∀ z, HasDerivWithinAt (fun r => W r z)
    (-(fderiv ℝ (W t) z (δ^α • Synthesis.velocity α (W t) z +
      TorusKernel.velocity (kernel α) (q.val t) z))) (full L) t

section Dynamics

variable {he : F.ε ≤ 1/10} {ha : 0 < α} {hu : α < 1}
  {hf : CriticalBand.Thin α F} {E : WaveResolvent.Space F 0} {B Z U D γ₀ c₂ : ℝ}
  {V : WaveHigh.Series F he ha hu s.l s.μ s.weight.le E}
  {p : Problem s ha hu hf he B Z U D γ₀ c₂ V}

abbrev width (s : Scale) := s.l / s.m
abbrev Domain (s : Scale) (γ c₁ : ℝ) := ↥(Source s.L (width s) γ c₁)

theorem pos (s : Scale) : 0 < width s := div_pos s.weight (by exact_mod_cast s.grid)

variable {q : Domain s γ c₁} (o : Output p (clock s γ c₁ q))

def potential : Path :=
  stream α (period s.l s.m) F s.l o.Z (pos s) (restored s (clock s γ c₁ q))

theorem equation :
    ∀ t ∈ full s.L, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
    HasDerivWithinAt (fun r => o.Z ((r,x),y))
      (s.l * deriv (LevelGraph.bracket (Gd ρ α (FirstMatrix.width (width s))) (Weighted.p F)
        (fun _ => s.l) o.Z 1 0 (potential o t) t y) x) (full s.L) t := by
  let Ξ : Path := fun t => if h : t ∈ s.I then
    FirstExteriorSystem.stream p.r.external.scale (clock s γ c₁ q ⟨t,h⟩) else 0
  have hΞ (t : s.I) : Ξ t = FirstExteriorSystem.stream p.r.external.scale (clock s γ c₁ q t) :=
    dite_eq_left t.property
  refine FirstCorrectedTransport.translate (q := restored s (clock s γ c₁ q))
    (pos s) ?_ (o.equation hΞ)
  intro t ht
  rw [FirstCorrectedTransport.restored_eq s _ ht]
  exact (hΞ ⟨t-s.T,FirstAdmissible.shift ht⟩).trans
    (FirstCorrectedTransport.outside_eq p.r.external.scale (pos s) rfl _)

abbrev W := first F s.l (width s) o.Z

theorem dynamics (hg : γ ≤ 1/16) (hG : Graph F E s.L s.l o.Z)
    (hi : ContDiff ℝ ∞ (W o 0))
    (hb : mass α * exp (-c₁*s.L) ≤ width s * freq s.L) :
    Solution α q (W o) ∧ Evolution F α s.L s.l (width s) o.Z (potential o) := by
  have hd := pos s
  have hδ : width s = 2*π/(period s.l s.m) := by
    change width s = 2*π/(2*π/width s)
    field_simp
  have hd' := FirstCorrection.small p.r.hp hδ
  have hp : PeriodicGraph F s.L s.l (width s) o.Z := FirstAdmissible.period s o.coeffs
  have hm := combined q hG hp ha hu hd p.r.hp hg s.pos (clock_restore q)
  have hE : Evolution F α s.L s.l (width s) o.Z (potential o) := by
    refine ⟨hp,fun t ht x y h₀ h₁ => (hm ⟨t,ht⟩ (x,y) h₀ h₁).1,equation o,?_⟩
    intro t ht
    let t' : full s.L := ⟨t,ht⟩
    exact FirstMatrix.exterior_bound (V := TorusKernel.velocity (kernel α) (q.val t')) hd
      (fun z hz hz' => (hm t' z hz hz').2) (fun z _ => (small q ha hu t' _).trans hb)
  have hw := FirstTransport.shape hG.levels (FirstMatrix.unique s.pos) hG.odd hp hd hd'
  have he (t : full s.L) (z : Point) : HasDerivWithinAt (fun r => W o r z)
      (-(fderiv ℝ (W o t) z ((width s)^α • TorusKernel.velocity (kernel α) (W o t) z +
        TorusKernel.velocity (kernel α) (q.val t) z))) (full s.L) t := by
    let v := fun y => (width s)^α • TorusKernel.velocity (kernel α) (W o t) y +
      TorusKernel.velocity (kernel α) (q.val t) y
    have hv : Periodic v := by
      intro y k
      simp only [v,HeatVelocity.velocity_periodic α _ y k]
    exact FirstTransport.level hG.levels (FirstMatrix.unique s.pos) hG.odd hd hd' ha hu
      (FirstVelocityError.d_pos hd) s.weight isClosed_Icc hE.diff hE.equation t.property v hv
      (fun x hx hx' => (hm t x hx hx').2) z
  obtain ⟨K,hK⟩ := FirstTransport.bddJet s.time hw.reg hw.periodic
  have hs := FirstSmoothInput.smooth (W := W o) (a := (width s)^α) hd hd' ha hu s.time.le
    q.val (band q hd hg) (size q) hK hw.periodic hi hw.active he
  refine ⟨⟨hw,hs,?_⟩,hE⟩
  intro t z
  rw [← HeatVelocity.velocity_eq_synthesis ha hu (hs t t.property)]
  exact he t z

end Dynamics

def matrix (α δ : ℝ) (W : Path) (t : ℝ) : Mat :=
  δ^α • fderiv ℝ (Synthesis.velocity α (W t)) 0

/-- All five assertions use one assignment. Its traces are given the
topology of uniform convergence of all jets on the fundamental cell and
uniform convergence of matrix paths. -/
def Realized (α L f δ γ c₁ c C : ℝ) (cost : ℕ → ℝ) : Prop :=
  ∃ W : Source L δ γ c₁ → Path, ∃ h : ∀ q, Solution α q (W q),
    (∀ q n z, ‖iteratedFDeriv ℝ n (W q 0) z‖ ≤ cost n) ∧
    (∀ q, Budget δ (time L) γ (flow α δ (W q))) ∧
    (∀ q, FirstMatrix.Result c C L f (matrix α δ (W q))) ∧
    ∃ A : C(↥(Source L δ γ c₁),C(full L,Mat)),
      (∀ q t, A q t = matrix α δ (W q) t) ∧
      Continuous fun q => (StripSpace.ofSmooth (W q 0)
        ((h q).smooth 0 ⟨le_rfl,by unfold time; positivity⟩).1,A q)

section Assignment

variable {he : F.ε ≤ 1/10} {ha : 0 < α} {hu : α < 1}
  {hf : CriticalBand.Thin α F} {E : WaveResolvent.Space F 0} {B Z U D γ₀ c₂ : ℝ}
  {V : WaveHigh.Series F he ha hu s.l s.μ s.weight.le E}

/-- Keep the forced graph and the physical traces synchronized even
when different (a.e. equal) exterior representatives are chosen. -/
theorem assignment (r : Bundle s ha hu hf he B Z U D γ₀ c₂ V)
    (o : ∀ q : Domain s γ c₁, Output r.p (clock s γ c₁ q))
    (hg : γ ≤ 1/16)
    (hb : mass α * exp (-c₁*s.L) ≤ width s * freq s.L)
    (hv : ∀ {Z : LevelGraph.Point → ℝ}, Graph F E s.L s.l Z →
      PeriodicGraph F s.L s.l (width s) Z →
      (∀ t ∈ full s.L, ContDiff ℝ ∞ (first F s.l (width s) Z t)) →
      Budget (width s) s.T γ (flow α (width s) (first F s.l (width s) Z)))
    (hm : ∀ {Z : LevelGraph.Point → ℝ} {Ψ : Path} {A : ℝ → Mat},
      Graph F E s.L s.l Z → Evolution F α s.L s.l (width s) Z Ψ →
      (∀ t ∈ full s.L, ContDiff ℝ ∞ (first F s.l (width s) Z t)) →
      FirstMatrix.Actual F α s.L s.l (width s) Z A →
      FirstMatrix.Result c C s.L s.l A) :
    Realized α s.L s.l (width s) γ c₁ c C r.cost := by
  let a : StripSpace.Parameters :=
    ⟨α,width s,c,C,fun _ => s.L,0,fun _ => r.cost,r.cost⟩
  have hi (q) : StripMap.FirstResult a (W (o q) 0) :=
    r.initial rfl (fun _ => le_rfl) (o q)
  have h (q) := dynamics (o q) hg (r.graph (o q)) (hi q).smooth.1 hb
  have hs (q) (t) (ht : t ∈ full s.L) := ((h q).1.smooth t ht).1
  refine ⟨fun q => W (o q),fun q => (h q).1,fun q => (hi q).bounds,?_,?_,?_⟩
  · exact fun q => hv (r.graph (o q)) (h q).2.periodic (hs q)
  · exact fun q => hm (r.graph (o q)) (h q).2 (hs q) (fun _ _ => rfl)
  · have hd := pos s
    have hδ : width s = 2*π/(period s.l s.m) := by
      change width s = 2*π/(2*π/width s)
      field_simp
    have hdep := FirstStageSolved.depends (clock s γ c₁) o
    exact FirstStageContinuity.outputs hdep (fun q => r.graph (o q)) s.pos ha hu
      hd (FirstCorrection.small r.p.r.hp hδ) (fun q => (h q).1.smooth) hi

end Assignment

/-- Matrix constants are independent of the forcing and of both
parameters controlling the allowed sources. -/
theorem uniform (ha : 0 < α) (hu : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ F : Weighted.Front, ∀ he : F.ε ≤ 1/10, F.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∀ {c₁ γ : ℝ}, 0 < c₁ → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop, ∀ s : Scale, s.L = L → s.m = FirstScale.waveCount α L →
    ∀ {u R G z} (g : WaveCone.Frozen F ha hu s.l u R G z),
    s.l ∈ Icc lo hi → WeightedBlock.m F (Dispersion.input ha hu le_rfl s.l) < 0 →
    ∀ {hf : CriticalBand.Thin α F} {B Z U D γ₀ c₂ : ℝ}
      {V : WaveHigh.Series F he ha hu s.l s.μ s.weight.le (WaveAssembly.seed g 0)}
      (r : Bundle s ha hu hf he B Z U D γ₀ c₂ V),
    (∀ q : Domain s γ c₁, Output r.p (clock s γ c₁ q)) →
    Realized α s.L s.l (width s) γ c₁ cA CA r.cost := by
  obtain ⟨εmax,hεmax,h⟩ := FirstMatrix.uniform ha hu
  refine ⟨εmax,hεmax,?_⟩
  intro F he hε lo hi hlo hlh
  obtain ⟨cA,CA,hcA,hCA,hM⟩ := h F he hε lo hi hlo hlh
  refine ⟨cA,CA,hcA,hCA,?_⟩
  intro c₁ γ hc hg hg'
  filter_upwards [hM,FirstVerticalBudget.oriented ha hu F he hi hg,
    FirstStageSolution.absorb ha hu hc hlo] with L hm hv hb
  intro s hL hN u R G z g hf hm' hF B Z U D γ₀ c₂ V r o
  subst L
  have hd : width s = FirstMatrix.delta α s.L s.l := by rw [width,FirstMatrix.delta,hN]
  refine assignment r o hg' ?_ ?_ ?_
  · rw [hd]
    exact hb s.l hf.1
  · intro Z hG hp hs
    rw [hd] at hp hs ⊢
    exact (hv g (hlo.trans_le hf.1) hf.2 hG hp).2 hs
  · intro Z Ψ A hG hE hs hA
    rw [hd] at hE hs hA
    exact hm g hf hm' hG hE hs hA

open CriticalBand (Thin)
open CriticalWindow (critical)
open UniformSelection (Selection)
open FirstScale (waveCount countExponent)
open FirstMatrix (delta)

/-- A fixed frequency selector and thickness supply constants for the
whole map, in the order of Proposition 5.13. The scale threshold can
depend on the two exterior parameters but the jet bounds cannot. -/
def Statement (α lo hi : ℝ) (freq : ℝ → ℝ) : Prop :=
  ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∃ cost : ℝ → ℕ → ℝ,
    ∀ {c₁ γ : ℝ}, 0 < c₁ → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop,
      let f := freq (StripWave.mu L)
      f ∈ Icc lo hi ∧ L ≤ (waveCount α L : ℝ) ∧
      (waveCount α L : ℝ) ≤ L^countExponent α ∧ (∀ n, 0 < cost L n) ∧
      Realized α L f (delta α L f) γ c₁ cA CA (cost L)

variable {k r b d B ε t R : ℝ} {ha : 0 < α} {hu : α < 1}

theorem selected (S : Selection ha hu k r b d B ε t R) :
    ∃ ε₀ > 0, ∀ F : Weighted.Front, ∀ hf : Thin α F, ∀ hF : F.ε ≤ ε, F.ε ≤ ε₀ →
      Statement α (3/4*t) R (S.data F hF hf).frequency := by
  obtain ⟨εa,hεa,Z,hZ,hb⟩ := FirstCostUniform.uniform ha hu
  obtain ⟨εs,hεs,hs⟩ := uniform ha hu
  refine ⟨min εa εs,lt_min hεa hεs,?_⟩
  intro F hf hF hsmall
  obtain ⟨he,H,hH,U,hU,D,hD,hA⟩ := hb F hf (hsmall.trans (min_le_left ..))
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ R := by linarith only [(S.span F hf).1,(S.span F hf).2,S.lower]
  obtain ⟨cA,CA,hcA,hCA,hI⟩ := hs F he (hsmall.trans (min_le_right ..)) _ _ hlo hlh
  let A : FirstTowerRate.Branch ha hu hf (critical ha hu hf 0-r) d B := S.data F hF hf
  obtain ⟨cost,hcost⟩ := hA _ _ _ A
  refine ⟨cA,CA,hcA,hCA,cost,?_⟩
  intro c₁ γ hc hg hg'
  filter_upwards [eventually_ge_atTop 2,hI hc hg hg', hcost c₁ hc] with L hL hi h
  intro f
  obtain ⟨c₂,hc₂,hc',s,hℓ,hf',hN,hband,hm,hr,k',g,z,v,V,p,hp⟩ := h
  have hfreq : s.l ∈ Icc (3/4*t) R :=
    ⟨(mul_le_mul_of_nonneg_left (S.span F hf).1 (by norm_num)).trans hband.1,
      hband.2.trans (S.span F hf).2⟩
  have heq : s.l = f := hf'
  have hz := (FirstScale.waveCount_bounds ha hu hL).2
  have hsol := hi s hℓ hN v hfreq hm p (fun q =>
    p.p.solve _ ((clock_allowed q).mono (s := s) hg' hc'))
  have hw : width s = delta α L f := by rw [width,delta,hN,heq]
  rw [hw,hp,hℓ,heq] at hsol
  refine ⟨heq ▸ hfreq,hz.1,hz.2,?_,hsol⟩
  rw [← hp]
  exact p.pos

/-- For every interior exponent, one can choose the physical spectral
branch and a front satisfying any extra positive thickness cap. -/
theorem proposition (ha : 0 < α) (hu : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ k r b d B ε t R, ∃ S : Selection ha hu k r b d B ε t R,
    ∃ F : Weighted.Front, ∃ hf : Thin α F, ∃ hF : F.ε ≤ ε,
      F.ε ≤ η ∧ Statement α (3/4*t) R (S.data F hF hf).frequency := by
  obtain ⟨k,r,b,d,B,ε,t,R,S⟩ := UniformSelection.selection ha hu
  obtain ⟨ε₀,hε₀,h⟩ := selected S
  obtain ⟨F,he,hF,hf⟩ := S.compatible_front (lt_min hη hε₀)
  exact ⟨k,r,b,d,B,ε,t,R,S,F,hf,hF,he.trans (min_le_left ..),
    h F hf hF (he.trans (min_le_right ..))⟩

end Gsqg.FirstStageAllowed
