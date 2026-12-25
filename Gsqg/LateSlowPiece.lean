module

public import Gsqg.LateClock
public import Gsqg.ComparisonSlow

@[expose] public section

/-!
# The actual slow graph as a summand of the late solution (§5.9)

Pass from Lebesgue density to the mixed measure with zero values at
every integer. The dilation in the mass estimate is evaluated at the
same time as the Fourier coefficient. Replace the running extension
of the scale by the physical one only on the represented time slab.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
namespace Gsqg.LateSlowPiece

open Weighted (Front)
open Mixed (mixed ofDensity)
open LateClock (Piece)
open VerticalJet (Jet domain)
open AnalyticGraph (mass)
open GraphIncrement (profile)
open StarProduct (synth)
open LevelGraph (shape bands bracket)
open LevelVelocity (Gd)
open StripProjection (Class)
open SlowProfile (output)
open SlowDiagonal (slice)
open SlowStrip (Scales)
open StripTimes (epsilon)
open ExteriorPotential (projectedReal)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

section Density
variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

theorem mass_density (f : ℝ → E) (a : ℕ) (r l : ℝ) :
    mass mixed a r l (ofDensity f) = mass volume a r l f := by
  rw [mass,mass,Mixed.lintegral_mixed]
  simp only [Mixed.ofDensity_int,eNorm_zero,zero_mul,tsum_zero,add_zero]
  apply lintegral_congr_ae
  filter_upwards [Mixed.assemble_ae f 0] with k hk
  rw [ofDensity,hk]

theorem synth_density [NormedSpace ℂ E] [CompleteSpace E]
    (hf : Integrable f volume) (x : ℝ) :
    synth mixed (ofDensity f) x = synth volume f x := by
  have hi := Push.integrable_phase (Mixed.integrable_ofDensity_iff.mpr hf) measurable_id x
  simp only [id_eq] at hi
  rw [synth,synth,Mixed.integral_mixed hi]
  simp only [Mixed.ofDensity_int,smul_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [Mixed.assemble_ae f 0] with k hk
  rw [ofDensity,hk]

end Density

variable {P : Front} {p : Scales} {m : ℕ}
    {α D CV M R d l K Cw T τ : ℝ} {lam ν χ β : ℝ → ℝ}

/-- The projected stream alone, before composing either exterior
potential with a perturbed graph. -/
def stream (M : ℝ) (V : Icc 0 T → Class α D CV (D/(100*M)) R) :=
  EarlyTransport.read (S := T) (fun z => projectedReal (V z.1) M z.2)

def force (P : Front) (α d : ℝ) (lam ν β : ℝ → ℝ) (Y : LevelGraph.Point → ℝ)
    (Ψ : ℝ → Point → ℝ) (u : LevelGraph.Point) :=
  lam u.1.1 * deriv (bracket (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y
    (ν u.1.1) (β u.1.1) (Ψ u.1.1) u.1.1 u.2) u.1.2

theorem stream_at (V : Icc 0 T → Class α D CV (D/(100*M)) R)
    (t : Icc (0:ℝ) T) (z : Point) :
    stream M V t z = projectedReal (V t) M z :=
  EarlyTransport.read_at _ _ _

section Slices
variable {V : p.I → Class α D CV (D/(100*M)) R} {u : p.Fourier (domain P.ε) m}

def density (hm : 1 ≤ m) (u : p.Fourier (domain P.ε) m) (t : ℝ) :=
  ofDensity (slice hm u (p.clamp t))

theorem measurable (hm : 1 ≤ m) (u : p.Fourier (domain P.ε) m) (t : ℝ) :
    AEStronglyMeasurable (density hm u t) mixed :=
  (Mixed.integrable_ofDensity_iff.mpr (SlowDiagonal.integrable_slice hm u (p.clamp t))).1

theorem value (hm : 1 ≤ m) (hu : SlowSymmetry.Valid u)
    (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands P.ε) :
    profile (synth mixed (density hm u t) x) y = (output u ((t,x),y) : ℂ) := by
  rw [density,p.clamp_eq,synth_density (SlowDiagonal.integrable_slice hm u t),
    SlowDiagonal.synth_slice]
  exact hu.eq t x hy

theorem size (hm : 1 ≤ m) (h : SlowResult.Result P d l K ν χ β V u)
    (t : p.I) :
    mass mixed 1 0 (p.scale t) (density hm u t) ≤ ENNReal.ofReal (epsilon l ^ 3) := by
  rw [density,p.clamp_eq,mass_density]
  refine le_trans ?_ (h.late univ)
  apply lintegral_mono
  intro k
  refine le_trans ?_ (le_iSup_of_le t (le_iSup_of_le (mem_univ t) le_rfl))
  have ht := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hT := (p.bar_pos _).trans_le (p.lower _ (right_mem_Icc.mpr p.time_pos.le))
  have h₁ : 1 ≤ 1 + p.scale t * |k| := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ Real.exp (p.scale p.T/16 * |k|) := Real.one_le_exp (by positivity)
  have h₃ : 1 + p.scale t * |k| ≤
      (1 + p.scale t * |k|)^2 * Real.exp (p.scale p.T/16 * |k|) :=
    (le_self_pow₀ h₁ (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) h₂)
  have he := ENNReal.ofReal_le_ofReal
    (mul_le_mul h₃ (SlowDiagonal.lower_norm hm (SlowStrip.Scales.Symbol.raw u k t))
      (norm_nonneg _) (by positivity))
  rw [mul_comm (1 + _),ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,
    ENNReal.ofReal_add zero_le_one (mul_nonneg ht.le (abs_nonneg _)),ENNReal.ofReal_one] at he
  simpa only [slice,Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,pow_one,Wiener.horizontal] using he

end Slices

theorem small : ∀ᶠ l : ℝ in atTop, epsilon l ^ 3 ≤ 1/128 := by
  have ht : Tendsto (fun l => epsilon l ^ 3) atTop (𝓝 0) := by
    simpa using SourceCutoff.epsilon_tends.pow 3
  exact ht.eventually (ge_mem_nhds (by norm_num))


variable {Y : LevelGraph.Point → ℝ}

theorem bracket_scale {G : Point → ℝ} {lam' : ℝ → ℝ}
    {t y b a : ℝ} (hl : lam t = lam' t) (Ψ : Point → ℝ) :
    bracket G (Weighted.p P) lam Y a b Ψ t y =
      bracket G (Weighted.p P) lam' Y a b Ψ t y := by
  funext x
  simp only [bracket,LevelGraph.graphOp,hl]

theorem piece {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    (h : ComparisonSlow.Spectral P m l Cw K lam ν χ β V Y)
    (hl : epsilon l ^ 3 ≤ 1/128) (hτ : 0 ≤ τ) :
    Piece P τ T lam Y (force P α (D/(100*M)) lam ν β Y (stream M V)) (1/128) := by
  obtain ⟨p,rfl,u,_,_,hs,hr,rfl⟩ := h
  have hm : 1 ≤ m+2 := by omega
  have hi : Icc τ p.T ⊆ p.I := Icc_subset_Icc_left hτ
  have hu := hr.solution.1
  refine ⟨by norm_num,hr.admissible.smooth.mono (fun _ hw => ⟨⟨hi hw.1.1,trivial⟩,hw.2⟩),
    fun t ht x _ hy => hu.odd ⟨t,hi ht⟩ x hy,⟨density hm u,fun t _ => measurable hm u t,
      ?_,fun t ht x _ hy => value hm hu ⟨t,hi ht⟩ x hy⟩,?_⟩
  · intro t ht
    rw [← (hs t (hi ht)).1]
    exact (size hm hr ⟨t,hi ht⟩).trans (ENNReal.ofReal_le_ofReal hl)
  intro t ht x y hy
  let a : p.I := ⟨t,hi ht⟩
  refine (((hr.solution.2.2 x y hy).2 a).mono hi).congr_deriv ?_
  have hψ : SlowFlux.stream (p := p) (ComparisonSlow.read p rfl V) a = stream M V a := by
    funext z
    rw [SlowFlux.stream,p.clamp_eq,stream_at]
    rfl
  have hscale := (hs a a.property).1
  change p.scale a * deriv _ x =
    lam a * deriv (bracket _ _ _ _ (ν a) (β a) (stream M V a) a y) x
  rw [hscale,bracket_scale hscale,hψ]


section Assigned
open StripSpace StripSource FirstStretch Outer
open Gsqg.Scales (L)
open TimeChange (freq transverse)
open ComparisonAssembly (cutoffLength)
open ComparisonScales (depth)
open ComparisonResidual (weight)
variable {a : Parameters} {γ c C c₀ lo hi f : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {b : ComparisonClock.Clock s c₀ lo hi f} {x : a.enlarge.space}

def velocity (P : Front) (I : Inputs s γ GevreyBump.ρ CV Cw)
    (_b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) (Y : LevelGraph.Point → ℝ) :=
  force P a.α (cutoffLength a.α (a.L 0) Cw n) (freq f (time (a.L 0)) (s.frame x).g)
    (weight (s.frame x) a.α n) (transverse (s.frame x)) Y
    (stream (depth (a.L 0) Cw n) (fun t => I.E.V (x,t)))

theorem assigned (h : ComparisonSlow.Selection P m K I b x Y)
    (hl : epsilon (L (a.L 0) n) ^ 3 ≤ 1/128) :
    Piece P (b.joining x) (time (a.L 0)) (freq f (time (a.L 0)) (s.frame x).g)
      Y (velocity P I b x Y) (1/128) :=
  piece h hl (b.join x).start.le

end Assigned

section Bracket
open LevelGraph (Admissible W cylinder graphOp)
variable {U : LevelGraph.Point → ℝ} {t x y K' : ℝ}

theorem admissible (g : Piece P τ T lam Y U K') (he : P.ε ≤ 1/10) (hk : K' ≤ 1/32) :
    Admissible P.ε (Icc τ T) (Weighted.p P) Y := by
  obtain ⟨u,hm,hb,hu⟩ := g.spectrum
  exact LevelVelocity.of_mass P.small.1 he (LevelVelocity.smooth_p P).continuous
    (Weighted.p_odd P) (LevelVelocity.support_p P) g.smooth hm
    (fun t ht => (hb t ht).trans (ENNReal.ofReal_le_ofReal hk))
    (fun t ht x y hy => by rw [hu t ht x y hy,Complex.ofReal_re])

theorem graph_image (a : Admissible P.ε (Icc τ T) (Weighted.p P) Y)
    (ht : t ∈ Icc τ T) (hy : y ∈ bands P.ε) (x : ℝ) :
    3/4 < |y + Y ((t,x),y)| ∧ |y + Y ((t,x),y)| < 5/4 := by
  have hb : |Y ((t,x),y)| ≤ 1/32 := a.small _ ⟨⟨ht,trivial⟩,hy⟩
  rcases hy with hp | hp
  · rw [abs_of_pos (by linarith [(abs_le.mp hb).1,hp.1,a.narrow] : 0 < y+Y ((t,x),y))]
    constructor <;> linarith [hp.1,hp.2,(abs_le.mp hb).1,(abs_le.mp hb).2,a.narrow]
  rw [abs_of_neg (by linarith [(abs_le.mp hb).2,hp.2,a.narrow] : y+Y ((t,x),y) < 0)]
  constructor <;> linarith [hp.1,hp.2,(abs_le.mp hb).1,(abs_le.mp hb).2,a.narrow]

theorem graph_even (g : Piece P τ T lam Y U K')
    (ht : t ∈ Icc τ T) (hy : y ∈ bands P.ε) (x : ℝ) (α d : ℝ) :
    graphOp (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y t (-x) (-y) =
      graphOp (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y t x y := by
  unfold graphOp
  apply congrArg Neg.neg
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with r
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  rw [Weighted.p_odd]
  by_cases hz : z ∈ bands P.ε
  · rw [show -x - lam t * -r = -(x - lam t * r) by ring,g.odd t ht x y hy,g.odd t ht _ z hz]
    rw [show -y - -z + -Y ((t,x),y) - -Y ((t,x-lam t*r),z) =
        -(y-z+Y ((t,x),y)-Y ((t,x-lam t*r),z)) by ring,
      SlowSymmetry.primitive_neg (SlowSymmetry.kernel_neg GevreyBump.even α d),neg_mul_neg]
  have hzero : Weighted.p P z = 0 := LevelVelocity.support_p P z (fun hu =>
    hz (hu.elim (fun h => Or.inl (interior_subset h)) (fun h => Or.inr (interior_subset h))))
  simp only [hzero,neg_zero,zero_mul]

theorem bracket_even (g : Piece P τ T lam Y U K')
    (ht : t ∈ Icc τ T) (hy : y ∈ bands P.ε) (x : ℝ) (α d a b : ℝ)
    {Ψ : Point → ℝ} (hΨ : ∀ X Y, Ψ (-X,-Y) = Ψ (X,Y)) :
    bracket (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y a b Ψ t (-y) (-x) =
      bracket (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y a b Ψ t y x := by
  rw [bracket,bracket,graph_even g ht hy,g.odd t ht x y hy,neg_div,← neg_add,neg_sq,hΨ]

/-- A single spatial differentiability lemma works for both the
projected slow bracket and the total bracket. Away from the two
bands we first choose a measurable version of the graph. -/
theorem bracket_differentiable (g : Piece P τ T lam Y U K')
    (he : P.ε ≤ 1/10) (hk : K' ≤ 1/32) (hτ : τ < T)
    (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (ht : t ∈ Icc τ T) (hl : lam t ≠ 0) (hy : y ∈ bands P.ε)
    (x a b : ℝ) {Ψ : Point → ℝ}
    (hΨ : ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ Ψ (X,Y)) :
    DifferentiableAt ℝ (bracket (Gd GevreyBump.ρ α d) (Weighted.p P) lam Y a b Ψ t y) x := by
  classical
  have H := admissible g he hk
  let S := shape (Icc τ T) (bands P.ε)
  let Y' := S.piecewise Y (fun _ => 0)
  have hS : MeasurableSet S :=
    (measurableSet_Icc.prod MeasurableSet.univ).prod (measurableSet_Icc.union measurableSet_Icc)
  have hY' : Measurable Y' :=
    H.smooth.continuousOn.measurable_piecewise continuousOn_const hS
  have hy' : EqOn Y' Y S := fun _ hw => piecewise_eq_of_mem _ _ _ hw
  have A : Admissible P.ε (Icc τ T) (Weighted.p P) Y' := by
    refine ⟨H.positive,H.narrow,H.density,H.odd,H.support,H.smooth.congr hy',
      fun _ hw => (hy' hw).symm ▸ H.small _ hw,?_⟩
    intro w hw
    rw [fderivWithin_congr' hy' hw]
    exact H.slope w hw
  let L : ℝ → ℝ := fun _ => lam t
  have hw : ContDiffOn ℝ 1 (W (Weighted.p P) L Y') (cylinder (Icc τ T)) := by
    simpa using A.W_smooth (lam := L) (uniqueDiffOn_Icc hτ) 0 contDiffOn_const
      (LevelVelocity.smooth_p P) (by simpa using A.smooth)
  have hg := LevelVelocity.Gd_integrable GevreyBump.cutoff hα ha hd
  have hp (z : Point) := LevelGraph.potential_derivative hg
    (LevelVelocity.compact GevreyBump.cutoff.support hd) hw ht z
    (LevelGraph.integrable_potential (lam := L) hg A.integrable hY' t z.1 z.2)
  have hYx : DifferentiableWithinAt ℝ Y' S ((t,x),y) :=
    A.smooth.differentiableOn one_ne_zero _ ⟨⟨ht,trivial⟩,hy⟩
  have hc := HasFDerivWithinAt.comp_hasDerivAt (𝕜 := ℝ)
    (l := Y') (t := S) (f := fun r : ℝ => ((t,r),y)) x hYx.hasFDerivWithinAt
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x y))
    (Eventually.of_forall (fun _ => ⟨⟨ht,trivial⟩,hy⟩))
  have hv : DifferentiableAt ℝ (fun u => y + Y' ((t,u),y)) x :=
    hc.differentiableAt.const_add y
  have hpos := graph_image A ht hy x
  have hψ := hΨ (x/lam t) _ hpos.1 hpos.2
  let z : ℝ → Point := fun r => (r/lam t,y+Y' ((t,r),y))
  have hz : DifferentiableAt ℝ z x := (differentiableAt_id.div_const _).prodMk hv
  rw [bracket_scale (lam' := L) (show lam t = L t from rfl),
    ← LevelGraph.bracket_congr hy' (fun _ => H.support_bands) ht hy,
    LevelGraph.bracket_eq hg A.integrable A.zero hY' (show L t ≠ 0 from hl)]
  exact ((((hp (z x)).differentiableAt.const_mul a).add hψ).comp x hz).sub
    ((hv.pow 2).const_mul (b/2))

end Bracket

section Exterior
open StripSpace StripSource FirstStretch Outer
open ComparisonScales (depth)
open ComparisonExterior (Fields potential)

structure Regular (Ψ : Point → ℝ) : Prop where
  even : ∀ X Y, Ψ (-X,-Y) = Ψ (X,Y)
  diff : ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ Ψ (X,Y)

variable {a : Parameters} {γ c C : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  (e : Fields I) (x : a.enlarge.space) {t : ℝ}

include e in
theorem projected (ht : t ∈ Icc 0 (time (a.L 0))) :
    Regular (stream (depth (a.L 0) Cw n) (fun z => I.E.V (x,z)) t) := by
  let u := (x,(⟨t,ht⟩ : Icc 0 (time (a.L 0))))
  have h : stream (depth (a.L 0) Cw n) (fun z => I.E.V (x,z)) t =
      projectedReal (I.E.V u) (depth (a.L 0) Cw n) := funext (stream_at _ ⟨t,ht⟩)
  rw [h]
  exact ⟨fun X Y => by
    simp only [ExteriorPotential.projectedReal, Complex.ofReal_neg]
    exact congrArg Complex.re (ExteriorPotential.real_and_even (I.E.V u) e.ready.radius e.constant
      e.ready.scale e.ready.order X Y).2,
    fun X Y _ _ => (e.ready.smooth (I.E.V u)).smooth.differentiable (by simp) (X,Y)⟩

theorem combined (ht : t ∈ Icc 0 (time (a.L 0))) :
    Regular (potential e.u I.E x t) := by
  refine ⟨?_,fun X Y h₁ h₂ =>
    (ComparisonExterior.velocity_eq e.u I.E x ha hu e.gap e.ready t ht X Y h₁ h₂).1⟩
  let u := (x,(⟨t,ht⟩ : Icc 0 (time (a.L 0))))
  have h : potential e.u I.E x t = projectedReal (I.E.V u) (depth (a.L 0) Cw n) +
    ExteriorJets.potential a.α (e.u.src u) := funext (EarlyTransport.read_at _ ⟨t,ht⟩)
  intro X Y
  rw [h,Pi.add_apply,Pi.add_apply]
  simp only [projectedReal,Complex.ofReal_neg]
  exact congrArg₂ (· + ·)
    (congrArg Complex.re (ExteriorPotential.real_and_even (I.E.V u) e.ready.radius
      e.constant e.ready.scale e.ready.order X Y).2)
    (ExteriorJets.potential_even a.α (e.u.symmetry u) (X,Y))

end Exterior
end Gsqg.LateSlowPiece
