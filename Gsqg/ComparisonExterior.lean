module

public import Gsqg.ComparisonGeneral
public import Gsqg.RoughPhysical
public import Gsqg.OuterInputs
public import Gsqg.ExteriorJets
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public section

/-!
# Exterior fields of the actual assigned strip

Only the two open bands are needed for the rough field. Recover its
Fréchet derivatives there from the absolutely convergent spectral jets.
Convert mixed derivatives to tensor bounds before using the fixed
vertical cutoff of the early-time construction.
-/

noncomputable section
namespace Gsqg.ComparisonExterior

open Set Filter MeasureTheory Real Metric
open EarlyGraph (region region_open)
open LevelComparison (Bounded)
open ExteriorGaussian (Source Rough)
open Partials (dx dy mixed coord)
open scoped ContDiff Topology

set_option maxRecDepth 12000

variable {α R γ c₁ L : ℝ} {θ : Source} {x : Point} {m : ℕ}

theorem band (hx : x ∈ region) : |x.2| ∈ Icc (1/2:ℝ) (3/2) :=
  Ioo_subset_Icc_self hx

theorem complex_band (hx : x ∈ region) : (x.2:ℂ) ∈ ExteriorGaussian.region :=
  ExteriorGaussian.band_region (band hx) (mem_closedBall_self (by norm_num))

def pair (u v : ℝ) : Point →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

def J (α : ℝ) (θ : Source) (i j : ℕ) : Field := (ExteriorJets.jet α θ i j).uncurry

section Rough
variable (hα : 0 < α) (h₁ : α < 1) (hγ : γ ≤ 1/16) (h : Rough R γ c₁ L θ)
include hα h₁ hγ h

theorem jet_cont (i j : ℕ) : ContinuousOn (J α θ i j) region := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hz : Continuous (fun z : region => z.val) := continuous_subtypeVal
  have hc := ExteriorJets.continuous_partials hα h₁ hz.fst hz.snd
    (continuous_const (y := θ)) (M := ‖θ‖) (fun _ => le_rfl)
    (fun _ => h.in_slab hγ) (fun z => band z.property) i j
  exact hc.congr fun z => ExteriorJets.partial_formula hα h₁ (h.in_slab hγ)
    (complex_band z.property) z.val.1 i j

theorem jet_derivative (i j : ℕ) (hx : x ∈ region) :
    HasFDerivAt (J α θ i j) (pair (J α θ (i+1) j x) (J α θ i (j+1) x)) x := by
  let δ := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)
  have hd := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := x)
    (f := ExteriorJets.jet α θ i j)
    (f₁ := fun a b => δ (ExteriorJets.jet α θ (i+1) j a b))
    (f₂ := fun a b => δ (ExteriorJets.jet α θ i (j+1) a b))
    ((region_open.eventually_mem hx).mono (fun z hz =>
      (ExteriorJets.jet_horizontal hα h₁ (complex_band hz) z.1 i j θ).hasFDerivAt))
    ((region_open.eventually_mem hx).mono (fun z hz =>
      (ExteriorJets.jet_vertical hα h₁ (complex_band hz) z.1 i j θ).hasFDerivAt))
    ((δ.continuous.comp_continuousOn (jet_cont hα h₁ hγ h (i+1) j)).continuousAt
      (region_open.mem_nhds hx))
    ((δ.continuous.comp_continuousOn (jet_cont hα h₁ hγ h i (j+1))).continuousAt
      (region_open.mem_nhds hx))
  refine hd.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change v.1 * J α θ (i+1) j x + v.2 * J α θ i (j+1) x = _
  simp [pair,mul_comm]

theorem jet_smooth (i j n : ℕ) : ContDiffOn ℝ n (J α θ i j) region := by
  induction n generalizing i j with
  | zero => exact contDiffOn_zero.mpr (jet_cont hα h₁ hγ h i j)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      region_open.uniqueDiffOn]
    refine ⟨by simp,fun z => pair (J α θ (i+1) j z) (J α θ i (j+1) z),?_,
      fun z hz => (jet_derivative hα h₁ hγ h i j hz).hasFDerivWithinAt⟩
    exact ((ih (i+1) j).smul contDiffOn_const).add ((ih i (j+1)).smul contDiffOn_const)

theorem jet_mixed (i j k l : ℕ) (hx : x ∈ region) :
    mixed k l (J α θ i j) x = J α θ (i+k) (j+l) x := by
  induction k generalizing x with
  | zero =>
    induction l generalizing x with
    | zero => rfl
    | succ l ih =>
      have he : mixed 0 l (J α θ i j) =ᶠ[𝓝 x] J α θ i (j+l) :=
        (region_open.eventually_mem hx).mono fun z hz => ih hz
      simp only [mixed,Function.iterate_zero_apply,Function.iterate_succ_apply']
      change coord 1 (mixed 0 l (J α θ i j)) x = _
      rw [coord,he.fderiv_eq,(jet_derivative hα h₁ hγ h i (j+l) hx).fderiv]
      simp [pair, Nat.add_assoc]
  | succ k ih =>
    have he : mixed k l (J α θ i j) =ᶠ[𝓝 x] J α θ (i+k) (j+l) :=
      (region_open.eventually_mem hx).mono fun z hz => ih hz
    rw [← Partials.coord_first_mixed,coord,he.fderiv_eq,
      (jet_derivative hα h₁ hγ h (i+k) (j+l) hx).fderiv]
    simp [pair, Nat.add_assoc]

end Rough

def rotated (g : Field) (z : Point) : Point := (-dy g z, dx g z)

theorem rotated_odd {g : Field} (he : ∀ z, g (-z) = g z) (z : Point) :
    rotated g (-z) = -rotated g z := by
  have hx : (fun t => g (t,-z.2)) = fun t => g (-t,z.2) := by
    funext t
    simpa using (he (t,-z.2)).symm
  have hy : (fun t => g (-z.1,t)) = fun t => g (z.1,-t) := by
    funext t
    simpa using (he (-z.1,t)).symm
  simp only [rotated,dx,dy,Prod.fst_neg,Prod.snd_neg,hx,hy]
  rw [deriv_comp_neg (fun r => g (z.1,r)),deriv_comp_neg (fun r => g (r,z.2)),neg_neg,neg_neg]
  ext <;> simp

theorem rotated_eq {g : Field} (hg : DifferentiableAt ℝ g x) :
    rotated g x = MatrixContinuity.rotatedGradient g x := by
  have h₀ := hg.hasFDerivAt.comp_hasDerivAt_of_eq x.1
    ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl
  have h₁ := hg.hasFDerivAt.comp_hasDerivAt_of_eq x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)) rfl
  exact Prod.ext (congrArg Neg.neg h₁.deriv) h₀.deriv

theorem density : region ⊆ closure (interior region) := by
  rw [region_open.interior_eq]
  exact subset_closure

theorem paired {u v : Field} {K : ℝ} (hu : Bounded region m K u)
    (hv : Bounded region m K v) : Bounded region m K (fun z => (u z,v z)) := by
  refine ⟨hu.reg.prodMk hv.reg,?_⟩
  intro k hk z hz
  rw [iteratedFDerivWithin_prodMk (hu.reg z hz) (hv.reg z hz) region_open.uniqueDiffOn hz
      (by exact_mod_cast hk : k ≤ (m:ℕ∞ω)),ContinuousMultilinearMap.opNorm_prod]
  exact max_le (hu.bound k hk z hz) (hv.bound k hk z hz)

theorem replace_field {u v : Point → Point} {K : ℝ} (h : Bounded region m K u)
    (he : EqOn v u region) : Bounded region m K v := by
  refine ⟨h.reg.congr he,?_⟩
  intro k hk z hz
  rw [iteratedFDerivWithin_congr he hz]
  exact h.bound k hk z hz

def cost (α : ℝ) (m : ℕ) :=
  ∑ i ∈ Finset.range (m+2), ∑ j ∈ Finset.range (m+2), |ExteriorJets.constant α i j|

theorem cost_nonneg (α : ℝ) (m : ℕ) : 0 ≤ cost α m := by unfold cost; positivity

theorem cost_le {i j : ℕ} (hi : i ≤ m+1) (hj : j ≤ m+1) :
    ExteriorJets.constant α i j ≤ cost α m := by
  have hi' : i ∈ Finset.range (m+2) := Finset.mem_range.mpr (by omega)
  have hj' : j ∈ Finset.range (m+2) := Finset.mem_range.mpr (by omega)
  exact (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun j => |ExteriorJets.constant α i j|) (fun _ _ => abs_nonneg _) hj').trans
    (Finset.single_le_sum (f := fun i =>
      ∑ j ∈ Finset.range (m+2), |ExteriorJets.constant α i j|) (fun _ _ => by positivity) hi'))

section Bounds
variable (hα : 0 < α) (h₁ : α < 1) (hγ : γ ≤ 1/16) (hR : 0 ≤ R) (h : Rough R γ c₁ L θ)
include hα h₁ hγ hR h

theorem component {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    Bounded region m (2^m * (cost α m * R * exp (-(c₁*L)))) (J α θ i j) := by
  have hc := cost_nonneg α m
  refine Bounded.of_mixed region_open.uniqueDiffOn density
    (jet_smooth hα h₁ hγ h i j m) (by positivity) ?_
  intro k l hkl z hz
  have hz' := interior_subset hz
  rw [jet_mixed hα h₁ hγ h i j k l hz']
  refine (ExteriorJets.jet_bound hα h₁ (band hz') z.1 _ _ θ).trans ?_
  rw [mul_assoc (cost α m)]
  exact mul_le_mul (cost_le (by omega) (by omega)) (h.mass hγ hR) (norm_nonneg _) hc

theorem rough_bound (m : ℕ) : Bounded region m
    (2^m * cost α m * R * exp (-(c₁*L))) (rotated (ExteriorJets.potential α θ)) := by
  rw [mul_assoc (2^m) (cost α m),mul_assoc (2^m)]
  have hY := component (m := m) hα h₁ hγ hR h (show 0 ≤ (1:ℕ) by norm_num) le_rfl
  have hX := component (m := m) hα h₁ hγ hR h (show (1:ℕ) ≤ 1 from le_rfl) (Nat.zero_le _)
  have hn : Bounded region m (2^m * (cost α m * R * exp (-(c₁*L)))) (-(J α θ 0 1)) := by
    refine ⟨hY.reg.neg,?_⟩
    intro k hk z hz
    rw [iteratedFDerivWithin_neg_apply region_open.uniqueDiffOn hz,norm_neg]
    exact hY.bound k hk z hz
  refine replace_field (paired hn hX) ?_
  intro z hz
  have hf := ExteriorJets.partial_formula hα h₁ (h.in_slab hγ) (complex_band hz) z.1
  exact Prod.ext (congrArg Neg.neg (hf 0 1)) (hf 1 0)

end Bounds

section Smooth
open StripProjection (Class)
open ExteriorPotential (projectedReal velocity)
variable {D d C M K : ℝ} {p : Class α D C d R}

theorem smooth_bound (h : ExteriorPotential.Bounds p M K) (hK : 0 ≤ K) (m : ℕ) :
    Bounded region m (2^m*K) (velocity p M) := by
  have hf : (fun z => (velocity p M z).1) = -(coord 1 (projectedReal p M)) := by
    rw [Partials.coord_one h.smooth]; rfl
  have hg : (fun z => (velocity p M z).2) = coord 0 (projectedReal p M) := by
    rw [Partials.coord_zero h.smooth]; rfl
  have hx : ContDiffOn ℝ m (fun z => (velocity p M z).1) region := by
    rw [hf]
    exact ((Partials.smooth_coord h.smooth _).neg.of_le (by simp)).contDiffOn
  have hy : ContDiffOn ℝ m (fun z => (velocity p M z).2) region := by
    rw [hg]
    exact ((Partials.smooth_coord h.smooth _).of_le (by simp)).contDiffOn
  have hderiv (i j : ℕ) (x : Point) (h' : x ∈ interior region) :=
    (Kernel.norm_le_radius _).trans (h.derivatives i j x.1 x.2 (band (interior_subset h')).2)
  refine paired (Bounded.of_mixed region_open.uniqueDiffOn density hx hK ?_)
    (Bounded.of_mixed region_open.uniqueDiffOn density hy hK ?_)
  · intro i j _ z hz
    simpa [velocity,Real.norm_eq_abs] using (norm_fst_le _).trans (hderiv i j z hz)
  · intro i j _ z hz
    simpa [velocity,Real.norm_eq_abs] using (norm_snd_le _).trans (hderiv i j z hz)

theorem field_odd (h : ∀ x y : ℝ, ExteriorPotential.projected p M (-x) (-y) =
    ExteriorPotential.projected p M x y) (x : Point) :
    velocity p M (-x) = -velocity p M x :=
  rotated_odd (g := projectedReal p M) (fun z => by
    simpa only [projectedReal,Prod.fst_neg,Prod.snd_neg,Complex.ofReal_neg] using
      congrArg Complex.re (h z.1 z.2)) x

end Smooth

open Scales ComparisonScales ComparisonAssembly
open StripSpace StripSource
open StripProjection (Class)
open ExteriorPotential (projectedReal velocity)
open EarlyKernel (Domain)

variable {a : Parameters} {b C CV Cw : ℝ} {j : ℕ}
  {N : a.space → ℝ → MovingFrame.Mat} {F : ∀ x, MovingFrame.Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry F j C γ} {v : Family a (b^40)}
  {E : Exterior G v GevreyBump.ρ CV Cw}

def factor (α b Cw : ℝ) (j : ℕ) :=
  Q b (j+1) ^ ExteriorPotential.exponent (Cw+6) * D α b j ^ (-α/2)

structure Ready (α b CV Cw : ℝ) (j : ℕ) (R : ℝ) : Prop where
  radius : 2 ≤ R
  scale : 0 < D α b j
  order : 1 ≤ depth b Cw j
  cutoff : 0 < cutoffLength α b Cw j
  size : cutoffLength α b Cw j ≤ R
  smooth : ∀ p : Class α (D α b j) CV (cutoffLength α b Cw j) R,
    ExteriorPotential.Bounds p (depth b Cw j) (factor α b Cw j)
  odd : ∀ p : Class α (D α b j) CV (cutoffLength α b Cw j) R, ∀ x : Point,
    velocity p (depth b Cw j) (-x) = -velocity p (depth b Cw j) x
  error : ∀ p : Class α (D α b j) CV (cutoffLength α b Cw j) R, ∀ z : Point,
    |z.1| ≤ R → |z.2| ≤ 3/2 →
      ‖StripProjection.coord p [] z - velocity p (depth b Cw j) z‖ ≤ exp (-3*depth b Cw j)

theorem ready (hα : 0 < α) (h₁ : α < 1) (hv : 1 ≤ CV) (hw : 2 ≤ Cw) :
    ∀ᶠ b : ℝ in atTop, ∀ j, Ready α b CV Cw j (Widths.Rb α (Scales.L b j)) := by
  have hA : 1 ≤ Cw+6 := by linarith
  filter_upwards [ExteriorPotential.scale_choices hα h₁ hA CV,
    ExteriorPotential.part_a hα h₁ hA hv,ExteriorPotential.part_b.{0} hα h₁ hA hv le_rfl]
    with b hnum ha hb j
  obtain ⟨hR,hD,hM,hd,_⟩ := hnum j
  have hpos := zero_lt_one.trans_le hD
  have h₀ : 1 ≤ depth b Cw j := le_trans (by norm_num : (1:ℝ) ≤ 10) hM
  have hdep := zero_lt_one.trans_le h₀
  refine ⟨hR,hpos,h₀,div_pos hpos (mul_pos (by norm_num) hdep),hd,(hb j).1,?_,?_⟩
  · exact fun p => field_odd (fun x y => ((ha j p).1 x y).2)
  · exact fun p z hx hy => (Kernel.norm_le_radius _).trans ((ha j p).2 z.1 z.2 hx hy)

/-- Choose an L¹-valued representative of the rough field. All later
estimates and convolutions use this same representative. -/
structure Assignment (v : Family a (b^40)) (G : AssignedExterior.Geometry F j C γ) where
  src : C(a.space × Icc 0 (b^40), Source)
  value : ∀ z, src z =ᵐ[volume] v.source G.m γ z
  symmetry : ∀ z, ∀ᵐ y ∂volume, src z (-y) = src z y
  rough : ∀ z, Rough (Widths.Rb a.α (a.L j)) γ (a.c/2) (Scales.L b (j+1)) (src z)

theorem assign (h : StripSource.Admissible volume (StripSource.region γ (Widths.Rb a.α (a.L j)))
    (exp (-(a.c/2)*a.L (j+1))) (v.source G.m γ)) :
    Nonempty (Assignment v G) := by
  obtain ⟨u,hu⟩ := h.continuous
  let src : C(a.space × Icc 0 (b^40),Source) := u.uncurry
  have hval (z : a.space × Icc 0 (b^40)) : src z =ᵐ[volume] v.source G.m γ z :=
    hu z.1 z.2
  refine ⟨src,hval,?_,?_⟩
  · have hneg : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    intro z
    filter_upwards [hval z,hneg.quasiMeasurePreserving.ae (hval z)] with y hy hy'
    exact hy'.trans ((h.even z y).trans hy.symm)
  · intro z
    constructor
    · filter_upwards [hval z] with y hy
      rw [hy,← G.scales,← neg_mul]
      exact h.bound z y
    · filter_upwards [hval z] with y hy
      intro hny
      exact Classical.byContradiction fun hx => hny (hy.trans (h.outside z y hx))

theorem Assignment.rough_eq (u : Assignment v G) (z : a.space × Icc 0 (b^40)) (x : Point) :
    Kernel.convolve (HeatAnalytic.plane a.α) (u.src z) x =
      Kernel.convolve (HeatAnalytic.plane a.α) (v.source G.m γ z) x := by
  rw [Kernel.convolve_eq,Kernel.convolve_eq]
  exact integral_congr_ae ((u.value z).mono fun _ he => congrArg (· • _) he)


section Fields

variable {u : Assignment v G} {τ : ℝ}

def V₀ (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space) : Velocity :=
  EarlyTransport.read (S := b^40) (fun p => velocity (E.V (x,p.1)) (depth b Cw j) p.2)

def V₁ (u : Assignment v G) (x : a.space) : Velocity :=
  EarlyTransport.read (S := b^40) (fun p => EarlyData.rough a.α (u.src (x,p.1)) p.2)

theorem V₀_at (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space)
    (t : Icc 0 (b^40)) (z : Point) :
    V₀ E x t z = velocity (E.V (x,t)) (depth b Cw j) z :=
  EarlyTransport.read_at _ t z

theorem V₁_at (u : Assignment v G) (x : a.space)
    (t : Icc 0 (b^40)) (z : Point) :
    V₁ u x t z = EarlyData.rough a.α (u.src (x,t)) z :=
  EarlyTransport.read_at _ t z

theorem input (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (hα : 0 < a.α) (h₁ : a.α < 1) (hγ : γ ≤ 1/16) (hcv : 1 ≤ CV)
    (h : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j))) :
    EarlyData.Data (depth b Cw j) γ (a.c/2) (Scales.L b (j+1)) E.V u.src :=
  ⟨hα,h₁,h.radius,h.cutoff,h.size,h.scale,hcv,h.order,hγ,E.V.continuous,u.src.continuous,u.rough⟩

theorem V₀_restrict (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space) (ht : τ ≤ b^40)
    (p : Domain τ) :
    ComparisonGeneral.restrict τ (V₀ E x) p =
      velocity (E.V (x,EarlyStability.incl ht p.1)) (depth b Cw j) p.2 :=
  V₀_at E x (EarlyStability.incl ht p.1) p.2

theorem V₁_restrict (u : Assignment v G) (x : a.space) (ht : τ ≤ b^40)
    (p : Domain τ) :
    ComparisonGeneral.restrict τ (V₁ u x) p =
      EarlyData.rough a.α (u.src (x,EarlyStability.incl ht p.1)) p.2 :=
  V₁_at u x (EarlyStability.incl ht p.1) p.2

theorem parameter (x : a.space) (ht : τ ≤ b^40) :
    Continuous (fun p : Domain τ => (x,EarlyStability.incl ht p.1)) := by
  apply continuous_const.prodMk
  exact continuous_fst.subtypeVal.subtype_mk _

set_option maxHeartbeats 500000 in
theorem analytic (E : Exterior G v GevreyBump.ρ CV Cw) (x : a.space)
    (hcv : 1 ≤ CV) (h : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j))) (ht : τ ≤ b^40)
    (m : ℕ) :
    EarlyGraph.BandField m (EarlyGraph.coarse a.α (Scales.L b j) (2^(m+1))
      (ExteriorPotential.exponent (Cw+6))) (ComparisonGeneral.restrict τ (V₀ E x)) := by
  have hK : 0 ≤ factor a.α b Cw j := by
    have hQ := Q_pos b (j+1)
    have hD := h.scale
    unfold factor
    positivity
  rw [funext (V₀_restrict E x ht)]
  constructor
  · exact (EarlyData.smooth_continuous h.radius h.cutoff h.size h.scale hcv h.order
      (E.V.continuous.comp (parameter x ht)) continuous_snd).continuousOn
  · exact fun _ _ _ => h.odd _ _
  · intro t
    rw [EarlyGraph.coarse,mul_assoc]
    exact smooth_bound (h.smooth (E.V (x,EarlyStability.incl ht t))) hK (m+1)

def roughCost (α : ℝ) (m : ℕ) := 2^(m+1)*cost α (m+1)

theorem roughCost_nonneg (α : ℝ) (m : ℕ) : 0 ≤ roughCost α m :=
  mul_nonneg (by positivity) (cost_nonneg α _)

theorem rough (u : Assignment v G) (x : a.space) (hα : 0 < a.α) (h₁ : a.α < 1)
    (hγ : γ ≤ 1/16) (ht : τ ≤ b^40) (m : ℕ) :
    EarlyGraph.BandField m (EarlyGraph.rough a.α (Scales.L b j) (roughCost a.α m) (a.c/2))
      (ComparisonGeneral.restrict τ (V₁ u x)) := by
  have hR : 0 ≤ Widths.Rb a.α (a.L j) := by unfold Widths.Rb; positivity
  rw [funext (V₁_restrict u x ht)]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact EarlyData.rough_continuous hα h₁ hγ hR
      ((u.src.continuous.comp (parameter x ht)).comp continuous_subtypeVal)
      (fun _ => u.rough _) continuous_subtypeVal.snd (fun p => band p.property)
  · intro t z _
    exact rotated_odd (ExteriorJets.potential_even _ (u.symmetry _)) z
  · intro t
    have hh := rough_bound hα h₁ hγ hR (u.rough (x,EarlyStability.incl ht t)) (m+1)
    rw [G.scales] at hh
    exact hh

end Fields

section Physical

variable {u : Assignment v G} {τ : ℝ}

theorem approximation (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (x : a.space) (hα : 0 < a.α) (h₁ : a.α < 1) (hγ : γ ≤ 1/16)
    (h : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j))) :
    ComparisonResidual.Approximation E x (V₀ E x) (V₁ u x) := by
  constructor
  · intro t z hx hy
    rw [V₀_at]
    apply h.error
    · rw [← G.scales] at hx
      linarith [h.radius]
    · linarith [hy.2]
  · intro t z _ hy
    rw [V₁_at]
    exact (RoughPhysical.rough_eq (u.rough (x,t)) hγ hα h₁ z
      ⟨by linarith [hy.1],by linarith [hy.2]⟩).trans (u.rough_eq (x,t) z)

/-- Both parts are evaluated at the physical time. -/
def potential (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (x : a.space) : Path :=
  EarlyTransport.read (S := b^40)
    (fun p => projectedReal (E.V (x,p.1)) (depth b Cw j) p.2 +
      ExteriorJets.potential a.α (u.src (x,p.1)) p.2)

set_option maxHeartbeats 550000 in
theorem velocity_eq (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (x : a.space) (hα : 0 < a.α) (h₁ : a.α < 1) (hγ : γ ≤ 1/16)
    (h : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j))) (t : ℝ) (ht : t ∈ Icc 0 (b^40))
    (X Y : ℝ) (hy : 3/4 < |Y|) (hy' : |Y| < 5/4) :
    DifferentiableAt ℝ (potential u E x t) (X,Y) ∧
      (V₀ E x + V₁ u x) t (X,Y) = MatrixContinuity.rotatedGradient (potential u E x t) (X,Y) := by
  let p := (x,(⟨t,ht⟩ : Icc 0 (b^40)))
  have h₀ := (h.smooth (E.V p)).smooth.differentiable (by simp) (X,Y)
  have h₁' := (RoughPhysical.potential_derivative (u.rough p) hγ hα h₁ (X,Y)
    ⟨by change 1/2 < |Y|; linarith,by change |Y| < 3/2; linarith⟩).differentiableAt
  have he : potential u E x t = projectedReal (E.V p) (depth b Cw j) +
      ExteriorJets.potential a.α (u.src p) :=
    funext (EarlyTransport.read_at _ ⟨t,ht⟩)
  rw [he]
  refine ⟨h₀.add h₁',?_⟩
  change V₀ E x (⟨t,ht⟩ : Icc 0 (b^40)) (X,Y) +
    V₁ u x (⟨t,ht⟩ : Icc 0 (b^40)) (X,Y) = _
  rw [V₀_at,V₁_at]
  change rotated (projectedReal (E.V p) (depth b Cw j)) (X,Y) +
    rotated (ExteriorJets.potential a.α (u.src p)) (X,Y) = _
  rw [rotated_eq h₀,rotated_eq h₁']
  simp only [MatrixContinuity.rotatedGradient,fderiv_add h₀ h₁',map_add]

end Physical

section Application
open Outer FirstStretch

variable {c τ : ℝ} {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {w : Family a.enlarge (time (a.L 0))} {s : Stage (a := a) w ha hu hd c C τ j}

structure Fields (I : Inputs s γ GevreyBump.ρ CV Cw) where
  u : Assignment w I.G
  ready : Ready a.α (a.L 0) CV Cw j (Widths.Rb a.α (a.L j))
  gap : γ ≤ 1/16
  constant : 1 ≤ CV

set_option maxHeartbeats 500000 in
/-- Instantiate (H3) and (H4) before choosing the early graph. -/
theorem uniform (hα : 0 < α) (h₁ : α < 1) (hv : 1 ≤ CV) (hw : 2 ≤ Cw)
    (hγ : γ ≤ 1/16) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b →
    ∀ {c C τ : ℝ} {ha : 0 < a.α} {hu : a.α < 1}
      {hd : StripData.Conclusions a.enlarge} {v : Family a.enlarge (time (a.L 0))}
      {j : ℕ} {s : Stage (a := a) v ha hu hd c C τ j}
      (I : Inputs s γ GevreyBump.ρ CV Cw), Nonempty (Fields I) := by
  filter_upwards [ready hα h₁ hv hw] with b hr
  intro a he eb c C τ ha hu hd v j s I
  subst α b
  obtain ⟨u⟩ := assign (v := v) (G := I.G) I.rough
  have hs : a.L = Scales.L (a.L 0) := I.G.scales
  refine ⟨u,?_,hγ,hv⟩
  rw [congrFun hs j]
  exact hr j

end Application

/-- Constants for order m in the early iteration. The leading mode A,
the slow-graph bound Hs and the terminal loss Dg come from graph
construction. The rate c₀ is exactly the one used for the late clock. -/
def constants (α Cw C lo hi c₀ c₁ A Hs C₆ Dg : ℝ)
    (hC : 1 ≤ C) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ c₁/16) (hA : 0 ≤ A) (hs : 0 ≤ Hs)
    (m : ℕ) : ComparisonGeneral.Constants where
  lo := lo
  A := A
  Hs := Hs
  K := ComparisonGeneral.peakConstant C lo hi
  C₆ := C₆
  c := c₀
  c₁ := c₁
  coarse := 2^(m+1)
  loss := ExteriorPotential.exponent (Cw+6)
  rough := roughCost α m
  D := Dg
  lo_pos := hlo
  mode := hA
  slow := hs
  peak := by
    have hhi := hlo.trans_le hlh
    have hCp := zero_lt_one.trans_le hC
    unfold ComparisonGeneral.peakConstant
    positivity
  perturbation := hc₀
  rate := hc₁
  coarse_nonneg := by positivity
  rough_nonneg := roughCost_nonneg α m


end Gsqg.ComparisonExterior
