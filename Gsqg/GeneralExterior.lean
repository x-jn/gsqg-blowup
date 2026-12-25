module

public import Gsqg.GeneralInputs
public import Gsqg.ComparisonExterior

@[expose] public section

/-!
# Exterior velocities of an independent ordinary strip

Construct the velocity and potential on the active bands from the
closed-box jets in (H3) and the L¹ class in (H4). The projected smooth
field is global. The physical identification of the rough field is used
only away from its support. For early times only its product with the
fixed spatial cutoff needs global continuity.
-/

noncomputable section
namespace Gsqg.GeneralExterior

open Set Filter MeasureTheory Real
open GeneralInputs (Params Valid)
open ExteriorGaussian (Source Rough)
open ExteriorPotential (projectedReal velocity)
open ComparisonExterior (field_odd smooth_bound roughCost band rough_bound rotated rotated_eq rotated_odd)
open EarlyKernel (Domain)
open scoped ContDiff Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {α CV CM τ : ℝ} {s : Params}

def coarse (s : Params) : C(GeneralInputs.Datum s × s.I, s.Field) :=
  ⟨fun z => z.1.p z.2,GeneralInputs.continuous_p s⟩

def src (s : Params) : C(GeneralInputs.Datum s × s.I, Source) :=
  ⟨fun z => z.1.θ z.2,GeneralInputs.continuous_θ s⟩

def factor (s : Params) :=
  s.Q ^ ExteriorPotential.exponent s.CM * s.D ^ (-s.α/2)

/-- One threshold suffices for all projections, all orders and the
spectral cutoff of the physical family. -/
structure Fields (s : Params) : Prop where
  valid : Valid s
  radius : 2 ≤ s.R
  scale : 0 < s.D
  order : 1 ≤ s.M
  cutoff : 0 < s.d
  size : s.d ≤ s.R
  cut : 2 * ExteriorSmooth.bandwidth (ExteriorPotential.constant s.CV) s.M s.D ≤ 1
  smooth : ∀ p : s.Field, ExteriorPotential.Bounds p s.M (factor s)
  odd : ∀ p : s.Field, ∀ z : Point, velocity p s.M (-z) = -velocity p s.M z
  error : ∀ p : s.Field, ∀ z : Point, |z.1| ≤ s.R → |z.2| ≤ 3/2 →
      ‖StripProjection.coord p [] z - velocity p s.M z‖ ≤ exp (-3*s.M)

/-- Index zero of the scalar projection estimates has arbitrary real base
scale. The degree exponent is independent of all outer cutoffs. -/
theorem uniform (ha : 0 < α) (h₁ : α < 1) (hv : 1 ≤ CV) (hm : 1 ≤ CM) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, s.α = α → s.CV = CV → s.CM = CM → s.l = l →
      Valid s → Fields s := by
  filter_upwards [ExteriorPotential.scale_choices ha h₁ hm CV,ExteriorPotential.part_a ha h₁ hm hv,
    ExteriorPotential.part_b.{0} ha h₁ hm hv le_rfl] with l hnum hp hb
  intro s hα hcv hcm hl hs
  subst α CV CM l
  obtain ⟨hR,_,hM,hd,_,_,hw⟩ := hnum 0
  have h₀ : 1 ≤ s.M := le_trans (by norm_num : (1:ℝ) ≤ 10) hM
  refine ⟨hs,hR,s.D_pos,h₀,s.d_pos,hd,hw,(hb 0).1,?_,?_⟩
  · exact fun p => field_odd (fun x y => ((hp 0 p).1 x y).2)
  · exact fun p z hx hy => (Kernel.norm_le_radius _).trans ((hp 0 p).2 z.1 z.2 hx hy)

def V₀ (x : GeneralInputs.Datum s) : Velocity :=
  EarlyTransport.read (S := s.T) (fun p => velocity (x.p p.1) s.M p.2)

def V₁ (x : GeneralInputs.Datum s) : Velocity :=
  EarlyTransport.read (S := s.T) (fun p => EarlyData.rough s.α (x.θ p.1) p.2)

def potential (x : GeneralInputs.Datum s) : Path :=
  EarlyTransport.read (S := s.T) (fun p =>
    projectedReal (x.p p.1) s.M p.2 + ExteriorJets.potential s.α (x.θ p.1) p.2)

theorem V₀_at (x : GeneralInputs.Datum s) (t : s.I) (z : Point) :
    V₀ x t z = velocity (x.p t) s.M z :=
  EarlyTransport.read_at _ t z

theorem V₁_at (x : GeneralInputs.Datum s) (t : s.I) (z : Point) :
    V₁ x t z = EarlyData.rough s.α (x.θ t) z :=
  EarlyTransport.read_at _ t z

theorem potential_at (x : GeneralInputs.Datum s) (t : s.I) :
    potential x t = projectedReal (x.p t) s.M + ExteriorJets.potential s.α (x.θ t) :=
  funext (EarlyTransport.read_at _ t)

theorem V₀_restrict (x : GeneralInputs.Datum s) (ht : τ ≤ s.T) (p : Domain τ) :
    ComparisonGeneral.restrict τ (V₀ x) p =
      velocity (x.p (EarlyStability.incl ht p.1)) s.M p.2 :=
  V₀_at x (EarlyStability.incl ht p.1) p.2

theorem V₁_restrict (x : GeneralInputs.Datum s) (ht : τ ≤ s.T) (p : Domain τ) :
    ComparisonGeneral.restrict τ (V₁ x) p =
      EarlyData.rough s.α (x.θ (EarlyStability.incl ht p.1)) p.2 :=
  V₁_at x (EarlyStability.incl ht p.1) p.2

theorem parameter (ht : τ ≤ s.T) :
    Continuous (fun p : Domain τ => EarlyStability.incl ht p.1) :=
  continuous_fst.subtypeVal.subtype_mk _

namespace Fields

theorem input (h : Fields s) :
    EarlyData.Data s.M s.γ s.c₁ s.L (coarse s) (src s) :=
  ⟨h.valid.alpha,h.valid.upper,h.radius,h.cutoff,h.size,h.scale,h.valid.hV,h.order,h.valid.hg',
    (coarse s).continuous,(src s).continuous,fun z => z.1.rough z.2⟩

theorem analytic (h : Fields s) (x : GeneralInputs.Datum s) (ht : τ ≤ s.T) (m : ℕ) :
    EarlyGraph.BandField m (EarlyGraph.coarse s.α s.l (2^(m+1))
      (ExteriorPotential.exponent s.CM)) (ComparisonGeneral.restrict τ (V₀ x)) := by
  have hK : 0 ≤ factor s :=
    mul_nonneg (rpow_nonneg s.Q_pos.le _) (rpow_nonneg s.D_pos.le _)
  rw [funext (V₀_restrict x ht)]
  constructor
  · exact (EarlyData.smooth_continuous h.radius h.cutoff h.size h.scale h.valid.hV h.order
      (x.p.continuous.comp (parameter ht)) continuous_snd).continuousOn
  · exact fun _ _ _ => h.odd _ _
  · intro t
    rw [EarlyGraph.coarse,mul_assoc]
    exact smooth_bound (h.smooth (x.p (EarlyStability.incl ht t))) hK (m+1)

theorem rough (h : Fields s) (x : GeneralInputs.Datum s) (ht : τ ≤ s.T) (m : ℕ) :
    EarlyGraph.BandField m (EarlyGraph.rough s.α s.l (roughCost s.α m) s.c₁)
      (ComparisonGeneral.restrict τ (V₁ x)) := by
  rw [funext (V₁_restrict x ht)]
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact EarlyData.rough_continuous h.valid.alpha h.valid.upper h.valid.hg' s.R_pos.le
      ((x.θ.continuous.comp (parameter ht)).comp continuous_subtypeVal)
      (fun _ => x.rough _) continuous_subtypeVal.snd (fun p => band p.property)
  · intro t z _
    exact rotated_odd (ExteriorJets.potential_even _ (x.even _)) z
  · intro t
    exact rough_bound h.valid.alpha h.valid.upper h.valid.hg' s.R_pos.le
      (x.rough (EarlyStability.incl ht t)) (m+1)

theorem physical (h : Fields s) (x : GeneralInputs.Datum s) (t : s.I) (z : Point)
    (hy : |z.2| ∈ Icc (1/2:ℝ) (3/2)) :
    V₁ x t z = Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z := by
  rw [V₁_at]
  exact RoughPhysical.rough_eq_closed (x.rough t) h.valid.hg' h.valid.alpha h.valid.upper z hy

theorem approximation (h : Fields s) (x : GeneralInputs.Datum s) :
    (∀ t : s.I, ∀ z : Point, |z.1| ≤ s.R/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      ‖StripProjection.coord (x.p t) [] z - V₀ x t z‖ ≤ exp (-3*s.M)) ∧
    (∀ t : s.I, ∀ z : Point, |z.1| ≤ s.R/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      V₁ x t z = Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z) := by
  constructor
  · intro t z hx hy
    rw [V₀_at]
    exact h.error _ _ (by linarith [h.radius]) (by linarith [hy.2])
  · intro t z _ hy
    exact h.physical x t z ⟨by linarith [hy.1],by linarith [hy.2]⟩

theorem velocity_eq (h : Fields s) (x : GeneralInputs.Datum s) (t : ℝ) (ht : t ∈ s.I)
    (X Y : ℝ) (hy : 3/4 < |Y|) (hy' : |Y| < 5/4) :
    DifferentiableAt ℝ (potential x t) (X,Y) ∧
      (V₀ x + V₁ x) t (X,Y) = MatrixContinuity.rotatedGradient (potential x t) (X,Y) := by
  let r : s.I := ⟨t,ht⟩
  have h₀ := (h.smooth (x.p r)).smooth.differentiable (by simp) (X,Y)
  have h₁ := (RoughPhysical.potential_derivative (x.rough r) h.valid.hg'
    h.valid.alpha h.valid.upper (X,Y)
      ⟨by change 1/2 < |Y|; linarith,by change |Y| < 3/2; linarith⟩).differentiableAt
  rw [show potential x t = _ from potential_at x r]
  refine ⟨h₀.add h₁,?_⟩
  change V₀ x r (X,Y) + V₁ x r (X,Y) = _
  rw [V₀_at,V₁_at]
  change rotated (projectedReal (x.p r) s.M) (X,Y) +
    rotated (ExteriorJets.potential s.α (x.θ r)) (X,Y) = _
  rw [rotated_eq h₀,rotated_eq h₁]
  simp only [MatrixContinuity.rotatedGradient,fderiv_add h₀ h₁,map_add]

theorem convergence (h : Fields s) {u : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s} (hu : Tendsto u atTop (𝓝 x))
    (r : ℝ) :
    TendstoUniformly
      (fun n (p : s.I × EarlyStability.Ball r) =>
        EarlyData.exterior s.M (coarse s) (src s) (u n,p.1) p.2)
      (fun p : s.I × EarlyStability.Ball r =>
        EarlyData.exterior s.M (coarse s) (src s) (x,p.1) p.2) atTop :=
  h.input.uniform hu r

/-- The velocity used throughout the early iteration is also the cutoff
of the true rough velocity, even for points in the rough slab. -/
theorem cut_eq (h : Fields s) (x : GeneralInputs.Datum s) (t : s.I) (z : Point) :
    EarlyData.exterior s.M (coarse s) (src s) (x,t) z =
      EarlyGraph.cutoff z • (V₀ x t z +
        Kernel.convolve (HeatAnalytic.plane s.α) (x.θ t) z) := by
  rw [V₀_at,smul_add,← RoughPhysical.cut_eq (x.rough t) h.valid.hg' h.valid.alpha h.valid.upper]
  rfl

theorem physical_limit (h : Fields s) {u : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s}
    (hu : Tendsto u atTop (𝓝 x)) (r : ℝ) :
    let v := fun (y : GeneralInputs.Datum s) (p : s.I × EarlyStability.Ball r) =>
      EarlyGraph.cutoff p.2 • (V₀ y p.1 p.2 +
        Kernel.convolve (HeatAnalytic.plane s.α) (y.θ p.1) p.2)
    TendstoUniformly (fun n => v (u n)) (v x) atTop := by
  have hh := h.convergence hu r
  simp only [h.cut_eq] at hh
  exact hh

end Fields

/-- Early constants at arbitrary order with exactly the depth exponent
of the ordinary strip. -/
def constants (α CM C lo hi c₀ c₁ A Hs C₆ Dg : ℝ)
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
  loss := ExteriorPotential.exponent CM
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
  rough_nonneg := ComparisonExterior.roughCost_nonneg α m

end Gsqg.GeneralExterior
