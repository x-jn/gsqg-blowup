module

public import Gsqg.FirstCorrection
public import Gsqg.FirstCorrectionFubini
public import Gsqg.FirstSmoothInput
public import Gsqg.FirstStageSolution
public import Gsqg.FirstGraphPotential
public import Gsqg.FirstAdmissible
public import Gsqg.FirstExteriorSystem

@[expose] public section

/-!
# Physical first-strip transport with the periodic and external corrections

The regular part of the self-potential and the external convolution are
both differentiated on the open transition bands. The equation on all
other points follows from the level construction, also at the two
time endpoints. No higher regularity of the graph is required here.
-/

noncomputable section
open Real Set MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.FirstCorrectedTransport

open GevreyBump (ρ)
open LevelGraph (bands)
open LevelVelocity (Gd Kd)
open ExteriorRescaling (CellSource)
open HeatVelocity (kernel)
open FirstTransport (plane first)
open StripSpace (Parameters)
open StripSource (Family firstRegion)
open MatrixContinuity (rotatedGradient)
open FirstVelocityError (Kper Supported)

variable {δ α P γ K T l : ℝ} {B : Weighted.Front} {Z : LevelGraph.Point → ℝ}
  {b : Parameters}

def outside (α P : ℝ) (hd : 0 < δ) (θ : CellSource) (z : Point) :=
  ExteriorPeriodic.stream α P (ExteriorRescaling.rescale hd θ) z.1 z.2

def stream (α P : ℝ) (B : Weighted.Front) (l : ℝ) (Z : LevelGraph.Point → ℝ)
    (hd : 0 < δ) (q : ℝ → CellSource) (t : ℝ) :=
  FirstPhysical.potential B P l (FirstKernel.E ρ α P) (fun x y => Z ((t,x),y)) +
    outside α P hd (q t)

theorem mem_region {Y : ℝ} (hY : 3/4 < |Y|) (hY' : |Y| < 5/4) :
    (Y:ℂ) ∈ ExteriorGaussian.region := by
  simp only [ExteriorGaussian.region,mem_ofPred_eq,Complex.ofReal_re,Complex.ofReal_im,
    Complex.norm_real,Real.norm_eq_abs]
  exact ⟨by linarith,by nlinarith,by linarith⟩

section Core

variable (v : Family b T) (x : b.space)
  (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ)
  (hP : 64 ≤ P) (he : P = 2*π/b.δ)
  (hg : γ ≤ 1/16) (hT : 0 < T)
  (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) K
    (v.firstSource γ))
  {q : ℝ → CellSource}
  (hq : ∀ t : Icc (0:ℝ) T, q t =ᵐ[volume.restrict cell] v.firstSource γ (x,t))
  (A : LevelGraph.Admissible B.ε (Icc 0 T) (Weighted.p B) Z)
  (ho : ∀ t ∈ Icc 0 T, ∀ x, ∀ y ∈ bands B.ε, Z ((t,-x),-y) = -Z ((t,x),y))
  (hper : ∀ t ∈ Icc 0 T, ∀ x, ∀ y ∈ bands B.ε, Z ((t,x+l*(2*π/b.δ)),y) = Z ((t,x),y))

include ha h1 hP he hg hv hq in
theorem exterior (t : Icc (0:ℝ) T) (z : Point) (hlo : 3/4 < |z.2|) (hhi : |z.2| < 5/4) :
    DifferentiableAt ℝ (outside b.α P hd (q t)) z ∧
    rotatedGradient (outside b.α P hd (q t)) z = b.δ⁻¹ • FirstPlateau.external v x γ t (b.δ • z) := by
  have hb : ∀ᵐ y ∂volume.restrict cell, ‖q t y‖ ≤ K := by
    filter_upwards [hq t] with y hy
    rw [hy,Real.norm_eq_abs]
    exact hv.bound _ _
  have hs : ∀ᵐ y ∂volume.restrict cell, q t y ≠ 0 → |y.2| ≤ 2*γ*b.δ := by
    filter_upwards [hq t] with y hy hne
    by_contra hn
    exact hne (hy.trans (hv.outside (x,t) y (fun h => hn h.2)))
  have hvel : TorusKernel.velocity (kernel b.α) (q t) (b.δ • z) =
      FirstPlateau.external v x γ t (b.δ • z) := by
    apply integral_congr_ae
    filter_upwards [hq t] with y hy
    rw [hy]
  have hsize : 16 ≤ 2*π/b.δ := by linarith
  have hm := mem_region hlo hhi
  rw [he,← hvel]
  exact ⟨(ExteriorRotation.stream_derivative ha h1 hd hsize hg hb hs hm).differentiableAt,
    ExteriorRotation.stream_velocity ha h1 hd hsize hg hb hs hm⟩

include ha h1 hP he hg hv hq hT A ho hper in
theorem combined (t : Icc (0:ℝ) T) (z : Point) (hlo : 3/4 < |z.2|) (hhi : |z.2| < 5/4) :
    DifferentiableAt ℝ (stream b.α P B l Z hd q t) z ∧
    Kper b.α b.δ (plane B l Z t) z + b.δ⁻¹ • FirstPlateau.external v x γ t (b.δ • z) =
      Kd ρ b.α (P/8) (plane B l Z t) z + rotatedGradient (stream b.α P B l Z hd q t) z := by
  obtain ⟨hc,hu⟩ := exterior v x ha h1 hd hP he hg hv hq t z hlo hhi
  have hi := uniqueDiffOn_Icc hT
  have hw : Supported (plane B l Z t) := ⟨FirstTransport.plane_zero A hi ho l t t.property,
    (LevelVelocity.slice_smooth (FirstTransport.level_regular A hi l) t.property).continuous⟩
  have hδ : b.δ = 2*π/P := by rw [he]; field_simp
  have hz : |z.2| < 3/2 := by linarith
  have near := FirstCorrectionFubini.near A t.property hz l ha h1 hP
  rw [← hu,show P/8 = FirstVelocityError.d b.δ by rw [he]; rfl]
  exact FirstCorrection.stream ha h1 hP hd hδ hw (FirstTransport.plane_period A hper t.property)
    hz near hc

include ha h1 hP he hg hv hq hT A ho hper

/-- The actual velocity identity in the transition bands, including the
physical amplitude and the reciprocal scaling of space. -/
theorem velocity (t : Icc (0:ℝ) T) (z : Point) (hlo : 3/4 < |z.2|) (hhi : |z.2| < 5/4) :
    b.δ⁻¹ • (b.amplitude x 0 • TorusKernel.velocity (kernel b.α)
      (first B l b.δ Z t) (b.δ • z) + FirstPlateau.external v x γ t (b.δ • z)) =
    Kd ρ b.α (P/8) (plane B l Z t) z + rotatedGradient (stream b.α P B l Z hd q t) z := by
  rw [smul_add,← mul_smul,show b.amplitude x 0 = b.δ^b.α from rfl,
    show b.δ⁻¹ * b.δ^b.α = b.δ^(b.α-1) by rw [Real.rpow_sub_one hd.ne',div_eq_inv_mul]]
  exact (combined v x ha h1 hd hP he hg hT hv hq A ho hper t z hlo hhi).2

theorem differentiable (t : ℝ) (ht : t ∈ Icc 0 T) (X Y : ℝ) (hlo : 3/4 < |Y|)
    (hhi : |Y| < 5/4) : DifferentiableAt ℝ (stream b.α P B l Z hd q t) (X,Y) :=
  (combined v x ha h1 hd hP he hg hT hv hq A ho hper ⟨t,ht⟩ (X,Y) hlo hhi).1

/-- The graph equation driven by the full corrected potential implies the
physical torus transport equation on the closed time interval. -/
theorem transport (hl : 0 < l)
    (hlev : ∀ t ∈ Icc 0 T, ∀ x, ∀ y ∈ bands B.ε, HasDerivWithinAt (fun s => Z ((s,x),y))
      (l * deriv (LevelGraph.bracket (Gd ρ b.α (P/8)) (Weighted.p B)
        (fun _ => l) Z 1 0 (stream b.α P B l Z hd q t) t y) x) (Icc 0 T) t) :
    FirstSmoothInput.Transport v x γ (first B l b.δ Z) := by
  have hδ : b.δ = 2*π/P := by rw [he]; field_simp
  exact FirstSmoothInput.level_transport v x ha h1 hd (FirstCorrection.small hP hδ) hT hl
    (by linarith : 0 < P/8) A ho
    (differentiable v x ha h1 hd hP he hg hT hv hq A ho hper) hlev
    (velocity v x ha h1 hd hP he hg hT hv hq A ho hper)

end Core

open FirstStretch (time full)
open FirstStageSolution (Sheet)
open FirstVerticalBudget (PeriodicGraph)

/-- Package the corrected graph equation, the initial data and the
physical velocity match on the same sheet. -/
theorem sheet {L : ℝ} (v : Family b (time L)) (x : b.space)
    (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ)
    (hP : 64 ≤ P) (he : P = 2*π/b.δ) (hg : γ ≤ 1/16) (hT : 0 < time L)
    (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) K
      (v.firstSource γ))
    {q : ℝ → CellSource}
    (hq : ∀ t : Icc (0:ℝ) (time L), q t =ᵐ[volume.restrict cell] v.firstSource γ (x,t))
    (A : LevelGraph.Admissible B.ε (full L) (Weighted.p B) Z)
    (ho : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands B.ε, Z ((t,-x),-y) = -Z ((t,x),y))
    (hper : PeriodicGraph B L l b.δ Z)
    (hlev : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands B.ε, HasDerivWithinAt (fun s => Z ((s,x),y))
      (l * deriv (LevelGraph.bracket (Gd ρ b.α (P/8)) (Weighted.p B)
        (fun _ => l) Z 1 0 (stream b.α P B l Z hd q t) t y) x) (full L) t)
    (hinit : ContDiff ℝ ∞ (first B l b.δ Z 0)) :
    Sheet v x γ B l Z (stream b.α P B l Z hd q) := by
  subst P
  exact ⟨hper,differentiable v x ha h1 hd hP rfl hg hT hv hq A ho hper,hlev,
    velocity v x ha h1 hd hP rfl hg hT hv hq A ho hper,hinit⟩

section Translation

open FirstAdmissible (actual actual_eq)
open FirstRemainder (Scale)
open ExteriorImages (period)

variable {s : Scale} {u : FirstMass.Family B} {Ξ : Path} {q : ℝ → CellSource}

theorem outside_eq (τ : ExteriorComposition.Scale α s.l s.m) (hd : 0 < δ)
    (hδ : s.l/s.m = δ) (θ : CellSource) :
    FirstExteriorSystem.stream τ θ = outside α (period s.l s.m) hd θ := by
  subst δ
  rfl

/-- The value of the differentiated bracket is unchanged by translating
the negative clock to the physical clock. This includes the full primitive,
not only its nonconstant Fourier modes. -/
theorem translate_bracket (hd : 0 < δ) (t : ℝ)
    (hΞ : Ξ (t-s.T) = outside α P hd (q t)) (y : ℝ) :
    LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p B) (fun _ => s.l)
      (actual s u) 1 0 (stream α P B s.l (actual s u) hd q t) t y =
    LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p B) (fun _ => s.l)
      (FirstGraphEquation.Z s u) 1 0
      (FirstGraphPotential.stream s u P (FirstKernel.E ρ α P) Ξ (t-s.T)) (t-s.T) y := by
  funext x
  simp only [LevelGraph.bracket,LevelGraph.graphOp,actual_eq,stream,FirstGraphPotential.stream,hΞ]
  rfl

/-- Transport the equation in FirstSlice.equation from [-T,0] to [0,T].
Composition with a translation works with one-sided derivatives at both ends. -/
theorem translate (hd : 0 < δ)
    (hΞ : ∀ t ∈ Icc 0 s.T, Ξ (t-s.T) = outside α P hd (q t))
    (heq : ∀ t ∈ s.I, ∀ x, ∀ y ∈ bands B.ε,
      HasDerivWithinAt (fun r => FirstGraphEquation.Z s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p B) (fun _ => s.l)
          (FirstGraphEquation.Z s u) 1 0
          (FirstGraphPotential.stream s u P (FirstKernel.E ρ α P) Ξ t) t y) x) s.I t) :
    ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ bands B.ε,
      HasDerivWithinAt (fun r => actual s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p B) (fun _ => s.l)
          (actual s u) 1 0 (stream α P B s.l (actual s u) hd q t) t y) x) (Icc 0 s.T) t := by
  intro t ht x y hy
  rw [translate_bracket hd t (hΞ t ht) y]
  have h := (heq _ (FirstAdmissible.shift ht) x y hy).scomp t (h := fun r : ℝ => r-s.T)
    (s := Icc 0 s.T) ((hasDerivAt_id' t).sub_const s.T).hasDerivWithinAt
    (fun _ hr => FirstAdmissible.shift hr)
  simpa only [Function.comp_def,one_smul,actual_eq] using h

/-- A cell-source path on the wave clock represented on the physical
clock. Its continuation by zero is never used in the equation. -/
def restored (s : Scale) (η : C(s.I,CellSource)) (t : ℝ) : CellSource :=
  if h : t-s.T ∈ s.I then η ⟨t-s.T,h⟩ else 0

theorem restored_eq (s : Scale) (η : C(s.I,CellSource)) {t : ℝ} (ht : t ∈ Icc 0 s.T) :
    restored s η t = η ⟨t-s.T,FirstAdmissible.shift ht⟩ :=
  dite_eq_left (FirstAdmissible.shift ht)

/-- Direct interface from the negative-time lattice equation to the
physical sheet. The cell source is only used up to a.e. equality. -/
theorem sheet_of_grid (v : Family b (time s.L)) (x : b.space)
    (τ : ExteriorComposition.Scale b.α s.l s.m) (hd : 0 < b.δ)
    (hδ : s.l/s.m = b.δ) (hP : 64 ≤ period s.l s.m) (hg : γ ≤ 1/16)
    (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) K
      (v.firstSource γ))
    {η : C(s.I,CellSource)}
    (hη : ∀ t : Icc (0:ℝ) s.T,
      η ⟨t-s.T,FirstAdmissible.shift t.property⟩ =ᵐ[volume.restrict cell] v.firstSource γ (x,t))
    (hΞ : ∀ t : s.I, Ξ t = FirstExteriorSystem.stream τ (η t))
    (A : LevelGraph.Admissible B.ε (Icc 0 s.T) (Weighted.p B) (actual s u))
    (ho : ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ bands B.ε,
      actual s u ((t,-x),-y) = -actual s u ((t,x),y))
    (hper : ∀ t ∈ Icc 0 s.T, ∀ x, ∀ y ∈ bands B.ε,
      actual s u ((t,x+s.l*(2*π/(s.l/s.m))),y) = actual s u ((t,x),y))
    (heq : ∀ t ∈ s.I, ∀ x, ∀ y ∈ bands B.ε,
      HasDerivWithinAt (fun r => FirstGraphEquation.Z s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (Gd ρ b.α (period s.l s.m/8)) (Weighted.p B)
          (fun _ => s.l) (FirstGraphEquation.Z s u) 1 0
          (FirstGraphPotential.stream s u (period s.l s.m)
            (FirstKernel.E ρ b.α (period s.l s.m)) Ξ t) t y) x) s.I t)
    (hinit : ContDiff ℝ ∞ (first B s.l b.δ (actual s u) 0)) :
    Sheet v x γ B s.l (actual s u)
      (stream b.α (period s.l s.m) B s.l (actual s u) hd (restored s η)) := by
  have he : period s.l s.m = 2*π/b.δ := by rw [period,hδ]
  rw [hδ] at hper
  refine sheet v x τ.positive τ.subcritical hd hP he hg s.time hv ?_ A ho hper
    (translate hd ?_ heq) hinit
  · intro t
    rw [restored_eq s η t.property]
    exact hη t
  · intro t ht
    rw [restored_eq s η ht]
    exact (hΞ ⟨t-s.T,FirstAdmissible.shift ht⟩).trans (outside_eq τ hd hδ _)

end Translation

end Gsqg.FirstCorrectedTransport
