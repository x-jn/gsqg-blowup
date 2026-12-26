module

public import Gsqg.LevelVelocity
public import Gsqg.Plane.Local.Basic

/-!
# Transport of a horizontally periodic wave on the plane

We take the limit of the differentiated graph bracket on each band. This
avoids assigning any value to the potential of the infinite strip itself.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology NNReal

namespace Gsqg.Plane.Seed.WaveFlow

open LevelGraph (Admissible Component bands shape cylinder W bracket potential)
open LevelVelocity (Gd Kd slice)
open GevreyBump (ρ)

variable {I : Set ℝ} {p : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
  {e t x X Y y a b α d f : ℝ}

/-- The graph and the stream need agree only on the two closed bands.
A measurable representative is used for Fubini's theorem. -/
theorem restricted_bracket (A : Admissible e I p Z)
    (hclosed : IsClosed I) (ht : t ∈ I) (hy : y ∈ bands e) (hf : f ≠ 0)
    {G : Gsqg.Point → ℝ} (hG : Integrable G) :
    bracket G p (fun _ => f) Z 1 0 0 t y = fun r =>
      potential G (W p (fun _ => f) Z) t (r/f, y + Z ((t,r),y)) -
        0 / 2 * (y + Z ((t,r),y))^2 := by
  classical
  let S := shape I (bands e)
  have hs : IsClosed S :=
    (hclosed.prod isClosed_univ).prod (isClosed_Icc.union isClosed_Icc)
  let Z' := S.piecewise Z (fun _ => 0)
  have hm : Measurable Z' :=
    A.smooth.continuousOn.measurable_piecewise continuousOn_const hs.measurableSet
  have he : EqOn Z' Z S := fun _ hz => piecewise_eq_of_mem _ _ _ hz
  have hz (v) (hv : v ∉ bands e) := A.support_bands hv
  have he' := LevelGraph.W_congr (lam := fun _ => f) he hz
  have hw : potential G (W p (fun _ => f) Z') t = potential G (W p (fun _ => f) Z) t := by
    funext z
    exact integral_congr_ae (Eventually.of_forall fun q => congrArg (G q * ·)
      (he' (show ((t,z.1-q.1),z.2-q.2) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)))
  rw [← LevelGraph.bracket_congr he hz ht hy,
    LevelGraph.bracket_eq (lam := fun _ => f) hG A.integrable A.zero hm hf]
  funext r
  simp only [LevelGraph.stream,hw,one_mul,Pi.zero_apply,add_zero,
    show Z' ((t,r),y) = Z ((t,r),y) from he ⟨⟨ht,trivial⟩,hy⟩]

/-- Differentiate in the physical horizontal coordinate, retaining the
factor of frequency in front of the slope. -/
theorem bracket_velocity (ha : 0 < α) (hu : α < 1) (hf : f ≠ 0)
    (A : Admissible e I p Z) (hclosed : IsClosed I)
    (hw : ContDiffOn ℝ 1 (W p (fun _ => f) Z) (cylinder I))
    (ht : t ∈ I) (hy : y ∈ bands e)
    {J : Set ℝ} (hyJ : y ∈ J) (hZ : ContDiffOn ℝ 1 Z (shape I J))
    (he : Y = y + Z ((t,f*X),y)) (hd : 0 < d) :
    let F := fderivWithin ℝ Z (shape I J) ((t,f*X),y)
    let u := Kd ρ α d (slice (W p (fun _ => f) Z) t) (X,Y)
    f * deriv (bracket (Gd ρ α d) p (fun _ => f) Z 1 0 0 t y) (f*X) =
      u.2 - f * F ((0,1),0) * u.1 := by
  let G := Gd ρ α d
  let w := W p (fun _ => f) Z
  have hg := LevelVelocity.Gd_integrable GevreyBump.cutoff ha hu hd
  have hc : HasCompactSupport G := LevelVelocity.compact GevreyBump.cutoff.support hd
  have hp : DifferentiableAt ℝ (potential G w t) (X,Y) :=
    (LevelGraph.potential_derivative hg hc hw ht (X,Y)
      (LevelVelocity.smul_right hg hc (LevelVelocity.slice_smooth hw ht).continuous
        (X,Y))).differentiableAt
  have hz := (hZ.differentiableOn one_ne_zero ((t,f*X),y) ⟨⟨ht,trivial⟩,hyJ⟩).hasFDerivWithinAt
  dsimp only
  rw [restricted_bracket A hclosed ht hy hf hg,
    LevelGraph.along_graph hp.hasFDerivAt hf rfl he ht hyJ hz,
    ← LevelVelocity.Kd_gradient GevreyBump.cutoff ha hu hd hw ht]
  let D := fderiv ℝ (potential G w t) (X,Y)
  let F := fderivWithin ℝ Z (shape I J) ((t,f*X),y)
  change D (1,0) + f * F ((0,1),0) * (D (0,1) - 0*Y) =
    D (1,0) - f * F ((0,1),0) * (-D (0,1))
  ring

/-- The differential of an individual layer annihilates the limiting
material direction. The velocity still uses the full signed density. -/
theorem band_limit {p₀ : ℝ → ℝ} {v : Gsqg.Point}
    (ha : 0 < α) (hu : α < 1) (hf : f ≠ 0)
    (A : Admissible e I p Z) (B : Component I Z p₀ a b) (hb : Icc a b ⊆ bands e)
    (hi : UniqueDiffOn ℝ I) (hclosed : IsClosed I)
    (hw : ContDiffOn ℝ 1 (W p (fun _ => f) Z) (cylinder I))
    (ht : t ∈ I)
    (heq : ∀ x, ∀ y ∈ bands e,
      ∃ r : ℝ, HasDerivWithinAt (fun s => Z ((s,x),y)) r I t ∧
      Tendsto (fun d => f * deriv (bracket (Gd ρ α d) p
        (fun _ => f) Z 1 0 0 t y) x) atTop (𝓝 r))
    (hv : Tendsto (fun d => Kd ρ α d (slice (W p (fun _ => f) Z) t) (X,Y))
      atTop (𝓝 v)) :
    fderivWithin ℝ (W p₀ (fun _ => f) Z) (cylinder I) ((t,X),Y) ((1,v.1),v.2) = 0 := by
  let P := LevelGraph.physicalBand (lam := fun _ => f) hi B.width
    contDiffOn_const B.smooth (by norm_num : (1/32 : ℝ≥0) < 1) B.vertical
  have hmem : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  change fderivWithin ℝ (LevelGraph.levels P.H p₀) (cylinder I) ((t,X),Y) _ = 0
  rw [(P.levels_deriv hmem B.int B.cont B.supp).fderivWithin
    (LevelGraph.unique_cylinder hi _ hmem)]
  apply P.tangent hmem B.supp
  intro y hy hY
  have hy' : y ∈ Icc a b := interior_subset hy
  change Y - Z ((t,f*X),y) = y at hY
  obtain ⟨r,hr,hr'⟩ := heq (f*X) y (hb hy')
  let F := fderivWithin ℝ Z (shape I (Icc a b)) ((t,f*X),y)
  have hlim : r = v.2 - f * F ((0,1),0) * v.1 := by
    apply tendsto_nhds_unique hr'
    refine (hv.snd_nhds.sub (hv.fst_nhds.const_mul (f * F ((0,1),0)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    exact (bracket_velocity ha hu hf A hclosed hw ht (hb hy') hy'
      B.smooth (sub_eq_iff_eq_add.mp hY) hd).symm
  change fderivWithin ℝ (LevelGraph.H (fun _ => f) Z) (cylinder I ×ˢ Icc a b)
    (((t,X),Y),y) (((1,v.1),v.2),0) = 0
  rw [LevelGraph.H_derivative hi (uniqueDiffOn_Icc B.width) B.smooth _
    ⟨hmem,hy'⟩ (hasDerivWithinAt_const t I f)]
  simp only [LevelGraph.scaled,zero_mul,mul_zero,add_zero,LevelGraph.split_graph,
    LevelGraph.graph_time hi ht hy' B.smooth hr]
  change v.2 - (r + f * v.1 * F ((0,1),0)) = 0
  rw [hlim]
  ring


/-- The exact scalar transport identity in the infinite horizontal
strip, including one-sided time derivatives. -/
theorem transport_limit {v : Gsqg.Point}
    (ha : 0 < α) (hu : α < 1) (hf : f ≠ 0)
    (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I) (hclosed : IsClosed I)
    (hw : ContDiffOn ℝ 1 (W p (fun _ => f) Z) (cylinder I))
    (ht : t ∈ I)
    (heq : ∀ x, ∀ y ∈ bands e,
      ∃ r : ℝ, HasDerivWithinAt (fun s => Z ((s,x),y)) r I t ∧
      Tendsto (fun d => f * deriv (bracket (Gd ρ α d) p
        (fun _ => f) Z 1 0 0 t y) x) atTop (𝓝 r))
    (hv : Tendsto (fun d => Kd ρ α d (slice (W p (fun _ => f) Z) t) (X,Y))
      atTop (𝓝 v)) :
    LevelVelocity.transport I (W p (fun _ => f) Z) 0 0 v t X Y = 0 := by
  have hmem : ((t,X),Y) ∈ cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  have hpos := A.pos_component hi
  have hneg := A.neg_component hi
  have hl : ContDiffOn ℝ 1 (fun _ : ℝ => f) I := contDiffOn_const
  have hd := (((hpos.smooth_W hi hl).differentiableOn one_ne_zero _ hmem).hasFDerivWithinAt.add
    ((hneg.smooth_W hi hl).differentiableOn one_ne_zero _ hmem).hasFDerivWithinAt).fderivWithin
    (LevelGraph.unique_cylinder hi _ hmem)
  rw [LevelVelocity.transport_differential hw hi ht, mul_zero, zero_mul, zero_mul, zero_add,
    zero_add, fderivWithin_congr' (A.W_split (fun _ => f)) hmem,hd]
  exact (congrArg₂ (· + ·)
    (band_limit ha hu hf A hpos subset_union_left hi hclosed hw ht heq hv)
    (band_limit ha hu hf A hneg subset_union_right hi hclosed hw ht heq hv)).trans (add_zero _)


/-- Testing the scalar equation against any differentiable path costs
only the two first spatial derivatives of the reference scalar. -/
theorem along {w : LevelGraph.Point → ℝ} {h : ℝ → Gsqg.Point} {u v : Gsqg.Point}
    {B A : ℝ} (hw : ContDiffOn ℝ 1 w (cylinder I)) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (hh : HasDerivWithinAt h u I t)
    (heq : LevelVelocity.transport I w 0 0 v t (h t).1 (h t).2 = 0)
    (hx : |deriv (fun x => slice w t (x,(h t).2)) (h t).1| ≤ B)
    (hy : |deriv (fun y => slice w t ((h t).1,y)) (h t).2| ≤ B)
    (hB : 2*B ≤ A) :
    ∃ r : ℝ, HasDerivWithinAt (fun s => slice w s (h s)) r I t ∧ |r| ≤ A * ‖u-v‖ := by
  let X := (h t).1
  let Y := (h t).2
  let a := deriv (fun x => w ((t,x),Y)) X
  let b := deriv (fun y => w ((t,X),y)) Y
  refine ⟨LevelVelocity.transport I w 0 0 u t X Y,?_,?_⟩
  · rw [LevelVelocity.transport_differential hw hi ht,mul_zero,zero_mul,zero_mul,
      zero_add,zero_add]
    have hf : HasDerivWithinAt (fun s => (h s).1) u.1 I t :=
      by simpa using hh.hasFDerivWithinAt.fst.hasDerivWithinAt
    have hs : HasDerivWithinAt (fun s => (h s).2) u.2 I t :=
      by simpa using hh.hasFDerivWithinAt.snd.hasDerivWithinAt
    exact (hw.differentiableOn one_ne_zero ((t,X),Y)
      ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
        (t := cylinder I) t (((hasDerivAt_id' t).hasDerivWithinAt.prodMk hf).prodMk hs)
        (fun _ h' => ⟨⟨h',trivial⟩,trivial⟩)
  · have he : LevelVelocity.transport I w 0 0 u t X Y = (u.1-v.1)*a + (u.2-v.2)*b := by
      change LevelVelocity.transport I w 0 0 v t X Y = 0 at heq
      unfold LevelVelocity.transport at heq ⊢
      dsimp only [a,b]
      linarith only [heq]
    have h₁ : |u.1-v.1| ≤ ‖u-v‖ := norm_fst_le (u-v)
    have h₂ : |u.2-v.2| ≤ ‖u-v‖ := norm_snd_le (u-v)
    rw [he]
    calc
      _ ≤ |(u.1-v.1)*a| + |(u.2-v.2)*b| := abs_add_le _ _
      _ ≤ ‖u-v‖*B + ‖u-v‖*B := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h₁ hx (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h₂ hy (abs_nonneg _) (norm_nonneg _))
      _ = (2*B)*‖u-v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)


end Gsqg.Plane.Seed.WaveFlow
