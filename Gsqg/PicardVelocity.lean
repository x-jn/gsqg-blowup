module

public import Gsqg.SobolevEmbedding
public import Gsqg.UniformDecay
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Passing the velocity and transport term through the Picard limit

The convergence in ou:local(i) is uniform over the closed time slab,
including its endpoints. Only spatial regularity of the limit is used.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Real
namespace Gsqg.PicardVelocity
open SobolevEmbedding UniformDecay Synthesis

/-- Uniform convergence of every spatial jet on the whole slab. -/
def Jets (S : ℝ) (u : ℕ → Path) (w : Path) : Prop :=
  ∀ m, TendstoUniformlyOn (fun i => jet m (u i)) (jet m w) atTop (Icc 0 S ×ˢ univ)

def advect (f a b : Path) : Path := fun t x => fderiv ℝ (f t) x (a t x, b t x)

abbrev Samples := ℕ × ℝ × Point

def slabFilter (S : ℝ) : Filter Samples := atTop ×ˢ 𝓟 (Icc 0 S ×ˢ univ)

def size (u : ℕ → Path) (m : ℕ) (p : Samples) : ℝ :=
  ‖iteratedFDeriv ℝ m (u p.1 p.2.1) p.2.2‖

def Vanishing (S : ℝ) (u : ℕ → Path) : Prop :=
  ∀ m, Tendsto (size u m) (slabFilter S) (𝓝 0)

def Bounded (S : ℝ) (u : ℕ → Path) : Prop :=
  ∀ m, IsBoundedUnder (· ≤ ·) (slabFilter S) (norm ∘ size u m)

def Slices (S : ℝ) (u : ℕ → Path) : Prop :=
  ∀ i t, t ∈ Icc 0 S → SmoothPeriodic (u i t)

variable {S : ℝ} {u a b : ℕ → Path} {w v z : Path}

theorem slab_time (S : ℝ) : ∀ᶠ p in slabFilter S, p.2.1 ∈ Icc 0 S := by
  rw [slabFilter, eventually_prod_principal_iff]
  exact Eventually.of_forall fun _ _ h => h.1

theorem slices_of_regular (hu : ∀ i, Regular S (u i)) : Slices S u :=
  fun i _ ht => (hu i).slice ht

theorem jets_iff (hu : Slices S u) (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) :
    Jets S u w ↔ Vanishing S (fun i => u i - w) := by
  unfold Jets Vanishing
  apply forall_congr'
  intro m
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [slabFilter, eventually_prod_principal_iff]
  apply eventually_congr
  exact Eventually.of_forall fun i => forall_congr' fun p => forall_congr' fun hp => by
    rw [dist_comm, dist_eq_norm, Real.dist_eq, sub_zero, size, abs_norm, Pi.sub_apply,
      iteratedFDeriv_sub_apply (((hu i p.1 hp.1).1.of_le (by simp)).contDiffAt)
        (((hw p.1 hp.1).1.of_le (by simp)).contDiffAt)]
    rfl

theorem Vanishing.spatial (h : Vanishing S u) (hu : Slices S u) (e : Point) :
    Vanishing S (fun i => spatial e (u i)) := by
  intro m
  have hlim := (h (m+1)).const_mul ‖e‖
  rw [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [slab_time S] with p hp
  have hd := norm_iteratedFDeriv_clm_apply_const (x := p.2.2) (c := e)
    (((hu p.1 p.2.1 hp).1.fderiv_right (m := ∞) (by simp)).contDiffAt)
    (by simp : (m : WithTop ℕ∞) ≤ ∞)
  rw [norm_iteratedFDeriv_fderiv] at hd
  exact hd

theorem Jets.spatial (h : Jets S u w) (hu : ∀ i, Regular S (u i))
    (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) (e : Point) :
    Jets S (fun i => UniformDecay.spatial e (u i)) (UniformDecay.spatial e w) := by
  apply (jets_iff (w := UniformDecay.spatial e w) (slices_of_regular fun i =>
    (hu i).spatial_reg e) (fun t ht => Decay.smooth_periodic_deriv (hw t ht) e)).mpr
  have hz := ((jets_iff (slices_of_regular hu) hw).mp h).spatial
    (fun i t ht => smooth_sub ((hu i).slice ht) (hw t ht)) e
  intro m
  apply (hz m).congr'
  filter_upwards [slab_time S] with p hp
  have he : UniformDecay.spatial e (u p.1 - w) p.2.1 =
      (UniformDecay.spatial e (u p.1) - UniformDecay.spatial e w) p.2.1 := by
    funext x
    simp only [UniformDecay.spatial, Pi.sub_apply, fderiv_sub
      (((hu p.1).slice hp).1.differentiable (by simp) x)
      ((hw p.2.1 hp).1.differentiable (by simp) x)]
    rfl
  rw [size, size, he]

theorem regular_bounded (hw : Regular S w) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, ∀ x, ‖iteratedFDeriv ℝ m (w t) x‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := hw.bound m
  refine ⟨∑' k, B k, fun t ht x => ?_⟩
  have h := Shear.realSeries_bound (moments (hw.slice ht)) m x
  rw [inversion (hw.slice ht)] at h
  exact h.trans ((moments (hw.slice ht) m).tsum_le_tsum (fun k => hb k t ht) hB)

theorem Jets.bounded_limit (h : Jets S u w) (hu : ∀ i, Regular S (u i)) (m : ℕ) :
    ∃ C : ℝ, ∀ p ∈ Icc 0 S ×ˢ univ, ‖jet m w p‖ ≤ C := by
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (h m) 1 one_pos).exists
  obtain ⟨C,hC⟩ := regular_bounded (hu i) m
  exact ⟨1+C, fun p hp => (norm_le_norm_sub_add _ (jet m (u i) p)).trans
    (add_le_add (by rw [← dist_eq_norm]; exact (hi p hp).le) (hC _ hp.1 _))⟩

theorem Jets.bounded (h : Jets S u w) (hu : ∀ i, Regular S (u i)) :
    Bounded S u ∧ Bounded S (fun _ => w) := by
  constructor
  · intro m
    obtain ⟨C,hC⟩ := h.bounded_limit hu m
    refine ⟨1+C, ?_⟩
    rw [eventually_map, slabFilter, eventually_prod_principal_iff]
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h m) 1 one_pos] with i hi
    intro p hp
    simp only [Function.comp_apply, size, norm_norm]
    exact (norm_le_norm_sub_add _ (jet m w p)).trans
      (add_le_add (by rw [← dist_eq_norm, dist_comm]; exact (hi p hp).le) (hC p hp))
  · intro m
    obtain ⟨C,hC⟩ := h.bounded_limit hu m
    refine ⟨C, ?_⟩
    rw [eventually_map, slabFilter, eventually_prod_principal_iff]
    exact Eventually.of_forall fun i p hp => by
      simp only [Function.comp_apply, size, norm_norm]
      exact hC p hp

theorem Vanishing.add (h : Vanishing S u) (ha : Vanishing S a) (hu : Slices S u)
    (ha' : Slices S a) : Vanishing S (u + a) := by
  intro m
  have ht := (h m).add (ha m)
  rw [add_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [slab_time S] with p hp
  rw [size, Pi.add_apply, Pi.add_apply, iteratedFDeriv_add_apply
    (((hu p.1 p.2.1 hp).1.of_le (by simp)).contDiffAt)
    (((ha' p.1 p.2.1 hp).1.of_le (by simp)).contDiffAt)]
  exact norm_add_le _ _

theorem Vanishing.mul_bounded (h : Vanishing S u) (ha : Bounded S a)
    (hu : Slices S u) (ha' : Slices S a) : Vanishing S (u * a) := by
  intro m
  have ht (j : ℕ) : Tendsto
      (fun p => (m.choose j : ℝ) * size u j p * size a (m-j) p) (slabFilter S) (𝓝 0) := by
    have hj := (h j).const_mul (m.choose j : ℝ)
    rw [mul_zero] at hj
    exact hj.zero_mul_isBoundedUnder_le (ha (m-j))
  have hs := tendsto_finsetSum (Finset.range (m+1)) (fun j _ => ht j)
  simp only [Finset.sum_const_zero] at hs
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hs
  filter_upwards [slab_time S] with p hp
  exact norm_iteratedFDeriv_mul_le (hu p.1 p.2.1 hp).1 (ha' p.1 p.2.1 hp).1 p.2.2
    (by simp : (m : WithTop ℕ∞) ≤ ∞)

theorem Slices.mul (hu : Slices S u) (ha : Slices S a) : Slices S (u * a) := by
  intro i t ht
  refine ⟨(hu i t ht).1.mul (ha i t ht).1, fun x k => ?_⟩
  simp only [Pi.mul_apply, (hu i t ht).2 x k, (ha i t ht).2 x k]

theorem Jets.mul (h : Jets S u w) (ha : Jets S a v)
    (hu : ∀ i, Regular S (u i)) (ha' : ∀ i, Regular S (a i))
    (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t))
    (hv : ∀ t ∈ Icc 0 S, SmoothPeriodic (v t)) : Jets S (u * a) (w * v) := by
  have hU := slices_of_regular hu
  have hA := slices_of_regular ha'
  have hW : Slices S (fun _ => w) := fun _ => hw
  have hV : Slices S (fun _ => v) := fun _ => hv
  apply (jets_iff (w := w * v) (hU.mul hA) (fun t ht => hW.mul hV 0 t ht)).mpr
  have h1 : Slices S (fun i => u i - w) :=
    fun i t ht => smooth_sub (hU i t ht) (hw t ht)
  have h2 : Slices S (fun i => a i - v) :=
    fun i t ht => smooth_sub (hA i t ht) (hv t ht)
  have hu' := ((jets_iff hU hw).mp h).mul_bounded (ha.bounded ha').1 h1 hA
  have hv' := ((jets_iff hA hv).mp ha).mul_bounded (h.bounded hu).2 h2 hW
  have he : (fun i => (u * a) i - w * v) =
      (fun i => u i - w) * a + (fun i => a i - v) * fun _ => w := by
    funext i
    simp only [Pi.mul_apply, Pi.add_apply]
    ring
  rw [he]
  exact hu'.add hv' (h1.mul hA) (h2.mul hW)

theorem Slices.sum (hu : Slices S u) (ha : Slices S a) : Slices S (u + a) := by
  intro i t ht
  refine ⟨(hu i t ht).1.add (ha i t ht).1, fun x k => ?_⟩
  simp only [Pi.add_apply, (hu i t ht).2 x k, (ha i t ht).2 x k]

theorem jets_sum (h : Jets S u w) (ha : Jets S a v)
    (hU : Slices S u) (hA : Slices S a)
    (hW : Slices S (fun _ => w)) (hV : Slices S (fun _ => v)) :
    Jets S (u + a) (w + v) := by
  apply (jets_iff (w := w + v) (hU.sum hA) (hW.sum hV 0)).mpr
  have he : (fun i => (u + a) i - (w + v)) =
      (fun i => u i - w) + (fun i => a i - v) := by
    funext i
    simp only [Pi.add_apply]
    abel
  rw [he]
  exact ((jets_iff hU (hW 0)).mp h).add ((jets_iff hA (hV 0)).mp ha)
    (fun i t ht => smooth_sub (hU i t ht) (hW 0 t ht))
    (fun i t ht => smooth_sub (hA i t ht) (hV 0 t ht))

theorem advect_eq (f a b : Path) :
    advect f a b = a * spatial (1,0) f + b * spatial (0,1) f := by
  funext t x
  have he : a t x • ((1,0) : Point) + b t x • ((0,1) : Point) = (a t x,b t x) := by
    ext <;> simp
  simp only [advect, spatial, Pi.mul_apply, Pi.add_apply]
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, he]

/-- Passing the advective term through a uniform spatial-jet limit. -/
theorem Jets.advect (h : Jets S u w) (ha : Jets S a v) (hb : Jets S b z)
    (hu : ∀ i, Regular S (u i)) (hu₁ : ∀ i, Regular S (a i)) (hu₂ : ∀ i, Regular S (b i))
    (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) (hv : ∀ t ∈ Icc 0 S, SmoothPeriodic (v t))
    (hz : ∀ t ∈ Icc 0 S, SmoothPeriodic (z t)) :
    Jets S (fun i => PicardVelocity.advect (u i) (a i) (b i)) (PicardVelocity.advect w v z) := by
  have hu' (e : Point) (i : ℕ) := (hu i).spatial_reg e
  have hw' (e : Point) (t : ℝ) (ht : t ∈ Icc 0 S) :
      SmoothPeriodic (UniformDecay.spatial e w t) := Decay.smooth_periodic_deriv (hw t ht) e
  have h₁ := ha.mul (h.spatial hu hw (1,0)) hu₁ (hu' _) hv (hw' _)
  have h₂ := hb.mul (h.spatial hu hw (0,1)) hu₂ (hu' _) hz (hw' _)
  have hv₁ : Slices S (fun _ => v) := fun _ => hv
  have hz₁ : Slices S (fun _ => z) := fun _ => hz
  simp_rw [advect_eq]
  exact jets_sum h₁ h₂
    ((slices_of_regular hu₁).mul (slices_of_regular (hu' _)))
    ((slices_of_regular hu₂).mul (slices_of_regular (hu' _)))
    (hv₁.mul (fun _ => hw' _)) (hz₁.mul (fun _ => hw' _))

/-- The normalized L¹ seminorm also vanishes, uniformly in time. -/
theorem Vanishing.integral (h : Vanishing S u) (hu : Slices S u) :
    Tendsto (fun p : Samples => Decay.envelope 0 (u p.1 p.2.1)) (slabFilter S) (𝓝 0) := by
  let C := ((2*π)^2)⁻¹ * volume.real cell
  have hC : 0 ≤ C := by unfold C; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (C+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ' : (C+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  have ht := Metric.tendsto_nhds.mp (h 0) δ hδ
  rw [slabFilter, eventually_prod_principal_iff] at ht ⊢
  filter_upwards [ht] with i hi
  intro p hp
  have h0 : 0 ≤ Decay.envelope 0 (u i p.1) := (norm_nonneg _).trans
    (Decay.norm_fourier_le _ 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0, Decay.envelope]
  have hbound (x : Point) (_ : x ∈ cell) : ‖u i p.1 x‖ ≤ δ := by
    simpa [Real.dist_eq, size, norm_iteratedFDeriv_zero] using (hi (p.1,x) ⟨hp.1,trivial⟩).le
  have hl := setIntegral_mono_on (μ := volume)
    ((hu i p.1 hp.1).1.continuous.norm.continuousOn.integrableOn_compact
      (show IsCompact cell from isCompact_Icc))
    (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc hbound
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((2*π)^2)⁻¹)).trans_lt ?_
  rw [setIntegral_const, smul_eq_mul, ← mul_assoc]
  change C * δ < ε
  linarith

theorem Vanishing.envelope (h : Vanishing S u) (hu : Slices S u) (m : ℕ) :
    Tendsto (fun p : Samples => Decay.envelope m (u p.1 p.2.1)) (slabFilter S) (𝓝 0) := by
  induction m generalizing u with
  | zero => exact h.integral hu
  | succ m ih =>
    have hs (e : Point) : Slices S (fun i => UniformDecay.spatial e (u i)) :=
      fun i t ht => Decay.smooth_periodic_deriv (hu i t ht) e
    have ht := ((ih h hu).add (ih (h.spatial hu (1,0)) (hs _))).add
      (ih (h.spatial hu (0,1)) (hs _))
    rw [add_zero, add_zero] at ht
    exact ht

theorem Vanishing.component {α : ℝ} (h : Vanishing S u) (hu : Slices S u)
    (d : Mode → ℝ) (hd : ∀ k, |d k * symbol α k| ≤ 1) :
    Vanishing S (fun i t => realSeries (coeff α (u i t) d)) := by
  intro m
  have ht := (h.envelope hu (m+4)).mul_const (∑' k, 1 / Decay.weight k ^ 4)
  rw [zero_mul] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [slab_time S] with p hp
  have hf := hu p.1 p.2.1 hp
  have hm (n : ℕ) : Summable (fun k => Decay.weight k ^ n *
      ‖coeff α (u p.1 p.2.1) d k‖) :=
    (moments hf n).of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg (Decay.weight_pos k).le _) (norm_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left (Shear.coeff_bound d hd _ k)
        (pow_nonneg (Decay.weight_pos k).le _))
  refine (Shear.realSeries_bound hm m p.2.2).trans ?_
  rw [← tsum_mul_left]
  refine (hm m).tsum_le_tsum ?_ (Decay.summable_plane.mul_left _)
  intro k
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
  calc
    _ = Decay.weight k ^ (m+4) * ‖coeff α (u p.1 p.2.1) d k‖ := by rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Shear.coeff_bound d hd _ k)
      (pow_nonneg (Decay.weight_pos k).le _)).trans (Decay.rapid hf _ k)

theorem velocity_sub {α : ℝ} (hα : α ≤ 2) {f g : Field}
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    velocity α (f - g) = velocity α f - velocity α g :=
  FourierUnique.velocity_unique
    (velocity_smooth hα (smooth_sub hf hg)).continuous
    ((velocity_smooth hα hf).continuous.sub (velocity_smooth hα hg).continuous)
    (velocity_periodic _ _) (fun x k => by
      simp only [Pi.sub_apply, velocity_periodic α f x k, velocity_periodic α g x k])
    (velocity_law hα (smooth_sub hf hg))
    (Parseval.velocityLaw_sub hf.1.continuous hg.1.continuous
      (velocity_smooth hα hf).continuous (velocity_smooth hα hg).continuous
      (velocity_law hα hf) (velocity_law hα hg))

/-- Passing the nonlocal operator through a limit on the slab. Convergence
is obtained directly from the spatial jets of the input, so this applies
again to each time derivative without extra time regularity of the limit. -/
theorem Jets.velocity {α : ℝ} (h : Jets S u w) (hα : α ≤ 1)
    (hu : ∀ i, Regular S (u i)) (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) :
    Jets S (fun i t x => (Synthesis.velocity α (u i t) x).1)
      (fun t x => (Synthesis.velocity α (w t) x).1) ∧
    Jets S (fun i t x => (Synthesis.velocity α (u i t) x).2)
      (fun t x => (Synthesis.velocity α (w t) x).2) := by
  have hα' : α ≤ 2 := by linarith
  have hs : Slices S (fun i => u i - w) :=
    fun i t ht => smooth_sub ((hu i).slice ht) (hw t ht)
  have hz := (jets_iff (slices_of_regular hu) hw).mp h
  have he (p : Samples) (hp : p.2.1 ∈ Icc 0 S) :
      Synthesis.velocity α ((u p.1 - w) p.2.1) =
        Synthesis.velocity α (u p.1 p.2.1) - Synthesis.velocity α (w p.2.1) :=
    velocity_sub hα' ((hu p.1).slice hp) (hw _ hp)
  constructor
  · have hf {f : Field} (hf : SmoothPeriodic f) :
        SmoothPeriodic (fun x => (Synthesis.velocity α f x).1) :=
      ⟨(velocity_smooth hα' hf).fst, fun x k => congrArg Prod.fst (velocity_periodic α f x k)⟩
    apply (jets_iff (fun i t ht => hf ((hu i).slice ht)) (fun t ht => hf (hw t ht))).mpr
    intro m
    have hwest : ∀ k, |west k * symbol α k| ≤ 1 :=
      fun k => by simpa [west] using Decay.snd_symbol_bound hα k
    apply (hz.component hs west hwest m).congr'
    filter_upwards [slab_time S] with p hp
    change ‖iteratedFDeriv ℝ m
      (fun x => (Synthesis.velocity α ((u p.1 - w) p.2.1) x).1) p.2.2‖ = _
    rw [he p hp]
    rfl
  · have hf {f : Field} (hf : SmoothPeriodic f) :
        SmoothPeriodic (fun x => (Synthesis.velocity α f x).2) :=
      ⟨(velocity_smooth hα' hf).snd, fun x k => congrArg Prod.snd (velocity_periodic α f x k)⟩
    apply (jets_iff (fun i t ht => hf ((hu i).slice ht)) (fun t ht => hf (hw t ht))).mpr
    intro m
    apply (hz.component hs north (Decay.fst_symbol_bound hα) m).congr'
    filter_upwards [slab_time S] with p hp
    change ‖iteratedFDeriv ℝ m
      (fun x => (Synthesis.velocity α ((u p.1 - w) p.2.1) x).2) p.2.2‖ = _
    rw [he p hp]
    rfl

end Gsqg.PicardVelocity
