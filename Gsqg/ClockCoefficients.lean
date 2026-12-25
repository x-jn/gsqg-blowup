module

public import Gsqg.ClockContinuity
public import Gsqg.TimeWeight
public import Gsqg.Mixed

@[expose] public section

/-!
# Rescaled exterior coefficients on a common time interval

In §5.11 Step 1 a Lebesgue density is evaluated at ξ=λ(t)k before
pulling back time. The value at k=0 is immaterial for this density.
In the mixed measure every integer, including zero, must instead carry
exactly zero atomic mass from it. The separately specified wave atoms
are not part of this operation.

For compact I and Y we prove convergence in the frequency integral of
the uniform norm on I × Y. Thus the time supremum precedes integration.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Gsqg.ClockCoefficients

abbrev NZ := {k : ℝ // k ≠ 0}

variable {X I Y : Type*} [TopologicalSpace X] [TopologicalSpace I] [TopologicalSpace Y]
variable {α ρ c Ξ A B U V : ℝ}

/-- A family of Lebesgue coefficients on a punctured frequency line. -/
structure Spectrum (X I Y : Type*) [TopologicalSpace X] [TopologicalSpace I]
    [TopologicalSpace Y] where
  value : X → ℝ → I × Y → ℂ
  joint : Continuous fun z : (X × NZ) × I × Y => value z.1.1 z.1.2 z.2
  major : ℝ → ℝ
  integrable : Integrable major
  bound : ∀ x k p, k ≠ 0 → ‖value x k p‖ ≤ major k

namespace Spectrum

variable (D : Spectrum X I Y)

def path : C(X × NZ, C(I × Y,ℂ)) := (⟨_,D.joint⟩ : C((X × NZ) × I × Y,ℂ)).curry

def density (x : X) (k : ℝ) : C(I × Y,ℂ) :=
  if hk : k ≠ 0 then D.path (x,⟨k,hk⟩) else 0

theorem density_apply (x : X) {k : ℝ} (hk : k ≠ 0) (p : I × Y) :
    D.density x k p = D.value x k p := by
  rw [density,dite_eq_left hk]
  rfl

variable {ι : Type*} {l : Filter ι} {w : ι → X} {x : X}

theorem continuous_density (x : X) : ContinuousOn (D.density x) {k | k ≠ 0} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (D.path.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).congr ?_
  intro k
  change _ = D.density x k
  rw [density,dite_eq_left k.property]
  rfl

theorem uniform (hx : Tendsto w l (𝓝 x)) {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun i => D.density (w i) k) l (𝓝 (D.density x k)) := by
  simp only [density,dite_eq_left hk]
  exact (D.path.continuous.tendsto _).comp (hx.prodMk_nhds tendsto_const_nhds)

variable [CompactSpace I] [CompactSpace Y]
/-- The density to use in products with the mixed Fourier measure. -/
def mixed (x : X) := Mixed.ofDensity (D.density x)

@[simp] theorem mixed_int (x : X) (n : ℤ) : D.mixed x n = 0 := Mixed.ofDensity_int _ _

theorem mixed_ae (x : X) : D.mixed x =ᵐ[volume] D.density x := Mixed.assemble_ae _ _

theorem measurable (x : X) : StronglyMeasurable (D.density x) :=
  (D.continuous_density x).stronglyMeasurable_of_countable_compl (by simp)

theorem mixed_limit (hx : Tendsto w l (𝓝 x)) (k : ℝ) :
    Tendsto (fun i => D.mixed (w i) k) l (𝓝 (D.mixed x k)) := by
  by_cases h : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := h
    simp
    exact tendsto_const_nhds
  · have hk : k ≠ 0 := by rintro rfl; exact h ⟨0,by simp⟩
    simpa only [mixed,Mixed.ofDensity,Mixed.assemble,dite_eq_right h] using D.uniform hx hk

variable [Nonempty I] [Nonempty Y]

theorem norm_le (x : X) {k : ℝ} (hk : k ≠ 0) :
    ‖D.density x k‖ ≤ D.major k := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (I × Y))
  refine (ContinuousMap.norm_le _ ((norm_nonneg _).trans (D.bound x k p hk))).mpr ?_
  intro q
  rw [density_apply _ _ hk]
  exact D.bound x k q hk

theorem integrable_density (x : X) : Integrable (D.density x) := by
  refine D.integrable.mono' (D.measurable x).aestronglyMeasurable ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk using D.norm_le x hk

theorem integrable_mixed (x : X) : Integrable (D.mixed x) Mixed.mixed :=
  Mixed.integrable_ofDensity_iff.mpr (D.integrable_density x)

theorem norm_mixed (x : X) :
    ∀ᵐ k ∂Mixed.mixed, ‖D.mixed x k‖ ≤ Mixed.ofDensity D.major k := by
  rw [Mixed.ae_mixed_iff]
  constructor
  · filter_upwards [D.mixed_ae x,Mixed.assemble_ae D.major 0,Measure.ae_ne volume (0:ℝ)]
      with k h₁ h₂ hk
    rw [h₁,Mixed.ofDensity,h₂]
    exact D.norm_le x hk
  · intro n
    simp

/-- The limit is taken with the full, uniform time and height norm inside
the frequency integral. At every integer the integrand vanishes identically. -/
theorem mixed_L1 [l.IsCountablyGenerated] (hx : Tendsto w l (𝓝 x)) :
    Tendsto (fun i => ∫ k, ‖D.mixed (w i) k - D.mixed x k‖ ∂Mixed.mixed) l (𝓝 0) := by
  let m := Mixed.ofDensity D.major
  have hm : Integrable m Mixed.mixed := Mixed.integrable_ofDensity_iff.mpr D.integrable
  rw [← integral_zero (μ := Mixed.mixed) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun k => m k + m k)
  · exact Eventually.of_forall fun i =>
      ((D.integrable_mixed (w i)).sub (D.integrable_mixed x)).norm.aestronglyMeasurable
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [D.norm_mixed (w i),D.norm_mixed x] with k h₁ h₂
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  · exact hm.add hm
  · exact ae_of_all _ fun k => by
      simpa only [sub_self,norm_zero] using
        ((D.mixed_limit hx k).sub (tendsto_const_nhds (x := D.mixed x k))).norm

theorem density_L1 [l.IsCountablyGenerated] (hx : Tendsto w l (𝓝 x)) :
    Tendsto (fun i => ∫ k, ‖D.density (w i) k - D.density x k‖) l (𝓝 0) := by
  apply (D.mixed_L1 hx).congr'
  refine Eventually.of_forall fun i => ?_
  have hd := Mixed.integral_mixed ((D.integrable_mixed (w i)).sub (D.integrable_mixed x)).norm
  simp only [Pi.sub_apply,mixed_int,sub_zero,norm_zero,tsum_zero,add_zero] at hd
  apply hd.trans
  apply integral_congr_ae
  filter_upwards [D.mixed_ae (w i),D.mixed_ae x] with k h₁ h₂
  rw [h₁,h₂]

end Spectrum

/-- The actual unscaled Fourier input. The first part can represent
ξ times the polynomial potential, or its vertical derivative. The second
can represent the potential of the rough source or its vertical derivative.
Only the compact frequency cutoff and the estimate in (st:ext) are used. -/
structure Input (X I Y : Type*) [TopologicalSpace X] [TopologicalSpace I]
    [TopologicalSpace Y] (α Ξ U V : ℝ) where
  F : X × I → Y → ℝ → ℂ
  G : X × I → Y → ℝ → ℂ
  jointF : Continuous fun z : (X × I) × Y × NZ => F z.1 z.2.1 z.2.2
  jointG : Continuous fun z : (X × I) × Y × NZ => G z.1 z.2.1 z.2.2
  cutoff_nonneg : 0 ≤ Ξ
  cutoff : 2*Ξ ≤ 1
  support : ∀ w y ξ, 2*Ξ ≤ |ξ| → F w y ξ = 0
  first : ∀ w y ξ, ‖F w y ξ‖ ≤ U
  second : ∀ w y ξ, ξ ≠ 0 → ‖G w y ξ‖ ≤ V * |ξ|^(α - 1) * Real.exp (-|ξ|/8)
  nonneg : 0 ≤ V

/-- Scale a and reciprocal speed b at the same time. For the
physical-time input without the factor ν⁻¹ put b ≡ 1. -/
structure Scale (X I : Type*) [TopologicalSpace X] [TopologicalSpace I] (c A B : ℝ) where
  a : X × I → ℝ
  b : X × I → ℝ
  ha : Continuous a
  hb : Continuous b
  hc : 0 < c
  a_mem : ∀ w, a w ∈ Icc c A
  b_mem : ∀ w, b w ∈ Icc 0 B

namespace Input
variable (D : Input X I Y α Ξ U V)

theorem punctured {f : X × I → Y → ℝ → ℂ}
    (h : Continuous fun z : (X × I) × Y × NZ => f z.1 z.2.1 z.2.2)
    (w : X × I) (y : Y) : ContinuousOn (f w y) {k | k ≠ 0} := by
  exact continuousOn_iff_continuous_domRestrict.mpr
    (h.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem fourier (L : Scale X I c A B) (hα : 0 < α) (h₁ : α < 1) (hρ : ρ ≤ c/16) :
    TimeWeight.FourierBounds L.a L.b D.F D.G α ρ c Ξ A B U V :=
  ⟨hα,h₁,L.hc,fun w => (L.a_mem w).1,fun w => (L.a_mem w).2,hρ,D.cutoff_nonneg,D.cutoff,
    fun w => (L.b_mem w).1,fun w => (L.b_mem w).2,D.support,D.first,D.second,D.nonneg,
    punctured D.jointF,punctured D.jointG⟩

def scaled (L : Scale X I c A B) (x : X) (k : ℝ) (p : I × Y) : ℂ :=
  let w := (x,p.1)
  (L.b w * L.a w) • (D.F w p.2 (L.a w * k) + D.G w p.2 (L.a w * k))

theorem continuous_scaled (L : Scale X I c A B) :
    Continuous fun z : (X × NZ) × I × Y => D.scaled L z.1.1 z.1.2 z.2 := by
  let w := fun z : (X × NZ) × I × Y => (z.1.1,z.2.1)
  have hw : Continuous w := continuous_fst.fst.prodMk continuous_snd.fst
  have ha := L.ha.comp hw
  have hb := L.hb.comp hw
  have hk (z : (X × NZ) × I × Y) : L.a (w z) * z.1.2.val ≠ 0 :=
    mul_ne_zero (L.hc.trans_le (L.a_mem _).1).ne' z.1.2.property
  have hξ : Continuous (fun z => (⟨_,hk z⟩ : NZ)) :=
    (ha.mul continuous_fst.snd.subtypeVal).subtype_mk _
  have hp := hw.prodMk (continuous_snd.snd.prodMk hξ)
  exact (hb.mul ha).smul ((D.jointF.comp hp).add (D.jointG.comp hp))

theorem norm_scaled (L : Scale X I c A B) (x : X) (k : ℝ) (p : I × Y) :
    ‖D.scaled L x k p‖ = TimeWeight.coeff L.a L.b D.F D.G (x,p.1) p.2 k := by
  have hp := L.hc.trans_le (L.a_mem (x,p.1)).1
  have hb := (L.b_mem (x,p.1)).1
  unfold scaled TimeWeight.coeff
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hb hp.le)]

/-- The explicit majorant of Lemma 5.8. It is independent of the data. -/
def model (α c Ξ A B U V k : ℝ) : ℝ :=
  4 * Real.exp (1/16) * B * TimeWeight.firstModel c Ξ A U k +
    TimeWeight.secondModel α c A B V k

theorem model_integrable (hα : 0 < α) (hc : 0 < c) :
    Integrable (model α c Ξ A B U V) :=
  ((TimeWeight.firstModel_integrable c Ξ A U).const_mul _).add
    ((TimeWeight.tail_integrable hα hc).const_mul _)

theorem weighted_bound (L : Scale X I c A B) (hα : 0 < α) (h₁ : α < 1) (hρ : ρ ≤ c/16)
    (x : X) (k : ℝ) (p : I × Y) (hk : k ≠ 0) :
    TimeWeight.weight ρ (L.a (x,p.1)) k * ‖D.scaled L x k p‖ ≤ model α c Ξ A B U V k := by
  rw [norm_scaled]
  exact (D.fourier L hα h₁ hρ).bounds.pointwise _ _ hk

def spectrum (L : Scale X I c A B) (hα : 0 < α) (h₁ : α < 1) :
    Spectrum X I Y where
  value := D.scaled L
  joint := D.continuous_scaled L
  major := model α c Ξ A B U V
  integrable := model_integrable hα L.hc
  bound x k p hk := by
    have h := D.weighted_bound L hα h₁ (by exact le_rfl) x k p hk
    have hc := L.hc
    have ha := hc.trans_le (L.a_mem (x,p.1)).1
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) h
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

end Input

/-- A joint change of the time variable only, before rescaling the
frequency. It preserves the uniform bounds and frequency cutoff. -/
def Input.retime {J : Type*} [TopologicalSpace J] (D : Input X I Y α Ξ U V)
    (σ : X × J → I) (hσ : Continuous σ) : Input X J Y α Ξ U V where
  F z := D.F (z.1,σ z)
  G z := D.G (z.1,σ z)
  jointF := D.jointF.comp
    ((continuous_fst.fst.prodMk (hσ.comp continuous_fst)).prodMk continuous_snd)
  jointG := D.jointG.comp
    ((continuous_fst.fst.prodMk (hσ.comp continuous_fst)).prodMk continuous_snd)
  cutoff_nonneg := D.cutoff_nonneg
  cutoff := D.cutoff
  support _ := D.support _
  first _ := D.first _
  second _ := D.second _
  nonneg := D.nonneg

open ClockContinuity MovingFrame TimeChange StripTimes

variable {T H f l P Q C S τ lo hi : ℝ} {M : X → ℝ → Mat}
    {F : ∀ x, Frame T (M x)} {b₀ : X → ℝ → ℝ} {t₀ : X → ℝ}

/-- The physical time scale. The fixed-scale upper and lower bounds
here are exponential, as needed for the full physical interval. -/
def physicalScale (h : Fields α H f F)
    (he : ∀ x, Estimates T P α c C τ l Q S lo hi f (F x) (b₀ x)) :
    Scale X (Icc 0 T) (Real.exp (-(2 + 2*C + hi + lo⁻¹)*l))
      (Real.exp ((2 + 2*C + hi + lo⁻¹)*l)) 1 where
  a z := lam f F z.1 z.2
  b _ := 1
  ha := h.frequency
  hb := continuous_const
  hc := Real.exp_pos _
  a_mem z := (he z.1).range _ z.2.property
  b_mem _ := ⟨zero_le_one,le_rfl⟩

abbrev Window (Q : ℝ) := Icc (-(Q^2)) 0

/-- The time from Step 1 lies on both the late interval of its own
data and the common physical interval. -/
def inverseTime (h : Coefficients α H f Q F b₀ t₀) (ht : ∀ x, 0 ≤ t₀ x)
    (z : X × Window Q) : Icc 0 T :=
  ⟨oldTime α H F t₀ z.1 z.2,
    Icc_subset_Icc (ht z.1) le_rfl (h.change.range _ _ z.2.property.2)⟩

theorem continuous_inverseTime (h : Coefficients α H f Q F b₀ t₀) (ht : ∀ x, 0 ≤ t₀ x) :
    Continuous (inverseTime h ht) := h.change.back.subtype_mk _

/-- Obtain the sharp frequency bounds on the extended s-interval by
monotonicity, using the two actual endpoint values. -/
theorem frequency_range {g b bstar : ℝ → ℝ} {a : ℝ}
    (h : Late a T α C l Q S f g b bstar (speed α H T g))
    (hj : freq f T g a = Q ^ exponent α) {s : ℝ} (hs : s ≤ 0) :
    let v := speed α H T g
    let t := physical a T v (max s (clock T v a))
    freq f T g t ∈ Icc f (Q ^ exponent α) ∧ (v t)⁻¹ ∈ Icc 0 (Q ^ exponent α) := by
  let v := speed α H T g
  let s' := max s (clock T v a)
  have hm : s' ∈ span a T v :=
    ⟨le_max_right _ _,max_le hs h.rescale.zero_mem.1⟩
  have hl := h.coefficients.monotone.1
  have hu := hl h.rescale.start_mem hm hm.1
  have hle := hl hm h.rescale.zero_mem hm.2
  rw [h.coefficients.final] at hle
  simp only [Function.comp_apply,h.rescale.left (left_mem_Icc.mpr h.rescale.start),hj] at hu
  exact ⟨⟨hle,hu⟩,⟨(inv_pos.mpr (h.rescale.pos _ (h.rescale.back hm))).le,(h.control _ hm).2⟩⟩

/-- The late scale uses the true reciprocal speed at the very same
physical time where the frequency scale is taken. -/
def lateScale (h : Coefficients α H f Q F b₀ t₀) (hf : 0 < f)
    (hj : ∀ x, lam f F x (t₀ x) = Q ^ exponent α)
    (he : ∀ x, Late (t₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x)) (vel α H F x)) :
    Scale X (Window Q) f (Q ^ exponent α) (Q ^ exponent α) where
  a z := pull α H F t₀ (lam f F) z.1 z.2
  b z := (pull α H F t₀ (vel α H F) z.1 z.2)⁻¹
  ha := h.frequency
  hb := h.reciprocal
  hc := hf
  a_mem z := (frequency_range (he z.1) (hj z.1) z.2.property.2).1
  b_mem z := (frequency_range (he z.1) (hj z.1) z.2.property.2).2

def lateSpectrum (D : Input X (Icc 0 T) Y α Ξ U V)
    (hα : 0 < α) (h₁ : α < 1) (h : Coefficients α H f Q F b₀ t₀) (hf : 0 < f)
    (ht : ∀ x, 0 ≤ t₀ x) (hj : ∀ x, lam f F x (t₀ x) = Q ^ exponent α)
    (he : ∀ x, Late (t₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x)) (vel α H F x)) :
    Spectrum X (Window Q) Y :=
  (D.retime _ (continuous_inverseTime h ht)).spectrum (lateScale h hf hj he) hα h₁

/-- The formula (st:resc) evaluated at the inverse of the extended
s-coordinate. This is a Lebesgue density, before conversion to 𝔪. -/
theorem late_apply (D : Input X (Icc 0 T) Y α Ξ U V)
    (hα : 0 < α) (h₁ : α < 1) (h : Coefficients α H f Q F b₀ t₀) (hf : 0 < f)
    (ht : ∀ x, 0 ≤ t₀ x) (hj : ∀ x, lam f F x (t₀ x) = Q ^ exponent α)
    (he : ∀ x, Late (t₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x)) (vel α H F x))
    (x : X) (s : Window Q) (y : Y) {k : ℝ} (hk : k ≠ 0) :
    let t := inverseTime h ht (x,s)
    let a := lam f F x t
    let b := (vel α H F x t)⁻¹
    (lateSpectrum D hα h₁ h hf ht hj he).density x k (s,y) =
      (b * a) • (D.F (x,t) y (a*k) + D.G (x,t) y (a*k)) :=
  Spectrum.density_apply _ x hk (s,y)

variable {ι : Type*} {p : Filter ι} {w : ι → X} {x : X}

/-- The convergence needed for Step 1 and the resulting two integral
convergences. ContinuousMap norms are suprema on the indicated products. -/
structure Converges [CompactSpace I] [CompactSpace Y] (D : Spectrum X I Y)
    (w : ι → X) (p : Filter ι) (x : X) : Prop where
  integrable : ∀ y, Integrable (D.density y)
  integrable_mixed : ∀ y, Integrable (D.mixed y) Mixed.mixed
  uniform : ∀ k, k ≠ 0 → TendstoUniformly (fun i => D.density (w i) k) (D.density x k) p
  mixed : ∀ k, TendstoUniformly (fun i => D.mixed (w i) k) (D.mixed x k) p
  atoms : ∀ y (n : ℤ), D.mixed y n = 0
  density_L1 : Tendsto (fun i => ∫ k, ‖D.density (w i) k - D.density x k‖) p (𝓝 0)
  mixed_L1 : Tendsto (fun i => ∫ k, ‖D.mixed (w i) k - D.mixed x k‖ ∂Mixed.mixed) p (𝓝 0)

theorem Spectrum.converges [CompactSpace I] [CompactSpace Y] [Nonempty I] [Nonempty Y]
    (D : Spectrum X I Y) [p.IsCountablyGenerated] (hx : Tendsto w p (𝓝 x)) :
    Converges D w p x :=
  ⟨D.integrable_density,D.integrable_mixed,
    fun _ hk => ContinuousMap.tendsto_iff_tendstoUniformly.mp (D.uniform hx hk),
    fun k => ContinuousMap.tendsto_iff_tendstoUniformly.mp (D.mixed_limit hx k),
    D.mixed_int,D.density_L1 hx,D.mixed_L1 hx⟩

/-- The two clocks of §5.11. In physical time the scalar prefactor is λ.
On the common extended s-interval it is λ/ν. The input bounds are only
needed on the fixed strip and do not require a weighted majorant. -/
theorem both_intervals [CompactSpace Y] [Nonempty Y] [p.IsCountablyGenerated]
    (D : Input X (Icc 0 T) Y α Ξ U V)
    (hα : 0 < α) (h₁ : α < 1) (h : Coefficients α H f Q F b₀ t₀) (hf : 0 < f)
    (ht : ∀ y, 0 ≤ t₀ y) (hj : ∀ y, lam f F y (t₀ y) = Q ^ exponent α)
    (he : ∀ y, Late (t₀ y) T α C l Q S f (F y).g (b₀ y) (transverse (F y)) (vel α H F y))
    (hp : ∀ y, Estimates T P α c C τ l Q S lo hi f (F y) (b₀ y))
    (hx : Tendsto w p (𝓝 x)) :
    Converges (D.spectrum (physicalScale h.physical hp) hα h₁) w p x ∧
    Converges (lateSpectrum D hα h₁ h hf ht hj he) w p x := by
  let : Nonempty (Icc (0:ℝ) T) := ⟨⟨t₀ x,ht x,(he x).rescale.start⟩⟩
  let : Nonempty (Window Q) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg Q),le_rfl⟩⟩
  exact ⟨Spectrum.converges _ hx,Spectrum.converges _ hx⟩

/-- Restricting to one scale family, all ingredients of the clock
comparison come from Lemma 5.2. In particular no convergence of the
joining times or common positive lower bound on speeds is an input. -/
theorem of_estimates [CompactSpace Y] [Nonempty Y] [p.IsCountablyGenerated]
    (D : Input X (Icc 0 T) Y α Ξ U V)
    (hα : 0 < α) (h₁ : α < 1) (hf : 0 < f) (ha : 0 ≤ T-τ*l^40/P) (hT : 0 ≤ T)
    (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2)
    (hb : Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2)
    (hp : ∀ y, Estimates T P α c C τ l Q S lo hi f (F y) (b₀ y))
    (hx : Tendsto w p (𝓝 x)) :
    ∃ t₀, ∃ h : Coefficients α (Q*P) f Q F b₀ t₀, ∃ ht : ∀ y, 0 ≤ t₀ y,
      ∃ hj : ∀ y, lam f F y (t₀ y) = Q ^ exponent α,
      ∃ he : ∀ y, Late (t₀ y) T α C l Q S f (F y).g (b₀ y) (transverse (F y)) (vel α (Q*P) F y),
      Converges (D.spectrum (physicalScale h.physical hp) hα h₁) w p x ∧
      Converges (lateSpectrum D hα h₁ h hf ht hj he) w p x := by
  obtain ⟨t,hj,h⟩ := ClockContinuity.of_estimates ha hT hM hb hp
  exact ⟨t,h,fun y => ha.trans (hj y).1.1.le,fun y => (hj y).2.1,fun y => (hj y).2.2.2,
    both_intervals D hα h₁ h hf _ _ _ hp hx⟩

end Gsqg.ClockCoefficients
