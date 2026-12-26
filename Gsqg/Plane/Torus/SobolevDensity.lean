module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Reflection
public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Periodic Sobolev density with prescribed Fourier coefficients

A periodic Sobolev datum is given by its angular Fourier coefficients.
Hermitian symmetry specifies a real distribution. Evenness, when requested,
is imposed in addition. A symmetric finite truncation has a smooth real
representative and exactly the required coefficients on the prescribed set.
The local insertion theorem is then applied to this representative.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ComplexConjugate Real Topology ENNReal

namespace Gsqg.Plane.Torus

/-- Contribution of one angular frequency to the normalized square norm. -/
def spectralEnergy (s : ℝ) (a : Mode → ℂ) (k : Mode) : ℝ :=
  (1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2)^s * ‖a k‖^2

/-- Real periodic H^s in Fourier coordinates. The condition on negating k
does not require evenness unless the Boolean flag is set. -/
structure RealHs (e : Bool) (s : ℝ) (a : Mode → ℂ) : Prop where
  real : Synthesis.Symmetric a
  even : e = true → ∀ k, a (-k) = a k
  finite : Summable (spectralEnergy s a)

/-- In each nonempty affine subspace specified by finitely many Fourier
coefficients, smooth data with lifetime below τ are dense. -/
def DensityStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α →
    ∀ a : Mode → ℂ, RealHs e s a → ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ F : Finset Mode,
      ∃ g : Field, SmoothPeriodic g ∧ Symmetry e g ∧ RealHs e s (Gsqg.fourier g) ∧
        (∀ k ∈ F, Gsqg.fourier g k = a k) ∧
        Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
        (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
        0 < Gsqg.lifetime α g ∧ Gsqg.lifetime α g < ENNReal.ofReal τ

namespace Density

variable {e : Bool} {s ε : ℝ} {a d : Mode → ℂ} {f : Field}

theorem finite_energy (hf : SmoothPeriodic f) (he : Symmetry e f) (s : ℝ) :
    RealHs e s (Gsqg.fourier f) := by
  refine ⟨Synthesis.fourier_symmetric f, ?_, ?_⟩
  · intro hp k
    rw [← Reflection.fourier_reflect, show (fun x => f (-x)) = f from funext (he hp)]
  · obtain ⟨m, hm⟩ := exists_nat_gt s
    refine (Decay.summable_sobolev hf m).of_nonneg_of_le
      (fun k => by unfold spectralEnergy; positivity) ?_
    intro k
    have hw : 1 ≤ 1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2 := by
      linarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have hle := Real.rpow_le_rpow_of_exponent_le hw hm.le
    rw [Real.rpow_natCast] at hle
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

def balanced (F : Finset Mode) : Finset Mode := F ∪ F.image Neg.neg

theorem mem_balanced {k : Mode} {F : Finset Mode} (hk : k ∈ F) : k ∈ balanced F :=
  Finset.mem_union.mpr (Or.inl hk)

theorem neg_balanced {k : Mode} {F : Finset Mode} (hk : k ∈ balanced F) :
    -k ∈ balanced F := by
  rcases Finset.mem_union.mp hk with h|h
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨k,h,rfl⟩))
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    simpa only [neg_neg] using mem_balanced hp

theorem neg_balanced_iff (k : Mode) (F : Finset Mode) :
    -k ∈ balanced F ↔ k ∈ balanced F :=
  ⟨fun hk => by simpa only [neg_neg] using neg_balanced hk, neg_balanced⟩

def truncate (F : Finset Mode) (a : Mode → ℂ) (k : Mode) : ℂ :=
  if k ∈ balanced F then a k else 0

theorem truncate_real (ha : Synthesis.Symmetric a) (F : Finset Mode) :
    Synthesis.Symmetric (truncate F a) := by
  intro k
  simp only [truncate, neg_balanced_iff]
  split <;> simp [ha k]

theorem truncate_moments (F : Finset Mode) (a : Mode → ℂ) :
    Synthesis.Moments (truncate F a) := by
  intro n
  exact summable_of_ne_finset_zero (s := balanced F) fun k hk => by simp [truncate,hk]

/-- The terms in this real series are supported on the finite set
F ∪ (−F). The coefficients are recovered at every mode, including zero. -/
def polynomial (F : Finset Mode) (a : Mode → ℂ) : Field :=
  Synthesis.realSeries (truncate F a)

/-- The complex trigonometric polynomial is exactly real-valued. -/
theorem polynomial_finite (ha : Synthesis.Symmetric a) (F : Finset Mode) (x : Point) :
    (polynomial F a x : ℂ) = ∑ k ∈ balanced F, a k * Synthesis.basis k x := by
  unfold polynomial
  rw [Synthesis.realSeries_eq (truncate_real ha F), Synthesis.series,
    tsum_eq_sum (s := balanced F)]
  · exact Finset.sum_congr rfl fun k hk => by rw [truncate, ite_eq_left hk]
  · intro k hk
    simp [truncate,hk]

theorem polynomial_smooth (F : Finset Mode) (a : Mode → ℂ) :
    SmoothPeriodic (polynomial F a) :=
  ⟨Synthesis.realSeries_smooth (truncate_moments F a), Synthesis.realSeries_periodic _⟩

theorem polynomial_fourier (ha : Synthesis.Symmetric a) (F : Finset Mode) :
    Gsqg.fourier (polynomial F a) = truncate F a :=
  funext (Synthesis.coefficient (truncate_real ha F) (truncate_moments F a).summable)

theorem polynomial_even (ha : RealHs e s a) (F : Finset Mode) :
    Symmetry e (polynomial F a) := by
  intro he
  have hf := polynomial_smooth F a
  have hn : (fun x => polynomial F a (-x)) = polynomial F a := by
    apply FourierUnique.fourier_injective (hf.1.continuous.comp continuous_neg)
      hf.1.continuous (Reflection.periodic_reflect hf.2) hf.2
    intro k
    change Gsqg.fourier (fun y => polynomial F a (-y)) k = Gsqg.fourier (polynomial F a) k
    rw [Reflection.fourier_reflect, polynomial_fourier ha.real]
    simp only [truncate, neg_balanced_iff, ha.even he]
  exact congrFun hn

/-- The truncation error is the tail over the complement of a finite set.
Its summability follows from membership of the target in H^s. -/
theorem truncation_error (ha : RealHs e s a) (F : Finset Mode) :
    Summable (spectralEnergy s (Gsqg.fourier (polynomial F a) - a)) ∧
      (∑' k, spectralEnergy s (Gsqg.fourier (polynomial F a) - a) k) =
        ∑' k : {k // k ∉ balanced F}, spectralEnergy s a k := by
  have h : spectralEnergy s (Gsqg.fourier (polynomial F a) - a) =
      ((balanced F : Set Mode)ᶜ.indicator (spectralEnergy s a)) := by
    rw [polynomial_fourier ha.real]
    funext k
    by_cases hk : k ∈ balanced F <;> simp [spectralEnergy, truncate, Set.indicator, hk]
  rw [h]
  exact ⟨ha.finite.indicator _, (tsum_subtype ((balanced F : Set Mode)ᶜ) _).symm⟩

/-- The finite set used in the approximation can be enlarged to contain
any prescribed modes and their negatives without increasing the error. -/
theorem approximate (ha : RealHs e s a) (he : 0 < ε) (F : Finset Mode) :
    ∃ f : Field, SmoothPeriodic f ∧ Symmetry e f ∧ (∀ k ∈ F, Gsqg.fourier f k = a k) ∧
      Summable (spectralEnergy s (Gsqg.fourier f - a)) ∧
      (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier f - a) k) < ε^2 := by
  have ht := (tendsto_tsum_compl_atTop_zero (spectralEnergy s a)).const_mul ((2 * π)^2)
  rw [mul_zero] at ht
  obtain ⟨G,hG⟩ := eventually_atTop.1 (ht.eventually_lt_const (sq_pos_of_pos he))
  let H := F ∪ G
  have hs : G ≤ balanced H := fun _ hk => mem_balanced (Finset.mem_union.mpr (Or.inr hk))
  obtain ⟨hsum,heq⟩ := truncation_error ha H
  refine ⟨polynomial H a, polynomial_smooth H a, polynomial_even ha H, ?_, hsum, ?_⟩
  · intro k hk
    have hm : k ∈ balanced H := mem_balanced (Finset.mem_union.mpr (Or.inl hk))
    rw [polynomial_fourier ha.real, truncate, ite_eq_left hm]
  · rw [heq]
    exact hG (balanced H) hs

theorem energy_add (s : ℝ) (a d : Mode → ℂ) (k : Mode) :
    spectralEnergy s (a + d) k ≤ 2 * (spectralEnergy s a k + spectralEnergy s d k) := by
  have hn : ‖a k + d k‖^2 ≤ 2 * (‖a k‖^2 + ‖d k‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖a k‖ - ‖d k‖)])
  simp only [spectralEnergy, Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

theorem near_add
    (ha : Summable (spectralEnergy s a)) (hd : Summable (spectralEnergy s d))
    (ha' : (2 * π)^2 * (∑' k, spectralEnergy s a k) < (ε/2)^2)
    (hd' : (2 * π)^2 * (∑' k, spectralEnergy s d k) < (ε/2)^2) :
    Summable (spectralEnergy s (a + d)) ∧
      (2 * π)^2 * (∑' k, spectralEnergy s (a + d) k) < ε^2 := by
  have hsum := (ha.hasSum.add hd.hasSum).mul_left 2
  have he : Summable (spectralEnergy s (a + d)) := hsum.summable.of_nonneg_of_le
    (fun k => by unfold spectralEnergy; positivity) (energy_add s a d)
  refine ⟨he, (mul_le_mul_of_nonneg_left (hasSum_le (energy_add s a d) he.hasSum hsum)
    (sq_nonneg (2 * π))).trans_lt ?_⟩
  linarith only [ha', hd']

end Density

/-- Fixed-mode density for either choice of the symmetry flag. -/
theorem density_of_insertion {e : Bool} (h : Statement e) : DensityStatement e := by
  intro α ha hu s hs a hmem ε τ he ht F
  obtain ⟨f,hf,hp,hF,h₁,h₁'⟩ := Density.approximate hmem (half_pos he) F
  obtain ⟨b,hb,hq,_,hbF,h₂,h₂',hL,hU⟩ :=
    h α ha hu f hf hp s hs (ε/2) τ 1 (half_pos he) ht zero_lt_one F
  have hg : SmoothPeriodic (f+b) :=
    ⟨hf.1.add hb.1, fun x k => by simp only [Pi.add_apply,hf.2 x k,hb.2 x k]⟩
  have heven : Symmetry e (f+b) := fun h' x => by
    simp only [Pi.add_apply,hp h' x,hq h' x]
  have hcoeff : Gsqg.fourier (f+b) = Gsqg.fourier f + Gsqg.fourier b :=
    funext (FourierDeriv.fourier_add hf.1.continuous hb.1.continuous)
  have hsum := Density.near_add (s := s) (a := Gsqg.fourier f - a)
    (d := Gsqg.fourier b) h₁ h₂ h₁' h₂'
  have heq : Gsqg.fourier (f+b) - a = (Gsqg.fourier f - a) + Gsqg.fourier b := by
    rw [hcoeff]
    abel
  rw [← heq] at hsum
  refine ⟨f+b,hg,heven,Density.finite_energy hg heven s,?_,hsum.1,hsum.2,hL,hU⟩
  intro k hk
  rw [hcoeff, Pi.add_apply, hF k hk, hbF k hk, add_zero]

end Gsqg.Plane.Torus
