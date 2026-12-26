module

public import Gsqg.Plane.Torus.TranslateApproximate
public import Gsqg.Plane.Torus.CenteredLines

/-!
# Short lifespan with whole frequency lines prescribed

A smooth background allows us to keep all angular frequencies on any
finite union of lines through zero. For a general Sobolev target this
requires rapid decay on the selected set. The equivalence below is
valid at each positive choice of the two tolerances and includes the
option of symmetry about any given point.
-/

@[expose] public section
noncomputable section

open Set
open scoped Real ENNReal

namespace Gsqg.Plane.Torus

/-- Every lattice point on any of the indicated real lines. The
generator zero alone specifies just the constant coefficient. -/
def lineModes (F : Finset Mode) : Set Mode :=
  {j | ∃ k ∈ F, ∃ t : ℝ,
    ((j.1 : ℝ), (j.2 : ℝ)) = t • ((k.1 : ℝ), (k.2 : ℝ))}

theorem lineModes.neg {F : Finset Mode} {j : Mode} (hj : j ∈ lineModes F) :
    -j ∈ lineModes F := by
  obtain ⟨k,hk,t,he⟩ := hj
  refine ⟨k,hk,-t,?_⟩
  rw [neg_smul,← he]
  ext <;> simp

theorem lineModes.neg_iff (F : Finset Mode) (j : Mode) :
    -j ∈ lineModes F ↔ j ∈ lineModes F :=
  ⟨fun h => by simpa only [neg_neg] using lineModes.neg h, lineModes.neg⟩

theorem LineGap.zero {F : Finset Mode} {b : Field} (h : LineGap F b) :
    ∀ j ∈ lineModes F, Gsqg.fourier b j = 0 := by
  rintro j ⟨k,hk,t,he⟩
  exact h k hk j t he

/-- The regularity condition concerns only the coefficients retained
exactly. Off the selected lines no extra decay is imposed. -/
def LineDensityStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α →
    ∀ c : Point, ∀ a : Mode → ℂ, CenteredHs e c s a →
    ∀ ε τ : ℝ, 0 < ε → 0 < τ → ∀ F : Finset Mode,
      RapidOn (lineModes F) a ↔
      ∃ g : Field, SmoothPeriodic g ∧ (e = true → ∀ z, g (c-z) = g (c+z)) ∧
        CenteredHs e c s (Gsqg.fourier g) ∧ (∀ k ∈ lineModes F, Gsqg.fourier g k = a k) ∧
        Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
        (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
        0 < Gsqg.lifetime α g ∧ Gsqg.lifetime α g < ENNReal.ofReal τ

/-- The same criterion works for a symmetric subset of the lines.
Only the prescribed modes must have rapidly decaying coefficients. -/
theorem line_density_on {e : Bool} (h : CenteredLineStatement e)
    {α s ε τ : ℝ} {c : Point} {a : Mode → ℂ} {K : Set Mode} {F : Finset Mode}
    (ha : 0 < α) (hu : α < 1) (hs : s < 1 + α)
    (hm : CenteredHs e c s a) (he : 0 < ε) (ht : 0 < τ)
    (hK : ∀ k, -k ∈ K ↔ k ∈ K) (hsub : K ⊆ lineModes F) :
    RapidOn K a ↔
      ∃ g : Field, SmoothPeriodic g ∧ (e = true → ∀ z, g (c-z) = g (c+z)) ∧
        CenteredHs e c s (Gsqg.fourier g) ∧ (∀ k ∈ K, Gsqg.fourier g k = a k) ∧
        Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
        (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
        0 < Gsqg.lifetime α g ∧ Gsqg.lifetime α g < ENNReal.ofReal τ := by
  constructor
  · intro hr
    obtain ⟨f,hf,hp,hF,h₁,h₁'⟩ := Affine.approximate hm hK hr (half_pos he)
    obtain ⟨b,hb,hq,_,hgap,_,h₂,h₂',hL,hU⟩ :=
      h α ha hu f hf c hp s hs (ε/2) τ 1 (half_pos he) ht zero_lt_one F
    have hg : SmoothPeriodic (f+b) :=
      ⟨hf.1.add hb.1, fun x k => by simp only [Pi.add_apply,hf.2 x k,hb.2 x k]⟩
    have hsymmetric : e = true → ∀ z, (f+b) (c-z) = (f+b) (c+z) :=
      fun h' z => by simp only [Pi.add_apply,hp h' z,hq h' z]
    have hcoeff : Gsqg.fourier (f+b) = Gsqg.fourier f + Gsqg.fourier b :=
      funext (FourierDeriv.fourier_add hf.1.continuous hb.1.continuous)
    have hsum := Density.near_add (s := s) (a := Gsqg.fourier f - a)
      (d := Gsqg.fourier b) h₁ h₂ h₁' h₂'
    have heq : Gsqg.fourier (f+b) - a = (Gsqg.fourier f - a) + Gsqg.fourier b := by
      rw [hcoeff]
      abel
    rw [← heq] at hsum
    refine ⟨f+b,hg,hsymmetric,(Translation.centered_iff hg).mpr hsymmetric,
      ?_,hsum.1,hsum.2,hL,hU⟩
    intro k hk
    rw [hcoeff,Pi.add_apply,hF k hk,hgap.zero k (hsub hk),add_zero]
  · rintro ⟨g,hg,_,_,hF,_⟩
    exact Affine.necessary hg hF

theorem line_density_of_centered {e : Bool} (h : CenteredLineStatement e) :
    LineDensityStatement e := by
  intro α ha hu s hs c a hm ε τ he ht F
  exact line_density_on h ha hu hs hm he ht (lineModes.neg_iff F) (F := F) Subset.rfl

theorem line_density {e : Bool} (h : LineStatement e) : LineDensityStatement e :=
  line_density_of_centered (centered_of_lines h)

end Gsqg.Plane.Torus
