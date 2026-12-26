module

public import Gsqg.Plane.Torus.Placement

/-!
# Affine density with simultaneous placement of the singular set
-/

@[expose] public section
noncomputable section

open Set
open scoped Real

namespace Gsqg.Plane.Torus

attribute [local instance] Gsqg.Plane.twoAtLeastTwo

def PlacedApprox (e : Bool) (α s ε τ r : ℝ) (c : Point) (a : Mode → ℂ) (K : Set Mode) : Prop :=
  ∃ g : Field, SmoothPeriodic g ∧ (e = true → ∀ z, g (c-z) = g (c+z)) ∧
    CenteredHs e c s (Gsqg.fourier g) ∧ (∀ k ∈ K, Gsqg.fourier g k = a k) ∧
    Summable (spectralEnergy s (Gsqg.fourier g - a)) ∧
    (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier g - a) k) < ε^2 ∧
    Located α τ c r g

/-- Finite constraints work for every target. A possibly infinite symmetric
subset of finitely many lines works precisely under rapid decay there. -/
def PlacedDensityStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α →
    ∀ c : Point, ∀ a : Mode → ℂ, CenteredHs e c s a →
    ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      PlacedApprox e α s ε τ r c a F ∧
      ∀ K : Set Mode, (∀ k, -k ∈ K ↔ k ∈ K) → K ⊆ lineModes F →
        (RapidOn K a ↔ PlacedApprox e α s ε τ r c a K)

theorem placed_density_on {e : Bool} (h : PlacedStatement e)
    {α s ε τ r : ℝ} {c : Point} {a : Mode → ℂ} {K : Set Mode} {F : Finset Mode}
    (ha : 0 < α) (hu : α < 1) (hs : s < 1 + α)
    (hm : CenteredHs e c s a) (he : 0 < ε) (ht : 0 < τ) (hr : 0 < r)
    (hK : ∀ k, -k ∈ K ↔ k ∈ K) (hsub : K ⊆ lineModes F) :
    RapidOn K a ↔ PlacedApprox e α s ε τ r c a K := by
  constructor
  · intro hrapid
    obtain ⟨f,hf,hp,hF,h₁,h₁'⟩ := Affine.approximate hm hK hrapid (half_pos he)
    obtain ⟨b,_,hb,hq,_,_,hgap,⟨d,hd,hd',_,_,h₂,h₂'⟩,_,hL⟩ :=
      h α ha hu f hf c hp s (α/2) hs (half_pos ha) (half_lt_self ha) ε τ r he ht hr F
    have hg := smooth_add hf hb
    have hsym : e = true → ∀ z, (f+b) (c-z) = (f+b) (c+z) :=
      fun h' z => by simp only [Pi.add_apply,hp h' z,hq h' z]
    have hcoeff : Gsqg.fourier (f+b) = Gsqg.fourier f + Gsqg.fourier b :=
      funext (FourierDeriv.fourier_add hf.1.continuous hb.1.continuous)
    have hsq : d^2 < (ε/2)^2 := (sq_lt_sq₀ hd.le (half_pos he).le).mpr (by linarith only [hd,hd'])
    have hsum := Density.near_add (s := s) (a := Gsqg.fourier f - a)
      (d := Gsqg.fourier b) h₁ h₂ h₁' (h₂'.trans hsq)
    have heq : Gsqg.fourier (f+b) - a = (Gsqg.fourier f - a) + Gsqg.fourier b := by
      rw [hcoeff]
      abel
    rw [← heq] at hsum
    exact ⟨f+b,hg,hsym,(Translation.centered_iff hg).mpr hsym,
      fun k hk => (hgap k (hsub hk)).trans (hF k hk),hsum.1,hsum.2,hL⟩
  · rintro ⟨g,hg,_,_,hF,_⟩
    exact Affine.necessary hg hF

theorem placed_density {e : Bool} (h : PlacedStatement e) : PlacedDensityStatement e := by
  intro α ha hu s hs c a hm ε τ r he ht hr F
  refine ⟨?_,fun K hK hsub => placed_density_on h ha hu hs hm he ht hr hK hsub⟩
  let G := Density.balanced F
  have hG : ∀ k, -k ∈ (G : Set Mode) ↔ k ∈ (G : Set Mode) :=
    fun k => Density.neg_balanced_iff k F
  have hsub : (G : Set Mode) ⊆ lineModes G := fun k hk => ⟨k,hk,1,(one_smul ℝ _).symm⟩
  have hrap : RapidOn G a := by
    intro n
    refine summable_of_ne_finset_zero (s := G) ?_
    intro k hk
    simp only [indicator_of_notMem (show k ∉ (G : Set Mode) from hk),norm_zero,mul_zero]
  obtain ⟨g,hg,hp,hmem,hfixed,hrest⟩ :=
    (placed_density_on h ha hu hs hm he ht hr hG hsub).mp hrap
  exact ⟨g,hg,hp,hmem,fun k hk => hfixed k (Density.mem_balanced hk),hrest⟩

theorem even_placed_density : PlacedDensityStatement true := placed_density even_placed

theorem placed_density_of_general (h : Core.General.Statement) : PlacedDensityStatement false :=
  placed_density (placed_of_general h)

end Gsqg.Plane.Torus
