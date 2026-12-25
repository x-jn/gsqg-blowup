module

public import Gsqg.StripSourceTransfer
public import Gsqg.LateSourcePhysical

@[expose] public section

/-!
# Full exterior potential in the physical source, Lemma 5.8

Both residual estimates and the difference estimate use one potential,
evaluated with the same inverse clock before removing the output atom.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateSourceExterior

open Weighted (Front)
open Mixed (mixed)
open LateSpace (Space Params)
open LateSourcePhysical (Potential read exterior_residual exterior_difference)
open LateSourceScale (Initial Change)
open StripTimes (nextScale q epsilon)
open ModeLeibniz (profile)
open StripSourceSix (Input LateData)
open StripSourceAverage (Majorant value)
open StripSourceResidual (Solution charge start back dilation r6 r7)
open StripSourceTransfer (Coeff Span align initial displaced difference)
open SourceCutoffPrice (Matching Reserve)
open SourceQuadraticWindows (Physical)
open LateContraction (ball)

set_option maxHeartbeats 850000
set_option maxRecDepth 6000

variable {F : Front} {p : Params} {l α C c₀ c₁ Cb A m lo : ℝ}
    {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}

section Physical

variable {T : Type*} (D : Input T) (τ : Span p → T) (B Z : Span p → Coeff F)

/-- The zero correction vanishes after Fourier synthesis, regardless of
the representatives chosen for the Banach space element. -/
theorem zero_row (s x : ℝ) (y : profile F.ε) :
    value (StripSourceTransfer.row (0 : Space F p) s) x y = 0 := by
  have h : StripSourceTransfer.row (0 : Space F p) s =ᵐ[mixed] (0 : Coeff F) := by
    filter_upwards [LateSpace.raw_sub (0 : Space F p) 0] with k hk
    have he := hk s
    rw [sub_zero,sub_self] at he
    simp [StripSourceTransfer.row,LateSynthesis.row,he]
  rw [value,StripSourceAverage.synth_congr h]
  simp [StarProduct.synth]

/-- Smooth and rough exterior after changing x to x/λ, minus the
slow smooth potential evaluated only on the background. -/
def full (u : Space F p) : LateSourceScale.Field F p :=
  read (F := F) (p := p) (fun s x y => displaced D τ Z u s x y -
    StripSourceResidual.potential D (τ s) x ((y:ℂ)+value (B s) x y))

theorem subtract (u v : Space F p) :
    full D τ B Z u - full D τ B Z v =
      read (F := F) (p := p) (difference D τ Z u v) := by
  funext t x y
  simp only [full,Pi.sub_apply,LateSourcePhysical.read,difference,sub_sub_sub_cancel_right]

theorem zero_value (s : Span p) (x : ℝ) (y : profile F.ε)
    (h : value (Z s) x y = ((value (Z s) x y).re : ℂ)) :
    displaced D τ Z (0 : Space F p) s x y =
      StripSourceResidual.potential D (τ s) x ((y:ℂ)+value (Z s) x y) +
      D.b (τ s) • (ExteriorJets.potential D.α (D.rough (τ s))
        (x/D.a (τ s),(y:ℝ)+(value (Z s) x y).re) : ℂ) := by
  unfold displaced StripSourceTransfer.height StripSourceTransfer.shift Input.physical
    StripSourceResidual.potential
  rw [zero_row,Complex.zero_re,add_zero,smul_add,Complex.ofReal_add]
  exact congrArg (fun z => D.b (τ s) •
    ExteriorSmooth.sharp D.N D.χ (D.smooth (τ s)) (x/D.a (τ s)) ((y:ℂ)+z) +
      D.b (τ s) • (ExteriorJets.potential D.α (D.rough (τ s))
        (x/D.a (τ s),(y:ℝ)+(value (Z s) x y).re) : ℂ)) h.symm

theorem zero_split (W : Span p → Coeff F)
    (hr : ∀ s x y, value (B s + W s) x y = ((value (B s + W s) x y).re : ℂ)) :
    full D τ B (B + W) 0 =
      read (F := F) (p := p) (r6 D τ B W) + read (F := F) (p := p) (r7 D τ B W) := by
  funext s x y
  simp only [full,LateSourcePhysical.read,Pi.add_apply]
  rw [zero_value D τ (B + W) s x _ (hr s x _)]
  simp only [r6,r7,Pi.add_apply]
  abel

end Physical

section Alignment
variable {f : ℝ}

theorem clock (m : Matching p l f) (w : Physical p c₀ f Λ n₆ n₇ lam shear) :
    let L := nextScale l
    p.μ = (L^40)⁻¹ ∧ p.T = FirstScale.duration c₀ f L ∧
      p.h = FirstScale.growth f L ∧ p.r₀ = StripWave.terminal L ∧
      p.ω = StripSourceResidual.base l c₀ f n₆ := by
  intro L
  have hh : p.h = FirstScale.growth f L := m.growth.trans (div_eq_mul_inv _ _).symm
  have ht : p.T = FirstScale.duration c₀ f L := by
    rw [w.start,m.L,hh]
    rfl
  refine ⟨m.speed,ht,hh,m.height,?_⟩
  rw [p.w.endpoint,m.Q,w.six,ht,hh,m.height]
  rfl

theorem adapted {a μ T h r₀ ω : ℝ} {G : Majorant}
    (m : Matching p l f) (r : Reserve p l)
    (ha : p.a = a) (hμ : p.μ = μ) (ht : p.T = T) (hh : p.h = h)
    (hr : p.r₀ = r₀) (hω : p.ω = ω) (hn : p.n₇ = n₇)
    {P : Icc a 0 → ℝ → profile F.ε → ℂ}
    (hg : SourceCutoff.Mass (charge l G) (epsilon l/64))
    (hsol : ∃ U, Solution F l μ T h r₀ ω a n₇ lam p.ρ G P U) :
    Initial p lam (read (F := F) (p := p) (P ∘ align ha)) := by
  subst a μ T h r₀ ω n₇
  exact exterior_residual r m.Q m.L hg hsol

end Alignment

section Actual

variable {D : LateData α C c₁ lo m l}
    {B : Icc (start D) 0 → Coeff F} {x : ℝ → ℤ → SourceTail.J F 1}
    {G : Majorant} {g : ℤ → ℝ}

def physical (D : LateData α C c₁ lo m l) (hs : p.a = start D)
    (d : Input (Icc D.t₀ D.T)) (B : Icc (start D) 0 → Coeff F)
    (x : ℝ → ℤ → SourceTail.J F 1) :=
  full d (back D ∘ align hs) (B ∘ align hs) (initial D hs B x)

theorem physical_zero (D : LateData α C c₁ lo m l) (hs : p.a = start D)
    (d : Input (Icc D.t₀ D.T))
    {B : Icc (start D) 0 → Coeff F}
    (h : StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g) :
    let W := StripSourceResidual.travel F D x
    physical D hs d B x 0 =
      read (F := F) (p := p) (r6 d (back D) B W ∘ align hs) +
      read (F := F) (p := p) (r7 d (back D) B W ∘ align hs) := by
  intro W
  exact zero_split d (back D ∘ align hs) (B ∘ align hs) (W ∘ align hs)
    (fun s => h.real (align hs s))

theorem physical_sub (D : LateData α C c₁ lo m l) (hs : p.a = start D)
    (d : Input (Icc D.t₀ D.T)) (B : Icc (start D) 0 → Coeff F)
    (x : ℝ → ℤ → SourceTail.J F 1) (u v : Space F p) :
    physical D hs d B x u - physical D hs d B x v =
      read (F := F) (p := p)
        (difference d (back D ∘ align hs) (initial D hs B x) u v) :=
  subtract d (back D ∘ align hs) (B ∘ align hs) (initial D hs B x) u v

/-- The same physical exterior supplies the initial source splitting
and the Lipschitz bound at every pair of points of the contraction ball.
The threshold is independent of the choice of late data. -/
theorem actual (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀) (h₀ : c₀ ≤ c₁/16)
    (hA : 0 ≤ A) (hB : 0 ≤ Cb) (F : Front) (hi Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ hi → Matching p l D.f →
    Physical p c₀ D.f Λ n₆ n₇ (dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    let d := D.input hα ha hC hm hlo hΞ
    ∀ R : Potential F p, R.exterior = physical D hs d B x →
      Potential.Exterior p (dilation D) R := by
  filter_upwards [SourceCutoffPrice.reserve,
    StripSourceResidual.exterior_residuals hα ha hC hm hlo hc₁ h₀ hA hB,
    StripSourceTransfer.actual hα ha hC hm hlo hc₁ hc hB F hi Λ A n₆ n₇]
    with l hr h₁ h₂
  obtain ⟨hΞ,hr₀⟩ := h₁
  obtain ⟨_,hd⟩ := h₂
  refine ⟨hΞ,?_⟩
  intro D p hs shear B x G g hf hp w H d R hR
  have r := hr p hp.Q hp.L
  constructor
  · obtain ⟨hμ,ht,hh,hb,hω⟩ := clock hp w
    obtain ⟨h₆,h₇,_,g₆,g₇⟩ := hr₀ H
    refine ⟨_,_,?_,adapted hp r hs hμ ht hh hb hω w.seven h₆ g₆,
      adapted hp r hs hμ ht hh hb hω w.seven h₇ g₇⟩
    rw [hR]
    exact physical_zero D hs d H
  · intro u v hu hv
    obtain ⟨hM,U,hU,_⟩ := hd D hs hf hp w H u v hu hv
    rw [hR,physical_sub]
    exact exterior_difference r hp.Q hp.L (norm_nonneg _) hM ⟨U,hU⟩

end Actual
end Gsqg.LateSourceExterior
