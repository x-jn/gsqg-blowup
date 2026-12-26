module

public import Gsqg.LateSourceExterior
public import Gsqg.Plane.RealStrip.LateSourceExterior.Transfer

@[expose] public section

/-!
# Full exterior potential in the physical source, Lemma 5.8

Both residual estimates and the difference estimate use one potential,
evaluated with the same inverse clock before removing the output atom.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.LateSourceExterior

open Weighted (Front)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space)
open Gsqg.LateSourcePhysical (read)
open StripTimes (nextScale q epsilon)
open ModeLeibniz (profile)
open StripSourceSix (Input LateData)
open StripSourceAverage (Majorant value)
open StripSourceResidual (Solution charge start back dilation r6 r7)
open Gsqg.Plane.RealStrip.StripSourceTransfer (Coeff Span align initial displaced difference)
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
    filter_upwards [Correction.raw_sub (0 : Space F p) 0] with k hk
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

export Gsqg.LateSourceExterior (clock adapted)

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

end Actual
end Gsqg.Plane.RealStrip.LateSourceExterior
