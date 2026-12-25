module

public import Gsqg.FirstRemainder
public import Gsqg.StripWaveEquation
public import Gsqg.LevelVelocity

@[expose] public section

/-!
# Horizontal synthesis for the first strip (st:levper)

The integer index j represents the frequency j/N. The derivative series
is controlled directly by the summable time derivative of the solution.
To recover the undifferentiated series, the price N is harmless at a
fixed scale. The potentially nonzero constant in the stream is retained.
-/

noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.FirstGraphEquation

open Weighted (Front both)
open FirstRemainder (Scale)
open FirstLinear (freq)
open FirstMass (Family)
open VerticalJet (Jet)
open Multilinear (phase norm_phase)
open StripWave (evalJet evalJet_apply linearSymbol)

variable {F : Front} {α : ℝ}

/-- Synthesis of the nth horizontal derivative in the x variable. -/
def graph (s : Scale) (n : ℕ) (u : Family F) (t x : ℝ) : Jet (both F) 1 :=
  ∑' j, (phase (freq s.m j*x) * (Complex.I * (freq s.m j : ℂ))^n) • u j t

def du (s : Scale) (ha : 0 < α) (h1 : α < 1) (u G : Family F) : Family F :=
  fun j t => WaveResolvent.linear F ha h1 1 (s.l * freq s.m j) (u j t) +
    (Complex.I * ((s.l * freq s.m j : ℝ) : ℂ)) • G j t

def Z (s : Scale) (u : Family F) (z : LevelGraph.Point) : ℝ :=
  (evalJet F 1 z.2 (graph s 0 u z.1.1 z.1.2)).re

def symbol (s : Scale) (α : ℝ) (u G : Family F) (t y : ℝ) (j : ℤ) : ℂ :=
  linearSymbol F α |s.l * freq s.m j| 0 (u j t) y + evalJet F 1 y (G j t)

def potential (s : Scale) (α : ℝ) (u G : Family F) (t y x : ℝ) : ℂ :=
  ∑' j, phase (freq s.m j*x) * symbol s α u G t y j

variable {s : Scale} {u G : Family F} {ha : 0 < α} {h1 : α < 1} {t y : ℝ}

theorem eval_smul (hy : y ∈ both F) (a : ℂ) (v : Jet (both F) 1) :
    evalJet F 1 y (a • v) = a * evalJet F 1 y v := by
  rw [evalJet_apply,evalJet_apply,GraphEnergy.toFun,GraphEnergy.toFun,
    Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,map_smul]
  rfl

theorem eval_du (hy : y ∈ both F) (j : ℤ) :
    evalJet F 1 y (du s ha h1 u G j t) =
      Complex.I * ((s.l * freq s.m j : ℝ) : ℂ) * symbol s α u G t y j := by
  rw [du,map_add,StripWaveEquation.linear_eval (ha := ha) (h1 := h1) _ hy,
    eval_smul hy,symbol,mul_add]

theorem eval_graph (hy : y ∈ both F) (hu : Summable fun j => ‖u j t‖) (x : ℝ) :
    evalJet F 1 y (graph s 0 u t x) =
      ∑' j, phase (freq s.m j*x) * evalJet F 1 y (u j t) := by
  have hs : Summable (fun j => phase (freq s.m j*x) • u j t) :=
    hu.of_norm_bounded (by intro j; rw [norm_smul,norm_phase,one_mul])
  simp only [graph,pow_zero,mul_one]
  rw [(evalJet F 1 y).map_tsum hs]
  exact tsum_congr fun j => eval_smul hy _ _

theorem summable_symbol (hy : y ∈ both F)
    (hd : Summable fun j => ‖du s ha h1 u G j t‖) :
    Summable fun j => ‖symbol s α u G t y j‖ := by
  apply StripWaveEquation.summable_of_derivative
  have hl := s.weight
  have hm := s.grid
  have he : Summable (fun j => ‖evalJet F 1 y (du s ha h1 u G j t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => (evalJet F 1 y).le_opNorm _) (hd.mul_left _)
  apply (he.mul_left ((s.m:ℝ)/s.l)).congr
  intro j
  rw [eval_du hy, norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos hl,freq,abs_div,abs_of_pos (by positivity : 0 < (s.m:ℝ)),
    norm_mul,Complex.norm_intCast]
  field_simp

theorem phase_deriv (k x : ℝ) :
    HasDerivAt (fun z => phase (k*z)) (phase (k*x) * (Complex.I * k)) x := by
  have h := (((hasDerivAt_id' x).const_mul k).ofReal_comp.const_mul Complex.I).cexp
  simpa only [mul_one,phase] using h

theorem horizontal (hy : y ∈ both F) (hd : Summable fun j => ‖du s ha h1 u G j t‖)
    (x : ℝ) :
    HasDerivAt (potential s α u G t y)
      ((s.l:ℂ)⁻¹ * evalJet F 1 y (graph s 0 (du s ha h1 u G) t x)) x := by
  rw [eval_graph hy hd,← tsum_mul_left]
  refine hasDerivAt_tsum
    (g := fun j z => phase (freq s.m j*z) * symbol s α u G t y j)
    (g' := fun j z => (s.l:ℂ)⁻¹ * (phase (freq s.m j*z) * evalJet F 1 y (du s ha h1 u G j t)))
    (hd.mul_left (‖(s.l:ℂ)⁻¹‖ * ‖evalJet F 1 y‖)) ?_ ?_ (y₀ := 0) ?_ x
  · intro j z
    have hl : (s.l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.weight.ne'
    convert (phase_deriv (freq s.m j) z).mul_const (symbol s α u G t y j) using 1
    rw [eval_du hy,Complex.ofReal_mul]
    field_simp
  · intro j z
    rw [norm_mul,norm_mul,norm_phase,one_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((evalJet F 1 y).le_opNorm _) (norm_nonneg _)
  · exact (summable_symbol hy hd).of_norm_bounded
      (by intro j; rw [norm_mul,norm_phase,one_mul])

theorem equation {d : ℝ} {Ψ : ℝ → Point → ℝ}
    (hd : ∀ t ∈ s.I, Summable fun j => ‖du s ha h1 u G j t‖)
    (htime : ∀ t ∈ s.I, ∀ x, HasDerivWithinAt (fun r => graph s 0 u r x)
      (graph s 0 (du s ha h1 u G) t x) s.I t)
    (hid : ∀ t ∈ s.I, ∀ y ∈ both F, ∃ c : ℝ, ∀ x,
      LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d) (Weighted.p F)
        (fun _ => s.l) (Z s u) 1 0 (Ψ t) t y x = (potential s α u G t y x).re + c) :
    ∀ t ∈ s.I, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => Z s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d)
          (Weighted.p F) (fun _ => s.l) (Z s u) 1 0 (Ψ t) t y) x) s.I t := by
  intro t ht x y hy
  rw [← LevelVelocity.both_eq F] at hy
  obtain ⟨c,hc⟩ := hid t ht y hy
  have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (horizontal hy (hd t ht) x)
  change HasDerivAt (fun r => (potential s α u G t y r).re) _ x at hp
  rw [funext hc,(hp.add_const c).deriv]
  change HasDerivWithinAt _ (s.l * ((s.l:ℂ)⁻¹ *
    evalJet F 1 y (graph s 0 (du s ha h1 u G) t x)).re) _ _
  rw [← Complex.ofReal_inv,Complex.re_ofReal_mul,mul_inv_cancel_left₀ s.weight.ne']
  exact (Complex.reCLM.comp (evalJet F 1 y)).hasFDerivAt.comp_hasDerivWithinAt t
    (htime t ht x)

end Gsqg.FirstGraphEquation
