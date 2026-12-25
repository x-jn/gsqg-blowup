module

public import Gsqg.LateExpansion
public import Gsqg.LateQuadraticLimit
public import Gsqg.LateLinearSynthesis
public import Gsqg.LateFrozenPotential

@[expose] public section

/-!
# Recovery of the internal wave sources in physical space (§5.9)

The linear potential is computed at the current pair of wave modes.
The nonlinear subtraction uses the frozen first mode and the same
tail, and its clock factor is identical to that of the frozen symbol.
All identities are for the unprojected potentials.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.LateWaveEquation

open Weighted (Front both)
open VerticalJet (Jet domain)
open GraphIncrement (profile)
open LateSpace (Params Space J)
open LateQuadraticLimit (Input Small backward backward_ae)
open LateLinearPotential (Follows Matches)
open LateExpansion (Inverse first higher)
open SlowProjection (front)
open WaveVarying (modes ell)
open StripWaveAssembly (mode)
open StripWaveTail (coeff)
open StripWave (mu)
open WaveAssembly (seed)
open SourceTailInitial (output frozen)
open TimeChange (clock physical)
open StarProduct (synth)
open Mixed (mixed assemble)

set_option maxRecDepth 16000
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000

variable {F : Front} {p : Params} {α d L f N K D Λ S T a : ℝ}
  {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K D (WaveAssembly.pair F ha h1 f)}
  {u : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {ν phys : ℝ → ℝ} {Y G : LevelGraph.Point → ℝ}
  {w : WaveTrace.Strip S p.Q Λ f}
  {Y₀ E₀ H₀ A₀ : Input p.I F.ε} {z : Space F p}
  {e : ℝ → J F} {s : Icc p.a 0} {t : ℝ}

def correction (z : Space F p) : Input p.I F.ε :=
  (LateSynthesis.integrable z).toL1 (LateSynthesis.U z)

theorem row {l h : ℝ → J F}
    (hl : ∀ᵐ k ∂mixed, backward (I := p.I) F E₀ k (p.clamp s) = l k)
    (hh : ∀ᵐ k ∂mixed, backward (I := p.I) F H₀ k (p.clamp s) = h k) :
    (fun k => (Y₀+E₀+H₀+correction z) k (p.clamp s)) =ᵐ[mixed]
      (fun k => Y₀ k (p.clamp s)) + (fun k => front F 1 (l k)) +
        (fun k => front F 1 (h k)) + LateSynthesis.row z s := by
  filter_upwards [Lp.coeFn_add (Y₀+E₀+H₀) (correction z),
    Lp.coeFn_add (Y₀+E₀) H₀,Lp.coeFn_add Y₀ E₀,
    backward_ae F E₀,backward_ae F H₀,hl,hh,(LateSynthesis.integrable z).coeFn_toL1]
    with k h₁ h₂ h₃ hl' hh' hk hm hz
  simp only [h₁,h₂,h₃,Pi.add_apply,add_apply]
  rw [← hk,← hm,hl',hh',LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,correction,hz,LateSynthesis.row_clamp]

def D₁ (F : Front) (α d : ℝ) (lam : ℝ → ℝ) (e : ℝ → J F)
    (s x : ℝ) (y : both F) :=
  ∫ k, first F α d (lam s) x y (fun r => front F 1 (modes e s r)) k ∂mixed

def D₂ (F : Front) (α d L f : ℝ) (lam : ℝ → ℝ)
    (u : ℕ → ℤ → Jet (both F) 2) (s x : ℝ) (y : both F) :=
  ∫ k, first F α d (lam s) x y (fun r => front F 1 (mode L f u s r)) k ∂mixed

theorem linear (hd : 8 ≤ d) (h : StripWaveAssembly.Frozen u N)
    (hL : 1 ≤ L) (hc : clock T ν t = s)
    (hκ : Follows p (LateSymbolLimit.clock w) w.κ)
    (he' : Matches p (backward (I := p.I) F E₀) e)
    (ht' : LateFrozenPotential.Matches p (backward (I := p.I) F H₀) u)
    (x : ℝ) (y : both F) :
    (LateLinearPotential.field p (LateLinearPotential.linear ha h1 hd w.data.frequency
       le_rfl (LateSymbolLimit.clock w) (backward (I := p.I) F E₀) (backward (I := p.I) F H₀)) s x y).re =
      ((D₁ F α d w.κ e s x y).re - LateLeadingPiece.potential e α w.κ w.B T ν ((t,x),y) -
       w.B s * y * (ell e s x y).re) + (D₂ F α d L f w.κ (coeff u) s x y).re -
        ((f/w.κ s) • output (frozen u s) x y).re := by
  have hp := w.data.frequency.trans_le ((LateSymbolLimit.clock w).property (p.clamp s))
  rw [hκ s] at hp
  have hX := (LateLinearSynthesis.synthesis ha h1 hd w.data.frequency he
    hκ he' w.B T ν t s hc hp.le x y).2
  have hY := (LateFrozenPotential.moving_linear h hL hd s.property.2 hp x y).2
  rw [LateFrozenPotential.linear h hd w.data.frequency le_rfl
    (LateSymbolLimit.clock w) (backward (I := p.I) F E₀) (backward (I := p.I) F H₀) hκ ht',
    Pi.add_apply,Pi.add_apply,Pi.add_apply,hX,SourceTailInitial.third,hY]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,Complex.mul_im,zero_mul,mul_zero,sub_zero,
    add_zero,D₁,D₂,LateLinearSynthesis.finiteRow,first]
  ring

theorem quadratic (hd : 8 ≤ d) (h : StripWaveAssembly.Frozen u N)
    (hL : 1 ≤ L) (hc : clock T ν t = s)
    (hκ : Follows p (LateSymbolLimit.clock w) w.κ)
    (he' : Matches p (backward (I := p.I) F E₀) e)
    (ht' : LateFrozenPotential.Matches p (backward (I := p.I) F H₀) u)
    (hp : phys t = w.κ s)
    (hG : Inverse F t G (fun k => (Y₀+E₀+H₀+correction z) k (p.clamp s)))
    (hY : Inverse F t Y (fun k => Y₀ k (p.clamp s)))
    {r C M : ℝ} (hr : 0 < r) (hb : LateRadiusLimit.Analytic r C Y₀)
    (hz : LateRadiusLimit.Analytic r M (Y₀+E₀+H₀+correction z))
    (hs : Small (LateSymbolLimit.clock w).val Y₀)
    (hu : Small (LateSymbolLimit.clock w).val (Y₀+E₀+H₀+correction z))
    (hA : SourceTailPotential.Absolute u s)
    (hv : ∀ᵐ k ∂mixed, A₀ k (p.clamp s) =
      front F 1 (assemble 0 (StripWaveEquation.input u s) k)) (x : ℝ) (y : both F) :
    (LateQuadraticLimit.expression F α d w (Y₀+E₀+H₀+correction z)
      Y₀ A₀ x (p.clamp s) y).re =
      LevelGraph.graphOp (LevelVelocity.Gd GevreyBump.ρ α d) (Weighted.p F) phys G t x y -
      LevelGraph.graphOp (LevelVelocity.Gd GevreyBump.ρ α d) (Weighted.p F) phys Y t x y -
      (D₁ F α d w.κ e s x y).re - (D₂ F α d L f w.κ (coeff u) s x y).re -
      (LateCorrectionDerivative.linear α d w.κ z s x y).re -
      ((f/w.κ s) • output (assemble 0 (StripWaveEquation.nonlinear u s)) x y).re := by
  let A := LateSymbolLimit.clock w
  let Z := (Y₀+E₀+H₀+correction z)
  have lo (j : p.I) : 0 ≤ A.val j := w.data.frequency.le.trans (A.property j)
  have l : A.val (p.clamp s) = phys t := (hκ s).trans hp.symm
  have lp : 0 < w.κ s := (w.data.frequency.trans_le (A.property (p.clamp s))).trans_eq (hκ s)
  have h₀ := LateExpansion.small hr hz lo hu (p.clamp s)
  have h₁ := LateExpansion.small hr hb lo hs (p.clamp s)
  rw [l] at h₀ h₁
  have h₂ := (LateLinearSynthesis.synthesis ha h1 hd w.data.frequency he
    hκ he' w.B T ν t s hc lp.le x y).1
  have h₃ := (LateFrozenPotential.moving_linear h hL hd s.property.2 lp x y).1
  have hi := (EarlySpectral.evaluated (L1.integrable_coeFn Z) (p.clamp s)).1
  have hj := (EarlySpectral.evaluated (L1.integrable_coeFn Y₀) (p.clamp s)).1
  have hrow := row (p := p) (Y₀ := Y₀) (E₀ := E₀) (H₀ := H₀) (z := z) (s := s)
    (l := modes e s) (h := mode L f (coeff u) s) (he' s) (ht' s)
  have hdiff := LateExpansion.difference (phys := phys) (t := t) he ha h1 hd (lp.le.trans_eq hp.symm)
    hi hj h₀ h₁ hG hY hrow x y (by rw [hp]; exact h₂) (by rw [hp]; exact h₃)
  have hf := LateFrozenPotential.nonlinear h hA
    (V := fun k => A₀ k (p.clamp s)) hv x y
  have hdif' := congrArg Complex.re hdiff
  rw [hp] at hdif'
  change (higher F α d (A.val (p.clamp s)) x y (fun k => Z k (p.clamp s)) -
    higher F α d (A.val (p.clamp s)) x y (fun k => Y₀ k (p.clamp s)) -
    ((f / A.val (p.clamp s) : ℝ) : ℂ) *
      (∑' j, KernelExpansion.form mixed α (HeatKernel.coefficient α) (fun _ => 1)
        (GraphFront.signed F) f x y (fun k => A₀ k (p.clamp s)) j)).re = _
  rw [l,hp,← hf,Complex.sub_re,← Complex.real_smul,hdif']
  simp only [Complex.sub_re,Complex.ofReal_re]
  rfl


end Gsqg.LateWaveEquation
