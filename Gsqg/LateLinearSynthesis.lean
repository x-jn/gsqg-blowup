module

public import Gsqg.LateLinearPotential
public import Gsqg.LateLeadingPiece
public import Gsqg.SourceTailPotential

@[expose] public section

/-! # Recovering the physical potential of the fundamental modes

All Fourier identities are for the mixed measure. In the full
symbol we separate the current shear, so that the potential from
the linear equation and the transport correction use the same modes.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateLinearSynthesis

open Weighted (Front both)
open LateSpace (Params J)
open LateLinearPotential (Matches Follows field first_cut)
open LateSymbolLimit (Scale Space waveCut)
open LateExteriorBounds (sample sample_integrable)
open WaveVarying (modes ell)
open StarProduct (synth)
open Mixed (mixed)
open Multilinear (phase)
open KernelAssembly (finiteSymbol)
open KernelInfinity (coeff)
open VerticalJet (coordCLM domain)
open GraphIncrement (profile)
open GraphFront (signed)
open SlowProjection (front)
open GevreyBump (ρ)
open TimeChange (clock)

set_option maxHeartbeats 820000
set_option maxRecDepth 5500

variable {F : Front} {p : Params} {α d lo : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hlo : 0 < lo) (he : F.ε ≤ 1/10)

theorem coordinate {v : ℝ → J F} (h : Integrable v mixed) (x : ℝ) (y : both F) :
    let C := fun k => phase (k*x) * coordCLM _ 1 0 y (v k)
    Integrable C mixed ∧ (∫ k, C k ∂mixed) = coordCLM _ 1 0 y (synth mixed v x) := by
  intro C
  let L := coordCLM (both F) 1 0 y
  have e : C = fun k => Complex.exp (↑(k*x) * Complex.I) • L (v k) := by
    funext k
    simp only [C,L,phase,smul_eq_mul,mul_comm Complex.I]
  rw [e]
  exact ⟨Push.integrable_phase (S := fun k => k) (L.integrable_comp h) measurable_id x,
    StarProduct.synth_map L h x⟩

def finiteRow (F : Front) (α d l x : ℝ) (y : both F) (v : ℝ → J F) (k : ℝ) :=
  phase (k*x) * finiteSymbol ρ d α (coeff α) (signed F) (domain F.ε)
    (l*k) y (profile (front F 1 (v k)))

include he in
theorem finite {v : ℝ → J F} {l : ℝ}
    (h : Integrable (fun k => SlowSymbol.symbol ha h1 hd F 1 (l*k) (v k)) mixed)
    (x : ℝ) (y : both F) :
    Integrable (finiteRow F α d l x y v) mixed ∧
      (∫ k, finiteRow F α d l x y v k ∂mixed) =
        coordCLM _ 1 0 y (synth mixed (fun k => SlowSymbol.symbol ha h1 hd F 1 (l*k) (v k)) x) := by
  unfold finiteRow
  simpa only [VerticalJet.coordCLM_apply,
    SlowProjection.symbol_formula F 1 he ha h1 hd] using coordinate h x y

theorem full (B l k : ℝ) (y : both F) (v : J F) :
    coordCLM _ 1 0 y (SourceCutoff.full ha h1 F (l*k) v) =
      StripWave.linearSymbol F α |l*k| B v y +
      (B : ℂ) * (y : ℂ) * GraphEnergy.toFun F 1 v y := by
  have h := SourceTailPotential.full_eval ha h1 (l*k) v y.property
  rw [WaveKernel.value,Compactness.rep_of_mem _ y.property] at h
  rw [VerticalJet.coordCLM_apply,h]
  simp only [StripWave.linearSymbol,Complex.ofReal_add,Complex.ofReal_mul,
    zero_mul,add_zero]
  ring

include he in
theorem split (l B x k : ℝ) (y : both F) (v : ℝ → J F) :
    let P := phase (k*x)
    let W := v k
    let Y := (B : ℂ) * (y : ℂ)
    finiteRow F α d l x y v k =
      P * coordCLM _ 1 0 y (SourceCutoff.discrepancy ha h1 hd F (l*k) W) +
      P * StripWave.linearSymbol F α |l*k| B W y +
      Y * (GraphEnergy.toFun F 1 W y * Complex.exp (Complex.I * k * x)) := by
  intro P W Y
  have hF : finiteRow F α d l x y v k =
      P * coordCLM _ 1 0 y (SlowSymbol.symbol ha h1 hd F 1 (l*k) W) := by
    rw [VerticalJet.coordCLM_apply,SlowProjection.symbol_formula F 1 he ha h1 hd]
    rfl
  have hP : P = Complex.exp (Complex.I * k * x) := by
    rw [show P = Complex.exp (Complex.I * ↑(k*x)) from rfl,Complex.ofReal_mul,mul_assoc]
  rw [hF,SourceCutoff.discrepancy,sub_apply,map_sub,full ha h1 B,hP]
  unfold Y
  ring

variable {a : Scale p.I lo} {U : Space p.I (J F)} {lam : ℝ → ℝ} {z : ℝ → J F}

include he in
/-- Exact contribution of the fundamental wave at the physical time r.
The factor in the correction is the Lipschitz shear used by the
selected equation, evaluated on the very same clock. -/
theorem synthesis (hs : Follows p a lam) (hu : Matches p U z)
    (B : ℝ → ℝ) (T : ℝ) (ν : ℝ → ℝ) (r : ℝ) (t : Icc p.a 0)
    (ht : clock T ν r = t.val) (hl : 0 ≤ lam t) (x : ℝ) (y : both F) :
    Integrable (finiteRow F α d (lam t) x y (modes z t)) mixed ∧
    field p ((waveCut ha h1 hd F hlo).act a U) t x y =
      (∫ k, finiteRow F α d (lam t) x y (modes z t) k ∂mixed) -
      (LateLeadingPiece.potential z α lam B T ν ((r,x),y) : ℂ) -
      (B t : ℂ) * (y : ℂ) * ell z t x y := by
  let A := (waveCut ha h1 hd F hlo).act a U
  let P (k : ℝ) := phase (k*x) * coordCLM _ 1 0 y (sample p A k t)
  let Q (k : ℝ) := phase (k*x) *
      StripWave.linearSymbol F α |lam t*k| (B t) (modes z t k) y
  let D (k : ℝ) := GraphEnergy.toFun F 1 (modes z t k) y *
      Complex.exp (Complex.I * k * x)
  let R := (B t : ℂ) * (y : ℂ)
  have hP : Integrable P mixed ∧ (∫ k, P k ∂mixed) = field p A t x y :=
    coordinate (sample_integrable (p := p) A t) x y
  have hQ : Integrable Q mixed ∧ (∫ k, Q k ∂mixed) =
      (LateLeadingPiece.potential z α lam B T ν ((r,x),y) : ℂ) := by
    simpa only [ht] using LateLeadingPiece.potential_synth z α lam B T ν r x y.val
      (by rwa [ht])
  have hD : Integrable D mixed ∧ (∫ k, D k ∂mixed) = ell z t x y :=
    WaveVarying.reconstruct z t x y
  have hA : finiteRow F α d (lam t) x y (modes z t) =ᵐ[mixed]
      fun k => (P k + Q k) + R * D k := by
    filter_upwards [first_cut ha h1 hd hlo hs hu t] with k hk
    rw [split ha h1 hd he (lam t) (B t) x k y]
    dsimp only [P,A]
    rw [hk]
  have hR := hD.1.const_mul R
  refine ⟨((hP.1.add hQ.1).add hR).congr hA.symm,?_⟩
  have hPQ : Integrable (fun k => P k + Q k) mixed := hP.1.add hQ.1
  rw [integral_congr_ae hA,integral_add hPQ hR,integral_add hP.1 hQ.1,
    integral_const_mul,hP.2,hQ.2,hD.2]
  change field p A t x y = field p A t x y + _ + R * ell z t x y -
    _ - R * ell z t x y
  rw [add_right_comm,add_sub_cancel_right,add_sub_cancel_right]

end Gsqg.LateLinearSynthesis
