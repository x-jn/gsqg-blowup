module

public import Gsqg.AssignedFixed
public import Gsqg.ComparisonAssembly
public import Gsqg.PredictionInduction

@[expose] public section

/-!
# Physical successor test in the induction of §6.22

At the same fixed datum, the preceding matrix tests first recover the
old-strip widths and the actual matrix. This deactivates the exterior
projection. The assigned solution of S now yields the physical recurrence
and both matrix tests for the new strip, including the closed plateau.
-/

noncomputable section
namespace Gsqg.ComparisonTests
open Set Real Filter StripSource StripSpace StripSpace.Parameters OldWidths
open MovingFrame StripMatrix StripMap Outer PredictionWidths

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000 in
/-- The exterior class threshold precedes the choice of strip exponents.
The strip, the auxiliary matrix and the initial datum are the assigned
ones, and no estimate on the projected successor is an input. -/
theorem successor {α γ Cρ : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (heven : ∀ t, ρ (-t) = ρ t)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CV d c C ζ Cw B τ : ℝ},
    C₀ ≤ CV → 0 < d → 1 ≤ C → 0 < ζ → 0 ≤ Cw →
    ∀ CN : ℝ, 0 ≤ B → ∀ (hτ : 0 ≤ τ) (hτ' : τ ≤ 1),
      ∀ᶠ b : ℝ in atTop, ∀ (hlog : 8 ≤ log b) (hb : 0 < b)
      {a : Parameters}, a.α = α → a.c = ζ → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ {o : Outputs a c C} (_ : Ready a c C) {x : a.enlarge.space}, Matches o x →
    ∀ {v : Family a.enlarge (b^40)} (P : ℕ → Prediction a.enlarge (b^40))
      (ha : 0 < a.α) (h₁ : a.α < 1) (hdata : StripData.Conclusions a.enlarge) (hT : 0 ≤ b^40),
    let F := fun i ↦ (P i).frame v i ha h₁ hdata hT x
    (∀ i, M1 c C b i (F i)) →
    (∀ i t, t ∈ Icc 0 (b^40) → (F i).g t / 2 ≤ (F (i+1)).g t) →
    (∀ i, o.stretch x i = (F i).g (b^40)) →
    ∀ n : ℕ, (∀ i ≤ n, ∀ t : Icc (0:ℝ) (b^40),
      (P i).radius.val (x,t) = γ * physicalWidth F a.δ t i) →
    (∀ i ≤ n, (P i).Tests v i ha h₁ hdata x) →
    ∀ (A : C(a.enlarge.space × Icc (0:ℝ) (b^40),Mat)) (hA : ∀ z, traceless (A z))
      (r : Radius a.enlarge (b^40)) (U : ℝ → Mat),
    let H := Scales.H b (n+1)
    let L := Scales.L b (n+1)
    let Q := PredictionRate.predicted (F n) (TimeChange.speed a.α H (b^40) (F n).g) U
    P (n+1) = (P n).successor v n ha h₁ hdata hT H A hA r (start b τ hlog hb hτ hτ' (n+1))
      (tolerance b (n+1)) (budget b (n+1)) →
    (∀ t : Icc (0:ℝ) (b^40), U t = A (x,t)) →
    (∀ t : Icc (0:ℝ) (b^40), r.val (x,t) = γ * (F n).δ (a.width n) t) →
    (∀ s ∈ Scales.window b τ (n+1), ∀ t ∈ Scales.window b τ (n+1),
      ‖Q s-Q t‖ ≤ B*H^2*(L⁻¹)^78*|s-t|) →
    ∀ {G : AssignedExterior.Geometry ((P n).frame v n ha h₁ hdata hT) n C γ}
      (E : ComparisonAssembly.Exterior G v ρ CV Cw) {W : Path},
    ComparisonAssembly.Strip E x (o.later x n) W →
    (∀ t : Icc (0:ℝ) (b^40), A (x,t) = fderiv ℝ (Kernel.convolve
      (VelocityPhysical.cutoff a.α ρ (ComparisonAssembly.cutoffLength a.α b Cw n)) (W t)) 0) →
    (P (n+1)).Tests v (n+1) ha h₁ hdata x ∧
      ∀ t : Icc (0:ℝ) (b^40),
        (∀ z : Point, Transport.square z ≤ (2 * (P (n+1)).radius.val (x,t))^2 →
          v.strip (n+1) (x,t) z = 1) ∧
        operator ((P (n+1)).projected v (n+1) ha h₁ hdata x) t =
          StripMatrix.matrix v (n+1) (P (n+1)).radius (x,t) := by
  obtain ⟨C₀,hC₀,hfix⟩ := AssignedFixed.inactive hα h1 hc heven hγ
  obtain ⟨K,hK,hu⟩ := ComparisonSplit.uniform hα h1 hc
  obtain ⟨As,_,hlater⟩ := PredictionInduction.later hα h1 hc heven
  refine ⟨C₀,hC₀,?_⟩
  intro CV d c C ζ Cw B τ hCV hd hC hζ hCw CN hB hτ hτ'
  have hCM : 0 ≤ Cw+6 := by linarith
  have hAold : 0 ≤ 2*(γ/2)^(-α) := by positivity
  have hv : 0 ≤ CV := zero_le_one.trans (hC₀.trans hCV)
  filter_upwards [hfix hCM hζ hC, OldWidths.projected (c := c) hα h1 hγ (by linarith) hd hC CN,
    ComparisonAssembly.uniform hα h1 hζ (zero_le_one.trans hC) hAold hc hC hγ hγ' hCw hv hK.le As,
    hlater (c := c) hγ (by linarith) hd hC hζ hCw CN hB hτ hτ' hu]
    with b hi hproj hbuild htest
  intro hlog hb a he hac hL N lam hN hN' hlam hδ o hr x hx v P ha h₁ hdata hT F
    hM hstep hstretch n hR hold A hA r U H L Q hnext hU hr' hdiff G E W s hP
  have hsp := hproj (a := a) he hL hN hN' hlam hδ hr hx P ha h₁ hdata hT
    hM hstep hstretch n hR hold
  have hfixed := hi hCV (a := a.enlarge) he hac hdata (G := G) E hsp (hM n).grow.2
  have hmatch := ComparisonAssembly.from_matches (Y := F n) hr hx hL (hstretch n)
  obtain ⟨i⟩ := hbuild (a := a.enlarge) he hac hdata (G := G) E hfixed hmatch s hsp
  have hsuccess := htest hlog hb (a := a) he hac hL hN hN' hlam hδ hr hx P ha h₁ hdata hT
    hM hstep hstretch n hR hold A hA r U hnext hU hr' hdiff i hP
  refine ⟨hsuccess,?_⟩
  intro t
  refine ⟨?_,PredictionInduction.inactive (P := P) hsuccess t⟩
  intro z hz
  have hu' : ComparisonSplit.Uniform a.enlarge.α ρ K := by
    rw [show a.enlarge.α = α from he]
    exact hu
  have hlast : (P (n+1)).radius.val (x,t) = γ * (F n).δ (a.enlarge.width n) t :=
    (congrArg (fun p : Prediction a.enlarge (b^40) => p.radius.val (x,t)) hnext).trans (hr' t)
  apply i.plateau_closed hu' t z
  rw [← hlast]
  exact (Real.sqrt_le_sqrt hz).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) ((P (n+1)).radius.pos _).le))

end Gsqg.ComparisonTests
