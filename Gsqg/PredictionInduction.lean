module

public import Gsqg.PredictionWidths
public import Gsqg.ComparisonData
public import Gsqg.StripSelf

@[expose] public section

/-!
# The inductive matrix test of Lemma 6.22

Work at the same fixed datum throughout, including the predicted matrix,
the actual transport of the old strips and the auxiliary moment estimate.
The self term is estimated on the very rectangle used in the comparison
identity. No comparison with a true matrix at the next index is assumed.
-/

noncomputable section
namespace Gsqg.PredictionInduction
open Set Real Filter StripSource StripSpace StripSpace.Parameters OldWidths
open MovingFrame StripMatrix StripMap Outer PredictionWidths

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- Single physical induction step. The cost As is fixed by α and the
kernel cutoff, before the strip exponents and the initial scale. -/
theorem later {α Cρ : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (heven : ∀ t, ρ (-t) = ρ t) :
    ∃ As : ℝ, 0 < As ∧ ∀ {d c C ζ Cw B τ γ K : ℝ},
    0 < γ → γ ≤ 1/2 → 0 < d → 1 ≤ C → 0 < ζ → 0 ≤ Cw →
    ∀ CN : ℝ, 0 ≤ B → ∀ (hτ : 0 ≤ τ) (hτ' : τ ≤ 1), ComparisonSplit.Uniform α ρ K →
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
    ∀ {q₀ : Field} {W : Path} {V : Velocity},
    ComparisonData.Inputs v x (F n) n C γ Cw As K ρ q₀ W V →
    (∀ t : Icc (0:ℝ) (b^40), A (x,t) = fderiv ℝ (Kernel.convolve
      (VelocityPhysical.cutoff a.α ρ
        (Scales.D a.α b n / (100 * ComparisonScales.depth b Cw n))) (W t)) 0) →
    (P (n+1)).Tests v (n+1) ha h₁ hdata x := by
  obtain ⟨A₀,hA₀,hs⟩ := StripSelf.self_at_scales hα h1 hc heven
  refine ⟨A₀^2/3,by positivity,?_⟩
  intro d c C ζ Cw B τ γ K hγ hγ' hd hC hζ hCw CN hB hτ hτ' hu
  have hCM : 0 ≤ Cw+6 := by linarith
  have hAold : 0 ≤ 2*(γ/2)^(-α) := by positivity
  filter_upwards [PredictionWidths.later (c := c) hα h1 hγ hγ' hd hC CN hB hτ hτ',
    OldWidths.projected (c := c) hα h1 hγ (by linarith) hd hC CN,
    hs hCM hζ (zero_le_one.trans hC) hAold (show (0:ℝ) < 1/3 by norm_num)]
    with b htest hproj hself
  intro hlog hb a he hac hL N lam hN hN' hlam hδ o hr x hx v P ha h₁ hdata hT F
    hM hstep hstretch n hR hold A hA r U H L Q hnext hU hr' hdiff q₀ W V i hP
  subst α
  have hsp := hproj (a := a) rfl hL hN hN' hlam hδ hr hx P ha h₁ hdata hT hM hstep
    hstretch n hR hold
  refine htest hlog hb (a := a) rfl hL hN hN' hlam hδ hr hx P ha h₁ hdata hT hM hstep
    hstretch n hR hold A hA r U hnext hU hr' (i.plateau hu) hdiff ?_
  refine i.entries (A₀ := A₀) hu hc le_rfl ?_ r hr' ?_ A hP
  · intro t
    have hforward : i.align.B.forward (x,t) = (F n).A (a.width n) t := by
      rw [StripRegions.Rect.forward,i.align.width,i.align.axis]
      rfl
    exact (hself (a := a.enlarge) rfl hac hL hdata hsp t i.align.B
      (i.align.width t) hforward).third
  · intro t z hz hrad
    exact OldWidths.inherited hsp t r (hr' t) (by linarith) z hz hrad

section Physical

variable {a : Parameters} {b C γ Cw As K : ℝ} {ρ : ℝ → ℝ}
    {ha : 0 < a.α} {h₁ : a.α < 1} {hdata : StripData.Conclusions a}
    {v : Family a (b^40)} {P : ℕ → Prediction a (b^40)} {x : a.space}

/-- The two conclusions for every earlier index in the exact statement
of (I_j). The closed ball has twice the physical mask radius. -/
def Holds (v : Family a (b^40)) (P : ℕ → Prediction a (b^40)) (x : a.space)
    (ha : 0 < a.α) (h₁ : a.α < 1) (hdata : StripData.Conclusions a) (n : ℕ) : Prop :=
  ∀ j ≤ n, ∀ t : Icc (0:ℝ) (b^40),
    (∀ z : Point, Transport.square z ≤ (2 * (P j).radius.val (x,t))^2 →
      v.strip j (x,t) z = 1) ∧
    operator ((P j).projected v j ha h₁ hdata x) t = StripMatrix.matrix v j (P j).radius (x,t)

/-- Inactivity of the entrywise projection as an operator equality. -/
theorem inactive {n : ℕ} (h : (P n).Tests v n ha h₁ hdata x) (t : Icc (0:ℝ) (b^40)) :
    operator ((P n).projected v n ha h₁ hdata x) t = StripMatrix.matrix v n (P n).radius (x,t) := by
  rw [(P n).actual v n ha h₁ hdata x h t, StripMatrix.matrix,
    truncated_eq v n (P n).radius (x,t) (h.plateau t)]

theorem holds_first (h : (P 0).Tests v 0 ha h₁ hdata x)
    (hp : ∀ t : Icc (0:ℝ) (b^40), ∀ z : Point,
      Transport.square z ≤ (2 * (P 0).radius.val (x,t))^2 → v.strip 0 (x,t) z = 1) :
    Holds v P x ha h₁ hdata 0 := by
  intro j hj t
  obtain rfl := Nat.eq_zero_of_le_zero hj
  exact ⟨hp t,inactive (P := P) h t⟩

/-- Recover (I_j) without any loss in the radius. The same inputs as in
`later` furnish the boundary points as well. -/
theorem holds_step {n : ℕ} {M : ℝ → Mat} {F : Frame (b^40) M}
    {q₀ : Field} {W : Path} {V : Velocity}
    (h : Holds v P x ha h₁ hdata n)
    (htest : (P (n+1)).Tests v (n+1) ha h₁ hdata x)
    (hu : ComparisonSplit.Uniform a.α ρ K)
    (i : ComparisonData.Inputs v x F n C γ Cw As K ρ q₀ W V)
    (hr : ∀ t : Icc (0:ℝ) (b^40), (P (n+1)).radius.val (x,t) = γ * F.δ (a.width n) t) :
    Holds v P x ha h₁ hdata (n+1) := by
  intro j hj t
  rcases Nat.eq_or_lt_of_le hj with he|he
  · subst j
    refine ⟨?_,inactive (P := P) htest t⟩
    intro z hz
    apply i.plateau_closed hu t z
    rw [← hr t]
    exact (Real.sqrt_le_sqrt hz).trans_eq
      (Real.sqrt_sq (mul_nonneg (by norm_num) ((P (n+1)).radius.pos _).le))
  · exact h j (Nat.le_of_lt_succ he) t

end Physical

end Gsqg.PredictionInduction
