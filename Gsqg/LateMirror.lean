module

public import Gsqg.StripLinearHigh
public import Gsqg.GraphSymmetry
public import Gsqg.WaveSymmetry

@[expose] public section

/-!
# Reflection of the selected solution on the late strip

In the graph source the scalar correction must first be added to the
field. Conjugation and vertical reflection have opposite signs on this
source and on the selected graph because the energy source includes iκ.
The source law holds almost everywhere in time. The graph identity
holds on the entire closed time interval.
-/

noncomputable section
open MeasureTheory Set
open scoped Gsqg.GraphFront ComplexConjugate

namespace Gsqg.LateMirror

open Weighted (Front both)
open VerticalJet (Jet)
open GraphEnergy (toFun iota source)
open GraphDuhamel (constant)
open GraphNegative (jet)
open WaveSymmetry (sigma)
open EvolutionPhysical (Slab)
open CriticalBand (Thin)
open StripLinearLow (Ready datum endpoint)
open StripLinearHigh (graph)
open EvolutionFrozen (scaleQ)

variable {F : Front} {α Q a T CΛ l k C A c₀ Z L : ℝ}
    {lam B : ℝ → ℝ} {N : ℝ → Jet (both F) 1} {z : ℝ → ℂ}

theorem sigma_jet (n : ℕ) (u : Jet (both F) n) (y : ℝ) :
    toFun F n (sigma F n (jet (both F) n u)) y = -conj (toFun F n u (-y)) := by
  change WaveKernel.value F n _ y = _
  rw [WaveSymmetry.sigma_apply,WaveSymmetry.jet_apply]
  rfl

theorem commute (n : ℕ) (u : Jet (both F) n) :
    sigma F n (jet (both F) n u) = jet (both F) n (sigma F n u) := by
  apply WaveSymmetry.ext
  intro y _
  rw [WaveSymmetry.sigma_apply,WaveSymmetry.jet_apply,WaveSymmetry.jet_apply,
    WaveSymmetry.sigma_apply,map_neg]

/-- The reflection law for the recombined graph source before
multiplication by iκ. -/
theorem input_iff (n : ℕ) (u : Jet (both F) n) :
    sigma F n (jet (both F) n u) = -u ↔
      ∀ y ∈ both F, toFun F n u (-y) = conj (toFun F n u y) := by
  constructor
  · intro h y _
    have he := sigma_jet n u y
    rw [h] at he
    have hn : toFun F n (-u) y = -toFun F n u y := WaveSymmetry.value_neg F n u y
    rw [hn,neg_inj] at he
    rw [he,starRingEnd_self_apply]
  · intro h
    apply WaveSymmetry.ext
    intro y hy
    rw [WaveSymmetry.value_neg]
    change toFun F n _ y = -toFun F n u y
    rw [sigma_jet,h y hy,starRingEnd_self_apply]

theorem output_iff (n : ℕ) (u : Jet (both F) n) :
    sigma F n (jet (both F) n u) = u ↔ GraphSymmetry.RealForm F (iota F n u) := by
  rw [GraphSymmetry.graph_iff]
  constructor
  · intro h y _
    have he := sigma_jet n u y
    rw [h] at he
    rw [he,map_neg,starRingEnd_self_apply,neg_neg]
  · intro h
    apply WaveSymmetry.ext
    intro y hy
    change toFun F n _ y = toFun F n u y
    rw [sigma_jet,h y hy,map_neg,starRingEnd_self_apply,neg_neg]

/-- Apply the energy selection in every frequency region. No lower
bound on k is imposed in the zero-initial-value case. -/
theorem mirror (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (μ : ℝ) (hm : 0 ≤ μ) (x : Jet (both F) 1) (hx : datum ha h1 hf w hk μ x)
    (g : IntervalIntegrable N volume a 0)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a 0),
      ∀ y ∈ both F, toFun F 1 (N t) (-y) = conj (toFun F 1 (N t) y)) :
    let f := GraphContinuity.selector ha h1 (w.coeff hk) g w.join x (endpoint ha h1 hf w hk μ) k
    ∀ t ∈ Icc a 0, sigma F 1 (jet (both F) 1 (f t)) = f t := by
  intro f
  let D := endpoint ha h1 hf w hk μ
  let c := w.coeff hk
  have hκ : l*k = c.κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := c) (k := k) (le := lam (-T))
    hf ha h1 w.join (Q^(-EvolutionSelected.cutoff α CΛ)) hm w.frequency.le hκ rfl
  have hreg : D.k₁ ≤ k → k ≤ 7/2 →
      EvolutionGrowth.Regime α Q a 0 (EvolutionSelected.degree α CΛ) c.κ c.B :=
    fun hlo hhi =>
      EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := EvolutionSelected.cutoff α CΛ)
        (lam := lam) (B := B) w.start_neg hq w.frequency hl w.final.symm.le hlo hhi
        w.nonnegative w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative
  have hsel : GraphEndpoint.Selected F ha h1 c (-T) (iota F 1 x) (D.branch k)
      (source F 1 c.κ N) (fun t => iota F 1 (f t)) := by
    by_cases hb : D.branch k = .zeroInitial
    · change GraphEndpoint.Selected F ha h1 c (-T) (iota F 1 x) (D.branch k)
        (source F 1 c.κ N) (fun t => iota F 1 (GraphContinuity.selector ha h1 c g w.join x D k t))
      unfold GraphContinuity.selector
      rw [hb]
      have he := GraphContinuity.solve_energy ha h1 c g (left_mem_Icc.mpr w.start_neg.le) 0
      rw [map_zero] at he
      exact he
    · exact GraphEndpoint.selector_energy (StripLinearHigh.active ha h1 hf w hk hq hl hb)
        ha h1 w.join g x D k
  have hreal := GraphSymmetry.ev_symmetry w.join ht hreg hx
    (GraphEnergy.source_integrable w.start_neg.le c.contκ g)
    (hs.mono fun t h => GraphSymmetry.source_real F 1 c.κ N t h) hsel
  exact fun t h => (output_iff 1 _).mpr (hreal t h)

/-- The split used in the strip estimates is immaterial to the required
parity, which is tested only after the scalar is restored. -/
theorem graph_mirror (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (μ : ℝ) (hm : 0 ≤ μ) (x : Jet (both F) 1) (hx : datum ha h1 hf w hk μ x)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a 0), ∀ y ∈ both F,
      toFun F 1 (N t + constant F (z t)) (-y) =
        conj (toFun F 1 (N t + constant F (z t)) y)) :
    let f := graph ha h1 hf w hk μ x g
    ∀ t ∈ Icc a 0, sigma F 1 (jet (both F) 1 (f t)) = f t :=
  mirror ha h1 hf w hk hq hl μ hm x hx g hs

variable {ha : 0 < α} {h1 : α < 1} {hf : Thin α F} {n₆ : ℕ}

/-- The actual scale of §5, including both mirror equations after
assigning the conjugate profile at −k. -/
theorem ready_mirror (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hk : 0 < k)
    (x : Jet (both F) 1) (hx : datum ha h1 hf w hk (L^40)⁻¹ x)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0)
    (hs : ∀ᵐ t ∂volume.restrict (Icc a 0), ∀ y ∈ both F,
      toFun F 1 (N t + constant F (z t)) (-y) =
        conj (toFun F 1 (N t + constant F (z t)) y)) :
    let f := graph ha h1 hf w hk (L^40)⁻¹ x g
    ∀ t ∈ Icc a 0, sigma F 1 (jet (both F) 1 (f t)) = f t ∧
      sigma F 1 (f t) = jet (both F) 1 (f t) := by
  intro f t ht
  have hm : 0 ≤ (L^40)⁻¹ := inv_nonneg.mpr (pow_nonneg s.scale.le _)
  have he : sigma F 1 (jet (both F) 1 (f t)) = f t :=
    graph_mirror ha h1 hf w hk s.growth s.inverse _ hm x hx g hs t ht
  refine ⟨he,?_⟩
  rw [commute] at he
  exact (GraphNegative.jet_involutive (both F) 1 _).symm.trans
    (congrArg (jet (both F) 1) he)

end Gsqg.LateMirror
