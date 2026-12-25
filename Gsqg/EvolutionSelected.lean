module

public import Gsqg.EvolutionFeedback
public import Gsqg.EvolutionEstimates
public import Gsqg.GraphEndpoint

@[expose] public section

/-!
# Both closed intervals and all middle frequencies of ev:E

The projection condition is converted to a bracket condition only after
choosing the true negative mode. At equality with the growth cutoff the
comparison is forward, and at equality with the early spectral cutoff the
initial condition is zero.
-/

noncomputable section
open MeasureTheory Set
open Gsqg.Weighted (Front Pair H)
open Gsqg.WeightedBlock (Regime physical RealPair)
open Gsqg.GraphContinuity (Coeff)
open Gsqg.GraphEndpoint (freeze Data Selected Tests decay)
open Gsqg.GraphEnergy (generator)
open Gsqg.EvolutionEstimates (cost Bounds Inputs)
open Gsqg.EvolutionFeedback (Perturbation)
open Gsqg.EvolutionFrozen (Source radius)
open Gsqg.WeightedGroup (S)
open Gsqg.Indefinite (bracket flat)
open Gsqg.HyperplaneGrowth (Terminal)

namespace Gsqg.EvolutionSelected

set_option maxHeartbeats 600000

variable {F : Front} {α Q δ M a k l h T c ε I J r₀ : ℝ} {d q : ℕ}
    {ha : 0 < α} {h1 : α < 1} {C : Coeff δ M a 0} {D : Exceptional.Parameters}
    {g X : ℝ → Pair F} {y : Pair F}

def rate (F : Front) (r : Regime) (l : ℝ) :=
  Band.rate l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ

theorem mode (F : Front) (r : Regime) (hc : CriticalBand.Crossing F r.hα r.h1 r.hB l)
    (hh : 0 ≤ h) (hg : h < r.κ * rate F r l) :
    RealPair F (physical r) (rate F r l) (Dispersion.modes F (physical r)) := by
  have hlt : r.κ < l := lt_of_not_ge fun he => by
    change h < Band.growth l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ at hg
    rw [Band.growth_right he] at hg
    exact hg.not_ge hh
  have hx : r.κ ∈ Ioo 0 l := ⟨r.hk,hlt⟩
  have hm := hc.left _ hx
  rw [HyperplaneGrowth.input_eq] at hm
  obtain ⟨_,_,_,_,hu⟩ := WeightedBlock.uniform_bounds r.hα r.h1
  have hb := hu F (hc.thin.small r.hα r.h1) r rfl
  rw [rate,Band.rate,ite_eq_left hx,Dispersion.physicalSquare,HyperplaneGrowth.input_eq]
  exact (Dispersion.front_root hb hm).2.2.2

/-- Restrict a strong solution to the late slab, resetting the prescribed
value at its left endpoint. -/
theorem restrict {A : ℝ → Pair F →L[ℝ] Pair F} {x : Pair F}
    (hs : -T ∈ Icc a 0) (hX : GraphExistence.Solves A g a 0 a x X) :
    GraphExistence.Solves A g (-T) 0 (-T) (X (-T)) X := by
  refine ⟨hX.1.mono (uIcc_subset_uIcc_right (Icc_subset_uIcc hs)),rfl,?_⟩
  filter_upwards [hX.2.2] with t ht ht' using ht ⟨hs.1.trans ht'.1,ht'.2⟩

/-- Both estimates with one common exponent. The input consists of the
energy regime, the three frozen inequalities, and the disjointness of
the spectral tests. No assertion about a variable-coefficient comparison
solution is assumed. -/
theorem middle (hr : EvolutionGrowth.Regime α Q a 0 d C.κ C.B)
    (hs : -T ∈ Icc a 0) (ht : Tests F ha h1 C hs D k l)
    (hk : k ∈ Icc D.k₁ (7/2)) (hdis : D.h < D.σ k → D.stretchE*k < D.κe)
    (hdata : Inputs Q a (-T) 0 c I J (radius D.h r₀) g)
    (hc : c ≤ Q^q) (hg : Source (C.κ 0) D.h r₀ T J g)
    (hx : Data F (freeze ha h1 C hs)
      (freeze ha h1 C (right_mem_Icc.mpr hr.ab)) l y (D.branch k))
    (hX : Selected F ha h1 C (-T) y (D.branch k) g X) :
    let rf := freeze ha h1 C (right_mem_Icc.mpr hr.ab)
    let P := physical rf
    let τ := rate F rf l
    Perturbation F P (Dispersion.modes F P) τ D.h r₀ T c ε
      (fun t => generator F ha h1 (C.κ t) (C.B t)) →
    (P.κ * τ ≤ D.h → ∀ t ∈ Icc 0 T, ‖S F P t‖ ≤ Q^q * Real.exp (D.h*t)) →
    Bounds Q a (-T) 0 c I J (radius D.h r₀) (cost d q) X := by
  intro rf P τ w hS
  let re := freeze ha h1 C hs
  have he : D.σ k = P.κ * τ := ht.growth
  by_cases hu : D.h < D.σ k
  · have hbr : D.branch k = .terminalZero := by
      simp only [Exceptional.Parameters.branch,not_lt.mpr hk.1,not_lt.mpr hk.2,
        not_le.mpr (hdis hu),false_or,ite_false,hu,ite_true]
    rw [hbr] at hx hX
    change y = decay F rf l at hx
    obtain ⟨Y,hY,hYe,hX⟩ := hX
    rw [he] at hu
    have hτ : 0 < τ := pos_of_mul_pos_right (ht.nonneg.trans_lt hu) P.hk.le
    have hp := mode F rf ht.final ht.nonneg hu
    have ht' : Terminal F ha h1 (C.κ 0) (C.B 0) (Y 0) := by
      rw [hYe,hx]
      exact HyperplaneGrowth.growth_terminal F rf ht.final ht.nonneg hu
    obtain ⟨Z,hZ,hzb,_,hz⟩ := w.comparison hg hdata.j
    have hz' : bracket (flat (H F)) (Y 0) (Z 0) = 0 := by
      rw [hYe,hx]
      exact (HyperplaneGrowth.projection_iff hp hτ _).mp (hz hu ht.nonneg hp)
    exact EvolutionEstimates.split hr hdata hc hY ht' hX hZ hz' hzb
  have hno : P.κ * τ ≤ D.h := he ▸ (not_lt.mp hu)
  have hq := zero_lt_two.trans_le hr.q
  have hj {x : Pair F} (hv : GraphExistence.Solves
      (fun t => generator F ha h1 (C.κ t) (C.B t)) g a 0 a x X) :=
    w.forward_bound hno hg hdata.j
      (hdata.source.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hs)))
      (restrict hs hv) (by positivity : 0 ≤ Q^q)
      (fun t ht x => (S F P t).le_of_opNorm_le (hS hno t ht) x)
  by_cases hp : D.κe ≤ D.stretchE*k
  · have hbr : D.branch k = .zeroInitial :=
      ite_eq_left (Or.inr (Or.inr hp))
    rw [hbr] at hX
    have hl : D.κe ≤ re.κ := hp.trans_eq ht.scale
    have ht' := (HyperplaneGrowth.joining_terminal F re ht.early).1 hl
    exact hdata.forward_bounds (HyperplaneGrowth.full_until hr hs ht' hdata.source hX) (hj hX)
  · have hbr : D.branch k = .terminalEarly := by
      simp only [Exceptional.Parameters.branch,not_lt.mpr hk.1,not_lt.mpr hk.2,
        hp,false_or,ite_false,hu]
    rw [hbr] at hx hX
    obtain ⟨v,hv,heq⟩ := hx
    obtain ⟨Y,hY,hYe,hX⟩ := hX
    have hl : re.κ < D.κe := ht.scale.symm.trans_lt (lt_of_not_ge hp)
    have hm := ht.early.left re.κ ⟨re.hk,hl⟩
    change WeightedBlock.m F (Dispersion.input re.hα re.h1 re.hB re.κ) < 0 at hm
    rw [HyperplaneGrowth.input_eq] at hm
    have ht' : Terminal F ha h1 (C.κ (-T)) (C.B (-T)) (Y (-T)) := by
      rw [hYe,heq]
      exact HyperplaneGrowth.ground_terminal F re ht.early.thin hm v hv.unit hv.eigen
    exact hdata.forward_bounds (EvolutionEstimates.unsplit_early hr hs hdata.source
      (Or.inr ⟨Y,hY,ht',hX⟩)) (hj hX)

/-- Selection does not require any prior graph regularity of the source.
For the nonzero directions, uniqueness is among solutions obtained from
the specified terminal vector. -/
theorem exists_selected (hs : -T ∈ Icc a 0) (ht : Tests F ha h1 C hs D k l)
    (hr : D.k₁ ≤ k → k ≤ 7/2 → EvolutionGrowth.Regime α Q a 0 d C.κ C.B)
    (hg : IntervalIntegrable g volume a 0) :
    let re := freeze ha h1 C hs
    let rf := freeze ha h1 C (right_mem_Icc.mpr (hs.1.trans hs.2))
    ∃ y X, Data F re rf l y (D.branch k) ∧ Selected F ha h1 C (-T) y (D.branch k) g X ∧
      ∀ V, Selected F ha h1 C (-T) y (D.branch k) g V → EqOn X V (Icc a 0) := by
  intro re rf
  unfold Exceptional.Parameters.branch
  split
  · obtain ⟨X,hX,hu,_⟩ := GraphEndpoint.zero_exists ha h1 C (hs.1.trans hs.2) hg
    exact ⟨0,X,rfl,hX,hu⟩
  next hn =>
    have hh := hr (le_of_not_gt fun h => hn (Or.inl h))
      (le_of_not_gt fun h => hn (Or.inr (Or.inl h)))
    split
    next hu =>
      rw [ht.growth] at hu
      have hs' := right_mem_Icc.mpr hh.ab
      obtain ⟨X,hX,huniq,_⟩ := GraphEndpoint.projected_exists (c := C) hh hs'
        (HyperplaneGrowth.growth_terminal F rf ht.final ht.nonneg hu) hg
      exact ⟨decay F rf l,X,rfl,hX,huniq⟩
    next =>
      have he : D.stretchE*k < D.κe := lt_of_not_ge fun h => hn (Or.inr (Or.inr h))
      have he' : re.κ < D.κe := ht.scale.symm.trans_lt he
      obtain ⟨v,hv,hp,he,he'⟩ := (HyperplaneGrowth.joining_terminal F re ht.early).2 he'
      obtain ⟨X,hX,huniq,_⟩ := GraphEndpoint.projected_exists (c := C) hh hs he' hg
      exact ⟨_,X,⟨v,⟨hv,hp,he⟩,rfl⟩,hX,huniq⟩

section Paths
open scoped NNReal

variable {lam B : ℝ → ℝ} {CΛ C₁ μ b : ℝ} {L₁ L₂ : ℝ≥0}

/-- A compact box including the small-frequency branch. Its lower bound
may depend on k; no inverse power of it appears in the final estimate. -/
def paths (ha : a ≤ 0) (hk : 0 < k) (hl : 0 < lam 0)
    (hB : ∀ t ∈ Icc a 0, 0 ≤ B t)
    (hlc : ContinuousOn lam (Icc a 0)) (hBc : ContinuousOn B (Icc a 0))
    (hlm : AntitoneOn lam (Icc a 0)) (hBm : AntitoneOn B (Icc a 0)) :
    Coeff (lam 0*k) (max (lam a*k) (B a)) a 0 where
  κ := fun t => lam t*k
  B := B
  positive := mul_pos hl hk
  contκ := hlc.mul continuousOn_const
  contB := hBc
  inside t ht :=
    ⟨⟨mul_le_mul_of_nonneg_right (hlm ht (right_mem_Icc.mpr ha) ht.2) hk.le,
      (mul_le_mul_of_nonneg_right (hlm (left_mem_Icc.mpr ha) ht ht.1) hk.le).trans
        (le_max_left _ _)⟩, hB t ht, (hBm (left_mem_Icc.mpr ha) ht ht.1).trans
          (le_max_right _ _)⟩

theorem upper (ha : a < 0) (hlc : ContinuousOn lam (Icc a 0))
    (hBc : ContinuousOn B (Icc a 0))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a 0),
      lam t + B t + |deriv lam t| + |deriv B t| ≤ Q^CΛ ∧ 1/Q^3 ≤ -deriv B t) :
    ∀ t ∈ Icc a 0, lam t + B t ≤ Q^CΛ := by
  have hh : (fun t => max (lam t + B t) (Q ^ CΛ)) =ᵐ[volume.restrict (Icc a 0)]
      (fun _ => Q ^ CΛ) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hae] with t ht
    exact max_eq_right (by linarith [ht.1,abs_nonneg (deriv lam t),abs_nonneg (deriv B t)])
  have hcl : Icc a 0 ⊆ closure (interior (Icc a 0)) := by
    rw [interior_Icc, closure_Ioo ha.ne]
  have he := Measure.eqOn_of_ae_eq hh
    ((hlc.add hBc).sup continuousOn_const) continuousOn_const hcl
  exact fun t ht => max_eq_right_iff.mp (he ht)

/-- One concrete choice for the frequency cutoff in ev:E. -/
def cutoff (α CΛ : ℝ) := max (2*CΛ + 3) (CΛ + 3/α) + 1

def degree (α CΛ : ℝ) := max ⌈CΛ⌉₊ ⌈cutoff α CΛ⌉₊ + 1

end Paths

end Gsqg.EvolutionSelected
