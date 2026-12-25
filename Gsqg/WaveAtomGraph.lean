module

public import Gsqg.WaveSummation
public import Gsqg.WaveSymmetry
public import Gsqg.SlowProjection
public import Gsqg.GraphFrequency

@[expose] public section

/-!
# The integer wave in the graph space (nl:N6)

At unit grid spacing the wave's weighted sequence norm is exactly the
mass of its graph. The isolated zero atom vanishes by the recurrence.
All other atoms are separated from the singularity of the infinite-cutoff
symbol by the positive scale of the wave.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal ComplexConjugate Gsqg.GraphFront
namespace Gsqg.WaveAtomGraph
open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Coeff)
open WaveBootstrap (weight weight_nonneg)
open WaveSummation (series weight_one)
open VerticalJet (Jet domain coord)
open Multilinear (phase)
open Mixed (atoms integers)
open AnalyticGraph (mass IsGraph)
open GraphIncrement (RealGraph profile)
open KernelInfinity (LowFrequency)
open WaveTame WaveRadius

theorem strip : GraphFrequency.StripMeasure (atoms integers) := by
  have hg : Mixed.firstGrid 1 zero_lt_one = integers := by ext; simp
  exact Or.inr ⟨1, zero_lt_one, by rw [Mixed.first, hg]⟩

section Atoms

variable (F : Front) (u : ℤ → Space F 1)

/-- Integer atoms only. The change of vertical domain is isometric. -/
def atom : ℝ → Jet (domain F.ε) 1 :=
  Mixed.assemble 0 (fun n => SlowProjection.front F 1 (u n))

theorem atom_int (k : ℤ) : atom F u k = SlowProjection.front F 1 (u k) :=
  Mixed.assemble_int ..

theorem norm_atom (k : ℤ) : ‖atom F u k‖ = ‖u k‖ := by
  rw [atom_int, LinearIsometryEquiv.norm_map]

theorem profile_atom (k : ℤ) (y : ℝ) :
    profile (atom F u k) y = WaveKernel.value F 1 (u k) y := by
  rw [atom_int]
  exact congrFun (SlowProjection.reindex_rep (SlowProjection.both_eq F) (u k) 0) y

theorem integrable_atom (hu : Summable (fun k => ‖u k‖)) :
    Integrable (atom F u) (atoms integers) := by
  rw [Mixed.integrable_atoms_iff]
  simpa only [Mixed.integers_apply, norm_atom] using hu

theorem profile_synth (hu : Summable (fun k => ‖u k‖)) (x : ℝ)
    {y : ℝ} (hy : y ∈ domain F.ε) :
    profile (StarProduct.synth (atoms integers) (atom F u) x) y =
      ∑' k : ℤ, WaveKernel.value F 1 (u k) y * phase (k * x) := by
  have hi : Integrable (fun k : ℝ => phase (k*x) * profile (atom F u k) y)
      (atoms integers) := by
    rw [Mixed.integrable_atoms_iff]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hu
    intro k
    rw [Mixed.integers_apply, norm_mul, Multilinear.norm_phase, one_mul]
    exact (GraphIncrement.norm_profile _ hy).trans_eq (norm_atom F u k)
  rw [← GraphIncrement.inverse_profile (integrable_atom F u hu) hy, Multilinear.inverse,
    Mixed.integral_atoms hi]
  apply tsum_congr
  intro k
  rw [Mixed.integers_apply, profile_atom, mul_comm]

theorem reality (hu : Summable (fun k => ‖u k‖))
    (hc : ∀ k, GraphNegative.jet (both F) 1 (u (-k)) = u k) :
    RealGraph (atoms integers) (atom F u) := by
  intro x y hy
  rw [profile_synth F u hu x hy]
  have hs : conj (∑' k : ℤ, WaveKernel.value F 1 (u k) y * phase (k*x)) =
      ∑' k : ℤ, WaveKernel.value F 1 (u k) y * phase (k*x) := by
    rw [Complex.conj_tsum]
    refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq
      (fun k => WaveKernel.value F 1 (u k) y * phase (k*x)))
    apply tsum_congr
    intro k
    have hk := hc (-k)
    rw [neg_neg] at hk
    simp [map_mul, ← WaveSymmetry.jet_apply, hk, phase, ← Complex.exp_conj]
  exact (congrArg Complex.im (Complex.conj_eq_iff_re.mp hs)).symm

theorem unweighted {l : ℝ} (hl : 0 ≤ l)
    (hu : Summable (fun k => weight l k * ‖u k‖)) :
    Summable (fun k => ‖u k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => le_mul_of_one_le_left (norm_nonneg _) (weight_one hl k)) hu

theorem joint_integer {l : ℝ} (hl : 0 ≤ l) (k : ℤ) :
    Wiener.joint 1 0 l k = ENNReal.ofReal (weight l k) := by
  rw [Wiener.joint, Wiener.analytic, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, pow_one, Wiener.horizontal, weight,
    ENNReal.ofReal_add zero_le_one (mul_nonneg hl (abs_nonneg _)), ENNReal.ofReal_one]

theorem mass_atom {l : ℝ} (hl : 0 ≤ l)
    (hu : Summable (fun k => weight l k * ‖u k‖)) :
    mass (atoms integers) 1 0 l (atom F u) =
      ENNReal.ofReal (∑' k, weight l k * ‖u k‖) := by
  rw [mass, Mixed.atoms, lintegral_sum_measure,
    ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (weight_nonneg hl k) (norm_nonneg _)) hu]
  apply tsum_congr
  intro k
  rw [lintegral_dirac, Mixed.integers_apply, ← ofReal_norm, norm_atom,
    mul_comm (weight l k), ENNReal.ofReal_mul (norm_nonneg _), joint_integer hl]

theorem low {α l : ℝ} (h1 : α < 1) (hp : 0 < l) (hz : u 0 = 0)
    (hu : Summable (fun k => ‖u k‖)) :
    LowFrequency (atoms integers) α l (atom F u) := by
  have hz' : atom F u 0 = 0 := by
    simpa only [Int.cast_zero, hz, map_zero] using atom_int F u 0
  refine ⟨by rw [hz', map_zero], Integrable.integrableOn ?_⟩
  rw [Mixed.integrable_atoms_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hu.mul_left (l ^ (-(1-α))))
  intro k
  rw [Mixed.integers_apply, Real.norm_of_nonneg (by positivity)]
  by_cases hk : k = 0
  · simp [hk, hz', hz]
  have hb : l ≤ |l * (k:ℝ)| := by
    rw [abs_mul, abs_of_pos hp]
    exact le_mul_of_one_le_right hp.le (by exact_mod_cast Int.one_le_abs hk)
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hp hb (by linarith))
    ((VerticalJet.norm_coord_le _ _ _ _).trans_eq (norm_atom F u k))
    (norm_nonneg _) (by positivity)

end Atoms

variable {α l μ C D H R : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (radius D * μ)) (hp : 0 < l)

include h hb hh hd hμ hR hp

theorem series_reality (x : ℝ) (hx : x ∈ Set.Icc 0 R) (k : ℤ) :
    GraphNegative.jet (both F) 1 (series Z x (-k)) = series Z x k := by
  have hs := (WaveSummation.input h hb hh hd hμ hR x hx).1.prod_symm.prod_factor (-k)
  have hn : Summable (fun n : ℕ => ‖x^n • Z n (-k)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
    intro n
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg _) (weight_one hl (-k))) (pow_nonneg hx.1 _)
  rw [series, (GraphNegative.jet (both F) 1).map_tsum hn.of_norm, series]
  apply tsum_congr
  intro n
  rw [map_smul, WaveSymmetry.reality F 1 ha h1 he l hl le_rfl hb h.formal hp]

theorem graph (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    let f := atom F (series Z x)
    IsGraph (atoms integers) 1 0 l f ∧
    mass (atoms integers) 1 0 l f ≤ ENNReal.ofReal (1/32) ∧
    RealGraph (atoms integers) f ∧ LowFrequency (atoms integers) α l f := by
  obtain ⟨hz, hw, hsmall⟩ := WaveSummation.summed_weight h hb hh hd hμ hR x hx
  have hu := unweighted F _ hl hw
  have hm := mass_atom F _ hl hw
  exact ⟨⟨(integrable_atom F _ hu).aestronglyMeasurable, hm.trans_lt ENNReal.ofReal_lt_top⟩,
    hm.trans_le (ENNReal.ofReal_le_ofReal hsmall),
    reality F _ hu (series_reality h hb hh hd hμ hR hp x hx), low F _ h1 hp hz hu⟩

end Gsqg.WaveAtomGraph
