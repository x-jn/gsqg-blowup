module

public import Gsqg.GraphIncrement
public import Gsqg.KernelFubini

@[expose] public section

/-!
# The absolute-convergence hypotheses for actual graph coefficients

The inputs to (3.19)–(3.20) may have different vertical orders. The two
free positions only need integrable C⁰ amplitudes. At each other position
the horizontal weight and one additional vertical derivative are paid by
the graph norm. The chosen representatives agree at every discrete atom.
-/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphInputs
open AnalyticGraph VerticalJet KernelFubini StarProduct

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} {ρ L : ℝ}

/-- The horizontal weight is integrable even at radius zero. -/
theorem weighted_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {u : ℝ → X}
    (hu : IsGraph μ 1 ρ L u) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    Integrable (fun k => (1+L*|k|) * ‖u k‖) μ := by
  have hd := (hu.dx hL).1.integrable hρ
  refine ((hu.integrable hρ).norm.add hd.norm).congr ?_
  refine ae_of_all _ fun k => ?_
  simp only [Pi.add_apply, norm_dX hL, add_mul, one_mul]

theorem graph_component {n a : ℕ} {u : ℝ → Jet E n} (hu : IsGraph μ a ρ L u) (j : ℕ) :
    IsGraph μ a ρ L (fun k => component E n j (u k)) :=
  (hu.contract _ (ContinuousLinearMap.opNorm_le_bound (component E n j) zero_le_one
    fun u => (norm_component_le E n j u).trans_eq (one_mul _).symm)).1

theorem weighted_component {n : ℕ} {u : ℝ → Jet E n} (hu : IsGraph μ 1 ρ L u)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (j : ℕ) :
    Integrable (fun k => (1+L*|k|) *
      (‖component E n j (u k)‖ + ‖component E n (j+1) (u k)‖)) μ := by
  have h₀ := weighted_norm (graph_component hu j) hρ hL
  have h₁ := weighted_norm (graph_component hu (j+1)) hρ hL
  simp only [mul_add]
  exact h₀.add h₁

/-- Changing representatives of a Bochner coefficient preserves all the
weighted norms and its synthesis. -/
theorem graph_congr {X : Type*} [NormedAddCommGroup X] {u v : ℝ → X} {a : ℕ}
    (hu : IsGraph μ a ρ L u) (h : u =ᵐ[μ] v) : IsGraph μ a ρ L v := by
  refine ⟨hu.measurable.congr h, ?_⟩
  have he : mass μ a ρ L u = mass μ a ρ L v := by
    unfold mass
    apply lintegral_congr_ae
    filter_upwards [h] with k hk using by rw [hk]
  exact he ▸ hu.finite

theorem synth_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u v : ℝ → X} (h : u =ᵐ[μ] v) (x : ℝ) : synth μ u x = synth μ v x := by
  apply integral_congr_ae
  filter_upwards [h] with k hk using by simp only [hk]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {s : Finset ι} {m d : ι → ℕ} {A : ∀ i, ℝ → Jet E (m i)}

/-- The order budget of every individual term of the differentiated
multilinear expansion. The free positions need no horizontal weight. -/
structure Admissible (μ : Measure ℝ) (ρ L : ℝ) (s : Finset ι)
    (A : ∀ i, ℝ → Jet E (m i)) (d : ι → ℕ) : Prop where
  radius : 0 ≤ ρ
  scale : 0 ≤ L
  two_free : s.card + 2 = Fintype.card ι
  order : ∀ i, d i ≤ m i
  slope : ∀ i ∈ s, d i < m i
  graph : ∀ i, IsGraph μ (if i ∈ s then 1 else 0) ρ L (A i)

namespace Admissible

variable (h : Admissible μ ρ L s A d)

/-- More horizontal regularity can always be discarded independently
at each slot. -/
theorem of_orders {a : ι → ℕ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hn : s.card + 2 = Fintype.card ι)
    (hd : ∀ i, d i ≤ m i) (hs : ∀ i ∈ s, d i < m i)
    (ha : ∀ i ∈ s, 1 ≤ a i) (hA : ∀ i, IsGraph μ (a i) ρ L (A i)) :
    Admissible μ ρ L s A d := by
  refine ⟨hρ, hL, hn, hd, hs, fun i => (hA i).mono ?_ le_rfl⟩
  split
  · exact ha i ‹_›
  exact Nat.zero_le _

/-- A strongly measurable representative is chosen once per slot,
independently of the horizontal and vertical evaluation points. -/
def coeff (h : Admissible μ ρ L s A d) (i : ι) : ℝ → Jet E (m i) :=
  (h.graph i).measurable.mk (A i)

theorem coeff_ae (i : ι) : A i =ᵐ[μ] h.coeff i := (h.graph i).measurable.ae_eq_mk

theorem coeff_measurable (i : ι) : StronglyMeasurable (h.coeff i) :=
  (h.graph i).measurable.stronglyMeasurable_mk

theorem coeff_graph (i : ι) :
    IsGraph μ (if i ∈ s then 1 else 0) ρ L (h.coeff i) :=
  graph_congr (h.graph i) (h.coeff_ae i)

theorem free (i : ι) (_ : i ∉ s) :
    Integrable (fun k => ‖component E (m i) (d i) (h.coeff i k)‖) μ :=
  ((graph_component (h.coeff_graph i) (d i)).integrable h.radius).norm

theorem weighted (i : ι) (hi : i ∈ s) :
    Integrable (fun k => (1+L*|k|) * (‖component E (m i) (d i) (h.coeff i k)‖ +
      ‖component E (m i) (d i+1) (h.coeff i k)‖)) μ := by
  have hu := h.coeff_graph i
  rw [ite_eq_left hi] at hu
  exact weighted_component hu h.radius h.scale _

variable {Jp Jm : Set ℝ}

theorem inputs (geom : Geometry E Jp Jm) :
    ∀ y ∈ E, Multilinear.Inputs μ s L y E (scalar h.coeff d) (size h.coeff d s) :=
  KernelFubini.inputs h.coeff d geom h.two_free h.slope h.scale h.coeff_measurable
    h.free h.weighted

/-- The actual prescribed coefficient, before choosing a representative,
is recovered at every point by Fourier synthesis. -/
theorem scalar_inverse (i : ι) (x : ℝ) {y : ℝ} (hy : y ∈ E) :
    Multilinear.inverse μ (scalar h.coeff d i) x y =
      component E (m i) (d i) (synth μ (A i) x) ⟨y,hy⟩ := by
  let T := (ContinuousMap.evalCLM ℂ (M := ℂ) (⟨y,hy⟩ : E)).comp (component E (m i) (d i))
  change _ = T (synth μ (A i) x)
  rw [synth_congr (h.coeff_ae i), ← synth_map T ((h.coeff_graph i).integrable h.radius)]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  simp only [scalar, ModeContinuity.ext_apply _ hy, Multilinear.phase, mul_comm Complex.I,
    smul_eq_mul]
  rfl

/-- The representing functions retain every atom exactly, in particular
the zero frequency. -/
theorem coeff_atom {k : ℝ} (hk : μ {k} ≠ 0) (i : ι) :
    h.coeff i k = A i k := by
  by_contra he
  exact hk (measure_mono_null (singleton_subset_iff.mpr (show A i k ≠ h.coeff i k from
    Ne.symm he)) (ae_iff.mp (h.coeff_ae i)))

open Multilinear CauchyKernel

variable [Nonempty E] [SigmaFinite μ] {α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- The two-frequency-slot hypotheses, the absolute joint integral and
the physical formula all follow from the coefficient norm assumptions.
The right side uses synthesis of the original jets, independently of
the chosen strongly measurable representatives. -/
theorem inversion (x : ℝ) (geom : Geometry E Jp Jm)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0) :
    let K := coefficient (Fintype.card ι - 1) α c χ q
    (∀ y ∈ E, Integrable (raw K L x (scalar h.coeff d) y) (Multilinear.joint ι μ)) ∧
    ∃ F : (ι → ℝ) → C(E, ℂ),
      (∀ k y, F k y = spectral (K y) L y (scalar h.coeff d) x k) ∧
      Integrable F (frequencies ι μ) ∧ ∀ y : E,
        (∫ k, F k ∂frequencies ι μ) y =
          ∫ r : ℝ, ∫ t in E, K y (r, (y:ℝ)-t) * ∏ i,
            (Compactness.rep (component E (m i) (d i) (synth μ (A i) x)) y -
             Compactness.rep (component E (m i) (d i) (synth μ (A i) (x-L*r))) t) := by
  obtain ⟨hi,F,hF,hI,he⟩ := term_inversion h.coeff d x geom h.two_free h.slope h.scale
    h.coeff_measurable h.free h.weighted h₀ h₁ hc hχ hχb hq hs
  refine ⟨hi,F,hF,hI,fun y => (he y).trans ?_⟩
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  have hE : MeasurableSet E := (isCompact_iff_compactSpace.mpr inferInstance).measurableSet
  apply setIntegral_congr_fun hE
  intro t ht
  simp only [h.scalar_inverse _ _ y.property, h.scalar_inverse _ _ ht,
    Compactness.rep_of_mem _ y.property, Compactness.rep_of_mem _ ht]

end Admissible

open Multilinear CauchyKernel GraphIncrement

/-- The geometry of the actual domains in §3.1, in the order expected
by the mode estimates. -/
theorem geometry {ε : ℝ} (h : 0 < ε) (h' : ε ≤ 1/10) :
    Geometry (domain ε) (Icc (1-ε) (1+ε)) (Icc (-1-ε) (-1+ε)) :=
  geometry_intervals h h' rfl rfl (union_comm _ _)

theorem nonempty_domain {ε : ℝ} (h : 0 < ε) : Nonempty (domain ε) :=
  ⟨⟨1, Or.inr ⟨by linarith, by linarith⟩⟩⟩

/-- Every diagonal term of (nl:exp) has the required absolute convergence,
before any Taylor summation. The physical product is precisely δⁿ.
No low-frequency condition is needed for these orders n ≥ 2. -/
theorem diagonal [SigmaFinite μ] {ε α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}
    {f : ℝ → Jet (domain ε) 1} (n : ℕ)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hf : IsGraph μ 1 ρ L f)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ domain ε, q t = 0) (x : ℝ) :
    let K := coefficient (n+1) α c χ q
    ∃ a : Fin (n+2) → ℝ → ℝ → ℂ,
      (∀ i, ∀ᵐ k ∂μ, a i k = profile (f k)) ∧
      (∀ y ∈ domain ε, Integrable (raw K L x a y) (Multilinear.joint (Fin (n+2)) μ)) ∧
      ∃ F : (Fin (n+2) → ℝ) → C(domain ε, ℂ),
        (∀ k y, F k y = spectral (K y) L y a x k) ∧
        Integrable F (frequencies (Fin (n+2)) μ) ∧ ∀ y : domain ε,
          (∫ k, F k ∂frequencies (Fin (n+2)) μ) y =
            ∫ r : ℝ, ∫ t in domain ε, K y (r, (y:ℝ)-t) *
              GraphIncrement.delta μ L f x r y t ^ (n+2) := by
  have := nonempty_domain he
  obtain ⟨s,_,hs'⟩ := Finset.le_card_iff_exists_subset_card.mp
    (show n ≤ (Finset.univ : Finset (Fin (n+2))).card by simp)
  let A := fun _ : Fin (n+2) => f
  let d := fun _ : Fin (n+2) => 0
  have ha : Admissible (m := fun _ => 1) μ ρ L s A d :=
    Admissible.of_orders (a := fun _ => 1) hρ hL (by simp [hs']) (fun _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_lt_one) (fun _ _ => le_rfl) (fun _ => hf)
  obtain ⟨hi,F,hF,hI,hout⟩ := ha.inversion x (geometry he he') h₀ h₁ hc hχ hχb hq hs
  have hsub : n+2-1 = n+1 := by omega
  have hcoord : component (domain ε) 1 0 = coord (domain ε) 1 0 :=
    component_eq _ _ (Nat.zero_le _)
  refine ⟨scalar ha.coeff d, ?_, ?_, F, ?_, hI, ?_⟩
  · intro i
    filter_upwards [ha.coeff_ae i] with k hk
    rw [scalar, ext_eq_rep, amplitude, ← hk]
    simp only [A, d, hcoord, profile]
  · simpa only [Fintype.card_fin, hsub] using hi
  · simpa only [Fintype.card_fin, hsub] using hF
  · intro y
    simpa only [Fintype.card_fin, hsub, A, d, hcoord,
      GraphIncrement.delta, profile, Finset.prod_const, Finset.card_univ] using hout y

end Gsqg.GraphInputs
