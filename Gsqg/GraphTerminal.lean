module

public import Gsqg.GraphInitial
public import Gsqg.ModeSmooth
public import Gsqg.HyperplaneGrowth
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Terminal graph functions in Lemma 4.7(ii)

Pass from the real, regularized quotients on the closed positive face
(Lemma 2.6) to complex jets on both faces. Reflection is even for the
second coordinate, and odd for the first. The resulting energy pairs
are exactly those in the two cases of the selection rule.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Gsqg.Weighted (Front plus both Pair H)
open Gsqg.WeightedBlock (Regime physical RealPair IsReal D)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.VerticalJet
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphTerminal

section Reflection

variable (F : Front) (m : ℕ) {g : ℝ → ℝ}

theorem abs_mem {x : ℝ} (hx : x ∈ both F) : |x| ∈ plus F := by
  rcases hx with h|h
  · rwa [abs_of_pos ((Weighted.left_pos F).trans_le h.1)]
  · change -x ∈ plus F at h
    rwa [abs_of_neg (neg_pos.mp ((Weighted.left_pos F).trans_le h.1))]

theorem smooth_derivative {x : ℝ} (hg : ContDiffAt ℝ ∞ g x) (i : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv i g) x := by
  induction i with
  | zero => simpa using hg
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

def mirror (g : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℂ :=
  ((Real.sign x ^ i * iteratedDeriv i g |x| : ℝ) : ℂ)

theorem mirror_deriv (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (i : ℕ) {x : ℝ} (hx : x ∈ both F) :
    HasDerivAt (mirror g i) (mirror g (i+1) x) x := by
  have hd : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i+1) g |x|) |x| := by
    rw [iteratedDeriv_succ]
    exact ((smooth_derivative (hg _ (abs_mem F hx)) i).differentiableAt (by simp)).hasDerivAt
  have ha : HasDerivAt (|·|) (Real.sign x) x := by
    rcases lt_or_gt_of_ne (GraphInitial.nonzero F hx) with h|h
    · rw [Real.sign_of_neg h]
      exact hasDerivAt_abs_neg h
    · rw [Real.sign_of_pos h]
      exact hasDerivAt_abs_pos h
  have he := ((hd.comp x ha).const_mul (Real.sign x ^ i)).ofReal_comp
  rw [mirror, pow_succ, mul_assoc, mul_comm (Real.sign x)]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [GraphInitial.sign_local F hx] with y hy
  simp only [mirror, hy, Function.comp_apply]

def reflected (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) (i : ℕ) : C(both F,ℂ) :=
  ⟨fun x => mirror g i x, continuous_iff_continuousAt.mpr fun x =>
    (mirror_deriv F hg i x.property).continuousAt.comp continuous_subtypeVal.continuousAt⟩

/-- The even extension of a quotient and all its derivatives. -/
def evenJet (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) : Jet (both F) m :=
  VerticalJet.mk (both F) m (fun i => reflected F hg i.val) (by
    intro i x hx
    rw [rep_of_mem _ hx]
    refine (mirror_deriv F hg i.val hx).hasDerivWithinAt.congr_of_mem ?_ hx
    intro y hy
    rw [rep_of_mem _ hy]
    rfl)

theorem evenJet_apply (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    {y : ℝ} (hy : y ∈ both F) :
    toFun F m (evenJet F m hg) y = (g |y| : ℂ) := by
  rw [toFun, rep_of_mem _ hy]
  change mirror g 0 y = _
  simp [mirror]

/-- Either sign of the front has exactly the same derivative size.
The derivative on the right is taken within the closed positive face. -/
theorem coord_norm (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (i : Fin (m+1)) (y : both F) :
    ‖coord (both F) m i (evenJet F m hg) y‖ =
      ‖iteratedDerivWithin i.val g (plus F) |(y:ℝ)|‖ := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (show UniqueDiffOn ℝ (plus F) from uniqueDiffOn_Icc (Weighted.left_lt_right F))
    ((hg _ (abs_mem F y.property)).of_le (by simp)) (abs_mem F y.property)]
  change ‖mirror g i.val y‖ = _
  rw [mirror, Complex.norm_real, norm_mul, norm_pow]
  rcases lt_or_gt_of_ne (GraphInitial.nonzero F y.property) with h|h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

theorem evenJet_norm (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i ≤ m, ∀ x ∈ plus F, |iteratedDeriv i g x| ≤ L) :
    ‖evenJet F m hg‖ ≤ (m+1 : ℝ) * L := by
  rw [norm_eq_sum]
  calc
    _ ≤ ∑ _i : Fin (m+1), L := by
      refine Finset.sum_le_sum fun i _ => (ContinuousMap.norm_le _ hL).mpr fun y => ?_
      have hy := abs_mem F y.property
      rw [coord_norm, iteratedDerivWithin_eq_iteratedDeriv
        (show UniqueDiffOn ℝ (plus F) from uniqueDiffOn_Icc (Weighted.left_lt_right F))
        ((hg _ hy).of_le (by simp)) hy, Real.norm_eq_abs]
      exact hb i.val (Nat.le_of_lt_succ i.isLt) _ hy
    _ = _ := by simp

theorem evenJet_energy (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    {v : H F} (hv : ModeSmooth.Represents F v g) :
    iota F m (evenJet F m hg) = WithLp.toLp 2 (0,v) := by
  have he : ∀ᵐ y ∂Weighted.μ F, (iota F m (evenJet F m hg)).fst y = (0 : H F) y ∧
      (iota F m (evenJet F m hg)).snd y = v y := by
    filter_upwards [iota_coordinates F m (evenJet F m hg), Weighted.ae_pos F,
      Weighted.ae_plus F, hv, Lp.coeFn_zero ℂ 2 (Weighted.μ F)] with y h hy hp hv hz
    have hy₁ : y ∈ both F := Or.inl hp
    have hy₂ : -y ∈ both F := Or.inr (by simpa using hp)
    rw [h.1, h.2, evenJet_apply F m hg hy₁, evenJet_apply F m hg hy₂,
      abs_neg, abs_of_pos hy.1, hv, hz]
    simp only [Complex.ofReal_mul, Pi.zero_apply]
    constructor <;> ring
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

end Reflection


section Terminal

variable (F : Front) (m : ℕ) {f g : ℝ → ℝ} {u v : H F}

theorem ground_energy (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (hv : ModeSmooth.Represents F v g) (c : ℂ) :
    iota F m (c • evenJet F m hg) = WithLp.toLp 2 (0,c • v) := by
  rw [map_smul, evenJet_energy F m hg hv]
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (smul_zero c : c • (0 : H F) = 0) rfl

theorem mode_energy (hf : ∀ x ∈ plus F, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (hu : ModeSmooth.Represents F u f) (hv : ModeSmooth.Represents F v g) (c : ℂ) :
    iota F m (GraphInitial.twist F m (evenJet F m hf) + c • evenJet F m hg) =
      WithLp.toLp 2 (u,c • v) := by
  rw [map_add, GraphInitial.twist_energy, evenJet_energy F m hf hu, ground_energy F m hg hv]
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (add_zero _) (zero_add _)

theorem components_le (u v : H F) :
    ‖u‖ ≤ ‖WithLp.toLp 2 (u,v)‖ ∧ ‖v‖ ≤ ‖WithLp.toLp 2 (u,v)‖ := by
  have h : ‖WithLp.toLp 2 (u,v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;> rw [h] <;>
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- Conversion to the exact terminal estimate in GraphInitial.from_hyperplane.
The bound is relative to the full energy norm even for arbitrarily small τ. -/
theorem mode_bound (hf : ∀ x ∈ plus F, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (hu : ModeSmooth.Represents F u f) (hv : ModeSmooth.Represents F v g)
    (c : ℂ) {L R : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i ≤ m, ∀ x ∈ plus F, |iteratedDeriv i f x| ≤ L * ‖u‖)
    (hc : ∀ i ≤ m, ∀ x ∈ plus F, |iteratedDeriv i g x| ≤ L * ‖v‖)
    (hR : 2 * (m+1 : ℝ) * L ≤ R) :
    ∃ x : Jet (both F) m, iota F m x = WithLp.toLp 2 (u,c • v) ∧
      ‖x‖ ≤ R * ‖WithLp.toLp 2 (u,c • v)‖ := by
  refine ⟨_, mode_energy F m hf hg hu hv c, ?_⟩
  have h := components_le F u (c • v)
  have hi := evenJet_norm F m hf (mul_nonneg hL (norm_nonneg _)) hb
  have hj := evenJet_norm F m hg (mul_nonneg hL (norm_nonneg _)) hc
  refine (norm_add_le _ _).trans ?_
  rw [GraphInitial.norm_twist, norm_smul]
  refine (add_le_add hi (mul_le_mul_of_nonneg_left hj (norm_nonneg _))).trans ?_
  calc
    _ = (m+1 : ℝ) * L * (‖u‖ + ‖c • v‖) := by rw [norm_smul]; ring
    _ ≤ (m+1 : ℝ) * L * (‖WithLp.toLp 2 (u,c • v)‖ + ‖WithLp.toLp 2 (u,c • v)‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) (by positivity)
    _ = 2 * (m+1 : ℝ) * L * ‖WithLp.toLp 2 (u,c • v)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)

theorem ground_bound (hg : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x)
    (hv : ModeSmooth.Represents F v g) (hn : ‖v‖ = 1) (c : ℂ)
    {L R : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i ≤ m, ∀ x ∈ plus F, |iteratedDeriv i g x| ≤ L)
    (hR : (m+1 : ℝ) * L ≤ R) :
    ∃ x : Jet (both F) m, iota F m x = WithLp.toLp 2 (0,c • v) ∧
      ‖x‖ ≤ R * ‖WithLp.toLp 2 ((0:H F),c • v)‖ := by
  refine ⟨_, ground_energy F m hg hv c, ?_⟩
  have h := (components_le F 0 (c • v)).2
  rw [norm_smul, hn, mul_one] at h
  rw [norm_smul, mul_comm]
  exact mul_le_mul ((evenJet_norm F m hg hL hb).trans hR) h (norm_nonneg _)
    (le_trans (by positivity) hR)

end Terminal

section Modes
open ModeSmooth ModeScale
open scoped ComplexConjugate

variable (F : Front) (m : ℕ) (r : Regime) {τ : ℝ} {p : H F × H F}
    (ht : 0 < τ) (hp : RealPair F (physical r) τ p) (t : ℝ)

/-- Both signs of the spectral mode have a canonical closed jet. The
argument t will be either τ or −τ. -/
def modeJet : Jet (both F) m :=
  GraphInitial.twist F m (evenJet F m (fun _ _ => (smooth F p r ht hp).1.contDiffAt)) +
    (Complex.I * (t : ℂ)) • evenJet F m (fun _ _ => (smooth F p r ht hp).2.contDiffAt)

theorem modeJet_apply {x : ℝ} (hx : x ∈ both F) :
    toFun F m (modeJet F m r ht hp t) x =
      (Real.sign x : ℂ) * (first F (physical r) τ p |x| : ℂ) +
        Complex.I * t * (second F (physical r) τ p |x| : ℂ) := by
  have ha (f g : Jet (both F) m) (c : ℂ) :
      toFun F m (f + c • g) x = toFun F m f x + c * toFun F m g x := by
    simp only [toFun,map_add,map_smul,rep_add,rep_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [modeJet, ha, GraphInitial.twist_apply F m _ hx, evenJet_apply F m _ hx,
    evenJet_apply F m _ hx]

theorem modeJet_symmetry {x : ℝ} (hx : x ∈ both F) :
    -conj (toFun F m (modeJet F m r ht hp t) (-x)) = toFun F m (modeJet F m r ht hp t) x := by
  have h : -x ∈ both F := by
    rcases hx with h|h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  rw [modeJet_apply F m r ht hp t h, modeJet_apply F m r ht hp t hx]
  simp only [Real.sign_neg, abs_neg, Complex.ofReal_neg, map_add, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem modeJet_energy : iota F m (modeJet F m r ht hp t) = eigenmode F p t Complex.I := by
  obtain ⟨h₁,h₂⟩ := represents F (physical r) p ht hp
  exact mode_energy F m (fun _ _ => (smooth F p r ht hp).1.contDiffAt)
    (fun _ _ => (smooth F p r ht hp).2.contDiffAt) h₁ h₂ _

/-- The generator equation (fr:graph) holds as an equality of jets,
including the highest derivative on both closed faces. -/
theorem modeJet_eigen (he : t ^ 2 = τ ^ 2) :
    graphOperator F r.hα r.h1 m r.κ r.B (modeJet F m r ht hp t) =
      ((r.κ * t : ℝ) : ℂ) • modeJet F m r ht hp t := by
  apply iota_injective F m
  rw [iota_generator F m r, map_smul, modeJet_energy]
  have hp' : RealPair F (physical r) t p := by simpa only [RealPair, he] using hp
  exact WeightedGroup.mode_eigen F (physical r) hp'

theorem modeJet_norm {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ i ≤ m, ∀ x ∈ plus F,
      |iteratedDeriv i (first F (physical r) τ p) x| ≤ L * ‖p.1‖ ∧
      |iteratedDeriv i (second F (physical r) τ p) x| ≤ L * ‖p.2‖) :
    ‖modeJet F m r ht hp t‖ ≤ 2 * (m+1 : ℝ) * L * ‖eigenmode F p t Complex.I‖ := by
  obtain ⟨h₁,h₂⟩ := represents F (physical r) p ht hp
  obtain ⟨x, hx, h⟩ := mode_bound F m (fun _ _ => (smooth F p r ht hp).1.contDiffAt)
    (fun _ _ => (smooth F p r ht hp).2.contDiffAt) h₁ h₂ (Complex.I * (t:ℂ)) hL
    (fun i hi y hy => (hb i hi y hy).1) (fun i hi y hy => (hb i hi y hy).2) le_rfl
  rwa [iota_injective F m (hx.trans (modeJet_energy F m r ht hp t).symm)] at h

/-- No extra pointwise quotient hypothesis is needed to construct the
ground-state jet. -/
theorem groundJet {v : H F} {s : ℝ}
    (hv : D F (physical r) v = (s : ℂ) • v) (hr : IsReal F v)
    (hl : ∀ x ∈ plus F, s < (WeightedBlock.U F (physical r)).value x) :
    ∃! x : Jet (both F) m, iota F m x = WithLp.toLp 2 (0,Complex.I • v) := by
  obtain ⟨g,he,hg⟩ := ground_smooth F r hv hr hl
  have hj := ground_energy F m hg he Complex.I
  exact ⟨_, hj, fun _ h => iota_injective F m (h.trans hj.symm)⟩

end Modes


section Branches
open HyperplaneGrowth (Terminal)
open WeightedBlock (uniform_bounds m U U_lower)

variable (F : Front) (n : ℕ) (r : Regime)

/-- On the whole negative side of the crossing, use the very same unit
nonnegative ground state both for the jet and for the energy hyperplane. -/
theorem joining_jet (h : CriticalBand.Thin r.α F) (hm : m F (physical r) < 0) :
    ∃ v : H F, ‖v‖ = 1 ∧ Weighted.Nonnegative F v ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v ∧
      Terminal F r.hα r.h1 r.κ r.B (WithLp.toLp 2 (0,Complex.I • v)) ∧
      ∃! x : Jet (both F) n, iota F n x = WithLp.toLp 2 (0,Complex.I • v) := by
  obtain ⟨v,hn,hv,he,ht⟩ := HyperplaneGrowth.exists_ground_terminal F r h hm
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (h.small r.hα r.h1) r rfl
  refine ⟨v,hn,hv,he,ht,groundJet F n r he (hv.mono fun _ hx => hx.2) ?_⟩
  intro x hx
  have hd := hb.hd
  have hr := (physical r).hB
  exact hm.trans_le ((show 0 ≤ 4 * WeightedBlock.d₀ r.α * (1+(physical r).B)
    by positivity).trans (U_lower F _ hb x hx))

/-- For the strict split, the graph jet at the final time is the
decaying eigenmode of the actual squared growth branch. -/
theorem growth_jet {l h : ℝ} (hc : CriticalBand.Crossing F r.hα r.h1 r.hB l)
    (hh : 0 ≤ h)
    (hg : h < Band.growth l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ) :
    let t := -Band.rate l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ
    let y := ModeScale.eigenmode F (Dispersion.modes F (physical r)) t Complex.I
    Terminal F r.hα r.h1 r.κ r.B y ∧
      ∃! x : Jet (both F) n, iota F n x = y ∧
        graphOperator F r.hα r.h1 n r.κ r.B x = ((r.κ*t : ℝ) : ℂ) • x := by
  refine ⟨HyperplaneGrowth.growth_terminal F r hc hh hg, ?_⟩
  have hlt : r.κ < l := lt_of_not_ge fun he => by
    rw [Band.growth_right he] at hg
    exact hg.not_ge hh
  have hx : r.κ ∈ Ioo 0 l := ⟨r.hk,hlt⟩
  have hm := hc.left _ hx
  rw [HyperplaneGrowth.input_eq] at hm
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (hc.thin.small r.hα r.h1) r rfl
  obtain ⟨_,_,ht,hp⟩ := Dispersion.front_root hb hm
  rw [Band.rate, ite_eq_left hx, Dispersion.physicalSquare, HyperplaneGrowth.input_eq]
  have he := modeJet_energy F n r ht.positive hp (-Real.sqrt (Dispersion.square F (physical r)))
  exact ⟨_, ⟨he, modeJet_eigen F n r ht.positive hp _ (neg_sq _)⟩,
    fun _ h => iota_injective F n (h.1.trans he.symm)⟩

end Branches

section Selection
open HyperplaneGrowth (Terminal)
open Indefinite (flat correction)
open EvolutionGrowth (exponent)

variable {F : Front} {α Q a b s : ℝ} {d : ℕ} {κ B : ℝ → ℝ}
    {hα : 0 < α} {h1 : α < 1} {Y : ℝ → Pair F} {m : ℕ}

/-- The length required by the backward argument already follows from
the derivative bound for B and its endpoint values. -/
theorem duration (h : EvolutionGrowth.Regime α Q a b d κ B) :
    b-a ≤ Q^(exponent d + 3) := by
  obtain ⟨_,hB⟩ := h.lipB
  rw [← uIcc_of_le h.ab] at hB
  have hc := hB.absolutelyContinuousOnInterval
  have hi : B b - B a ≤ ∫ _t in a..b, -(1/Q^3) := by
    rw [← hc.integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict h.ab hc.intervalIntegrable_deriv
      intervalIntegrable_const
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact h.dB
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg, ← mul_div_assoc, mul_one] at hi
  have hq := zero_lt_two.trans_le h.q
  rw [pow_add, ← div_le_iff₀ (by positivity : 0 < Q^3)]
  have hu : B a ≤ Q^exponent d :=
    (h.B_upper a (left_mem_Icc.mpr h.ab)).trans (pow_le_pow_right₀
      (one_le_two.trans h.q) (Nat.le_add_right _ _))
  linarith only [hu, hi, h.B_nonneg b (right_mem_Icc.mpr h.ab)]

/-- A single exponent controls the graph of every selected direction
including a zero initial vector and a degenerate selection interval.
The terminal jet cost and the fixed front constants need only be ≤ Q. -/
theorem selected_graph (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) κ
      (fun t => GraphInitial.diagonal F hα h1 (κ t) (B t)) Y a s)
    (ht : Terminal F hα h1 (κ s) (B s) (Y s))
    (hterm : ∃ x : Jet (both F) m, iota F m x = Y s ∧ ‖x‖ ≤ Q * ‖Y s‖)
    (hQ : GraphInitial.threshold F m hα h1 ≤ Q)
    (X : Pair F) (hX : X ≠ 0 → ∃ c : ℂ, X = c • (flat (H F)).op (Y a)) :
    ∃ g : Jet (both F) m, iota F m g = X ∧
      ‖g‖ ≤ Q^((exponent d + 3) * (12*(m+1))) * ‖X‖ := by
  have hr := h.restrict le_rfl hs.1 hs.2
  obtain ⟨_,hk⟩ := hr.lipκ
  obtain ⟨_,hB⟩ := hr.lipB
  have hq := one_le_two.trans h.q
  have hs' : Q ≤ Q^(exponent d + 3) := le_self_pow₀ hq (by omega)
  have hp := (hr.normal_growth hY ht.null ht.nonneg).2
  obtain ⟨x,hx,hx'⟩ := hterm
  refine GraphInitial.polynomial_initial hr.pos hk.continuousOn hr.B_nonneg hB.continuousOn
    hr.ab (hr.solves_iff.mpr hY)
    ⟨x,hx,hx'.trans (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))⟩
    (fun u hu v hv => hp u hu v ⟨hu.1.trans hv.1,hv.2⟩ hv.1)
    (hQ.trans hs') (duration hr) ?_ ?_ X hX
  · intro t ht
    exact (hr.upper t ht).trans (pow_le_pow_right₀ hq (by unfold exponent; omega))
  · intro t ht
    calc
      1 + B t ≤ Q^d + Q^d := add_le_add (one_le_pow₀ hq) (hr.B_upper t ht)
      _ ≤ Q^(d+1) := by
        rw [pow_succ, ← two_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left h.q (zero_le_one.trans (one_le_pow₀ hq))
      _ ≤ _ := pow_le_pow_right₀ hq (by unfold exponent; omega)

end Selection
end Gsqg.GraphTerminal
