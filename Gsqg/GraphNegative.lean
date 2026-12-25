module

public import Gsqg.GraphEndpoint
public import Gsqg.WeightedFlow

@[expose] public section

/-!
# Negative frequencies in the nonautonomous evolution

Keep κ strictly positive in the radial kernels and reverse the sign of
the full generator. Both the graph equation and the energy equation
intertwine under complex conjugation, at every choice of initial time.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
open Gsqg.Weighted (Front H Pair μ both)
open Gsqg.WeightedBlock (Regime physical)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.GraphContinuity
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphNegative

section Jet
open VerticalJet (Jet coord)
variable (E : Set ℝ) [CompactSpace E] (n : ℕ)

omit [CompactSpace E] in
theorem rep_star (f : C(E,ℂ)) (x : ℝ) : rep (star f) x = conj (rep f x) := by
  by_cases hx : x ∈ E
  · rw [rep_of_mem _ hx,rep_of_mem _ hx]
    rfl
  · rw [GraphExistence.rep_out _ hx,GraphExistence.rep_out _ hx,map_zero]

/-- Conjugation is defined at all derivative orders, using the original
closed pieces without assuming any extension to their convex hull. -/
def jetLinear : Jet E n →ₗ[ℝ] Jet E n where
  toFun u := VerticalJet.ofPieces E n (fun i => star (coord E n i u)) (by
    intro i K hK hc hv x hx
    have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt x
      (VerticalJet.deriv_piece E n u i K hK hc hv x hx)
    rw [rep_star]
    refine h.congr_of_mem ?_ hx
    intro y _
    rw [rep_star]
    rfl)
  map_add' u v := by
    apply VerticalJet.ext
    intro i
    rw [map_add]
    change star (coord E n i (u+v)) = star (coord E n i u) + star (coord E n i v)
    rw [map_add, star_add]
  map_smul' r u := by
    apply VerticalJet.ext
    intro i
    simp only [VerticalJet.coord_ofPieces,RingHom.id_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul]
    apply ContinuousMap.ext
    intro x
    change conj ((r:ℂ) * coord E n i u x) = (r:ℂ) * conj (coord E n i u x)
    rw [map_mul, Complex.conj_ofReal]

theorem jetLinear_norm (u : Jet E n) : ‖jetLinear E n u‖ = ‖u‖ := by
  rw [VerticalJet.norm_eq_sum,VerticalJet.norm_eq_sum _ _ u]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact norm_star (coord E n i u)

def jet : Jet E n →L[ℝ] Jet E n :=
  (jetLinear E n).mkContinuous 1 (fun u => by rw [jetLinear_norm,one_mul])

theorem jet_norm (u : Jet E n) : ‖jet E n u‖ = ‖u‖ := jetLinear_norm E n u

theorem coord_jet (u : Jet E n) (i : Fin (n+1)) :
    coord E n i (jet E n u) = star (coord E n i u) := rfl

theorem jet_involutive : Function.Involutive (jet E n) := by
  intro u
  apply VerticalJet.ext
  intro i
  rw [coord_jet,coord_jet,star_star]

theorem jet_smul (z : ℂ) (u : Jet E n) :
    jet E n (z • u) = conj z • jet E n u := by
  apply VerticalJet.ext
  intro i
  rw [coord_jet,map_smul,map_smul,coord_jet]
  apply ContinuousMap.ext
  intro x
  exact map_mul (starRingEnd ℂ) z (coord E n i u x)

end Jet

section Pair
variable (F : Front) (n : ℕ)

def pair : Pair F →L[ℝ] Pair F :=
  let c := WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)
  let j := WeightedFlow.reflect (μ F)
  c.symm.toContinuousLinearMap.comp ((j.prodMap j).comp c.toContinuousLinearMap)

theorem pair_apply (v : Pair F) : pair F v = WeightedFlow.pairStar F v := by
  change WithLp.toLp 2 (WeightedFlow.reflect (μ F) v.fst,WeightedFlow.reflect (μ F) v.snd) = _
  rw [WeightedFlow.reflect_apply,WeightedFlow.reflect_apply]
  rfl

theorem pair_norm (v : Pair F) : ‖pair F v‖ = ‖v‖ := by
  have hs (f : H F) : ‖star f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
      WeightedBlock.star_inner,RCLike.re_eq_complex_re,Complex.conj_re]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2,pair_apply]
  exact congrArg₂ (· + ·) (hs v.fst) (hs v.snd)

theorem pair_involutive : Function.Involutive (pair F) := by
  intro v
  have hs (z : H F) : star (star z) = z := by
    apply Lp.ext
    filter_upwards [WeightedBlock.star_ae F (star z),WeightedBlock.star_ae F z] with x h h'
    rw [h,h',starRingEnd_self_apply]
  rw [pair_apply,pair_apply]
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (hs v.fst) (hs v.snd)

theorem pair_smul (z : ℂ) (v : Pair F) : pair F (z • v) = conj z • pair F v := by
  rw [pair_apply,pair_apply]
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (WeightedFlow.star_scaled F z v.fst) (WeightedFlow.star_scaled F z v.snd)

theorem toFun_jet (u : Space F n) (x : ℝ) :
    toFun F n (jet (both F) n u) x = conj (toFun F n u x) :=
  rep_star (both F) _ x

theorem iota_jet (u : Space F n) :
    iota F n (jet (both F) n u) = pair F (iota F n u) := by
  rw [pair_apply]
  have he : ∀ᵐ y ∂μ F, (iota F n (jet (both F) n u)).fst y = star (iota F n u).fst y ∧
      (iota F n (jet (both F) n u)).snd y = star (iota F n u).snd y := by
    filter_upwards [iota_coordinates F n u,iota_coordinates F n (jet (both F) n u),
      WeightedBlock.star_ae F (iota F n u).fst,WeightedBlock.star_ae F (iota F n u).snd]
      with y hu hv hf hg
    rw [hv.1,hv.2,hf,hg,hu.1,hu.2,toFun_jet,toFun_jet]
    simp only [map_div₀,map_mul,map_add,map_sub,Complex.conj_ofReal,map_ofNat]
    exact ⟨trivial,trivial⟩
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

theorem pair_generator (r : Regime) (v : Pair F) :
    pair F (generator F r.hα r.h1 r.κ r.B v) =
      -generator F r.hα r.h1 r.κ r.B (pair F v) := by
  rw [generator_apply F r.hα r.h1 r.hk r.hB,generator_apply F r.hα r.h1 r.hk r.hB,
    pair_apply,pair_apply]
  exact WeightedFlow.pairStar_block F (physical r) v

theorem jet_operator (r : Regime) (u : Space F n) :
    jet (both F) n (graphOperator F r.hα r.h1 n r.κ r.B u) =
      -graphOperator F r.hα r.h1 n r.κ r.B (jet (both F) n u) := by
  apply iota_injective F n
  rw [iota_jet,map_neg,iota_generator F n r,iota_generator F n r,iota_jet,pair_apply,pair_apply]
  exact WeightedFlow.pairStar_block F (physical r) _

theorem lower_jet {m : ℕ} (h : m ≤ n) (u : Space F n) :
    lower F h (jet (both F) n u) = jet (both F) m (lower F h u) := by
  apply VerticalJet.coord_zero_injective _ _ (both_local F) (unique_diff F)
  rw [lower_zero,coord_jet,coord_jet,lower_zero]

theorem jet_prod (u v : Space F n) :
    jet (both F) n (VerticalJet.prodCLM (both F) n u v) =
      VerticalJet.prodCLM (both F) n (jet (both F) n u) (jet (both F) n v) := by
  apply VerticalJet.coord_zero_injective _ _ (both_local F) (unique_diff F)
  rw [coord_jet,VerticalJet.coord_zero_prod,VerticalJet.coord_zero_prod,
    coord_jet,coord_jet,star_mul,mul_comm]

end Pair

section Evolution
variable {α δ M a b s : ℝ} {F : Front} {n : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b}

theorem reversal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : X →L[ℝ] X) (hinv : Function.Involutive C)
    (A : ℝ → X →L[ℝ] X) (hA : ∀ t ∈ Icc a b, ∀ x, C (A t x) = -A t (C x))
    (g : ℝ → X) (s : ℝ) (x : X) (u : ℝ → X) :
    GraphExistence.Solves A g a b s x u ↔
      GraphExistence.Solves (fun t => -A t) (fun t => C (g t)) a b s (C x) (fun t => C (u t)) := by
  constructor
  · exact GraphExistence.intertwine C (B := fun t => -A t) hA
  · intro hu
    have hc (t : ℝ) (ht : t ∈ Icc a b) (v : X) : C ((-A t) v) = A t (C v) := by
      change C (-(A t v)) = _
      rw [map_neg,hA t ht,neg_neg]
    have he := GraphExistence.intertwine C (B := A) hc hu
    simp only [hinv _] at he
    exact he

theorem energy_iff (c : Coeff δ M a b) (ha : 0 < α) (h1 : α < 1)
    (g : ℝ → Pair F) (s : ℝ) (x : Pair F) (u : ℝ → Pair F) :
    GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t)) g a b s x u ↔
      GraphExistence.Solves (fun t => -generator F ha h1 (c.κ t) (c.B t))
        (fun t => pair F (g t)) a b s (pair F x) (fun t => pair F (u t)) :=
  reversal (pair F) (pair_involutive F) (fun t => generator F ha h1 (c.κ t) (c.B t))
    (a := a) (b := b) (fun _ ht => pair_generator F (GraphEndpoint.freeze ha h1 c ht)) g s x u

/-- At negative frequency the source term is −iκ N̄ and the radial
kernel is still Gκ. Both directions follow by the same involution. -/
theorem graph_iff (c : Coeff δ M a b) (ha : 0 < α) (h1 : α < 1)
    (N : ℝ → Space F n) (s : ℝ) (x : Space F n) (u : ℝ → Space F n) :
    GraphFront.Solution F n ha h1 c.κ c.B N a b s x u ↔
      GraphExistence.Solves (fun t => -graphOperator F ha h1 n (c.κ t) (c.B t))
        (fun t => (-Complex.I * (c.κ t:ℂ)) • jet (both F) n (N t)) a b s
        (jet (both F) n x) (fun t => jet (both F) n (u t)) := by
  have h := reversal (jet (both F) n) (jet_involutive (both F) n)
    (fun t => graphOperator F ha h1 n (c.κ t) (c.B t))
    (a := a) (b := b) (fun _ ht => jet_operator F n (GraphEndpoint.freeze ha h1 c ht))
    (fun t => (Complex.I * (c.κ t:ℂ)) • N t) s x u
  simp only [jet_smul,map_mul,Complex.conj_I,Complex.conj_ofReal] at h
  exact h

end Evolution

section Selection
open Indefinite (flat bracket correction target)
open GraphEndpoint (Selected Projected)
variable {α δ M a b s Q : ℝ} {d : ℕ} {F : Front}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b}

theorem bracket_pair (u v : Pair F) :
    bracket (flat (H F)) (pair F u) (pair F v) = conj (bracket (flat (H F)) u v) := by
  rw [pair_apply,pair_apply,Indefinite.bracket_pair,Indefinite.bracket_pair,map_add]
  exact congrArg₂ (· + ·) (WeightedBlock.star_inner F _ _) (WeightedBlock.star_inner F _ _)

theorem correction_pair (v : Pair F) (z : ℂ) :
    pair F (correction (flat (H F)) v z) = correction (flat (H F)) (pair F v) (conj z) := by
  rw [correction,correction,pair_smul,map_div₀,map_pow,Complex.conj_ofReal,pair_norm]
  rw [pair_apply,pair_apply]
  rfl

theorem target_pair (hs : a ≤ s) (Y g : ℝ → Pair F) :
    target (flat (H F)) (fun t => pair F (Y t)) (fun t => pair F (g t)) s 0 a =
      conj (target (flat (H F)) Y g s 0 a) := by
  simp only [target,bracket_pair,zero_sub,map_neg,intervalIntegral.integral_of_le hs,
    integral_conj]

/-- At the negative frequency the selected normal solves the reversed
homogeneous equation. The complex target and correction use the same
Hermitian bracket as on the positive branch. -/
def NegativeProjected (F : Front) (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (s : ℝ) (y : Pair F) (g X : ℝ → Pair F) : Prop :=
  ∃ Y : ℝ → Pair F,
    GraphExistence.Solves (fun t => -generator F ha h1 (c.κ t) (c.B t)) (fun _ => 0) a s s y Y ∧
    GraphExistence.Solves (fun t => -generator F ha h1 (c.κ t) (c.B t)) g a b a
      (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s 0 a)) X

def NegativeSelected (F : Front) (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (s : ℝ) (y : Pair F) (p : Exceptional.Branch) (g X : ℝ → Pair F) : Prop :=
  match p with
  | .zeroInitial => GraphExistence.Solves (fun t => -generator F ha h1 (c.κ t) (c.B t)) g a b a 0 X
  | .terminalZero => NegativeProjected F ha h1 c b y g X
  | .terminalEarly => NegativeProjected F ha h1 c s y g X

theorem projected_iff (h : EvolutionGrowth.Regime α Q a b d c.κ c.B) (hs : s ∈ Icc a b)
    (ha : 0 < α) (h1 : α < 1) (y : Pair F) (g X : ℝ → Pair F) :
    Projected F ha h1 c s y g X ↔
      NegativeProjected F ha h1 c s (pair F y) (fun t => pair F (g t)) (fun t => pair F (X t)) := by
  have hr := h.restrict le_rfl hs.1 hs.2
  constructor
  · rintro ⟨Y,hY,he,hX⟩
    have hw := hr.solves_iff.mpr hY
    rw [he] at hw
    have hn := (energy_iff (c.until hs.2) ha h1 _ _ _ _).mp hw
    simp only [map_zero] at hn
    refine ⟨_,hn,?_⟩
    have hz := (energy_iff c ha h1 _ _ _ _).mp hX
    rw [correction_pair,← target_pair hs.1] at hz
    exact hz
  · rintro ⟨Z,hZ,hX⟩
    let Y t := pair F (Z t)
    have hy : (fun t => pair F (Y t)) = Z := funext fun _ => pair_involutive F _
    have hw := (energy_iff (c.until hs.2) ha h1 (fun _ => 0) s y Y).mpr (by
      rw [hy]
      simp only [map_zero]
      exact hZ)
    have he := hw.2.1
    refine ⟨Y,hr.solves_iff.mp ?_,he,?_⟩
    · rw [he]
      exact hw
    · apply (energy_iff c ha h1 _ _ _ _).mpr
      rw [correction_pair,← target_pair hs.1,hy,show pair F (Y a) = Z a from congrFun hy a]
      exact hX

theorem selected_iff (h : EvolutionGrowth.Regime α Q a b d c.κ c.B) (hs : s ∈ Icc a b)
    (ha : 0 < α) (h1 : α < 1) (y : Pair F) (p : Exceptional.Branch) (g X : ℝ → Pair F) :
    Selected F ha h1 c s y p g X ↔
      NegativeSelected F ha h1 c s (pair F y) p (fun t => pair F (g t)) (fun t => pair F (X t)) := by
  cases p with
  | zeroInitial =>
    have he := energy_iff c ha h1 g a 0 X
    rw [map_zero] at he
    exact he
  | terminalZero => exact projected_iff (c := c) h (right_mem_Icc.mpr h.ab) ha h1 y g X
  | terminalEarly => exact projected_iff (c := c) h hs ha h1 y g X

/-- Existence, uniqueness and the uniform graph estimate at the
negative frequency. Only the source is conjugated before applying the
positive-frequency theorem. -/
theorem negative_selection {n : ℕ} {D : Exceptional.Parameters} {k : ℝ}
    (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : GraphEndpoint.Control ha h1 F n Q) (hs : s ∈ Icc a b)
    {x : Space F n} (hx : GraphEndpoint.Cost Q (GraphEndpoint.freeze ha h1 c hs)
      (GraphEndpoint.freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) x (D.branch k))
    {g : ℝ → Pair F} (hg : IntervalIntegrable g volume a b) :
    ∃ X, NegativeSelected F ha h1 c s (pair F (iota F n x)) (D.branch k) g X ∧
      (∀ V, NegativeSelected F ha h1 c s (pair F (iota F n x)) (D.branch k) g V →
        EqOn X V (Icc a b)) ∧
      (D.branch k = .terminalZero →
        bracket (flat (H F)) (pair F (iota F n x)) (X b) = 0) ∧
      (D.branch k = .terminalEarly →
        bracket (flat (H F)) (pair F (iota F n x)) (X s) = 0) ∧
      ∃ f : Space F n, iota F n f = X a ∧ ‖f‖ ≤ GraphEndpoint.factor Q d n * ‖X a‖ := by
  have hg' : IntervalIntegrable (fun t => pair F (g t)) volume a b :=
    ⟨(pair F).integrable_comp hg.1, (pair F).integrable_comp hg.2⟩
  obtain ⟨X,hX,hu,hb,hs',f,hf,hf'⟩ := GraphEndpoint.energy_selection h hc hs hx hg'
  have he (V : ℝ → Pair F) := selected_iff (c := c) h hs ha h1 (iota F n x) (D.branch k)
    (fun t => pair F (g t)) V
  simp only [pair_involutive F _] at he
  refine ⟨_,(he X).mp hX,?_,?_,?_,jet (both F) n f,?_,?_⟩
  · intro V hV
    have hv := he fun t => pair F (V t)
    simp only [pair_involutive F _] at hv
    intro t ht
    exact (congrArg (pair F) (hu _ (hv.mpr hV) ht)).trans (pair_involutive F _)
  · intro hz
    change bracket _ _ (pair F (X b)) = 0
    rw [bracket_pair,hb hz,map_zero]
  · intro hz
    change bracket _ _ (pair F (X s)) = 0
    rw [bracket_pair,hs' hz,map_zero]
  · rw [iota_jet,hf]
  · change ‖jet (both F) n f‖ ≤ GraphEndpoint.factor Q d n * ‖pair F (X a)‖
    rw [jet_norm,pair_norm]
    exact hf'

/-- The zero-initial-value branch does not require a polynomial lower
bound on the radial frequency. -/
theorem negative_zero (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (hab : a ≤ b) (s : ℝ) (y : Pair F) {g : ℝ → Pair F} (hg : IntervalIntegrable g volume a b) :
    ∃ X, NegativeSelected F ha h1 c s y .zeroInitial g X ∧
      (∀ V, NegativeSelected F ha h1 c s y .zeroInitial g V → EqOn X V (Icc a b)) ∧
      X a = 0 := by
  have hA := generator_continuousOn F ha h1 c.positiveκ c.contκ c.nonnegativeB c.contB
  obtain ⟨X,hX,hu⟩ := GraphExistence.strong_exists_unique hA.neg hg (left_mem_Icc.mpr hab) 0
  exact ⟨X,hX,hu,hX.2.1⟩

end Selection
end Gsqg.GraphNegative
