module

public import Gsqg.GraphEndpoint
public import Gsqg.WeightedFlow

@[expose] public section

/-!
# The real subspace in Definition 4.3

The real structure for a fixed positive frequency is conjugation on the
first component and negative conjugation on the second. It commutes with
the generator. The bracket of two fixed vectors is purely imaginary and
the correction in the selection rule therefore preserves the real space.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
open Gsqg.Weighted (Front H Pair μ plus both)
open Gsqg.WeightedBlock (Regime physical IsReal)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.GraphContinuity
open Gsqg.GraphEndpoint (Selected Projected)
open Gsqg.Indefinite (flat bracket correction target)

namespace Gsqg.GraphSymmetry

section RealStructure

variable (F : Front)

/-- Fixed-point condition on the two weighted L² coordinates, modulo
null sets. This does not assert endpoint values for either coordinate. -/
def RealForm (v : Pair F) : Prop :=
  IsReal F v.fst ∧ IsReal F (Complex.I • v.snd)

def reflect : Pair F →L[ℝ] Pair F :=
  let c := WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)
  let j := WeightedFlow.reflect (μ F)
  c.symm.toContinuousLinearMap.comp ((j.prodMap (-j)).comp c.toContinuousLinearMap)

theorem reflect_apply (v : Pair F) :
    reflect F v = WithLp.toLp 2 (star v.fst,-star v.snd) := by
  change WithLp.toLp 2 (WeightedFlow.reflect (μ F) v.fst,-WeightedFlow.reflect (μ F) v.snd) = _
  rw [WeightedFlow.reflect_apply,WeightedFlow.reflect_apply]

theorem reflect_fst (v : Pair F) : (reflect F v).fst = star v.fst := by
  rw [reflect_apply]; rfl

theorem reflect_snd (v : Pair F) : (reflect F v).snd = -star v.snd := by
  rw [reflect_apply]; rfl

theorem star_eq {v : H F} (hv : IsReal F v) : star v = v := by
  apply Lp.ext
  filter_upwards [WeightedBlock.star_ae F v,hv] with x he hi
  rw [he]
  exact Complex.ext (by simp) (by simp [hi])

theorem fixed_iff (v : Pair F) : reflect F v = v ↔ RealForm F v := by
  constructor
  · intro hv
    have h₁ := reflect_fst F v
    have h₂ := reflect_snd F v
    rw [hv] at h₁ h₂
    refine ⟨WeightedBlock.isReal_of_star F h₁.symm, WeightedBlock.isReal_of_star F ?_⟩
    rw [WeightedFlow.star_scaled, Complex.conj_I, neg_smul, ← smul_neg, ← h₂]
  · rintro ⟨h₁,h₂⟩
    have he := star_eq F h₂
    rw [WeightedFlow.star_scaled, Complex.conj_I, neg_smul, ← smul_neg] at he
    apply (WeightedConjugacy.coords F).injective
    apply Prod.ext
    · exact (reflect_fst F v).trans (star_eq F h₁)
    · exact (reflect_snd F v).trans ((smul_right_injective _ Complex.I_ne_zero) he)

theorem reflect_smul (z : ℂ) (v : Pair F) :
    reflect F (z • v) = conj z • reflect F v := by
  rw [reflect_apply,reflect_apply]
  change WithLp.toLp 2 (star (z • v.fst),-star (z • v.snd)) =
    WithLp.toLp 2 (conj z • star v.fst,conj z • -star v.snd)
  rw [WeightedFlow.star_scaled,WeightedFlow.star_scaled,smul_neg]

theorem reflect_swap (v : Pair F) :
    reflect F ((flat (H F)).op v) = -((flat (H F)).op (reflect F v)) := by
  rw [reflect_apply,reflect_apply]
  change WithLp.toLp 2 (star v.snd,-star v.fst) =
    WithLp.toLp 2 (- -star v.snd,-star v.fst)
  rw [neg_neg]

theorem reflect_block (r : Regime) (v : Pair F) :
    reflect F (WeightedConjugacy.block F (physical r) v) =
      WeightedConjugacy.block F (physical r) (reflect F v) := by
  rw [reflect_apply,reflect_apply]
  let P := physical r
  change WithLp.toLp 2 (star ((-Complex.I * P.κ) • WeightedBlock.K F P v.snd),
    -star ((-Complex.I * P.κ) • WeightedBlock.D F P v.fst)) =
    WithLp.toLp 2 ((-Complex.I * P.κ) • WeightedBlock.K F P (-star v.snd),
      (-Complex.I * P.κ) • WeightedBlock.D F P (star v.fst))
  rw [WeightedFlow.star_scaled, WeightedFlow.star_scaled, WeightedBlock.star_K,
    WeightedBlock.star_D, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
    neg_neg, map_neg, neg_mul, neg_smul, smul_neg, neg_neg, neg_smul]

theorem bracket_imaginary {v w : Pair F} (hv : reflect F v = v) (hw : reflect F w = w) :
    conj (bracket (flat (H F)) v w) = -bracket (flat (H F)) v w := by
  have h : bracket (flat (H F)) (reflect F v) (reflect F w) =
      -conj (bracket (flat (H F)) v w) := by
    rw [Indefinite.bracket_pair, Indefinite.bracket_pair, reflect_fst, reflect_fst,
      reflect_snd, reflect_snd, inner_neg_left, inner_neg_right,
      WeightedBlock.star_inner, WeightedBlock.star_inner, map_add]
    ring
  rw [hv,hw] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem wave_fixed {v : Pair F} (hv : reflect F v = v) :
    reflect F (Complex.I • (flat (H F)).op v) = Complex.I • (flat (H F)).op v := by
  rw [reflect_smul,reflect_swap,hv,Complex.conj_I,neg_smul,smul_neg,neg_neg]

theorem correction_fixed {v : Pair F} (hv : reflect F v = v) {z : ℂ} (hz : conj z = -z) :
    reflect F (correction (flat (H F)) v z) = correction (flat (H F)) v z := by
  rw [correction,reflect_smul,reflect_swap,hv,map_div₀,hz,map_pow,Complex.conj_ofReal,
    neg_div,neg_smul,smul_neg,neg_neg]

end RealStructure

section Graph
variable (F : Front) (n : ℕ)

theorem pointwise (v : Pair F) :
    reflect F v = v ↔ ∀ᵐ y ∂μ F, conj (v.fst y) = v.fst y ∧ -conj (v.snd y) = v.snd y := by
  have he : ∀ᵐ y ∂μ F, (reflect F v).fst y = conj (v.fst y) ∧
      (reflect F v).snd y = -conj (v.snd y) := by
    filter_upwards [WeightedBlock.star_ae F v.fst,WeightedBlock.star_ae F v.snd,
      Lp.coeFn_neg (star v.snd)] with y h₁ h₂ h₃
    rw [reflect_fst,reflect_snd,h₁,h₃,Pi.neg_apply,h₂]
    exact ⟨rfl,rfl⟩
  constructor
  · intro hv
    rw [hv] at he
    exact he.mono fun _ h => ⟨h.1.symm,h.2.symm⟩
  · intro h
    apply (WeightedConjugacy.coords F).injective
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [he,h] with _ ha hb
      exact ha.1.trans hb.1
    · filter_upwards [he,h] with _ ha hb
      exact ha.2.trans hb.2

/-- The real structure is equivalent to the graph symmetry everywhere
on both closed faces, including the four endpoints. -/
theorem graph_iff (u : Space F n) :
    RealForm F (iota F n u) ↔
      ∀ x ∈ both F, toFun F n u (-x) = -conj (toFun F n u x) := by
  rw [← fixed_iff,pointwise]
  constructor
  · intro hv
    obtain ⟨hr,hl⟩ := (Weighted.ae_split F).mp (embed_ae F n u)
    obtain ⟨h₁,h₂⟩ := Weighted.energy_formula F (iota F n u)
    rw [iota_apply] at h₁ h₂
    have he : ∀ᵐ x ∂μ F, toFun F n u (-x) = -conj (toFun F n u x) := by
      filter_upwards [hr,hl,h₁,h₂,hv] with x hpos hneg h₁ h₂ hx
      rw [← hpos,← hneg,h₁,h₂,map_div₀,Complex.conj_ofReal,map_add,hx.1,neg_eq_iff_eq_neg.mp hx.2]
      ring
    have hc : ContinuousOn (toFun F n u) (both F) := GraphExistence.rep_continuousOn _
    have hp : ContinuousOn (toFun F n u) (plus F) := hc.mono subset_union_left
    have hm : ContinuousOn (fun x => toFun F n u (-x)) (plus F) :=
      hc.comp continuous_neg.continuousOn (fun _ hy => Or.inr (by simpa using hy))
    have hall := Weighted.continuous_unique F hm (Complex.continuous_conj.comp_continuousOn hp).neg he
    intro x hx
    rcases hx with h|h
    · exact hall h
    · have h' := congrArg (fun z : ℂ => -conj z) (hall (show -x ∈ plus F from h))
      simpa only [Pi.neg_apply,Function.comp_apply,neg_neg,map_neg,starRingEnd_self_apply] using h'.symm
  · intro h
    filter_upwards [Weighted.ae_plus F,iota_coordinates F n u] with y hy hv
    rw [hv.1,hv.2,h y (Or.inl hy)]
    simp only [map_div₀,map_mul,map_add,map_sub,map_neg,Complex.conj_ofReal,
      starRingEnd_self_apply,map_ofNat]
    constructor <;> ring

end Graph

section Evolution
variable {F : Front} {α δ M a b s Q : ℝ} {d : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b}
    {g X Y : ℝ → Pair F} {x y : Pair F}

/-- The frozen generator commutes with the real structure for every
choice of the two coefficients in their physical ranges. -/
theorem commutes (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (t : ℝ) (ht : t ∈ Icc a b) (v : Pair F) :
    reflect F (generator F ha h1 (c.κ t) (c.B t) v) =
      generator F ha h1 (c.κ t) (c.B t) (reflect F v) := by
  rw [generator_apply F ha h1 (c.positiveκ t ht) (c.nonnegativeB t ht),
    generator_apply F ha h1 (c.positiveκ t ht) (c.nonnegativeB t ht)]
  exact reflect_block F _ v

theorem invariant (hs : s ∈ Icc a b) (hx : reflect F x = x)
    (hg : IntervalIntegrable g volume a b)
    (hreal : ∀ᵐ t ∂volume.restrict (Icc a b), reflect F (g t) = g t)
    (hX : GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
      g a b s x X) :
    ∀ t ∈ Icc a b, reflect F (X t) = X t := by
  have hA := generator_continuousOn F ha h1 c.positiveκ c.contκ c.nonnegativeB c.contB
  have hw := GraphExistence.intertwine (reflect F) (commutes ha h1 c) hX
  have hv : GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
      g a b s x (fun t => reflect F (X t)) := by
    refine ⟨hw.1,hw.2.1.trans hx,?_⟩
    filter_upwards [hw.2.2,(ae_restrict_iff' measurableSet_Icc).mp hreal] with t ht he h
    rw [← he h]
    exact ht h
  obtain ⟨_,_,hu⟩ := GraphExistence.strong_exists_unique hA hg hs x
  exact fun _ h => ((hu _ hv).symm.trans (hu _ hX)) h

theorem normal_fixed (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) c.κ
      (fun t => GraphInitial.diagonal F ha h1 (c.κ t) (c.B t)) Y a s)
    (hy : reflect F (Y s) = Y s) :
    ∀ t ∈ Icc a s, reflect F (Y t) = Y t :=
  invariant (c := c.until hs.2) (ha := ha) (h1 := h1) (right_mem_Icc.mpr hs.1)
    hy intervalIntegrable_const (Filter.Eventually.of_forall fun _ => map_zero _)
    ((h.restrict le_rfl hs.1 hs.2).solves_iff.mpr hY)

theorem target_imaginary (hs : s ∈ Icc a b)
    (hY : ∀ t ∈ Icc a s, reflect F (Y t) = Y t)
    (hg : ∀ᵐ t ∂volume.restrict (Icc a b), reflect F (g t) = g t) :
    conj (target (flat (H F)) Y g s 0 a) = -target (flat (H F)) Y g s 0 a := by
  have hm : Ioc a s ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)
  have he : (∫ t in Ioc a s, conj (bracket (flat (H F)) (Y t) (g t))) =
      ∫ t in Ioc a s, -bracket (flat (H F)) (Y t) (g t) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset hm hg]
      with t ht hg'
    exact bracket_imaginary F (hY t (Ioc_subset_Icc_self ht)) hg'
  rw [target, zero_sub, map_neg, intervalIntegral.integral_of_le hs.1, ← integral_conj, he,
    integral_neg]

theorem projected_fixed (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b) (hy : reflect F y = y) (hg : IntervalIntegrable g volume a b)
    (hreal : ∀ᵐ t ∂volume.restrict (Icc a b), reflect F (g t) = g t)
    (hX : Projected F ha h1 c s y g X) :
    ∀ t ∈ Icc a b, reflect F (X t) = X t := by
  obtain ⟨Y,hY,he,hX⟩ := hX
  have hw := normal_fixed (c := c) h hs hY (by rw [he]; exact hy)
  exact invariant (c := c) (ha := ha) (h1 := h1) (left_mem_Icc.mpr h.ab)
    (correction_fixed F (hw a (left_mem_Icc.mpr hs.1)) (target_imaginary hs hw hreal))
    hg hreal hX

/-- Preservation of the real subspace for every L¹ energy forcing in
that subspace almost everywhere. -/
theorem selected_real (h : EvolutionGrowth.Regime α Q a b d c.κ c.B) (hs : s ∈ Icc a b)
    {p : Exceptional.Branch} (hy : reflect F y = y) (hg : IntervalIntegrable g volume a b)
    (hreal : ∀ᵐ t ∂volume.restrict (Icc a b), RealForm F (g t))
    (hX : Selected F ha h1 c s y p g X) :
    ∀ t ∈ Icc a b, RealForm F (X t) := by
  have hr := hreal.mono fun _ ht => (fixed_iff F _).mpr ht
  intro t ht
  apply (fixed_iff F _).mp
  cases p with
  | zeroInitial =>
    exact invariant (c := c) (ha := ha) (h1 := h1) (left_mem_Icc.mpr h.ab)
      (map_zero _) hg hr hX t ht
  | terminalZero =>
    exact projected_fixed (c := c) (ha := ha) (h1 := h1) h (right_mem_Icc.mpr h.ab)
      hy hg hr hX t ht
  | terminalEarly =>
    exact projected_fixed (c := c) (ha := ha) (h1 := h1) h hs hy hg hr hX t ht

end Evolution

section Terminals
open GraphEndpoint (freeze Data Tests)
variable {F : Front} {α δ M a b s Q k l : ℝ} {d n : ℕ}
    {ha : 0 < α} {h1 : α < 1} {c : Coeff δ M a b}
    {D : Exceptional.Parameters}

/-- The canonical ground state has real representative and the factor i
makes the second coordinate imaginary. -/
theorem ground_fixed {v : H F} (hv : IsReal F v) :
    reflect F (WithLp.toLp 2 (0,Complex.I • v)) = WithLp.toLp 2 (0,Complex.I • v) := by
  rw [reflect_apply]
  change WithLp.toLp 2 (star (0 : H F),-star (Complex.I • v)) = _
  have hz : star (0 : H F) = 0 := by
    rw [← WeightedFlow.reflect_apply,map_zero]
  rw [hz,WeightedFlow.star_scaled,star_eq F hv,Complex.conj_I,neg_smul,neg_neg]

theorem mode_fixed {r : Regime} {τ : ℝ} {p : H F × H F}
    (hp : WeightedBlock.RealPair F (physical r) τ p) (t : ℝ) :
    reflect F (ModeScale.eigenmode F p t Complex.I) = ModeScale.eigenmode F p t Complex.I := by
  rw [reflect_apply]
  change WithLp.toLp 2 (star p.1,-star ((Complex.I * (t:ℂ)) • p.2)) = _
  rw [star_eq F hp.2.1,WeightedFlow.star_scaled,star_eq F hp.2.2,map_mul,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul,neg_neg]
  rfl

/-- Discharge the real-subspace hypothesis at both actual endpoints,
using the strict growth test for the decaying mode. -/
theorem data_fixed (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l) {y : Pair F}
    (hy : Data F (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) l y (D.branch k)) :
    reflect F y = y := by
  let r := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
  unfold Exceptional.Parameters.branch at hy
  split at hy
  · change y = 0 at hy
    rw [hy,map_zero]
  next =>
    split at hy
    next hg =>
      change y = GraphEndpoint.decay F r l at hy
      rw [hy]
      rw [ht.growth] at hg
      have hc : CriticalBand.Crossing F r.hα r.h1 r.hB l := ht.final
      have hlt : r.κ < l := lt_of_not_ge fun he => by
        change l ≤ c.κ b at he
        rw [Band.growth_right he] at hg
        exact hg.not_ge ht.nonneg
      have hm := hc.left _ ⟨r.hk,hlt⟩
      rw [HyperplaneGrowth.input_eq] at hm
      obtain ⟨_,_,_,_,hu⟩ := WeightedBlock.uniform_bounds r.hα r.h1
      have hb := hu F (hc.thin.small r.hα r.h1) r rfl
      exact mode_fixed (r := r) (Dispersion.front_root hb hm).2.2.2 _
    next =>
      obtain ⟨v,hv,rfl⟩ := hy
      exact ground_fixed (hv.nonnegative.mono fun _ ht => ht.2)

theorem source_real (F : Front) (n : ℕ) (κ : ℝ → ℝ) (N : ℝ → Space F n) (t : ℝ)
    (he : ∀ x ∈ both F, toFun F n (N t) (-x) = conj (toFun F n (N t) x)) :
    RealForm F (source F n κ N t) := by
  rw [source, ← map_smul, graph_iff]
  intro x hx
  have h (z : ℂ) (v : Space F n) (u : ℝ) :
      toFun F n (z • v) u = z * toFun F n v u := by
    simp only [toFun,map_smul,VerticalJet.rep_smul,Pi.smul_apply,smul_eq_mul]
  rw [h,h,he x hx,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_mul,
    neg_neg]

/-- On either selected branch the graph of the solution has the signed
reflection law on all of E for each time, even when the source satisfies
its own reflection law only for almost all times. -/
theorem selector_symmetry (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l) {x : Space F n}
    (hx : Data F (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) l (iota F n x) (D.branch k))
    {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b)
    (he : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ y ∈ both F, toFun F n (N t) (-y) = conj (toFun F n (N t) y)) :
    ∀ t ∈ Icc a b, ∀ y ∈ both F,
      toFun F n (selector ha h1 c hN hs x D k t) (-y) =
        -conj (toFun F n (selector ha h1 c hN hs x D k t) y) := by
  have hr := selected_real h hs (data_fixed hs ht hx)
    (GraphEnergy.source_integrable h.ab c.contκ hN)
    (he.mono fun t hu => source_real F n c.κ N t hu)
    (GraphEndpoint.selector_energy h ha h1 hs hN x D k)
  exact fun t ht => (graph_iff F n _).mp (hr t ht)

/-- The wave starts in the direction iY(a)♭. The auxiliary normal,
the entire forward wave and every real normalization have the same
reflection law. -/
theorem wave_symmetry (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l) {x : Space F n}
    (hx : Data F (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) l (iota F n x) (D.branch k))
    (w : ℝ) :
    ∀ t ∈ Icc a b, ∀ y ∈ both F,
      toFun F n (w • rawWave ha h1 c hs x t) (-y) =
        -conj (toFun F n (w • rawWave ha h1 c hs x t) y) := by
  obtain ⟨hY,he⟩ := GraphEndpoint.auxiliary_energy h ha h1 hs x
  have hy := normal_fixed (c := c) h hs hY (by
    change iota F n (auxiliary ha h1 c hs x s) = iota F n x at he
    rw [he]
    exact data_fixed hs ht hx)
  have hw := solve_energy ha h1 c (N := fun _ => 0) intervalIntegrable_const
    (left_mem_Icc.mpr h.ab) (waveMap F n (auxiliary ha h1 c hs x a))
  have hz : source F n c.κ (fun _ => 0) = (fun _ => 0) := by
    funext t
    simp [source]
  rw [hz,waveMap_apply] at hw
  have hf := invariant (c := c) (ha := ha) (h1 := h1) (left_mem_Icc.mpr h.ab)
    (wave_fixed F (hy a (left_mem_Icc.mpr hs.1))) intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ => map_zero _) hw
  intro t ht
  apply (graph_iff F n _).mp
  apply (fixed_iff F _).mp
  change reflect F (GraphContinuity.lift F n (w • rawWave ha h1 c hs x t)) = GraphContinuity.lift F n (w • rawWave ha h1 c hs x t)
  rw [map_smul, map_smul]
  exact congrArg (fun z : Pair F => w • z) (hf t ht)

/-- The symmetry clause of Definition 4.3. In the far frequency ranges
even the lower bound on the physical frequency is unnecessary. -/
theorem ev_symmetry (hs : s ∈ Icc a b) (ht : Tests F ha h1 c hs D k l)
    (hr : D.k₁ ≤ k → k ≤ 7/2 → EvolutionGrowth.Regime α Q a b d c.κ c.B)
    {y : Pair F} {g X : ℝ → Pair F}
    (hy : Data F (freeze ha h1 c hs)
      (freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))) l y (D.branch k))
    (hg : IntervalIntegrable g volume a b)
    (hreal : ∀ᵐ t ∂volume.restrict (Icc a b), RealForm F (g t))
    (hX : Selected F ha h1 c s y (D.branch k) g X) :
    ∀ t ∈ Icc a b, RealForm F (X t) := by
  by_cases h : D.k₁ ≤ k ∧ k ≤ 7/2
  · exact selected_real (c := c) (ha := ha) (h1 := h1)
      (hr h.1 h.2) hs (data_fixed hs ht hy) hg hreal hX
  have hz : D.branch k = .zeroInitial := by
    unfold Exceptional.Parameters.branch
    apply ite_eq_left
    by_contra! hc
    exact h ⟨hc.1,hc.2.1⟩
  rw [hz] at hX
  have he := invariant (c := c) (ha := ha) (h1 := h1)
    (left_mem_Icc.mpr (hs.1.trans hs.2)) (map_zero _) hg
    (hreal.mono fun _ hu => (fixed_iff F _).mpr hu) hX
  exact fun t hu => (fixed_iff F _).mp (he t hu)

end Terminals

end Gsqg.GraphSymmetry
