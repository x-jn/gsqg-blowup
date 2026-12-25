module

public import Gsqg.KernelSeries
public import Gsqg.TameNorm
public import Gsqg.CompositionCauchy
public import Gsqg.CompositionSeries

@[expose] public section

/-!
# Two first derivatives of an exterior composition (nl:N4)(d)

At an auxiliary scale r ≤ 1 we insert one factor r for each derivative,
including r² on the mixed derivative. This is a submultiplicative norm.
Choosing r inversely proportional to the graph norms permits an ordinary
Taylor series argument with a uniform geometric ratio, followed by one loss
of r⁻². The argument works on the mixed measure and on the first-strip grid.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace Gsqg.CompositionFirst
open VerticalJet AnalyticGraph GraphFrequency StarProduct

variable {μ : Measure ℝ} {ρ L r : ℝ}

/-- Real value of the (1,m) norm, used only for finite graphs. -/
def size (μ : Measure ℝ) (ρ L : ℝ) {X : Type*} [NormedAddCommGroup X] (u : ℝ → X) :=
  (mass μ 1 ρ L u).toReal

section Size

variable {X : Type*} [NormedAddCommGroup X] {u v w : ℝ → X}

theorem nonneg (μ : Measure ℝ) (ρ L : ℝ) (u : ℝ → X) : 0 ≤ size μ ρ L u :=
  ENNReal.toReal_nonneg

theorem triangle (hu : IsGraph μ 1 ρ L u)
    (h : ∀ᵐ k ∂μ, ‖w k‖ ≤ ‖u k‖ + ‖v k‖) :
    mass μ 1 ρ L w ≤ mass μ 1 ρ L u + mass μ 1 ρ L v := by
  have hm : AEMeasurable (fun k => ‖u k‖ₑ * Wiener.joint 1 ρ L k) μ :=
    hu.measurable.eNorm.mul (Wiener.measurable_joint ..).aemeasurable
  unfold mass
  rw [← lintegral_add_left' hm]
  apply lintegral_mono_ae
  filter_upwards [h] with k hk
  rw [← add_mul]
  apply mul_le_mul_left
  simpa only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm] using
    ENNReal.ofReal_le_ofReal hk

theorem sub_graph (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v) :
    IsGraph μ 1 ρ L (u-v) := by
  refine ⟨hu.measurable.sub hv.measurable, ?_⟩
  exact (triangle (v := v) hu (ae_of_all _ fun k => norm_sub_le _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hu.finite,hv.finite⟩)

theorem shrink (hu : IsGraph μ 1 ρ L u) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    IsGraph μ 1 ρ (r*L) u ∧ size μ ρ (r*L) u ≤ size μ ρ L u := by
  have h : mass μ 1 ρ (r*L) u ≤ mass μ 1 ρ L u := by
    simpa using TameNorm.compare_mass (μ := μ) (ρ := ρ) (mul_nonneg hr hL) hL
      (le_refl 1) (by simpa using mul_le_of_le_one_left hL hr') u
  exact ⟨⟨hu.measurable,h.trans_lt hu.finite⟩,ENNReal.toReal_mono hu.finite.ne h⟩

theorem rescale (hu : IsGraph μ 1 ρ L u) (hL : 0 ≤ L) (hr : 0 < r) (hr' : r ≤ 1) :
    r * size μ ρ L u ≤ size μ ρ (r*L) u := by
  have hf := (shrink hu hL hr.le hr').1.finite
  have h := TameNorm.compare_mass (μ := μ) (ρ := ρ) hL (mul_nonneg hr.le hL)
    (one_le_inv₀ hr |>.mpr hr') (by rw [inv_mul_cancel_left₀ hr.ne']) u
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), le_inv_mul_iff₀ hr] at hh
  exact hh

theorem split_weight (hu : IsGraph μ 1 ρ L u) (hr : 0 ≤ r) :
    size μ ρ (r*L) u ≤ (mass μ 0 ρ L u).toReal + r * size μ ρ L u := by
  have hm : AEMeasurable (fun k => ‖u k‖ₑ * Wiener.joint 0 ρ L k) μ :=
    hu.measurable.eNorm.mul (Wiener.measurable_joint ..).aemeasurable
  have h : mass μ 1 ρ (r*L) u ≤ mass μ 0 ρ L u + ENNReal.ofReal r * mass μ 1 ρ L u := by
    unfold mass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hm]
    apply lintegral_mono
    intro k
    simp only [Wiener.joint,Wiener.horizontal,pow_one,pow_zero,mul_one,
      mul_assoc r L |k|, ENNReal.ofReal_mul hr]
    simp only [mul_add,mul_one]
    apply add_le_add le_rfl
    apply le_add_left
    apply le_of_eq
    ac_rfl
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := r)) hu.finite.ne
  have hf' := (hu.mono (Nat.zero_le _) le_rfl).finite.ne
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf',hf⟩) h
  rw [ENNReal.toReal_add hf' hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at hh
  exact hh

variable [NormedSpace ℂ X]

theorem synthesis_sub (hu : Integrable u μ) (hv : Integrable v μ) (x : ℝ) :
    synth μ (u-v) x = synth μ u x - synth μ v x := by
  unfold synth
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub (Push.integrable_phase (S := fun k => k) hu measurable_id x)
    (Push.integrable_phase (S := fun k => k) hv measurable_id x)

variable [CompleteSpace X]

theorem triangle_synth (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v) (hw : IsGraph μ 1 ρ L w)
    (he : ∀ x, synth μ w x = synth μ u x + synth μ v x) :
    size μ ρ L w ≤ size μ ρ L u + size μ ρ L v := by
  have hu' := hu.integrable hρ
  have hv' := hv.integrable hρ
  have h : w =ᵐ[μ] u+v := by
    apply hm.injective (hw.integrable hρ) (hu'.add hv')
    funext x
    rw [he]
    unfold synth
    simp only [Pi.add_apply,smul_add]
    exact (integral_add (Push.integrable_phase (S := fun k => k) hu' measurable_id x)
      (Push.integrable_phase (S := fun k => k) hv' measurable_id x)).symm
  have hl : ∀ᵐ k ∂μ, ‖w k‖ ≤ ‖u k‖ + ‖v k‖ := by
    filter_upwards [h] with k hk using hk.symm ▸ norm_add_le _ _
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.finite.ne,hv.finite.ne⟩)
    (triangle hu hl)
  rw [ENNReal.toReal_add hu.finite.ne hv.finite.ne] at h'
  exact h'

end Size
variable {E : Set ℝ} [CompactSpace E] {u v w : ℝ → Jet E 1}

def part (i : Fin 2) (u : ℝ → Jet E 1) (k : ℝ) := coord E 1 i (u k)

theorem graph_part (hu : IsGraph μ 1 ρ L u) (i : Fin 2) :
    IsGraph μ 1 ρ L (part i u) :=
  (hu.contract (coord E 1 i) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => (norm_coord_le E 1 i z).trans_eq (one_mul _).symm))).1

theorem synth_part (hu : IsGraph μ 1 ρ L u) (hρ : 0 ≤ ρ) (i : Fin 2) (x : ℝ) :
    synth μ (part i u) x = coord E 1 i (synth μ u x) :=
  synth_map _ (hu.integrable hρ) x

theorem size_parts (hu : IsGraph μ 1 ρ L u) :
    size μ ρ L u = size μ ρ L (part 0 u) + size μ ρ L (part 1 u) := by
  have h : mass μ 1 ρ L u = mass μ 1 ρ L (part 0 u) + mass μ 1 ρ L (part 1 u) := by
    have hm : AEMeasurable (fun k => ‖part 0 u k‖ₑ * Wiener.joint 1 ρ L k) μ :=
      (graph_part hu 0).measurable.eNorm.mul (Wiener.measurable_joint ..).aemeasurable
    unfold mass
    rw [← lintegral_add_left' hm]
    apply lintegral_congr
    intro k
    rw [← add_mul, ← ofReal_norm, norm_eq_sum, Fin.sum_univ_two,
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
    rfl
  exact (congrArg ENNReal.toReal h).trans (ENNReal.toReal_add
    (graph_part hu 0).finite.ne (graph_part hu 1).finite.ne)

def scaled (μ : Measure ℝ) (ρ L r : ℝ) (u : ℝ → Jet E 1) :=
  size μ ρ (r*L) (part 0 u) + r * size μ ρ (r*L) (part 1 u)

theorem scaled_pos (hr : 0 ≤ r) (μ : Measure ℝ) (ρ L : ℝ) (u : ℝ → Jet E 1) :
    0 ≤ scaled μ ρ L r u := add_nonneg (nonneg ..) (mul_nonneg hr (nonneg ..))

theorem scaled_le (hu : IsGraph μ 1 ρ L u) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    scaled μ ρ L r u ≤ size μ ρ L u := by
  rw [size_parts hu]
  exact add_le_add (shrink (graph_part hu 0) hL hr hr').2
    ((mul_le_of_le_one_left (nonneg ..) hr').trans (shrink (graph_part hu 1) hL hr hr').2)

theorem scaled_small (hu : IsGraph μ 1 ρ L u) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    scaled μ ρ L r u ≤ (mass μ 0 ρ L (part 0 u)).toReal + r * size μ ρ L u := by
  rw [size_parts hu, mul_add, ← add_assoc]
  exact add_le_add (split_weight (graph_part hu 0) hr)
    (mul_le_mul_of_nonneg_left (shrink (graph_part hu 1) hL hr hr').2 hr)

theorem scaled_lower (hu : IsGraph μ 1 ρ L u) (hL : 0 ≤ L) (hr : 0 < r) (hr' : r ≤ 1) :
    r^2 * size μ ρ L u ≤ scaled μ ρ L r u := by
  rw [size_parts hu, mul_add, sq, mul_assoc, mul_assoc]
  exact add_le_add ((mul_le_of_le_one_left (mul_nonneg hr.le (nonneg ..)) hr').trans
    (rescale (graph_part hu 0) hL hr hr')) (mul_le_mul_of_nonneg_left
      (rescale (graph_part hu 1) hL hr hr') hr.le)

theorem conv (hm : StripMeasure μ) : (μ ∗ μ) ≪ μ := by
  rcases hm with rfl|⟨n,hn,rfl⟩
  · exact Wiener.mixed_conv_ac
  · exact Wiener.first_conv_ac n hn

variable [SigmaFinite μ]

theorem cmul (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    {a b : ℝ → C(E,ℂ)} (ha : IsGraph μ 1 ρ L a) (hb : IsGraph μ 1 ρ L b) :
    ∃ H : ℝ → C(E,ℂ), IsGraph μ 1 ρ L H ∧
      (∀ x, synth μ H x = synth μ a x * synth μ b x) ∧
      size μ ρ L H ≤ size μ ρ L a * size μ ρ L b := by
  obtain ⟨H,hH,he,hh⟩ := AnalyticGraph.product (conv hm)
    (ContinuousLinearMap.mul ℂ C(E,ℂ)) zero_le_one
    (fun a b => (norm_mul_le a b).trans_eq (by rw [one_mul])) ha hb hρ hL
  rw [ENNReal.ofReal_one,one_mul] at hh
  exact ⟨H,hH,he,(ENNReal.toReal_mono (ENNReal.mul_ne_top ha.finite.ne hb.finite.ne)
    hh).trans_eq ENNReal.toReal_mul⟩

theorem coord_one (a b : Jet E 1) :
    coord E 1 1 (prodCLM E 1 a b) = coord E 1 0 a * coord E 1 1 b +
      coord E 1 1 a * coord E 1 0 b := by
  rw [coord_prod]
  simp [component, Finset.sum_range_succ]

theorem mul_bound (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v) (hw : IsGraph μ 1 ρ L w)
    (he : ∀ x, synth μ w x = prodCLM E 1 (synth μ u x) (synth μ v x)) :
    scaled μ ρ L r w ≤ scaled μ ρ L r u * scaled μ ρ L r v := by
  have gu := (shrink hu hL hr hr').1
  have gv := (shrink hv hL hr hr').1
  have gw := (shrink hw hL hr hr').1
  have prod (i j : Fin 2) := cmul hm hρ (mul_nonneg hr hL) (graph_part gu i) (graph_part gv j)
  obtain ⟨a,ha,ea,ba⟩ := prod 0 0
  obtain ⟨b,hb,eb,bb⟩ := prod 0 1
  obtain ⟨c,hc,ec,bc⟩ := prod 1 0
  have he₀ : part 0 w =ᵐ[μ] a := by
    apply hm.injective ((graph_part gw 0).integrable hρ) (ha.integrable hρ)
    funext x
    rw [ea,synth_part gw hρ,synth_part gu hρ,synth_part gv hρ,he,coord_zero_prod]
  have he₁ := triangle_synth hm hρ hb hc (graph_part gw 1) (fun x => by
    rw [eb,ec,synth_part gw hρ,synth_part gu hρ,synth_part gu hρ,
      synth_part gv hρ,synth_part gv hρ,he,coord_one])
  have h₀ : size μ ρ (r*L) (part 0 w) = size μ ρ (r*L) a := by
    unfold size mass
    congr 1
    exact lintegral_congr_ae (he₀.mono fun k hk => by dsimp only; rw [hk])
  unfold scaled
  rw [h₀]
  apply (add_le_add ba (mul_le_mul_of_nonneg_left (he₁.trans (add_le_add bb bc)) hr)).trans
  nlinarith only [mul_nonneg (sq_nonneg r) (mul_nonneg
    (nonneg μ ρ (r*L) (part 1 u)) (nonneg μ ρ (r*L) (part 1 v)))]

variable {u' v' : ℝ → Jet E 1}

omit [SigmaFinite μ] in
theorem scaled_triangle (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v) (hw : IsGraph μ 1 ρ L w)
    (he : ∀ x, synth μ w x = synth μ u x + synth μ v x) :
    scaled μ ρ L r w ≤ scaled μ ρ L r u + scaled μ ρ L r v := by
  have gu := (shrink hu hL hr hr').1
  have gv := (shrink hv hL hr hr').1
  have gw := (shrink hw hL hr hr').1
  have h (i : Fin 2) := triangle_synth hm hρ (graph_part gu i) (graph_part gv i)
    (graph_part gw i) (fun x => by rw [synth_part gw hρ,synth_part gu hρ,
      synth_part gv hρ,he,map_add])
  exact (add_le_add (h 0) (mul_le_mul_of_nonneg_left (h 1) hr)).trans_eq (by unfold scaled; ring)

theorem mul_difference (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v)
    (hu' : IsGraph μ 1 ρ L u') (hv' : IsGraph μ 1 ρ L v')
    (hw : IsGraph μ 1 ρ L w)
    (he : ∀ x, synth μ w x = prodCLM E 1 (synth μ u x) (synth μ v x) -
      prodCLM E 1 (synth μ u' x) (synth μ v' x)) :
    scaled μ ρ L r w ≤ scaled μ ρ L r (u-u') * scaled μ ρ L r v +
      scaled μ ρ L r u' * scaled μ ρ L r (v-v') := by
  obtain ⟨A,hA,eA,_⟩ := profile_product (conv hm) (sub_graph hu hu') hv hρ hL
  obtain ⟨B,hB,eB,_⟩ := profile_product (conv hm) hu' (sub_graph hv hv') hρ hL
  apply le_trans _ (add_le_add (mul_bound hm hρ hL hr hr' (sub_graph hu hu') hv hA eA)
    (mul_bound hm hρ hL hr hr' hu' (sub_graph hv hv') hB eB))
  refine scaled_triangle hm hρ hL hr hr' hA hB hw ?_
  intro x
  rw [he,eA,eB,synthesis_sub (hu.integrable hρ) (hu'.integrable hρ),
    synthesis_sub (hv.integrable hρ) (hv'.integrable hρ),
    map_sub, map_sub]
  change _ = (prodCLM E 1 (synth μ u x) (synth μ v x) -
    prodCLM E 1 (synth μ u' x) (synth μ v x)) + _
  abel

/-- A pair of products by q copies of the graph. Each density is
simultaneously a choice for the individual and difference estimates. -/
theorem powers (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v) (hw : IsGraph μ 1 ρ L w)
    (su : scaled μ ρ L r u ≤ 1/28) (sv : scaled μ ρ L r v ≤ 1/28)
    (q : ℕ) :
    ∃ f g : ℝ → Jet E 1,
      IsGraph μ 1 ρ L f ∧ IsGraph μ 1 ρ L g ∧
      (∀ x, synth μ (part 0 f) x = synth μ (part 0 w) x * synth μ (part 0 u) x ^ q) ∧
      (∀ x, synth μ (part 0 g) x = synth μ (part 0 w) x * synth μ (part 0 v) x ^ q) ∧
      scaled μ ρ L r f ≤ scaled μ ρ L r w * (1/28)^q ∧
      scaled μ ρ L r g ≤ scaled μ ρ L r w * (1/28)^q ∧
      scaled μ ρ L r (f-g) ≤ scaled μ ρ L r w * (2/28)^q * 28 * scaled μ ρ L r (u-v) := by
  have nw := scaled_pos hr μ ρ L w
  have nd := scaled_pos hr μ ρ L (u-v)
  induction q with
  | zero =>
    refine ⟨w,w,hw,hw,by simp,by simp,by simp,by simp,?_⟩
    rw [sub_self]
    have hz : scaled μ ρ L r (0 : ℝ → Jet E 1) = 0 := by
      simp [scaled,size,mass,part]
    rw [hz]
    positivity
  | succ q ih =>
    obtain ⟨f,g,hf,hg,ef,eg,bf,bg,bd⟩ := ih
    obtain ⟨a,ha,ea,_⟩ := profile_product (conv hm) hf hu hρ hL
    obtain ⟨b,hb,eb,_⟩ := profile_product (conv hm) hg hv hρ hL
    refine ⟨a,b,ha,hb,?_,?_,?_,?_,?_⟩
    · intro x
      rw [synth_part ha hρ,ea,coord_zero_prod,← synth_part hf hρ,
        ← synth_part hu hρ,ef,pow_succ,mul_assoc]
    · intro x
      rw [synth_part hb hρ,eb,coord_zero_prod,← synth_part hg hρ,
        ← synth_part hv hρ,eg,pow_succ,mul_assoc]
    · rw [pow_succ,← mul_assoc]
      exact (mul_bound hm hρ hL hr hr' hf hu ha ea).trans
        (mul_le_mul bf su (scaled_pos hr ..) (by positivity))
    · rw [pow_succ,← mul_assoc]
      exact (mul_bound hm hρ hL hr hr' hg hv hb eb).trans
        (mul_le_mul bg sv (scaled_pos hr ..) (by positivity))
    · have he := mul_difference hm hρ hL hr hr' hf hu hg hv (sub_graph ha hb)
        (fun x => by rw [synthesis_sub (ha.integrable hρ) (hb.integrable hρ),ea,eb])
      apply he.trans
      have bg' := bg.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/28) (by norm_num : (1:ℝ)/28 ≤ 2/28) q) nw)
      exact (add_le_add (mul_le_mul bd su (scaled_pos hr ..) (by positivity))
        (mul_le_mul_of_nonneg_right bg' nd)).trans_eq (by rw [pow_succ]; ring)

section Sum

variable {K : ℝ} {F : ℕ → ℝ → Jet E 1}

omit [SigmaFinite μ] in
theorem convergence (hK : 0 ≤ K) (hF : ∀ q, IsGraph μ 1 ρ L (F q))
    (h : ∀ q, size μ ρ L (F q) ≤ K * (20/21)^q) :
    Wiener.Absolute μ (Wiener.joint 1 ρ L) F ∧
    size μ ρ L (fun k => ∑' q, F q k) ≤ 21 * K := by
  have hs : HasSum (fun q : ℕ => K * (20/21:ℝ)^q) (21*K) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 20/21)
      (by norm_num : (20:ℝ)/21 < 1)).mul_left K using 1
    ring
  have ht : (∑' q, mass μ 1 ρ L (F q)) ≤ ENNReal.ofReal (21*K) := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    apply tsum_le_tsum
    intro q
    exact (ENNReal.ofReal_toReal (hF q).finite.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h q))
  have hw : Wiener.Absolute μ (Wiener.joint 1 ρ L) F :=
    ⟨fun q => (hF q).measurable,ht.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hw,(ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((hw.bound (Wiener.measurable_joint ..)).trans ht)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))⟩

omit [SigmaFinite μ] in
theorem sum_part (hρ : 0 ≤ ρ) (hF : ∀ q, IsGraph μ 1 ρ L (F q))
    (hw : Wiener.Absolute μ (Wiener.joint 1 ρ L) F) (x : ℝ) :
    HasSum (fun q => synth μ (part 0 (F q)) x)
      (synth μ (part 0 (fun k => ∑' q, F q k)) x) := by
  simp_rw [synth_part (KernelSeries.sum_graph hw hρ) hρ,
    fun q => synth_part (hF q) hρ 0 x]
  exact (coord E 1 0).hasSum (KernelSeries.synth_hasSum hw hρ x)

omit [SigmaFinite μ] in
theorem sum_difference {G : ℕ → ℝ → Jet E 1} (hρ : 0 ≤ ρ)
    (hf : Wiener.Absolute μ (Wiener.joint 1 ρ L) F)
    (hg : Wiener.Absolute μ (Wiener.joint 1 ρ L) G) :
    size μ ρ L ((fun k => ∑' q, F q k) - (fun k => ∑' q, G q k)) =
      size μ ρ L (fun k => ∑' q, (F q - G q) k) := by
  unfold size mass
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hf.ae_summable (one_le_joint _ hρ _),
    hg.ae_summable (one_le_joint _ hρ _)] with k hk hk'
  simp only [Pi.sub_apply,hk.of_norm.tsum_sub hk'.of_norm]

end Sum

/-- The analytic convention at degree zero must control the undifferentiated
part only. Neither of the two derivatives is required to be small. -/
def Small (μ : Measure ℝ) (ρ L : ℝ) (u : ℝ → Jet E 1) :=
  mass μ 0 ρ L (part 0 u) ≤ ENNReal.ofReal (1/32)

omit [SigmaFinite μ] in
theorem small_scaled (hu : IsGraph μ 1 ρ L u) (su : Small μ ρ L u)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : r * size μ ρ L u ≤ 1/256) :
    scaled μ ρ L r u ≤ 1/28 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top su
  rw [ENNReal.toReal_ofReal (by norm_num)] at h
  exact (scaled_small hu hL hr hr').trans ((add_le_add h hs).trans (by norm_num))

/-- Two applications of the Taylor argument may use different auxiliary
scales. The constant is common to the two norm estimates. -/
def bound : ℝ := 21 * 28 * 256^2

theorem paired (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v)
    (su : Small μ ρ L u) (sv : Small μ ρ L v)
    {A : ℕ → ℝ → Jet E 1} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ q, IsGraph μ 1 ρ L (A q)) (ba : ∀ q, size μ ρ L (A q) ≤ K*(40/3)^q) :
    ∃ f g : ℝ → Jet E 1,
      IsGraph μ 1 ρ L f ∧ IsGraph μ 1 ρ L g ∧
      (∀ x, HasSum (fun q => synth μ (part 0 (A q)) x * synth μ (part 0 u) x ^ q)
        (synth μ (part 0 f) x)) ∧
      (∀ x, HasSum (fun q => synth μ (part 0 (A q)) x * synth μ (part 0 v) x ^ q)
        (synth μ (part 0 g) x)) ∧
      size μ ρ L f ≤ 21 * 256^2 * K * (1 + size μ ρ L u + size μ ρ L v)^2 ∧
      size μ ρ L (f-g) ≤ bound * K * (1 + size μ ρ L u + size μ ρ L v)^2 *
        size μ ρ L (u-v) := by
  have nu := nonneg μ ρ L u
  have nv := nonneg μ ρ L v
  have nd := nonneg μ ρ L (u-v)
  let R := 256 * (1 + size μ ρ L u + size μ ρ L v)
  have hR : 1 ≤ R := by unfold R; linarith
  have hRp := zero_lt_one.trans_le hR
  let r := R⁻¹
  have hr : 0 < r := inv_pos.mpr hRp
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ hR
  have hsu := small_scaled hu su hL hr.le hr'
    ((inv_mul_le_iff₀ hRp).mpr (by unfold R; linarith))
  have hsv := small_scaled hv sv hL hr.le hr'
    ((inv_mul_le_iff₀ hRp).mpr (by unfold R; linarith))
  choose F G hf hg ef eg bf bg bd using fun q => powers hm hρ hL hr.le hr' hu hv (ha q) hsu hsv q
  have hs (q : ℕ) := (scaled_le (ha q) hL hr.le hr').trans (ba q)
  have aux (q : ℕ) (z : ℝ → Jet E 1) (hz : IsGraph μ 1 ρ L z)
      (bz : scaled μ ρ L r z ≤ scaled μ ρ L r (A q) * (1/28)^q) :
      size μ ρ L z ≤ (R^2*K) * (20/21)^q := by
    rw [mul_assoc (R^2)]
    apply (inv_mul_le_iff₀ (sq_pos_of_pos hRp)).mp
    rw [← inv_pow]
    apply (scaled_lower hz hL hr hr').trans
    apply bz.trans
    calc
      _ ≤ K * (40/3)^q * (2/28)^q := mul_le_mul (hs q)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) q) (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc K, ← mul_pow]; norm_num
  have dif (q : ℕ) : size μ ρ L (F q-G q) ≤
      (R^2*K*28*size μ ρ L (u-v)) * (20/21)^q := by
    simp only [mul_assoc]
    apply (inv_mul_le_iff₀ (sq_pos_of_pos hRp)).mp
    rw [← inv_pow]
    apply (scaled_lower (sub_graph (hf q) (hg q)) hL hr hr').trans
    apply (bd q).trans
    calc
      _ ≤ K*(40/3)^q * (2/28)^q * 28 * size μ ρ L (u-v) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs q)
          (by positivity)) (by norm_num)) (scaled_le (sub_graph hu hv) hL hr.le hr')
          (scaled_pos hr.le ..) (by positivity)
      _ = _ := by rw [mul_assoc K ( _ ^ q) ( _ ^ q), ← mul_pow]; norm_num; ring
  obtain ⟨au,bu⟩ := convergence (by positivity : 0 ≤ R^2*K) hf (fun q => aux q _ (hf q) (bf q))
  obtain ⟨av,_⟩ := convergence (by positivity : 0 ≤ R^2*K) hg (fun q => aux q _ (hg q) (bg q))
  obtain ⟨_,ed⟩ := convergence (by positivity : 0 ≤ R^2*K*28*size μ ρ L (u-v))
    (fun q => sub_graph (hf q) (hg q)) dif
  refine ⟨_,_,KernelSeries.sum_graph au hρ,KernelSeries.sum_graph av hρ,?_,?_,?_,?_⟩
  · intro x
    simpa only [ef] using sum_part hρ hf au x
  · intro x
    simpa only [eg] using sum_part hρ hg av x
  · exact bu.trans_eq (by unfold R; ring)
  · rw [sum_difference hρ au av]
    exact ed.trans_eq (by unfold bound R; ring)

omit [SigmaFinite μ] in
theorem unique (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hp : LocalPieces E) (hd : UniqueDiffOn ℝ E)
    (hu : IsGraph μ 1 ρ L u) (hv : IsGraph μ 1 ρ L v)
    (he : ∀ x : ℝ, ∀ y : E, synth μ (part 0 u) x y = synth μ (part 0 v) x y) :
    u =ᵐ[μ] v := by
  apply hm.injective (hu.integrable hρ) (hv.integrable hρ)
  funext x
  apply coord_zero_injective E 1 hp hd
  rw [← synth_part hu hρ, ← synth_part hv hρ]
  ext y
  exact he x y

omit [SigmaFinite μ] in
theorem size_congr (h : u =ᵐ[μ] v) (ρ L : ℝ) :
    size μ ρ L u = size μ ρ L v := by
  unfold size mass
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

omit [SigmaFinite μ] in
theorem small_iff (hu : IsGraph μ 1 ρ L u) :
    Small μ ρ L u ↔ Wiener.bracket μ ρ (fun k => ‖part 0 u k‖ₑ) ≤ 1/32 := by
  simp only [Small, mass_bracket (graph_part hu 0).measurable,pow_zero,mul_one,
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 32),ENNReal.ofReal_one]
  norm_num

section Exterior

open ModeLeibniz (profile)
open scoped Gsqg.CompositionCauchy

variable {δ : ℝ} (P : CompositionCauchy.Field) (he : δ ≤ 1/10)

omit [SigmaFinite μ] in
/-- The exterior size on the right of (d) is precisely ε₁. -/
theorem epsilon_eq (μ : Measure ℝ) (ρ L : ℝ) :
    mass μ 1 ρ L P.ψ = Wiener.bracket μ ρ (fun k =>
      (1 + Wiener.horizontal L k) * ENNReal.ofReal (P.ψ k)) := by
  rw [mass_bracket P.ψ_measurable.aestronglyMeasurable]
  congr 1
  funext k
  rw [pow_one,← ofReal_norm,Real.norm_of_nonneg (P.ψ_nonneg k),mul_comm]

def coeff (q : ℕ) (k : ℝ) : Jet (profile δ) 1 :=
  VerticalJet.mk (profile δ) 1
    (fun i => if i = 0 then P.coeff he q k else ((q:ℂ)+1) • P.coeff he (q+1) k)
    (by
      intro i y hy
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change HasDerivWithinAt (Compactness.rep (P.coeff he q k))
        (Compactness.rep (((q:ℂ)+1) • P.coeff he (q+1) k) y) _ _
      rw [Compactness.rep_of_mem _ hy]
      exact P.coeff_deriv he q k ⟨y,hy⟩)

theorem part_coeff (q : ℕ) : part 0 (coeff P he q) = P.coeff he q := rfl

set_option maxHeartbeats 650000 in
theorem measurable_coeff (q : ℕ) : StronglyMeasurable (coeff P he q) := by
  let Y := C(profile δ,ℂ)
  let T : Y × Y → ArraySpace (profile δ) 1 := fun z =>
    WithLp.toLp 1 (fun i : Fin 2 => if i = 0 then z.1 else ((q:ℂ)+1) • z.2)
  have ht : Continuous T := by
    have hc : Continuous (fun z : Y × Y => fun i : Fin 2 =>
        if i = 0 then z.1 else ((q:ℂ)+1) • z.2) := by
      refine continuous_pi fun i => ?_
      by_cases hi : i = 0
      · simp only [hi,ite_true]
        exact continuous_fst
      · simp only [hi,ite_false]
        exact (continuous_snd : Continuous (fun z : Y × Y => z.2)).const_smul ((q:ℂ)+1)
    exact (PiLp.continuous_toLp 1 (fun _ : Fin 2 => Y)).comp hc
  apply (Embedding.comp_stronglyMeasurable_iff (g := fun z : Jet (profile δ) 1 => z.val)
    Topology.IsEmbedding.subtypeVal).mp
  change StronglyMeasurable (fun k => T (P.coeff he q k, P.coeff he (q+1) k))
  exact ht.comp_stronglyMeasurable
    ((P.coeff_measurable he q).prodMk (P.coeff_measurable he (q+1)))

theorem norm_coeff (q : ℕ) (k : ℝ) :
    ‖coeff P he q k‖ ≤ (8 * (40/3:ℝ)^q) * P.ψ k := by
  rw [norm_eq_sum,Fin.sum_univ_two]
  change ‖P.coeff he q k‖ + ‖((q:ℂ)+1) • P.coeff he (q+1) k‖ ≤ _
  have hc : ‖(q:ℂ)+1‖ = (q:ℝ)+1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  have hq : (q:ℝ)+1 ≤ 2^q := by
    clear hc
    induction q with
    | zero => norm_num
    | succ q ih => rw [Nat.cast_add_one,pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have hp := P.ψ_nonneg k
  rw [norm_smul,hc]
  apply (add_le_add (P.coeff_bound he q k)
    (mul_le_mul hq (P.coeff_bound he (q+1) k) (norm_nonneg _) (by positivity))).trans
  rw [pow_succ,show (40/3:ℝ) = 2*(20/3) by norm_num,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := q))
    (show 0 ≤ (20/3:ℝ)^q * P.ψ k by positivity), show 0 ≤ (20/3:ℝ)^q * P.ψ k by positivity]

omit [SigmaFinite μ] in
theorem coeff_graph (hp : IsGraph μ 1 ρ L P.ψ) (q : ℕ) :
    IsGraph μ 1 ρ L (coeff P he q) ∧
      size μ ρ L (coeff P he q) ≤ 8 * size μ ρ L P.ψ * (40/3)^q := by
  have h : ∀ᵐ k ∂μ, ‖coeff P he q k‖ ≤ (8*(40/3:ℝ)^q) * ‖P.ψ k‖ := by
    filter_upwards with k
    rw [Real.norm_of_nonneg (P.ψ_nonneg k)]
    exact norm_coeff P he q k
  have h' := mass_map_le (a := 1) (ρ := ρ) (L := L) (by positivity) h
  have hf : ENNReal.ofReal (8*(40/3:ℝ)^q) * mass μ 1 ρ L P.ψ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.finite
  refine ⟨⟨(measurable_coeff P he q).aestronglyMeasurable,h'.trans_lt hf⟩,?_⟩
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.finite.ne) h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hb
  exact hb.trans_eq (by unfold size; ring)

variable {z z' f g : ℝ → Jet (profile δ) 1}

def Represents (μ : Measure ℝ) (z f : ℝ → Jet (profile δ) 1) : Prop :=
  ∀ x : ℝ, ∀ y : profile δ,
    synth μ (part 0 f) x y = P.value μ x ((y:ℂ)+synth μ (part 0 z) x y)

omit [SigmaFinite μ] in
theorem identifies (hρ : 0 ≤ ρ) (hp : IsGraph μ 1 ρ L P.ψ)
    (hz : IsGraph μ 1 ρ L z) (sz : Small μ ρ L z)
    (hf : ∀ x, HasSum (fun q => synth μ (part 0 (coeff P he q)) x *
      synth μ (part 0 z) x ^ q) (synth μ (part 0 f) x)) :
    Represents P μ z f := by
  intro x y
  have hs := CompositionSeries.small_graph hρ ((small_iff hz).mp sz) x y
  have hi := hp.integrable hρ
  simp_rw [part_coeff] at hf
  exact (CompositionSeries.eval_sum (P.coeff_integrable hi he) hf x y).unique
    (P.taylor hi he x y hs)

include he in
/-- The first bound in (nl:N4)(d), with the exact Wiener norm and
the continuous and atomic input coefficients both included. -/
theorem composition (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hp : mass μ 1 ρ L P.ψ < ⊤) (hz : IsGraph μ 1 ρ L z) (sz : Small μ ρ L z) :
    ∃ f : ℝ → Jet (profile δ) 1, IsGraph μ 1 ρ L f ∧ Represents P μ z f ∧
      size μ ρ L f ≤ 8*bound*size μ ρ L P.ψ * (1 + size μ ρ L z)^2 := by
  have hP : IsGraph μ 1 ρ L P.ψ := ⟨P.ψ_measurable.aestronglyMeasurable,hp⟩
  have hh := coeff_graph P he hP
  obtain ⟨f,_,hf,_,ef,_,bf,_⟩ := paired hm hρ hL hz hz sz sz
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (nonneg μ ρ L P.ψ))
    (fun q => (hh q).1) (fun q => (hh q).2)
  refine ⟨f,hf,identifies P he hρ hP hz sz ef,bf.trans ?_⟩
  have hz' := nonneg μ ρ L z
  have hp' := nonneg μ ρ L P.ψ
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+size μ ρ L z+size μ ρ L z)
    (show 1+size μ ρ L z+size μ ρ L z ≤ 2*(1+size μ ρ L z) by linarith) 2
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [mul_pow]
  unfold bound
  nlinarith only [mul_nonneg hp' (sq_nonneg (1+size μ ρ L z))]

include he in
/-- The difference estimate in (nl:N4)(d) applies to arbitrary integrable
representatives of the two compositions. Uniqueness of all first
derivative coordinates follows from the geometry of the closed bands. -/
theorem difference (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hd : 0 < δ)
    (hp : mass μ 1 ρ L P.ψ < ⊤) (hz : IsGraph μ 1 ρ L z)
    (hz' : IsGraph μ 1 ρ L z') (sz : Small μ ρ L z) (sz' : Small μ ρ L z')
    (hf : IsGraph μ 1 ρ L f) (hg : IsGraph μ 1 ρ L g)
    (ef : Represents P μ z f) (eg : Represents P μ z' g) :
    IsGraph μ 1 ρ L (f-g) ∧ size μ ρ L (f-g) ≤
      8*bound*size μ ρ L P.ψ * (1 + size μ ρ L z + size μ ρ L z')^2 *
        size μ ρ L (z-z') := by
  have hP : IsGraph μ 1 ρ L P.ψ := ⟨P.ψ_measurable.aestronglyMeasurable,hp⟩
  have hh := coeff_graph P he hP
  obtain ⟨a,b,ha,hb,ea,eb,_,bd⟩ := paired hm hρ hL hz hz' sz sz'
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (nonneg μ ρ L P.ψ))
    (fun q => (hh q).1) (fun q => (hh q).2)
  have hloc : LocalPieces (profile δ) := by
    unfold profile ModeLeibniz.plus ModeLeibniz.minus
    rw [union_comm]
    exact localPieces_two_intervals (by linarith)
  have ha' := identifies P he hρ hP hz sz ea
  have hb' := identifies P he hρ hP hz' sz' eb
  have ufa := unique hm hρ hloc (ModeLeibniz.unique hd) hf ha
    (fun x y => (ef x y).trans (ha' x y).symm)
  have ugb := unique hm hρ hloc (ModeLeibniz.unique hd) hg hb
    (fun x y => (eg x y).trans (hb' x y).symm)
  exact ⟨sub_graph hf hg, (size_congr (ufa.sub ugb) ρ L).le.trans
    (bd.trans_eq (by ring))⟩

omit [SigmaFinite μ] in
/-- Every C⁰ coefficient constructed by the Taylor expansion or the divided
difference formula represents the same density as the first coordinate. -/
theorem agrees (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hf : IsGraph μ 1 ρ L f)
    (ef : Represents P μ z f)
    {U : ℝ → C(profile δ,ℂ)} (hu : Integrable U μ)
    (eU : ∀ x : ℝ, ∀ y : profile δ,
      synth μ U x y = P.value μ x ((y:ℂ)+synth μ (part 0 z) x y)) :
    part 0 f =ᵐ[μ] U := by
  apply hm.injective ((graph_part hf 0).integrable hρ) hu
  funext x
  ext y
  rw [ef x y,eU]



include he in
/-- Both outputs exist in the full norm. The difference is estimated in
that same norm, without a loss of analytic radius. -/
theorem first (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hd : 0 < δ)
    (hp : mass μ 1 ρ L P.ψ < ⊤) (hz : IsGraph μ 1 ρ L z)
    (hz' : IsGraph μ 1 ρ L z') (sz : Small μ ρ L z) (sz' : Small μ ρ L z') :
    ∃ f g : ℝ → Jet (profile δ) 1, IsGraph μ 1 ρ L f ∧ IsGraph μ 1 ρ L g ∧
      Represents P μ z f ∧ Represents P μ z' g ∧
      size μ ρ L f ≤ 8*bound*size μ ρ L P.ψ * (1 + size μ ρ L z)^2 ∧
      size μ ρ L g ≤ 8*bound*size μ ρ L P.ψ * (1 + size μ ρ L z')^2 ∧
      IsGraph μ 1 ρ L (f-g) ∧ size μ ρ L (f-g) ≤
        8*bound*size μ ρ L P.ψ * (1 + size μ ρ L z + size μ ρ L z')^2 *
          size μ ρ L (z-z') := by
  obtain ⟨f,hf,ef,bf⟩ := composition P he hm hρ hL hp hz sz
  obtain ⟨g,hg,eg,bg⟩ := composition P he hm hρ hL hp hz' sz'
  exact ⟨f,g,hf,hg,ef,eg,bf,bg,difference P he hm hρ hL hd hp hz hz' sz sz' hf hg ef eg⟩

end Exterior
end Gsqg.CompositionFirst
