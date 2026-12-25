module

public import Gsqg.GraphScale
public import Gsqg.SourceTuple
public import Gsqg.GevreyBump

@[expose] public section

/-!
# The frozen wave and the actual kernel in the source of Lemma 5.8

Changing the horizontal scale costs one derivative of an input.
The truncation error is integrable even for quadratic terms, since
the far field of the first vertical kernel derivative has an extra
power of decay. Both comparisons are made before summing frequencies.
-/

noncomputable section
open MeasureTheory Set Real Finset
open scoped Gsqg.GraphFront
namespace Gsqg.SourceTupleDiff

open ModeIntegral (Family)
open VerticalJet (Jet component)
open ModeCount (Index degree multiplicity)
open GevreyBump (ρ)

variable {n : ℕ} {d l f α lo hi : ℝ} {E : Set ℝ} [CompactSpace E]

theorem cutoff_measurable (d : ℝ) : Measurable fun r => ρ (r/d) :=
  GevreyBump.measurable.comp (measurable_id.div_const d)

theorem cutoff_bound (d r : ℝ) : |ρ (r/d)| ≤ 1 := GevreyBump.abs_le _

section Family

variable (P : Family (Fin n) E 2)

/-- Insert only the fixed horizontal cutoff. -/
def cut (d : ℝ) : Family (Fin n) E 2 :=
  { P with
    χ := fun r => ρ (r/d)
    cutoff := cutoff_measurable d
    cutoff_bound := cutoff_bound d }

def cutCost (α c : ℝ) (q : ℝ → ℂ) :=
  c * GraphScale.profileCost q 1 * (12 * 2^(α+1) / (α+1))

theorem cutCost_nonneg : 0 ≤ cutCost P.α P.c P.q := by
  have hc := P.nonneg
  have ha := P.alpha_pos
  have hq := (norm_nonneg _).trans (GraphScale.profile_cost_bound P (by norm_num : 0 ≤ 1) 0)
  unfold cutCost
  positivity

def amplitude (k : Fin n → ℝ) := ∏ j, ‖P.A j (k j)‖

theorem amplitude_nonneg (k : Fin n → ℝ) : 0 ≤ amplitude P k :=
  prod_nonneg (fun _ _ => norm_nonneg _)

theorem cut_term (hχ : P.χ = fun _ => 1) (hd : 8 ≤ d)
    {a : Index (Fin n)} (ha : (∑ j, a j) ≤ 1) (k : Fin n → ℝ) (y : E) :
    ‖(cut P d).term a 0 k y - P.term a 0 k y‖ ≤
      cutCost P.α P.c P.q * 8^n * d^(-1-P.α) * amplitude P k := by
  have hn : 2 ≤ n := by simpa using P.card
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq
    (show n-2 ≤ (univ : Finset (Fin n)).card by simp)
  let g := fun j => Compactness.rep (component E 2 (a (some j)) (P.A j (k j)))
  let L := fun j => ‖component E 2 (a (some j)) (P.A j (k j))‖ +
    ‖component E 2 (a (some j)+1) (P.A j (k j))‖
  have hm (j) : Measurable (g j) := by
    unfold g
    rw [← KernelFubini.ext_eq_rep]
    exact ModeContinuity.ext_measurable
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet _
  have hr := (ModeLeibniz.degree_le a none).trans ha
  have h := Schur.cutoff_sup (s:=S) (l:=L) (m:=n-1) k P.scale P.alpha_pos P.alpha_lt
    P.nonneg hd GevreyBump.measurable GevreyBump.range GevreyBump.cutoff.plateau
    (P.regular.continuous_iteratedDeriv (a none) (Nat.cast_le.mpr (by omega)))
    (GraphScale.profile_cost_bound P hr) (fun _ ht => P.support_iterated (by omega) ht) hm
    (b := fun j => ‖P.A j (k j)‖)
    (fun j _ ht => (ModeIntegral.bound_rep _ ht).trans (VerticalJet.norm_component_le _ _ _ _))
    (fun j _ _ ht _ hu => GraphScale.chord P _ ((ModeLeibniz.degree_le a (some j)).trans ha) ht hu)
    (by rw [Fintype.card_fin]; omega) (by omega) y.property
  dsimp only at h
  rw [show n-1+1=n by omega] at h
  simp only [Family.term,Multilinear.spectral,cut,hχ,Fintype.card_fin,← mul_sub,
    norm_mul,Multilinear.norm_phase,one_mul]
  refine h.trans_eq ?_
  unfold cutCost amplitude
  ring

theorem cut_coord (hχ : P.χ = fun _ => 1) (hd : 8 ≤ d)
    {r : ℕ} (hr : r ≤ 1) (k : Fin n → ℝ) :
    ‖component E 2 r ((cut P d).coefficientJet 0 k - P.coefficientJet 0 k)‖ ≤
      cutCost P.α P.c P.q * 16^n * d^(-1-P.α) * amplitude P k := by
  have hC := cutCost_nonneg P
  have hA := amplitude_nonneg P k
  have hd' : 0 < d := by linarith
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro y
  have hr' : r ≤ 2 := by omega
  rw [map_sub,sub_apply,(cut P d).coefficientJet_leibniz hr',
    P.coefficientJet_leibniz hr',← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ a ∈ degree (Fin n) r, (multiplicity a:ℝ) *
        (cutCost P.α P.c P.q * 8^n * d^(-1-P.α) * amplitude P k) := by
      refine sum_le_sum fun a ha => ?_
      rw [← mul_sub,norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (cut_term P hχ hd
        ((ModeCount.mem_degree.mp ha).trans_le hr) k y) (Nat.cast_nonneg _)
    _ ≤ 2^n * (cutCost P.α P.c P.q * 8^n * d^(-1-P.α) * amplitude P k) := by
      rw [← sum_mul,← Nat.cast_sum,ModeCount.degree_mass,Fintype.card_fin]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h : (n+1)^r ≤ 2^n := (pow_le_pow_right₀ (by omega : 1 ≤ n+1) hr).trans
        (by rw [pow_one]; exact Nat.lt_two_pow_self)
      exact_mod_cast h
    _ = _ := by rw [show (16:ℝ) = 2*8 by norm_num,mul_pow]; ring

theorem cut_jet (hχ : P.χ = fun _ => 1) (hd : 8 ≤ d) (k : Fin n → ℝ) :
    ‖ModeVarying.lower (by norm_num : 1 ≤ 2)
      ((cut P d).coefficientJet 0 k - P.coefficientJet 0 k)‖ ≤
      2*cutCost P.α P.c P.q * 16^n * d^(-1-P.α) * amplitude P k := by
  rw [GraphTame.norm_range]
  refine (sum_le_sum (s:=Finset.range 2) (g:=fun _ =>
    cutCost P.α P.c P.q * 16^n * d^(-1-P.α) * amplitude P k) (fun r hr => ?_)).trans_eq ?_
  · have h := Nat.le_of_lt_succ (mem_range.mp hr)
    rw [ModeVarying.lower_component _ h]
    exact cut_coord P hχ hd h k
  · rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

def total (k : Fin n → ℝ) := ∏ j, ((1+|k j|)*‖P.A j (k j)‖)

theorem total_nonneg (k : Fin n → ℝ) : 0 ≤ total P k :=
  prod_nonneg (fun _ _ => by positivity)

theorem amplitude_le (k : Fin n → ℝ) : amplitude P k ≤ total P k :=
  prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ =>
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

theorem term_factor {L : ℝ} (hL : 0 ≤ L) (i : Fin n) (S : Finset (Fin n)) (j : Fin n)
    (t : ℝ) : GraphScale.factor P L i S j t ≤
       (1+L) * ((1+|t|)*‖P.A j t‖) := by
  have hsum (r : ℕ) (hr : r ≤ 2) :
      ∑ p ∈ Finset.range (r+1), ModeCount.value P.A j p t ≤ ‖P.A j t‖ := by
    rw [GraphTame.norm_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hr))
      (fun _ _ _ => norm_nonneg _)
  rw [GraphScale.factor,← mul_assoc]
  split
  · exact mul_le_mul (by nlinarith [abs_nonneg t,mul_nonneg hL (abs_nonneg t)])
      (hsum 1 (by norm_num)) (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · rw [ModeCount.ell]
    exact mul_le_mul (by nlinarith [abs_nonneg t]) (hsum _ (by split <;> norm_num))
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem sum_factors {L : ℝ} (hL : 0 ≤ L) (k : Fin n → ℝ) :
    (∑ i, ∑ S ∈ GraphScale.subsets 1 i, ∏ j, GraphScale.factor P L i S j (k j)) ≤
      2^n * (2^n * ((1+L)^n * total P k)) := by
  have ht := total_nonneg P k
  have one (i : Fin n) :
      (∑ S ∈ GraphScale.subsets 1 i, ∏ j, GraphScale.factor P L i S j (k j)) ≤
        2^n * ((1+L)^n * total P k) := by
    refine (sum_le_sum (g := fun _ => (1+L)^n * total P k) (fun S _ => ?_)).trans ?_
    · refine (prod_le_prod₀ (fun j _ => GraphScale.factor_nonneg P hL i S j _)
        (fun j _ => term_factor P hL i S j (k j))).trans_eq ?_
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,total]
    · rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : (GraphScale.subsets 1 i).card ≤ 2^n := by
        refine (Finset.card_le_card (Finset.subset_univ _)).trans_eq ?_
        rw [card_univ,Fintype.card_finset,Fintype.card_fin]
      exact_mod_cast hc
  refine (sum_le_sum (s:=univ) (fun i _ => one i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le)
    (by positivity)

theorem scale_jet (hf : 0 ≤ f) (hfl : f ≤ P.lambda) (k : Fin n → ℝ) :
    ‖ModeVarying.lower (by norm_num : 1 ≤ 2)
      (P.coefficientJet 0 k - (GraphScale.rescale P f hf).coefficientJet 0 k)‖ ≤
      |GraphScale.constant P.α P.c P.q 1| * (32*(1+P.lambda))^n *
        |P.lambda-f| * total P k := by
  have hp : 0 ≤ ∑ i, ∑ S ∈ GraphScale.subsets 1 i,
      ∏ j, GraphScale.factor P P.lambda i S j (k j) :=
    sum_nonneg fun i _ => sum_nonneg fun S _ => prod_nonneg fun j _ =>
      GraphScale.factor_nonneg P P.scale i S j _
  have h := GraphScale.tuple_bound P hf k
  rw [max_eq_left hfl] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (abs_nonneg _))
      (sum_factors P P.scale k) hp (by positivity)).trans_eq ?_)
  rw [show (32:ℝ)=8*2*2 by norm_num,mul_pow,mul_pow,mul_pow]
  ring

end Family

section Scalar
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem combine {A B D M T R δ : ℝ} {x y z : X} (hn : 2 ≤ n)
    (hlo : 0 < lo) (hl : lo ≤ l) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hM : 1 ≤ M) (ha : A ≤ M) (hb : B ≤ M) (ho : lo⁻¹ ≤ M)
    (hT : 16 ≤ T) (hd : D ≤ T) (hd' : 0 ≤ D) (ht : 32*(1+l) ≤ T)
    (hx : ‖x-y‖ ≤ A * 16^n * δ * R)
    (hy : ‖y-z‖ ≤ B * (32*(1+l))^n * |l-f| * R)
    (hz : ‖z‖ ≤ D^n * R) :
    ‖x - (f/l) • z‖ ≤ (3*M*T)^n * (|l-f|+δ) * R := by
  have hmp : 0 ≤ M := zero_le_one.trans hM
  have htp : 0 ≤ T := by linarith
  have hlp := hlo.trans_le hl
  have hscale : |1-f/l| ≤ M * |l-f| := by
    rw [show 1-f/l = (l-f)/l by field_simp,abs_div,abs_of_pos hlp,div_eq_inv_mul]
    have h : l⁻¹ ≤ lo⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hlo hl
    exact mul_le_mul_of_nonneg_right (h.trans ho) (abs_nonneg _)
  let U := M * T^n * (|l-f|+δ) * R
  have h₁ : ‖x-y‖ ≤ U := by
    refine hx.trans ?_
    unfold U
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by norm_num) hT n) (by positivity) hmp)
        (le_add_of_nonneg_left (abs_nonneg _)) hδ (by positivity)) hR
  have h₂ : ‖y-z‖ ≤ U := by
    refine hy.trans ?_
    unfold U
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul hb (pow_le_pow_left₀ (by positivity) ht n) (by positivity) hmp)
        (le_add_of_nonneg_right hδ) (abs_nonneg _) (by positivity)) hR
  have h₃ : ‖z - (f/l) • z‖ ≤ U := by
    rw [show z - (f/l) • z = (1-f/l) • z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul hscale hz (norm_nonneg _) (by positivity)).trans ?_
    calc
      M * |l-f| * (D^n*R) = M * D^n * |l-f| * R := by ring
      _ ≤ U := by
        unfold U
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd' hd n) hmp)
          (le_add_of_nonneg_right hδ) (abs_nonneg _) (by positivity)) hR
  have tri (u v w : X) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  refine ((tri x y _).trans (add_le_add h₁
    ((tri y z _).trans (add_le_add h₂ h₃)))).trans ?_
  rw [show U+(U+U) = 3*M*T^n*(|l-f|+δ)*R by unfold U; ring,mul_pow]
  have h : 1 ≤ 3*M := by linarith
  have hm := le_self_pow₀ h (by omega : n ≠ 0)
  gcongr

end Scalar

section Fronts

open Weighted (Front both)
open GraphFront (signed lower)
open WaveResolvent (Space)
open SourceTuple (atom)
variable (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)

theorem lower_le (u : Space F 2) : ‖lower F (by norm_num : 1 ≤ 2) u‖ ≤ ‖u‖ := by
  rw [GraphTame.norm_range,GraphTame.norm_range u]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by norm_num : 1+1 ≤ 2+1)) (fun _ _ _ => norm_nonneg _))
  exact sum_le_sum fun r hr => le_of_eq (congrArg norm (GraphFront.lower_component F
    (by norm_num : 1 ≤ 2) u r (Nat.le_of_lt_succ (mem_range.mp hr))))

/-- The same continuous multilinear map as in the source series, now
evaluated on a wave supplying one extra vertical derivative. -/
theorem lower_atom (l : ℝ) (hl : 0 ≤ l) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hb : ∀ r, |χ r| ≤ 1) (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 2) :
    let P : Family (Fin n) (both F) 2 :=
      { WaveKernel.family F he ha h1 l hl 2 (by norm_num) hn a with
        χ := χ, cutoff := hχ, cutoff_bound := hb }
    ModeVarying.lower (by norm_num : 1 ≤ 2) (P.coefficientJet 0 (fun j => (t j:ℝ))) =
      atom F he ha h1 l hl χ hχ hb n t (fun j => lower F (by norm_num : 1 ≤ 2) (a j)) := by
  intro P
  rw [SourceTuple.atom_eq F he ha h1 l hl χ hχ hb hn]
  refine ModeVarying.lower_eq _ P.pieces P.unique ?_
  ext y
  rw [Family.coefficientJet_zero,Family.coefficientJet_zero]
  simp only [Family.term,P,SourceTuple.family,WaveKernel.family,Pi.zero_apply,
    GraphFront.lower_component _ _ _ _ (by norm_num : 0 ≤ 1)]

set_option maxHeartbeats 650000 in
theorem estimate (hlo : 0 < lo) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f l d : ℝ}, ∀ hf : f ∈ Icc lo hi, ∀ hfl : f ≤ l,
      l ≤ 2*f → 8 ≤ d → ∀ {n : ℕ}, 2 ≤ n →
        ∀ t : Fin n → ℤ, ∀ a : Fin n → Jet (both F) 2,
        ‖SourceTuple.atScale F he ha h1 l ((hlo.le.trans hf.1).trans hfl) d n t
            (fun i => lower F (by norm_num : 1 ≤ 2) (a i)) -
          (f/l) • atom F he ha h1 f (hlo.le.trans hf.1)
            (fun _ => 1) measurable_const (fun _ => by simp) n t
            (fun i => lower F (by norm_num : 1 ≤ 2) (a i))‖ ≤
          C^n * (|l-f|+d^(-1-α)) * ∏ i, ((1+|(t i:ℝ)|) * ‖a i‖) := by
  let c := HeatKernel.coefficient α
  let A := 2*cutCost α c (signed F)
  let B := |GraphScale.constant α c (signed F) 1|
  let M := max (max 1 lo⁻¹) (max A B)
  obtain ⟨D,hD,hb⟩ := SourceTuple.bounded F he ha h1 |hi| (abs_nonneg _)
  let T := max 16 (max D (32*(1+2*|hi|)))
  have hM : 1 ≤ M := (le_max_left ..).trans (le_max_left ..)
  have hT : 16 ≤ T := le_max_left ..
  have hD' : D ≤ T := (le_max_left ..).trans (le_max_right ..)
  refine ⟨3*M*T,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hM) ((by norm_num : (1:ℝ) ≤ 16).trans hT),?_⟩
  intro f l d hf hfl hl hd n hn t a
  have hf₀ := hlo.le.trans hf.1
  have hl₀ := hf₀.trans hfl
  have hd₀ : 0 < d := by linarith
  have hf' := hf.2.trans (le_abs_self hi)
  have hl' : 32*(1+l) ≤ T :=
    le_trans (by linarith : 32*(1+l) ≤ 32*(1+2*|hi|)) ((le_max_right ..).trans (le_max_right ..))
  let P := WaveKernel.family F he ha h1 l hl₀ 2 (by norm_num) hn a
  let k := fun i => (t i : ℝ)
  let b := fun i => lower F (by norm_num : 1 ≤ 2) (a i)
  let y := atom F he ha h1 l hl₀ (fun _ => 1) measurable_const (fun _ => by simp) n t b
  refine combine (y:=y) (A:=A) (B:=B) hn hlo (hf.1.trans hfl) (by positivity)
    (prod_nonneg fun i _ => by positivity) hM
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_left ..)) hT hD' (zero_le_one.trans hD) hl' ?_ ?_ ?_
  · have h := cut_jet P rfl hd k
    rw [map_sub] at h
    unfold y b SourceTuple.atScale
    rw [← lower_atom F he ha h1 l hl₀ (fun r => ρ (r/d)) (cutoff_measurable d) (cutoff_bound d) hn,
      ← lower_atom F he ha h1 l hl₀ (fun _ => 1) measurable_const (fun _ => by simp) hn]
    have hc := cutCost_nonneg P
    exact h.trans (mul_le_mul_of_nonneg_left (amplitude_le P k) (by positivity))
  · have h := scale_jet P hf₀ hfl k
    rw [map_sub] at h
    unfold y b
    rw [← lower_atom F he ha h1 l hl₀ (fun _ => 1) measurable_const (fun _ => by simp) hn,
      ← lower_atom F he ha h1 f hf₀ (fun _ => 1) measurable_const (fun _ => by simp) hn]
    exact h
  · let Z := atom F he ha h1 f hf₀ (fun _ => 1) measurable_const (fun _ => by simp) n t
    refine (Z.le_opNorm_mul_prod_of_le (m:=b) (fun i => lower_le F (a i))).trans ?_
    rw [prod_mul_distrib,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb f hf₀ hf' (fun _ => 1) measurable_const (fun _ => by simp) n t)
      (prod_nonneg fun _ _ => norm_nonneg _)


/-- A single constant for both operator norms and the change of
operator. Its choice precedes the arity, cutoff and frequency tuple. -/
theorem uniform (hlo : 0 < lo) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f l d : ℝ}, ∀ hf : f ∈ Icc lo hi, ∀ hfl : f ≤ l,
      l ≤ 2*f → 8 ≤ d →
      let M := SourceTuple.atScale F he ha h1 l ((hlo.le.trans hf.1).trans hfl) d
      let N := atom F he ha h1 f (hlo.le.trans hf.1) (fun _ => 1) measurable_const (fun _ => by simp)
      (∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℤ, ‖M n t‖ ≤ C^n * ∏ i, (1+|(t i:ℝ)|)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℤ, ‖N n t‖ ≤ C^n * ∏ i, (1+|(t i:ℝ)|)) ∧
      ∀ {δ : ℝ}, |l-f|+d^(-1-α) ≤ δ → ∀ n : ℕ, 2 ≤ n →
        ∀ (t : Fin n → ℤ) (a : Fin n → Space F 2),
          ‖M n t (lower F (by norm_num : 1 ≤ 2) ∘ a) -
            (f/l) • N n t (lower F (by norm_num : 1 ≤ 2) ∘ a)‖ ≤
          C^n * δ * ∏ i, ((1+|(t i:ℝ)|) * ‖a i‖) := by
  obtain ⟨B,hB,hb⟩ := estimate F he ha h1 (hi:=hi) hlo
  obtain ⟨D,hD,hd⟩ := SourceTuple.bounded F he ha h1 (2*|hi|) (by positivity)
  let C := max B D
  have hB' : B ≤ C := le_max_left ..
  have hD' : D ≤ C := le_max_right ..
  refine ⟨C,hB.trans hB',?_⟩
  intro f l d hf hfl hl hδ M N
  have ht : l ≤ 2*|hi| := hl.trans
    (mul_le_mul_of_nonneg_left (hf.2.trans (le_abs_self hi)) (by norm_num))
  have bound (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 2*|hi|)
      (χ : ℝ → ℝ) (hχ : Measurable χ) (hx' : ∀ r, |χ r| ≤ 1)
      (n : ℕ) (t : Fin n → ℤ) :
      ‖atom F he ha h1 x hx χ hχ hx' n t‖ ≤ C^n * ∏ i, (1+|(t i:ℝ)|) :=
    (hd x hx h χ hχ hx' n t).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hD) hD' _) (prod_nonneg fun _ _ => by positivity))
  refine ⟨fun n _ => bound l ((hlo.le.trans hf.1).trans hfl) ht
    (fun r => ρ (r/d)) (cutoff_measurable d) (cutoff_bound d) n,
    fun n _ => bound f (hlo.le.trans hf.1) (hfl.trans ht)
      (fun _ => 1) measurable_const (fun _ => by simp) n,?_⟩
  intro δ he' n hn t a
  have hdp : 0 < d := by linarith
  exact (hb hf hfl hl hδ hn t a).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hB) hB' _) he' (by positivity)
      (pow_nonneg (zero_le_one.trans (hB.trans hB')) _)) (prod_nonneg fun _ _ => by positivity))

end Fronts

end Gsqg.SourceTupleDiff
