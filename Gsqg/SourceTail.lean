module

public import Gsqg.StripWave
public import Gsqg.StripLinearLow
public import Gsqg.SlowLinear
public import Gsqg.GraphInitial
public import Gsqg.GraphScale
public import Gsqg.StripWaveTail
public import Gsqg.WaveVarying
public import Gsqg.SourceCutoff
public import Gsqg.SourceTuple
public import Gsqg.SourceTupleDiff
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Atomic estimates for the source at zero in Lemma 5.8

The wave and its tail live on the integer atoms of the mixed measure.
All envelopes are independent of time. We sum absolutely over the arity
and the tuple of input modes before grouping by output frequency. The
zero output is only removed after the multilinear expression is formed.
-/
noncomputable section
namespace Gsqg.SourceTail
set_option maxRecDepth 8000
open Filter Set MeasureTheory Real StripWave
open scoped BigOperators Gsqg.GraphFront

def W (a : ℕ) (r : ℝ) (k : ℤ) := (1 + |(k:ℝ)|)^a * exp (r*|(k:ℝ)|)

theorem W_pos (a : ℕ) (r : ℝ) (k : ℤ) : 0 < W a r k := by unfold W; positivity

theorem W_mono (a : ℕ) {r R : ℝ} (hr : r ≤ R) (k : ℤ) :
    W a r k ≤ W a R k := by
  unfold W
  gcongr

section Majorant
variable {E : Type*} [NormedAddCommGroup E] {I : Set ℝ} {a : ℕ}
  {ρ b : ℝ → ℝ} {x y : ℝ → ℤ → E} {A B : ℝ} {g : ℤ → ℝ}

/-- A common majorant of the fully weighted coefficient. -/
structure Bound (I : Set ℝ) (a : ℕ) (ρ b : ℝ → ℝ) (x : ℝ → ℤ → E)
    (A : ℝ) (g : ℤ → ℝ) : Prop where
  pos : ∀ k, 0 ≤ g k
  sum : Summable g
  cost : (∑' k, g k) ≤ A
  le : ∀ s ∈ I, ∀ k, W a (ρ s) k * ‖x s k‖ ≤ b s * g k

def peak (I : Set ℝ) (a : ℕ) (ρ b : ℝ → ℝ) (x : ℝ → ℤ → E) (k : ℝ) :=
  (1 + |k|)^a * ⨆ s : I, exp (ρ s * |k|) * ‖Mixed.assemble 0 (x s) k‖ / b s

def Size (I : Set ℝ) (a : ℕ) (ρ b : ℝ → ℝ) (x : ℝ → ℤ → E) (A : ℝ) :=
  (∃ g, Bound I a ρ b x A g) ∧ Integrable (peak I a ρ b x) Mixed.mixed ∧
    (∫ k, peak I a ρ b x k ∂Mixed.mixed) ≤ A

theorem peak_atomic (hI : I.Nonempty) :
    peak I a ρ b x = Mixed.assemble 0 (fun k => peak I a ρ b x k) := by
  have : Nonempty ↥I := hI.to_subtype
  funext k
  by_cases h : k ∈ range Mixed.integers
  · obtain ⟨k,rfl⟩ := h
    rw [Mixed.integers_apply, Mixed.assemble_int]
  · simp [peak, Mixed.assemble, h]

theorem Bound.peak_le (H : Bound I a ρ b x A g) (hI : I.Nonempty)
    (hb : ∀ s ∈ I, 0 < b s) (k : ℤ) : 0 ≤ peak I a ρ b x k ∧ peak I a ρ b x k ≤ g k := by
  have : Nonempty ↥I := hI.to_subtype
  let c := (1+|(k:ℝ)|)^a
  have hc : 0 < c := by unfold c; positivity
  let f := fun s : I => exp (ρ s * |(k:ℝ)|) * ‖x s k‖ / b s
  have hf (s : I) : f s ≤ g k / c := by
    rw [le_div_iff₀' hc]
    unfold f
    rw [← mul_div_assoc, div_le_iff₀ (hb s s.property), mul_comm (g k), ← mul_assoc]
    exact H.le s s.property k
  have he : peak I a ρ b x k = c * ⨆ s, f s := by
    simp only [peak, Mixed.assemble_int, f, c]
  rw [he]
  have hf' : BddAbove (range f) := ⟨_, forall_mem_range.mpr hf⟩
  obtain ⟨s⟩ := ‹Nonempty ↥I›
  exact ⟨mul_nonneg hc.le ((div_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))
    (hb s s.property).le).trans (le_ciSup hf' s)), (le_div_iff₀' hc).mp (ciSup_le hf)⟩

theorem Bound.size (H : Bound I a ρ b x A g) (hI : I.Nonempty)
    (hb : ∀ s ∈ I, 0 < b s) : Size I a ρ b x A := by
  have hp := H.peak_le hI hb
  have hs : Summable (fun k : ℤ => peak I a ρ b x k) :=
    .of_nonneg_of_le (fun k => (hp k).1) (fun k => (hp k).2) H.sum
  have hz : Integrable (0 : ℝ → ℝ) volume := integrable_zero _ _ _
  refine ⟨⟨g,H⟩,?_,?_⟩
  · rw [peak_atomic hI, Mixed.integrable_assemble_iff]
    exact ⟨hz,hs.norm⟩
  · rw [peak_atomic hI, Mixed.integral_assemble hz hs.norm]
    simpa only [Pi.zero_apply, integral_zero, zero_add] using
      (hs.tsum_le_tsum (fun k => (hp k).2) H.sum).trans H.cost

theorem Bound.weaken (H : Bound I a ρ b x A g) {c : ℝ → ℝ}
    (hc : ∀ s ∈ I, b s ≤ c s) : Bound I a ρ c x A g :=
  ⟨H.pos,H.sum,H.cost,fun s hs k => (H.le s hs k).trans
    (mul_le_mul_of_nonneg_right (hc s hs) (H.pos k))⟩

theorem Bound.mono (H : Bound I a ρ b x A g) (h : A ≤ B) : Bound I a ρ b x B g :=
  ⟨H.pos,H.sum,H.cost.trans h,H.le⟩

theorem Bound.add {p : ℤ → ℝ} (H : Bound I a ρ b x A g) (J : Bound I a ρ b y B p) :
    Bound I a ρ b (fun s k => x s k + y s k) (A+B) (g+p) := by
  refine ⟨fun k => add_nonneg (H.pos k) (J.pos k),H.sum.add J.sum,?_,?_⟩
  · simp only [Pi.add_def, H.sum.tsum_add J.sum]
    exact add_le_add H.cost J.cost
  intro s hs k
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_pos _ _ _).le).trans ?_
  rw [mul_add, Pi.add_apply, mul_add]
  exact add_le_add (H.le s hs k) (J.le s hs k)

def project (x : ℝ → ℤ → E) (s : ℝ) (k : ℤ) := if k = 0 then 0 else x s k

theorem Bound.project (H : Bound I a ρ b x A g) :
    Bound I a ρ b (project x) A g := by
  refine ⟨H.pos,H.sum,H.cost,fun s hs k => le_trans ?_ (H.le s hs k)⟩
  refine mul_le_mul_of_nonneg_left ?_ (W_pos _ _ _).le
  simp only [SourceTail.project]
  split <;> simp

theorem Bound.price {c : ℝ → ℝ} (H : Bound I a ρ b x A g) (hB : 0 ≤ B)
    (hc : ∀ s ∈ I, b s ≤ B*c s) :
    Bound I a ρ c x (B*A) (fun k => B*g k) := by
  refine ⟨fun k => mul_nonneg hB (H.pos _),H.sum.mul_left _,?_,?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left H.cost hB
  intro s hs k
  refine (H.le s hs k).trans
    ((mul_le_mul_of_nonneg_right (hc s hs) (H.pos _)).trans_eq ?_)
  ring

theorem Size.reweight (h : Size I a ρ b x A) (hI : I.Nonempty)
    {c : ℝ → ℝ} (hp : ∀ s ∈ I, 0 < c s) (hB : 0 ≤ B)
    (hc : ∀ s ∈ I, b s ≤ B*c s) :
    Size I a ρ c x (B*A) := by
  obtain ⟨g,hg⟩ := h.1
  exact (hg.price hB hc).size hI hp

/-- A density suitable for the common envelopes in the linear solver.
Its value at the zero atom vanishes even when the tuple cost there
is positive. -/
theorem Size.as_mass (h : Size I 1 ρ b (project x) A) (hI : I.Nonempty)
    (hb : ∀ s ∈ I, 0 < b s) :
    ∃ G : ℝ → ℝ, (∀ k, 0 ≤ G k) ∧ G 0 = 0 ∧
      Integrable (fun k => (1+|k|)*G k) Mixed.mixed ∧
      (∫ k, (1+|k|)*G k ∂Mixed.mixed) ≤ A ∧
      ∀ k s, s ∈ I →
        exp (ρ s * |k|) * ‖Mixed.assemble 0 (project x s) k‖ ≤ b s * G k := by
  let p := fun k (s : I) => exp (ρ s * |k|) * ‖Mixed.assemble 0 (project x s) k‖ / b s
  let G := fun k => ⨆ s, p k s
  have e : (fun k => (1+|k|)*G k) = peak I 1 ρ b (project x) := by
    funext k
    simp only [G,p,peak,pow_one]
  have : Nonempty ↥I := hI.to_subtype
  have hz : G 0 = 0 := by
    have he (s : I) : Mixed.assemble 0 (project x s) 0 = 0 := by
      simpa [project] using Mixed.assemble_int 0 (project x s) 0
    simp [G,p,he]
  obtain ⟨g,hg⟩ := h.1
  have hu (k : ℝ) : BddAbove (range (p k)) := by
    by_cases hk : k ∈ range Mixed.integers
    · obtain ⟨k,rfl⟩ := hk
      rw [Mixed.integers_apply]
      refine ⟨g k,forall_mem_range.mpr fun s => ?_⟩
      simp only [p,Mixed.assemble_int]
      rw [div_le_iff₀ (hb s s.property),mul_comm (g k)]
      have h₀ := hg.le s s.property k
      rw [W,pow_one,mul_assoc] at h₀
      exact (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (abs_nonneg _))).trans h₀
    refine ⟨0,forall_mem_range.mpr fun s => ?_⟩
    simp [p,Mixed.assemble,hk]
  refine ⟨G,?_,hz,e.symm ▸ h.2.1,?_,?_⟩
  · intro k
    obtain ⟨s⟩ := ‹Nonempty ↥I›
    exact (div_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))
      (hb s s.property).le).trans (le_ciSup (hu k) s)
  · rw [e]
    exact h.2.2
  intro k s hs
  exact (div_le_iff₀' (hb s hs)).mp (le_ciSup (hu k) ⟨s,hs⟩)

end Majorant
section Tail
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {I : Set ℝ} {ρ b : ℝ → ℝ} {A B : ℝ} {x : ℝ → ℤ → E} {g : ℤ → ℝ}

theorem Bound.transfer {y : ℝ → ℤ → F} (H : Bound I 2 ρ b x A g) (hB : 0 ≤ B)
    (h : ∀ s ∈ I, ∀ k, ‖y s k‖ ≤ B * (1+|(k:ℝ)|) * ‖x s k‖) :
    Bound I 1 ρ b y (B*A) (fun k => B*g k) := by
  refine ⟨fun k => mul_nonneg hB (H.pos _), H.sum.mul_left B, ?_, ?_⟩
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left H.cost hB
  intro s hs k
  refine (mul_le_mul_of_nonneg_left (h s hs k) (W_pos _ _ _).le).trans ?_
  calc
    _ = B * (W 2 (ρ s) k * ‖x s k‖) := by unfold W; ring
    _ ≤ B * (b s * g k) := mul_le_mul_of_nonneg_left (H.le s hs k) hB
    _ = _ := by ring

theorem Bound.transfer₀ {y : ℝ → ℤ → F} (H : Bound I 2 ρ b x A g) (hB : 0 ≤ B)
    (h : ∀ s ∈ I, ∀ k, k ≠ 0 → ‖y s k‖ ≤ B * (1+|(k:ℝ)|) * ‖x s k‖) :
    Bound I 1 ρ b (SourceTail.project y) (B*A) (fun k => B*g k) := by
  apply H.transfer hB
  intro s hs k
  unfold SourceTail.project
  split
  · rw [norm_zero]; positivity
  · exact h s hs k ‹_›

variable [NormedSpace ℝ E] {C L f lo hi : ℝ} {Z : ℕ → ℤ → E}

def residual (L f : ℝ) (Z : ℕ → ℤ → E) (s : ℝ) := tail (amplitude L f s) Z

def cap (L f : ℝ) (Z : ℕ → ℤ → E) (k : ℤ) :=
  ∑' n, major (f/16) (terminal L) Z (k,n)

theorem frozen_tail (hC : 0 ≤ C) (hL : 1 ≤ L) (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (H : Frozen f (f/16) (terminal L) (frozenBound C L f) Z)
    (ht : ∀ s ∈ I, s ≤ 0) (hr : ∀ s ∈ I, ρ s ≤ f/16) :
    Bound I 2 ρ (fun s => amplitude L f s ^ 2) (residual L f Z)
      (tailConstant lo hi C * L^2) (cap L f Z) := by
  have hL' := zero_lt_one.trans_le hL
  have hf' := hlo.trans_le hf.1
  have hp : 0 < terminal L := by unfold terminal; positivity
  obtain ⟨hs,hB⟩ := H.majorant hp hlo hf.1
  refine ⟨fun k => tsum_nonneg (fun n => ?_),hs.prod,hB.trans (scale_cost hC hL hf.2),?_⟩
  · unfold major weight
    positivity
  intro s h k
  have ha := amplitude_pos hL' f s
  have hk := (single_mode hp (show 0 ≤ f/16 by positivity) ha
    (amplitude_le hL' hf' (ht s h)) hs k).2
  rw [weight,one_mul] at hk
  refine (mul_le_mul_of_nonneg_right (W_mono 2 (hr s h) k) (norm_nonneg _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  unfold W residual
  apply le_of_eq
  field_simp

set_option maxHeartbeats 900000 in
theorem tail_bound {D : ℝ} (est : StripWaveTail.Estimate L f D Z)
    (ht : ∀ s ∈ I, s ≤ 0) (hr : ∀ s ∈ I, ρ s ≤ f/16) (hL : 0 < L) :
    Bound I 2 ρ (fun s => amplitude L f s ^ 2) (residual L f Z)
      (D * L^2) (cap L f Z) := by
  have hcost := est.major_cost
  have hz : Integrable (0 : ℝ → ℝ) volume := integrable_zero _ _ _
  rw [StripWaveTail.upper, Mixed.integral_assemble hz est.summable.prod.norm] at hcost
  simp only [Pi.zero_apply,integral_zero,zero_add] at hcost
  refine ⟨fun k => ?_,est.summable.prod,hcost,?_⟩
  · simpa only [StripWaveTail.upper, Mixed.assemble_int,cap] using
      est.major_nonneg (k:ℝ)
  intro s hs k
  have hk := est.dominates s (ht s hs) (k:ℝ)
  simp only [StripWaveTail.weighted,waveMode,StripWaveTail.upper,Mixed.assemble_int] at hk
  refine (mul_le_mul_of_nonneg_right (W_mono 2 (hr s hs) k) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  unfold W residual
  have hp := amplitude_pos hL f s
  apply le_of_eq
  field_simp

end Tail
section Tuple
open Finset

abbrev Index := Σ n : ℕ, Fin (n+2) → ℤ

def total (i : Index) := ∑ j, i.2 j

def push {E : Type*} [NormedAddCommGroup E] (x : Index → E) (k : ℤ) :=
  ∑' i : total ⁻¹' {k}, x i

def batch (C R : ℝ) (g : ℤ → ℝ) (i : Index) :=
  C^(i.1+2) * R^i.1 * ∏ j, g (i.2 j)

variable {C R A : ℝ} {g : ℤ → ℝ}

theorem multiply_modes (hg : ∀ k, 0 ≤ g k) (hs : Summable g)
    (hA : (∑' k, g k) ≤ A) {n : ℕ} (s : Finset (Fin n → ℤ)) :
    (∑ t ∈ s, ∏ i, g (t i)) ≤ A^n := by
  let U := fun i => s.image (fun t => t i)
  calc
    _ ≤ ∑ t ∈ Fintype.piFinset U, ∏ i, g (t i) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => prod_nonneg fun _ _ => hg _)
      intro t ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun t => t i) ht
    _ = ∏ i, ∑ k ∈ U i, g k := (Finset.prod_univ_sum U (fun _ => g)).symm
    _ ≤ ∏ _ : Fin n, A := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => hg _) (fun i _ =>
        (hs.sum_le_tsum _ (fun _ _ => hg _)).trans hA)
    _ = _ := by simp

theorem batch_nonneg (hC : 0 ≤ C) (hR : 0 ≤ R) (hg : ∀ k, 0 ≤ g k) (i : Index) :
    0 ≤ batch C R g i :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => hg _)

/-- The first two powers have been removed before forming the geometric
series. All remaining powers are estimated at the maximum amplitude. -/
theorem sum_batch (hC : 0 ≤ C) (hR : 0 ≤ R) (hg : ∀ k, 0 ≤ g k) (hs : Summable g)
    (hA : (∑' k, g k) ≤ A) (hsmall : C*A*R ≤ 1/2) :
    Summable (batch C R g) ∧ (∑' i, batch C R g i) ≤ 2*(C*A)^2 := by
  have hA' := (tsum_nonneg hg).trans hA
  let B := batch C R g
  have hp := batch_nonneg hC hR hg
  have hgeom := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left ((C*A)^2)
  have hx (n : ℕ) (s : Finset (Fin (n+2) → ℤ)) :
      (∑ t ∈ s, B ⟨n,t⟩) ≤ (C*A)^2 * (1/2)^n := by
    simp only [B,batch,← mul_sum]
    calc
      _ ≤ C^(n+2) * R^n * A^(n+2) :=
        mul_le_mul_of_nonneg_left (multiply_modes hg hs hA s) (by positivity)
      _ = (C*A)^2 * (C*A*R)^n := by rw [mul_pow, mul_pow,mul_pow,pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall _) (sq_nonneg _)
  have hy n := Real.tsum_le_of_sum_le (fun t => hp ⟨n,t⟩) (hx n)
  have ht := Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun t => hp ⟨n,t⟩)) hy hgeom
  have hb : Summable B := (summable_sigma_of_nonneg hp).mpr
    ⟨fun n => summable_of_sum_le (fun t => hp ⟨n,t⟩) (hx n), ht⟩
  refine ⟨hb,?_⟩
  change (∑' i, B i) ≤ _
  rw [hb.tsum_sigma]
  refine (ht.tsum_le_tsum hy hgeom).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

theorem product_weight {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (t : Fin n → ℤ) :
    W 1 r (∑ i, t i) * (∏ i, (1+|(t i:ℝ)|)) ≤ ∏ i, W 2 r (t i) := by
  have hs (s : Finset (Fin n)) : 1 + ∑ i ∈ s, |(t i:ℝ)| ≤ ∏ i ∈ s, (1+|(t i:ℝ)|) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have hp : 0 ≤ ∑ i ∈ s, |(t i:ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
      exact le_trans (by nlinarith [mul_nonneg (abs_nonneg (t a : ℝ)) hp])
        (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+|(t a:ℝ)|))
  have h : |((∑ i, t i : ℤ):ℝ)| ≤ ∑ i, |(t i:ℝ)| := by
    rw [Int.cast_sum]
    exact abs_sum_le_sum_abs _ _
  have hp : 0 ≤ ∏ i, (1+|(t i:ℝ)|) := prod_nonneg fun _ _ => by positivity
  unfold W
  simp only [pow_one, sq,prod_mul_distrib,← Real.exp_sum,← mul_sum]
  calc
    _ ≤ (∏ i, (1+|(t i:ℝ)|)) * exp (r*∑ i, |(t i:ℝ)|) * (∏ i, (1+|(t i:ℝ)|)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul
        ((add_le_add le_rfl h).trans (hs univ)) (exp_le_exp.mpr ?_) (exp_pos _).le hp) hp
      exact mul_le_mul_of_nonneg_left h hr
    _ = _ := by ring

variable {I : Set ℝ} {ρ b : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E]

theorem regroup {x : ℝ → Index → E} {G : Index → ℝ}
    (hr : ∀ s ∈ I, 0 ≤ ρ s)
    (hg : ∀ i, 0 ≤ G i) (hs : Summable G) (hA : (∑' i, G i) ≤ A)
    (h : ∀ s ∈ I, ∀ i, W 1 (ρ s) (total i) * ‖x s i‖ ≤ b s * G i) :
    (∀ s ∈ I, Summable fun i => ‖x s i‖) ∧
    Bound I 1 ρ b (fun s => push (x s)) A (push G) := by
  have ha (s : ℝ) (hsi : s ∈ I) : Summable fun i => ‖x s i‖ := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
      (hs.mul_left (b s))
    exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ W 1 (ρ s) (total i) from
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
        (Real.one_le_exp (mul_nonneg (hr s hsi) (abs_nonneg _))))).trans (h s hsi i)
  have hpush : HasSum (push G) (∑' i, G i) := hs.hasSum.tsum_fiberwise total
  refine ⟨ha,fun k => tsum_nonneg (fun i => hg i),hpush.summable,hpush.tsum_eq.trans_le hA,?_⟩
  intro s hs' k
  have hi := (ha s hs').subtype (fun i => i ∈ total ⁻¹' {k})
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hi) (W_pos 1 (ρ s) k).le).trans ?_
  unfold push
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine (hi.mul_left _).tsum_le_tsum ?_ ((hs.subtype (fun i => i ∈ total ⁻¹' {k})).mul_left _)
  intro i
  have hk : total i = k := i.property
  simpa only [hk,Function.comp_apply] using h s hs' i

end Tuple
section Expansion

open Finset
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] {I : Set ℝ} {ρ b e : ℝ → ℝ}
  {A C R δ : ℝ} {g : ℤ → ℝ}

/-- Index n of the source is the arity, beginning at 2. -/
abbrev Operators (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ n : ℕ, (Fin n → ℤ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E

def symbol (M : Operators E) (u : ℤ → E) (i : Index) :=
  M (i.1+2) i.2 (fun j => u (i.2 j))

def nonlinear (M : Operators E) (u : ℤ → E) := push (symbol M u)

def NormBound (M : Operators E) (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n → ℤ, ‖M n t‖ ≤ C^n * ∏ j, (1+|(t j:ℝ)|)

def Change (P : H → E) (M N : Operators E) (a C δ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (t : Fin n → ℤ) (z : Fin n → H),
    ‖M n t (P ∘ z) - a • N n t (P ∘ z)‖ ≤
      C^n * δ * ∏ j, ((1+|(t j:ℝ)|) * ‖z j‖)

theorem combine_products {u : ℤ → ℝ} {r w : ℝ} (hr : 0 ≤ r)
    (hu : ∀ k, 0 ≤ u k)
    (hx : ∀ k, W 2 r k * u k ≤ w * g k) {n : ℕ} (t : Fin n → ℤ) :
    W 1 r (∑ j, t j) * (∏ j, ((1+|(t j:ℝ)|) * u (t j))) ≤
      w^n * ∏ j, g (t j) := by
  rw [prod_mul_distrib, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (product_weight hr t)
    (prod_nonneg fun _ _ => hu _)).trans
  rw [← prod_mul_distrib]
  exact (prod_le_prod₀ (fun j _ => mul_nonneg (W_pos _ _ _).le (hu _))
    (fun j _ => hx (t j))).trans_eq (by rw [prod_mul_distrib]; simp)

omit [NormedSpace ℝ E] in
theorem term_batch {u : ℤ → ℝ} {r w : ℝ} {x : Index → E}
    (hC : 0 ≤ C) (he : 0 ≤ δ) (hr : 0 ≤ r) (hw : 0 ≤ w) (hR : w ≤ R)
    (hg : ∀ k, 0 ≤ g k) (hu : ∀ k, 0 ≤ u k)
    (hx : ∀ k, W 2 r k * u k ≤ w * g k) (i : Index)
    (hs : ‖x i‖ ≤ C^(i.1+2) * δ * ∏ j, ((1+|(i.2 j:ℝ)|) * u (i.2 j))) :
    W 1 r (total i) * ‖x i‖ ≤ δ * w^2 * batch C R g i := by
  refine (mul_le_mul_of_nonneg_left hs (W_pos _ _ _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (combine_products hr hu hx i.2)
    (by positivity)).trans ?_
  rw [pow_add w]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hR i.1) (sq_nonneg _))
    (prod_nonneg fun _ _ => hg _)) (by positivity)).trans_eq ?_
  unfold batch
  ring

theorem evaluate {M : Operators E} (hM : NormBound M C) (u : ℤ → E) (i : Index) :
    ‖symbol M u i‖ ≤ C^(i.1+2) * 1 * ∏ j, ((1+|(i.2 j:ℝ)|) * ‖u (i.2 j)‖) := by
  unfold symbol
  refine ((M (i.1+2) i.2).le_opNorm _).trans ?_
  rw [mul_one,prod_mul_distrib,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM _ (by omega) _) (prod_nonneg fun _ _ => norm_nonneg _)

theorem absolute {M : ℝ → Operators E} {x : ℝ → ℤ → E}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : ∀ s ∈ I, 0 ≤ ρ s)
    (hw : ∀ s ∈ I, b s ∈ Icc 0 R) (hx : Bound I 2 ρ b x A g)
    (hm : ∀ s ∈ I, NormBound (M s) C) (hsmall : C*A*R ≤ 1/2) :
    (∀ s ∈ I, Summable (fun i => ‖symbol (M s) (x s) i‖)) ∧
    Bound I 1 ρ (fun s => b s ^ 2) (fun s => nonlinear (M s) (x s))
      (2*(C*A)^2) (push (batch C R g)) := by
  obtain ⟨hs,hB⟩ := sum_batch hC hR hx.pos hx.sum hx.cost hsmall
  refine regroup hr (batch_nonneg hC hR hx.pos) hs hB ?_
  intro s h i
  simpa only [one_mul] using term_batch (x := symbol (M s) (x s)) hC zero_le_one
    (hr s h) (hw s h).1 (hw s h).2 hx.pos (fun k => norm_nonneg (x s k))
    (hx.le s h) i (evaluate (hm s h) (x s) i)

/-- Telescope with one extra gain on the changing argument. -/
theorem argument {M : Operators E} (hM : NormBound M C) (hC : 0 ≤ C)
    (x y : ℤ → E) {u : ℤ → ℝ}
    (hx : ∀ k, ‖x k‖ ≤ u k) (hy : ∀ k, ‖y k‖ ≤ u k)
    (hd : ∀ k, ‖x k - y k‖ ≤ δ * u k) {n : ℕ} (hn : 2 ≤ n) (t : Fin n → ℤ) :
    ‖M n t (x ∘ t) - M n t (y ∘ t)‖ ≤
      C^n * ((n:ℝ)*δ) * ∏ j, ((1+|(t j:ℝ)|) * u (t j)) := by
  have hl (i : Fin n) :
      (∏ j, if j = i then ‖(x ∘ t) i - (y ∘ t) i‖ else
        max ‖(x ∘ t) j‖ ‖(y ∘ t) j‖) ≤ δ * ∏ j, u (t j) := by
    calc
      _ ≤ ∏ j, ((if j = i then δ else 1) * u (t j)) := by
        refine prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
        · split <;> positivity
        · split
          · subst j; exact hd _
          · rw [one_mul]; exact max_le (hx _) (hy _)
      _ = _ := by rw [prod_mul_distrib]; simp
  refine ((M n t).norm_image_sub_le' _ _).trans ?_
  refine (mul_le_mul (hM n hn t) (sum_le_sum fun i _ => hl i)
    (sum_nonneg fun _ _ => by apply prod_nonneg; intro j _; split <;> positivity)
    (mul_nonneg (pow_nonneg hC _) (prod_nonneg fun _ _ => by positivity))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,prod_mul_distrib]
  ring

theorem combined {M N : Operators E} {a : ℝ} {P : H → E}
    (hM : NormBound M C) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hchange : Change P M N a C δ)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (x : ℤ → E) (z : ℤ → H) {u : ℤ → ℝ}
    (hx : ∀ k, ‖x k‖ ≤ u k) (hz : ∀ k, ‖z k‖ ≤ u k)
    (hd : ∀ k, ‖x k - P (z k)‖ ≤ δ * u k) (i : Index) :
    ‖symbol M x i - a • symbol N (P ∘ z) i‖ ≤
      (2*C)^(i.1+2) * δ * ∏ j, ((1+|(i.2 j:ℝ)|) * u (i.2 j)) := by
  let n := i.1 + 2
  let t : Fin n → ℤ := i.2
  have hn : 2 ≤ n := by unfold n; omega
  have h₁ := argument hM hC x (P ∘ z) hx (fun k => (hP _).trans (hz k)) hd hn t
  have h₂ := hchange n hn t (z ∘ t)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (symbol M (P ∘ z) i) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  let U := ∏ j, (1+|(t j:ℝ)|) * u (t j)
  have hU : 0 ≤ U := prod_nonneg fun j _ =>
    mul_nonneg (by positivity) ((norm_nonneg _).trans (hz _))
  have hle : (∏ j, ((1+|(t j:ℝ)|) * ‖(z ∘ t) j‖)) ≤ U :=
    prod_le_prod₀ (fun j _ => by positivity)
      (fun j _ => mul_le_mul_of_nonneg_left (hz _) (by positivity))
  have hpow : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from n.lt_two_pow_self)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle (by positivity :
    0 ≤ C^n * δ))).trans ?_
  change C^n * ((n:ℝ)*δ) * U + C^n * δ * U ≤ (2*C)^n * δ * U
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ C^n * δ * U)]

theorem project_change {P : H → E} {M : ℝ → Operators E} {N : Operators E}
    {x : ℝ → ℤ → E} {z : ℝ → ℤ → H} {a : ℝ → ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hr : ∀ s ∈ I, 0 ≤ ρ s)
    (hw : ∀ s ∈ I, b s ∈ Icc 0 R) (hP : ∀ z, ‖P z‖ ≤ ‖z‖)
    (hx : Bound I 2 ρ b x A g) (hz : Bound I 2 ρ b z A g)
    (hd : Bound I 2 ρ (fun s => δ*b s) (fun s k => x s k - P (z s k)) A g)
    (hm : ∀ s ∈ I, NormBound (M s) C) (hn : NormBound N C)
    (hc : ∀ s ∈ I, Change P (M s) N (a s) C δ)
    (hsmall : 2*C*A*R ≤ 1/2) [CompleteSpace E] :
    Bound I 1 ρ (fun s => δ * b s ^ 2) (project (fun s k =>
      nonlinear (M s) (x s) k - a s • nonlinear N (P ∘ z s) k))
      (2*(2*C*A)^2) (push (batch (2*C) R g)) := by
  have hC' : 0 ≤ 2*C := by positivity
  obtain ⟨hs,hB⟩ := sum_batch hC' hR hx.pos hx.sum hx.cost hsmall
  let D := fun s i => symbol (M s) (x s) i - a s • symbol N (P ∘ z s) i
  have he (s : ℝ) (h : s ∈ I) (i : Index) :
      W 1 (ρ s) (total i) * ‖D s i‖ ≤ δ * b s ^ 2 * batch (2*C) R g i := by
    let u := fun k => b s * g k / W 2 (ρ s) k
    have hu k : 0 ≤ u k := div_nonneg
      (mul_nonneg (hw s h).1 (hx.pos _)) (W_pos _ _ _).le
    have hx' k : ‖x s k‖ ≤ u k := (le_div_iff₀' (W_pos _ _ _)).mpr (hx.le s h k)
    have hz' k : ‖z s k‖ ≤ u k := (le_div_iff₀' (W_pos _ _ _)).mpr (hz.le s h k)
    have hd' k : ‖x s k - P (z s k)‖ ≤ δ * u k := by
      unfold u
      rw [← mul_div_assoc, le_div_iff₀' (W_pos _ _ _), ← mul_assoc δ]
      exact hd.le s h k
    refine term_batch (x := D s) hC' hδ (hr s h) (hw s h).1 (hw s h).2 hx.pos hu ?_ i
      (combined (hm s h) hC hδ (hc s h) hP (x s) (z s) hx' hz' hd' i)
    intro k
    exact le_of_eq (mul_div_cancel₀ _ (W_pos _ _ _).ne')
  have hmain := (regroup hr (batch_nonneg hC' hR hx.pos) hs hB he).2.project
  have hA := (tsum_nonneg hx.pos).trans hx.cost
  have hsmall' : C*A*R ≤ 1/2 := by linarith [mul_nonneg (mul_nonneg hC hA) hR]
  have hz' : Bound I 2 ρ b (fun s => P ∘ z s) A g :=
    ⟨hx.pos,hx.sum,hx.cost,fun s h k => (mul_le_mul_of_nonneg_left (hP _)
      (W_pos _ _ _).le).trans (hz.le s h k)⟩
  have hsx := (absolute hC hR hr hw hx hm hsmall').1
  have hsz := (absolute (M := fun _ => N) hC hR hr hw hz' (fun _ _ => hn) hsmall').1
  refine ⟨hmain.pos,hmain.sum,hmain.cost,fun s h k => ?_⟩
  have hk : push (D s) k = nonlinear (M s) (x s) k -
      a s • nonlinear N (P ∘ z s) k := by
    have h₁ := ((hsx s h).subtype (fun i => i ∈ total ⁻¹' {k})).of_norm
    have h₂ := ((hsz s h).subtype (fun i => i ∈ total ⁻¹' {k})).of_norm
    unfold nonlinear push D
    rw [h₁.tsum_sub (h₂.const_smul (a s)),tsum_const_smul'']
  simpa only [project,hk] using hmain.le s h k

theorem crude {M N : Operators E} {P : H → E} {a : ℝ}
    (hM : NormBound M C) (hN : NormBound N C) (hC : 0 ≤ C)
    (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (ha : a ∈ Icc (0:ℝ) 1) : Change P M N a C 2 := by
  intro n hn t z
  have h (T : Operators E) (hT : NormBound T C) :
      ‖T n t (P ∘ z)‖ ≤ C^n * ∏ j, ((1+|(t j:ℝ)|) * ‖z j‖) := by
    refine ((T n t).le_opNorm _).trans ?_
    rw [prod_mul_distrib,← mul_assoc]
    exact mul_le_mul (hT n hn _) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => hP _)) (prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (pow_nonneg hC _) (prod_nonneg fun _ _ => by positivity))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ha.1]
  refine (add_le_add (h M hM)
    ((mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (h N hN))).trans_eq ?_
  ring

end Expansion

section Scale
open Weighted (Front both)
open VerticalJet
open GraphScale (linear infiniteKernel)
open FrozenKernel (g g_pos G_high frequencyConstant frequencyConstant_pos)
variable {α lo f l k : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front)

abbrev J (F : Front) (m : ℕ) := Jet (both F) m

def drift := prodCLM (both F) 1 (GraphFront.base F 1 ha h1)

def uniform (lo : ℝ) := GraphScale.linearCost F 1 * (g α * lo ^ (α-1)) + ‖drift ha h1 F‖

theorem uniform_nonneg (hlo : 0 < lo) : 0 ≤ uniform ha h1 F lo := by
  have hg := g_pos h1
  have hc := GraphScale.linearCost_nonneg F 1
  unfold uniform
  positivity

theorem full_bound (hlo : 0 < lo) (hk : lo ≤ |k|) (u : J F 1) :
    ‖linear F 1 (infiniteKernel ha h1 |k|) (drift ha h1 F) u‖ ≤
      uniform ha h1 F lo * ‖u‖ := by
  have hk' := hlo.trans_le hk
  have hg := g_pos h1
  have hx : ‖infiniteKernel ha h1 |k|‖ ≤ g α * lo ^ (α-1) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro v
    change ‖GraphFront.kernel ha h1 |k| v‖ ≤ _
    rw [GraphFront.kernel_apply ha h1 hk'.le,Complex.norm_real,Real.norm_eq_abs]
    exact (G_high ha h1 hk' _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlo hk (by linarith)) hg.le)
  have hs := GraphScale.linear_sub F 1 (drift ha h1 F) (infiniteKernel ha h1 |k|) 0 u
  have hz : linear F 1 0 (drift ha h1 F) u = -(drift ha h1 F u) := by
    simp [linear]
  rw [sub_zero,hz] at hs
  refine (norm_le_norm_sub_add _ (-(drift ha h1 F u))).trans ?_
  rw [norm_neg,uniform,add_mul]
  exact add_le_add (hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (GraphScale.linearCost_nonneg _ _)) (norm_nonneg _))) (ContinuousLinearMap.le_opNorm _ _)

def scaleConst (F : Front) (α lo : ℝ) :=
  GraphScale.linearCost F 1 * frequencyConstant α 0 * lo^(α-2)

include h1 in
theorem scaleConst_nonneg (hlo : 0 < lo) : 0 ≤ scaleConst F α lo := by
  have hc := GraphScale.linearCost_nonneg F 1
  have hc' := frequencyConstant_pos h1 0
  unfold scaleConst
  positivity

theorem full_diff (hlo : 0 < lo) (hf : lo ≤ f) (hl : f ≤ l)
    (hk : 1 ≤ |k|) (u : J F 1) :
    ‖linear F 1 (infiniteKernel ha h1 |l*k|) (drift ha h1 F) u -
      linear F 1 (infiniteKernel ha h1 |f*k|) (drift ha h1 F) u‖ ≤
      scaleConst F α lo * |l-f| * |k| * ‖u‖ := by
  have hl' := (hlo.trans_le hf).trans_le hl
  have hf' := hlo.trans_le hf
  have hc := GraphScale.linearCost_nonneg F 1
  have hc' := frequencyConstant_pos h1 0
  rw [abs_mul,abs_of_pos hl',abs_mul,abs_of_pos hf']
  refine (GraphScale.nl_lam_b_infinite F 1 ha h1 hl' hf'
    (abs_pos.mp (zero_lt_one.trans_le hk)) _ _).trans ?_
  rw [min_eq_right hl]
  have hs := Real.rpow_le_rpow_of_nonpos hlo
    (hf.trans (le_mul_of_one_le_right hf'.le hk)) (show α-2 ≤ 0 by linarith)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by positivity)) (norm_nonneg _)).trans_eq ?_
  unfold scaleConst
  ring

end Scale

section Inputs
open Weighted (Front both)
open VerticalJet GraphNegative
variable {F : Front} {m : ℕ} {I : Set ℝ} {ρ b : ℝ → ℝ}
  {L f D V U δ : ℝ} {Z : ℕ → ℤ → J F 2}
  {v : J F 2} {z : ℝ → J F 1}

def low (F : Front) := GraphFront.lower F (show 1 ≤ 2 by omega)

theorem low_le (z : J F 2) : ‖low F z‖ ≤ ‖z‖ :=
  (GraphInitial.lower_norm (show 1 ≤ 2 by omega) z).trans_le
    (GraphInitial.size_le (show 1 ≤ 2 by omega) z)

def line (u : J F m) (k : ℤ) :=
  if k = 1 then u else if k = -1 then jet (both F) m u else 0

def lineCap (U V : ℝ) (k : ℤ) :=
  if k = 1 ∨ k = -1 then 4 * exp U * V else 0

def travel (z : ℝ → J F 1) (L f : ℝ) (Z : ℕ → ℤ → J F 2) (s : ℝ) (k : ℤ) :=
  line (z s) k + low F (residual L f Z s k)

def frozen (v : J F 2) (L f : ℝ) (Z : ℕ → ℤ → J F 2) (s : ℝ) (k : ℤ) :=
  line (-(amplitude L f s • v)) k + residual L f Z s k

theorem line_lower (u : J F 2) (k : ℤ) : low F (line u k) = line (low F u) k := by
  unfold line low
  split
  · rfl
  split
  · exact lower_jet _ _ _ _
  · exact map_zero _

theorem line_sub (u v : J F m) (k : ℤ) : line u k - line v k = line (u-v) k := by
  unfold line
  split
  · rfl
  split
  · exact (map_sub (jet (both F) m) u v).symm
  · exact sub_zero _

set_option maxHeartbeats 600000 in
theorem line_bound {u : ℝ → J F m} (hV : 0 ≤ V) (hr : ∀ s ∈ I, ρ s ≤ U)
    (hu : ∀ s ∈ I, ‖u s‖ ≤ V * b s) :
    Bound I 2 ρ b (fun s => line (u s)) (8 * exp U * V) (lineCap U V) := by
  have h (k : ℤ) (hk : k ∉ ({1,-1}:Finset ℤ)) : lineCap U V k = 0 := by
    simp only [lineCap,ite_eq_right (show ¬ (k = 1 ∨ k = -1) by simpa using hk)]
  refine ⟨fun k => ?_,summable_of_ne_finset_zero h,?_,?_⟩
  · unfold lineCap
    split <;> positivity
  · rw [tsum_eq_sum h]
    norm_num [lineCap]
    linarith
  intro s hs k
  by_cases he : k = 1 ∨ k = -1
  · have hn : ‖line (u s) k‖ = ‖u s‖ := by
      unfold line
      split
      · rfl
      split
      · exact jet_norm _ _ _
      · tauto
    have hw : W 2 (ρ s) k ≤ 4 * exp U := by
      rcases he with rfl|rfl <;> norm_num [W] <;> exact hr s hs
    rw [lineCap,ite_eq_left he,hn]
    refine (mul_le_mul hw (hu s hs) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · simp only [not_or] at he
    simp [line,lineCap,he.1,he.2]

theorem difference (s : ℝ) (k : ℤ) :
    travel z L f Z s k - low F (frozen v L f Z s k) =
      line (z s + amplitude L f s • low F v) k := by
  have e : low F (amplitude L f s • v) = amplitude L f s • low F v :=
    map_smul ((low F).restrictScalars ℝ) _ _
  rw [travel,frozen,map_add,line_lower,map_neg,e,
    add_sub_add_right_eq_sub,line_sub,sub_neg_eq_add]

def majorant (U V L f : ℝ) (Z : ℕ → ℤ → J F 2) (k : ℤ) :=
  lineCap U V k + terminal L * cap L f Z k

set_option maxHeartbeats 900000 in
theorem inputs (est : StripWaveTail.Estimate L f D Z)
    (hL : 1 ≤ L) (hf : 0 < f) (ht : ∀ s ∈ I, s ≤ 0)
    (hr : ∀ s ∈ I, ρ s ≤ f/16) (hf' : f/16 ≤ U)
    (hδ : 0 ≤ δ) (hv : ‖v‖ ≤ V)
    (hw : ∀ s ∈ I, amplitude L f s ≤ b s)
    (hz : ∀ s ∈ I, ‖z s‖ ≤ V*b s)
    (hd : ∀ s ∈ I, ‖z s + amplitude L f s • low F v‖ ≤ V*(δ*b s)) :
    Bound I 2 ρ b (travel z L f Z) (8 * exp U * V + D) (majorant U V L f Z) ∧
    Bound I 2 ρ b (frozen v L f Z) (8 * exp U * V + D) (majorant U V L f Z) ∧
    Bound I 2 ρ (fun s => δ * b s) (fun s k =>
      travel z L f Z s k - low F (frozen v L f Z s k))
      (8 * exp U * V + D) (majorant U V L f Z) := by
  have hL' := zero_lt_one.trans_le hL
  have hV := (norm_nonneg _).trans hv
  have hR s hs := (hr s hs).trans hf'
  have hp s hs := (amplitude_pos hL' f s).le.trans (hw s hs)
  have hq : 0 ≤ terminal L := by unfold terminal; positivity
  have tail := tail_bound est ht hr hL'
  have hm := (tsum_nonneg tail.pos).trans tail.cost
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left hm (by positivity)
  have tail' : Bound I 2 ρ b (residual L f Z) D (fun k => terminal L * cap L f Z k) := by
    refine ⟨fun k => mul_nonneg hq (tail.pos _),tail.sum.mul_left _,?_,?_⟩
    · rw [tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left tail.cost hq).trans ?_
      rw [terminal,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hD
    intro s h k
    rw [← mul_assoc]
    refine (tail.le s h k).trans (mul_le_mul_of_nonneg_right ?_ (tail.pos k))
    rw [sq]
    exact mul_le_mul (hw s h) (amplitude_le hL' hf (ht s h))
      (amplitude_pos hL' f s).le (hp s h)
  have low' : Bound I 2 ρ b (fun s k => low F (residual L f Z s k))
      D (fun k => terminal L * cap L f Z k) :=
    ⟨tail'.pos,tail'.sum,tail'.cost,fun s h k =>
      (mul_le_mul_of_nonneg_left (low_le _) (W_pos _ _ _).le).trans (tail'.le s h k)⟩
  have main := (line_bound hV hR hz).add low'
  refine ⟨main,?_,?_⟩
  · refine (line_bound (u := fun s => -(amplitude L f s • v)) hV hR ?_).add tail'
    intro s h
    rw [norm_neg,norm_smul,Real.norm_of_nonneg (amplitude_pos hL' f s).le,mul_comm V]
    exact mul_le_mul (hw s h) hv (norm_nonneg _) (hp s h)
  · have h := line_bound (u := fun s => z s + amplitude L f s • low F v) hV hR hd
    refine ⟨main.pos,main.sum,main.cost,?_⟩
    intro s hs k
    rw [difference]
    exact (h.le s hs k).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (tail'.pos k)) (mul_nonneg hδ (hp s hs)))

end Inputs

section LinearTail
open Weighted (Front)
open SourceCutoff (full)
variable {α lo f l k d L K δ : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front)

def ratioError (hd : 8 ≤ d) (l f k : ℝ) (u : J F 1) :=
  SlowSymbol.symbol ha h1 hd F 1 (l*k) u - (f/l) • full ha h1 F (f*k) u

def fee (lo K : ℝ) :=
  K + scaleConst F α lo + uniform ha h1 F lo * lo⁻¹

theorem fee_nonneg (hlo : 0 < lo) (hK : 0 ≤ K) : 0 ≤ fee ha h1 F lo K :=
  add_nonneg (add_nonneg hK (scaleConst_nonneg h1 F hlo))
    (mul_nonneg (uniform_nonneg ha h1 F hlo) (inv_pos.mpr hlo).le)

theorem speed (hlo : 0 < lo) (hf : lo ≤ f) (hl : f ≤ l) :
    ‖1 - f/l‖ ≤ |l-f| * lo⁻¹ := by
  have h := (hlo.trans_le hf).trans_le hl
  have h' : 1 - f/l = (l-f)/l := by rw [sub_div,div_self h.ne']
  rw [h',Real.norm_eq_abs,abs_div,abs_of_pos h,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hlo (hf.trans hl)) (abs_nonneg _)

theorem joint_error (hd : 8 ≤ d) (hlo : 0 < lo) (hf : lo ≤ f) (hl : f ≤ l)
    (hk : 1 ≤ |k|) (hK : 0 ≤ K)
    (hcut : ‖SlowSymbol.symbol ha h1 hd F 1 (l*k) - full ha h1 F (l*k)‖ ≤ K*d^(-1-α))
    (hδ : |l-f|+d^(-1-α) ≤ δ) (u : J F 1) :
    ‖ratioError ha h1 F hd l f k u‖ ≤
      fee ha h1 F lo K * δ * (1+|k|) * ‖u‖ := by
  have hf' := hlo.trans_le hf
  have hD : 0 < d := by linarith
  have he := (le_add_of_nonneg_left (abs_nonneg _)).trans hδ
  have hc : 0 ≤ d^(-1-α) := by positivity
  have hq := (le_add_of_nonneg_right hc).trans hδ
  have hu := uniform_nonneg ha h1 F hlo
  have hv := scaleConst_nonneg h1 F hlo
  have h1k : lo ≤ |f*k| := by
    rw [abs_mul,abs_of_pos hf']
    exact hf.trans (le_mul_of_one_le_right hf'.le hk)
  have hx : ‖SlowSymbol.symbol ha h1 hd F 1 (l*k) u - full ha h1 F (l*k) u‖ ≤
      K * δ * (1+|k|) * ‖u‖ := by
    change ‖(SlowSymbol.symbol ha h1 hd F 1 (l*k) - full ha h1 F (l*k)) u‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hcut.trans ?_) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left he hK).trans
      (le_mul_of_one_le_right (mul_nonneg hK (hc.trans he)) (le_add_of_nonneg_right (abs_nonneg _)))
  have hy : ‖full ha h1 F (l*k) u - full ha h1 F (f*k) u‖ ≤
      scaleConst F α lo * δ * (1+|k|) * ‖u‖ := by
    refine (full_diff ha h1 F hlo hf hl hk u).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hq hv)
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (mul_nonneg hv (hc.trans he)))
        (norm_nonneg _)
  have hz : ‖full ha h1 F (f*k) u - (f/l) • full ha h1 F (f*k) u‖ ≤
      uniform ha h1 F lo * lo⁻¹ * δ * (1+|k|) * ‖u‖ := by
    have hA (a : ℝ) (x : J F 1) : x - a • x = (1-a) • x := by rw [sub_smul,one_smul]
    rw [hA, norm_smul]
    refine (mul_le_mul (speed hlo hf hl) (full_bound ha h1 F hlo h1k u) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [show |l-f| * lo⁻¹ * (uniform ha h1 F lo * ‖u‖) =
      uniform ha h1 F lo * lo⁻¹ * |l-f| * ‖u‖ by ring]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hq (by positivity :
      0 ≤ uniform ha h1 F lo * lo⁻¹)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (hc.trans he))
        (le_add_of_nonneg_right (abs_nonneg _)))
  unfold ratioError
  refine (norm_sub_le_norm_sub_add_norm_sub _ (full ha h1 F (f*k) u) _).trans ?_
  refine (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (full ha h1 F (l*k) u) _).trans
    (add_le_add hx hy)) hz).trans_eq ?_
  unfold fee
  ring

theorem coarse (hd : 8 ≤ d) (hlo : 0 < lo) (hf : lo ≤ f) (hl : f ≤ l)
    (hk : 1 ≤ |k|) (hK : 0 ≤ K)
    (hcut : ‖SlowSymbol.symbol ha h1 hd F 1 (l*k) - full ha h1 F (l*k)‖ ≤ K*d^(-1-α))
    (u : J F 1) :
    ‖ratioError ha h1 F hd l f k u‖ ≤
      (K + 2*uniform ha h1 F lo) * (1+|k|) * ‖u‖ := by
  have hp := hlo.trans_le hf
  have hp' := hp.trans_le hl
  have hh {x : ℝ} (hx : f ≤ x) : lo ≤ |x*k| := by
    rw [abs_mul,abs_of_pos (hp.trans_le hx)]
    exact (hf.trans hx).trans (le_mul_of_one_le_right (hp.trans_le hx).le hk)
  have hh' : d^(-1-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hx : ‖SlowSymbol.symbol ha h1 hd F 1 (l*k) u - full ha h1 F (l*k) u‖ ≤
      K * ‖u‖ := by
    change ‖(SlowSymbol.symbol ha h1 hd F 1 (l*k) - full ha h1 F (l*k)) u‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (hcut.trans (mul_le_of_le_one_right hK hh')) (norm_nonneg _))
  have hu := uniform_nonneg ha h1 F hlo
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (show 0 ≤ K + 2*uniform ha h1 F lo by positivity)
    (le_add_of_nonneg_right (abs_nonneg k))) (norm_nonneg u))
  unfold ratioError
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hp.le hp'.le)]
  refine (add_le_add ((norm_le_norm_sub_add _ (full ha h1 F (l*k) u)).trans
    (add_le_add hx (full_bound ha h1 F hlo (hh hl) u)))
    ((mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp').mpr hl)).trans
      (full_bound ha h1 F hlo (hh le_rfl) u))).trans_eq ?_
  ring

end LinearTail

section Application
open Weighted (Front)
variable {α f d L lo hi D V U : ℝ} (ha : 0 < α) (h1 : α < 1) (F : Front)

def third (hd : 8 ≤ d) (l : ℝ → ℝ) (L f : ℝ) (Z : ℕ → ℤ → J F 2) :=
  project fun s k =>
    ratioError ha h1 F hd (l s) f k (low F (residual L f Z s k))

theorem nonzero_mode {k : ℤ} (hk : k ≠ 0) : 1 ≤ |(k:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |k| by have h := abs_pos.mpr hk; omega)

set_option maxHeartbeats 800000 in
/-- Early and late estimates on the scaled linear residual. The late
estimate keeps the small factor pointwise, before taking the supremum. -/
theorem r3 (hlo : 0 < lo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {d f L D : ℝ} (hd : 8 ≤ d) (_hfr : Real.sqrt d ≤ lo*d)
      (_hf : lo ≤ f) (_hL : 0 < L) {Z : ℕ → ℤ → J F 2} (_est : StripWaveTail.Estimate L f D Z)
      {I : Set ℝ} (_hI : I.Nonempty) (_ht : ∀ s ∈ I, s ≤ 0)
      {l ρ : ℝ → ℝ} (_hl : ∀ s ∈ I, f ≤ l s) (_hr : ∀ s ∈ I, ρ s ≤ f/16),
      Size I 1 ρ (fun s => amplitude L f s ^ 2) (third ha h1 F hd l L f Z) (K * (D * L^2)) ∧
      ∀ δ > 0, (∀ s ∈ I, |l s-f|+d^(-1-α) ≤ δ) →
      Size I 1 ρ (fun s => amplitude L f s ^ 2) (third ha h1 F hd l L f Z)
        (K * δ * (D * L^2)) := by
  obtain ⟨B,hB,hcut⟩ := SourceCutoff.high ha h1 F
  let K := max (B+2*uniform ha h1 F lo) (fee ha h1 F lo B)
  have hK : 0 ≤ K := (fee_nonneg ha h1 F hlo hB.le).trans (le_max_right ..)
  refine ⟨K,hK,?_⟩
  intro d f L D hd hfr hf hL Z est I hI ht l ρ hl hr
  have H := tail_bound est ht hr hL
  have hp (s : ℝ) (_ : s ∈ I) := pow_pos (amplitude_pos hL f s) 2
  have ht' (s : ℝ) (hs : s ∈ I) (k : ℤ) (hk : k ≠ 0) :
      Real.sqrt d ≤ |l s * (k:ℝ)| * d := by
    have hsp := hf.trans (hl s hs)
    rw [abs_mul,abs_of_pos (hlo.trans_le hsp)]
    exact hfr.trans (mul_le_mul_of_nonneg_right
      (hsp.trans (le_mul_of_one_le_right (hlo.le.trans hsp) (nonzero_mode hk))) (by linarith))
  constructor
  · refine (H.transfer₀ (y := fun s k =>
      ratioError ha h1 F hd (l s) f k (low F (residual L f Z s k))) hK ?_).size hI hp
    intro s hs k hk
    refine (coarse ha h1 F hd hlo hf (hl s hs) (nonzero_mode hk) hB.le
      (hcut d hd _ (ht' s hs k hk)) _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      (low_le _) (norm_nonneg _) (by positivity)
  · intro δ hδ herr
    refine (H.transfer₀ (y := fun s k =>
      ratioError ha h1 F hd (l s) f k (low F (residual L f Z s k)))
        (mul_nonneg hK hδ.le) ?_).size hI hp
    intro s hs k hk
    refine (joint_error ha h1 F hd hlo hf (hl s hs) (nonzero_mode hk) hB.le
      (hcut d hd _ (ht' s hs k hk)) (herr s hs) _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hδ.le) (by positivity))
      (low_le _) (norm_nonneg _) (by positivity)

variable (he : F.ε ≤ 1/10)

def finite (d l : ℝ) : Operators (J F 1) :=
  if h : 0 ≤ l then SourceTuple.atScale F he ha h1 l h d else 0

def uncut (f : ℝ) : Operators (J F 1) :=
  if h : 0 ≤ f then SourceTuple.atom F he ha h1 f h (fun _ => 1)
    measurable_const (fun _ => by simp) else 0

def fifth (d : ℝ) (l : ℝ → ℝ) (L f : ℝ) (Z : ℕ → ℤ → J F 2)
    (v : J F 2) (z : ℝ → J F 1) :=
  project fun s k =>
    nonlinear (finite ha h1 F he d (l s)) (travel z L f Z s) k -
      (f/l s) • nonlinear (uncut ha h1 F he f) (low F ∘ frozen v L f Z s) k

set_option maxHeartbeats 1200000 in
/-- Late source error. The output projection is at the end of the
calculation. The mass on the right uses the unscaled second-jet bound D
multiplied by the small factor L² r₀, bounded here by one. -/
theorem r5_late (hlo : 0 < lo) (hi : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d f L D V R δ : ℝ} (_hd : 8 ≤ d) (_hf : f ∈ Icc lo hi)
      (_hL : 1 ≤ L) {Z : ℕ → ℤ → J F 2} (_est : StripWaveTail.Estimate L f D Z)
      {I : Set ℝ} (_hI : I.Nonempty) (_ht : ∀ s ∈ I, s ≤ 0)
      {l ρ w : ℝ → ℝ} (_hl : ∀ s ∈ I, l s ∈ Icc f (2*f))
      (_hr : ∀ s ∈ I, ρ s ∈ Icc 0 (f/16))
      (_hw : ∀ s ∈ I, w s ∈ Icc (amplitude L f s) R)
      (_hδ : 0 ≤ δ) (_hη : ∀ s ∈ I, |l s-f|+d^(-1-α) ≤ δ)
      {v : J F 2} (_hv : ‖v‖ ≤ V) {z : ℝ → J F 1}
      (_hz : ∀ s ∈ I, ‖z s‖ ≤ V*w s)
      (_hdiff : ∀ s ∈ I, ‖z s + amplitude L f s • low F v‖ ≤ V*(δ*w s)),
      let A := 8 * exp (hi/16) * V + D
      2*C*A*R ≤ 1/2 →
        Size I 1 ρ (fun s => w s ^ 2) (fifth ha h1 F he d l L f Z v z)
          (δ * (2*(2*C*A)^2)) := by
  obtain ⟨C,hC,h⟩ := SourceTupleDiff.uniform F he ha h1 (hi := hi) hlo
  refine ⟨C,hC,?_⟩
  intro d f L D V R δ hd hf hL Z est I hI ht l ρ w hl hr hw hδ hη v hv z hz hdiff A hsmall
  let M := fun s => finite ha h1 F he d (l s)
  let N := uncut ha h1 F he f
  have hf' := hlo.trans_le hf.1
  have hmn s (hs : s ∈ I) : NormBound (M s) C ∧ NormBound N C ∧
      Change (low F) (M s) N (f/l s) C δ := by
    have h₀ := h hf (hl s hs).1 (hl s hs).2 hd
    simp only [M,N,finite,uncut,dite_eq_left (hf'.le.trans (hl s hs).1),dite_eq_left hf'.le]
    exact ⟨h₀.1,h₀.2.1,h₀.2.2 (hη s hs)⟩
  have hw' s (hs : s ∈ I) : 0 < w s := (amplitude_pos (zero_lt_one.trans_le hL) f s).trans_le (hw s hs).1
  obtain ⟨s,hs⟩ := hI
  obtain ⟨hx,hz',hd'⟩ := inputs est hL hf' ht (fun t h => (hr t h).2)
    (div_le_div_of_nonneg_right hf.2 (by norm_num : (0:ℝ) ≤ 16)) hδ hv
    (fun t h => (hw t h).1) hz hdiff
  have hb := project_change (M := M) (N := N) (P := low F) (a := fun t => f/l t)
    (zero_le_one.trans hC) ((hw' s hs).le.trans (hw s hs).2) hδ (fun t h => (hr t h).1)
    (fun t h => ⟨(hw' t h).le,(hw t h).2⟩) low_le hx hz' hd'
    (fun t h => (hmn t h).1) (hmn s hs).2.1 (fun t h => (hmn t h).2.2) hsmall
  exact (hb.price (c := fun t => w t ^ 2) hδ (fun _ _ => le_rfl)).size
    ⟨s,hs⟩ fun t h => pow_pos (hw' t h) _

set_option maxHeartbeats 1200000 in
/-- Early source error. No closeness between the scales is needed.
The coefficient grows only quadratically with the upper bound on λ. -/
theorem r5_early {Λ ω : ℝ} (hL : 1 ≤ L) (hf : 0 < f)
    {Z : ℕ → ℤ → J F 2} (est : StripWaveTail.Estimate L f D Z)
    {I : Set ℝ} (hI : I.Nonempty) (ht : ∀ s ∈ I, s ≤ 0)
    {l ρ : ℝ → ℝ} (hl : ∀ s ∈ I, l s ∈ Icc f Λ)
    (hr : ∀ s ∈ I, ρ s ∈ Icc 0 (f/16)) (hf' : f/16 ≤ U)
    (hw : ∀ s ∈ I, amplitude L f s ≤ ω)
    {v : J F 2} (hv : ‖v‖ ≤ V) {z : ℝ → J F 1} (hz : ∀ s ∈ I, ‖z s‖ ≤ V*ω) :
    let C := SourceTuple.constant F α * (1+Λ)
    let A := 8 * exp U * V + D
    2*C*A*ω ≤ 1/2 →
      Size I 1 ρ (fun _ => ω^2) (fifth ha h1 F he d l L f Z v z) (2*(2*(2*C*A)^2)) := by
  intro C A hsmall
  let M := fun s => finite ha h1 F he d (l s)
  let N := uncut ha h1 F he f
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨s,hs⟩ := hI
  have ho := (amplitude_pos hL' f s).trans_le (hw s hs)
  have hΛ := (hl s hs).1.trans (hl s hs).2
  have hp := hf.trans_le hΛ
  have hc := zero_le_one.trans (SourceTuple.one_le_constant F α)
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ Λ) (n : ℕ) (t : Fin n → ℤ) :
      (SourceTuple.constant F α * (1+u))^n * ∏ j, (1+|(t j:ℝ)|) ≤
        C^n * ∏ j, (1+|(t j:ℝ)|) := by
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_right hu' _) hc) _) ?_
    exact Finset.prod_nonneg fun _ _ => by positivity
  have hm (u : ℝ) (h : u ∈ I) : NormBound (M u) C := by
    have hp' := hf.le.trans (hl u h).1
    simp only [M,finite,dite_eq_left hp']
    intro n _ t
    exact (SourceTuple.atScale_norm_le F he ha h1 (l u) hp' d n t).trans
      (hbound _ hp' (hl u h).2 n t)
  have hn : NormBound N C := by
    simp only [N,uncut,dite_eq_left hf.le]
    intro n _ t
    exact (SourceTuple.atom_norm_le F he ha h1 f hf.le (fun _ => 1)
      measurable_const (fun _ => by simp) n t).trans (hbound _ hf.le hΛ n t)
  have hd (u : ℝ) (h : u ∈ I) : ‖z u + amplitude L f u • low F v‖ ≤ V*(2*ω) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (amplitude_pos hL' f u).le]
    refine (add_le_add (hz u h)
      (mul_le_mul (hw u h) ((low_le v).trans hv) (norm_nonneg _) ho.le)).trans_eq ?_
    ring
  have hδ : (0:ℝ) ≤ 2 := by norm_num
  obtain ⟨hx,hz',hd'⟩ := inputs (b := fun _ => ω) est hL hf ht (fun t h => (hr t h).2)
    hf' hδ hv hw hz hd
  have hb := project_change (M := M) (N := N) (P := low F) (a := fun t => f/l t)
    hC ho.le hδ (fun t h => (hr t h).1) (fun _ _ => ⟨ho.le,le_rfl⟩)
    low_le hx hz' hd' hm hn (fun t h => crude (hm t h) hn hC low_le
      ⟨div_nonneg hf.le (hf.le.trans (hl t h).1),
        (div_le_one (hf.trans_le (hl t h).1)).mpr (hl t h).1⟩) hsmall
  exact (hb.price (c := fun _ => ω^2) hδ (fun _ _ => le_rfl)).size
    ⟨s,hs⟩ fun _ _ => pow_pos ho _

end Application

end Gsqg.SourceTail
