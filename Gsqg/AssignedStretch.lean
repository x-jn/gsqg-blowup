module

public import Gsqg.LaterStretch
public import Gsqg.FirstAssignment
public import Gsqg.PredictionWidths

@[expose] public section

/-!
# Assigned matrices in the stretching induction

For the map of Proposition 6.13 we only ask for the entry estimates
in (S4) on the uncorrected central matrix. The path selected by the
projection supplies the physical matrix, its frame, and the error in
the fixed axes. Lemma 6.8 applies to this frame at every datum, prior
to imposing a fixed-point identity.
-/

noncomputable section
namespace Gsqg.AssignedStretch

open Set MovingFrame StripMatrix StripSpace Outer LaterStretch FirstStretch
open scoped NNReal

variable {a : Parameters} {T Q L S β cA CA f τ H lo hi c C b c₀ : ℝ}
  {ν : ℝ → ℝ} {U : ℝ → Mat}

set_option maxRecDepth 8192

/-- The entry inequalities in (S4) for physical time t and rescaled
time s. Only the n = 500 early estimate is needed, with its constant
absorbed by Q. No information on the projected matrix is included. -/
structure Entries (T Q L S β cA CA f τ : ℝ) (ν : ℝ → ℝ) (U : ℝ → Mat) : Prop where
  start : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ≤ -S →
    Box (U t - EarlyStretch.base β) (Q*(Q⁻¹)^500)
  upper : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ∈ Icc (-S) 0 →
    cA ≤ (Stretch.entries (U t)).b ∧ (Stretch.entries (U t)).b ≤ CA
  diag : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ∈ Icc (-S) 0 →
    |(Stretch.entries (U t)).a| ≤ CA*Stretch.wave L⁻¹ f (TimeChange.clock T ν t)+(L⁻¹)^400
  lower : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ∈ Icc (-S) 0 →
    cA*Stretch.wave L⁻¹ f (TimeChange.clock T ν t)-(L⁻¹)^400 ≤ (Stretch.entries (U t)).c ∧
    (Stretch.entries (U t)).c ≤ CA*Stretch.wave L⁻¹ f (TimeChange.clock T ν t)+(L⁻¹)^400
  reg11 : Regular (fun s => (LaterStretch.pull T ν U s).a) (lateRange τ L) (CA*(L⁻¹)^78)
  reg12 : Regular (fun s => (LaterStretch.pull T ν U s).b) (lateRange τ L) (CA*(L⁻¹)^78)
  reg21 : Regular (fun s => (LaterStretch.pull T ν U s).c) (lateRange τ L) (CA*(L⁻¹)^78)
  reg22 : Regular (fun s => (LaterStretch.pull T ν U s).d) (lateRange τ L) (CA*(L⁻¹)^78)

/-- An extension to physical time for use in the clock and the frame. -/
def matrix (A : C(a.space × Icc (0:ℝ) T,Mat)) (x : a.space) (t : ℝ) : Mat :=
  if ht : t ∈ Icc 0 T then A (x,⟨t,ht⟩) else 0

theorem matrix_on (A : C(a.space × Icc (0:ℝ) T,Mat)) (x : a.space) (t : Icc 0 T) :
    matrix A x t = A (x,t) := dite_eq_left t.property

/-- Both correction bounds come from the assignment on the previous
data. In particular the second one holds on the full closed window. -/
theorem Entries.input (h : Entries T Q L S β cA CA f τ ν U)
    (q : Prediction a T) (v : StripSource.Family a T) (j : ℕ)
    (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a) (x : a.space)
    (A : C(a.space × Icc (0:ℝ) T,Mat)) (hA : ∀ z, traceless (A z))
    (hU : ∀ t : Icc (0:ℝ) T, U t = A (x,t))
    (hs : q.start.val = T-τ*L^40/H) (ht : (q.tolerance : ℝ) ≤ error L/2)
    (hl : (q.lip : ℝ) ≤ H^2*L) :
    LaterStretch.Input T Q L S β cA CA f τ H ν U (q.residual v j hα h1 hd x) := by
  refine ⟨⟨?_,?_,h.start,h.upper,h.diag,h.lower⟩,?_,q.residual_cont v j hα h1 hd x,
    q.residual_trace v j hα h1 hd x,?_,h.reg11,h.reg12,h.reg21,h.reg22⟩
  · intro t hm
    rw [hU ⟨t,hm⟩]
    exact hA _
  · exact fun t hm => (q.residual_bound v j hα h1 hd x t hm).mono ht
  · have hpair : Continuous fun t : Icc 0 T => (x,t) := continuous_const.prodMk continuous_id
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((A.continuous.comp hpair).congr fun t => (hU t).symm)
  · intro t hm u hu
    have ht' : q.start.val ≤ t := hs.trans_le hm.1
    have hu' : q.start.val ≤ u := hs.trans_le hu.1
    exact (q.residual_lip v j hα h1 hd x t u ⟨q.start.property.1.trans ht',hm.2⟩
      ⟨q.start.property.1.trans hu',hu.2⟩ ht' hu').mono
      (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

/-- The moving-axis prediction agrees with the matrix path encoded by
the actual successor on the entire physical time interval. -/
theorem predicted_eq (p : Prediction a T) (v : StripSource.Family a T)
    (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ T) (x : a.space) (H : ℝ)
    (A : C(a.space × Icc (0:ℝ) T,Mat)) (hA : ∀ z, traceless (A z))
    (r : Radius a T) (t₀ : Icc 0 T) (ρ Λ : ℝ≥0)
    (hU : ∀ t : Icc (0:ℝ) T, U t = A (x,t)) :
    let F := p.frame v j hα h1 hd hT x
    let q := p.successor v j hα h1 hd hT H A hA r t₀ ρ Λ
    EqOn (PredictionRate.predicted F (TimeChange.speed a.α H T F.g) U) (q.base x) (Icc 0 T) := by
  intro F q t ht
  let u : Icc 0 T := ⟨t,ht⟩
  rw [q.base_on x u,PredictionRate.predicted,hU u]
  exact (p.successor_eq v j hα h1 hd hT H A hA r t₀ ρ Λ x u).symm

/-- Transport the updated frame to the actual assignment. This also
identifies the reference shear used for the next strip. -/
theorem corrected (q : Prediction a T) (v : StripSource.Family a T)
    (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ T) (x : a.space) (p : ℝ)
    {M : ℝ → Mat} (F : Frame T M) (ν : ℝ → ℝ) (U : ℝ → Mat)
    (hs : interval T τ L H ⊆ Icc 0 T)
    (he : EqOn (PredictionRate.predicted F ν U) (q.base x) (Icc 0 T)) :
    let B := PredictionRate.predicted F ν U
    let R := q.residual v j hα h1 hd x
    let G := q.frame v j hα h1 hd hT x
    (∀ Y : Frame T (EarlyStretch.update F ν U R),
      LaterStretch.Member c C τ L H p Y (b₀ B Y) ∧
      (∀ z ∈ Icc 0 T, F.g z/2 ≤ Y.g z) ∧
      (∀ z ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
        ‖B z-B w‖ ≤ PredictionRate.bound CA*H^2*(L⁻¹)^78*|z-w|)) →
    LaterStretch.Member c C τ L H p G (b₀ (q.base x) G) ∧
      (∀ z ∈ Icc 0 T, F.g z/2 ≤ G.g z) ∧
      (∀ z ∈ interval T τ L H, ∀ w ∈ interval T τ L H,
        ‖B z-B w‖ ≤ PredictionRate.bound CA*H^2*(L⁻¹)^78*|z-w|) := by
  intro B R G h
  have hu : EqOn (EarlyStretch.update F ν U R) (q.coefficient v j hα h1 hd x) (Icc 0 T) := by
    intro t ht
    change PredictionRate.predicted F ν U t +
      (q.coefficient v j hα h1 hd x t - q.base x t) = _
    rw [he ht]
    abel
  have hb : EqOn (b₀ B (reframe G hu)) (b₀ (q.base x) G) (interval T τ L H) := by
    intro t ht
    change shear (PredictionRate.predicted F ν U t) (G.e t) = shear (q.base x t) (G.e t)
    rw [he (hs ht)]
  have hY := h (reframe G hu)
  exact ⟨LaterStretch.transport G hu hb hT hs hY.1,hY.2⟩

open PredictionWidths

/-- Direct conversion to the interface used in the physical width test. -/
theorem m1 {n : ℕ} {M : ℝ → Mat} {F : Frame (b^40) M} {s : ℝ → ℝ}
    (h : LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s) :
    OldWidths.M1 c C b n F :=
  ⟨h.cont,h.size,h.grow,h.ratio⟩

/-- Apply the first-strip part of the common stretching estimate, preserving
the same constants as the later-strip step. -/
theorem first (h : ∀ f ∈ Icc lo hi, ∀ A R : ℝ → Mat,
      FirstStretch.Data cA CA f τ b A R →
      Nonempty (Frame (b^40) (A+R)) ∧
      ∀ G : Frame (b^40) (A+R),
        LaterStretch.Member c C τ b 1 (Scales.p b 0) G (b₀ A G))
    (hb : 0 < b) (hτ : 0 < τ) (hu : τ ≤ 1/2) (hf : f ∈ Icc lo hi)
    (v : StripSource.Family a (b^40)) (hα : 0 < a.α) (h1 : a.α < 1)
    (hd : StripData.Conclusions a) (hT : 0 ≤ b^40) (x : a.space)
    (A : C(a.space × Icc (0:ℝ) (b^40),Mat)) (hA : ∀ z, traceless (A z))
    (r : Radius a (b^40)) :
    let q := Prediction.first b τ hτ hu r A hA
    let G := q.frame v 0 hα h1 hd hT x
    Prediction.FirstEntries cA CA f τ b (q.base x) →
    LaterStretch.Member c C τ (Scales.L b 0) (Scales.H b 0)
      (Scales.p b 0) G (b₀ (q.base x) G) := by
  intro q G d
  have i := Prediction.first_data v hα h1 hd hτ hu r A hA hb.le x d
  have hG := (h f hf (q.base x) (q.residual v 0 hα h1 hd x) i).2
  have he : q.base x + q.residual v 0 hα h1 hd x = q.coefficient v 0 hα h1 hd x := by
    unfold Prediction.residual
    abel
  rw [he] at hG
  exact hG G

set_option maxHeartbeats 1000000 in
/-- The successor step at a fixed datum of the map. The hypothesis on
the inverse-clock entries belongs to the preceding frame, so it can be
checked before assigning the new correction. The variation estimate is
in the precise form required by the physical induction for Lemma 6.22. -/
theorem step {n : ℕ}
    (h : LaterStretch.Transition a.α τ c₀ β cA CA lo hi c C (Scales.L b n))
    (hlog : 8 ≤ Real.log b) (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hf : f ∈ Icc lo hi)
    (p q : Prediction a (b^40)) (v : StripSource.Family a (b^40))
    (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ b^40) (x : a.space)
    (A : C(a.space × Icc (0:ℝ) (b^40),Mat)) (hA : ∀ z, traceless (A z))
    (r : Radius a (b^40)) (U : ℝ → Mat) :
    let H := Scales.H b (n+1)
    let L := Scales.L b (n+1)
    let F := p.frame v n hα h1 hd hT x
    let G := q.frame v (n+1) hα h1 hd hT x
    let ν := TimeChange.speed a.α H (b^40) F.g
    let B := PredictionRate.predicted F ν U
    q = p.successor v n hα h1 hd hT H A hA r (PredictionWidths.start b τ hlog hb hτ hτ' (n+1))
      (tolerance b (n+1)) (budget b (n+1)) →
    (∀ t : Icc (0:ℝ) (b^40), U t = A (x,t)) →
    LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n)
      F (b₀ (p.base x) F) →
    Entries (b^40) (Scales.Q b (n+1)) L (FirstScale.duration c₀ f L)
      β cA CA f τ ν U →
    LaterStretch.Member c C τ L H (Scales.p b (n+1)) G (b₀ (q.base x) G) ∧
      (∀ z ∈ Icc 0 (b^40), F.g z/2 ≤ G.g z) ∧
      (∀ z ∈ Scales.window b τ (n+1), ∀ w ∈ Scales.window b τ (n+1),
        ‖B z-B w‖ ≤ PredictionRate.bound CA*H^2*(L⁻¹)^78*|z-w|) := by
  intro H L F G ν B hq hU old d
  have hb₁ : 1 ≤ b := by linarith [Real.log_le_sub_one_of_pos hb]
  have hl : 0 < L := Scales.L_pos hb (n+1)
  have hs : q.start.val = b^40-τ*L^40/H :=
    congrArg (fun y : Prediction a (b^40) => y.start.val) hq
  have ht : (q.tolerance : ℝ) ≤ error L/2 := by
    rw [hq]
    change (((1/2:ℝ)*error L).toNNReal : ℝ) ≤ error L/2
    rw [Real.coe_toNNReal _ (by unfold error; positivity)]
    exact le_of_eq (by ring)
  have hΛ : (q.lip : ℝ) ≤ H^2*L := by
    rw [hq]
    change ((H^2*L).toNNReal : ℝ) ≤ H^2*L
    exact (Real.coe_toNNReal _ (by positivity)).le
  have i := d.input q v (n+1) hα h1 hd x A hA hU hs ht hΛ
  have he : EqOn (PredictionRate.predicted F ν U) (q.base x) (Icc 0 (b^40)) := by
    rw [hq]
    exact predicted_eq p v n hα h1 hd hT x H A hA r _ _ _ hU
  have hw : interval (b^40) τ L H ⊆ Icc 0 (b^40) :=
    Icc_subset_Icc (q.start.property.1.trans hs.le) le_rfl
  exact corrected q v (n+1) hα h1 hd hT x (Scales.p b (n+1)) F ν U hw he
    (h.next hb₁ hlog hτ hτ' hf old U (q.residual v (n+1) hα h1 hd x) i).2

/-- Continuity of the prediction as a function of both the datum and time. -/
theorem joint_base (p : Prediction a T) :
    Continuous fun z : a.space × Icc 0 T => p.base z.1 z.2 := by
  have h : Continuous fun z : a.space × Icc 0 T => (p.predicted z.1,z.2) :=
    (p.predicted.continuous.comp continuous_fst).prodMk continuous_snd
  exact (continuous_operator.comp h).congr fun z => (p.base_on z.1 z.2).symm

/-- The reference shear uses the projected axis and the uncorrected
matrix. Joint continuity of the shear follows from these two families. -/
theorem joint_reference (p : Prediction a T) (v : StripSource.Family a T)
    (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a) (hT : 0 ≤ T) :
    Continuous fun z : a.space × Icc 0 T =>
      b₀ (p.base z.1) (p.frame v j hα h1 hd hT z.1) z.2 := by
  have he := (p.regular v j hα h1 hd hT).e
  have hj := J.continuous.comp he
  have hm := joint_base p
  exact (FrameExistence.dot_continuous he (hm.clm_apply hj)).add
    (FrameExistence.dot_continuous hj (hm.clm_apply he))

/-- Restricting to the closed terminal interval yields precisely the
continuous path-valued component required in (S5). -/
def reference (p : Prediction a (b^40)) (v : StripSource.Family a (b^40))
    (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ b^40) (hlog : 8 ≤ Real.log b) (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    C(a.space,C(Scales.window b τ j,ℝ)) := by
  have hs : Scales.window b τ j ⊆ Icc 0 (b^40) :=
    Icc_subset_Icc (PredictionWidths.start b τ hlog hb hτ hτ' j).property.1 le_rfl
  let t : Scales.window b τ j → Icc 0 (b^40) := Set.inclusion hs
  have ht : Continuous t := continuous_inclusion hs
  let P : a.space × Scales.window b τ j → a.space × Icc 0 (b^40) :=
    fun z => (z.1,t z.2)
  have hp : Continuous P := continuous_fst.prodMk (ht.comp continuous_snd)
  exact (⟨_,(joint_reference p v j hα h1 hd hT).comp hp⟩ :
    C(a.space × Scales.window b τ j,ℝ)).curry

theorem reference_apply (p : Prediction a (b^40)) (v : StripSource.Family a (b^40))
    (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ b^40) (hlog : 8 ≤ Real.log b) (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (x : a.space) (t : Scales.window b τ j) :
    reference p v j hα h1 hd hT hlog hb hτ hτ' x t =
      b₀ (p.base x) (p.frame v j hα h1 hd hT x) t := rfl

/-- For a fixed constant in the early estimate, a single lower threshold
on b absorbs the constant for every strip. -/
theorem early_threshold {K : ℝ} (hlog : 8 ≤ Real.log b) (hb : 0 < b) (hK : K ≤ b) (j : ℕ) :
    K ≤ Scales.Q b j := by
  have h₁ : 1 ≤ b := by linarith [Real.log_le_sub_one_of_pos hb]
  have h₂ : 1 ≤ Real.log (Scales.L b j) := by
    linarith [Scales.log_L_lower hlog hb j,Nat.cast_nonneg (α := ℝ) j]
  refine (hK.trans (Scales.initial_le_L h₁ j)).trans ?_
  apply (Real.log_le_log_iff (Scales.L_pos hb j) (Scales.Q_pos b j)).mp
  rw [Scales.log_Q]
  nlinarith only [h₂]

/-- Construct the required entry estimates from the operator norm form
of (S4), keeping regularity on the inverse-clock interval. -/
theorem Entries.of_S4 {K : ℝ} (hK : K ≤ Q) (hCA : 0 ≤ CA)
    (hs : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ≤ -S →
      ‖U t - EarlyStretch.base β‖ ≤ K*(Q⁻¹)^500)
    (hb : ∀ t ∈ Icc 0 T, TimeChange.clock T ν t ∈ Icc (-S) 0 →
      FirstScale.entryBounds cA CA (Stretch.wave L⁻¹ f (TimeChange.clock T ν t))
        ((L⁻¹)^400) (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c)
    (hr : Regular (fun s => U (TimeChange.physical 0 T ν s)) (lateRange τ L) (CA*(L⁻¹)^78)) :
    Entries T Q L S β cA CA f τ ν U := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := regular_entries (show 0 ≤ CA*(L⁻¹)^78 by positivity) hr
  refine ⟨?_,?_,?_,?_,h₁,h₂,h₃,h₄⟩
  · intro t ht h
    exact EarlyStretch.box_of_norm ((hs t ht h).trans
      (mul_le_mul_of_nonneg_right hK (by positivity)))
  · exact fun t ht h => ⟨(hb t ht h).1,(hb t ht h).2.1⟩
  · exact fun t ht h => (hb t ht h).2.2.1
  · exact fun t ht h => (hb t ht h).2.2.2

/-- The first strip uses the intersection of the terminal range with
the physical interval. The translated left endpoint may precede zero. -/
theorem first_entries (hCA : 0 ≤ CA)
    (hb : ∀ t ∈ full b, FirstScale.entryBounds cA CA (waveAt b f t)
      ((b⁻¹)^400) (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c)
    (hr : Regular U (source b τ) (CA*freq b)) :
    Prediction.FirstEntries cA CA f τ b U := by
  have hi : source b τ = Icc (max ((1-2*τ)*time b) 0) (time b) := by
    ext t
    exact ⟨fun h => ⟨max_le h.1.1 h.2.1,h.1.2⟩,
      fun h => ⟨⟨(max_le_iff.mp h.1).1,h.2⟩,⟨(max_le_iff.mp h.1).2,h.2⟩⟩⟩
  rw [hi] at hr
  obtain ⟨h₁,h₂,h₃,h₄⟩ := regular_entries (show 0 ≤ CA*freq b by unfold freq; positivity) hr
  refine ⟨fun t ht => ⟨(hb t ht).1,(hb t ht).2.1⟩,fun t ht => (hb t ht).2.2.1,
    fun t ht => (hb t ht).2.2.2,?_,?_,?_,?_⟩
  · rw [hi]; exact h₁
  · rw [hi]; exact h₂
  · rw [hi]; exact h₃
  · rw [hi]; exact h₄

set_option maxHeartbeats 1000000 in
/-- Iterate on the assigned paths. Entry estimates may be proved from the
preceding member, with no simultaneous hypothesis on all assigned frames.
This supplies the frame comparisons, (M1), and the prediction variation
used in the test for the true matrix at a fixed point. -/
theorem propagate
    (h : ∀ n, LaterStretch.Transition a.α τ c₀ β cA CA lo hi c C (Scales.L b n))
    (hlog : 8 ≤ Real.log b) (hb : 0 < b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Icc lo hi)
    (P : ℕ → Prediction a (b^40)) (v : StripSource.Family a (b^40))
    (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
    (hT : 0 ≤ b^40) (x : a.space)
    (A : ℕ → C(a.space × Icc (0:ℝ) (b^40),Mat)) (hA : ∀ n z, traceless (A n z))
    (r : ℕ → Radius a (b^40)) (U : ℕ → ℝ → Mat)
    (hq : ∀ n, P (n+1) = (P n).successor v n hα h1 hd hT (Scales.H b (n+1)) (A n)
      (hA n) (r n) (PredictionWidths.start b τ hlog hb hτ hτ' (n+1))
      (tolerance b (n+1)) (budget b (n+1)))
    (hU : ∀ n, ∀ t : Icc (0:ℝ) (b^40), U n t = A n (x,t)) :
    let F := fun n => (P n).frame v n hα h1 hd hT x
    let ν := fun n => TimeChange.speed a.α (Scales.H b (n+1)) (b^40) (F n).g
    let B := fun n => PredictionRate.predicted (F n) (ν n) (U n)
    let good := fun n => LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n)
      (Scales.p b n) (F n) (b₀ ((P n).base x) (F n))
    good 0 →
    (∀ n, good n → Entries (b^40) (Scales.Q b (n+1)) (Scales.L b (n+1))
      (FirstScale.duration c₀ (f n) (Scales.L b (n+1))) β cA CA (f n) τ (ν n) (U n)) →
    (∀ n, good n) ∧ (∀ n, OldWidths.M1 c C b n (F n)) ∧
    (∀ n, ∀ t ∈ Icc 0 (b^40), (F n).g t / 2 ≤ (F (n+1)).g t) ∧
    (∀ n, ∀ t ∈ Scales.window b τ (n+1), ∀ u ∈ Scales.window b τ (n+1),
      ‖B n t - B n u‖ ≤ PredictionRate.bound CA*(Scales.H b (n+1))^2*
        ((Scales.L b (n+1))⁻¹)^78*|t-u|) := by
  intro F ν B good h₀ d
  have advance := fun (n : ℕ) (hn : good n) =>
    step (h n) hlog hb hτ hτ' (hf n) (P n) (P (n+1)) v hα h1 hd hT x
      (A n) (hA n) (r n) (U n) (hq n) (hU n) hn (d n hn)
  have hg : ∀ n, good n := Nat.rec (motive := good) h₀ (fun n hn => (advance n hn).1)
  exact ⟨hg,fun n => m1 (hg n),fun n => (advance n (hg n)).2.1,
    fun n => (advance n (hg n)).2.2⟩

end Gsqg.AssignedStretch
