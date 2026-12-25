module

public import Gsqg.SourceTail
public import Gsqg.SourceWindows
public import Gsqg.SourceTupleContinuity
public import Gsqg.LateContraction
public import Gsqg.StripWaveAssembly

@[expose] public section

/-!
# The two wave residuals on the physical strip

The oscillating mode in the source at zero and the first row of the
frozen wave use the same terminal seed. On each closed time window
the pointwise jet majorant is first maximized in time and only then
integrated, including the atoms of the mixed measure.
-/
noncomputable section
namespace Gsqg.SourceTailWindows
open Filter Set MeasureTheory Real
open scoped Gsqg.GraphFront
open SourceTail StripTimes
open Weighted (Front)
open FirstScale (duration growth)
open StripWave (terminal amplitude amplitude_pos)
open WaveVarying (base lateWeight)
open EvolutionPhysical (Slab)
open StripLinearHigh (analytic)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {α l L Λ Q a T f D V U C N ε M lo c₀ : ℝ}
  {F : Front} {v : J F 2} {z : ℝ → J F 1} {Z : ℕ → ℤ → J F 2}
  {κ B : ℝ → ℝ}

section Scales

theorem early_price (hc₀ : 0 < c₀) {A : ℝ} (hA : 0 ≤ A) (b : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f > 0,
      (A * nextScale l ^ 2) * q l ^ b *
        amplitude (nextScale l) f (-duration c₀ f (nextScale l)) ≤ epsilon l := by
  have hp : 0 < c₀/2 := by positivity
  filter_upwards [StripWaveAssembly.early_small hp A, eventually_gt_atTop (0:ℝ),
    Scales.Q_subpower (N := b) hp (by norm_num : (0:ℝ) < 5/4)] with l h hl hb
  intro f hf
  have hL : 0 < nextScale l := by unfold nextScale; positivity
  change q l ^ b ≤ exp (c₀/2 * nextScale l) at hb
  refine le_trans ?_ (h f hf)
  rw [StripWave.amplitude_at_join hL hf,StripWave.amplitude_at_join hL hf]
  have ht : 0 < terminal (nextScale l) := by unfold terminal; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity)) (by positivity)).trans_eq ?_
  have e : exp (c₀/2 * nextScale l) * exp (-(c₀ * nextScale l)) =
      exp (-(c₀/2 * nextScale l)) := by rw [← exp_add]; congr 1; ring
  rw [← e]
  ring

def budget (l : ℝ) := q l ^ (-(1/6):ℝ) / 64

theorem late_price (A : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      A * nextScale l ^ 2 * q l ^ (-(1/5):ℝ) ≤ budget l := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    power_absorbed (64*A) ((5/4:ℝ)*2) (by norm_num : (0:ℝ) < 1/30)] with l hl h
  rw [Real.rpow_mul hl.le,Real.rpow_two] at h
  rw [budget,le_div_iff₀ (by norm_num : (0:ℝ) < 64)]
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos (q_pos l) (-(1/5))).le
  rw [← Real.rpow_add (q_pos l),show (1/30+ -(1/5):ℝ) = -(1/6) by norm_num] at hm
  unfold nextScale
  linarith only [hm]

theorem high_gap (ha : 0 < α) (M : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop,
      let d := SourceCutoff.length α M l
      8 ≤ d ∧ √d ≤ lo * d ∧ d^(-1-α) ≤ q l ^ (-(1/2):ℝ) ∧ q l ^ (-(1/2):ℝ) ≤ lo := by
  have ht : Tendsto (fun l => q l ^ (-(1/2):ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_q
  filter_upwards [SourceCutoff.high_window ha M hlo,
    SourceCutoff.reduction ha M,strip_comparisons ha zero_lt_one 1 M,
    ht.eventually (gt_mem_nhds hlo)] with l hh hr he hl
  refine ⟨hh.1,by simpa [abs_of_pos hlo] using hh.2 lo (le_abs_self lo),?_,hl.le⟩
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans
    ((by norm_num : (2:ℝ) ≤ 8).trans hh.1)) (by linarith : (-1-α) ≤ -α)).trans
      (hr.trans ?_)
  have h := pow_le_pow_left₀ (show 0 ≤ epsilon l from (exp_pos _).le)
    he.2.2.1 2
  rw [← Real.rpow_mul_natCast (q_pos _).le] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (q_ge_one _) (by norm_num))

def earlyConst (C Λ Q : ℝ) := C * (1 + Q^Λ)

structure Valid (l Q L N K C C' Λ A ω : ℝ) : Prop where
  scale : 1 ≤ L
  join : ω ≤ terminal L
  early : 2*earlyConst C Λ Q*A*ω ≤ 1/2
  late : 2*C'*A*(2*terminal L) ≤ 1/2
  linearI : ω * (K * (N * L^2)) ≤ epsilon l
  linearJ : K * (2*Q^(-(1/2):ℝ)) * (N * L^2) ≤ budget l
  nonlinearI : ω * (2*(2*(2*earlyConst C Λ Q*A)^2)) ≤ epsilon l
  nonlinearJ : (2*Q^(-(1/5):ℝ)) * (2*(2*C'*A)^2) ≤ budget l

lemma leading {A : ℝ} (hL : 1 ≤ L) (hl : 8*A ≤ L) :
    4*A * terminal L ≤ 1/2 := by
  have ht : 0 < L^78 := pow_pos (zero_lt_one.trans_le hL) _
  rw [terminal,← div_eq_mul_inv,div_le_iff₀ ht]
  have h := pow_le_pow_right₀ hL (by norm_num : 1 ≤ (78:ℕ))
  rw [pow_one] at h
  linarith

theorem valid (hc₀ : 0 < c₀) {K C' A : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hΛ : 0 ≤ Λ) (D : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f > 0,
      Valid l (q l) (nextScale l) N K C C' Λ A
        (base (q l) D (nextScale l) f (duration c₀ f (nextScale l))) := by
  have hn : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop (8*(C*A)),
    hn.eventually_ge_atTop (8*(C'*A)),
    StripWave.join_small hc₀ D Λ,early_price hc₀ (mul_nonneg hK hN) D,
    early_price hc₀ (by positivity : 0 ≤ 64 * (C*A)^2) (2*Λ+D),
    late_price (2*K*N), late_price (4*(2*C'*A)^2)]
      with l hL h₁ h₂ hω' h₃ h₄ h₅ h₆
  intro f hf
  let L := nextScale l
  let Q := q l
  let ω := base Q D L f (duration c₀ f L)
  have hp := q_pos l
  have hq := q_ge_one l
  have ht : 0 < ω := mul_pos (Real.rpow_pos_of_pos hp _)
    (amplitude_pos (zero_lt_one.trans_le hL) _ _)
  have hm : 1 ≤ Q^Λ := Real.one_le_rpow hq hΛ
  have h₀ : 0 ≤ Q^Λ := zero_le_one.trans hm
  have hpow : 1 ≤ L^2 := one_le_pow₀ hL
  have hm' : Q^Λ * ω ≤ terminal L := by
    specialize hω' f hf
    rw [Real.rpow_neg hp.le,le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp Λ)] at hω'
    exact hω'
  have hw : ω ≤ terminal L := (le_mul_of_one_le_left ht.le hm).trans hm'
  have he : earlyConst C Λ Q ≤ C * (2*Q^Λ) :=
    mul_le_mul_of_nonneg_left (by linarith only [hm]) hC
  refine ⟨hL,hw,?_,?_,?_,?_,?_,?_⟩
  · calc
      2*earlyConst C Λ Q*A*ω ≤ 2*(C*(2*Q^Λ))*A*ω := by gcongr
      _ = 4*(C*A)*(Q^Λ*ω) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm' (by positivity)).trans (leading hL h₁)
  · convert leading hL h₂ using 1
    ring
  · unfold base
    exact le_trans (by apply le_of_eq; ring) (h₃ f hf)
  · have hd := Real.rpow_le_rpow_of_exponent_le hq (by norm_num :
      (-(1/2):ℝ) ≤ -(1/5))
    calc
      _ ≤ K * (2*Q^(-(1/5):ℝ)) * (N * L^2) := by gcongr
      _ = 2*K*N * L^2 * Q^(-(1/5):ℝ) := by ring
      _ ≤ _ := h₅
  · calc
      _ ≤ ω * (2*(2*(2*(C * (2*Q^Λ))*A)^2)) := by
        have : 0 ≤ earlyConst C Λ Q := mul_nonneg hC (by positivity)
        gcongr
      _ = 64 * (C*A)^2 * Q^(2*Λ+D) * amplitude L f (-duration c₀ f L) := by
        rw [Real.rpow_add hp,mul_comm 2 Λ,Real.rpow_mul hp.le,Real.rpow_two]
        unfold ω base
        ring
      _ ≤ _ := by
        refine le_trans ?_ (h₄ f hf)
        have h := amplitude_pos (zero_lt_one.trans_le hL) f (-duration c₀ f L)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hpow)
          (Real.rpow_pos_of_pos hp _).le) h.le
  · calc
      _ = 4*(2*C'*A)^2 * Q^(-(1/5):ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hpow)
        (Real.rpow_pos_of_pos hp _).le).trans h₆

end Scales

section Regularity

variable {I : Set ℝ} {ρ b : ℝ → ℝ} {A R : ℝ} {g : ℤ → ℝ}

theorem continuous_expansion {x : ℝ → ℤ → J F 1} {M : ℝ → Operators (J F 1)}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : ∀ s ∈ I, 0 ≤ ρ s)
    (hw : ∀ s ∈ I, b s ∈ Icc 0 R) (hx : Bound I 2 ρ b x A g)
    (hm : ∀ s ∈ I, NormBound (M s) C) (hsmall : C*A*R ≤ 1/2)
    (hc : ∀ i, ContinuousOn (fun s => SourceTail.symbol (M s) (x s) i) I) :
    (∀ s ∈ I, Summable (fun i => ‖SourceTail.symbol (M s) (x s) i‖)) ∧
    ∀ k, ContinuousOn (fun s => nonlinear (M s) (x s) k) I := by
  refine ⟨(absolute hC hR hr hw hx hm hsmall).1,?_⟩
  intro k
  have hs := ((sum_batch hC hR hx.pos hx.sum hx.cost hsmall).1.mul_left (R^2)).subtype
    (fun i => i ∈ total ⁻¹' {k})
  refine continuousOn_tsum (f := fun i : total ⁻¹' {k} => fun s =>
    SourceTail.symbol (M s) (x s) i) (fun i => hc i) hs ?_
  intro i s h
  have hn := term_batch (x := SourceTail.symbol (M s) (x s)) hC zero_le_one (hr _ h)
    (hw _ h).1 (hw _ h).2 hx.pos (fun j => norm_nonneg (x s j))
    (hx.le _ h) i (evaluate (hm _ h) _ i)
  have hW : 1 ≤ W 1 (ρ s) (total i) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    (Real.one_le_exp (mul_nonneg (hr _ h) (abs_nonneg _)))
  rw [one_mul] at hn
  exact (le_mul_of_one_le_left (norm_nonneg _) hW).trans (hn.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw _ h).1 (hw _ h).2 _)
      (batch_nonneg hC hR hx.pos _)))

theorem residual_cont (h : StripWaveTail.Estimate L f N Z) (k : ℤ) :
    ContinuousOn (fun s => residual L f Z s k) (Icc a 0) := by
  have hk := (h.continuous k).mono (show Icc a 0 ⊆ Iic (0:ℝ) from fun _ hh => hh.2)
  simpa only [StripWave.waveMode,Mixed.assemble_int,SourceTail.residual] using hk

theorem line_cont {m : ℕ} {x : ℝ → J F m} (h : ContinuousOn x I) (k : ℤ) :
    ContinuousOn (fun s => line (x s) k) I := by
  unfold line
  by_cases hp : k = 1
  · simp only [ite_eq_left hp]
    exact h
  by_cases hm : k = -1
  · simp only [ite_eq_right hp,ite_eq_left hm]
    exact (GraphNegative.jet (Weighted.both F) m).continuous.comp_continuousOn h
  simp only [ite_eq_right hp,ite_eq_right hm]
  exact continuousOn_const

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
  {d : ℝ} {v : J F 2} {z : ℝ → J F 1} {Z : ℕ → ℤ → J F 2}

theorem finite_bound (d : ℝ) {U : ℝ} {k : ℝ} (hk : k ∈ Icc (0:ℝ) U) :
    NormBound (SourceTail.finite ha h1 F he d k) (SourceTuple.constant F α * (1+U)) := by
  rw [SourceTail.finite,dite_eq_left hk.1]
  intro n _ t
  refine (SourceTuple.atScale_norm_le F he ha h1 k hk.1 d n t).trans ?_
  have h := zero_le_one.trans (SourceTuple.one_le_constant F α)
  have h₀ := hk.1
  have h₁ := hk.2
  gcongr

theorem uncut_bound {U : ℝ} (hf : f ∈ Icc (0:ℝ) U) :
    NormBound (uncut ha h1 F he f) (SourceTuple.constant F α * (1+U)) := by
  rw [uncut,dite_eq_left hf.1]
  intro n _ t
  refine (SourceTuple.atom_norm_le F he ha h1 f hf.1 (fun _ => 1) measurable_const
    (fun _ => by simp) n t).trans ?_
  have h := zero_le_one.trans (SourceTuple.one_le_constant F α)
  have h₀ := hf.1
  have h₁ := hf.2
  gcongr

def unscaled (v : J F 2) (L f : ℝ) (Z : ℕ → ℤ → J F 2) (s : ℝ) :=
  low F ∘ frozen v L f Z s

structure Regular (d : ℝ) (κ : ℝ → ℝ) (L f : ℝ) (Z : ℕ → ℤ → J F 2)
    (v : J F 2) (z : ℝ → J F 1) (I : Set ℝ) : Prop where
  fin : ∀ s ∈ I, Summable (fun i =>
    ‖SourceTail.symbol (SourceTail.finite ha h1 F he d (κ s)) (travel z L f Z s) i‖)
  inf : ∀ s ∈ I, Summable (fun i =>
    ‖SourceTail.symbol (uncut ha h1 F he f) (unscaled F v L f Z s) i‖)
  cont : ∀ k, ContinuousOn (fun s => fifth ha h1 F he d κ L f Z v z s k) I

theorem regular (d : ℝ) (hL : 1 ≤ L) (hf : 0 < f) (est : StripWaveTail.Estimate L f N Z)
    (hκ : ContinuousOn κ (Icc a 0)) (hp : ∀ t ∈ Icc a 0, 0 < κ t)
    (hz : ContinuousOn z (Icc a 0)) (hI : I ⊆ Icc a 0)
    (hU : f ≤ U) (hK : ∀ s ∈ I, κ s ≤ U)
    (hr : ∀ s ∈ I, ρ s ∈ Icc 0 (f/16)) (hH : f/16 ≤ C)
    (hR : 0 ≤ R) (hw : ∀ s ∈ I, b s ∈ Icc (amplitude L f s) R)
    (hv : ‖v‖ ≤ V) (hx : ∀ s ∈ I, ‖z s‖ ≤ V*b s)
    (hsmall : 2*(SourceTuple.constant F α * (1+U))*(8 * exp C * V + N)*R ≤ 1/2) :
    Regular ha h1 F he d κ L f Z v z I := by
  let D := SourceTuple.constant F α * (1+U)
  have hC := zero_le_one.trans (SourceTuple.one_le_constant F α)
  have hpos := hf.trans_le hU
  have hD : 0 ≤ D := by unfold D; positivity
  have hh := zero_lt_one.trans_le hL
  have hb (s) (h : s ∈ I) := (amplitude_pos hh f s).le.trans (hw _ h).1
  have hd (t) (h : t ∈ I) : ‖z t + amplitude L f t • low F v‖ ≤ V*(2*b t) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (amplitude_pos hh f t).le]
    refine (add_le_add (hx t h) (mul_le_mul (hw t h).1
      ((low_le v).trans hv) (norm_nonneg _) (hb t h))).trans_eq ?_
    ring
  obtain ⟨hy,hu,_⟩ := inputs est hL hf (fun _ h => (hI h).2) (fun _ h => (hr _ h).2)
    hH zero_le_two hv (fun _ h => (hw _ h).1) hx hd
  have hs : D*(8 * exp C * V + N)*R ≤ 1/2 := by
    unfold D
    linarith only [hsmall]
  have hr' (s) (h : s ∈ I) := (hr s h).1
  have hw' (s) (h : s ∈ I) : b s ∈ Icc 0 R := ⟨hb _ h,(hw s h).2⟩
  have hc (k : ℤ) : ContinuousOn (fun s => travel z L f Z s k) (Icc a 0) :=
    (line_cont hz k).add ((low F).continuous.comp_continuousOn (residual_cont est k))
  have h₁ := continuous_expansion hD hR hr' hw' hy (fun t ht =>
    finite_bound ha h1 F he d (U := U) ⟨(hp t (hI ht)).le,hK t ht⟩) hs
    (fun i => (SourceTupleContinuity.finite_symbol ha h1 F he d hκ hp hc i).mono hI)
  have ham : Continuous (amplitude L f) := continuous_iff_continuousAt.mpr
    (fun t => (StripWave.amplitude_deriv L f t).continuousAt)
  let x := unscaled F v L f Z
  have hx' : Bound I 2 ρ b x (8 * exp C * V + N) (majorant C V L f Z) :=
    ⟨hu.pos,hu.sum,hu.cost,fun t h k => (mul_le_mul_of_nonneg_left (low_le _)
      (W_pos _ _ _).le).trans (hu.le t h k)⟩
  have hc' (k : ℤ) : ContinuousOn (fun s => x s k) (Icc a 0) :=
    (low F).continuous.comp_continuousOn ((line_cont
      ((ham.smul (continuous_const (y := v))).neg.continuousOn) k).add (residual_cont est k))
  have h₂ := continuous_expansion (M := fun _ => uncut ha h1 F he f)
    hD hR hr' hw' hx' (fun _ _ => uncut_bound ha h1 F he ⟨hf.le,hU⟩) hs
    (fun i => ((uncut ha h1 F he f _ i.2).cont.comp_continuousOn
      (continuousOn_pi.mpr (fun j => (hc' (i.2 j)).mono hI))))
  refine ⟨h₁.1,h₂.1,?_⟩
  intro k
  by_cases hk : k = 0
  · simp only [fifth,project,ite_eq_left hk]
    exact continuousOn_const
  simp only [fifth,project,ite_eq_right hk]
  have hdiv := (continuousOn_const (c := f)).div hκ (fun t ht => (hp t ht).ne')
  exact (h₁.2 k).sub ((hdiv.mono hI).smul (h₂.2 k))


theorem Regular.combine (ht : -T ∈ Icc a 0)
    (h : Regular ha h1 F he d κ L f Z v z (Icc a (-T)))
    (h' : Regular ha h1 F he d κ L f Z v z (Icc (-T) 0)) :
    Regular ha h1 F he d κ L f Z v z (Icc a 0) := by
  have e : Icc a (-T) ∪ Icc (-T) (0:ℝ) = Icc a 0 := Icc_union_Icc_eq_Icc ht.1 ht.2
  rw [← e]
  refine ⟨?_,?_,fun k => (continuousOn_union_iff_of_isClosed isClosed_Icc
    isClosed_Icc).mpr ⟨h.cont _,h'.cont _⟩⟩
  · intro t hs
    exact hs.elim (h.fin t) (h'.fin t)
  intro t hs
  exact hs.elim (h.inf t) (h'.inf t)

end Regularity

section Physical

structure Windows (l a T f D : ℝ) (y : ℝ → ℤ → J F 1) : Prop where
  early : Size (Icc a (-T)) 1 (analytic (q l) T f)
    (fun _ => base (q l) D (nextScale l) f T) y (epsilon l)
  late : Size (Icc (-T) 0) 1 (analytic (q l) T f)
    (fun t => lateWeight (q l) D (nextScale l) f T t ^ 2) y (budget l)

theorem rescale {I : Set ℝ} {ρ b c : ℝ → ℝ} {A B R : ℝ} {y : ℝ → ℤ → J F 1}
    (h : Size I 1 ρ b y A) (hI : I.Nonempty) (hp : ∀ s ∈ I, 0 < c s)
    (hB : 0 ≤ B) (hc : ∀ s ∈ I, b s ≤ B*c s) (hA : B*A ≤ R) : Size I 1 ρ c y R := by
  obtain ⟨g,hg⟩ := (h.reweight hI hp hB hc).1
  exact (hg.mono hA).size hI hp

lemma analytic_mem (w : Slab a T Q Λ f κ B) (hQ : 0 < Q) (hT : 0 < T)
    (t : ℝ) (ht : t ∈ Icc a 0) : analytic Q T f t ∈ Icc 0 (f/16) := by
  have hT' : T ≤ Q^2 := by linarith only [(abs_le.mp w.duration).1,w.join.1]
  have h := StripLinearHigh.analytic_bounds hQ hT hT' w.frequency
    (show t ∈ Icc (-(Q^2)) (0:ℝ) from ⟨(abs_le.mp w.duration).1.trans ht.1,ht.2⟩)
  exact ⟨by linarith only [h.1,w.frequency],h.2⟩

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)

/-- For the actual slab, keep the two windows distinct. The smaller
denominator ω is used on the early side of the common endpoint.
The scale threshold depends only on the displayed constants. -/
theorem actual (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ)
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (D : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
    ∀ {f : ℝ}, f ∈ Icc lo U →
    let L := nextScale l
    let Q := q l
    let T := duration c₀ f L
    ∀ {C a : ℝ} {κ B : ℝ → ℝ}, Slab a T Q Λ f κ B → C + Λ + 2 ≤ D →
    ∀ {Z : ℕ → ℤ → J F 2}, StripWaveTail.Estimate L f N Z →
    ∀ {v : J F 2}, ‖v‖ ≤ WaveResolvent.costAll F ha h1 2 →
    ∀ {z : ℝ → J F 1}, ContinuousOn z (Icc a 0) →
    StripWaveAssembly.SourceReady a T Q L f Λ U C V N (epsilon l) κ z (low F v) Z →
      Windows l a T f D (third ha h1 F hd κ L f Z) ∧
      Windows l a T f D (fifth ha h1 F he (SourceCutoff.length α M l) κ L f Z v z) ∧
      Regular ha h1 F he (SourceCutoff.length α M l) κ L f Z v z (Icc a 0) := by
  obtain ⟨K,hK,h₃⟩ := r3 ha h1 F hlo
  obtain ⟨C',_,h₅⟩ := r5_late ha h1 F he hlo U
  let R := 1 + V + WaveResolvent.costAll F ha h1 2
  let C₀ := SourceTuple.constant F α
  let A := 8 * exp (U/16) * R + N
  have h₀ : 0 ≤ C₀ := zero_le_one.trans (SourceTuple.one_le_constant F α)
  have hV₂ := WaveResolvent.costAll_pos F ha h1 2
  have hR : 1+V ≤ R := le_add_of_nonneg_right hV₂.le
  have hR' : 1 ≤ R := (le_add_of_nonneg_right hV).trans hR
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [high_gap ha M hlo,
    valid (C' := C') hc₀ hK h₀ hA hN hΛ D,
    valid (C' := C₀*(1+2*U)) hc₀ hK h₀ hA hN hΛ D] with l hg hscale hscale'
  obtain ⟨hd,hfr,hgap,hq'⟩ := hg
  refine ⟨hd,?_⟩
  intro f hf L Q T C a κ B w hD Z est v hv z hz source
  let ω := base Q D L f T
  let ρ := analytic Q T f
  let W := lateWeight Q D L f T
  let I := Icc a (-T)
  let J₀ := Icc (-T) (0:ℝ)
  have hq := q_pos l
  have hq₁ := q_ge_one l
  have h := hscale f w.frequency
  have hL : 0 < L := zero_lt_one.trans_le h.scale
  have hT : 0 < T := by
    have hf' := w.frequency
    unfold T duration growth
    positivity
  have hw : 0 < ω := mul_pos (Real.rpow_pos_of_pos hq D) (amplitude_pos hL f _)
  have hI : I.Nonempty := nonempty_Icc.mpr w.join.1
  have hJ : J₀.Nonempty := nonempty_Icc.mpr w.join.2
  have ia (t : ℝ) (ht : t ∈ I) : t ∈ Icc a 0 := ⟨ht.1,ht.2.trans w.join.2⟩
  have ja (t : ℝ) (ht : t ∈ J₀) : t ∈ Icc a 0 := ⟨w.join.1.trans ht.1,ht.2⟩
  have lowK (t : ℝ) (ht : t ∈ Icc a 0) : f ≤ κ t :=
    w.final ▸ w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2
  have upper := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
    w.lipB.choose_spec.continuousOn w.derivative
  have earlyK (t : ℝ) (ht : t ∈ I) : κ t ∈ Icc f (Q^Λ) :=
    ⟨lowK t (ia t ht),(le_add_of_nonneg_right (w.nonnegative _ (ia t ht))).trans (upper _ (ia t ht))⟩
  have lateK (t : ℝ) (ht : t ∈ J₀) : |κ t-f| ≤ Q^(-(1/2):ℝ) :=
    (le_add_of_nonneg_right (w.nonnegative _ (ja t ht))).trans (w.late _ (w.join_late ht))
  have upperJ (t : ℝ) (ht : t ∈ J₀) : κ t ∈ Icc f (2*f) := by
    refine ⟨lowK t (ja t ht),?_⟩
    have hdiff := ((le_abs_self _).trans (lateK t ht)).trans (hq'.trans hf.1)
    linarith only [hdiff]
  have hrI t ht := analytic_mem w hq hT t (ia t ht)
  have hrJ t ht := analytic_mem w hq hT t (ja t ht)
  have hW (t : ℝ) (ht : t ∈ J₀) : W t ∈ Icc (amplitude L f t) (2*terminal L) := by
    unfold W
    rw [WaveVarying.late_eq ht.1,two_mul]
    exact ⟨le_add_of_nonneg_right hw.le,add_le_add
      (StripWave.amplitude_le hL w.frequency ht.2) h.join⟩
  have hwp (t : ℝ) (ht : t ∈ J₀) : 0 < W t := (amplitude_pos hL _ _).trans_le (hW _ ht).1
  have hgap' (t : ℝ) (ht : t ∈ J₀) :
      |κ t-f| + SourceCutoff.length α M l ^ (-1-α) ≤ 2 * Q^(-(1/2):ℝ) :=
    (add_le_add (lateK _ ht) hgap).trans_eq (two_mul _).symm
  obtain ⟨hE,hJ'⟩ := (source D hD).2.2.2.2.2
  have hp : 0 < Q^(-(1/5):ℝ) := Real.rpow_pos_of_pos hq _
  have hv' : ‖v‖ ≤ R := hv.trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1+V))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · have ht := h₃ hd hfr hf.1 hL est hI (fun t ht => (ia t ht).2)
      (fun t ht => (earlyK t ht).1) (fun t ht => (hrI t ht).2)
    refine rescale ht.1 hI (fun _ _ => hw) hw.le ?_ h.linearI
    intro t ht
    rw [← sq]
    exact pow_le_pow_left₀ (amplitude_pos hL _ _).le (hE t ht).1 _
  · have ht := h₃ hd hfr hf.1 hL est hJ (fun _ ht => ht.2)
      (fun t ht => (upperJ t ht).1) (fun t ht => (hrJ t ht).2)
    have hp' : 0 < 2*Q^(-(1/2):ℝ) := mul_pos zero_lt_two (Real.rpow_pos_of_pos hq _)
    refine rescale (ht.2 _ hp' hgap') hJ (fun t ht => pow_pos (hwp _ ht) 2)
      zero_le_one ?_ ((one_mul _).trans_le h.linearJ)
    intro t ht
    rw [one_mul]
    exact pow_le_pow_left₀ (amplitude_pos hL _ _).le (hW t ht).1 _
  · have hy := r5_early ha h1 F he (d := SourceCutoff.length α M l) (z := z)
      h.scale w.frequency est hI (fun t ht => (ia t ht).2) earlyK hrI
      (div_le_div_of_nonneg_right hf.2 (by norm_num : (0:ℝ) ≤ 16))
      (fun t ht => (hE t ht).1) hv' (fun t ht => (hE t ht).2.1.trans
        (mul_le_mul_of_nonneg_right hR hw.le)) h.early
    exact rescale hy hI (fun _ _ => hw) hw.le (fun _ _ => (sq _).le) h.nonlinearI
  · have hδ := show 0 < 2*Q^(-(1/5):ℝ) from mul_pos zero_lt_two hp
    have hy := h₅ (z := z) hd hf h.scale est hJ (fun _ ht => ht.2) upperJ hrJ
      hW hδ.le (fun t ht => (hgap' t ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)) zero_le_two))
      hv' (fun t ht => (hJ' t ht).2.1.trans (mul_le_mul_of_nonneg_right hR (hwp _ ht).le))
      (fun t ht => (hJ' t ht).2.2.trans
        ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le one_le_two)
          (hwp _ ht).le).trans (le_mul_of_one_le_left
          (mul_nonneg hδ.le (hwp _ ht).le) hR'))) h.late
    obtain ⟨g,hg⟩ := hy.1
    exact (hg.mono h.nonlinearJ).size hJ (fun t ht => pow_pos (hwp t ht) _)
  · have hκ := w.lip.choose_spec.continuousOn
    have hp (t : ℝ) (ht : t ∈ Icc a 0) := w.frequency.trans_le (lowK t ht)
    have hv'₀ := div_le_div_of_nonneg_right hf.2 (by norm_num : (0:ℝ) ≤ 16)
    apply Regular.combine ha h1 F he w.join
    · exact regular ha h1 F he _ h.scale w.frequency est hκ hp hz (Icc_subset_Icc_right w.join.2)
        ((earlyK _ (right_mem_Icc.mpr w.join.1)).1.trans (earlyK _ (right_mem_Icc.mpr w.join.1)).2)
        (fun t ht => (earlyK t ht).2) hrI hv'₀ hw.le
        (b := fun _ => ω) (fun t ht => ⟨(hE _ ht).1,le_rfl⟩) hv'
        (fun t ht => (hE t ht).2.1.trans (mul_le_mul_of_nonneg_right hR hw.le)) h.early
    · have hR₀ : 0 ≤ 2*terminal L := by unfold terminal; positivity
      exact regular ha h1 F he _ h.scale w.frequency est hκ hp hz (Icc_subset_Icc_left w.join.1)
        (hf.2.trans (by linarith [w.frequency] : U ≤ 2*U))
        (fun t ht => (upperJ t ht).2.trans (mul_le_mul_of_nonneg_left hf.2 zero_le_two))
        hrJ hv'₀ hR₀ hW hv' (fun t ht => (hJ' t ht).2.1.trans
          (mul_le_mul_of_nonneg_right hR (hwp t ht).le)) (hscale' f w.frequency).late

end Physical

section Solver
open SourceCutoff (Mass Prices)
open StripLinearLow (Raw weight second tiny slot)
open StripLinearSplit (SourceJets)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open LateContraction (Base Cap)
variable {n₆ n₇ : ℕ} {ω : ℝ}
  {x : ℝ → ℤ → J F 1}

def mixed (x : ℝ → ℤ → J F 1) (k s : ℝ) := Mixed.assemble 0 (x s) k

/-- Keep separate early and late controls, since the early cost
has to be exponentially small. -/
structure Controls (l T ω a f : ℝ) (n₇ : ℕ)
    (x : ℝ → ℤ → J F 1) (u v : ℝ → ℝ) : Prop where
  early : Mass u (epsilon l)
  late : Mass v (2*budget l)
  base : Base (q l) (nextScale l) v v v u
  first : ∀ k, ∀ t ∈ Icc a (-T), exp (analytic (q l) T f t * |k|) * ‖mixed x k t‖ ≤ ω*u k
  last : ∀ k, ∀ t ∈ Icc (-T) 0,
    exp (analytic (q l) T f t * |k|) * weightedNorm (phi F) (mixed x k t) ≤
      second T (growth f (nextScale l)) (terminal (nextScale l)) ω (tiny (nextScale l)) t * v k
  jets : ∀ k, SourceJets (q l) (StripWave.mu (nextScale l)) T (growth f (nextScale l))
    (terminal (nextScale l)) ω (tiny (nextScale l)) |k| (v k) (v k) n₇
    (analytic (q l) T f) (mixed x k) (fun _ => 0)

theorem to_cap {g : ℝ → ℝ} {P : ℝ} (h : Mass g P) : Cap g P :=
  Cap.of_integral h.pos h.summable h.price

theorem to_base {u v : ℝ → ℝ} (hl : 0 ≤ l)
    (hu : Mass u (epsilon l)) (hv : Mass v (2*budget l)) :
    Base (q l) (nextScale l) v v v u := by
  have h := to_cap hv
  have hg := (h.add h).add h
  have hq := Real.rpow_pos_of_pos (q_pos l) (-(1/6))
  refine ⟨⟨hq.le,hg.meas,hg.bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩,?_⟩
  · unfold budget
    linarith
  have he : epsilon l ≤ tiny (nextScale l) := by
    rw [← SourceCutoff.tiny_sq l,sq]
    exact mul_le_of_le_one_left (SourceCutoff.tiny_pos _).le (SourceCutoff.tiny_le _ hl)
  have h' := to_cap hu
  exact ⟨(SourceCutoff.tiny_pos _).le,h'.meas,h'.bound.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem Controls.raw {u v : ℝ → ℝ} (h : Controls l T ω a f n₇ x u v)
    (k : ℝ) (hc : ContinuousOn (mixed x k) (Icc a 0)) (κ : ℝ → ℝ) :
    Raw (q l) (StripWave.mu (nextScale l)) a T (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) |k| (v k) (u k)
      κ (analytic (q l) T f) (mixed x k) (fun _ => 0) :=
  (h.jets k).toRaw (h.late.pos _) (h.early.pos _)
    (hc.aestronglyMeasurable measurableSet_Icc) aestronglyMeasurable_const
    (by simpa only [norm_zero,mul_zero,add_zero] using h.first k)
    (by simpa only [norm_zero,mul_zero,add_zero] using h.last k)

theorem controls (p : Prices l (StripWave.mu (nextScale l)) T (growth f (nextScale l))
    (terminal (nextScale l)) ω n₆ n₇) (ht : a ≤ -T)
    (h : Windows l a T f n₆ (project x)) :
    ∃ u v, Controls l T ω a f n₇ (project x) u v := by
  let L := nextScale l
  let H := growth f L
  let Q := q l
  let δ := tiny L
  let r := terminal L
  let ρ := analytic Q T f
  let y := project x
  have he : base Q n₆ L f T = ω := by
    rw [base,Real.rpow_natCast,amplitude]
    exact p.weights.endpoint.symm
  have hw : lateWeight Q n₆ L f T = weight T H r ω := by rw [lateWeight,he]
  have hI : Size (Icc a (-T)) 1 ρ (fun _ => ω) y (epsilon l) := by
    rw [← he]
    exact h.early
  have hJ : Size (Icc (-T) 0) 1 ρ (fun t => weight T H r ω t ^ 2) y (budget l) := by
    rw [← hw]
    exact h.late
  have hp := p.weights.omega
  have hT := neg_nonpos.mpr p.ht
  have hm (t : ℝ) : 0 < weight T H r ω t := hp.trans_le (p.weights.low t)
  obtain ⟨u,hu,hz,hi,hc,hI'⟩ := hI.as_mass (nonempty_Icc.mpr ht) (fun _ _ => hp)
  obtain ⟨v,hv,hz',hj,hc',hJ'⟩ := hJ.as_mass (nonempty_Icc.mpr hT)
    (fun t _ => pow_pos (hm t) 2)
  have hU : Mass u (epsilon l) := ⟨hu,hz,hi,hc⟩
  have hV := Mass.scale (show Mass v (budget l) from ⟨hv,hz',hj,hc'⟩) zero_le_two
  have bound (k t : ℝ) (ht' : t ∈ Icc (-T) 0) {b : ℝ}
      (hb : b ≤ 2 * ‖mixed y k t‖) :
      exp (ρ t * |k|) * b ≤ second T H r ω δ t * (2*v k) := by
    have hw' := hm t
    have hd : 0 < δ := SourceCutoff.tiny_pos l
    calc
      _ ≤ exp (ρ t * |k|) * (2*‖mixed y k t‖) :=
        mul_le_mul_of_nonneg_left hb (exp_pos _).le
      _ = 2 * (exp (ρ t * |k|) * ‖mixed y k t‖) := mul_left_comm _ _ _
      _ ≤ 2 * (weight T H r ω t ^ 2 * v k) :=
        mul_le_mul_of_nonneg_left (hJ' k t ht') zero_le_two
      _ ≤ _ := by
        rw [mul_left_comm,second]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hV.pos k)
  refine ⟨_,_,hU,hV,to_base p.large hU hV,hI',fun k t h => bound k t h
    (SourceCutoff.weighted_le _),?_⟩
  intro k
  have jet (i : Fin 2) (hi : i.val ≤ 1) (t : ℝ) (ht' : t ∈ Icc (-T) 0) :
      exp (ρ t * |k|) * ‖VerticalJet.coord (Weighted.both F) 1 i (mixed y k t)‖ ≤
        second T H r ω δ t * slot Q (StripWave.mu L) T H r n₇ i.val t * (2*v k) := by
    have hw' := hm t
    have hd : 0 < δ := SourceCutoff.tiny_pos l
    refine (bound k t ht' ((VerticalJet.norm_coord_le _ _ i _).trans ?_)).trans ?_
    · exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by unfold second; positivity)
      (p.slot_price hi ht'.1).1) (hV.pos k)
  refine ⟨hV.pos k,hV.pos k,?_,jet 1 le_rfl⟩
  intro t ht'
  rw [norm_zero,mul_zero,add_zero]
  exact jet 0 zero_le_one t ht'

end Solver

section Connection
open WaveAssembly (seed)
open StripWaveAssembly (Frozen)
open StripWaveTail (coeff)
open StripWaveEquation (input)
variable {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10}
  {hl : 0 ≤ f} {K G : ℝ}
  {g : WaveCone.Frozen F ha h1 f (StripWave.mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (StripWave.mu L) hl (seed g 0)}

theorem low_seed (g : WaveCone.Frozen F ha h1 f (StripWave.mu L) K G
    (WaveAssembly.pair F ha h1 f)) : low F (seed g 2) = seed g 1 := by
  apply GraphEnergy.iota_injective F 1
  rw [low,JetCompact.iota_lower,WaveAssembly.seed_image,WaveAssembly.seed_image]

theorem seed_bound (h : Frozen p N) : ‖seed g 2‖ ≤ WaveResolvent.costAll F ha h1 2 := by
  simpa only [h.lifts] using p.control 1

theorem frozen_input (h : Frozen p N) (s : ℝ) :
    low F ∘ frozen (seed g 2) L f (coeff p) s = input p s := by
  funext k
  have e : low F (amplitude L f s • seed g 2) = amplitude L f s • low F (seed g 2) :=
    map_smul ((low F).restrictScalars ℝ) _ _
  rw [Function.comp_apply,frozen,map_add,line_lower,map_neg,e,low_seed,input,
    (p.formal 0).first,h.lifts]
  have first (u : J F 1) (r : ℝ) :
      line (-(r • u)) k = r • WaveCoefficients.seed u
        (GraphNegative.jet (Weighted.both F) 1 u) k := by
    unfold line WaveCoefficients.seed
    split
    · exact (smul_neg _ _).symm
    split
    · rw [map_neg,map_smul,smul_neg]
    · rw [smul_zero]
  rw [first]
  rfl

theorem actual_input (p : WaveHigh.Series F he ha h1 f (StripWave.mu L) hl (seed g 0)) (z : ℝ → J F 1) (s k : ℝ) :
    Mixed.assemble 0 (travel z L f (coeff p) s) k =
      WaveVarying.modes z s k + StripWaveAssembly.mode L f (coeff p) s k := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    rw [Mixed.integers_apply,Mixed.assemble_int]
    simp only [travel,StripWaveAssembly.mode,StripWave.waveMode,Mixed.assemble_int]
    suffices line (z s) j = WaveVarying.modes z s (j:ℝ) by rw [this]; rfl
    have hminus : (j:ℝ) = -1 ↔ j = -1 := by exact_mod_cast Iff.rfl
    simp [line,WaveVarying.modes,hminus]
  have h₁ : k ≠ 1 := fun e => hk ⟨1, by simp [e]⟩
  have h₂ : k ≠ -1 := fun e => hk ⟨-1, by simp [e]⟩
  simp [Mixed.assemble,hk,StripWaveAssembly.mode,StripWave.waveMode,WaveVarying.modes,h₁,h₂]

/-- Reindex the absolutely convergent arity and mode sum in the source
to the one defining the nonlinear potential in the frozen equation. -/
theorem frozen_nonlinear (h : Frozen p N) (s : ℝ) (k : ℤ)
    (hs : Summable (fun i => ‖SourceTail.symbol (uncut ha h1 F he f)
      (low F ∘ frozen (seed g 2) L f (coeff p) s) i‖)) :
    nonlinear (uncut ha h1 F he f) (low F ∘ frozen (seed g 2) L f (coeff p) s) k =
      StripWaveEquation.nonlinear p s k := by
  rw [frozen_input h] at hs ⊢
  let A := total ⁻¹' ({k} : Set ℤ)
  let z := SourceTail.symbol (uncut ha h1 F he f) (input p s)
  let M := WaveKernel.matrix F he ha h1 f hl 1 le_rfl
  let E := WaveSummation.expansion M (input p s) k
  have hA : Summable (A.indicator z) :=
    summable_subtype_iff_indicator.mp (hs.of_norm.subtype (fun i => i ∈ A))
  have heq (i : ℕ) : (∑' t : Fin (i+2) → ℤ, A.indicator z ⟨i,t⟩) = E (i+2) := by
    have hn : 2 ≤ i+2 := by omega
    rw [show E (i+2) = WaveCoefficients.atomic M (i+2) (fun _ => input p s) k by
      simp only [E,WaveSummation.expansion,ite_eq_left hn]]
    unfold WaveCoefficients.atomic
    refine tsum_congr fun t => ?_
    simp only [A,z,indicator,mem_preimage,mem_singleton_iff,total,SourceTail.symbol,M,
      uncut,dite_eq_left hl,SourceTuple.full_eq F he ha h1 f hl hn,WaveKernel.atomMap_apply]
  have he' : Summable E := (summable_nat_add_iff 2).mp (hA.sigma.congr heq)
  rw [nonlinear,push,tsum_subtype A,hA.tsum_sigma,tsum_congr heq]
  change (∑' i, E (i+2)) = ∑' i, E i
  conv_rhs => rw [he'.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr he').tsum_eq_zero_add]
  have h₀ : E 0 = 0 := by simp [E,WaveSummation.expansion]
  have h₁ : E 1 = 0 := by simp [E,WaveSummation.expansion]
  rw [h₀,h₁,zero_add,zero_add]

end Connection

section Continuity

variable {x : ℝ → ℤ → J F 1} {I : Set ℝ}

theorem mixed_cont (hx : ∀ j, ContinuousOn (fun s => x s j) I)
    (k : ℝ) : ContinuousOn (mixed x k) I := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    unfold mixed
    simp only [Mixed.integers_apply,Mixed.assemble_int]
    exact hx j
  have h : mixed x k = 0 := by funext s; simp [mixed,Mixed.assemble,hk]
  rw [h]
  exact continuousOn_const

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
  {d : ℝ} {Z : ℕ → ℤ → J F 2}

theorem third_cont (hd : 8 ≤ d) (est : StripWaveTail.Estimate L f N Z)
    (hκ : ContinuousOn κ (Icc a 0)) (hp : ∀ t ∈ Icc a 0, 0 < κ t)
    (k : ℝ) : ContinuousOn (mixed (third ha h1 F hd κ L f Z) k) (Icc a 0) := by
  apply mixed_cont
  intro j
  by_cases hj : j = 0
  · simp only [third,project,ite_eq_left hj]
    exact continuousOn_const
  simp only [third,project,ite_eq_right hj,ratioError]
  have hh := (low F).continuous.comp_continuousOn (residual_cont (a := a) est j)
  have hdiv := (continuousOn_const (c := f)).div hκ (fun t ht => (hp t ht).ne')
  have hlam := (SlowSymbol.symbol ha h1 hd F 1).continuous.comp_continuousOn
    (hκ.mul (continuousOn_const (c := (j:ℝ))))
  exact (hlam.clm_apply hh).sub (hdiv.smul
    ((SourceCutoff.full ha h1 F (f*(j:ℝ))).continuous.comp_continuousOn hh))

end Continuity

section Finish
open SourceCutoff (Mass Prices)
open StripLinearLow (Raw tiny)
open StripLinearSplit (SourceJets)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (mu)

def Ready (l T ω a f : ℝ) (n₇ : ℕ) (κ : ℝ → ℝ)
    (x : ℝ → ℤ → J F 1) : Prop :=
  ∃ u v, Controls l T ω a f n₇ x u v ∧
    ∀ k, ContinuousOn (mixed x k) (Icc a 0) ∧
      Raw (q l) (mu (nextScale l)) a T (growth f (nextScale l))
        (terminal (nextScale l)) ω (tiny (nextScale l)) |k| (v k) (u k)
        κ (analytic (q l) T f) (mixed x k) (fun _ => 0) ∧
      SourceJets (q l) (mu (nextScale l)) T (growth f (nextScale l))
        (terminal (nextScale l)) ω (tiny (nextScale l)) |k| (v k) (v k) n₇
        (analytic (q l) T f) (mixed x k) (fun _ => 0)

theorem ready_of_windows {x : ℝ → ℤ → J F 1} {n₆ n₇ : ℕ} {ω : ℝ}
    (p : Prices l (mu (nextScale l)) T (growth f (nextScale l))
      (terminal (nextScale l)) ω n₆ n₇)
    (ht : a ≤ -T) (h : Windows l a T f n₆ (project x))
    (hc : ∀ k, ContinuousOn (mixed (project x) k) (Icc a 0)) :
    Ready l T ω a f n₇ κ (project x) := by
  obtain ⟨u,v,hc'⟩ := controls p ht h
  exact ⟨u,v,hc',fun k => ⟨hc k,hc'.raw k (hc k) κ,hc'.jets k⟩⟩

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)

/-- Lemma 5.8(i), r₃ and r₅. Both have zero scalar part. Use the same
series and terminal vector that enter the physical wave construction.
Each nonlinear potential converges absolutely at every time. -/
theorem r₃_r₅ (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ)
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
    ∀ {f : ℝ}, f ∈ Icc lo U →
    let L := nextScale l
    let Q := q l
    let T := duration c₀ f L
    let d := SourceCutoff.length α M l
    ∀ {C a : ℝ} {κ B : ℝ → ℝ}, Slab a T Q Λ f κ B → C + Λ + 2 ≤ n₆ →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
      {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)},
    StripWaveAssembly.Frozen p N →
    ∀ {z : ℝ → J F 1}, ContinuousOn z (Icc a 0) →
    StripWaveAssembly.SourceReady a T Q L f Λ U C V N (epsilon l) κ z (seed g 1) (coeff p) →
    ∀ {ω : ℝ} {n₇ : ℕ},
    Prices l (mu L) T (growth f L) (terminal L) ω n₆ n₇ →
      Ready l T ω a f n₇ κ (third ha h1 F hd κ L f (coeff p)) ∧
      Ready l T ω a f n₇ κ (fifth ha h1 F he d κ L f (coeff p) (seed g 2) z) ∧
      Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc a 0) ∧
      ∀ t ∈ Icc a 0, ∀ j,
        nonlinear (uncut ha h1 F he f)
          (low F ∘ frozen (seed g 2) L f (coeff p) t) j =
            StripWaveEquation.nonlinear p t j := by
  filter_upwards [actual ha h1 F he hc₀ M hlo U hN hV hΛ n₆] with l h
  obtain ⟨hd,h⟩ := h
  refine ⟨hd,?_⟩
  intro f hf L Q T d C a κ B w hD K G hl g p hp z hz source ω n₇ prices
  have ht : ∀ t ∈ Icc a 0, 0 < κ t := fun t h =>
    w.frequency.trans_le (w.final ▸ w.anti h (right_mem_Icc.mpr w.start_neg.le) h.2)
  obtain ⟨hy,hx,hreg⟩ := h hf w hD hp.tail.major (seed_bound hp) hz
    (by rw [low_seed]; exact source)
  exact ⟨ready_of_windows prices w.join.1 hy
      (third_cont ha h1 F hd hp.tail.major w.lip.choose_spec.continuousOn ht),
    ready_of_windows prices w.join.1 hx (mixed_cont hreg.cont),hreg,
    fun t ht j => frozen_nonlinear hp t j (hreg.inf t ht)⟩

end Finish

end Gsqg.SourceTailWindows
