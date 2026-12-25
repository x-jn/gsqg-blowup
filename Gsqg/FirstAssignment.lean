module

public import Gsqg.ProjectedBounds

@[expose] public section

/-! Connecting the first prediction and its correction to all three
matrix-class requirements. The input only concerns the uncorrected A₁.
The cutoff path used here comes from the common solution family. -/
noncomputable section
namespace Gsqg.Outer.Prediction

open MovingFrame StripMatrix StripSpace FirstStretch Stretch Set Filter
open scoped NNReal

variable {a : Parameters} {L c C f τ : ℝ}

structure FirstEntries (c C f τ L : ℝ) (B : ℝ → Mat) : Prop where
  B12 : ∀ t ∈ full L, c ≤ (entries (B t)).b ∧ (entries (B t)).b ≤ C
  B11 : ∀ t ∈ full L, |(entries (B t)).a| ≤ C*waveAt L f t + (L⁻¹)^400
  B21 : ∀ t ∈ full L, c*waveAt L f t - (L⁻¹)^400 ≤ (entries (B t)).c ∧
    (entries (B t)).c ≤ C*waveAt L f t + (L⁻¹)^400
  reg11 : Regular (fun t => (entries (B t)).a) (source L τ) (C*freq L)
  reg12 : Regular (fun t => (entries (B t)).b) (source L τ) (C*freq L)
  reg21 : Regular (fun t => (entries (B t)).c) (source L τ) (C*freq L)
  reg22 : Regular (fun t => (entries (B t)).d) (source L τ) (C*freq L)

theorem nonnegative (L : ℝ) : 0 ≤ time L := by unfold time; positivity

def first (L τ : ℝ) (hτ : 0 < τ) (hu : τ ≤ 1/2) (r : Radius a (time L))
    (A : C(a.space × Icc 0 (time L), Mat)) (hA : ∀ z, traceless (A z)) :
    Prediction a (time L) where
  radius := r
  start := ⟨(1-τ)*time L, mul_nonneg (by linarith) (nonnegative L),
    mul_le_of_le_one_left (nonnegative L) (by linarith)⟩
  tolerance := (FirstStretch.error L / 2).toNNReal
  lip := L.toNNReal
  predicted := encode A
  trace := encode_trace A hA

variable (v : StripSource.Family a (time L)) (hα : 0 < a.α) (h1 : a.α < 1)
  (hd : StripData.Conclusions a) (hτ : 0 < τ) (hu : τ ≤ 1/2) (r : Radius a (time L))
  (A : C(a.space × Icc 0 (time L), Mat)) (hA : ∀ z, traceless (A z))

theorem first_base (x : a.space) (t : Icc 0 (time L)) :
    (first L τ hτ hu r A hA).base x t = A (x,t) := by
  rw [base_on]
  exact encode_operator _ x t

theorem first_data (hL : 0 ≤ L) (x : a.space)
    (hb : FirstEntries c C f τ L ((first L τ hτ hu r A hA).base x)) :
    let p := first L τ hτ hu r A hA
    Data c C f τ L (p.base x) (p.residual v 0 hα h1 hd x) := by
  let p := first L τ hτ hu r A hA
  refine ⟨p.base_cont x,p.residual_cont v 0 hα h1 hd x,p.base_trace x,
    p.residual_trace v 0 hα h1 hd x,hb.B12,hb.B11,hb.B21,?_,
    hb.reg11,hb.reg12,hb.reg21,hb.reg22,?_⟩
  · intro t ht
    apply (p.residual_bound v 0 hα h1 hd x t ht).mono
    change ((FirstStretch.error L/2).toNNReal : ℝ) ≤ _
    exact (Real.coe_toNNReal _ (by unfold FirstStretch.error; positivity)).le
  · intro t ht u htu
    apply (p.residual_lip v 0 hα h1 hd x t u (terminal_subset hu ht)
      (terminal_subset hu htu) ht.1 htu.1).mono
    exact mul_le_mul_of_nonneg_right (Real.coe_toNNReal L hL).le (abs_nonneg _)

theorem first_class {f₀ f₁ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    ∃ cH CH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 1 ≤ CH ∧
      ∀ᶠ L : ℝ in atTop, ∀ f τ, f₀ ≤ f → f ≤ f₁ → ∀ (hτ : 0 < τ) (hτ' : τ ≤ window f₁)
        (a : Parameters) (v : StripSource.Family a (time L))
        (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)
        (r : Radius a (time L)) (A : C(a.space × Icc 0 (time L), Mat))
        (hA : ∀ z, traceless (A z)) (x : a.space),
        let p := first L τ hτ (le_trans hτ' (min_le_left _ _)) r A hA
        let F := p.frame v 0 hα h1 hd (nonnegative L) x
        FirstEntries c C f τ L (p.base x) → Member cH CH τ L F (b₀ (p.base x) F) := by
  obtain ⟨cH,CH,hcH,hcH',hCH,h⟩ := first_strip hc hC hf₀ hf₁
  refine ⟨cH,CH,hcH,hcH',hCH,?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with L hs hL
  intro f τ hf hf' hτ hτ' a v hα h1 hd r A hA x p F hb
  have hu : τ ≤ 1/2 := hτ'.trans (min_le_left _ _)
  have data := first_data v hα h1 hd hτ hu r A hA hL x hb
  have core := (hs f τ hf hf' hτ hτ' _ _ data).2
  have heq : p.base x + p.residual v 0 hα h1 hd x = p.coefficient v 0 hα h1 hd x := by
    unfold residual
    abel
  change ∀ G : Frame (time L) (p.base x + p.residual v 0 hα h1 hd x),
    Member cH CH τ L G (b₀ (p.base x) G) at core
  rw [heq] at core
  exact core F

end Gsqg.Outer.Prediction
