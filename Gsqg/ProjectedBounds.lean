module

public import Gsqg.ProjectedFrame
public import Gsqg.FirstStretch

@[expose] public section

/-! The actual correction has the two quantitative bounds in the
stretching lemma, including the endpoint of the Lipschitz interval. -/

noncomputable section
namespace Gsqg.Outer.Prediction
open MovingFrame StripMatrix StripSpace Projection FirstStretch Stretch Set Filter
open scoped NNReal

variable {a : Parameters} {T : ℝ} (p : Prediction a T) (v : StripSource.Family a T)
  (j : ℕ) (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a)

def base (x : a.space) (t : ℝ) : Mat :=
  if ht : t ∈ Icc 0 T then operator (p.predicted x) ⟨t,ht⟩ else 0

theorem base_on (x : a.space) (t : Icc 0 T) :
    p.base x t = operator (p.predicted x) t := dite_eq_left t.property

theorem base_cont (x : a.space) : ContinuousOn (p.base x) (Icc 0 T) := by
  have h : Continuous fun t : Icc 0 T => (p.predicted x,t) :=
    continuous_const.prodMk continuous_id
  have hc := continuous_operator.comp h
  exact continuousOn_iff_continuous_domRestrict.mpr
    (hc.congr fun t => (p.base_on x t).symm)

theorem base_trace (x : a.space) (t : ℝ) (ht : t ∈ Icc 0 T) :
    traceless (p.base x t) := by
  rw [base,dite_eq_left ht]
  exact operator_trace (p.trace x) _

def residual (x : a.space) := p.coefficient v j hα h1 hd x - p.base x

theorem residual_trace (x : a.space) (t : ℝ) (ht : t ∈ Icc 0 T) :
    traceless (p.residual v j hα h1 hd x t) := by
  have hb := p.base_trace x t ht
  have hc : traceless (p.coefficient v j hα h1 hd x t) := by
    rw [coefficient,dite_eq_left ht]
    exact p.path_trace v j hα h1 hd _
  simp only [residual,Pi.sub_apply,traceless,show ∀ A B : Mat, ∀ z, (A-B) z = A z - B z from fun _ _ _ => rfl,
    Prod.fst_sub,Prod.snd_sub] at *
  linarith

theorem residual_cont (x : a.space) :
    ContinuousOn (p.residual v j hα h1 hd x) (Icc 0 T) :=
  (FrameExistence.matrix_slice (p.joint v j hα h1 hd) x).sub (p.base_cont x)

private theorem box_of_entries {A : Mat} {d : ℝ} (h : ∀ i k, |entry A i k| ≤ d) :
    Box A d := by
  constructor
  · simpa [entry,entries] using h 0 0
  · simpa [entry,entries] using h 0 1
  · simpa [entry,entries] using h 1 0
  · simpa [entry,entries] using h 1 1

private theorem entry_sub (A B : Mat) (i k : Fin 2) :
    entry (A-B) i k = entry A i k - entry B i k := by
  unfold entry
  split <;> rfl

private theorem entry_operator (P : Paths (Icc 0 T)) (t : Icc 0 T) (i k : Fin 2) :
    entry (operator P t) i k = P i k t := by
  fin_cases i <;> fin_cases k <;> simp [entry,operator,assemble_apply]

theorem residual_entry (x : a.space) (t : Icc 0 T) (i k : Fin 2) :
    entry (p.residual v j hα h1 hd x t) i k =
    (p.projected v j hα h1 hd x - p.predicted x) i k t := by
  rw [residual,Pi.sub_apply,entry_sub,p.coefficient_on v j hα h1 hd x t,p.base_on x t]
  change entry (operator _ _) _ _ - _ = _
  rw [entry_operator,entry_operator]
  rfl

theorem residual_bound (x : a.space) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Box (p.residual v j hα h1 hd x t) p.tolerance := by
  apply box_of_entries
  intro i k
  rw [p.residual_entry v j hα h1 hd x ⟨t,ht⟩]
  exact (assigned_error v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted x i k).1 _

theorem residual_lip (x : a.space) (t u : ℝ) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (lt : (p.start : ℝ) ≤ t) (lu : (p.start : ℝ) ≤ u) :
    Box (p.residual v j hα h1 hd x t - p.residual v j hα h1 hd x u) (p.lip*|t-u|) := by
  apply box_of_entries
  intro i k
  rw [entry_sub,p.residual_entry v j hα h1 hd x ⟨t,ht⟩,p.residual_entry v j hα h1 hd x ⟨u,hu⟩]
  have h := (assigned_error v j p.radius hα h1 hd p.start p.tolerance p.lip p.predicted x i k).2
  have q := h.dist_le_mul (x := ⟨t,ht⟩) (y := ⟨u,hu⟩) lt lu
  rw [Subtype.dist_eq,Real.dist_eq,Real.dist_eq] at q
  exact q

end Gsqg.Outer.Prediction
