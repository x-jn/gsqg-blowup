module

public import Gsqg.PicardLimit
public import Gsqg.FrozenTransport

@[expose] public section

/-!
# Uniform short-time existence and the continuation criterion, ou:local(i)

The interval provided by Picard iteration depends on the velocity bound
and the initial gradient alone. Uniqueness on an open overlap justifies
restarting before a regular endpoint. This also gives a quantitative
obstruction to a bounded gradient at a finite maximal time.
-/

noncomputable section
open Set Filter Gsqg.Lifetime
open scoped ENNReal Topology

namespace Gsqg.LocalExistence

variable {α C M S T t δ : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- The same solution can be restarted at any regular time. The right
endpoint in the shifted problem is included, so its absolute time must
be strictly below the original lifetime. -/
theorem restart_iff (hα : α ≤ 1) (h : Maximal α f θ u)
    (ht : 0 ≤ t) (hl : ENNReal.ofReal t < lifetime α f) (hδ : 0 < δ) :
    ExistsThrough α (θ t) δ ↔ ENNReal.ofReal (t + δ) < lifetime α f := by
  constructor
  · intro he
    obtain ⟨r,htr,hr⟩ := lt_lifetime_iff.mp hl
    obtain ⟨s,hts,hs⟩ := exists_between (lt_min htr (lt_add_of_pos_right t hδ))
    have hsol := h.solves s (ht.trans_lt hts) ((ENNReal.ofReal_le_ofReal
      (hs.le.trans (min_le_left r (t+δ)))).trans_lt (h.extendible r hr))
    exact h.extendible _ (extend_from_interior (EnergyUnique.unique_closed hα)
      hsol ht hts (by linarith [lt_of_lt_of_le hs (min_le_right r (t+δ))]) he)
  · intro he
    have hsol := h.solves (t+δ) (by linarith) he
    have hr := restart hsol ht (lt_add_of_pos_right t hδ)
    rw [add_sub_cancel_left] at hr
    exact ⟨_,_,hr⟩

theorem regular_slice (h : Maximal α f θ u) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < lifetime α f) : SmoothPeriodic (θ t) := by
  obtain ⟨r,htr,hr⟩ := lt_lifetime_iff.mp hl
  exact slice (h.solves r (ht.trans_lt htr) (h.extendible r hr)) ⟨ht,htr.le⟩

theorem remaining_time (hα : α ≤ 1) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T)
    (he : ExistsThrough α (θ t) δ) : δ < T-t := by
  have hpos := ht.1.trans_lt ht.2
  have hl := ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr ht.2).trans_eq hT.symm
  have hs := (restart_iff hα h ht.1 hl (closed_positive he)).mp he
  linarith [(ENNReal.ofReal_lt_ofReal_iff hpos).mp (hs.trans_eq hT)]

/-- A proof using restart alone. In particular even a sequence of times
approaching a finite maximal endpoint cannot have bounded gradients. -/
theorem gradient_to_top (hα : α ≤ 1)
    (hd : UniformDuration α (fun g => (gradSup g).toReal)) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) :
    Tendsto (fun t => (gradSup (θ t)).toReal) (𝓝[<] T) atTop := by
  have hp := ENNReal.ofReal_pos.mp (h.positive.trans_eq hT)
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨δ,hδ,hex⟩ := hd K
  filter_upwards [Ioo_mem_nhdsLT hp, Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht ht'
  have hl := ((ENNReal.ofReal_lt_ofReal_iff hp).mpr ht.2).trans_eq hT.symm
  have hr := regular_slice h ht.1.le hl
  by_contra! hg
  have hs := remaining_time hα h hT ⟨ht.1.le,ht.2⟩ (hex _ hr hg.le)
  linarith [ht'.1]

theorem gradSup_to_top (hα : α ≤ 1)
    (hd : UniformDuration α (fun g => (gradSup g).toReal)) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) :
    Tendsto (fun t => gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤) := by
  have hp := ENNReal.ofReal_pos.mp (h.positive.trans_eq hT)
  refine (ENNReal.tendsto_ofReal_nhds_top.mpr (gradient_to_top hα hd h hT)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with t ht
  have hl := ((ENNReal.ofReal_lt_ofReal_iff hp).mpr ht.2).trans_eq hT.symm
  have hr := regular_slice h ht.1.le hl
  exact ENNReal.ofReal_toReal (Gradient.finite (Gradient.gradSize_continuous hr.1).continuousOn)

/-- In this interval the bound on the initial gradient fixes the iteration
time, regardless of the size of higher derivatives. -/
theorem short_time (hα : α ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : Uniqueness.OperatorBound α C) (hf : SmoothPeriodic f)
    (hg : (gradSup f).toReal ≤ M) (hp : 0 < S) (hS : S ≤ Picard.duration C M)
    (hflow : FrozenTransport.SmoothBackwards S) :
    ExistsThrough α f S := by
  obtain ⟨w,v,h,h0⟩ := FrozenTransport.exists_family hα hp hf hflow
  exact PicardLimit.common_interval hα hC hM hb hf hg hS h h0

theorem uniform_duration (hα : α ≤ 1) (hC : 0 ≤ C)
    (hb : Uniqueness.OperatorBound α C)
    (hflow : ∀ S : ℝ, 0 < S → FrozenTransport.SmoothBackwards S) :
    UniformDuration α (fun g => (gradSup g).toReal) := by
  intro M
  have hm : 0 ≤ max M 0 := le_max_right _ _
  have hp := Picard.duration_positive hC hm
  exact ⟨_,hp,fun _ hf hg => short_time hα hC hm hb hf
    (hg.trans (le_max_left _ _)) hp le_rfl (hflow _ hp)⟩

/-- The PDE part of ou:local(i) using the spatial operator estimate
and smooth dependence of ordinary characteristics on their endpoints. -/
theorem local_theory_of_flow (hα : α ≤ 1) (hC : 0 ≤ C)
    (hb : Uniqueness.OperatorBound α C)
    (hflow : ∀ S : ℝ, 0 < S → FrozenTransport.SmoothBackwards S) :
    LocalTheory α :=
  Lifetime.local_theory (EnergyUnique.unique_closed hα) (uniform_duration hα hC hb hflow)
    (GradientControl.integral_control hC hb)

/-- Quantitative restart obstruction at a finite maximal time. In
particular the allowed interval cannot include the remaining time. -/
theorem duration_lt_remaining (hα : α ≤ 1) (hC : 0 ≤ C)
    (hb : Uniqueness.OperatorBound α C)
    (hflow : ∀ S : ℝ, 0 < S → FrozenTransport.SmoothBackwards S)
    (h : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    Picard.duration C (gradSup (θ t)).toReal < T - t := by
  have hl := ((ENNReal.ofReal_lt_ofReal_iff (ht.1.trans_lt ht.2)).mpr ht.2).trans_eq hT.symm
  have hr := regular_slice h ht.1 hl
  have hp := Picard.duration_positive hC (ENNReal.toReal_nonneg (a := gradSup (θ t)))
  exact remaining_time hα h hT ht
    (short_time hα hC ENNReal.toReal_nonneg hb hr le_rfl hp le_rfl (hflow _ hp))

theorem gradient_lower (hα : α ≤ 1) (hC : 0 ≤ C)
    (hb : Uniqueness.OperatorBound α C)
    (hflow : ∀ S : ℝ, 0 < S → FrozenTransport.SmoothBackwards S)
    (h : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    1 / (T - t) - 1 < 32 * C * Real.sqrt (2 * Real.exp 1) * (gradSup (θ t)).toReal := by
  have hd := duration_lt_remaining hα hC hb hflow h hT ht
  have hs := Picard.speed_nonneg hC (ENNReal.toReal_nonneg (a := gradSup (θ t)))
  unfold Picard.duration at hd
  rw [div_lt_iff₀ (by positivity)] at hd
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (sub_pos.mpr ht.2)]
  unfold Picard.speed Picard.radius at hd
  linarith

end Gsqg.LocalExistence
