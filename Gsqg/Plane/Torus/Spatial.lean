module

public import Gsqg.Plane.Torus.LocalGradient
public import Gsqg.Plane.Torus.LocalIntegral
public import Gsqg.Plane.Torus.Speed
public import Gsqg.Plane.Torus.Insertion
public import Gsqg.Plane.Torus.Translate

/-!
# Uniform regularity outside the selected periodic ball

Every smooth closed interval has a fresh material coordinate chart.
Its inverse flow moves each physical point by at most a fixed multiple
of the length of the interval. The bootstrap bounds are independent
of this choice of interval, including near the maximal lifespan.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Real ENNReal Topology

namespace Gsqg.Plane.Torus

open Local Exterior

/-- One upper bound for every smooth closed solution with this initial
datum, valid off the same Euclidean ball in every period cell. -/
def ExteriorBound (α : ℝ) (F : Field) (c : Point) (r : ℝ) : Prop :=
  ∃ M : ℝ, ∀ {S : ℝ} {θ : Path} {u : Velocity}, Gsqg.Solves α F S θ u →
    ∀ t ∈ Icc 0 S, ∀ x : Point, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M

variable {α δ N T S R κ D m l n k r M β τ s ε : ℝ} {e : Bool}
  {f : Data} {p g j : E → ℝ} {F : Field}

theorem ExteriorBound.translate (h : ExteriorBound α F 0 r) (c : Point) :
    ExteriorBound α (fun x => F (-c+x)) c r := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro S θ u h t ht x hx
  have hs : Gsqg.Solves α F S (fun s z => θ s (c+z)) (fun s z => u s (c+z)) := by
    simpa only [neg_add_cancel_left] using Translation.solves h c
  have hy : ¬ InBall 0 r (x-c) := by simpa only [InBall,sub_zero] using hx
  have hxc : c+(x-c) = x := by abel
  simpa only [Gsqg.gradSize,fderiv_comp_add_left,hxc] using hB hs t ht (x-c) hy

theorem exterior_of_trial
    (ha : 0 < α) (hu : α < 1) (hn : 0 < N) (hd : 0 < δ) (hT : 0 < T)
    (hr : 0 < r) (hb : δ*R < r) (hM : 0 ≤ M) (hf : SmoothPeriodic F)
    (hF : ∀ x, ‖F x‖ ≤ M)
    (hspeed : HeatBound.operatorConstant α * M * T / N < r/8)
    (w : Window α R κ D T)
    (a : Initial α δ R κ f p g j m l n k)
    (h0 : ∃ c : ℝ, ∀ y : E, F (δ • L.symm y) / (N * δ^α) = p y + g y + j y + c)
    (hl : Gsqg.lifetime α F ≤ ENNReal.ofReal (T/N)) :
    ExteriorBound α F 0 r := by
  refine ⟨64 * (N * δ^α) * (l+k) / δ,?_⟩
  intro S θ u h t ht x hx
  have hlt := (Gsqg.LocalTheory.closed_iff ha hu hf h.positive).mp ⟨θ,u,h⟩
  have hST : S*N ≤ T :=
    ((lt_div_iff₀ hn).mp ((ENNReal.ofReal_lt_ofReal_iff (div_pos hT hn)).mp
      (hlt.trans_le hl))).le
  have h' : Gsqg.Solves α F (S*N/N) θ u := by rwa [mul_div_cancel_right₀ _ hn.ne']
  have ht' : t*N ∈ Icc 0 (S*N) :=
    ⟨mul_nonneg ht.1 hn.le,mul_le_mul_of_nonneg_right ht.2 hn.le⟩
  have w' : Window α R κ D (S*N) :=
    ⟨w.large,w.positive,w.tolerance,w.restrict ⟨(mul_pos h.positive hn).le,hST⟩,
      w.growth,w.exterior⟩
  have hdisp (z : Point) : ‖(lifted (moving_time hn h')).backward (t*N) z - z‖ < r/8 := by
    refine (small_displacement ha hu hn hF h' (t*N) ht' z).trans_lt (lt_of_le_of_lt ?_ hspeed)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hST
      (mul_nonneg (HeatBound.operatorConstant_nonneg hu) hM)) hn.le
  have hsep (i : Mode) : r/2 ≤ ‖x-lattice i‖ := by
    have hr' : r ≤ ‖L (x-lattice i)‖ :=
      le_of_not_gt fun h => hx ⟨i,by simpa only [sub_zero] using h⟩
    linarith only [hr',norm_L_upper (x-lattice i)]
  have hh := controlled_gradient ha hu hn hd hr hb w' a h0 h' (t*N) ht' hdisp x hsep
  rwa [mul_div_cancel_right₀ _ hn.ne'] at hh

theorem ExteriorBound.on_maximal {θ : Path} {u : Velocity} {c : Point}
    (h : ExteriorBound α F c r) (hm : Gsqg.Maximal α F θ u)
    (hT : Gsqg.lifetime α F = ENNReal.ofReal T) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x : Point, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  intro t ht
  obtain ⟨S,htS,hST⟩ := exists_between ht.2
  have hS := ht.1.trans_lt htS
  have hτ := hS.trans hST
  exact hB (hm.solves S hS (((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hST).trans_eq hT.symm))
    t ⟨ht.1,htS.le⟩

/-- Choose the time scale also to control the displacement of every
material point. This uses the periodic velocity estimate on the full
scalar, without any dependence on derivatives of the trial. -/
theorem Site.placed_short (a : Site e α) (ha : 0 < α) (hu : α < 1)
    (hf : SmoothPeriodic F) (hp : Symmetry e F) (hs : s < 1 + α)
    (hβ : 0 < β) (hl : β < α) (he : 0 < ε) (ht : 0 < τ) (hr : 0 < r) (I : Finset Mode) :
    ∃ b : Field, Candidate e I s β ε (r/2/2) b ∧ ExteriorBound α (F+b) 0 r ∧
      0 < Gsqg.lifetime α (F+b) ∧ Gsqg.lifetime α (F+b) < ENNReal.ofReal τ := by
  obtain ⟨B,hB⟩ := Gradient.cell_compact.exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  let M := max B 0 + ε
  have hM : 0 ≤ M := add_nonneg (le_max_right ..) he.le
  have hF (x : Point) : ‖F x‖ ≤ max B 0 := by
    obtain ⟨y,hy,i,rfl⟩ := Gsqg.Quotient.exists_cell x
    rw [hf.2 y i]
    exact (hB y hy).trans (le_max_left ..)
  have hr' := half_pos (half_pos hr)
  have htr := trials ha hu a.control.radius a.control.tolerance hf hp hs hβ hl he hr' I
    a.continuous a.parity a.bound a.support
  have h8 : 0 < r/8 := by positivity
  let V := HeatBound.operatorConstant α * M * a.T
  obtain ⟨N,hq,hN,hV⟩ := (htr.and ((eventually_gt_atTop (a.T/τ)).and
    (eventually_gt_atTop (V/(r/8))))).exists
  have hn : 0 < N := (div_pos a.time ht).trans hN
  have hN' : a.T/N < τ := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp hN)
  have hspeed : V/N < r/8 := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ h8).mp hV)
  have hδR : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r / a.R :=
    (eventually_lt_nhds (div_pos hr a.control.radius)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,⟨q⟩,hδ,hd⟩ := (hq.and (hδR.and self_mem_nhdsWithin)).exists
  have hb := (lt_div_iff₀ a.control.radius).mp hδ
  obtain ⟨x,hx⟩ := a.obstruct ha hu hf hp hn hd q
  have hreg := smooth_add hf (q.data x).smooth
  obtain ⟨_,_,hm,_⟩ := Gsqg.LocalTheory.local_theory ha hu _ hreg
  have hle := (Gsqg.Lifetime.not_closed_iff hm (div_pos a.time hn)).mp hx
  have hmax (y : Point) : ‖(F + q.b x) y‖ ≤ M :=
    (norm_add_le _ _).trans (add_le_add (hF y) ((q.data x).amplitude y).le)
  exact ⟨q.b x,q.data x,exterior_of_trial ha hu hn hd a.time hr hb hM hreg hmax hspeed
    a.control.toWindow (q.initial x) (q.equation x) hle,hm.positive,
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hN')⟩

end Gsqg.Plane.Torus
