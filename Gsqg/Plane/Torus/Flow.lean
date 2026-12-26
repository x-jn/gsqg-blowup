module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Plane.Local.CenterSplit
public import Gsqg.Plane.Core.MotionZoom
public import Gsqg.FlowJacobian
public import Gsqg.Reflection

/-!
# Canonical material frames for periodic solutions

Joint continuity of the velocity on the physical torus gives uniform
closeness on the lifted slab. We apply the bounded smooth flow theory to
the periodic lift, then recenter all trajectories at the image of zero.
The centered identity for each periodic velocity slice is the only kernel
input. Rescaling time first leaves a spatial change of variables for the
entire motion, with a single center for the three transported terms.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology NNReal

namespace Gsqg.Plane.Torus
open Local Exterior

section Motion

variable {α T δ : ℝ} {F : Field} {θ : Path} {u : Velocity}

/-- Periodicity gives boundedness of the lifted velocity and its first
derivative, with a bound that need not be uniform in the trial. -/
theorem lifted (h : Gsqg.Solves α F T θ u) : SmoothField T u := by
  obtain ⟨A,hA⟩ := Transport.compact_bound h.velocitySmooth.continuousOn h.velocityPeriodic
  obtain ⟨B,hB⟩ := Transport.compact_bound (v := fun t => fderiv ℝ (u t))
    (Transport.velocity_derivative h)
    (fun t ht => Quotient.periodic_fderiv (h.velocityPeriodic t ht))
  exact ⟨h.positive,h.velocitySmooth,max (A : ℝ) B,fun t ht x =>
    ⟨(hA t ht x).trans (le_max_left _ _),(hB t ht x).trans (le_max_right _ _)⟩⟩

theorem lifted_passive (h : Gsqg.Solves α F T θ u) : Passive T F θ u :=
  ⟨h.positive,h.initial,h.smooth,h.velocitySmooth,h.transport⟩

theorem lifted_div (h : Gsqg.Solves α F T θ u) : DivergenceFree T u :=
  fun _ ht z => FlowJacobian.trace_zero h ht z

private theorem point_zero {x : Point} (h : x = -x) : x = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  rw [Prod.fst_neg] at h₁
  rw [Prod.snd_neg] at h₂
  exact Prod.ext (by change x.1 = 0; linarith) (by change x.2 = 0; linarith)

theorem lifted_reflection (hu : α < 1) (h : Gsqg.Solves α F T θ u)
    (he : ∀ x, F (-x) = F x) :
    let w := lifted h
    Core.Flow T (w.relative 0) (w.move 0).forward (w.move 0).backward := by
  let w := lifted h
  have ho (t) (ht : t ∈ Icc 0 T) (x : Point) : u t (-x) = -u t x :=
    (Reflection.symmetry hu.le h he ht x).2
  have hz (t : ℝ) : w.center 0 t = 0 := by
    rw [SmoothField.center]
    exact point_zero (by simpa only [neg_zero] using w.forward_odd ho t 0)
  have hr (t) (ht : t ∈ Icc 0 T) (x : Point) : w.relative 0 t (-x) = -w.relative 0 t x := by
    have h0 : u t 0 = 0 := point_zero (by simpa only [neg_zero] using ho t ht 0)
    simp only [SmoothField.relative,hz,add_zero,h0,sub_zero,ho t ht]
  have H := (w.move 0).motion (w.relative_div (lifted_div h) 0)
  exact ⟨H.positive,H.smooth,H.forward,H.backward,hr,
    fun t _ => (w.move 0).forward_odd hr t,H.initial,H.left,H.right,H.preserving,H.trajectory⟩

theorem lifted_lipschitz (hd : 0 < δ) (w : SmoothField T u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x y : Point,
      ‖Core.zoom δ u t x - Core.zoom δ u t y‖ ≤ M * ‖x-y‖ := by
  obtain ⟨M,hM⟩ := w.lipschitz
  refine ⟨M, M.coe_nonneg, ?_⟩
  intro t ht x y
  simp only [Core.zoom]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
  refine (mul_le_mul_of_nonneg_left ((hM t ht).norm_sub_le _ _) (by positivity)).trans_eq ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hd.le,mul_left_comm,inv_mul_cancel_left₀ hd.ne']

variable {X : Type} [TopologicalSpace X]
  {G : X → Field} {Θ : X → Path} {U : X → Velocity}

private theorem close_lifted (ha : 0 < α) (hu : α < 1)
    (hc : Continuous fun z : X × Point => G z.1 z.2)
    (h : ∀ a, Gsqg.Solves α (G a) T (Θ a) (U a)) (a : X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 T, ∀ z, dist (U a t z) (U b t z) ≤ ε := by
  let _ : CompactSpace cell := isCompact_iff_compactSpace.mp Gradient.cell_compact
  let V : C(X × (Icc (0 : ℝ) T × cell), Point) :=
    ⟨fun p => U p.1 p.2.1 p.2.2, (FlowContinuity.velocity_continuous ha hu h hc).comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd.subtypeVal)⟩
  let W := V.curry
  have hd := (W.continuous.tendsto a).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hd] with b hb
  intro t ht z
  obtain ⟨x,hx,k,rfl⟩ := Quotient.exists_cell z
  rw [(h a).velocityPeriodic t ht,(h b).velocityPeriodic t ht,dist_comm]
  exact (ContinuousMap.dist_apply_le_dist (f := W b) (g := W a)
    (⟨t,ht⟩,⟨x,hx⟩)).trans (Metric.mem_ball.mp hb).le

theorem lifted_joint (ha : 0 < α) (hu : α < 1)
    (hc : Continuous fun z : X × Point => G z.1 z.2)
    (h : ∀ a, Gsqg.Solves α (G a) T (Θ a) (U a)) :
    Core.Joint T (fun a => ((lifted (h a)).move 0).forward) ∧
    Core.Joint T (fun a => ((lifted (h a)).move 0).backward) := by
  let w := fun a => lifted (h a)
  have hp := SmoothField.continuous_pair w (close_lifted ha hu hc h)
  let Y := X × Icc (0 : ℝ) T × Point
  have ht : Continuous (fun p : Y => p.2.1) := continuous_snd.fst
  have hx : Continuous (fun p : Y => p.2.2) := continuous_snd.snd
  have hz : Continuous (fun p : Y => (w p.1).center 0 p.2.1) :=
    hp.fst.comp (continuous_fst.prodMk (ht.prodMk continuous_const))
  unfold Core.Joint
  simp only [SmoothField.move_forward,SmoothField.move_backward,add_zero,sub_zero]
  exact ⟨hp.fst.sub hz, hp.snd.comp (continuous_fst.prodMk (ht.prodMk (hx.add hz)))⟩

/-- Identification of the centered integral on the whole plane with a
velocity increment on the original torus. -/
abbrev IncIdentity (α : ℝ) : Prop :=
  ∀ {f : Field} {u : Point → Point}, SmoothPeriodic f → ContDiff ℝ ∞ u →
    Periodic u → VelocityLaw α f u → ∀ c : Point,
      inc α (fun y : E => f (c + L.symm y)) = fun x => u (c+x) - u c

variable {R ε N m l n k t : ℝ}
  {p g j : E → ℝ} {f : Data}

private theorem cont_of_component (a : Component δ R m l g) : Continuous g := by
  have hl : LipschitzWith ⟨l,a.lpos.le⟩ g := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact a.lip x y
  exact hl.continuous

private theorem split_inc (ha : 0 < α) (hu : α < 1)
    (a : Initial α δ R ε f p g j m l n k) {Ψ : Velocity}
    (hb : Continuous (Ψ t)) (c : ℝ) :
    inc α (fun y => carry p Ψ t y + carry g Ψ t y + carry j Ψ t y + c) =
      increment α p Ψ t + (increment α g Ψ t + increment α j Ψ t) := by
  have hm {q : E → ℝ} (hq : Continuous q) : Measurable (carry q Ψ t) :=
    (hq.comp (L.continuous.comp (hb.comp L.symm.continuous))).measurable
  have hp := hm a.continuous
  have hg := hm (cont_of_component a.first)
  have hj := hm (cont_of_component a.second)
  have ap (y) : ‖carry p Ψ t y‖ ≤ 2 := a.bound _
  have ag (y) : ‖carry g Ψ t y‖ ≤ m := a.first.bound _
  have aj (y) : ‖carry j Ψ t y‖ ≤ n := a.second.bound _
  have hpg (y) : ‖(carry p Ψ t + carry g Ψ t) y‖ ≤ 2+m :=
    (norm_add_le _ _).trans (add_le_add (ap y) (ag y))
  have hpgj (y) : ‖(carry p Ψ t + carry g Ψ t + carry j Ψ t) y‖ ≤ 2+m+n :=
    (norm_add_le _ _).trans (add_le_add (hpg y) (aj y))
  change inc α (fun y => (carry p Ψ t + carry g Ψ t + carry j Ψ t) y + c) =
    inc α (carry p Ψ t) + (inc α (carry g Ψ t) + inc α (carry j Ψ t))
  rw [inc_const_add ha hu ((hp.add hg).add hj) hpgj c,
    inc_add ha hu (hp.add hg) hj hpg aj, inc_add ha hu hp hg ap ag, add_assoc]

private theorem split_moving_velocity (ha : 0 < α) (hu : α < 1)
    (hd : 0 < δ) (hinc : IncIdentity α)
    (a : Initial α δ R ε f p g j m l n k)
    (h0 : ∃ c : ℝ, ∀ y : E, δ^(-α) * F (δ • L.symm y) = p y + g y + j y + c)
    (h : Gsqg.Solves α F T θ u) (ht : t ∈ Icc 0 T) :
    let w := lifted h
    let Ψ := Core.zoom δ (w.move 0).backward
    Core.zoom δ (w.relative 0) t =
      increment α p Ψ t + (increment α g Ψ t + increment α j Ψ t) := by
  let w := lifted h
  let Ψ := Core.zoom δ (w.move 0).backward
  let q := fun y : E => θ t (w.center 0 t + L.symm y)
  have hi : w.relative 0 t = inc α q := by
    have he := hinc (Lifetime.slice h ht) (Transport.velocity_slice h ht)
      (h.velocityPeriodic t ht) (h.law t ht) (w.center 0 t)
    funext x
    exact (congrArg (fun z => u t z - u t (w.center 0 t)) (add_comm x _)).trans
      (congrFun he x).symm
  have hv : Core.zoom δ (w.relative 0) t = inc α (fun y => δ^(-α) * q (δ • y)) := by
    funext x
    rw [Core.zoom,hi,Core.inc_scaled α hd]
  have hp (y : E) :
      q (δ • y) = F (δ • L.symm (L (Ψ t (L.symm y)))) := by
    have he := congrFun (w.move_pullback (lifted_passive h) 0 ht) (δ • L.symm y)
    change θ t (w.center 0 t + L.symm (δ • y)) = _
    rw [map_smul,add_comm,L.symm_apply_apply]
    simp only [Ψ,Core.zoom,smul_inv_smul₀ hd.ne']
    simpa only [Function.comp_apply,add_zero] using he
  obtain ⟨c,hc⟩ := h0
  have hdensity : (fun y => δ^(-α) * q (δ • y)) =
      fun y => carry p Ψ t y + carry g Ψ t y + carry j Ψ t y + c := by
    funext y
    exact (congrArg (δ^(-α) * ·) (hp y)).trans (hc (L (Ψ t (L.symm y))))
  have hb : Continuous (Ψ t) := by
    have hΨ := ((w.move 0).backward_smooth.continuousOn.comp_continuous
      ((continuous_const : Continuous (fun _ : Point => t)).prodMk continuous_id)
      (fun _ => ⟨ht,trivial⟩))
    exact (hΨ.comp (continuous_id.const_smul δ)).const_smul δ⁻¹
  exact (hv.trans (congrArg (inc α) hdensity)).trans (split_inc ha hu a hb c)

/-- Rescaling by the physical speed changes the time interval without
requiring an extension beyond either endpoint. -/
theorem moving_time (hN : 0 < N) (h : Gsqg.Solves α F (T/N) θ u) :
    Gsqg.Solves α (N⁻¹ • F) T (fun t => N⁻¹ • θ (N⁻¹ * t)) (fun t => N⁻¹ • u (N⁻¹ * t)) := by
  simpa only [div_inv_eq_mul,div_mul_cancel₀ _ hN.ne'] using Rescale.solves (inv_pos.mpr hN) h

theorem moving_evolution (ha : 0 < α) (hu : α < 1) (hd : 0 < δ) (hinc : IncIdentity α)
    (a : Initial α δ R ε f p g j m l n k)
    (h0 : ∃ c : ℝ, ∀ y : E, δ^(-α) * F (δ • L.symm y) = p y + g y + j y + c)
    (h : Gsqg.Solves α F T θ u) :
    let w := lifted h
    Evolution α δ T p g j (Core.zoom δ (w.relative 0))
      (Core.zoom δ (w.move 0).forward) (Core.zoom δ (w.move 0).backward) := by
  let w := lifted h
  have hv := w.relative_div (lifted_div h) 0
  have hm := ((w.move 0).motion hv).zoom hd
  refine ⟨hm,?_,fun _ ht => hm.backward_preserving ht,?_,?_,lifted_lipschitz hd (w.move 0),
    fun _ ht => split_moving_velocity ha hu hd hinc a h0 h ht⟩
  · intro t _
    simp only [Core.zoom,smul_zero,SmoothField.move_forward_zero]
  · intro t ht x
    rw [Core.fderiv_zoom hd]
    exact hv t ht _
  · intro t ht z i
    simp only [Core.zoom,SmoothField.relative,period,smul_add,smul_inv_smul₀ hd.ne']
    rw [add_right_comm _ (lattice i),h.velocityPeriodic t ht]

end Motion

variable {α T R ε N δ : ℝ}

/-- The trial family gives a single family of transported components
on the normalized slab. Joint continuity needs only continuity of the
physical initial values. Parity is optional and the same flow works in
both cases. -/
theorem moving_family {X : Type} [TopologicalSpace X] {F : X → Field} {f : X → Data}
    {p g j : X → E → ℝ} {θ : X → Path} {u : X → Velocity} {e : Bool}
    (ha : 0 < α) (hu : α < 1) (hN : 0 < N) (hd : 0 < δ) (hinc : IncIdentity α)
    (hc : Continuous fun z : X × Point => F z.1 z.2)
    (he : ∀ x, Symmetry e (F x))
    (hi : ∀ x, ∃ m l n k, Initial α δ R ε (f x) (p x) (g x) (j x) m l n k)
    (h0 : ∀ x, ∃ c : ℝ, ∀ y : E, F x (δ • L.symm y) / (N * δ^α) = p x y + g x y + j x y + c)
    (h : ∀ x, Gsqg.Solves α (F x) (T/N) (θ x) (u x)) :
    ∃ v Φ Ψ : X → Velocity, Core.Joint T Φ ∧ Core.Joint T Ψ ∧
      (∀ x, Evolution α δ T (p x) (g x) (j x) (v x) (Φ x) (Ψ x)) ∧
      (e = true → ∀ x, Core.Flow T (v x) (Φ x) (Ψ x)) := by
  let k := fun x => moving_time hN (h x)
  let w := fun x => lifted (k x)
  have hc' : Continuous fun z : X × Point => (N⁻¹ • F z.1) z.2 := hc.const_smul N⁻¹
  obtain ⟨hΦ,hΨ⟩ := lifted_joint ha hu hc' k
  refine ⟨fun x => Core.zoom δ ((w x).relative 0),
    fun x => Core.zoom δ ((w x).move 0).forward,
    fun x => Core.zoom δ ((w x).move 0).backward, hΦ.zoom δ, hΨ.zoom δ, ?_, ?_⟩
  · intro x
    obtain ⟨_,_,_,_,a⟩ := hi x
    refine moving_evolution ha hu hd hinc a ?_ (k x)
    obtain ⟨c,hc⟩ := h0 x
    refine ⟨c,fun y => ?_⟩
    rw [← hc y,Pi.smul_apply,smul_eq_mul,Real.rpow_neg hd.le,div_eq_mul_inv,mul_inv]
    ring
  · intro htrue x
    refine (lifted_reflection hu (k x) ?_).zoom hd
    intro z
    simp only [Pi.smul_apply,he x htrue z]

end Gsqg.Plane.Torus
