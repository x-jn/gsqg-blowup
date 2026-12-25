module

public import Gsqg.EarlyCoordinates

@[expose] public section

/-!
# Closed-slab chain rule for the early scalar

For the uniqueness class in Lemma 5.10, only a bounded continuous
gradient is available. The remainder estimate uses local continuity of
the gradient near a point on a trajectory. There is no assumption of a
uniform modulus on the plane or of a second derivative.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.EarlyChain
open EarlyKernel EarlyTensor EarlyCoordinates ScaledKernel Transport
open EarlyTransport (field field_at read_at Equation)

variable {S K M : ℝ} {X : ℝ → Point} {w : Domain S → ℝ}

theorem shift (hw : BddJet 1 K w) (t : Time S) {v : Point}
    (hX : HasDerivWithinAt X v (Icc 0 S) t) :
    HasDerivWithinAt (fun s => EarlyTransport.read w s (X s) - EarlyTransport.read w s (X t))
      (Dx w (t,X t) v) (Icc 0 S) t := by
  let L := 𝓝[Icc 0 S \ {t.val}] t.val
  let A := Dx w (t,X t)
  let g := fun s => EarlyTransport.read w s (X s) - EarlyTransport.read w s (X t)
  have hx : Tendsto (slope X t.val) L (𝓝 v) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hX
  have hl : L ≤ 𝓝[Icc 0 S] t.val := nhdsWithin_mono _ sdiff_subset
  have ht : Tendsto (fun s => A (slope X t s)) L (𝓝 (A v)) :=
    (A.continuous.tendsto _).comp hx
  have he : Tendsto (fun s => slope g t s - A (slope X t s)) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let B := ‖v‖ + 1
    have hB : 0 < B := by unfold B; positivity
    have hsmall := div_pos hε hB
    obtain ⟨δ,hδ,hm⟩ := Metric.continuousAt_iff.mp
      (hw.deriv.cont.continuousAt (x := (t,X t))) (ε/B) hsmall
    have h₁ : ∀ᶠ s in L, ‖slope X t s‖ < B :=
      hx.norm.eventually (gt_mem_nhds (by unfold B; linarith : ‖v‖ < B))
    have h₂ : ∀ᶠ s in L, dist s t.val < δ :=
      (show L ≤ 𝓝 t.val from hl.trans nhdsWithin_le_nhds) (Metric.ball_mem_nhds _ hδ)
    have h₃ : ∀ᶠ s in L, dist (X s) (X t) < δ :=
      (hX.continuousWithinAt.mono_left hl) (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hl self_mem_nhdsWithin,h₁,h₂,h₃] with s hs hs₁ hs₂ hs₃
    let r : Time S := ⟨s,hs⟩
    have hr : ‖w (r,X s) - w (r,X t) - A (X s-X t)‖ ≤ ε/B * ‖X s-X t‖ := by
      apply (convex_ball (X t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (hw.has r z).hasFDerivWithinAt)
      · intro z hz
        have hd : dist (r,z) (t,X t) < δ := max_lt hs₂ hz
        exact (dist_eq_norm _ _).symm.le.trans (hm hd).le
      · exact Metric.mem_ball_self hδ
      · exact hs₃
    have hg : g s - g t = w (r,X s) - w (r,X t) := by
      unfold g
      change (EarlyTransport.read w r (X s) - EarlyTransport.read w r (X t)) -
        (EarlyTransport.read w t (X t) - EarlyTransport.read w t (X t)) = _
      rw [read_at w r,read_at w r,sub_self,sub_zero]
    have hlast := mul_lt_mul_of_pos_left hs₁ hsmall
    rw [div_mul_cancel₀ _ hB.ne'] at hlast
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ hlast
    rw [slope_def_module,slope_def_module,map_smul,← smul_sub,hg,norm_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (by ring)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [sub_add_cancel,zero_add] using he.add ht

theorem derivative (hw : BddJet 1 K w) (t : Time S) {v : Point} {a : ℝ}
    (ht : HasDerivWithinAt (fun s => EarlyTransport.read w s (X t)) a (Icc 0 S) t)
    (hX : HasDerivWithinAt X v (Icc 0 S) t) :
    HasDerivWithinAt (fun s => EarlyTransport.read w s (X s))
      (Dx w (t,X t) v + a) (Icc 0 S) t := by
  simpa only [Pi.add_def,sub_add_cancel] using (shift hw t hX).add ht

theorem trace (w : Domain S → ℝ) (u : Domain S → Point)
    (hw : BddJet 1 K w)
    (he : ∀ t : Time S, ∀ x, HasDerivWithinAt (fun r => EarlyTransport.read w r x)
      (-(Dx w (t,x) (u (t,x)))) (Icc 0 S) t)
    {X : ℝ → Point} (hX : Trajectory S (EarlyTransport.read u) X) (t : Time S) :
    EarlyTransport.read w t (X t) = EarlyTransport.read w S (X S) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => EarlyTransport.read w r (X r)) 0 (Icc 0 S) s := by
    let r : Time S := ⟨s,hs⟩
    have h := hX r r.property
    rw [read_at _ r] at h
    simpa only [add_neg_cancel] using derivative hw r (he r (X r)) h
  have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (by simp) (right_mem_Icc.mpr (t.property.1.trans t.property.2)) t.property
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h

variable {a c χ r ν : ℝ → ℝ} {g : Point → Point} {V : Domain S → Point}

def pull (a c : ℝ → ℝ) (w : Domain S → ℝ) (p : Domain S) : ℝ :=
  w (p.1,P a c p.1 p.2)

def liftScalar (a c : ℝ → ℝ) (W : Domain S → ℝ) (p : Domain S) : ℝ :=
  W (p.1,reverseFrame (a p.1) (c p.1) p.2)

def liftField (a c : ℝ → ℝ) (V : Domain S → Point) (p : Domain S) : Point :=
  P a c p.1 (V (p.1,reverseFrame (a p.1) (c p.1) p.2))

theorem pull_lift (hp : ∀ t : Time S, 0 < a t) (W : Domain S → ℝ) :
    pull a c (liftScalar a c W) = W := by
  funext p
  simp only [pull,liftScalar,P,reverse_frame (hp p.1)]

theorem lift_pull (hp : ∀ t : Time S, 0 < a t) (w : Domain S → ℝ) :
    liftScalar a c (pull a c w) = w := by
  funext p
  simp only [pull,liftScalar,P,frame_reverse (hp p.1)]

theorem lift_bdd {n : ℕ} (ha : ContinuousOn a (Icc 0 S))
    (hp : ∀ t : Time S, 0 < a t) (hc : ContinuousOn c (Icc 0 S))
    (hw : BddJet n K w) : ∃ B : ℝ, BddJet n B (liftScalar a c w) := by
  have hne : ∀ t : Time S, a t ≠ 0 := fun t => (hp t).ne'
  have ha' : Continuous (fun t : Time S => a t) := continuousOn_iff_continuous_domRestrict.mp ha
  have hc' : Continuous (fun t : Time S => c t) := continuousOn_iff_continuous_domRestrict.mp hc
  have hQ : Continuous (fun t : Time S => reverseFrame (a t) (c t)) :=
    frame_continuous (ha'.inv₀ hne) (hc'.neg.div ha' hne)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  exact ⟨_,pre hQ (le_max_left 1 B)
    (fun t => (hB t (mem_univ _)).trans (le_max_right _ _)) hw⟩

theorem read_pull (s : ℝ) (x : Point) :
    EarlyTransport.read (pull a c w) s x = EarlyTransport.read w s (P a c s x) := by
  by_cases hs : s ∈ Icc 0 S <;> simp [EarlyTransport.read,pull,hs]

theorem dx_pull (hw : BddJet 1 K w) (t : Time S) (x u : Point) :
    Dx (pull a c w) (t,x) u = Dx w (t,P a c t x) (P a c t u) :=
  DFunLike.congr_fun
    ((hw.has t (P a c t x)).comp (f := P a c t) x (P a c t).hasFDerivAt).fderiv u

theorem lift_velocity (hp : ∀ t : Time S, 0 < a t)
    (t : Time S) (x : Point) :
    Kernel.convolve (kernel g a c ν t) (fun y => w (t,y)) (P a c t x) +
      liftField a c V (t,P a c t x) =
    P a c t (ν t • Kernel.convolve g (fun y => pull a c w (t,y)) x + V (t,x)) := by
  simp only [P, kernel, liftField, pull, pushed_convolve (hp t), reverse_frame (hp t),
    map_add,map_smul]

/-- Physical equation with a scalar field as input. This is the larger
uniqueness class, with no jet or second derivative required. -/
def Original (g : Point → Point) (ν χ r : ℝ → ℝ) (V : Domain S → Point)
    (W : Domain S → ℝ) : Prop :=
  ∀ t : Time S, ∀ x, HasDerivWithinAt (fun s => EarlyTransport.read W s x)
    (-(Dx W (t,x)
      (ν t • Kernel.convolve g (fun y => W (t,y)) x + V (t,x) + drift χ r t x))) (Icc 0 S) t

theorem physical_iff {v : Domain S → Jet ℝ} {ext : Domain S → Jet Point} :
    Physical g ν χ r ext v ↔ Original g ν χ r (fun p => (ext p).1) (fun p => (v p).1) := by
  unfold Physical Original
  simp_rw [field_at v,field_at ext]
  rfl

/-- Change of variables for the full bounded C¹ uniqueness class. -/
theorem equation_iff (hw : BddJet 1 K w) (hp : ∀ t : Time S, 0 < a t)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t) :
    (∀ t : Time S, ∀ x, HasDerivWithinAt (fun s => EarlyTransport.read w s x)
      (-(Dx w (t,x) (conv scalar (kernel g a c ν) w (t,x) + liftField a c V (t,x))))
      (Icc 0 S) t) ↔ Original g ν χ r V (pull a c w) := by
  have at_x (t : Time S) (x : Point) :
      HasDerivWithinAt (fun s => EarlyTransport.read w s (P a c t x))
        (-(Dx w (t,P a c t x)
          (Kernel.convolve (kernel g a c ν t) (fun y => w (t,y)) (P a c t x) +
            liftField a c V (t,P a c t x)))) (Icc 0 S) t ↔
      HasDerivWithinAt (fun s => EarlyTransport.read (pull a c w) s x)
        (-(Dx (pull a c w) (t,x)
          (ν t • Kernel.convolve g (fun y => pull a c w (t,y)) x + V (t,x) +
            drift χ r t x))) (Icc 0 S) t := by
    rw [lift_velocity hp,dx_pull hw]
    simp_rw [read_pull]
    have hs := shift hw t (frame_deriv ha hc t x)
    constructor
    · intro h
      have h₁ := hs.add h
      simp only [Pi.add_def,sub_add_cancel] at h₁
      convert h₁ using 1
      simp only [map_add,map_neg]
      abel
    · intro h
      have h₁ := h.sub hs
      simp only [Pi.sub_def,sub_sub_cancel] at h₁
      convert h₁ using 1
      simp only [map_add,map_neg]
      abel
  constructor
  · exact fun h t x => (at_x t x).mp (h t _)
  · intro h t y
    have hy := (at_x t (reverseFrame (a t) (c t) y)).mpr (h t _)
    rw [P,frame_reverse (hp t)] at hy
    exact hy


end Gsqg.EarlyChain
