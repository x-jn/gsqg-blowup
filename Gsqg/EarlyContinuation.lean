module

public import Gsqg.EarlyExistence

@[expose] public section

/-!
# Continuation on the entire early interval

For Lemma 5.10 only a uniform bound on the C² norm of the terminal
slice of each new local problem is needed. At a join the two spatial
functions agree exactly, so all their spatial derivatives agree. The
time derivatives are recovered from the same physical equation on
the two closed intervals, including the common endpoint.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.EarlyContinuation

open EarlyHigher EarlyKernel EarlyTensor EarlyTransport EarlyCoordinates EarlyChain

variable {T S K L : ℝ} {n : ℕ}

section Glue
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Domain T → E}

theorem reparam {F : Time S → Time T} (hf : Continuous F) (h : BddJet n K u) :
    BddJet n K (fun p : Domain S => u (F p.1,p.2)) := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    exact ⟨h.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd),
      fun _ => h.bound _,by simp⟩
  | succ n ih =>
    exact BoundJet.succ (h.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd))
      (fun _ => h.bound _) (fun t x => h.has (F t) x) (ih h.deriv)

def glue (a : Time T) (u v : Domain T → E) (p : Domain T) : E :=
  if p.1.val ≤ a.val then u p else v p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_left {a t : Time T} (ht : t.val ≤ a.val) (x : Point) :
    glue a u v (t,x) = u (t,x) := ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_right {a t : Time T} (he : ∀ x, u (a,x) = v (a,x)) (ht : a.val ≤ t.val)
    (x : Point) : glue a u v (t,x) = v (t,x) := by
  rcases ht.eq_or_lt with hh | hh
  · obtain rfl := Subtype.ext hh
    exact (glue_left le_rfl x).trans (he x)
  · exact ite_eq_right (not_le.mpr hh)

omit [NormedSpace ℝ E] in
theorem glue_cont {a : Time T} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x, u (a,x) = v (a,x)) : Continuous (glue a u v) := by
  refine hu.if_le hv (continuous_subtypeVal.comp continuous_fst) continuous_const ?_
  rintro ⟨t,x⟩ ht
  have : t = a := Subtype.ext ht
  subst t
  exact he x

theorem glue_bdd {a : Time T} (hu : BddJet n K u) (hv : BddJet n L v)
    (he : ∀ x, u (a,x) = v (a,x)) : BddJet n (max K L) (glue a u v) := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    refine ⟨glue_cont hu.cont hv.cont he,fun p => ?_,by simp⟩
    unfold glue
    split
    · exact (hu.bound p).trans (le_max_left _ _)
    · exact (hv.bound p).trans (le_max_right _ _)
  | succ n ih =>
    have hh : ∀ x, Dx u (a,x) = Dx v (a,x) := by
      intro x
      unfold Dx
      rw [show (fun y => u (a,y)) = (fun y => v (a,y)) from funext he]
    refine BoundJet.succ (D := glue a (Dx u) (Dx v)) (glue_cont hu.cont hv.cont he) ?_ ?_
      (ih hu.deriv hv.deriv hh)
    · intro p
      unfold glue
      split
      · exact (hu.bound p).trans (le_max_left _ _)
      · exact (hv.bound p).trans (le_max_right _ _)
    · intro t x
      by_cases h : t.val ≤ a.val
      · simpa only [glue,ite_eq_left h] using! hu.has t x
      · simpa only [glue,ite_eq_right h] using! hv.has t x

end Glue

section Equation
abbrev RHS (T : ℝ) := Time T → (Point → ℝ) → Point → ℝ

/-- Time evolution on a subinterval. A full-domain representative is used
so the spatial hypotheses can be expressed with the same jet norm. -/
def On (R : RHS T) (l r : ℝ) (u : Domain T → ℝ) : Prop :=
  ∀ t : Time T, t.val ∈ Icc l r → ∀ x, HasDerivWithinAt (fun s => read u s x)
    (R t (fun y => u (t,y)) x) (Icc l r) t

variable {R : RHS T} {l a r : ℝ} {u v : Domain T → ℝ}

theorem On.congr (h : On R l r u) (hl : 0 ≤ l) (hr : r ≤ T)
    (he : ∀ t : Time T, t.val ∈ Icc l r → ∀ x, v (t,x) = u (t,x)) : On R l r v := by
  intro t ht x
  rw [show (fun y => v (t,y)) = (fun y => u (t,y)) from funext (he t ht)]
  refine (h t ht x).congr_of_mem ?_ ht
  intro s hs
  let q : Time T := ⟨s,hl.trans hs.1,hs.2.trans hr⟩
  rw [read_at _ q,read_at _ q]
  exact he q hs x

theorem On.union (h : On R l a u) (g : On R a r u) (ha : l ≤ a) (hb : a ≤ r) :
    On R l r u := by
  intro t ht x
  rcases lt_trichotomy t.val a with hl | he | hr
  · apply (h t ⟨ht.1,hl.le⟩ x).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with y hy hy'
    exact ⟨hy.1,le_of_lt hy'⟩
  · have hh := (h t ⟨ht.1,he.le⟩ x).union (g t ⟨he.ge,ht.2⟩ x)
    rwa [Icc_union_Icc_eq_Icc ha hb] at hh
  · apply (g t ⟨hr.le,ht.2⟩ x).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with y hy hy'
    exact ⟨le_of_lt hy',hy.2⟩

theorem on_point (R : RHS T) (a : ℝ) (u : Domain T → ℝ) : On R a a u := by
  intro t ht x
  have he := le_antisymm ht.2 ht.1
  simp [hasDerivWithinAt_iff_tendsto_slope,he]

end Equation

section Translation
variable {R : RHS T} {b a : Time T}

/-- Embed an interval of local length a-b starting at time b. -/
def embed (b a : Time T) (t : Time (a.val-b.val)) : Time T :=
  ⟨b.val+t,add_nonneg b.property.1 t.property.1,
    by linarith only [t.property.2,a.property.2]⟩

def Shifted (R : RHS T) (b a : Time T) (u : Domain (a.val-b.val) → ℝ) : Prop :=
  ∀ t : Time (a.val-b.val), ∀ x, HasDerivWithinAt (fun s => read u s x)
    (R (embed b a t) (fun y => u (t,y)) x) (Icc 0 (a.val-b.val)) t

def clip (h : b.val ≤ a.val) (t : Time T) : Time (a.val-b.val) :=
  projIcc 0 (a.val-b.val) (sub_nonneg.mpr h) (t.val-b.val)

theorem clip_cont (h : b.val ≤ a.val) : Continuous (clip h) :=
  continuous_projIcc.comp (continuous_subtypeVal.sub continuous_const)

theorem clip_val (h : b.val ≤ a.val) {t : Time T} (ht : t.val ∈ Icc b.val a.val) :
    (clip h t).val = t.val-b.val := by
  unfold clip
  rw [projIcc_of_mem _ ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 b.val⟩]

theorem clip_end (h : b.val ≤ a.val) :
    clip h a = ⟨a.val-b.val,right_mem_Icc.mpr (sub_nonneg.mpr h)⟩ :=
  Subtype.ext (clip_val h (right_mem_Icc.mpr h))

theorem Shifted.on_interval {u : Domain (a.val-b.val) → ℝ}
    (hu : Shifted R b a u) (h : b.val ≤ a.val) :
    On R b.val a.val (fun p => u (clip h p.1,p.2)) := by
  intro t ht x
  have hd : HasDerivWithinAt (fun s => s-b.val) 1 (Icc b.val a.val) t :=
    (hasDerivWithinAt_id t.val (Icc _ _)).sub_const _
  have hm : MapsTo (fun s => s-b.val) (Icc b.val a.val) (Icc 0 (a.val-b.val)) :=
    fun s hs => ⟨sub_nonneg.mpr hs.1,sub_le_sub_right hs.2 b.val⟩
  have he : embed b a (clip h t) = t := by
    apply Subtype.ext
    change b.val + (clip h t).val = t.val
    rw [clip_val h ht,add_sub_cancel]
  have hh := (hu (clip h t) x).comp_of_eq t.val hd hm (clip_val h ht)
  rw [mul_one,he] at hh
  refine hh.congr_of_mem ?_ ht
  intro s hs
  let q : Time T := ⟨s,b.property.1.trans hs.1,hs.2.trans a.property.2⟩
  change read _ q x = read u (q.val-b.val) x
  rw [read_at _ q,← clip_val h (t := q) hs,read_at _ (clip h q)]

end Translation

section Iteration

/-- A bounded solution descending to the time a. Values for t < a
are an auxiliary bounded extension, with no equation imposed there. -/
structure Tail (n : ℕ) (R : RHS T) (f : Point → ℝ) (a : Time T) (w : Domain T → ℝ) : Prop where
  bounded : ∃ D : ℝ, BddJet n D w
  terminal : ∀ x, w (⟨T,right_mem_Icc.mpr (a.property.1.trans a.property.2)⟩,x) = f x
  equation : On R a.val T w

variable {R : RHS T} {f : Point → ℝ} {a b : Time T} {w : Domain T → ℝ}

theorem Tail.prepend (hw : Tail n R f a w) (h : b.val ≤ a.val)
    {u : Domain (a.val-b.val) → ℝ} (hu : BddJet n L u)
    (ht : ∀ x, u (⟨a.val-b.val,right_mem_Icc.mpr (sub_nonneg.mpr h)⟩,x) = w (a,x))
    (he : Shifted R b a u) : ∃ v, Tail n R f b v := by
  let q : Domain T → ℝ := fun p => u (clip h p.1,p.2)
  have hq : ∀ x, q (a,x) = w (a,x) := by
    intro x
    unfold q
    rw [clip_end h,ht]
  obtain ⟨D,hd⟩ := hw.bounded
  refine ⟨glue a q w, ⟨max L D,glue_bdd (reparam (clip_cont h) hu) hd hq⟩,
    fun x => (glue_right hq a.property.2 x).trans (hw.terminal x),?_⟩
  have h₁ : On R b.val a.val (glue a q w) :=
    (he.on_interval h).congr b.property.1 a.property.2 (fun t ht x => glue_left ht.2 x)
  have h₂ : On R a.val T (glue a q w) :=
    hw.equation.congr a.property.1 le_rfl (fun t ht x => glue_right hq ht.1 x)
  exact h₁.union h₂ h a.property.2

/-- Finite backward continuation, including a possibly shorter interval
adjacent to zero. No limiting argument at an open endpoint is needed. -/
theorem iterate {δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hf : BddJet n L (fun p : Domain T => f p.2))
    (step : ∀ a b : Time T, b.val ≤ a.val → a.val-b.val ≤ δ →
      ∀ w, Tail n R f a w → ∃ v, Tail n R f b v) :
    ∃ v, Tail n R f ⟨0,left_mem_Icc.mpr hT⟩ v := by
  have hi (m : ℕ) : ∃ (a : Time T), ∃ w, Tail n R f a w ∧
      (a.val = 0 ∨ a.val ≤ T-m*δ) := by
    induction m with
    | zero =>
      exact ⟨⟨T,right_mem_Icc.mpr hT⟩,fun p => f p.2,
        ⟨⟨L,hf⟩,fun x => rfl,on_point R T _⟩,Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨a,w,hw,ha⟩ := ih
      rcases ha with hz | hs
      · exact ⟨a,w,hw,Or.inl hz⟩
      have hba : max 0 (a.val-δ) ≤ a.val := max_le a.property.1 (sub_le_self _ hδ.le)
      let b : Time T := ⟨max 0 (a.val-δ), le_max_left _ _, hba.trans a.property.2⟩
      have hd : a.val-b.val ≤ δ := sub_le_comm.mpr (le_max_right _ _)
      obtain ⟨v,hv⟩ := step a b hba hd w hw
      refine ⟨b,v,hv,?_⟩
      by_cases hl : a.val - δ ≤ 0
      · exact Or.inl (max_eq_left hl)
      · right
        change max 0 (a.val-δ) ≤ _
        rw [max_eq_right (le_of_not_ge hl), Nat.cast_succ]
        linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  obtain ⟨a,w,hw,ha⟩ := hi m
  have hz : a.val = 0 := ha.resolve_right (by
    have hlt := (div_lt_iff₀ hδ).mp hm
    linarith [a.property.1])
  have he : a = ⟨0,left_mem_Icc.mpr hT⟩ := Subtype.ext hz
  subst a
  exact ⟨w,hw⟩

end Iteration

section Physical
open EarlyExistence

variable {g : Point → Point} {lam c ν χ r : ℝ → ℝ} {V : Domain T → Point}
    {M A D : ℝ} {f : Point → ℝ}

/-- The original, unbounded-drift equation used in the early phase. -/
def rhs (g : Point → Point) (ν χ r : ℝ → ℝ) (V : Domain T → Point) : RHS T :=
  fun t F x => -(fderiv ℝ F x
    (ν t • Kernel.convolve g F x + V (t,x) + drift χ r t x))

/-- Only the C² bound at the leftmost already constructed time enters
the size of the next time step. -/
def RestartBound (n : ℕ) (K : ℝ) (R : RHS T) (f : Point → ℝ) : Prop :=
  ∀ (t : Time T) (w : Domain T → ℝ), Tail n R f t w →
    BddJet 2 K (fun p : Domain T => w (t,p.2))

theorem continue_physical (hT : 0 ≤ T) (h : Ready T K M g lam c ν V)
    (hp : ∀ t : Time T, 0 < lam t)
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hc : ∀ t : Time T, HasDerivWithinAt c (-(lam t*r t)) (Icc 0 T) t)
    (hx : BddJet n A V) (hf : BddJet n D (fun p : Domain T => f p.2))
    (hb : RestartBound n K (rhs g ν χ r V) f) :
    ∃ w : Domain T → ℝ, (∃ C, BddJet n C w) ∧
      (∀ x, w (⟨T,right_mem_Icc.mpr hT⟩,x) = f x) ∧ Original g ν χ r V w := by
  have step (a b : Time T) (hba : b.val ≤ a.val) (hd : a.val-b.val ≤ localTime M)
      (w : Domain T → ℝ) (hw : Tail n (rhs g ν χ r V) f a w) :
      ∃ v, Tail n (rhs g ν χ r V) f b v := by
    have J : Slab T b.val (a.val-b.val) :=
      ⟨b.property.1,sub_nonneg.mpr hba,by linarith [a.property.2]⟩
    have h₂ := J.bound (hb a w hw)
    obtain ⟨C,hC⟩ := hw.bounded
    have hh := reparam (S := a.val-b.val) (F := fun _ => a) continuous_const hC
    obtain ⟨u,⟨B,hu⟩,ht,he⟩ := h.exists_physical J hd hp ha hc hx
      (f := fun x => w (a,x)) h₂ hh
    exact hw.prepend hba hu ht he
  obtain ⟨w,hw⟩ := iterate hT (localTime_pos h.size) hf step
  exact ⟨w,hw.bounded,hw.terminal,fun t x => hw.equation t t.property x⟩

variable {α d : ℝ} {ρ : ℝ → ℝ}

/-- Continuation with the actual cutoff gSQG kernel. The assumed estimate
is exactly the restart bound needed from the a priori argument. -/
theorem continue_gsqg (hT : 0 ≤ T) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hx : BddJet (n+2) A V) (hf : BddJet (n+2) D (fun p : Domain T => f p.2))
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hp : ∀ t : Time T, 0 < lam t)
    (hr : ContinuousOn r (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0)
    (hb : RestartBound (n+2) K (rhs
      (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V) f) :
    ∃ w : Domain T → ℝ, (∃ C, BddJet (n+2) C w) ∧
      (∀ x, w (⟨T,right_mem_Icc.mpr hT⟩,x) = f x) ∧
      Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V w ∧
      ∀ {z : Domain T → ℝ} {B : ℝ}, BddJet 1 B z →
        (∀ x, z (⟨T,right_mem_Icc.mpr hT⟩,x) = f x) →
        Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V z → z = w := by
  have hlam : ContinuousOn lam (Icc 0 T) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  have h₂ := EarlySmooth.restrict_order (by omega : 2 ≤ n+2) hx
  obtain ⟨M,h⟩ := gsqg_ready hK hA h₂ hlam hp hr hν hα h1 hd c₀ hρ hs
  have hc := shear_deriv hlam hr
  obtain ⟨w,⟨C,hw⟩,ht,he⟩ := continue_physical hT h hp ha hc hx hf hb
  refine ⟨w,⟨C,hw⟩,ht,he,?_⟩
  intro z B hz ht' he'
  exact EarlyExistence.unique hT hp ha hc h.kernel
    (EarlySmooth.restrict_order (by omega) hx) hz (EarlySmooth.restrict_order (by omega) hw)
    he' he (fun x => (ht' x).trans (ht x).symm)

end Physical
end Gsqg.EarlyContinuation
