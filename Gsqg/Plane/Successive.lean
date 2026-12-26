module

public import Gsqg.Plane.Extension
public import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Successive exact assignments on the compact strip space

First fix the amplitude of the next strip. Only on this closed set
choose its initial profile. The two extensions are independent of any
flow outside the respective closed sets. Each step preserves every
earlier equation and leaves all unused coordinates free.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Successive

open Set Function StripSpace StripSpace.Parameters StripMap
open CompactEmbedding (CompactConvexFixedPoint)

local instance : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc

/-- The same normed-space fixed point theorem as in `Gsqg.Outer.schauder`.
It is used directly here to avoid a dependency on the torus local theory. -/
private theorem schauder : CompactConvexFixedPoint Model :=
  fun _ hc hv hn f => TauCeti.schauderFixedPoint_compactConvex hc hv hn f

variable {b : Parameters} {n : ℕ} {A : Set b.space}

/-- The next amplitude equals the specified physical value. -/
def amplitudeSet (n : ℕ) (f : A → ℝ) : Set b.space :=
  {x | ∃ h : x ∈ A, b.amplitude x.val (n+1) = f ⟨x,h⟩}

/-- Only the central chart of the stored profile is identified with the
compactly supported planar output. -/
def profileSet (n : ℕ) (q : A → Field) : Set b.space :=
  {x | ∃ h : x ∈ A, ∀ z ∈ cell, profile x.val (n+1) z = q ⟨x,h⟩ z}

theorem amplitude_subset (n : ℕ) (f : A → ℝ) : amplitudeSet n f ⊆ A :=
  fun _ hx => hx.choose

theorem profile_subset (n : ℕ) (q : A → Field) : profileSet n q ⊆ A :=
  fun _ hx => hx.choose

/-- The restriction maps are continuous, so one can pull back any
earlier continuous physical data along them. -/
def amplitudeInclusion (n : ℕ) (f : A → ℝ) : C(amplitudeSet n f,A) :=
  ⟨fun x => ⟨x.val,amplitude_subset n f x.property⟩,continuous_subtypeVal.subtype_mk _⟩

def profileInclusion (n : ℕ) (q : A → Field) : C(profileSet n q,A) :=
  ⟨fun x => ⟨x.val,profile_subset n q x.property⟩,continuous_subtypeVal.subtype_mk _⟩

theorem amplitude_eq (f : A → ℝ) (x : amplitudeSet n f) :
    b.amplitude x.val.val (n+1) = f (amplitudeInclusion n f x) :=
  x.property.choose_spec

theorem profile_eq (q : A → Field) (x : profileSet n q) :
    ∀ z ∈ cell, profile x.val.val (n+1) z = q (profileInclusion n q x) z :=
  x.property.choose_spec

/-- The actual, nonperiodic initial strip is recovered globally by a
cutoff that is one on the allowed support. -/
theorem profile_cutoff {a : Parameters} {B : Set a.enlarge.space}
    {c C : ℝ} (hr : Ready a c C) {q : B → Field} (hq : ∀ x, PlaneResult a n (q x))
    (x : profileSet n q) (χ : Field) (hχ : ∀ z, ‖z‖ ≤ radius a n → χ z = 1)
    (hs : ∀ z ∉ cell, χ z = 0) :
    (fun z => χ z * profile x.val.val (n+1) z) = q (profileInclusion n q x) := by
  funext z
  have hnorm := (hq (profileInclusion n q x)).norm z
  by_cases hz : z ∈ cell
  · rw [profile_eq q x z hz]
    by_cases h : q (profileInclusion n q x) z = 0
    · rw [h,mul_zero]
    · rw [hχ z (hnorm h),one_mul]
  · rw [hs z hz,zero_mul]
    exact (by_contra fun h => hz (by
      rw [← chart_eq_cell,Chart,mem_closedBall_zero_iff]
      exact (hnorm h).trans (hr.radius_lt n).le) :
        q (profileInclusion n q x) z = 0).symm

/-- A prefix is represented by a self-map on the full product. No
convexity of its fixed set is assumed. -/
def Prefix (b : Parameters) (n : ℕ) (A : Set b.space) : Prop :=
  ∃ F : C(b.space,b.space), (∀ x, x ∈ A ↔ F x = x) ∧
    (∀ x, (F x).val.1 = x.val.1) ∧
    ∀ x k, n ≤ k → (F x).val.2 k = x.val.2 k

/-- At the intermediate step the profile of index n is still free. -/
def Pending (b : Parameters) (n : ℕ) (A : Set b.space) : Prop :=
  ∃ F : C(b.space,b.space), (∀ x, x ∈ A ↔ F x = x) ∧
    (∀ x, (F x).val.1 = x.val.1) ∧
    (∀ x k, n < k → (F x).val.2 k = x.val.2 k) ∧
    ∀ x, ((F x).val.2 n).2 = (x.val.2 n).2

theorem initial (b : Parameters) : Prefix b 0 univ :=
  ⟨.id _,fun _ => ⟨fun _ => rfl,fun _ => trivial⟩,fun _ => rfl,fun _ _ _ => rfl⟩

private theorem closed_fixed (F : C(b.space,b.space)) (he : ∀ x, x ∈ A ↔ F x = x) :
    IsClosed A := by
  rw [show A = {x | F x = x} from Set.ext he]
  exact isClosed_eq F.continuous continuous_id

theorem Prefix.closed (h : Prefix b n A) : IsClosed A :=
  closed_fixed h.choose h.choose_spec.1

theorem Pending.closed (h : Pending b n A) : IsClosed A :=
  closed_fixed h.choose h.choose_spec.1

theorem Prefix.nonempty (h : Prefix b n A) (hne : b.space.Nonempty) :
    A.Nonempty := by
  obtain ⟨x,hx⟩ := b.fixedPoint_of_schauder schauder hne h.choose
  exact ⟨x,(h.choose_spec.1 x).mpr hx⟩

theorem Pending.nonempty (h : Pending b n A) (hne : b.space.Nonempty) :
    A.Nonempty := by
  obtain ⟨x,hx⟩ := b.fixedPoint_of_schauder schauder hne h.choose
  exact ⟨x,(h.choose_spec.1 x).mpr hx⟩

section Replace

variable (F : C(b.space,b.space)) (u : b.space → ℝ × Profile)
  (hu : Continuous u) (hm : ∀ x, u x ∈ b.amps n ×ˢ b.later n)

/-- Change one factor in a self-map. -/
private def changeFactor : C(b.space,b.space) where
  toFun x := ⟨((F x).val.1, update (F x).val.2 n (u x)), by
    refine ⟨(F x).property.1,fun k hk => ?_⟩
    by_cases he : k = n
    · subst k
      simpa only [update_self] using hm x
    · simpa only [update_of_ne he] using (F x).property.2 k hk⟩
  continuous_toFun := by
    have hc := continuous_subtypeVal.comp F.continuous
    refine Continuous.subtype_mk (hc.fst.prodMk (continuous_pi fun k => ?_)) _
    by_cases he : k = n
    · subst k
      simp only [update_self]
      exact hu
    · simp only [update_of_ne he]
      exact (continuous_apply k).comp hc.snd

private theorem changed (x : b.space) : (changeFactor F u hu hm x).val.2 n = u x :=
  update_self _ _ _

private theorem unchanged (x : b.space) {k : ℕ} (hk : k ≠ n) :
    (changeFactor F u hu hm x).val.2 k = (F x).val.2 k :=
  update_of_ne hk _ _

private theorem change_fixed (h : ∀ x, u x = x.val.2 n → (F x).val.2 n = x.val.2 n)
    (x : b.space) :
    changeFactor F u hu hm x = x ↔ F x = x ∧ u x = x.val.2 n := by
  constructor
  · intro e
    have hx := changed F u hu hm x
    rw [e] at hx
    refine ⟨Subtype.ext (Prod.ext ?_ (funext fun k => ?_)),hx.symm⟩
    · have h₁ := congrArg (fun y : b.space => y.val.1) e
      exact h₁
    · by_cases hk : k = n
      · exact hk.symm ▸ h x hx.symm
      · exact (unchanged F u hu hm x hk).symm.trans
          (congrArg (fun y : b.space => y.val.2 k) e)
  · rintro ⟨hF,hu'⟩
    refine Subtype.ext (Prod.ext ?_ (funext fun k => ?_))
    · have h₁ := congrArg (fun y : b.space => y.val.1) hF
      exact h₁
    · by_cases hk : k = n
      · subst k
        exact (changed F u hu hm x).trans hu'
      · exact (unchanged F u hu hm x hk).trans
          (congrArg (fun y : b.space => y.val.2 k) hF)

end Replace


theorem Prefix.amplitude (h : Prefix b n A) (hne : b.space.Nonempty)
    (f : A → ℝ) (hf : Continuous f) (hm : ∀ x, f x ∈ b.amps n) :
    Pending b n (amplitudeSet n f) := by
  let : CompactSpace b.space := isCompact_iff_compactSpace.mp b.compact_space
  obtain ⟨x₀,h₀⟩ := hne
  have hne' : (b.amps n).Nonempty := ⟨_,(h₀.2 n (mem_univ _)).1⟩
  obtain ⟨V,hV,hmatch⟩ := extend_amplitude h.closed hne' f hf hm
  obtain ⟨F,hF,hfirst,hfree⟩ := h
  let u := fun x : b.space => (V x,((F x).val.2 n).2)
  have hu : Continuous u := V.continuous.prodMk ((continuous_apply n).comp
    (continuous_subtypeVal.comp F.continuous).snd).snd
  have hmem (x) : u x ∈ b.amps n ×ˢ b.later n :=
    ⟨hV x,((F x).property.2 n (mem_univ _)).2⟩
  have hs (x) : (u x).2 = (x.val.2 n).2 := by
    change ((F x).val.2 n).2 = _
    rw [hfree x n le_rfl]
  refine ⟨changeFactor F u hu hmem,?_,hfirst,?_,?_⟩
  · intro x
    rw [change_fixed F u hu hmem (fun y _ => hfree y n le_rfl), ← hF x]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨hx,Prod.ext ?_ (hs x)⟩
      exact (hmatch ⟨x,hx⟩).trans he.symm
    · rintro ⟨hx,he⟩
      exact ⟨hx,(congrArg Prod.fst he).symm.trans (hmatch ⟨x,hx⟩)⟩
  · intro x k hk
    exact (unchanged F u hu hmem x hk.ne').trans (hfree x k hk.le)
  · intro x
    rw [changed F u hu hmem x]
    exact hs x

/-- Impose the selected compact plane profile on the intermediate
fixed set. No continuity of the strip solver away from this set is needed. -/
theorem Pending.profile {a : Parameters} {c C : ℝ} {B : Set a.enlarge.space}
    (h : Pending a.enlarge n B) (hne : a.enlarge.space.Nonempty) (hr : Ready a c C)
    (q : B → Field) (hq : ∀ x, PlaneResult a n (q x))
    (hc : ∀ z ∈ cell, Continuous fun x => q x z) :
    Prefix a.enlarge (n+1) (profileSet n q) := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp a.enlarge.compact_space
  obtain ⟨x₀,h₀⟩ := hne
  have hne' : (a.enlarge.later n).Nonempty := ⟨_,(h₀.2 n (mem_univ _)).2⟩
  obtain ⟨Q,hQ⟩ := extend_output hr h.closed hne' q hq hc
  obtain ⟨F,hF,hfirst,hfree,hprofile⟩ := h
  let u := fun x : a.enlarge.space => (((F x).val.2 n).1,(Q x).val)
  have hu : Continuous u := ((continuous_apply n).comp
    (continuous_subtypeVal.comp F.continuous).snd).fst.prodMk
      (continuous_subtypeVal.comp Q.continuous)
  have hmem (x) : u x ∈ a.enlarge.amps n ×ˢ a.enlarge.later n :=
    ⟨((F x).property.2 n (mem_univ _)).1,(Q x).property⟩
  have hp (x) (e : u x = x.val.2 n) : (F x).val.2 n = x.val.2 n :=
    Prod.ext (by
      have h₁ := congrArg Prod.fst e
      exact h₁) (hprofile x)
  refine ⟨changeFactor F u hu hmem,?_,hfirst,?_⟩
  · intro x
    rw [change_fixed F u hu hmem hp, ← hF x]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨hx,Prod.ext ?_ ?_⟩
      · change ((F x).val.2 n).1 = _
        rw [(hF x).mp hx]
      · let p : a.enlarge.later n := ⟨_,(x.property.2 n (mem_univ _)).2⟩
        have e : Q x = p := profile_ext fun z hz =>
          (hQ ⟨x,hx⟩ z hz).trans (he z hz).symm
        exact congrArg Subtype.val e
    · rintro ⟨hx,he⟩
      refine ⟨hx,fun z hz => ?_⟩
      have hh : (Q x).val = (x.val.2 n).2 := congrArg Prod.snd he
      exact (congrArg (fun p => value p z) hh.symm).trans (hQ ⟨x,hx⟩ z hz)
  · intro x k hk
    have hkn : n < k := hk
    exact (unchanged F u hu hmem x hkn.ne').trans (hfree x k hkn)

section Selection

variable {a : Parameters} {c C : ℝ}

/-- A single successful pair of assignments. The equality in the last
clause characterizes the whole next set, including the converse. -/
def Transition (a : Parameters) (n : ℕ) (A D : Set a.enlarge.space) : Prop :=
  ∃ f : A → ℝ, Continuous f ∧ (∀ x, f x ∈ a.amps n) ∧
    let B := amplitudeSet n f
    IsClosed B ∧ B.Nonempty ∧
      ∃ q : B → Field, (∀ x, PlaneResult a n (q x)) ∧
        (∀ z ∈ cell, Continuous fun x => q x z) ∧ D = profileSet n q

theorem Transition.subset {A D : Set a.enlarge.space} (h : Transition a n A D) : D ⊆ A := by
  obtain ⟨f,_,_,_,_,q,_,_,rfl⟩ := h
  exact (profile_subset n q).trans (amplitude_subset n f)

/-- The order of the quantifiers permits every later calculation to
use the actual preceding equations. In particular the spread estimate
may assume the amplitude identity before constructing the profile. -/
def Advance (a : Parameters) (n : ℕ) (A : Set a.enlarge.space)
    (P : Set a.enlarge.space → Prop) : Prop :=
  ∃ f : A → ℝ, Continuous f ∧ (∀ x, f x ∈ a.amps n) ∧
    let B := amplitudeSet n f
    IsClosed B → B.Nonempty →
      ∃ q : B → Field, (∀ x, PlaneResult a n (q x)) ∧
        (∀ z ∈ cell, Continuous fun x => q x z) ∧
        let D := profileSet n q
        IsClosed D → D.Nonempty → P D

/-- The physical amplitude supplied by a continuously varying stretch
is an admissible first assignment. -/
theorem amplitude_of_stretch {A : Set a.enlarge.space} (hr : Ready a c C)
    {R : A → ℝ} (hR : Continuous R)
    (h : ∀ x, R x ∈ Icc (Real.exp (c*a.L n)) (Real.exp (C*a.L n))) :
    Continuous (fun x => imageAmplitude a n (R x)) ∧
      ∀ x, imageAmplitude a n (R x) ∈ a.amps n := by
  have hp (x) := (Real.exp_pos _).trans_le (h x).1
  have hw : 0 < a.width n := Real.exp_pos _
  have hd : Continuous fun x => a.width n / R x :=
    continuous_const.div hR (fun x => (hp x).ne')
  exact ⟨continuous_const.mul (hd.rpow_const fun x => Or.inl (div_pos hw (hp x)).ne'),
    fun x => hr.amplitude n _ (h x).1 (h x).2⟩

/-- Both consecutive fixed sets exist on the original compact box. -/
theorem advance {A : Set a.enlarge.space} {P : Set a.enlarge.space → Prop}
    (hne : a.enlarge.space.Nonempty) (hr : Ready a c C)
    (h : Prefix a.enlarge n A) (step : Advance a n A P) :
    ∃ D : Set a.enlarge.space, Prefix a.enlarge (n+1) D ∧ P D ∧ Transition a n A D := by
  obtain ⟨f,hf,hm,hq⟩ := step
  have hb := h.amplitude hne f hf hm
  have hneB := hb.nonempty hne
  obtain ⟨q,hout,hcont,hn⟩ := hq hb.closed hneB
  have hd := hb.profile hne hr q hout hcont
  exact ⟨_,hd,hn hd.closed (hd.nonempty hne),f,hf,hm,hb.closed,hneB,q,hout,hcont,rfl⟩

/-- A common point of the exact successive assignments. Take `I n A`
to express the analytic conclusions through strip n for all x in A.
No derivative estimate, flow or solution family is assumed here. -/
theorem selection (hne : a.enlarge.space.Nonempty) (hr : Ready a c C)
    (I : ℕ → Set a.enlarge.space → Prop) (h₀ : I 0 univ)
    (step : ∀ n A, IsClosed A → A.Nonempty → I n A → Advance a n A (I (n+1))) :
    ∃ A : ℕ → Set a.enlarge.space, A 0 = univ ∧
      (∀ n, IsClosed (A n) ∧ (A n).Nonempty ∧ I n (A n)) ∧
      (∀ n, Transition a n (A n) (A (n+1))) ∧ Antitone A ∧
      ∃ x : a.enlarge.space, ∀ n, x ∈ A n := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp a.enlarge.compact_space
  let V := fun n => {A : Set a.enlarge.space // Prefix a.enlarge n A ∧ I n A}
  have next (n : ℕ) (p : V n) : ∃ q : V (n+1), Transition a n p.val q.val := by
    have h := p.property.1
    obtain ⟨D,hD,hI,ht⟩ := advance hne hr h
      (step n p.val h.closed (h.nonempty hne) p.property.2)
    exact ⟨⟨D,hD,hI⟩,ht⟩
  let v : ∀ n, V n := Nat.rec (motive := V) ⟨univ,initial _,h₀⟩
    (fun n p => (next n p).choose)
  let A := fun n => (v n).val
  have ht (n) : Transition a n (A n) (A (n+1)) := (next n (v n)).choose_spec
  have hc (n) : IsClosed (A n) := (v n).property.1.closed
  have he (n) : (A n).Nonempty := (v n).property.1.nonempty hne
  have hs (n) : A (n+1) ⊆ A n := (ht n).subset
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    hs he (hc 0).isCompact hc
  exact ⟨A,rfl,fun n => ⟨hc n,he n,(v n).property.2⟩,ht,antitone_nat_of_succ_le hs,
    x,mem_iInter.mp hx⟩

/-- Only the invariant is needed to contradict a uniform bound. -/
theorem common (hd : StripData.Conclusions a.enlarge) (hr : Ready a c C)
    (I : ℕ → Set a.enlarge.space → Prop) (h₀ : I 0 univ)
    (step : ∀ n A, IsClosed A → A.Nonempty → I n A → Advance a n A (I (n+1))) :
    ∃ x : a.enlarge.space, ∀ n, ∃ A : Set a.enlarge.space, I n A ∧ x ∈ A := by
  obtain ⟨A,_,h,_,_,x,hx⟩ := selection hd.nonempty hr I h₀ step
  exact ⟨x,fun n => ⟨A n,(h n).2.2,hx n⟩⟩

/-- The terminal estimate may depend on the trial point. No uniform
upper bound over an entire family of surviving solutions is needed. -/
theorem no_growth (hd : StripData.Conclusions a.enlarge) (hr : Ready a c C)
    (I : ℕ → Set a.enlarge.space → Prop) (h₀ : I 0 univ)
    (step : ∀ n A, IsClosed A → A.Nonempty → I n A → Advance a n A (I (n+1)))
    {L κ : ℝ} (hL : 1 < L) (hk : 0 < κ) (M : a.enlarge.space → ℕ → ℝ)
    (grow : ∀ n A, I n A → ∀ x ∈ A, κ * Scales.H L n ≤ M x n)
    (bounded : ∀ x, ∃ B, ∀ n, M x n ≤ B) : False := by
  obtain ⟨x,hx⟩ := common hd hr I h₀ step
  refine Scales.no_uniform_bound hL hk (M := M x) ?_ (bounded x)
  intro n
  obtain ⟨A,hI,ha⟩ := hx n
  exact grow n A hI x ha

end Selection

end Gsqg.Plane.Successive
