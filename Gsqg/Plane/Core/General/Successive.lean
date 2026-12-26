module

public import Gsqg.Plane.Core.General.Extension

/-!
# Matching a strip and its relative position

The amplitude is assigned first. On the resulting closed family we
assign both the planar profile and the path. These last two coordinates
are imposed together to retain the same solution of the real strip.
-/

@[expose] public section
noncomputable section

open Set Function

namespace Gsqg.Plane.Core.General

open StripSpace (Parameters value)
open RealStrip (Offset)
open Scales (L)

set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

variable {p : Plan} {a : Parameters} {n : ℕ} {A : Set (Space p a)}

def amplitudeSet (n : ℕ) (f : A → ℝ) : Set (Space p a) :=
  {x | ∃ hx : x ∈ A, amplitude x n = f ⟨x,hx⟩}

theorem amplitude_subset (n : ℕ) (f : A → ℝ) : amplitudeSet n f ⊆ A :=
  fun _ hx => hx.choose

def profileSet (n : ℕ) (q : A → profiles a n)
    (h : C(A,Offset p.T (L p.b n))) : Set (Space p a) :=
  {x | ∃ hx : x ∈ A, (x n).2 = (q ⟨x,hx⟩,h ⟨x,hx⟩)}

theorem profile_subset (n : ℕ) (q : A → profiles a n)
    (h : C(A,Offset p.T (L p.b n))) : profileSet n q h ⊆ A :=
  fun _ hx => hx.choose

def profileInclusion (n : ℕ) (q : A → profiles a n)
    (h : C(A,Offset p.T (L p.b n))) : C(profileSet n q h,A) :=
  ⟨fun x => ⟨x.val,profile_subset n q h x.property⟩,continuous_subtypeVal.subtype_mk _⟩

theorem profile_eq (q : A → profiles a n) (h : C(A,Offset p.T (L p.b n)))
    (x : profileSet n q h) :
    packet x.val n = value (q (profileInclusion n q h x)).val ∧
      offset x.val n = h (profileInclusion n q h x) := by
  have he := x.property.choose_spec
  exact ⟨congrArg (fun pair : ↥(profiles a n) × Offset p.T (L p.b n) => value pair.1.val) he,
    congrArg Prod.snd he⟩

/-- All coordinates at n or later are still free. -/
def Prefix (n : ℕ) (A : Set (Space p a)) : Prop :=
  ∃ F : C(Space p a,Space p a), (∀ x, x ∈ A ↔ F x = x) ∧
    ∀ x k, n ≤ k → F x k = x k

/-- Only the amplitude has been imposed at n. -/
def Pending (n : ℕ) (A : Set (Space p a)) : Prop :=
  ∃ F : C(Space p a,Space p a), (∀ x, x ∈ A ↔ F x = x) ∧
    (∀ x k, n < k → F x k = x k) ∧ ∀ x, (F x n).2 = (x n).2

theorem initial (p : Plan) (a : Parameters) :
    Prefix 0 (univ : Set (Space p a)) :=
  ⟨.id _,fun _ => ⟨fun _ => rfl,fun _ => trivial⟩,fun _ _ _ => rfl⟩

private theorem closed_fixed (F : C(Space p a,Space p a)) (he : ∀ x, x ∈ A ↔ F x = x) :
    IsClosed A := by
  rw [show A = {x | F x = x} from Set.ext he]
  exact isClosed_eq F.continuous continuous_id

theorem Prefix.closed (h : Prefix n A) : IsClosed A :=
  closed_fixed h.choose h.choose_spec.1

theorem Pending.closed (h : Pending n A) : IsClosed A :=
  closed_fixed h.choose h.choose_spec.1

theorem Prefix.nonempty (h : Prefix n A) (hr : p.Ready a) : A.Nonempty := by
  obtain ⟨x,hx⟩ := fixed hr h.choose
  exact ⟨x,(h.choose_spec.1 x).mpr hx⟩

theorem Pending.nonempty (h : Pending n A) (hr : p.Ready a) : A.Nonempty := by
  obtain ⟨x,hx⟩ := fixed hr h.choose
  exact ⟨x,(h.choose_spec.1 x).mpr hx⟩

section Replace

variable (F : C(Space p a,Space p a)) (u : Space p a → Factors p a n)
  (hu : Continuous u)

private def patch : C(Space p a,Space p a) where
  toFun x := update (F x) n (u x)
  continuous_toFun := by
    refine continuous_pi fun k => ?_
    by_cases h : k = n
    · subst k
      simp only [update_self]
      exact hu
    · simp only [update_of_ne h]
      exact (continuous_apply k).comp F.continuous

private theorem changed (x : Space p a) : patch F u hu x n = u x :=
  update_self _ _ _

private theorem unchanged (x : Space p a) {k : ℕ} (hk : k ≠ n) :
    patch F u hu x k = F x k :=
  update_of_ne hk _ _

private theorem patch_fixed (h : ∀ x, u x = x n → F x n = x n) (x : Space p a) :
    patch F u hu x = x ↔ F x = x ∧ u x = x n := by
  constructor
  · intro e
    have hx := changed F u hu x
    rw [e] at hx
    refine ⟨funext fun k => ?_,hx.symm⟩
    by_cases hk : k = n
    · subst k
      exact h x hx.symm
    · exact (unchanged F u hu x hk).symm.trans (congrFun e k)
  · rintro ⟨hF,hu'⟩
    funext k
    by_cases hk : k = n
    · subst k
      exact (changed F u hu x).trans hu'
    · exact (unchanged F u hu x hk).trans (congrFun hF k)

end Replace

theorem Prefix.amplitude (h : Prefix n A) (hr : p.Ready a)
    (f : A → ℝ) (hf : Continuous f) (hm : ∀ x, f x ∈ a.amps n) :
    Pending n (amplitudeSet n f) := by
  let : CompactSpace (Space p a) := hr.compact_space
  let x₀ := hr.nonempty_space.some
  have hn : (a.amps n).Nonempty := ⟨_,(x₀ n).1.property⟩
  obtain ⟨V,hV,hmatch⟩ := Successive.extend_amplitude h.closed hn f hf hm
  obtain ⟨F,hF,hfree⟩ := h
  let u : Space p a → Factors p a n := fun x => (⟨V x,hV x⟩,(F x n).2)
  have hu : Continuous u := (V.continuous.subtype_mk _).prodMk
    ((continuous_apply n).comp F.continuous).snd
  have hs (x) : (u x).2 = (x n).2 := by
    change (F x n).2 = _
    exact congrArg Prod.snd (hfree x n le_rfl)
  refine ⟨patch F u hu,?_,?_,?_⟩
  · intro x
    rw [patch_fixed F u hu (fun y _ => hfree y n le_rfl),← hF x]
    constructor
    · rintro ⟨hx,he⟩
      exact ⟨hx,Prod.ext (Subtype.ext ((hmatch ⟨x,hx⟩).trans he.symm)) (hs x)⟩
    · rintro ⟨hx,he⟩
      have hv : V x = (x n).1.val := congrArg (fun z : Factors p a n => z.1.val) he
      exact ⟨hx,hv.symm.trans (hmatch ⟨x,hx⟩)⟩
  · intro x k hk
    exact (unchanged F u hu x hk.ne').trans (hfree x k hk.le)
  · intro x
    rw [changed F u hu x]
    exact hs x

theorem Pending.profile (h : Pending n A) (hr : p.Ready a)
    (q : A → profiles a n) (hc : ∀ z : Point, Continuous fun x => value (q x).val z)
    (b : C(A,Offset p.T (L p.b n))) :
    Prefix (n+1) (profileSet n q b) := by
  obtain ⟨Q,hQ⟩ := extend_profile hr h.closed q hc
  obtain ⟨P,hP⟩ := extend_offset hr h.closed b
  obtain ⟨F,hF,hfree,hs⟩ := h
  let u : Space p a → Factors p a n := fun x => ((F x n).1,Q x,P x)
  have hu : Continuous u := ((continuous_apply n).comp F.continuous).fst.prodMk
    (Q.continuous.prodMk P.continuous)
  have hm (x : A) : (Q x.val,P x.val) = (q x,b x) := Prod.ext (hQ x) (hP x)
  have hpatch (y : Space p a) (he : u y = y n) : F y n = y n := by
    have h₁ := congrArg Prod.fst he
    exact Prod.ext h₁ (hs y)
  refine ⟨patch F u hu,?_,?_⟩
  · intro x
    rw [patch_fixed F u hu hpatch,← hF x]
    constructor
    · rintro ⟨hx,he⟩
      have h₁ := congrArg Prod.fst (congrFun ((hF x).mp hx) n)
      exact ⟨hx,Prod.ext h₁ ((hm ⟨x,hx⟩).trans he.symm)⟩
    · rintro ⟨hx,he⟩
      exact ⟨hx,(congrArg Prod.snd he).symm.trans
        (hm ⟨x,hx⟩)⟩
  · intro x k hk
    have hkn : n < k := hk
    exact (unchanged F u hu x hkn.ne').trans (hfree x k hkn)

/-- Closure under one more pair of assignments gives a common trial
on which all the successive conclusions are true. -/
theorem common (hr : p.Ready a)
    (I : ℕ → Set (Space p a) → Prop) (h₀ : I 0 univ)
    (step : ∀ n A, Prefix n A → I n A →
      ∃ D : Set (Space p a), D ⊆ A ∧ Prefix (n+1) D ∧ I (n+1) D) :
    ∃ x : Space p a, ∀ n, ∃ A : Set (Space p a), I n A ∧ x ∈ A := by
  let : CompactSpace (Space p a) := hr.compact_space
  let V := fun n => {A : Set (Space p a) // Prefix n A ∧ I n A}
  have next (n : ℕ) (x : V n) : ∃ y : V (n+1), y.val ⊆ x.val := by
    obtain ⟨D,hD,hP,hI⟩ := step n x.val x.property.1 x.property.2
    exact ⟨⟨D,hP,hI⟩,hD⟩
  let v : ∀ n, V n := Nat.rec (motive := V) ⟨univ,initial p a,h₀⟩
    (fun n x => (next n x).choose)
  let D := fun n => (v n).val
  have hc (n) : IsClosed (D n) := (v n).property.1.closed
  have he (n) : (D n).Nonempty := (v n).property.1.nonempty hr
  have hs (n) : D (n+1) ⊆ D n := (next n (v n)).choose_spec
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    hs he (hc 0).isCompact hc
  exact ⟨x,fun n => ⟨D n,(v n).property.2,mem_iInter.mp hx n⟩⟩

end Gsqg.Plane.Core.General
