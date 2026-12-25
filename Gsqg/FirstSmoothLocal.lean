module

public import Gsqg.EarlyContinuation

@[expose] public section

/-!
# Propagation of regularity for the first strip

The already constructed scalar satisfies the physical convolution
transport equation with bounded, spatially Lipschitz first jet.
Restrict that same solution to successive short closed intervals.
The step length only uses the common first jet, the kernel mass
and the exterior first jet. Higher bounds are allowed to grow during
the finitely many steps. The pasting argument compares spatial
functions on each shared slice before taking derivatives.
-/

noncomputable section
open Set
open scoped ContDiff
namespace Gsqg.FirstSmoothLocal
open EarlyKernel EarlyTensor EarlyTransport EarlyExistence EarlyContinuation
open EarlyHigher (Time input_of_le localTime localTime_pos)
open EarlySmooth (jet jet_good solution_bdd)
open EarlyUnique (PDE pde_iff velocity)

variable {T S s M C A B : ℝ} {n : ℕ} {k : Time T → Point → Point}
    {e : Domain T → Point} {w : Domain T → ℝ}

theorem good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Domain T → E} (hC : 0 ≤ C) (h : LipJet 1 C u) : Good C (jet u) :=
  Good.of_hasFDerivAt hC (h.cont.prodMk h.deriv.cont)
    (fun p => norm_prod_le_iff.mpr ⟨h.bound p,h.deriv.bound p⟩) h.has h.deriv.lip

/-- Restriction preserves the equation, including one-sided derivatives at
the endpoints of the shorter interval. -/
theorem restrict (J : Slab T s S) (h : PDE k e w) :
    PDE (fun t => k (J.time t)) (J.restrict e) (J.restrict w) := by
  intro t x
  have he := shift_deriv J (a := fun r => read w r x)
    (b := fun u => -(Dx w (u,x) (velocity k e w (u,x)))) (fun u => h u x) t
  refine he.congr_of_mem ?_ t.property
  intro r hr
  let u : Time S := ⟨r,hr⟩
  change read (J.restrict w) u x = read w (J.time u) x
  rw [read_at,read_at]
  rfl

def finish (J : Slab T s S) := J.time ⟨S,right_mem_Icc.mpr J.length⟩

theorem constant_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Domain T → Jet E} (h : Good M u) (a : Time T) :
    Good (S := S) M (fun p => u (a,p.2)) :=
  ⟨h.cont.comp (continuous_const.prodMk continuous_snd),fun _ => h.bound _,
    fun _ => h.lip a,fun _ => h.rem a⟩

theorem step (J : Slab T s S) (hM : 1 ≤ M) (hS : S ≤ localTime M)
    (hk : GoodKernel M k) (he : Good M (jet e)) (hw : Good M (jet w))
    (hp : PDE k e w) (hx : BddJet n A e)
    (hf : BddJet n B (fun p : Domain S => w (finish J,p.2))) :
    ∃ K, 0 ≤ K ∧ BddJet n K (J.restrict w) := by
  let f : Point → Jet ℝ := fun x => jet w (finish J,x)
  have h : Input S M (fun t => k (J.time t)) (J.restrict (jet e)) f :=
    input_of_le J.length hM hS (J.kernel hk) (J.good he) (constant_good hw (finish J))
  have hg := (J.good hw).mono (by linarith : M ≤ 16*M)
  have hq : Equation (J.restrict (jet w))
      (U (fun t => k (J.time t)) (J.restrict (jet e)) (J.restrict (jet w))) :=
    (pde_iff (J.kernel hk) hg).mpr (restrict J hp)
  exact solution_bdd h hg (fun _ => rfl) hq (J.bound hx) hf

/-- A bounded extension from the suffix beginning at a. The values of
the extension strictly before a never enter the equation. -/
def Covered (n : ℕ) (w : Domain T → ℝ) (a : Time T) : Prop :=
  ∃ u : Domain T → ℝ, ∃ K : ℝ, BddJet n K u ∧
    ∀ t : Time T, a.val ≤ t.val → ∀ x, u (t,x) = w (t,x)

theorem prepend {a b : Time T} (hba : b.val ≤ a.val)
    (hM : 1 ≤ M) (hS : a.val-b.val ≤ localTime M)
    (hk : GoodKernel M k) (he : Good M (jet e)) (hw : Good M (jet w))
    (hp : PDE k e w) (hx : BddJet n A e) (h : Covered n w a) : Covered n w b := by
  obtain ⟨u,K,hu,heq⟩ := h
  let J : Slab T b.val (a.val-b.val) :=
    ⟨b.property.1,sub_nonneg.mpr hba,by linarith [a.property.2]⟩
  have hJ : finish J = a := Subtype.ext (by
    change b.val+(a.val-b.val) = a.val
    ring)
  have hf : BddJet n K (fun p : Domain (a.val-b.val) => w (finish J,p.2)) := by
    rw [hJ]
    have h' : (fun p : Domain (a.val-b.val) => w (a,p.2)) = (fun p => u (a,p.2)) :=
      funext fun p => (heq a le_rfl _).symm
    rw [h']
    exact reparam continuous_const hu
  obtain ⟨L,_,hl⟩ := step J hM hS hk he hw hp hx hf
  let v := fun p : Domain T => J.restrict w (clip hba p.1,p.2)
  have hv : BddJet n L v := reparam (clip_cont hba) hl
  have hval (t : Time T) (ht : t.val ∈ Icc b.val a.val) (x : Point) : v (t,x) = w (t,x) := by
    have ht' : J.time (clip hba t) = t := by
      apply Subtype.ext
      change b.val+(clip hba t).val = t.val
      rw [clip_val hba ht]
      ring
    change w (J.time (clip hba t),x) = _
    rw [ht']
  have hvu (x : Point) : v (a,x) = u (a,x) :=
    (hval a (right_mem_Icc.mpr hba) x).trans (heq a le_rfl x).symm
  refine ⟨_,_,glue_bdd hv hu hvu,?_⟩
  intro t ht x
  rcases le_total t.val a.val with hl'|hr'
  · exact (glue_left hl' x).trans (hval t ⟨ht,hl'⟩ x)
  · exact (glue_right hvu hr' x).trans (heq t hr' x)

/-- A uniform positive step suffices without a bound on the accumulated
higher derivatives. The final step may have zero length. -/
theorem propagate (hT : 0 ≤ T) (hM : 1 ≤ M)
    (hk : GoodKernel M k) (he : Good M (jet e)) (hw : Good M (jet w))
    (hp : PDE k e w) (hx : BddJet n A e)
    (hf : BddJet n B (fun p : Domain T => w (⟨T,right_mem_Icc.mpr hT⟩,p.2))) :
    ∃ K : ℝ, 0 ≤ K ∧ BddJet n K w := by
  let z : Time T := ⟨0,left_mem_Icc.mpr hT⟩
  let δ := localTime M
  have hd : 0 < δ := localTime_pos hM
  have aux (m : ℕ) (a : Time T) (ha : a.val ≤ m*δ) (h : Covered n w a) :
      Covered n w z := by
    induction m generalizing a with
    | zero =>
      have heq : a = z := Subtype.ext (le_antisymm (by simpa using ha : a.val ≤ 0) a.property.1)
      exact heq ▸ h
    | succ m ih =>
      have hb : max 0 (a.val-δ) ≤ a.val := max_le a.property.1 (sub_le_self _ hd.le)
      let b : Time T := ⟨max 0 (a.val-δ),le_max_left _ _,hb.trans a.property.2⟩
      have hδ : a.val-b.val ≤ δ := sub_le_comm.mpr (le_max_right _ _)
      refine ih b (max_le (by positivity) ?_) (prepend hb hM hδ hk he hw hp hx h)
      rw [Nat.cast_succ] at ha
      linarith
  obtain ⟨m,hmm⟩ := exists_nat_gt (T/δ)
  let a : Time T := ⟨T,right_mem_Icc.mpr hT⟩
  have h : Covered n w a := by
    refine ⟨_,_,hf,?_⟩
    intro t ht x
    have heq : a = t := Subtype.ext (le_antisymm ht t.property.2)
    exact congrArg (fun r => w (r,x)) heq
  obtain ⟨u,K,hu,heq⟩ := aux m a ((div_lt_iff₀ hd).mp hmm).le h
  have hh : u = w := funext fun p => heq p.1 p.1.property.1 p.2
  exact ⟨K,(norm_nonneg _).trans (hu.bound (z,0)),hh ▸ hu⟩

/-- The same solution has bounded, jointly continuous spatial derivatives
of every order on the full closed interval. -/
theorem smooth (hT : 0 ≤ T) (hk : GoodKernel M k) (hw : LipJet 1 C w)
    (hp : PDE k e w) (he : ∀ n : ℕ, ∃ A : ℝ, BddJet n A e)
    (hf : ∀ n : ℕ, ∃ B : ℝ,
      BddJet n B (fun p : Domain T => w (⟨T,right_mem_Icc.mpr hT⟩,p.2)))
    (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ BddJet n K w := by
  obtain ⟨A,hA⟩ := he 2
  let p : Domain T := (⟨T,right_mem_Icc.mpr hT⟩,0)
  have hg := jet_good (n := 0) ((norm_nonneg _).trans (hA.bound p)) hA
  have hw' := good ((norm_nonneg _).trans (hw.bound p)) hw
  let D := max (max 1 M) (max A C)
  have hM : M ≤ D := le_sup_of_le_left (le_max_right _ _)
  have hk' : GoodKernel D k := ⟨hk.integrable,fun t => (hk.bound t).trans hM,hk.cont⟩
  obtain ⟨_,hx⟩ := he n
  obtain ⟨_,hy⟩ := hf n
  exact propagate hT (le_sup_of_le_left (le_max_left _ _)) hk'
    (hg.mono (le_sup_of_le_right (le_max_left _ _)))
    (hw'.mono (le_sup_of_le_right (le_max_right _ _))) hp hx hy

theorem smooth_slice (h : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ BddJet n K w) (t : Time T) :
    ContDiff ℝ ∞ (fun x => w (t,x)) := by
  rw [contDiff_infty]
  intro n
  obtain ⟨_,_,hn⟩ := h n
  exact hn.slice t

end Gsqg.FirstSmoothLocal
