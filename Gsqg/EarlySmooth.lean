module

public import Gsqg.EarlyBounds
public import Gsqg.EarlyCoordinates

@[expose] public section

/-!
# Arbitrary finite spatial order on the early interval

For Lemma 5.10 the terminal datum is of class Cᵐ with bounded
derivatives. We first construct a C¹,¹ solution and then work directly
with the solution. At each order below m we obtain a Lipschitz bound
from a small-coefficient modulus inequality. Convolution against the
transformed L¹ kernel then gives one more classical spatial derivative.
No regularity of the kernel in the time variable beyond L¹ continuity
is needed and the original short-time interval is unchanged.
-/

noncomputable section
open Set
namespace Gsqg.EarlySmooth

open EarlyHigher EarlyBounds EarlyTensor EarlyKernel EarlyModulus EarlyTransport

variable {S M K : ℝ} {n : ℕ} {k : Time S → Point → Point}

/-- The proposed bound B is tested on differences at distances ≤ 2d
of the top tensor derivative, at each common time. -/
def Top (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Domain S → E) (d B : ℝ) : Prop :=
  match n with
  | 0 => ∀ t x y, ‖x-y‖ ≤ 2*d → ‖g (t,x) - g (t,y)‖ ≤ B
  | n+1 => Top n (Dx g) d B

section Kernels
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Domain S → E}

theorem conv_base (L : Point →L[ℝ] E →L[ℝ] F)
    (hk : GoodKernel M k) (h : BddJet 0 K g) :
    Basic (Top 0 g) 2 (conv L k g) := by
  refine ⟨conv_continuous L hk h.cont h.bound,
    ⟨|‖L‖*K*M|,abs_nonneg _,fun p =>
      (conv_bound L hk le_rfl h.bound p).trans (le_abs_self _)⟩,?_⟩
  intro ε hε
  obtain ⟨C,hC,hh⟩ := conv_modulus L hk h.cont h.bound hε
  refine ⟨C,hC,fun d B _ hB htop t x y hxy => ?_⟩
  rw [Top] at htop
  norm_num at hxy
  exact hh t d B hB (htop t) x y hxy

/-- Differentiating lower orders commutes with the integral. At the top
order we use the L¹ approximation, without differentiating g further. -/
theorem conv_top [FiniteDimensional ℝ E] (L : Point →L[ℝ] E →L[ℝ] F)
    (hk : GoodKernel M k) (h : BddJet n K g) :
    Controlled (Top n g) 2 n (conv L k g) := by
  induction n generalizing E F with
  | zero => exact conv_base L hk h
  | succ n ih =>
    have hc := conv_bddJet L hk le_rfl h.lower
    have hb : Basic (Top (n+1) g) 2 (conv L k g) := (of_lip hc.lower).base
    have ht : Top (n+1) g = Top n (Dx g) := funext fun d => funext fun B => by rw [Top]
    rw [ht] at hb ⊢
    exact Controlled.step hb (ih (L.precompR Point) h.deriv)
      (conv_hasFDerivAt L hk h.lower)

end Kernels

section Transport
variable {A B : ℝ} {ext : Domain S → Jet Point} {f : Point → Jet ℝ}
    (h : Input S M k ext f) {w : Domain S → Jet ℝ}

theorem solution_top (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hg : BddJet n K (fun p => (w p).1))
    (hx : LipJet n A (fun p => (ext p).1))
    (hf : LipJet n B (fun p : Domain S => (f p.2).1)) :
    Controlled (Top n (fun p => (w p).1)) 1 n (fun p => (w p).1) := by
  have hc := conv_top scalar h.kernel hg
  rw [← scalar_eq h.kernel hw] at hc
  exact solution_controlled h hw ht he (hc.add (of_lip hx)) (of_lip hf)

end Transport

section Canonical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Domain S → E}
    {b : Bool}

theorem forget_lip (h : BoundJet b n K g) : BddJet n K g := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    exact ⟨h.cont,h.bound,by simp⟩
  | succ n ih =>
    exact BoundJet.succ h.cont h.bound h.has (ih h.deriv)

theorem restrict_order {m : ℕ} (hm : m ≤ n) (h : BoundJet b n K g) :
    BddJet m K g := by
  induction n generalizing m b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact forget_lip h
  | succ n ih =>
    rcases hm.eq_or_lt with he | hl
    · subst m
      exact forget_lip h
    · exact ih (Nat.le_of_lt_succ hl) h.lower

/-- A field as a jet, with the actual spatial derivative. -/
def jet (g : Domain S → E) (p : Domain S) : Jet E := (g p,Dx g p)

def terminal (f : Point → E) (x : Point) : Jet E := (f x,fderiv ℝ f x)

theorem jet_good (hK : 0 ≤ K) (h : BoundJet b (n+2) K g) : Good K (jet g) :=
  Good.of_hasFDerivAt hK (h.cont.prodMk h.deriv.cont)
    (fun p => norm_prod_le_iff.mpr ⟨h.bound p,h.deriv.bound p⟩) h.has h.deriv.succ_lip

theorem jet_eq {u : Domain S → Jet E} (h : Good K u) :
    jet (fun p => (u p).1) = u := by
  funext p
  exact Prod.ext rfl (h.hasFDerivAt p.1 p.2).fderiv

theorem input_of_bdd {ext : Domain S → Point} {f : Point → ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (ht : S ≤ localTime M)
    (hk : GoodKernel M k) (he : BddJet (n+2) M ext)
    (hf : BddJet (n+2) M (fun p : Domain S => f p.2)) :
    Input S M k (jet ext) (terminal f) :=
  input_of_le hS hM ht hk (jet_good (zero_le_one.trans hM) he)
    (jet_good (zero_le_one.trans hM) hf)

end Canonical

section Upgrade
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Domain S → E}

/-- A modulus for the top-order tensor in terms of its own oscillation
controls its Lipschitz seminorm, without assuming uniform continuity
of the highest derivative in advance. -/
theorem top_lip (h : Controlled (Top n g) 1 n g) :
    ∃ C : ℝ, 0 ≤ C ∧ LipJet n C g := by
  induction n generalizing E with
  | zero =>
    obtain ⟨A,hA,hb⟩ := h.base.bound
    obtain ⟨L,hL,hl⟩ := lip_of_self_modulus hb (by
      intro ε hε
      obtain ⟨C,hC,hh⟩ := h.base.osc ε hε
      refine ⟨C,hC,fun d B hd hB hh' t x y hxy => ?_⟩
      exact hh d B hd hB hh' t x y (by simpa using hxy))
    refine ⟨max A L,hA.trans (le_max_left _ _),?_⟩
    rw [LipJet,BoundJet]
    exact ⟨h.base.cont,fun p => (hb p).trans (le_max_left _ _),fun _ t x y =>
      (hl t x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  | succ n ih =>
    obtain ⟨A,hA,hb⟩ := h.base.bound
    have hD := h.deriv
    rw [show Top (n+1) g = Top n (Dx g) from funext fun d => funext fun B => by rw [Top]] at hD
    obtain ⟨C,hC,hc⟩ := ih hD
    exact ⟨max A C,hA.trans (le_max_left _ _),
      BoundJet.succ h.base.cont (fun p => (hb p).trans (le_max_left _ _))
        h.reg.has (jet_mono hc (le_max_right _ _))⟩

variable {A B : ℝ} {ext : Domain S → Jet Point} {f : Point → Jet ℝ}
    (h : Input S M k ext f) {w : Domain S → Jet ℝ}

/-- Recover one derivative from L¹ smoothing of the Lipschitz top jet
and transfer it back through the flow. -/
theorem gain (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hg : BddJet n K (fun p => (w p).1))
    (hx : BddJet (n+1) A (fun p => (ext p).1))
    (hf : BddJet (n+1) B (fun p : Domain S => (f p.2).1)) :
    ∃ C : ℝ, 0 ≤ C ∧ BddJet (n+1) C (fun p => (w p).1) := by
  obtain ⟨L,_,hl⟩ := top_lip (solution_top h hw ht he hg hx.lower hf.lower)
  exact solution_bounded h hw ht he (velocity_bddJet h.kernel hw hl hx) hf

/-- Spatial regularity on the same existence interval, simultaneously
for every order for which the inputs have the indicated bounds. -/
theorem solution_bdd (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hx : BddJet n A (fun p => (ext p).1))
    (hf : BddJet n B (fun p : Domain S => (f p.2).1)) :
    ∃ C : ℝ, 0 ≤ C ∧ BddJet n C (fun p => (w p).1) := by
  induction n with
  | zero =>
    exact ⟨16*M,mul_nonneg (by norm_num) h.nonneg,
      restrict_order (Nat.zero_le _) (lipJet_of_good hw)⟩
  | succ n ih =>
    obtain ⟨K,_,hg⟩ := ih (forget_lip hx.lower) (forget_lip hf.lower)
    exact gain h hw ht he hg hx hf

/-- The short-time terminal problem in transformed coordinates admits
a solution with bounded, jointly continuous spatial derivatives through
order n. The only time restriction is the original first-jet condition. -/
theorem exists_unique_bdd (hx : BddJet n A (fun p => (ext p).1))
    (hf : BddJet n B (fun p : Domain S => (f p.2).1)) :
    ∃! w : Domain S → Jet ℝ,
      Good (16*M) w ∧ (∀ x, w (⟨S,right_mem_Icc.mpr h.time⟩,x) = f x) ∧
      Equation w (U k ext w) ∧ ∃ C : ℝ, 0 ≤ C ∧ BddJet n C (fun p => (w p).1) := by
  obtain ⟨v,⟨hv,ht,he⟩,huniq⟩ := h.exists_unique
  exact ⟨v,⟨hv,ht,he,solution_bdd h hv (fun x => congrArg Prod.fst (ht x)) he hx hf⟩,
    fun z hz => huniq z ⟨hz.1,hz.2.1,hz.2.2.1⟩⟩

end Upgrade

/-- Direct use with scalar data and a vector exterior field, requiring
only the kernel hypotheses and Cᵐ bounds for m ≥ 2. -/
theorem local_bdd {ext : Domain S → Point} {f : Point → ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (ht : S ≤ localTime M)
    (hk : GoodKernel M k) (he : BddJet (n+2) M ext)
    (hf : BddJet (n+2) M (fun p : Domain S => f p.2)) :
    ∃! w : Domain S → Jet ℝ,
      Good (16*M) w ∧ (∀ x, w (⟨S,right_mem_Icc.mpr hS⟩,x) = terminal f x) ∧
      Equation w (U k (jet ext) w) ∧ ∃ C : ℝ, 0 ≤ C ∧ BddJet (n+2) C (fun p => (w p).1) :=
  exists_unique_bdd (input_of_bdd hS hM ht hk he hf) he hf

end Gsqg.EarlySmooth
