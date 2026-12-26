module

public import Gsqg.Plane.Local.Limit

/-!
# Transport as a polynomial in spatial words

The same finite product rule gives the time coefficient of a frozen
iterate and the time coefficient of the limit. It only uses the scalar
and velocity words, so it is meaningful before identifying the limiting
functions as derivatives.
-/

@[expose] public section
noncomputable section

open Set Filter Module Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

def shiftWord {F : Type*} (i : Fin 2) (A : Word → F) : Word → F :=
  fun p => A (p ++ [i])

/-- The unsigned advection term with the product rule applied along `p`. -/
def advWord (p : Word) : (Word → ℝ) → (Word → Point) → ℝ :=
  List.reverseRecOn (motive := fun _ => (Word → ℝ) → (Word → Point) → ℝ) p
    (fun A V => A [0] * (V []).1 + A [1] * (V []).2)
    (fun _ i B A V => B (shiftWord i A) V + B A (shiftWord i V))

theorem advWord_nil (A : Word → ℝ) (V : Word → Point) :
    advWord [] A V = A [0] * (V []).1 + A [1] * (V []).2 := by
  rw [advWord, List.reverseRecOn_nil]

theorem advWord_append (p : Word) (i : Fin 2) (A : Word → ℝ) (V : Word → Point) :
    advWord (p ++ [i]) A V =
      advWord p (shiftWord i A) V + advWord p A (shiftWord i V) := by
  unfold advWord
  rw [List.reverseRecOn_concat]

theorem jet_adv {a : Field} {v : Point → Point} (ha : ContDiff ℝ ∞ a)
    (hv : ContDiff ℝ ∞ v) (p : Word) (x : Point) :
    jet p (PicardJets.adv a v) x = advWord p (fun q => jet q a x) (fun q => jet q v x) := by
  induction p using List.reverseRecOn generalizing a v with
  | nil =>
    rw [advWord_nil, jet_nil, PicardJets.adv, EnergyUnique.gradient_components]
    simp only [jet_cons, jet_nil, Basis.finTwoProd_zero, Basis.finTwoProd_one]
    ring
  | append_singleton p i ih =>
    have hd := jet_smooth ha [i]
    have he := jet_smooth hv [i]
    rw [PicardJets.jet_append, PicardJets.adv_single ha hv,
      PicardJets.jet_add (PicardJets.adv_smooth hd hv) (PicardJets.adv_smooth ha he),
      Pi.add_apply, ih hd hv, ih ha he, advWord_append]
    rw [show shiftWord i (fun q => jet q a x) = (fun q => jet q (jet [i] a) x) from
      funext (fun q => congrFun (PicardJets.jet_append q [i] a) x),
      show shiftWord i (fun q => jet q v x) = (fun q => jet q (jet [i] v) x) from
      funext (fun q => congrFun (PicardJets.jet_append q [i] v) x)]

abbrev Scalars := Word → Z → ℝ
abbrev Vectors := Word → Z → Point

def transportWord (A : Scalars) (V : Vectors) (p : Word) (z : Z) : ℝ :=
  advWord p (fun q => A q z) (fun q => V q z)

theorem transportWord_nil (A : Scalars) (V : Vectors) :
    transportWord A V [] =
      A [0] * (fun z => (V [] z).1) + A [1] * (fun z => (V [] z).2) := by
  funext z
  exact advWord_nil _ _

theorem transportWord_append (A : Scalars) (V : Vectors) (p : Word) (i : Fin 2) :
    transportWord A V (p ++ [i]) =
      transportWord (shiftWord i A) V p + transportWord A (shiftWord i V) p := by
  funext z
  exact advWord_append p i _ _

variable {S : ℝ} {A : Scalars} {V : Vectors} {n : ℕ}

theorem transportWord_reg (ha : ∀ p, Reg S true n (A p))
    (hv : ∀ p, Reg S false n (V p)) (p : Word) :
    Reg S true n (transportWord A V p) := by
  induction p using List.reverseRecOn generalizing A V with
  | nil =>
    rw [transportWord_nil]
    exact ((ha [0]).mul (hv []).fst).add ((ha [1]).mul (hv []).snd)
  | append_singleton p i ih =>
    rw [transportWord_append]
    exact (ih (A := shiftWord i A) (fun q => ha (q ++ [i])) hv).add
      (ih (V := shiftWord i V) ha (fun q => hv (q ++ [i])))

theorem transportWord_limit {a : ℕ → Scalars} {v : ℕ → Vectors}
    (ha : ∀ p, TendstoUniformlyOn (fun i => a i p) (A p) atTop (Slab S))
    (hv : ∀ p, TendstoUniformlyOn (fun i => v i p) (V p) atTop (Slab S))
    (hA : ∀ p, R0 S true (A p)) (hV : ∀ p, R0 S false (V p)) (p : Word) :
    TendstoUniformlyOn (fun i => transportWord (a i) (v i) p)
      (transportWord A V p) atTop (Slab S) := by
  induction p using List.reverseRecOn generalizing A V a v with
  | nil =>
    simp only [transportWord_nil]
    let P := ContinuousLinearMap.fst ℝ ℝ ℝ
    let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
    exact (mul_limit (ha [0]) (P.uniformContinuous.comp_tendstoUniformlyOn (hv []))
      (hA [0]) ((hV []).post P)).add
      (mul_limit (ha [1]) (Q.uniformContinuous.comp_tendstoUniformlyOn (hv []))
        (hA [1]) ((hV []).post Q))
  | append_singleton p j ih =>
    simp only [transportWord_append]
    exact (ih (a := fun i => shiftWord j (a i)) (A := shiftWord j A)
      (fun q => ha (q ++ [j])) hv (fun q => hA (q ++ [j])) hV).add
      (ih (v := fun i => shiftWord j (v i)) (V := shiftWord j V)
        ha (fun q => hv (q ++ [j])) hA (fun q => hV (q ++ [j])))

def jetFamily {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ → Point → F) (p : Word) := (J p a).uncurry

theorem Passive.adv_eq {f : Field} {a : Path} {v : Velocity} (h : Passive S f a v)
    (p : Word) (z : Z) (hz : z ∈ Slab S) :
    jet p (PicardJets.adv (a z.1) (v z.1)) z.2 =
      transportWord (jetFamily a) (jetFamily v) p z :=
  jet_adv
    (h.smooth.comp_contDiff (f := fun x : Point => (z.1,x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hz.1,trivial⟩))
    (h.velocitySmooth.comp_contDiff (f := fun x : Point => (z.1,x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hz.1,trivial⟩)) p z.2

/-- This first order system expresses every space-time differential through
spatial words alone. -/
def JetSystem (S : ℝ) (A : Scalars) (V : Vectors) : Prop :=
  ∀ p z, z ∈ Slab S → HasFDerivWithinAt (A p)
    (assemble (-(transportWord A V p z)) (A (0::p) z) (A (1::p) z)) (Slab S) z

theorem Passive.system {f : Field} {a : Path} {v : Velocity} (h : Passive S f a v) :
    JetSystem S (jetFamily a) (jetFamily v) := by
  intro p z hz
  rw [← h.adv_eq p z hz]
  exact h.jet_deriv p hz.1 z.2

/-- A single induction applies both to a prescribed smooth velocity with
bounded derivatives and to the velocity generated by the unknown scalar. -/
theorem JetSystem.reg (h : JetSystem S A V) (h₀ : ∀ p, R0 S true (A p))
    (hc : ∀ m : ℕ, (∀ p, Reg S true m (A p)) → ∀ p, Reg S false m (V p))
    (m : ℕ) : ∀ p, Reg S true m (A p) := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    intro p
    exact ⟨h₀ p, -(transportWord A V p), A (0::p), A (1::p),
      (transportWord_reg ih (hc m ih) p).neg, ih _, ih _, h p⟩

theorem adv_limit {f : Field} {a : ℕ → Path} {v : ℕ → Velocity}
    (hp : ∀ i, Passive S f (a (i+1)) (v i))
    (ha : ∀ p, TendstoUniformlyOn (fun i => (J p (a i)).uncurry) (A p) atTop (Slab S))
    (hv : ∀ p, TendstoUniformlyOn (fun i => (J p (v i)).uncurry) (V p) atTop (Slab S))
    (hA : ∀ p, R0 S true (A p)) (hV : ∀ p, R0 S false (V p)) (p : Word) :
    TendstoUniformlyOn (fun i (z : Z) =>
      -(jet p (PicardJets.adv (a (i+1) z.1) (v i z.1)) z.2))
      (-(transportWord A V p)) atTop (Slab S) := by
  have h := transportWord_limit (a := fun i => jetFamily (a (i+1)))
    (v := fun i => jetFamily (v i)) (fun q => shift_limit (ha q)) hv hA hV p
  exact h.neg.congr (Eventually.of_forall fun i z hz =>
    congrArg Neg.neg ((hp i).adv_eq p z hz).symm)

end Gsqg.Plane.Local
