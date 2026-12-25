module

public import Gsqg.EarlyBootstrap
public import Gsqg.EarlyContinuation
public import Gsqg.Partials

@[expose] public section

/-!
# Mixed derivatives and the restart bound in Lemma 5.10

The bootstrap on a tail interval estimates the coordinate derivatives
of W-W_b, whereas the restart construction is in the norm of curried
Fréchet derivatives. Here we connect these norms in both directions,
including the joint regularity needed for measurability in time.
-/

noncomputable section
open Set Module MeasureTheory
namespace Gsqg.EarlyRestart
open EarlyHigher EarlyTensor EarlyTransport EarlyCoordinates Partials
open EarlyKernel (Domain)
open EarlyBootstrap (Jet jetNorm TransportedJet)

variable {T K L A : ℝ} {m n : ℕ} {u v : Domain T → ℝ}

section Mixed
theorem subtract (hu : BddJet n K u) (hv : BddJet n L v) :
    BddJet n (K+L) (fun p => u p - v p) := by
  let P := -(ContinuousLinearMap.id ℝ ℝ)
  have hp : ‖P‖ ≤ 1 := by simp [P]
  have hh := post (A := fun _ => P) continuous_const zero_le_one (fun _ => hp) hv
  rw [one_mul] at hh
  simpa only [sub_eq_add_neg] using! hu.add hh

/-- Evaluation in either coordinate direction has operator norm at most 1. -/
theorem eval_bound (i : Fin 2) :
    ‖ContinuousLinearMap.apply ℝ ℝ (Basis.finTwoProd ℝ i)‖ ≤ 1 := by
  have hi : ‖Basis.finTwoProd ℝ i‖ ≤ 1 := by
    fin_cases i <;> simp [Prod.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro L
  rw [one_mul]
  exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hi)

theorem coord_bdd (hu : BddJet (n+1) K u) (i : Fin 2) :
    BddJet n K (fun p : Domain T => coord i (fun y => u (p.1,y)) p.2) := by
  have h := post (A := fun _ => ContinuousLinearMap.apply ℝ ℝ (Basis.finTwoProd ℝ i))
    continuous_const zero_le_one (fun _ => eval_bound i) hu.deriv
  rw [one_mul] at h
  exact h

theorem iter_bdd {j : ℕ} (hu : BddJet (n+j) K u) (i : Fin 2) :
    BddJet n K (fun p : Domain T => (coord i)^[j] (fun y => u (p.1,y)) p.2) := by
  induction j generalizing n with
  | zero => exact hu
  | succ j ih =>
    rw [show n+(j+1) = n+1+j by omega] at hu
    have hh := coord_bdd (ih hu) i
    simp only [Function.iterate_succ_apply']
    exact hh

theorem mixed_bdd (hu : BddJet m K u) {i j : ℕ} (h : n+i+j ≤ m) :
    BddJet n K (fun p : Domain T => mixed i j (fun y => u (p.1,y)) p.2) :=
  iter_bdd (iter_bdd (EarlySmooth.restrict_order h hu) 1) 0

/-- Every derivative used in the weighted supremum is a genuine
coordinate derivative of the original spatial function. -/
def D (m : ℕ) (u : Domain T → ℝ) (k : Jet m) (s : ℝ) : Field :=
  mixed k.val.1.val k.val.2.val (read u s)

theorem D_at (k : Jet m) (t : Time T) :
    D m u k t = mixed k.val.1.val k.val.2.val (fun x => u (t,x)) := by
  unfold D
  rw [show read u t = _ from funext (read_at u t)]

theorem D_bdd (hu : BddJet m K u) (k : Jet m) :
    BddJet 0 K (fun p : Domain T => D m u k p.1 p.2) := by
  simp_rw [D_at]
  exact mixed_bdd hu (by simpa using k.property)

theorem D_bound (hu : BddJet m K u) (k : Jet m) (s : ℝ) (hs : s ∈ Icc 0 T)
    (x : Point) : |D m u k s x| ≤ K := by
  rw [← Real.norm_eq_abs]
  exact (D_bdd hu k).bound (⟨s,hs⟩,x)

theorem D_measurable (hu : BddJet m K u) (k : Jet m) (x : Point) {a : ℝ} (ha : 0 ≤ a) :
    Measurable (fun s : Icc a T => D m u k s x) := by
  let q : Icc a T → Domain T := fun s => (⟨s.val,ha.trans s.property.1,s.property.2⟩,x)
  have hq : Continuous q := by unfold q; fun_prop
  exact ((D_bdd hu k).cont.comp hq).measurable

theorem D_continuous (hu : BddJet m K u) (k : Jet m) (s : ℝ) (hs : s ∈ Icc 0 T) :
    Continuous (D m u k s) :=
  (D_bdd hu k).cont.comp (continuous_const (y := (⟨s,hs⟩ : Time T)) |>.prodMk continuous_id)

end Mixed

section Hessian

theorem coordinate_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Point →L[ℝ] E} (hA : 0 ≤ A) (h₁ : ‖L (Basis.finTwoProd ℝ 0)‖ ≤ A)
    (h₂ : ‖L (Basis.finTwoProd ℝ 1)‖ ≤ A) : ‖L‖ ≤ 2*A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  have hx : x.1 • Basis.finTwoProd ℝ 0 + x.2 • Basis.finTwoProd ℝ 1 = x := by
    ext <;> simp
  have he : L x = x.1 • L (Basis.finTwoProd ℝ 0) + x.2 • L (Basis.finTwoProd ℝ 1) := by
    rw [← map_smul L,← map_smul L,← map_add,hx]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le x) h₁ (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le x) h₂ (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- The true second derivative, evaluated on two coordinate directions,
is the corresponding successive coordinate derivative. -/
theorem second_entry (hu : BddJet 2 K u) (t : Time T) (x : Point) (i j : Fin 2) :
    coord i (coord j (fun y => u (t,y))) x =
      Dx (Dx u) (t,x) (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y => u (t,y))) x :=
    (hu.deriv.has t x).differentiableAt
  unfold coord
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [Dx]

theorem hessian_bound (hu : BddJet 2 K u) (t : Time T) (x : Point) (hA : 0 ≤ A)
    (h : ∀ i j : ℕ, i+j ≤ 2 → |mixed i j (fun y => u (t,y)) x| ≤ A) :
    ‖Dx (Dx u) (t,x)‖ ≤ 4*A := by
  have hh : ContDiff ℝ 2 (fun y => u (t,y)) := by simpa using hu.slice t
  have he : Dx (Dx u) (t,x) (Basis.finTwoProd ℝ 1) (Basis.finTwoProd ℝ 0) =
      Dx (Dx u) (t,x) (Basis.finTwoProd ℝ 0) (Basis.finTwoProd ℝ 1) :=
    hh.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _
  rw [show 4*A = 2*(2*A) by ring]
  refine coordinate_bound (by positivity) (coordinate_bound hA ?_ ?_)
    (coordinate_bound hA ?_ ?_)
  · rw [← second_entry hu, Real.norm_eq_abs]
    exact h 2 0 (by norm_num)
  · rw [← second_entry hu, Real.norm_eq_abs]
    exact h 1 1 (by norm_num)
  · rw [he,← second_entry hu, Real.norm_eq_abs]
    exact h 1 1 (by norm_num)
  · rw [← second_entry hu, Real.norm_eq_abs]
    exact h 0 2 (by norm_num)

theorem jet_two (hu : BddJet 2 K u) (hA : 0 ≤ A)
    (h : ∀ (t : Time T) (x : Point) (i j : ℕ), i+j ≤ 2 →
      |mixed i j (fun y => u (t,y)) x| ≤ A) : BddJet 2 (4*A) u := by
  refine BoundJet.succ hu.cont ?_ hu.has (BoundJet.succ hu.deriv.cont ?_ hu.deriv.has ?_)
  · rintro ⟨t,x⟩
    rw [Real.norm_eq_abs]
    exact (show |u (t,x)| ≤ A from h t x 0 0 (by norm_num)).trans (by linarith)
  · rintro ⟨t,x⟩
    refine le_trans (coordinate_bound hA ?_ ?_) (by linarith)
    · rw [Real.norm_eq_abs]
      exact h t x 1 0 (by norm_num)
    · rw [Real.norm_eq_abs]
      exact h t x 0 1 (by norm_num)
  · rw [BoundJet]
    exact ⟨hu.deriv.deriv.cont,fun p => hessian_bound hu p.1 p.2 hA (h p.1 p.2),by simp⟩

end Hessian

open EarlyContinuation

section Restart
variable {R : RHS T} {f : Point → ℝ} {b w : Domain T → ℝ}

theorem slice_two (hu : BddJet (n+2) K u) (hA : 0 ≤ A)
    (t : Time T) (h : ∀ (k : Jet (n+2)) x, |D (n+2) u k t x| ≤ A) :
    BddJet 2 (4*A) (fun p : Domain T => u (t,p.2)) := by
  have hl : 2 ≤ n+2 := by omega
  have hh := reparam (S := T) (F := fun _ => t) continuous_const
    (EarlySmooth.restrict_order hl hu)
  refine jet_two hh hA ?_
  intro s x i j hij
  let k : Jet (n+2) := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),by dsimp; omega⟩
  have h₀ := h k x
  rw [D_at] at h₀
  exact h₀

/-- The background is added back only after estimating the difference.
The C² norm for restarting is uniform over all already constructed tails. -/
theorem restart_of_partial (hb : BddJet (n+2) L b) (hA : 0 ≤ A)
    (h : ∀ (t : Time T) (w : Domain T → ℝ), Tail (n+2) R f t w →
      ∀ (k : Jet (n+2)) x, |D (n+2) (fun p => w p - b p) k t x| ≤ A) :
    RestartBound (n+2) (4*A+L) R f := by
  intro t w hw
  obtain ⟨C,hC⟩ := hw.bounded
  have hs := slice_two (subtract hC hb) hA t (h t w hw)
  have hl : 2 ≤ n+2 := by omega
  have hh := reparam (S := T) (F := fun _ => t) continuous_const
    (EarlySmooth.restrict_order hl hb)
  simpa only [sub_add_cancel] using hs.add hh

end Restart

section Bootstrap

/-- Data of the scalar bootstrap on a tail. The continuity and uniform
boundedness of the actual mixed derivatives are consequences of the
spatial jet bounds and need not be assumed here. -/
structure Estimates (m : ℕ) (T N Q E a : ℝ)
    (p P α₁ α₂ δ : ℝ → ℝ) (s : Time T) (u : Domain T → ℝ) : Prop where
  large : 1 ≤ N
  pcont : ContinuousOn p (Icc s.val T)
  ppos : ∀ t ∈ Icc s.val T, 0 < p t
  peak : ∀ t ∈ Icc s.val T, 1 ≤ P t
  inv : ∀ t ∈ Icc s.val T, (p t)⁻¹ ≤ P t
  anti : AntitoneOn P (Icc s.val T)
  scale : 4 ≤ Q
  pos : 0 < a
  small : a * E ≤ 1 / 16
  int₁ : IntervalIntegrable α₁ volume s.val T
  int₂ : IntervalIntegrable α₂ volume s.val T
  nonneg₁ : ∀ t ∈ Icc s.val T, 0 ≤ α₁ t
  nonneg₂ : ∀ t ∈ Icc s.val T, 0 ≤ α₂ t
  mass₁ : (∫ t in s.val..T, α₁ t) ≤ Q⁻¹
  mass₂ : (∫ t in s.val..T, α₂ t) ≤ E
  source : IntervalIntegrable δ volume s.val T
  nonneg : ∀ t ∈ Icc s.val T, 0 ≤ δ t
  terminal : jetNorm N p P (D m u) T + (∫ t in s.val..T, δ t) ≤ a
  commutator : ∃ H : Jet m → ℝ → Point → ℝ, TransportedJet p (D m u) H s.val T ∧
    ∀ k t, t ∈ Icc s.val T → ∀ x,
      ((N * P t) ^ k.val.2.val)⁻¹ * |H k t x| ≤
      δ t + (α₁ t + α₂ t * jetNorm N p P (D m u) t) * jetNorm N p P (D m u) t

variable {N Q E a : ℝ} {p P α₁ α₂ δ : ℝ → ℝ} {s : Time T}

theorem Estimates.bound (h : Estimates m T N Q E a p P α₁ α₂ δ s u)
    (hu : BddJet m K u) :
    ∀ t ∈ Icc s.val T, jetNorm N p P (D m u) t < 2*a ∧
      ∀ k x, |D m u k t x| ≤ 2*a*(N*P t)^m := by
  obtain ⟨H,hH,hR⟩ := h.commutator
  have hK := (norm_nonneg _).trans (hu.bound (s,0))
  have hsub : Icc s.val T ⊆ Icc 0 T := Icc_subset_Icc s.property.1 le_rfl
  exact EarlyBootstrap.early_estimate_of_transport s.property.2 h.large h.pcont h.ppos
    h.peak h.inv h.anti (fun k x => D_measurable hu k x s.property.1)
    (fun k t ht => D_continuous hu k t (hsub ht)) hK
    (fun k t ht => D_bound hu k t (hsub ht))
    h.scale h.pos h.small h.int₁ h.int₂ h.nonneg₁ h.nonneg₂ h.mass₁ h.mass₂ h.source
    h.nonneg h.terminal hH hR

end Bootstrap

section Global

/-- Uniform constants for the weighted bootstrap. The commutator,
source and weights themselves may depend on the interval. -/
def UniformEstimates (m : ℕ) (A : ℝ) (R : RHS T) (f : Point → ℝ)
    (b : Domain T → ℝ) : Prop :=
  ∀ (s : Time T) (w : Domain T → ℝ), Tail m R f s w →
    ∃ N Q E a p P α₁ α₂ δ,
      Estimates m T N Q E a p P α₁ α₂ δ s (fun p => w p - b p) ∧
      ∀ t ∈ Icc s.val T, 2*a*(N*P t)^m ≤ A

variable {R : RHS T} {f : Point → ℝ} {b : Domain T → ℝ}

theorem UniformEstimates.partial_bound (h : UniformEstimates m A R f b)
    (hb : BddJet m L b) {s : Time T} {w : Domain T → ℝ} (hw : Tail m R f s w)
    (t : Time T) (ht : s.val ≤ t.val) (k : Jet m) (x : Point) :
    |D m (fun p => w p - b p) k t x| ≤ A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,hA⟩ := h s w hw
  obtain ⟨_,hh⟩ := hw.bounded
  have hi : t.val ∈ Icc s.val T := ⟨ht,t.property.2⟩
  exact ((hu.bound (subtract hh hb) t hi).2 k x).trans (hA t hi)

theorem UniformEstimates.restart (h : UniformEstimates (n+2) A R f b)
    (hb : BddJet (n+2) L b) (hA : 0 ≤ A) : RestartBound (n+2) (4*A+L) R f :=
  restart_of_partial hb hA (fun t _ hw => h.partial_bound hb hw t le_rfl)

open EarlyChain
variable {lam ν χ r : ℝ → ℝ} {V : Domain T → Point}
    {α d B C : ℝ} {ρ : ℝ → ℝ}

/-- The finite-order existence and small-error conclusion of st:early
from the transport estimates on arbitrary tails. In particular neither
a solution nor a uniform bound on an unknown solution is an input. -/
theorem from_estimates (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hx : BddJet (n+2) B V) (hf : BddJet (n+2) C (fun p : Domain T => f p.2))
    (hb : BddJet (n+2) L b)
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hp : ∀ t : Time T, 0 < lam t)
    (hr : ContinuousOn r (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0)
    (h : UniformEstimates (n+2) A (rhs
      (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V) f b) :
    ∃ w : Domain T → ℝ, (∃ D', BddJet (n+2) D' w) ∧
      (∀ x, w (⟨T,right_mem_Icc.mpr hT⟩,x) = f x) ∧
      Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V w ∧
      (∀ (t : Time T) (i j : ℕ), i+j ≤ n+2 → ∀ x,
        |mixed i j (fun y => w (t,y) - b (t,y)) x| ≤ A) ∧
      ∀ {z : Domain T → ℝ} {P : ℝ}, BddJet 1 P z →
        (∀ x, z (⟨T,right_mem_Icc.mpr hT⟩,x) = f x) →
        Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V z → z = w := by
  obtain ⟨w,hw,ht,he,huniq⟩ := continue_gsqg hT (by positivity : 0 ≤ 4*A+L)
    hB hx hf ha hp hr hν hα h1 hd c₀ hρ hs (h.restart hb hA)
  refine ⟨w,hw,ht,he,?_,huniq⟩
  intro t i j hij x
  let k : Jet (n+2) := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),by dsimp; omega⟩
  let t₀ : Time T := ⟨0,left_mem_Icc.mpr hT⟩
  have hh := h.partial_bound hb (s := t₀) (w := w) ⟨hw,ht,fun t _ => he t⟩ t t.property.1 k x
  rw [D_at] at hh
  exact hh

end Global
end Gsqg.EarlyRestart
