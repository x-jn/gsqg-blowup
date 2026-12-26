module

public import Gsqg.Plane.Local.Equation
public import Gsqg.Plane.Local.Velocity
public import Gsqg.Plane.Local.Package
public import Gsqg.Plane.Local.Picard

/-!
# Iteration on the whole spatial plane

An arbitrary positive time slab is admissible for a single frozen
transport equation. The smallness restriction enters when obtaining
estimates uniform in the number of steps.
-/

@[expose] public section
noncomputable section

open Set Filter Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

def fieldOf (α : ℝ) (a : Path) : Velocity := fun t => K α (a t)

def Rapid (S : ℝ) (a : Path) : Prop := ∀ n, Reg S true n a.uncurry

variable {α C S M : ℝ} {a b : Path} {f : Data}

theorem Rapid.smooth (h : Rapid S a) (hS : 0 < S) :
    ContDiffOn ℝ ∞ a.uncurry (Slab S) :=
  contDiffOn_infty.mpr fun n => (h n).contDiffOn hS

theorem Rapid.words (h : Rapid S a) (p : Word) :
    R0 S true (J p a).uncurry := (reg_jet h p 0).base

theorem Rapid.velocity (h : Rapid S a) (ha : 0 < α) (hb : α < 1) :
    ∀ n, Reg S false n (fieldOf α a).uncurry := fun n => (h n).kv ha hb

theorem Rapid.initial (S : ℝ) (f : Data) : Rapid S (fun _ => pull f) :=
  reg_pull S f []

/-- A frozen step with the exact convolution field. -/
theorem exists_step (ha : 0 < α) (hb : α < 1) (hC : 0 ≤ C) (ho : OperatorBound α C)
    (hS : 0 < S) (f : Data) (h : Rapid S a) :
    ∃ b, Rapid S b ∧ Step C S (pull f) a b (fieldOf α a) := by
  have hv := h.velocity ha hb
  have hu : ContDiffOn ℝ ∞ (fieldOf α a).uncurry (Slab S) :=
    contDiffOn_infty.mpr fun n => (hv n).contDiffOn hS
  obtain ⟨M,hM⟩ := (hv 1).bounded
  obtain ⟨b,hb'⟩ := passive hS (smooth_pull f) hu hM
  have step : Step C S (pull f) a b (fieldOf α a) := by
    refine ⟨hb', ?_, M, hM⟩
    intro t ht p A hA hB x
    rw [fieldOf, jet_KV ha hb h p ht]
    exact ho _ A ((h.words p).input ht).1 hA hB x

  have h₀ (p : Word) : R0 S true (J p b).uncurry := by
    refine ⟨(hb'.jet_smooth p).continuousOn, fun k _ => ?_⟩
    obtain ⟨D,hD,hd⟩ := step.frozen_jets hC (pull_bound f)
      (atMost_of_rapid h.words 2) k p.length
    exact ⟨D, hD, fun z hz => hd z.1 hz.1 p le_rfl z.2⟩
  refine ⟨b, fun n => ?_, step⟩
  exact hb'.system.reg h₀ (fun m _ p => reg_jet hv p m) n []

/-- Start from the static datum and restore the assumptions of the
frozen step after each application. -/
theorem exists_iteration (ha : 0 < α) (hb : α < 1) (hC : 0 ≤ C)
    (ho : OperatorBound α C) (hS : 0 < S) (f : Data) :
    ∃ w : ℕ → Path, (∀ i, Rapid S (w i)) ∧ (∀ t ∈ Icc 0 S, w 0 t = pull f) ∧
      ∀ i, Step C S (pull f) (w i) (w (i+1)) (fieldOf α (w i)) := by
  let R := {a : Path // Rapid S a}
  have next_step (a : R) : ∃ b : R, Step C S (pull f) a b (fieldOf α a) := by
    obtain ⟨b,hr,hs⟩ := exists_step ha hb hC ho hS f a.property
    exact ⟨⟨b,hr⟩,hs⟩
  choose next hn using next_step
  let start : R := ⟨fun _ => pull f, Rapid.initial S f⟩
  let seq : ℕ → R := fun i => next^[i] start
  refine ⟨fun i => (seq i).val,fun i => (seq i).property,fun _ _ => rfl,fun i => ?_⟩
  have hi : seq (i+1) = next (seq i) := Function.iterate_succ_apply' next i start
  change Step C S (pull f) (seq i).val (seq (i+1)).val (fieldOf α (seq i).val)
  rw [hi]
  exact hn (seq i)

/-- The same kernel estimate controls two different transported scalars. -/
theorem velocity_difference (ha : 0 < α) (hb : α < 1) (ho : OperatorBound α C)
    (h : Rapid S a) (h' : Rapid S b) {t : ℝ} (ht : t ∈ Icc 0 S)
    (A : ℝ) (hA : 0 ≤ A) (hd : ∀ y, W 2 y * |a t y - b t y| ≤ A) (x : Point) :
    ‖fieldOf α a t x - fieldOf α b t x‖ ≤ C * A := by
  have h₁ : BddInput (a t) := (h 0).base.input ht
  have h₂ : BddInput (b t) := (h' 0).base.input ht
  have h₃ := ho (a t - b t) A (h₁.sub h₂).1 hA hd x
  rw [K_sub ha hb h₁ h₂] at h₃
  exact h₃

variable {w : ℕ → Path}

theorem convergent_iteration (ha : 0 < α) (hb : α < 1)
    (hC : 0 ≤ C) (ho : OperatorBound α C) (hM : 0 ≤ M)
    (hS : S ≤ duration C M) (hg : AtMost 2 1 (pull f) M)
    (hr : ∀ i, Rapid S (w i)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = pull f)
    (h : ∀ i, Step C S (pull f) (w i) (w (i+1)) (fieldOf α (w i))) :
    ∃ A : Scalars, (∀ p, R0 S true (A p)) ∧ ∀ p k,
      TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
        (fun z => W k z.2 * A p z) atTop (Slab S) := by
  have hp := (h 0).positive
  have hc := uniformCauchy hC hM hS hg h h0
    (fun i j _ ht => velocity_difference ha hb ho (hr i) (hr j) ht)
  have hu := uniform_jets hC hM hS hg (pull_bound f) h h0
  have hs (i t) (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (w i t) :=
    ((hr i).smooth hp).comp_contDiff (f := fun x : Point => (t,x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  obtain ⟨A,hA⟩ := weighted_jet_limit hc hs hu
  exact ⟨A, weighted_limit_rapid hA (fun i p => ((hr i).words p).1) hu, hA⟩

/-- Passing through the lag in the velocities. The full differential of
the limit is first identified from spatial words and a continuous right
hand side. All higher time derivatives then follow by induction. -/
theorem solution_limit (ha : 0 < α) (hb : α < 1)
    (hr : ∀ i, Rapid S (w i))
    (h : ∀ i, Passive S (pull f) (w (i+1)) (fieldOf α (w i)))
    {A : Scalars} (h₀ : ∀ p, R0 S true (A p))
    (hA : ∀ p k, TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
      (fun z => W k z.2 * A p z) atTop (Slab S)) :
    ExistsThrough α f S := by
  let V : Vectors := fun p => KV α (A p)
  have hV (p) : R0 S false (V p) := (h₀ p).kv ha hb
  have hv (p) : TendstoUniformlyOn (fun i => (J p (fieldOf α (w i))).uncurry)
      (V p) atTop (Slab S) := by
    have ht := kv_limit ha hb (a := fun i => (J p (w i)).uncurry)
      (hA p 2) (fun i => (hr i).words p) (h₀ p)
    refine ht.congr (Eventually.of_forall fun i z hz => ?_)
    exact (congrFun (jet_KV ha hb (hr i) p hz.1) z.2).symm
  have hl := unweighted_jet_limit hA
  have ht := adv_limit h hl hv h₀ hV
  have he : JetSystem S A V :=
    passive_jet_limit (b := fun p => -(transportWord A V p)) h hl ht
  have hh : ∀ n, Reg S true n (A []) :=
    fun n => he.reg h₀ (fun _ hq p => (hq p).kv ha hb) n []
  let a : Path := fun t x => A [] (t,x)
  have hr' : Rapid S a := hh
  have hs : Passive S (pull f) a (fieldOf α a) :=
    passive_limit (u := fieldOf α a) (b := fun p => -(transportWord A V p)) h hl ht
      (fun z hz => (hv []).tendsto_at hz) hh (hr'.velocity ha hb)
  exact package ha hb hs hr'.words

end Gsqg.Plane.Local
