module

public import Gsqg.EarlyContinuation
public import Gsqg.Kernel

@[expose] public section

/-!
# Reversing the first-strip transport

Reflection in the midpoint exchanges the initial and terminal traces.
Spatial derivatives keep their order and norms. Both the convolution
kernel and the exterior velocity change sign. Time derivatives are
taken within the closed interval, including its endpoints.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Gsqg.FirstSmoothReverse
open EarlyHigher EarlyKernel EarlyTensor EarlyTransport EarlyUnique

variable {T K : ℝ} {n : ℕ}

def clock (t : Time T) : Time T :=
  ⟨T-t,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩

theorem continuous_clock : Continuous (clock (T := T)) := by unfold clock; fun_prop

theorem clock_clock (t : Time T) : clock (clock t) = t :=
  Subtype.ext (sub_sub_cancel T t)

theorem clock_terminal (hT : 0 ≤ T) :
    clock (⟨T,right_mem_Icc.mpr hT⟩ : Time T) = ⟨0,left_mem_Icc.mpr hT⟩ :=
  Subtype.ext (sub_self T)

def rev {E : Type} (w : Domain T → E) (p : Domain T) := w (clock p.1,p.2)

theorem rev_rev {E : Type} (w : Domain T → E) : rev (rev w) = w := by
  funext p
  simp only [rev,clock_clock]

theorem rev_terminal {E : Type} (w : Domain T → E) (hT : 0 ≤ T) (x : Point) :
    rev w (⟨T,right_mem_Icc.mpr hT⟩,x) = w (⟨0,left_mem_Icc.mpr hT⟩,x) := by
  simp only [rev,clock_terminal hT]

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Domain T → E}

theorem bdd (h : BddJet n K u) : BddJet n K (rev u) :=
  EarlyContinuation.reparam continuous_clock h

theorem negative (h : BddJet n K u) : BddJet n K (-u) := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    exact ⟨h.cont.neg,fun p => by simpa only [Pi.neg_apply,norm_neg] using h.bound p,by simp⟩
  | succ n ih =>
    exact BoundJet.succ (D := -Dx u) h.cont.neg
      (fun p => by simpa only [Pi.neg_apply,norm_neg] using h.bound p)
      (fun t x => (h.has t x).neg) (ih h.deriv)

theorem exterior (h : BddJet n K u) : BddJet n K (-rev u) := negative (bdd h)

end Jets

variable {g : Point → Point} {ext : Domain T → Point} {W : ℝ → Point → ℝ}

/-- The autonomous kernel has a constant trajectory in L¹ after reflection. -/
theorem kernel (hg : Integrable g) :
    GoodKernel (S := T) (∫ z, ‖g z‖) (fun _ => -g) := by
  refine ⟨fun _ => hg.neg,fun _ => ?_,continuous_const⟩
  simp only [Pi.neg_apply,norm_neg,le_refl]

def trace (W : ℝ → Point → ℝ) (p : Domain T) := W p.1 p.2

theorem velocity_rev (t : Time T) (x : Point) :
    velocity (fun _ => -g) (-rev ext) (rev (trace (T := T) W)) (t,x) =
      -(Kernel.convolve g (W (clock t)) x + ext (clock t,x)) := by
  change (∫ z, W (clock t) (x-z) • -g z) + -ext (clock t,x) = _
  simp only [smul_neg,integral_neg,Kernel.convolve,neg_add]

set_option maxHeartbeats 600000 in
/-- The time reflection has derivative −1 even when the target is an endpoint. -/
theorem reflect_deriv {a : ℝ} {t : Time T} {x : Point}
    (h : HasDerivWithinAt (fun s => W s x) a (Icc 0 T) (clock t)) :
    HasDerivWithinAt (fun s => read (rev (trace (T := T) W)) s x) (-a) (Icc 0 T) t := by
  have hd : HasDerivWithinAt (fun s => T-s) (-1) (Icc 0 T) t :=
    (hasDerivWithinAt_id t.val (Icc 0 T)).const_sub T
  have hm : MapsTo (fun s => T-s) (Icc 0 T) (Icc 0 T) :=
    fun s hs => (clock (⟨s,hs⟩ : Time T)).property
  change HasDerivWithinAt (fun s => W s x) a (Icc 0 T) (T - t) at h
  have hc := h.comp t.val hd hm
  rw [mul_neg_one] at hc
  refine hc.congr_of_mem ?_ t.property
  intro s hs
  rw [read_at (rev (trace (T := T) W)) (⟨s,hs⟩ : Time T) x]
  rfl

theorem pde
    (hp : ∀ t : Time T, ∀ x, HasDerivWithinAt (fun r => W r x)
      (-(fderiv ℝ (W t) x (Kernel.convolve g (W t) x + ext (t,x)))) (Icc 0 T) t) :
    PDE (fun _ => -g) (-rev ext) (rev (trace (T := T) W)) := by
  intro t x
  rw [velocity_rev,map_neg]
  exact reflect_deriv (t := t) (W := W) (x := x) (hp (clock t) x)

/-- Apply a terminal-value regularity theorem to the existing first-strip
solution and read the result at the original times. -/
theorem forward
    (hT : 0 ≤ T) (hg : Integrable g)
    (he : ∀ n : ℕ, ∃ A, BddJet n A ext)
    (hw : BddJet 1 K (fun p : Domain T => W p.1 p.2))
    (hf : ∀ n : ℕ, ∃ B, BddJet n B (fun p : Domain T => W 0 p.2))
    (hp : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun r => W r x)
      (-(fderiv ℝ (W t) x (Kernel.convolve g (W t) x + ext (t,x)))) (Icc 0 T) t)
    (back : ∀ {k : Time T → Point → Point} {e : Domain T → Point}
      {w : Domain T → ℝ} {M : ℝ}, GoodKernel M k → BddJet 1 K w →
      EarlyUnique.PDE k e w → (∀ n : ℕ, ∃ A : ℝ, BddJet n A e) →
      (∀ n : ℕ, ∃ B : ℝ, BddJet n B
        (fun p : Domain T => w (⟨T,right_mem_Icc.mpr hT⟩,p.2))) →
      ∀ t : Time T, ContDiff ℝ ∞ (fun x => w (t,x))) :
    ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (W t) := by
  have he' (n : ℕ) : ∃ A, BddJet n A (-rev ext) := by
    obtain ⟨A,ha⟩ := he n
    exact ⟨A,exterior ha⟩
  have hf' (n : ℕ) : ∃ B, BddJet n B
      (fun p : Domain T => rev (trace (T := T) W) (⟨T,right_mem_Icc.mpr hT⟩,p.2)) := by
    simp_rw [rev_terminal (trace (T := T) W) hT]
    exact hf n
  have hb := back (kernel hg) (bdd hw) (pde hp) he' hf'
  intro t ht
  have hh := hb (clock (⟨t,ht⟩ : Time T))
  simp only [rev,clock_clock] at hh
  exact hh

end Gsqg.FirstSmoothReverse
