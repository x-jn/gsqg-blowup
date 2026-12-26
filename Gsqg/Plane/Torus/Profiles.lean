module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Plane.Torus.Correct
public import Gsqg.Plane.Insertion.Trials

/-!
# Uniform bounds on the corrected profiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

open Insertion

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {α R δ s ε r κ N B : ℝ} {A : X → Data} {e : Bool}

private def height (q : Data) : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 q + SchwartzMap.seminorm ℝ 0 1 q + SchwartzMap.seminorm ℝ 0 2 q

private theorem height_continuous : Continuous height := by
  unfold height
  fun_prop

private theorem jet_height (q : Data) (i : ℕ) (hi : i ≤ 2) :
    SchwartzMap.seminorm ℝ 0 i q ≤ height q := by
  have h (j) : 0 ≤ SchwartzMap.seminorm ℝ 0 j q := apply_nonneg _ _
  unfold height
  interval_cases i <;> linarith [h 0,h 1,h 2]

theorem uniform_height (hu : α < 1) (hN : 1 ≤ N) (hr : 0 < R)
    (f : Data) (hc : Continuous A) (Q : Data →L[ℝ] Data) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : X, ∀ i : ℕ, i ≤ 2 →
      SchwartzMap.seminorm ℝ 0 i (Q (raw α N hr f δ (A x))) ≤ B := by
  obtain ⟨M,hM⟩ := (isCompact_range hc).exists_bound_of_continuousOn
    (height_continuous.comp Q.continuous).continuousOn
  have ht := (height_continuous.comp Q.continuous).tendsto 0
  have hh : height (Q 0) = 0 := by simp [height]
  simp only [Function.comp_apply,hh] at ht
  have hlim := ht.comp (flatten_zero hu hN (cutoff hr) f)
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with δ hδ
  intro x i hi
  have hz := (jet_height (Q (flatten α N (cutoff hr) f δ)) i hi).trans hδ.le
  have hb := (jet_height (Q (A x)) i hi).trans
    ((le_abs_self _).trans ((hM _ (mem_range_self x)).trans (le_max_left M 0)))
  unfold raw
  rw [map_sub]
  refine le_trans ?_ (add_le_add hb hz)
  simpa only [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add
    (SchwartzMap.seminorm ℝ 0 i) (Q (A x)) (-Q (flatten α N (cutoff hr) f δ))

structure Profile (e : Bool) (F : Finset Mode) (R S ε B : ℝ) (u q : Data) : Prop where
  parity : Parity e q
  support : ∀ y : E, S < ‖y‖ → q y = 0
  jets : ∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B
  lines : ∀ k ∈ F, ∀ δ : ℝ, Plane.fourier q (δ • L ((k.1 : ℝ), (k.2 : ℝ))) = 0
  correction_support : ∀ y : E, S < ‖y‖ → (q-u : Data) y = 0
  correction_zero : ∀ y : E, ‖y‖ ≤ 5*R → (q-u : Data) y = 0
  correction_jets : ∀ i : ℕ, i ≤ 1 → ∀ y : E,
    ‖iteratedFDeriv ℝ i ((q-u : Data) : E → ℝ) y‖ ≤ ε

/-- Fix the angular directions and the correction before taking the
length small. All members of the compact family have the same support
and derivative bounds. -/
theorem profiles (hu : α < 1) (hN : 1 ≤ N) (hr : 0 < R) (he : 0 < ε)
    {f : Data} (hf : Parity e f) (hc : Continuous A) (hp : ∀ x, Parity e (A x))
    (hs : ∀ x y, A x y ≠ 0 → ‖y‖ ≤ R/8) (F : Finset Mode) :
    ∃ S B : ℝ, 10*R ≤ S ∧ 0 < B ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ Q : X → Data, Continuous Q ∧
        ∀ x, Profile e F R S ε B (raw α N hr f δ (A x)) (Q x) := by
  obtain ⟨M,hM,hm⟩ := uniform_height hu hN hr f hc (ContinuousLinearMap.id ℝ Data)
  obtain ⟨S,hS,L',hL,H⟩ := correction F (by positivity : 0 < 10*R) (div_pos he hM)
  obtain ⟨B,hB,hb⟩ := uniform_height hu hN hr f hc L'
  refine ⟨S,B,hS,hB,?_⟩
  filter_upwards [hm,hb,self_mem_nhdsWithin] with δ hmδ hbδ hd
  have hd' : 0 < δ := hd
  let U := fun x => raw α N hr f δ (A x)
  have hU : Continuous U := hc.sub continuous_const
  refine ⟨fun x => L' (U x), L'.continuous.comp hU, ?_⟩
  intro x
  have hu' : ∀ y, 10*R < ‖y‖ → U x y = 0 := by
    refine raw_support α N hr f hd' ?_
    intro y hy
    by_contra hn
    linarith only [hs x y hn,hy,hr]
  obtain ⟨hx,hz,hj,hf'⟩ := H (U x) hu'
  refine ⟨?_,hx,hbδ x,hf',?_,?_,?_⟩
  · intro h
    apply hL
    refine central_sub (hp x h) ?_
    rw [flatten_pos hd']
    exact window_central (cutoff_central hr) (bg_central α (one_pos.trans_le hN) hd' (hf h))
  · intro y hy
    exact sub_eq_zero.mpr ((hx y hy).trans (hu' y (hS.trans_lt hy)).symm)
  · intro y hy
    exact sub_eq_zero.mpr (hz y (by linarith only [hy,hr]))
  · intro i hi y
    exact (hj i y).trans ((mul_le_mul_of_nonneg_left (hmδ x i (by omega))
      (div_pos he hM).le).trans (div_mul_cancel₀ ε hM.ne').le)

end Gsqg.Plane.Torus
