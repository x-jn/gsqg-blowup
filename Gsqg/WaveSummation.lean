module

public import Gsqg.WaveBootstrap
public import Gsqg.WaveMarked
public import Gsqg.WaveEndpoint
public import Gsqg.WaveMultilinear
public import Gsqg.WaveHigh

@[expose] public section

/-!
# Summation of the wave equation at the common radius (nl:wave)

Here the formal degree, the Fourier frequency and the arity are three
separate indices. Absolute convergence of the full array allows one
grouping by degree for the recursion and another by arity for the
nonlinear operator of the summed wave.
-/

noncomputable section
namespace Gsqg.WaveSummation
open Finset Filter WaveCoefficients WaveBootstrap
open scoped Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product of a formal degree tuple and a modal frequency tuple. -/
abbrev Pair (i : ℕ) := (Fin i → ℕ) × (Fin i → ℤ)

abbrev Index := Σ i : ℕ, Pair i

def degree (p : Index) := ∑ j, p.2.1 j

def joint (w : ℤ → ℝ) (Z : Coeff E) (r : ℝ) (p : ℕ × ℤ) :=
  r^p.1 * (w p.2 * ‖Z p.1 p.2‖)

def series (Z : Coeff E) (r : ℝ) (k : ℤ) := ∑' n : ℕ, r^n • Z n k

def entry (M : Atoms E) (Z : Coeff E) (r : ℝ) (k : ℤ) (p : Index) :=
  if 2 ≤ p.1 ∧ ∑ j, p.2.2 j = k then
    r^(degree p) • M p.1 p.2.2 (fun j => Z (p.2.1 j) (p.2.2 j))
  else 0

variable {M : Atoms E} {w : ℤ → ℝ} {C r : ℝ} {Z : Coeff E} {i : ℕ}

/-- Any finite set of tuples lies in the box of its coordinate projections.
No convergence assertion is needed in expanding this finite product. -/
theorem finite_product {g : ℕ × ℤ → ℝ} (hg : 0 ≤ g) (hs : Summable g)
    (s : Finset (Pair i)) :
    (∑ p ∈ s, ∏ j, g (p.1 j,p.2 j)) ≤ (∑' u, g u)^i := by
  let f : Pair i → Fin i → ℕ × ℤ := fun p j => (p.1 j,p.2 j)
  have hf : Function.Injective f := by
    intro p q h
    exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
      (funext fun j => congrArg Prod.snd (congrFun h j))
  let A := fun j => s.image (fun p => f p j)
  calc
    _ ≤ ∑ t ∈ Fintype.piFinset A, ∏ j, g (t j) := by
      apply Finset.sum_le_sum_of_injOn f hf.injOn
      · intro t ht
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
        exact Fintype.mem_piFinset.mpr fun j => mem_image_of_mem (fun q => f q j) hp
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => prod_nonneg fun _ _ => hg _
    _ = ∏ j, ∑ t ∈ A j, g t := (Finset.prod_univ_sum A (fun _ => g)).symm
    _ ≤ ∏ _j : Fin i, ∑' t, g t := Finset.prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => hg _) (fun j _ => hs.sum_le_tsum _ (fun _ _ => hg _))
    _ = _ := by simp

omit [NormedSpace ℝ E] in
theorem joint_nonneg (Z : Coeff E) (hw : ∀ k, 1 ≤ w k) (hr : 0 ≤ r) :
    0 ≤ joint w Z r :=
  fun _ => mul_nonneg (pow_nonneg hr _) (mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _))

theorem entry_bound (hw : ∀ k, 1 ≤ w k) (hb : AtomBound w C M)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (Z : Coeff E) (k : ℤ) (p : Pair i) :
    ‖entry M Z r k ⟨i,p⟩‖ ≤ C * ((i:ℝ)^2 * 8^i) * ∏ j, joint w Z r (p.1 j,p.2 j) := by
  unfold entry
  split
  · rename_i h
    have hh := hb.estimate i h.1 p.2 (fun j => Z (p.1 j) (p.2 j))
    rw [Finset.prod_mul_distrib] at hh
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)]
    simp only [degree, joint, Finset.prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [mul_left_comm (C * _)]
    exact mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (norm_nonneg _) (hw _)).trans hh) (pow_nonneg hr _)
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => joint_nonneg Z hw hr _)

/-- Absolute convergence over arity, all input degrees and all input
frequencies. The radius restriction includes equality. -/
theorem absolute (hw : ∀ k, 1 ≤ w k) (hb : AtomBound w C M)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hs : Summable (joint w Z r))
    (hsmall : (∑' p, joint w Z r p) ≤ 1/32) (k : ℤ) :
    Summable (fun p => ‖entry M Z r k p‖) := by
  have hg := joint_nonneg Z hw hr
  let x := ∑' p, joint w Z r p
  have hx : 0 ≤ x := tsum_nonneg hg
  have hgeom : Summable (fun i : ℕ => C * ((i:ℝ)^2 * 8^i) * x^i) := by
    have h : ‖8*x‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      change x ≤ 1/32 at hsmall
      linarith
    refine ((summable_pow_mul_geometric_of_norm_lt_one 2 h).mul_left C).congr ?_
    intro i
    rw [mul_pow]
    ring
  have hu (i : ℕ) (s : Finset (Pair i)) :
      ∑ p ∈ s, ‖entry M Z r k ⟨i,p⟩‖ ≤ C * ((i:ℝ)^2 * 8^i) * x^i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_product hg hs s) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun p _ => entry_bound hw hb hC hr Z k p
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  exact ⟨fun i => summable_of_sum_le (fun _ => norm_nonneg _) (hu i),
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun i => Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (hu i)) hgeom⟩

/-- Cartesian degree boxes exhaust all finite sets of tuples. -/
theorem boxes (i : ℕ) :
    Tendsto (fun N : ℕ => Fintype.piFinset (fun _ : Fin i => range N)) atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup (fun d => univ.sup d) + 1)] with N hN
  intro d hd
  exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr
    (lt_of_le_of_lt ((Finset.le_sup (f := d) (mem_univ j)).trans
      (Finset.le_sup (f := fun u => univ.sup u) hd)) hN)

/-- Evaluate the sum over all degrees at one fixed tuple of modes. -/
theorem multilinear_tsum (f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) E)
    (g : Fin i → ℕ → E) (hs : ∀ j, Summable (g j))
    (ht : Summable (fun d : Fin i → ℕ => f (fun j => g j (d j)))) :
    (∑' d : Fin i → ℕ, f (fun j => g j (d j))) = f (fun j => ∑' n, g j n) := by
  have hu : Tendsto (fun N : ℕ => fun j => ∑ n ∈ range N, g j n)
      atTop (𝓝 (fun j => ∑' n, g j n)) :=
    tendsto_pi_nhds.mpr fun j => (hs j).hasSum.tendsto_sum_nat
  have hv := (f.coe_continuous.tendsto _).comp hu
  simp only [Function.comp_def, ContinuousMultilinearMap.map_sum_finset] at hv
  exact tendsto_nhds_unique (ht.hasSum.comp (boxes i)) hv

variable [CompleteSpace E] {k : ℤ}

def expansion (M : Atoms E) (u : ℤ → E) (k : ℤ) (i : ℕ) : E :=
  if 2 ≤ i then atomic M i (fun _ => u) k else 0

/-- First sum by arity. Continuity and multilinearity are used on
Cartesian finite degree boxes for a fixed tuple of frequencies. -/
theorem expansion_eq (ht : ∀ i, 2 ≤ i → ∀ t : Fin i → ℤ,
      ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) E, ∀ u, f u = M i t u)
    (hz : ∀ a, Summable (fun n : ℕ => r^n • Z n a))
    (hs : Summable (entry M Z r k)) (i : ℕ) :
    expansion M (series Z r) k i = ∑' p : Pair i, entry M Z r k ⟨i,p⟩ := by
  have hi := hs.sigma_factor i
  rw [hi.tsum_prod, expansion]
  by_cases h : 2 ≤ i
  swap
  · simp [entry,h]
  rw [ite_eq_left h, atomic]
  have hu : Summable (Function.uncurry
      (fun (d : Fin i → ℕ) (t : Fin i → ℤ) => entry M Z r k ⟨i,d,t⟩)) := hi
  rw [← hu.tsum_comm]
  apply tsum_congr
  intro t
  by_cases hk : ∑ j, t j = k
  swap
  · simp [entry,hk]
  obtain ⟨f,hf⟩ := ht i h t
  let g := fun (j : Fin i) (n : ℕ) => r^n • Z n (t j)
  have he (d : Fin i → ℕ) :
      f (fun j => g j (d j)) = entry M Z r k ⟨i,d,t⟩ := by
    unfold g
    rw [ContinuousMultilinearMap.map_smul_univ, prod_pow_eq_pow_sum, hf]
    simp only [entry,h,hk,and_self,ite_true,degree]
  have hg : Summable (fun d : Fin i → ℕ => f (fun j => g j (d j))) :=
    (hi.prod_symm.prod_factor t).congr fun d => (he d).symm
  rw [ite_eq_left hk, ← hf, ← tsum_congr he]
  exact (multilinear_tsum f g (fun j => hz (t j)) hg).symm

theorem by_arity (ht : ∀ i, 2 ≤ i → ∀ t : Fin i → ℤ,
      ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) E, ∀ u, f u = M i t u)
    (hz : ∀ a, Summable (fun n : ℕ => r^n • Z n a))
    (hs : Summable (entry M Z r k)) :
    HasSum (expansion M (series Z r) k) (∑' p, entry M Z r k p) := by
  rw [hs.tsum_sigma]
  exact hs.sigma.hasSum.congr_fun (expansion_eq ht hz hs)

def mask (M : Atoms E) (Z : Coeff E) (r : ℝ) (k : ℤ) (n : ℕ) (p : Index) :=
  if degree p = n then entry M Z r k p else 0

omit [CompleteSpace E] in
/-- A nonzero summand has all positive input degrees. Consequently
every input degree lies strictly below the sum. -/
theorem support (hz : Z 0 = 0) (hb : AtomBound w C M)
    {d : Fin i → ℕ} {t : Fin i → ℤ} {n : ℕ}
    (hn : mask M Z r k n ⟨i,d,t⟩ ≠ 0) :
    i ∈ Icc 2 n ∧ ∃ ν ∈ parts n i, (fun j => (ν j).val) = d := by
  have hs : degree ⟨i,d,t⟩ = n := by
    by_contra hf
    simp [mask,hf] at hn
  have hi : 2 ≤ i := by
    by_contra hf
    simp [mask,entry,hf] at hn
  have hp (j : Fin i) : 0 < d j := by
    by_contra! he
    have hj : d j = 0 := by omega
    have he' := hb.zero i hi t (fun j => Z (d j) (t j))
      (by exact ⟨j, by simp [hj,hz]⟩)
    simp [mask,entry,he'] at hn
  obtain ⟨ν,⟨hν,hv⟩,_⟩ := WaveMarked.complete hi d hp hs
  exact ⟨mem_Icc.mpr ⟨hi, WaveMarked.arity_le hν⟩, ν, hν, funext hv⟩

/-- At a single degree this is exactly the finite coefficient Qₙ,
including the possibly nonzero output at frequency zero. -/
theorem masked_sum (hz : Z 0 = 0) (hb : AtomBound w C M) (n : ℕ)
    (hs : Summable (mask M Z r k n)) :
    (∑' p, mask M Z r k n p) = r^n • Q (atomic M) Z n k := by
  rw [hs.tsum_sigma, Q_eq, Finset.smul_sum]
  rw [tsum_eq_sum (s := Icc 2 n)]
  · apply Finset.sum_congr rfl
    intro i hi
    let v : (Fin i → Fin n) → Fin i → ℕ := fun ν j => (ν j).val
    have hv : Function.Injective v := by
      intro u u' h
      exact funext fun j => Fin.ext (congrFun h j)
    rw [(hs.sigma_factor i).tsum_prod, tsum_eq_sum (s := (parts n i).image v)]
    · rw [Finset.sum_image hv.injOn, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      have hh : ∑ j, v ν j = n := (WaveConvolution.mem_parts.mp hν).2
      rw [atomic, ← tsum_const_smul'']
      apply tsum_congr
      intro t
      simp only [mask,degree,hh,ite_true,entry,(mem_Icc.mp hi).1,true_and]
      split <;> simp [v]
    · intro d hd
      refine (tsum_congr (g := fun _ => (0:E)) ?_).trans tsum_zero
      intro t
      by_contra hn
      exact hd (mem_image.mpr (support hz hb hn).2)
  · intro i hi
    refine (tsum_congr (g := fun _ => (0:E)) ?_).trans tsum_zero
    intro p
    by_contra hn
    exact hi (support hz hb hn).1

/-- Second grouping, by total formal degree. -/
theorem by_degree (hz : Z 0 = 0) (hb : AtomBound w C M)
    (hs : Summable (entry M Z r k)) :
    HasSum (fun n : ℕ => r^n • Q (atomic M) Z n k) (∑' p, entry M Z r k p) := by
  apply (hs.hasSum.tsum_fiberwise degree).congr_fun
  intro n
  let s := degree ⁻¹' ({n} : Set ℕ)
  have he : s.indicator (entry M Z r k) = mask M Z r k n := by
    funext p
    simp [s, Set.indicator, mask]
  have hu : Summable (s.indicator (entry M Z r k)) :=
    summable_subtype_iff_indicator.mp (hs.subtype (fun p => p ∈ s))
  rw [_root_.tsum_subtype s, he]
  exact (masked_sum hz hb n (he ▸ hu)).symm

omit [CompleteSpace E] in
theorem entry_mono (M : Atoms E) (Z : Coeff E) (k : ℤ) (p : Index)
    {x : ℝ} (hx : x ∈ Set.Icc 0 r) :
    ‖entry M Z x k p‖ ≤ ‖entry M Z r k p‖ := by
  unfold entry
  split
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hx.1 _),
      Real.norm_of_nonneg (pow_nonneg (hx.1.trans hx.2) _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (norm_nonneg _)
  · exact le_rfl

/-- Uniform convergence, using the absolute array of the endpoint. -/
theorem uniform_arity (ht : ∀ i, 2 ≤ i → ∀ t : Fin i → ℤ,
      ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin i => E) E, ∀ u, f u = M i t u)
    (hz : ∀ x ∈ Set.Icc 0 r, ∀ a, Summable (fun n : ℕ => x^n • Z n a))
    (hs : Summable (fun p => ‖entry M Z r k p‖)) :
    TendstoUniformlyOn (fun N : ℕ => fun x =>
      ∑ i ∈ Finset.range N, expansion M (series Z x) k i)
      (fun x => ∑' i, expansion M (series Z x) k i) atTop (Set.Icc 0 r) := by
  refine tendstoUniformlyOn_tsum_nat hs.sigma ?_
  intro i x hx
  have hb := Summable.of_nonneg_of_le
    (fun p => norm_nonneg (entry M Z x k p)) (fun p => entry_mono M Z k p hx) hs
  rw [expansion_eq ht (hz x hx) hb.of_norm i]
  exact (norm_tsum_le_tsum_norm (hb.sigma_factor i)).trans
    ((hb.sigma_factor i).tsum_le_tsum (fun p => entry_mono M Z k ⟨i,p⟩ hx) (hs.sigma_factor i))

end General

section Physical
open scoped Gsqg.GraphFront
open WaveTame WaveRadius
open WaveResolvent (Space Bounds linear)
open Weighted (Front both)

variable {α l μ C D H R : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (radius D * μ)) (hp : 0 < l)

theorem weight_one (hl : 0 ≤ l) (k : ℤ) : 1 ≤ weight l k :=
  le_add_of_nonneg_right (mul_nonneg hl (abs_nonneg _))

include h hb hh hd hμ hR

/-- The smallness condition in Proposition 3.18(c) in the joint
degree-frequency norm, including degree zero. -/
theorem input (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    Summable (joint (weight l) Z x) ∧ (∑' p, joint (weight l) Z x p) ≤ 1/32 := by
  have hi := WaveSpectrum.invertible_tail F ha h1 hb 1
  have ha' := WaveKernel.adds F he ha h1 l hl 1 le_rfl
  have hrow (n : ℕ) : Summable (fun k => weight l k * ‖Z n k‖) := by
    have hf := h.formal.support hi ha' n
    apply summable_of_ne_finset_zero (s := hf.toFinset)
    intro k hk
    have hz : Z n k = 0 := by
      by_contra hn
      exact hk (hf.mem_toFinset.mpr hn)
    simp [hz]
  have heq (n : ℕ) : (∑' k : ℤ, joint (weight l) Z x (n,k)) =
      x^n * X (weight l) Z n := by
    rw [split_mass, ← h.formal.row_eq hi ha']
    simp only [joint, tsum_mul_left]
  obtain ⟨_,_,_,_,hs,ht⟩ := h.converges hb hh hd hμ
    (show x ∈ Set.Icc 0 (radius D * μ) from ⟨hx.1,hx.2.trans hR.2⟩)
  have hu : Summable (fun n : ℕ => x^n * X (weight l) Z n) :=
    (summable_nat_add_iff 1).mp hs
  have hj := (summable_prod_of_nonneg (joint_nonneg Z (weight_one hl) hx.1)).mpr
    ⟨fun n => (hrow n).mul_left (x^n), hu.congr fun n => (heq n).symm⟩
  refine ⟨hj,?_⟩
  rw [hj.tsum_prod, tsum_congr heq, hu.tsum_eq_zero_add]
  have hz : X (weight l) Z 0 = 0 := by simp [X,mass,h.formal.start]
  rw [hz, mul_zero, zero_add]
  exact ht

theorem array (k : ℤ) (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    Summable (fun p => ‖entry (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) Z x k p‖) := by
  obtain ⟨hs,hx'⟩ := input h hb hh hd hμ hR x hx
  exact absolute (weight_one hl) (WaveTame.atoms F he ha h1 l hl)
    (WaveTame.constant_nonneg F α) hx.1 hs hx' k

/-- The actual sum is mean-free and belongs to the small ball where
the analytic expansion of the graph nonlinearity is valid. -/
theorem summed_weight (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    series Z x 0 = 0 ∧
    Summable (fun k => weight l k * ‖series Z x k‖) ∧
    (∑' k, weight l k * ‖series Z x k‖) ≤ 1/32 := by
  obtain ⟨hs,hs'⟩ := input h hb hh hd hμ hR x hx
  have hle (k : ℤ) : weight l k * ‖series Z x k‖ ≤ ∑' n, joint (weight l) Z x (n,k) := by
    have ha' := hs.prod_symm.prod_factor k
    have hnorm : Summable (fun n : ℕ => ‖x^n • Z n k‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ha'
      intro n
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hx.1 _)]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (norm_nonneg _) (weight_one hl k)) (pow_nonneg hx.1 _)
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm)
      (weight_nonneg hl k)).trans_eq ?_
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hx.1 _), joint, mul_left_comm]
  have hu := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (weight_nonneg hl k) (norm_nonneg _)) hle hs.prod_symm.prod
  refine ⟨by simp [series,h.formal.mean], hu, (hu.tsum_le_tsum hle hs.prod_symm.prod).trans ?_⟩
  rw [hs.tsum_prod] at hs'
  exact (show Summable (Function.uncurry (fun n k => joint (weight l) Z x (n,k))) from hs).tsum_comm.trans_le hs'

include hp

/-- Uniform convergence of the wave partial sums in ℓ¹, including both
endpoints. This is simultaneous in all horizontal modes. -/
theorem uniform_wave :
    TendstoUniformlyOn (fun N : ℕ => fun x : ℝ =>
      ∑ n ∈ Finset.range N, x^n • WaveEndpoint.row h hb n)
      (fun x => ∑' n : ℕ, x^n • WaveEndpoint.row h hb n) atTop (Set.Icc 0 R) := by
  have hs : Summable (fun n : ℕ => ‖R^n • WaveEndpoint.row h hb n‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => WaveEndpoint.power_bound (WaveEndpoint.row h hb) n R ⟨hR.1.le,le_rfl⟩)
      ((WaveEndpoint.row_majorant h hb hh hd hμ hR hp).mul_left R)
  refine tendstoUniformlyOn_tsum_nat hs ?_
  intro n x hx
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg hx.1 _),
    Real.norm_of_nonneg (pow_nonneg hR.1.le _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 _) (norm_nonneg _)

/-- Uniform arity convergence for the actual full-plane kernel. -/
theorem uniform_kernel (k : ℤ) :
    TendstoUniformlyOn (fun N : ℕ => fun x =>
      ∑ i ∈ Finset.range N,
        expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) (series Z x) k i)
      (fun x => ∑' i, expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl)
        (series Z x) k i) atTop (Set.Icc 0 R) :=
  uniform_arity (WaveKernel.multilinear F he ha h1 l hl)
    (fun x hx k => WaveEndpoint.summable_series h hb hh hd hμ hR hp k x hx)
    (array h hb hh hd hμ hR k R ⟨hR.1.le,le_rfl⟩)

/-- Equality of the summed nonlinear term and the Taylor coefficients
of the nonlinear source, including its zero output mode. -/
theorem regroup (k : ℤ) (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    HasSum (fun n : ℕ => x^n • Q (WaveKernel.forms F he ha h1 l hl 1 le_rfl) Z n k)
      (∑' i, expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) (series Z x) k i) := by
  have hs := (array h hb hh hd hμ hR k x hx).of_norm
  rw [(by_arity (WaveKernel.multilinear F he ha h1 l hl)
    (fun a => WaveEndpoint.summable_series h hb hh hd hμ hR hp a x hx) hs).tsum_eq]
  exact by_degree h.formal.start (WaveTame.atoms F he ha h1 l hl) hs


/-- The wave equation at every signed mode. At zero the Fourier factor
kills the nonlinear output and the solution coefficient vanishes. -/
theorem equation (k : ℤ) (x : ℝ) (hx : x ∈ Set.Icc 0 R) :
    (l*μ*x) • (∑' n : ℕ, ((n+1:ℝ)*x^n) • Z (n+1) k) =
      linear F ha h1 1 (l*k) (series Z x k) +
      factor l k • (∑' i, expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl)
        (series Z x) k i) := by
  by_cases hk : k = 0
  · subst k
    simp [series, h.formal.mean, factor]
  let L := linear F ha h1 1 (l*k)
  let T := WaveKernel.forms F he ha h1 l hl 1 le_rfl
  have hz : HasSum (fun n : ℕ => x^n • Z n k) (series Z x k) :=
    (WaveEndpoint.summable_series h hb hh hd hμ hR hp k x hx).hasSum
  have hs := (hz.mapL L).add ((regroup h hb hh hd hμ hR hp k x hx).const_smul (factor l k))
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, ← tsum_const_smul'']
  have hzero : Q T Z 0 k = 0 := by simp [Q_eq]
  change _ = (L (x^0 • Z 0 k) + factor l k • (x^0 • Q T Z 0 k)) +
    ∑' n : ℕ, (L (x^(n+1) • Z (n+1) k) + factor l k • (x^(n+1) • Q T Z (n+1) k))
  simp only [hzero, h.formal.start, Pi.zero_apply, smul_zero, map_zero, zero_add]
  apply tsum_congr
  intro n
  have heq : (((n+1:ℕ):ℝ)*(l*μ)) • Z (n+1) k - L (Z (n+1) k) =
      factor l k • Q T Z (n+1) k :=
    h.formal.equation (n+1) (Nat.succ_pos _) k hk
  rw [map_smul, smul_comm (factor l k), ← heq, ← smul_add, add_comm (L _), sub_add_cancel,
    smul_smul, smul_smul, pow_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  ring


/-- Signed linear symbol plus the nonlinear lattice multiplier applied
to the summed data. The frequency projection is on the output only. -/
def field (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
    (l : ℝ) (hl : 0 ≤ l) (u : ℤ → Space F 1) (k : ℤ) :=
  linear F ha h1 1 (l*k) (u k) +
    factor l k • ∑' i, expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) u k i

/-- The exponential amplitude parametrization, including the upper
endpoint, where the statement gives a one-sided derivative. -/
theorem exponential_within (k : ℤ) (r₀ s : ℝ) (hr₀ : 0 ≤ r₀)
    (hs : r₀ * Real.exp (l*μ*s) ≤ R) :
    HasDerivWithinAt (fun t => series Z (r₀ * Real.exp (l*μ*t)) k)
      (field F he ha h1 l hl (series Z (r₀ * Real.exp (l*μ*s))) k)
      {t : ℝ | r₀ * Real.exp (l*μ*t) ≤ R} s := by
  let a := fun t : ℝ => r₀ * Real.exp (l*μ*t)
  let I := {t : ℝ | a t ≤ R}
  have hmap : Set.MapsTo a I (Set.Icc 0 R) :=
    fun t ht => ⟨mul_nonneg hr₀ (Real.exp_pos _).le,ht⟩
  have hd' : HasDerivAt a (l*μ*a s) s := by
    convert (((hasDerivAt_id' s).const_mul (l*μ)).exp.const_mul r₀) using 1
    unfold a
    ring
  have hx := hmap (show s ∈ I from hs)
  have ht := (WaveEndpoint.hasDerivWithinAt h hb hh hd hμ hR hp k (a s) hx).scomp
    s hd'.hasDerivWithinAt hmap
  rw [equation h hb hh hd hμ hR hp k (a s) hx] at ht
  exact ht

theorem exponential (k : ℤ) (r₀ s : ℝ) (hr₀ : 0 ≤ r₀)
    (hs : r₀ * Real.exp (l*μ*s) < R) :
    HasDerivAt (fun t => series Z (r₀ * Real.exp (l*μ*t)) k)
      (field F he ha h1 l hl (series Z (r₀ * Real.exp (l*μ*s))) k) s := by
  apply (exponential_within h hb hh hd hμ hR hp k r₀ s hr₀ hs.le).hasDerivAt
  exact Filter.mem_of_superset ((isOpen_lt (show Continuous (fun t : ℝ => r₀ * Real.exp (l*μ*t)) by fun_prop)
    (continuous_const (y := R))).mem_nhds hs) (fun t ht =>
      (show r₀ * Real.exp (l*μ*t) < R from ht).le)

/-- Time equation in the full ℓ¹ space of first-order vertical jets.
The right side is identified on every frequency by the nonlinear sum. -/
theorem evolution (r₀ s : ℝ) (hr₀ : 0 ≤ r₀)
    (hs : r₀ * Real.exp (l*μ*s) ≤ R) :
    ∃ V : WaveEndpoint.Fourier F,
      HasDerivWithinAt (fun t => ∑' n : ℕ, (r₀ * Real.exp (l*μ*t))^n • WaveEndpoint.row h hb n)
        V {t : ℝ | r₀ * Real.exp (l*μ*t) ≤ R} s ∧
      ∀ k, V k = field F he ha h1 l hl (series Z (r₀ * Real.exp (l*μ*s))) k := by
  let a := fun t : ℝ => r₀ * Real.exp (l*μ*t)
  let I := {t : ℝ | a t ≤ R}
  have hmap : Set.MapsTo a I (Set.Icc 0 R) :=
    fun t ht => ⟨mul_nonneg hr₀ (Real.exp_pos _).le,ht⟩
  have hd' : HasDerivAt a (l*μ*a s) s := by
    convert (((hasDerivAt_id' s).const_mul (l*μ)).exp.const_mul r₀) using 1
    unfold a
    ring
  have hx := hmap (show s ∈ I from hs)
  have ht := (WaveEndpoint.fourier_derivative h hb hh hd hμ hR hp (a s) hx).scomp
    s hd'.hasDerivWithinAt hmap
  refine ⟨_,ht,?_⟩
  intro k
  change (l*μ*a s) • ((∑' n : ℕ, ((n+1:ℝ)*(a s)^n) • WaveEndpoint.row h hb (n+1)) k) = _
  rw [WaveEndpoint.fourier_derivative_apply h hb hh hd hμ hR hp (a s) hx k]
  exact equation h hb hh hd hμ hR hp k (a s) hx

end Physical

section Result

open scoped Gsqg.GraphFront
open WaveTame WaveRadius
open WaveResolvent (Space Bounds)
open Weighted (Front)

/-- Proposition 3.18(c). The norm, nonlinear term, time derivative and
uniform convergence all concern the same rows and the same closed
radius. Each multiplier uses the signed output frequency. -/
structure Solves (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
    (l μ : ℝ) (hl : 0 ≤ l) (R : ℝ) (Z : Coeff (Space F 1)) : Prop where
  weight_sum : ∀ x ∈ Set.Icc 0 R,
    Summable (joint (weight l) Z x) ∧ (∑' p, joint (weight l) Z x p) ≤ 1/32
  mean : ∀ x ∈ Set.Icc 0 R, series Z x 0 = 0
  uniform : ∀ k, TendstoUniformlyOn (fun N : ℕ => fun x =>
      ∑ i ∈ Finset.range N,
        expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) (series Z x) k i)
      (fun x => ∑' i, expansion (WaveKernel.matrix F he ha h1 l hl 1 le_rfl)
        (series Z x) k i) atTop (Set.Icc 0 R)
  radial : ∀ k, ∀ x ∈ Set.Icc 0 R, ∃ d : Space F 1,
    HasDerivWithinAt (fun y => series Z y k) d (Set.Icc 0 R) x ∧
    (l*μ*x) • d = field F he ha h1 l hl (series Z x) k
  time : ∀ k r₀ s, 0 ≤ r₀ → r₀ * Real.exp (l*μ*s) ≤ R →
    HasDerivWithinAt (fun t => series Z (r₀ * Real.exp (l*μ*t)) k)
      (field F he ha h1 l hl (series Z (r₀ * Real.exp (l*μ*s))) k)
      {t : ℝ | r₀ * Real.exp (l*μ*t) ≤ R} s

variable {α l μ C D H R : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}

theorem solves (h : Solution F he ha h1 l μ hl v Z)
    (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 < l) :
    Solves F he ha h1 l μ hl (radius D * μ) Z := by
  have hR : radius D * μ ∈ Set.Ioc 0 (radius D * μ) :=
    ⟨mul_pos (h.radius_mem hh hd).1 hμ.1, le_rfl⟩
  exact ⟨input h hb hh hd hμ hR,
    fun x hx => (summed_weight h hb hh hd hμ hR x hx).1,
    uniform_kernel h hb hh hd hμ hR hp,
    fun k x hx => ⟨_, WaveEndpoint.hasDerivWithinAt h hb hh hd hμ hR hp k x hx,
      equation h hb hh hd hμ hR hp k x hx⟩,
    exponential_within h hb hh hd hμ hR hp⟩


/-- Actual physical family from the critical band. Both (b) at every
vertical order and (c) use one uniform radius throughout this family. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let H := CriticalWindow.critical ha h1 h 0
      ∃ he : F.ε ≤ 1/10, ∃ C : ℝ, ∃ M : ℕ → ℝ, ∃ D : ℝ, ∃ K : ℕ → ℝ,
        threshold F ha h1 H M ≤ D ∧ radius D ∈ Set.Ioc 0 1 ∧ (∀ m, 0 ≤ K m) ∧
        ∀ᶠ l in 𝓝[<] H,
          let μ := WaveSpectrum.rate F ha h1 l
          l ∈ Set.Ico (3/4*H) H ∧ μ ∈ Set.Ioc (0:ℝ) 1 ∧ Bounds F ha h1 l μ C M ∧
          ∃ hl : 0 < l, ∃ e, WavePhase.Symmetric F e ∧
            ∃ s : WaveHigh.Series F he ha h1 l μ hl.le e,
              (∀ m r, r ∈ Set.Icc 0 (radius D * μ) →
                Bound (shift (s.A m)) (shift (s.B m)) μ r (K m)) ∧
              Solves F he ha h1 l μ hl.le (radius D * μ) (s.Z 0) := by
  obtain ⟨ε,hε,hu⟩ := WaveHigh.physical ha h1
  refine ⟨ε,hε,?_⟩
  intro F hf h H
  obtain ⟨he,C,M,D,K,hd,hr,hk,hw⟩ := hu F hf h
  refine ⟨he,C,M,D,K,hd,hr,hk,?_⟩
  filter_upwards [hw] with l hl
  obtain ⟨hl',hm,hb,hp,e,hs,s,hn⟩ := hl
  exact ⟨hl',hm,hb,hp,e,hs,s,hn,solves (s.first hs) hb hl'.2.le hd hm hp⟩

end Result

end Gsqg.WaveSummation
