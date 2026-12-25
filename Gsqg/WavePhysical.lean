module

public import Gsqg.WaveOutput
public import Gsqg.KernelAssembly
public import Gsqg.WaveAtomLinear
public import Gsqg.WaveAtomGraph

@[expose] public section

/-!
# Physical synthesis of the exact frozen wave, Proposition 3.18(c)

The independent horizontal frequencies in the plane-kernel formula
become a product of counting measures. We prove absolute convergence
before grouping tuples by output, then differentiate the same series
on the scaled horizontal line. This identifies the evolution with the
derivative of the regularized integral, including the scalar correction.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Topology
namespace Gsqg.WavePhysical

open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Coeff factor)
open WaveBootstrap (weight shift)
open WaveSummation (expansion series field)
open WaveKernel (matrix value)
open GraphFront (signed)
open GraphIncrement (profile)
open VerticalJet (domain Jet)
open Multilinear (phase frequencies)

abbrev grid := Mixed.atoms Mixed.integers

def lattice (i : ℕ) (t : Fin i → ℤ) : Fin i → ℝ := fun j => t j

theorem lattice_emb (i : ℕ) : MeasurableEmbedding (lattice i) :=
  ⟨fun _ _ h => funext fun j => Int.cast_injective (congrFun h j),
   measurable_of_countable _,fun _ _ => (Set.to_countable _).image _ |>.measurableSet⟩

theorem grid_eq : (Measure.count : Measure ℤ).map (fun k : ℤ => (k:ℝ)) = grid := by
  rw [Measure.count,Measure.map_sum (measurable_of_countable _).aemeasurable]
  simp only [Measure.map_dirac]
  rfl

theorem product_eq (i : ℕ) :
    (Measure.count : Measure (Fin i → ℤ)).map (lattice i) = frequencies (Fin i) grid := by
  have hc : (Measure.count : Measure (Fin i → ℤ)) =
      Measure.pi (fun _ => (Measure.count : Measure ℤ)) := by
    apply Measure.ext_of_singleton
    simp
  have : SigmaFinite ((Measure.count : Measure ℤ).map (fun k : ℤ => (k:ℝ))) := by
    rw [grid_eq]
    infer_instance
  rw [hc]
  exact (Measure.pi_map_pi (ι := Fin i) (μ := fun _ => (Measure.count : Measure ℤ))
    (f := fun _ k => (k:ℝ)) (fun _ => (measurable_of_countable _).aemeasurable)).trans
      (by simp only [grid_eq])

theorem product_integral {i : ℕ} (a : (Fin i → ℝ) → ℂ)
    (hs : Summable fun t => ‖a (lattice i t)‖) :
    (∫ k, a k ∂frequencies (Fin i) grid) = ∑' t, a (lattice i t) := by
  rw [← product_eq,(lattice_emb i).integral_map,integral_countable (integrable_count_iff.mpr hs)]
  simp [measureReal_def]

theorem tuple_product {g : ℤ → ℝ} (hg : ∀ k, 0 ≤ g k) (hs : Summable g) (i : ℕ) :
    Summable fun t : Fin i → ℤ => ∏ j, g (t j) := by
  apply summable_of_sum_le (fun t => Finset.prod_nonneg fun _ _ => hg _) (c := (∑' k, g k)^i)
  intro s
  let B := fun j => s.image (fun t => t j)
  calc
    _ ≤ ∑ t ∈ Fintype.piFinset B, ∏ j, g (t j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun t ht => Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_image_of_mem (fun u => u j) ht
      · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _
    _ = ∏ j, ∑ t ∈ B j, g t := (Finset.prod_univ_sum B (fun _ => g)).symm
    _ ≤ ∏ _j : Fin i, ∑' k, g k := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => hg _)
      (fun _ _ => hs.sum_le_tsum _ (fun _ _ => hg _))
    _ = _ := by simp

section Kernel

variable {F : Front} {he : F.ε ≤ 1/10} {α l : ℝ} {ha : 0 < α} {h1 : α < 1} {hl : 0 ≤ l}
  {i : ℕ} {u : ℤ → Space F 1} {f : ℝ → Jet (domain F.ε) 1}
  (hf : ∀ k : ℤ, ∀ y : ℝ, profile (f k) y = value F 1 (u k) y)
  (hu : Summable fun k => weight l k * ‖u k‖)

theorem faces : both F = domain F.ε :=
  (KernelProfile.both_eq F).trans (union_comm ..)

def atom (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hl : 0 ≤ l)
    (u : ℤ → Space F 1) (t : Fin i → ℤ) :=
  matrix F he ha h1 l hl 1 le_rfl i t (fun j => u (t j))

include hu in
theorem atom_sum (hi : 2 ≤ i) :
    Summable fun t : Fin i → ℤ => ‖atom he ha h1 hl u t‖ := by
  have h := tuple_product (fun k => mul_nonneg (WaveBootstrap.weight_nonneg hl k)
    (norm_nonneg (u k))) hu i
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ (h.mul_left (WaveTame.constant F α * ((i:ℝ)^2 * 8^i)))
  intro t
  exact (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl _)).trans
    ((WaveTame.atoms F he ha h1 l hl).estimate i hi t (fun j => u (t j)))

include hf in
theorem mode_eq (x : ℝ) (y : domain F.ε) (j : ℕ) (t : Fin (j+2) → ℤ) :
    KernelTaylor.modeTerm α (HeatKernel.coefficient α) (fun _ => 1) (signed F)
      l x y f j (lattice (j+2) t) =
    phase ((∑ n, t n : ℤ) * x) * value F 1 (atom he ha h1 hl u t) y := by
  let y' : both F := ⟨y,(faces (F := F)).ge y.property⟩
  rw [value,Compactness.rep_of_mem _ y'.property,atom,
    WaveKernel.matrix_apply F he ha h1 l hl 1 le_rfl (by omega)]
  simp only [KernelTaylor.modeTerm,Multilinear.spectral,Multilinear.mode,
    WaveKernel.integrand,WaveKernel.kernel,WaveKernel.diff,lattice,Int.cast_sum,hf]
  rfl

def eval (y : domain F.ε) : Space F 1 →L[ℂ] ℂ :=
  VerticalJet.coordCLM (both F) 1 0 ⟨y,(faces (F := F)).ge y.property⟩

theorem eval_eq (y : domain F.ε) (v : Space F 1) :
    eval y v = value F 1 v y := by
  rw [value,Compactness.rep_of_mem _ ((faces (F := F)).ge y.property)]
  rfl

theorem eval_le (y : domain F.ε) (v : Space F 1) : ‖eval y v‖ ≤ ‖v‖ :=
  VerticalJet.norm_coordCLM_le _ _ _ _ _

def total (t : Fin i → ℤ) : ℤ := ∑ j, t j

abbrev out (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hl : 0 ≤ l)
    (u : ℤ → Space F 1) (k : ℤ) (i : ℕ) :=
  expansion (matrix F he ha h1 l hl 1 le_rfl) u k i

theorem out_fiber (hi : 2 ≤ i) (k : ℤ) :
    out he ha h1 hl u k i = ∑' t : {t : Fin i → ℤ // total t = k}, atom he ha h1 hl u t.val := by
  rw [out,expansion,ite_eq_left hi,WaveCoefficients.atomic]
  let s := {t : Fin i → ℤ | total t = k}
  change _ = ∑' t : s, atom he ha h1 hl u t.val
  rw [tsum_subtype s]
  apply tsum_congr
  intro t
  change (if total t = k then atom he ha h1 hl u t else 0) = _
  by_cases h : total t = k
  · rw [indicator_of_mem (show t ∈ s from h),ite_eq_left h]
  rw [indicator_of_notMem (show t ∉ s from h),ite_eq_right h]


include hf hu in
/-- Formula (3.19) with all tuples grouped by their signed output.
No projection of the zero-output fiber is performed. -/
theorem form_eq (x : ℝ) (y : domain F.ε) (j : ℕ) :
    KernelExpansion.form grid α (HeatKernel.coefficient α) (fun _ => 1) (signed F) l x y f j =
      ∑' k : ℤ, phase (k*x) * eval y (out he ha h1 hl u k (j+2)) := by
  have hi : 2 ≤ j+2 := by omega
  have hs := atom_sum (he := he) (ha := ha) (h1 := h1) (hl := hl) hu hi
  let A := fun t : Fin (j+2) → ℤ => atom he ha h1 hl u t
  have hT : Summable (fun t => ‖phase ((total t:ℝ)*x) * eval y (A t)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
    intro t
    rw [norm_mul,Multilinear.norm_phase,one_mul]
    exact eval_le y _
  have heq := fun t => mode_eq (he := he) (ha := ha) (h1 := h1) (hl := hl) hf x y j t
  rw [KernelExpansion.form,product_integral]
  · simp_rw [heq,← eval_eq]
    symm
    apply HasSum.tsum_eq
    apply (hT.of_norm.hasSum.tsum_fiberwise total).congr_fun
    intro k
    have hsub : Summable (fun t : {t : Fin (j+2) → ℤ // total t = k} =>
        atom he ha h1 hl u t.val) := hs.of_norm.subtype _
    rw [out_fiber hi,(eval y).map_tsum hsub,← tsum_mul_left]
    apply tsum_congr
    intro t
    change phase (k*x) * eval y (A t.val) = phase ((total t.val:ℝ)*x) * eval y (A t.val)
    rw [show total t.val = k from t.property]
  simp_rw [heq,← eval_eq]
  exact hT

variable (hr : Summable fun p : ℤ × ℕ => weight l p.1 * ‖out he ha h1 hl u p.1 p.2‖)

def tail (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hl : 0 ≤ l)
    (u : ℤ → Space F 1) (k : ℤ) := ∑' i, out he ha h1 hl u k i

include hr in
theorem output_norm : Summable fun p : ℤ × ℕ => ‖out he ha h1 hl u p.1 p.2‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p =>
    le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl p.1)) hr

include hr in
theorem tail_weight : Summable fun k => weight l k * ‖tail he ha h1 hl u k‖ := by
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (WaveBootstrap.weight_nonneg hl k) (norm_nonneg _)) _ hr.prod
  intro k
  unfold tail
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ((output_norm hr).prod_factor k))
    (WaveBootstrap.weight_nonneg hl k)).trans_eq (tsum_mul_left).symm

def synth (u : ℤ → Space F 1) (x : ℝ) (y : domain F.ε) :=
  ∑' k : ℤ, phase (k*x) * eval y (u k)

include hf hu hr in
theorem nonlinear_eq (x : ℝ) (y : domain F.ε) :
    KernelAssembly.nonlinear grid α (signed F) l x y f =
    synth (tail he ha h1 hl u) x y := by
  let B := fun (k : ℤ) i => phase (k*x) * eval y (out he ha h1 hl u k i)
  have hs : Summable (Function.uncurry B) := by
    apply Summable.of_norm_bounded (output_norm hr)
    intro p
    change ‖B p.1 p.2‖ ≤ _
    unfold B
    rw [norm_mul,Multilinear.norm_phase,one_mul]
    exact eval_le y _
  have htwo : (∑' j, ∑' k, B k (j+2)) = ∑' j, ∑' k, B k j := by
    have ht : Summable (fun j => ∑' k, B k j) := hs.prod_symm.prod
    rw [← ht.sum_add_tsum_nat_add 2,Finset.sum_range_succ,Finset.sum_range_one]
    simp [B,out,expansion]
  unfold KernelAssembly.nonlinear
  simp_rw [form_eq (he := he) (ha := ha) (h1 := h1) (hl := hl) hf hu x y]
  refine htwo.trans (hs.tsum_comm.trans ?_)
  unfold synth
  apply tsum_congr
  intro k
  have hk : Summable (fun i => out he ha h1 hl u k i) :=
    ((output_norm hr).prod_factor k).of_norm
  unfold B
  rw [tail,(eval y).map_tsum hk,← tsum_mul_left]


def dx (l : ℝ) (u : ℤ → Space F 1) (k : ℤ) := factor l k • u k

theorem term_le (u : ℤ → Space F 1) (hl : 0 ≤ l) (k : ℤ) (x : ℝ) (y : domain F.ε) :
    ‖phase (k*x) * eval y (u k)‖ ≤ weight l k * ‖u k‖ := by
  rw [norm_mul,Multilinear.norm_phase,one_mul]
  exact (eval_le y _).trans (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl k))

theorem dx_le (u : ℤ → Space F 1) (hl : 0 ≤ l) (k : ℤ) (x : ℝ) (y : domain F.ε) :
    ‖phase (k*x) * eval y (dx l u k)‖ ≤ weight l k * ‖u k‖ := by
  rw [norm_mul,Multilinear.norm_phase,one_mul]
  refine (eval_le y _).trans ?_
  rw [dx,norm_smul,factor,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

include hu in
theorem synth_dx (hl : 0 ≤ l) (x : ℝ) (y : domain F.ε) :
    HasDerivAt (fun s => synth u (x+l*s) y) (synth (dx l u) x y) 0 := by
  let a := fun (k : ℤ) (s : ℝ) => phase (k*(x+l*s)) * eval y (u k)
  let b := fun (k : ℤ) (s : ℝ) => phase (k*(x+l*s)) * eval y (dx l u k)
  have hd (k : ℤ) (s : ℝ) : HasDerivAt (a k) (b k s) s := by
    have hr := ((((hasDerivAt_id' s).const_mul l).const_add x).const_mul (k:ℝ)).ofReal_comp
    convert ((hr.const_mul Complex.I).cexp.mul_const (eval y (u k))) using 1
    · simp only [a,phase]
    simp only [b,dx,factor,map_smul,smul_eq_mul,phase,mul_one,mul_comm l (k:ℝ)]
    ring
  have ht := hasDerivAt_tsum (g := a) (g' := b) hu hd
    (fun k s => dx_le u hl k (x+l*s) y) (y₀ := 0)
    (Summable.of_norm_bounded hu (fun k => term_le u hl k (x+l*0) y)) 0
  simpa only [a,b,mul_zero,add_zero,synth] using ht

open KernelAssembly (proposition_infinite nonlinear_deriv operatorDx infinite linearDx)
open AnalyticGraph (IsGraph mass)

include hf hu hr in
/-- The derivative furnished by Proposition 3.9 is the synthesis of the
exact signed right hand side before taking any radial derivative. -/
theorem physical_dx (hp : 0 < l) (hg : GraphFrequency.StripMeasure grid)
    (hG : IsGraph grid 1 0 l f) (hs : mass grid 1 0 l f ≤ ENNReal.ofReal (1/32))
    (hre : GraphIncrement.RealGraph grid f) (hlo : KernelInfinity.LowFrequency grid α l f)
    (x : ℝ) (y : domain F.ε) :
    operatorDx grid α (signed F) l x y f = synth (field F he ha h1 l hl u) x y ∧
    HasDerivAt (fun t => infinite grid α (signed F) l (x+l*t) y f)
      (synth (field F he ha h1 l hl u) x y) 0 := by
  obtain ⟨A,hA,_,_,h⟩ := proposition_infinite (KernelProfile.Signed.front F he)
    ha h1 hg hG hp hs hre
  obtain ⟨_,_,_,hI,hop,hlo'⟩ := h x y
  have hD := nonlinear_deriv hA hl x y
  have hx := synth_dx (tail_weight hr) hl x y
  have heq := fun p => nonlinear_eq hf hu hr p y
  simp_rw [show (fun t => (Weighted.p F t : ℂ)) = signed F from rfl,heq] at hD
  have hsum : Summable (fun k : ℤ => linearDx α (signed F) l x y f k) :=
    ((Mixed.integrable_atoms_iff _).mp hI).of_norm
  have hsum' : Summable (fun k : ℤ => phase (k*x) *
      eval y (dx l (tail he ha h1 hl u) k)) :=
    Summable.of_norm_bounded (tail_weight hr) (fun k => dx_le _ hl k x y)
  have ho : operatorDx grid α (signed F) l x y f = synth (field F he ha h1 l hl u) x y := by
    refine hop.trans ?_
    rw [hD.unique hx,Mixed.integral_atoms hI]
    exact ((hsum.tsum_add hsum').symm).trans (tsum_congr fun k => by
      rw [WaveAtomLinear.linear_all F he ha h1 l u f hf x y k,← eval_eq,← mul_add,
        field,map_add]
      rfl)
  exact ⟨ho,ho ▸ (hlo' hlo).2.2.2.2⟩

end Kernel

open WaveEndpoint (Fourier)
open WaveTame WaveRadius
open KernelAssembly (operatorDx infinite)

section Evaluation

variable {F : Front}

theorem fourier_norm (a : Fourier F) :
    Summable (fun k => ‖a k‖) ∧ (∑' k, ‖a k‖) = ‖a‖ := by
  refine ⟨by simpa only [ENNReal.toReal_one,Real.rpow_one] using a.memℓp.summable (by simp),?_⟩
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one]

theorem eval_bound (x : ℝ) (y : domain F.ε) (a : Fourier F) (k : ℤ) :
    ‖phase (k*x) * eval y (a k)‖ ≤ ‖a k‖ := by
  rw [norm_mul,Multilinear.norm_phase,one_mul]
  exact eval_le y _

theorem eval_sum (x : ℝ) (y : domain F.ε) (a : Fourier F) :
    Summable (fun k : ℤ => ‖phase (k*x) * eval y (a k)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (eval_bound x y a) (fourier_norm a).1

/-- Synthesis at a physical point is a contraction of the unweighted
Fourier space, uniformly over the two closed vertical intervals. -/
def evaluation (x : ℝ) (y : domain F.ε) : Fourier F →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => synth a x y
      map_add' := by
        intro a b
        unfold synth
        rw [← (eval_sum x y a).of_norm.tsum_add (eval_sum x y b).of_norm]
        apply tsum_congr
        intro k
        change phase (k*x) * eval y (a k + b k) = _
        rw [map_add,mul_add]
      map_smul' := by
        intro c a
        change synth _ x y = c • synth a x y
        unfold synth
        rw [← (eval_sum x y a).of_norm.tsum_const_smul]
        apply tsum_congr
        intro k
        change phase (k*x) * eval y (c • a k) = _
        rw [ContinuousLinearMap.map_smul_of_tower,mul_smul_comm] }
    1 (by
      intro a
      rw [one_mul]
      exact (norm_tsum_le_tsum_norm (eval_sum x y a)).trans
        (((eval_sum x y a).tsum_le_tsum (eval_bound x y a) (fourier_norm a).1).trans_eq
          (fourier_norm a).2))

theorem eval_mode (x : ℝ) (y : domain F.ε) (a : Fourier F) (u : ℤ → Space F 1)
    (h : ∀ k, a k = u k) : evaluation x y a = synth u x y :=
  congrArg (fun w => synth w x y) (funext h)

def wave (Z : Coeff (Space F 1)) (r x : ℝ) (y : domain F.ε) := synth (series Z r) x y

end Evaluation

section Wave
variable {α l μ C D H R : ℝ} {ha : 0 < α} {h1 : α < 1}
  {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
  {v : Space F 1} {Z : Coeff (Space F 1)}
  (h : Solution F he ha h1 l μ hl v Z)
  (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
  (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hR : R ∈ Set.Ioc 0 (radius D * μ)) (hp : 0 < l)
include h hb hh hd hμ hR hp

theorem wave_eq (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    wave Z r x y = evaluation x y (∑' n : ℕ, r^n • WaveEndpoint.row h hb n) :=
  (eval_mode x y _ (series Z r) (WaveEndpoint.fourier_apply h hb hh hd hμ hR hp r hr)).symm

/-- The physical sum contains the exact trigonometric polynomial at
each degree, including the zero row, which vanishes. -/
theorem wave_sum (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    HasSum (fun n : ℕ => r^n • WaveSymmetry.row F 1 Z n x y) (wave Z r x y) := by
  have hs := WaveEndpoint.summable (WaveEndpoint.row_majorant h hb hh hd hμ hR hp) hr
  rw [wave_eq h hb hh hd hμ hR hp r hr x y]
  apply ((evaluation x y).hasSum hs.hasSum).congr_fun
  intro n
  rw [map_smul]
  congr 1
  unfold WaveSymmetry.row
  apply tsum_congr
  intro k
  rw [← eval_eq,mul_comm]
  rfl

omit hp in
theorem wave_profile (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    wave Z r x y =
      profile (StarProduct.synth grid (WaveAtomGraph.atom F (series Z r)) x) y := by
  have hw := (WaveSummation.summed_weight h hb hh hd hμ hR r hr).2.1
  have hu := WaveAtomGraph.unweighted F _ hl hw
  rw [WaveAtomGraph.profile_synth F _ hu x y.property]
  exact tsum_congr fun k => by change phase _ * eval y _ = _; rw [eval_eq,mul_comm]

/-- Absolute integrability of the two defining potential integrals and
of their scaled derivatives, with the scalar zero mode excluded only
in the undifferentiated term. -/
def Absolute (α l : ℝ) (Z : Coeff (Space F 1)) (r x : ℝ) (y : domain F.ε) : Prop :=
  let f := WaveAtomGraph.atom F (series Z r)
  let S := KernelExpansion.slab (domain F.ε)
  Integrable (KernelAssembly.physical grid (KernelAssembly.regularPrimitive α)
    (signed F) l x y f) S ∧
  IntegrableOn (fun k => phase (k*x) * KernelInfinity.correction α (signed F) (l*k) (f k))
    ({0}ᶜ : Set ℝ) grid ∧
  Integrable (KernelAssembly.physicalDx grid α (signed F) l x y f) S ∧
  Integrable (KernelAssembly.scalarDx α (signed F) l x f) grid

theorem absolute (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    Absolute α l Z r x y := by
  obtain ⟨hg,hs,hre,hlo⟩ := WaveAtomGraph.graph h hb hh hd hμ hR hp r hr
  obtain ⟨_,_,_,_,hv⟩ := KernelAssembly.proposition_infinite (KernelProfile.Signed.front F he)
    ha h1 WaveAtomGraph.strip hg hp hs hre
  obtain ⟨_,hD,hC,_,_,ho⟩ := hv x y
  exact ⟨(ho hlo).1,(ho hlo).2.1,hD,hC⟩

theorem physical (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    let f := WaveAtomGraph.atom F (series Z r)
    operatorDx grid α (signed F) l x y f = synth (field F he ha h1 l hl (series Z r)) x y ∧
    HasDerivAt (fun t => infinite grid α (signed F) l (x+l*t) y f)
      (synth (field F he ha h1 l hl (series Z r)) x y) 0 := by
  obtain ⟨hg,hs,hre,hlo⟩ := WaveAtomGraph.graph h hb hh hd hμ hR hp r hr
  have hw := (WaveSummation.summed_weight h hb hh hd hμ hR r hr).2.1
  have ht := (WaveOutput.uniform_all h hb hh hd hμ hR hp).1 r hr
  exact physical_dx (WaveAtomGraph.profile_atom F _) hw ht hp WaveAtomGraph.strip
    hg hs hre hlo x y

theorem radial (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    ∃ d : ℂ, HasDerivWithinAt (fun t => wave Z t x y) d (Icc 0 R) r ∧
      (l*μ*r) • d = operatorDx grid α (signed F) l x y (WaveAtomGraph.atom F (series Z r)) := by
  have hr' := WaveEndpoint.fourier_derivative h hb hh hd hμ hR hp r hr
  have ht := (evaluation x y).hasFDerivAt.comp_hasDerivWithinAt r hr'
  have heq := fun t ht => wave_eq h hb hh hd hμ hR hp t ht x y
  refine ⟨_,ht.congr heq (heq r hr),?_⟩
  rw [← map_smul,(physical h hb hh hd hμ hR hp r hr x y).1]
  apply eval_mode
  intro k
  change (l*μ*r) • ((∑' n : ℕ, ((n+1:ℝ)*r^n) • WaveEndpoint.row h hb (n+1)) k) = _
  rw [WaveEndpoint.fourier_derivative_apply h hb hh hd hμ hR hp r hr k]
  exact WaveSummation.equation h hb hh hd hμ hR hp k r hr

theorem evolution (r₀ s : ℝ) (hr₀ : 0 ≤ r₀)
    (hs : r₀ * Real.exp (l*μ*s) ≤ R) (x : ℝ) (y : domain F.ε) :
    HasDerivWithinAt (fun t => wave Z (r₀ * Real.exp (l*μ*t)) x y)
      (operatorDx grid α (signed F) l x y (WaveAtomGraph.atom F
        (series Z (r₀ * Real.exp (l*μ*s)))))
      {t : ℝ | r₀ * Real.exp (l*μ*t) ≤ R} s := by
  obtain ⟨V,hV,hf⟩ := WaveSummation.evolution h hb hh hd hμ hR hp r₀ s hr₀ hs
  have ht := (evaluation x y).hasFDerivAt.comp_hasDerivWithinAt s hV
  have hr t (h : r₀ * Real.exp (l*μ*t) ≤ R) : r₀ * Real.exp (l*μ*t) ∈ Icc 0 R :=
    ⟨mul_nonneg hr₀ (Real.exp_pos _).le,h⟩
  have heq := fun t ht => wave_eq h hb hh hd hμ hR hp _ (hr t ht) x y
  rw [(physical h hb hh hd hμ hR hp _ (hr s hs) x y).1,← eval_mode x y V _ hf]
  exact ht.congr heq (heq s hs)

/-- Physical potential in the wave equation, with its horizontal zero-frequency
renormalization exactly as in Proposition 3.9. -/
def potential (α l : ℝ) (Z : Coeff (Space F 1)) (r x : ℝ) (y : domain F.ε) :=
  infinite grid α (signed F) l x y (WaveAtomGraph.atom F (series Z r))

theorem horizontal (r : ℝ) (hr : r ∈ Icc 0 R) (x : ℝ) (y : domain F.ε) :
    DifferentiableAt ℝ (fun w => potential α l Z r w y) x ∧
    operatorDx grid α (signed F) l x y (WaveAtomGraph.atom F (series Z r)) =
      l • deriv (fun w => potential α l Z r w y) x := by
  obtain ⟨heq,ht⟩ := physical h hb hh hd hμ hR hp r hr x y
  have hx := ht.scomp_of_eq x (((hasDerivAt_id' x).sub_const x).div_const l) (by simp)
  have haff : ∀ w : ℝ, x+l*((w-x)/l) = w := by
    intro w
    field_simp
    ring
  simp only [Function.comp_def,haff] at hx
  refine ⟨hx.differentiableAt,?_⟩
  unfold potential
  rw [hx.deriv,smul_smul,mul_one_div,div_self hp.ne',one_smul]
  exact heq

theorem uniform :
    TendstoUniformlyOn (fun N : ℕ => fun p : ℝ × ℝ × domain F.ε =>
      ∑ n ∈ Finset.range N, p.1^n • WaveSymmetry.row F 1 Z n p.2.1 p.2.2)
      (fun p => ∑' n : ℕ, p.1^n • WaveSymmetry.row F 1 Z n p.2.1 p.2.2)
      atTop {p | p.1 ∈ Icc 0 R} := by
  have hs : Summable (fun n : ℕ => ‖R^n • WaveEndpoint.row h hb n‖) := by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => WaveEndpoint.power_bound (WaveEndpoint.row h hb) n R ⟨hR.1.le,le_rfl⟩)
      ((WaveEndpoint.row_majorant h hb hh hd hμ hR hp).mul_left R)
  apply tendstoUniformlyOn_tsum_nat hs
  intro n p hp'
  have hr : p.1 ∈ Icc 0 R := hp'
  have heq : WaveSymmetry.row F 1 Z n p.2.1 p.2.2 =
      synth (WaveEndpoint.row h hb n) p.2.1 p.2.2 := by
    unfold WaveSymmetry.row synth
    exact tsum_congr fun k => by rw [eval_eq,WaveEndpoint.row_apply,mul_comm]
  rw [heq,norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg hr.1 _),
    Real.norm_of_nonneg (pow_nonneg hR.1.le _)]
  refine mul_le_mul (pow_le_pow_left₀ hr.1 hr.2 _) ?_ (norm_nonneg _) (pow_nonneg hR.1.le _)
  let v := WaveEndpoint.row h hb n
  exact (norm_tsum_le_tsum_norm (eval_sum p.2.1 p.2.2 v)).trans
    (((eval_sum p.2.1 p.2.2 v).tsum_le_tsum (eval_bound p.2.1 p.2.2 v)
      (fourier_norm v).1).trans_eq (fourier_norm v).2)

end Wave

/-- Physical content of Proposition 3.18(c) on a closed amplitude interval.
The velocity is the classical derivative of the infinite-plane operator. -/
structure Solves (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
    (l μ : ℝ) (hl : 0 ≤ l) (R : ℝ) (Z : Coeff (Space F 1)) : Prop where
  coefficients : WaveSummation.Solves F he ha h1 l μ hl R Z
  convergence : TendstoUniformlyOn (fun N : ℕ => fun p : ℝ × ℝ × domain F.ε =>
      ∑ n ∈ Finset.range N, p.1^n • WaveSymmetry.row F 1 Z n p.2.1 p.2.2)
      (fun p => ∑' n : ℕ, p.1^n • WaveSymmetry.row F 1 Z n p.2.1 p.2.2)
      atTop {p | p.1 ∈ Icc 0 R}
  graph : ∀ r ∈ Icc 0 R, ∀ x : ℝ, ∀ y : domain F.ε,
    HasSum (fun n : ℕ => r^n • WaveSymmetry.row F 1 Z n x y) (wave Z r x y) ∧
    wave Z r x y = profile (StarProduct.synth grid (WaveAtomGraph.atom F (series Z r)) x) y ∧
    (wave Z r x y).im = 0
  absolute : ∀ r ∈ Icc 0 R, ∀ x : ℝ, ∀ y : domain F.ε, Absolute α l Z r x y
  horizontal : ∀ r ∈ Icc 0 R, ∀ x : ℝ, ∀ y : domain F.ε,
    DifferentiableAt ℝ (fun w => potential α l Z r w y) x
  radial : ∀ r ∈ Icc 0 R, ∀ x : ℝ, ∀ y : domain F.ε,
    ∃ d : ℂ, HasDerivWithinAt (fun t => wave Z t x y) d (Icc 0 R) r ∧
      (l*μ*r) • d = l • deriv (fun w => potential α l Z r w y) x
  time : ∀ r₀ s : ℝ, 0 ≤ r₀ → r₀ * Real.exp (l*μ*s) ≤ R →
    ∀ x : ℝ, ∀ y : domain F.ε, HasDerivWithinAt (fun t => wave Z (r₀ * Real.exp (l*μ*t)) x y)
      (l • deriv (fun w => potential α l Z (r₀ * Real.exp (l*μ*s)) w y) x)
      {t : ℝ | r₀ * Real.exp (l*μ*t) ≤ R} s

theorem solves {α l μ C D H : ℝ} {ha : 0 < α} {h1 : α < 1}
    {F : Front} {he : F.ε ≤ 1/10} {hl : 0 ≤ l} {M : ℕ → ℝ}
    {v : Space F 1} {Z : Coeff (Space F 1)}
    (h : Solution F he ha h1 l μ hl v Z)
    (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Set.Ioc (0:ℝ) 1) (hp : 0 < l) :
    Solves F he ha h1 l μ hl (radius D * μ) Z := by
  have hR : radius D * μ ∈ Set.Ioc 0 (radius D * μ) :=
    ⟨mul_pos (h.radius_mem hh hd).1 hμ.1,le_rfl⟩
  have hx := horizontal h hb hh hd hμ hR hp
  refine ⟨WaveSummation.solves h hb hh hd hμ hp,uniform h hb hh hd hμ hR hp,
    ?_,absolute h hb hh hd hμ hR hp,fun r hr x y => (hx r hr x y).1,?_,?_⟩
  · intro r hr x y
    have hf := wave_profile h hb hh hd hμ hR r hr x y
    refine ⟨wave_sum h hb hh hd hμ hR hp r hr x y,hf,?_⟩
    rw [hf]
    exact (WaveAtomGraph.graph h hb hh hd hμ hR hp r hr).2.2.1 x y y.property
  · intro r hr x y
    obtain ⟨d,hd',heq⟩ := radial h hb hh hd hμ hR hp r hr x y
    exact ⟨d,hd',heq.trans (hx r hr x y).2⟩
  · intro r₀ s hr₀ hs x y
    exact (evolution h hb hh hd hμ hR hp r₀ s hr₀ hs x y).congr_deriv
      (hx _ ⟨mul_nonneg hr₀ (Real.exp_pos _).le,hs⟩ x y).2

/-- A single family satisfies the estimates of part (b), the weighted
smallness bound of part (c), and the physical equation for the same rows. -/
theorem family {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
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

end Gsqg.WavePhysical
