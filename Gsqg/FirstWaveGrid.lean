module

public import Gsqg.FirstAnalyticMajorant
public import Gsqg.StripWave
public import Gsqg.StarProduct
public import Gsqg.GraphInitial
public import Gsqg.KernelSeries
public import Gsqg.SourceCoupling

@[expose] public section

/-!
# The integer wave as a density on the first lattice

For the wave the correct inclusion is n ↦ nN on coefficient indices.
Neither its analytic norm nor its inverse Fourier transform picks up
a factor of N. Off its integer sublattice the wave vanishes, unlike the
first-strip remainder and the exterior source.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Gsqg.FirstWaveGrid

open Mixed (first firstGrid integers atoms assemble)
open FirstAnalyticMajorant (size peak)
open StarProduct (synth)

variable {N : ℕ}

def put (N : ℕ) (n : ℤ) := n * (N:ℤ)

theorem put_injective (hN : 0 < N) : Function.Injective (put N) :=
  fun _ _ h => mul_right_cancel₀ (show (N:ℤ) ≠ 0 by positivity) h

@[simp] theorem at_put (hN : 0 < N) (n : ℤ) : firstGrid N hN (put N n) = n := by
  simp [put,Mixed.firstGrid_apply,div_eq_mul_inv,hN.ne']

theorem off_put (hN : 0 < N) {j : ℤ} (hj : j ∉ range (put N)) :
    firstGrid N hN j ∉ range integers := by
  rintro ⟨i,hi⟩
  apply hj
  exact ⟨i,(firstGrid N hN).injective ((at_put hN i).trans hi)⟩

theorem tsum_grid {X : Type*} [AddCommMonoid X] [TopologicalSpace X] [T2Space X]
    (hN : 0 < N) {f : ℝ → X} (hf : ∀ k ∉ range integers, f k = 0) :
    ∑' j : ℤ, f (firstGrid N hN j) = ∑' i : ℤ, f i := by
  have hh : Function.support (fun j => f (firstGrid N hN j)) ⊆ range (put N) := by
    intro j hj
    by_contra h
    exact hj (hf _ (off_put hN h))
  exact ((put_injective hN).tsum_eq hh).symm.trans (tsum_congr fun i => congrArg f (at_put hN i))

theorem weighted (hN : 0 < N) {f : ℝ → ℝ≥0∞} (hf : ∀ k ∉ range integers, f k = 0)
    (w : ℝ → ℝ≥0∞) :
    (∫⁻ k, w k * f k ∂first N hN) = ∫⁻ k, w k * f k ∂atoms integers := by
  simp only [first, Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.integers_apply]
  exact tsum_grid (f := fun k => w k * f k) hN (fun k hk => by rw [hf _ hk,mul_zero])


variable {E : Type*} [NormedAddCommGroup E]

def extend (u : ℤ → E) : ℝ → E := assemble 0 u

@[simp] theorem extend_int (u : ℤ → E) (i : ℤ) : extend u i = u i :=
  Mixed.assemble_int _ _ _

theorem extend_out (u : ℤ → E) {k : ℝ} (hk : k ∉ range integers) : extend u k = 0 := by
  simp [extend,assemble,hk]

theorem extend_off (hN : 0 < N) (u : ℤ → E) {j : ℤ} (hj : j ∉ range (put N)) :
    extend u (firstGrid N hN j) = 0 := extend_out _ (off_put hN hj)

theorem extend_zero {u : ℤ → E} (hu : u 0 = 0) : extend u 0 = 0 := by
  simpa using (extend_int u 0).trans hu

theorem integrable_iff (hN : 0 < N) (u : ℤ → E) :
    Integrable (extend u) (first N hN) ↔ Summable (fun i => ‖u i‖) := by
  rw [first,Mixed.integrable_atoms_iff,← (put_injective hN).summable_iff]
  · simp only [Function.comp_def,at_put,extend_int]
  · intro j hj
    rw [extend_off hN u hj,norm_zero]

theorem mass (hN : 0 < N) (u : ℤ → E) (p : ℕ) (ρ l : ℝ) :
    AnalyticGraph.mass (first N hN) p ρ l (extend u) =
      AnalyticGraph.mass (atoms integers) p ρ l (extend u) := by
  unfold AnalyticGraph.mass
  simp_rw [mul_comm ‖_‖ₑ]
  exact weighted hN (fun k hk => by rw [extend_out _ hk,eNorm_zero]) _


/-- This identity also holds for time-dependent analytic radii.
The time supremum precedes the sum over frequencies. -/
theorem size_extend {I : Type*} (hN : 0 < N) (r : I → ℝ) (u : I → ℤ → E) :
    size N r (fun t k => ‖extend (u t) k‖ₑ) =
      ∑' i : ℤ, ⨆ t : I, Wiener.joint 1 (r t) 1 i * ‖u t i‖ₑ := by
  let f := peak r (fun t k => ‖extend (u t) k‖ₑ)
  have hf (k : ℝ) (hk : k ∉ range integers) : f k = 0 := by
    simp [f,peak,extend_out _ hk]
  refine (tsum_grid hN hf).trans ?_
  apply tsum_congr
  intro i
  simp only [f,peak,extend_int]

theorem synthesis [NormedSpace ℂ E] [CompleteSpace E] (hN : 0 < N)
    {u : ℤ → E} (hu : Summable (fun i => ‖u i‖)) (x : ℝ) :
    synth (first N hN) (extend u) x =
      ∑' i : ℤ, Complex.exp (↑((i:ℝ)*x) * Complex.I) • u i := by
  have h := Push.integrable_phase (S := fun k => k) ((integrable_iff hN _).mpr hu) measurable_id x
  let f := fun k : ℝ => Complex.exp (↑(k*x) * Complex.I) • extend u k
  have hf (k : ℝ) (hk : k ∉ range integers) : f k = 0 := by simp [f,extend_out _ hk]
  refine (Mixed.integral_atoms (g := firstGrid N hN) h).trans ((tsum_grid hN hf).trans ?_)
  apply tsum_congr
  intro i
  simp only [f,extend_int]


theorem measurable (hN : 0 < N) (f : ℝ → E) :
    AEStronglyMeasurable f (first N hN) := by
  unfold first Mixed.atoms
  exact aestronglyMeasurable_sum_measure_iff.mpr fun _ => aestronglyMeasurable_dirac

theorem graph (hN : 0 < N) (u : ℤ → E) {p : ℕ} {ρ l : ℝ}
    (hu : AnalyticGraph.IsGraph (atoms integers) p ρ l (extend u)) :
    AnalyticGraph.IsGraph (first N hN) p ρ l (extend u) :=
  ⟨measurable hN _,(mass hN u p ρ l).trans_lt hu.finite⟩

theorem pair {u : ℤ → E} (hu : ∀ i, i ≠ 1 → i ≠ -1 → u i = 0)
    (k : ℝ) (h₁ : k ≠ 1) (h₂ : k ≠ -1) : extend u k = 0 := by
  by_cases h : k ∈ range integers
  · obtain ⟨i,rfl⟩ := h
    rw [Mixed.integers_apply,extend_int]
    exact hu i (by rintro rfl; simp at h₁) (by rintro rfl; simp at h₂)
  · exact extend_out _ h

/-- The Fourier equation with the physical factor iλk on the first
grid. The zero atom requires no value of a singular multiplier. -/
theorem equation [NormedSpace ℂ E] (hN : 0 < N) (u : ℝ → ℤ → E) (g : ℤ → E)
    {s l : ℝ} {J : Set ℝ}
    (hu : ∀ i : ℤ, HasDerivWithinAt (fun t => u t i)
      ((Complex.I * (l:ℂ) * (i:ℂ)) • g i) J s) (j : ℤ) :
    let k := firstGrid N hN j
    HasDerivWithinAt (fun t => extend (u t) k)
      ((Complex.I * (l:ℂ) * (k:ℂ)) • extend g k) J s := by
  by_cases h : j ∈ range (put N)
  · obtain ⟨i,rfl⟩ := h
    simpa only [at_put,extend_int,Complex.ofReal_intCast] using hu i
  · simpa only [extend_off hN _ h,smul_zero] using hasDerivWithinAt_const s J (0:E)


section Frozen
open StripWave
variable {I : Type*} [NormedSpace ℝ E] {Z : ℕ → ℤ → E} {r : I → ℝ}
  {C L R f lo hi ρ B : ℝ}

omit [NormedSpace ℝ E] in
theorem moment_weight (ρ : ℝ) (k : ℤ) (u : E) :
    Wiener.joint 1 ρ 1 k * ((1 + ENNReal.ofReal |(k:ℝ)|) * ‖u‖ₑ) =
      ENNReal.ofReal (weight 1 ρ k * ‖u‖) := by
  simp only [Wiener.joint,Wiener.analytic,Wiener.horizontal,weight,pow_one,one_mul,
    ← ofReal_norm]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add zero_le_one (abs_nonneg _),
    ENNReal.ofReal_one]
  ring

theorem mode_bound (hR : 0 < R) (hρ : 0 ≤ ρ) (hs : Summable (major ρ R Z))
    {q v : ℝ} (hv : v ≤ ρ) (hq : 0 < q) (hq' : q ≤ R) (i : ℤ) :
    weight 1 v i * ‖tail q Z i‖ ≤ R^2 * ∑' n, major ρ R Z (i,n) := by
  have h := (single_mode hR hρ hq hq' hs i).2
  rw [mul_left_comm,inv_mul_le_iff₀ (by positivity)] at h
  have hn : 0 ≤ ∑' n, major ρ R Z (i,n) := tsum_nonneg fun n => by unfold major weight; positivity
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hq.le hq' 2) hn))
  unfold weight
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv (abs_nonneg _))) (sq_nonneg _))
    (norm_nonneg _)


/-- The estimate needed for the tail in the first coupling. The
common majorant has two powers of the horizontal frequency. -/
theorem frozen_size (hN : 0 < N) (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hr : ∀ t, r t ≤ ρ) (q : I → ℝ) (hq : ∀ t, q t ∈ Ioc 0 R)
    (hlo : 0 < lo) (hf : lo ≤ f) (h : Frozen f ρ R B Z) :
    size N r (fun t k => (1 + ENNReal.ofReal |k|) * ‖waveMode Z (q t) k‖ₑ) ≤
      ENNReal.ofReal (R^2 * ((1+lo⁻¹)^2 * (R^2)⁻¹ * B)) := by
  obtain ⟨hs,hb⟩ := h.majorant hR hlo hf
  let u := peak r (fun t k => (1 + ENNReal.ofReal |k|) * ‖waveMode Z (q t) k‖ₑ)
  have hu (k : ℝ) (hk : k ∉ range integers) : u k = 0 := by
    simp [u,peak,waveMode,assemble,hk]
  refine (tsum_grid hN hu).trans_le (le_trans ?_
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (sq_nonneg R))))
  have hn (i : ℤ) : 0 ≤ R^2 * (∑' n, major ρ R Z (i,n)) :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun n => by unfold major weight; positivity)
  rw [← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg hn (hs.prod.mul_left _)]
  apply tsum_le_tsum
  intro i
  dsimp only [u,peak]
  refine iSup_le fun t => ?_
  rw [waveMode,Mixed.assemble_int,moment_weight]
  exact ENNReal.ofReal_le_ofReal (mode_bound hR hρ hs (hr t) (hq t).1 (hq t).2 i)


set_option maxRecDepth 4000 in
theorem first_tail (hN : 0 < N) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hr : ∀ t, r t ≤ f/16) (s : I → ℝ) (hs : ∀ t, s t ≤ 0)
    (h : Frozen f (f/16) (terminal L) (frozenBound C L f) Z) :
    size N r (fun t k => (1 + ENNReal.ofReal |k|) *
        ‖waveMode Z (amplitude L f (s t)) k‖ₑ) ≤
      ENNReal.ofReal (terminal L ^ 2 * (tailConstant lo hi C * L^2)) := by
  have hl := zero_lt_one.trans_le hL
  have hf' := hlo.trans_le hf.1
  exact (frozen_size hN (by unfold terminal; positivity) (by positivity)
    hr (fun t => amplitude L f (s t)) (fun t => ⟨amplitude_pos hl _ _,amplitude_le hl hf' (hs t)⟩)
    hlo hf.1 h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (scale_cost hC hL hf.2) (sq_nonneg _)))

end Frozen

section Scaling
open SourceMajorant (Profile Scaled moment)
open KernelSeries (density measurable_density)
open Wiener (analytic horizontal)
variable {I : Type*} {r : I → ℝ} {l D : ℝ}


theorem strong (u : ℤ → E) : StronglyMeasurable (extend u) := by
  have hc : ContinuousOn (extend u) (range integers)ᶜ :=
    (continuousOn_const (c := (0:E))).congr (fun k hk => extend_out u hk)
  exact hc.stronglyMeasurable_of_countable_compl
    (by rw [compl_compl]; exact countable_range _)

/-- A measurable majorant independent of time for any first-grid
family, even when the time interval is uncountable. -/
theorem scaled (hN : 0 < N) {a b : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ⊤)
    {f : I → Profile} (hf : ∀ t, Measurable (f t)) (hb : size N r f ≤ a * b) :
    ∃ U, moment (first N hN) U ≤ b ∧ ∀ t, Scaled (first N hN) (r t) (f t) a U := by
  let v : Profile := fun k => ⨆ t, analytic (r t) k * f t k
  have h : AEMeasurable v (first N hN) :=
    aemeasurable_sum_measure_iff.mpr fun _ => aemeasurable_dirac
  refine ⟨a⁻¹ • h.mk v,?_,?_⟩
  · have hm : moment (first N hN) (h.mk v) ≤ a*b := by
      refine (SourceMajorant.moment_mono h.ae_eq_mk.symm.le).trans ?_
      rw [FirstAnalyticMajorant.size_eq hN] at hb
      simpa only [moment,v,← ofReal_norm,Real.norm_eq_abs] using hb
    rw [SourceMajorant.moment_scale _ h.measurable_mk]
    exact (mul_le_mul_right hm _).trans_eq
      (by rw [← mul_assoc,ENNReal.inv_mul_cancel ha ha',one_mul])
  · intro t
    refine ⟨hf t,measurable_const.fun_mul h.measurable_mk,?_⟩
    filter_upwards [h.ae_eq_mk] with k hk
    rw [smul_smul,ENNReal.mul_inv_cancel ha ha',one_smul,← hk]
    exact le_iSup (fun s => analytic (r s) k * f s k) t


theorem density_size (hl : 0 ≤ l) (hD : 1 ≤ D) (h : l ≤ D) (x : I → ℝ → E) :
    size N r (fun t => density l (x t)) ≤
      ENNReal.ofReal D * size N r (fun t k => (1+ENNReal.ofReal |k|) * ‖x t k‖ₑ) := by
  rw [← FirstAnalyticMajorant.size_mul]
  apply tsum_le_tsum
  intro i
  apply iSup_mono
  intro t
  let k := (i:ℝ) / N
  have hd := zero_le_one.trans hD
  have hconv : 1+horizontal l k ≤ ENNReal.ofReal D * (1+ENNReal.ofReal |k|) := by
    rw [horizontal,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hD,mul_le_mul_of_nonneg_right h (abs_nonneg k)])
  exact mul_le_mul_right ((mul_le_mul_right hconv ‖x t k‖ₑ).trans_eq (by ac_rfl)) _

open StripWave
variable [NormedSpace ℝ E] {Z : ℕ → ℤ → E} {C L f lo hi : ℝ}

set_option maxRecDepth 4000 in
theorem tail_scaled (hN : 0 < N) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hr : ∀ t, r t ≤ f/16) (s : I → ℝ) (hs : ∀ t, s t ≤ 0)
    (hD : 1 ≤ D) (hd : f ≤ D)
    (h : Frozen f (f/16) (terminal L) (frozenBound C L f) Z) :
    ∃ U, moment (first N hN) U ≤ ENNReal.ofReal (D * tailConstant lo hi C) ∧
      ∀ t, Scaled (first N hN) (r t)
        (density f (waveMode Z (amplitude L f (s t))))
        (ENNReal.ofReal (L^2 * (terminal L)^2)) U := by
  have hl := zero_lt_one.trans_le hL
  have hd' := zero_lt_one.trans_le hD
  have hw : 0 < terminal L := by unfold terminal; positivity
  refine scaled hN (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
    (fun t => measurable_density (strong _) f) ?_
  refine ((density_size (hlo.trans_le hf.1).le hD hd _).trans
    (mul_le_mul_right (first_tail hN hL hC hlo hf hr s hs h) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hd'.le,← ENNReal.ofReal_mul (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end Scaling

section Pair

open SourceMajorant (Profile Scaled moment)
open KernelSeries (density measurable_density)
open Wiener (analytic horizontal)
open StripWave

variable [NormedSpace ℝ E] {L f ρ : ℝ}


def seedBound (f ρ : ℝ) (u : ℤ → E) : Profile :=
  analytic ρ * density f (extend u)

omit [NormedSpace ℝ E] in
theorem pair_mass (hN : 0 < N) {u : ℤ → E} (hu : ∀ i, i ≠ 1 → i ≠ -1 → u i = 0) :
    moment (first N hN) (seedBound f ρ u) =
      2 * analytic ρ 1 * (1 + horizontal f 1) * (‖u 1‖ₑ + ‖u (-1)‖ₑ) := by
  have hz (k : ℝ) (hk : k ∉ range integers) : seedBound f ρ u k = 0 := by
    simp [seedBound,density,extend_out _ hk]
  unfold moment
  rw [weighted hN hz]
  simp only [Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.integers_apply]
  rw [tsum_eq_sum (s := ({1,-1} : Finset ℤ))]
  · simp [seedBound,analytic,horizontal,density,← ofReal_norm,Real.norm_eq_abs]
    ring
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [seedBound,density,hu i hi.1 hi.2]

set_option maxRecDepth 5000 in
theorem pair_scaled (hN : 0 < N) (u : ℤ → E) (hL : 0 < L) (hf : 0 < f)
    {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ ρ) :
    Scaled (first N hN) t (density f (amplitude L f s • extend u))
      (ENNReal.ofReal (terminal L)) (seedBound f ρ u) := by
  have hm : StronglyMeasurable (amplitude L f s • extend u) :=
    stronglyMeasurable_const.smul (strong u)
  refine ⟨measurable_density hm f,
    (Wiener.measurable_analytic ρ).mul (measurable_density (strong u) f),?_⟩
  apply Eventually.of_forall
  intro k
  have hc : analytic t k ≤ analytic ρ k :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (abs_nonneg k)))
  have ha : ‖amplitude L f s‖ₑ ≤ ENNReal.ofReal (terminal L) := by
    rw [← ofReal_norm,Real.norm_of_nonneg (amplitude_pos hL _ _).le]
    exact ENNReal.ofReal_le_ofReal (amplitude_le hL hf hs)
  simp only [seedBound,Pi.mul_apply,density,Pi.smul_apply,smul_eq_mul,eNorm_smul]
  exact (mul_le_mul' hc (mul_le_mul_left (mul_le_mul_left ha _) _)).trans_eq (by ac_rfl)

end Pair


open StripWave
open SourceMajorant (moment)
open VerticalJet (Jet)

set_option maxRecDepth 5000 in
theorem coupling_inputs {A : Set ℝ} [CompactSpace A] {P : GraphLinear.Data A}
    {I : Type*} {Z : ℕ → ℤ → Jet A 1} {u : ℤ → Jet A 1}
    {L C lo hi D : ℝ} {r : I → ℝ}
    (hN : 0 < N) (hL : 1 ≤ L) (hC : 0 ≤ C) (hlo : 0 < lo)
    (hf : P.L ∈ Icc lo hi) (hD : 1 ≤ D) (hd : P.L ≤ D)
    (hu : ∀ i, i ≠ 1 → i ≠ -1 → u i = 0)
    (hr : ∀ t, r t ≤ P.L/16) (s : I → ℝ) (hs : ∀ t, s t ≤ 0)
    (h : Frozen P.L (P.L/16) (terminal L) (frozenBound C L P.L) Z) :
    ∃ U, moment (first N hN) U ≤ ENNReal.ofReal (D * tailConstant lo hi C) ∧
      ∀ t, SourceCoupling.Inputs (first N hN) P (r t)
        0 (amplitude L P.L (s t) • extend u) (waveMode Z (amplitude L P.L (s t)))
        0 (ENNReal.ofReal (terminal L)) (ENNReal.ofReal (L^2 * (terminal L)^2))
        0 (seedBound P.L (P.L/16) u) U := by
  obtain ⟨U,hU,hw⟩ := tail_scaled hN hL hC hlo hf hr s hs hD hd h
  refine ⟨U,hU,fun t => ⟨stronglyMeasurable_zero,
    stronglyMeasurable_const.smul (strong u),strong _,?_,
    pair_scaled hN u (zero_lt_one.trans_le hL) (hlo.trans_le hf.1) (hs t) (hr t),
    hw t,?_⟩⟩
  · refine ⟨KernelSeries.measurable_density stronglyMeasurable_zero _,measurable_const,?_⟩
    exact Eventually.of_forall fun k => by simp [KernelSeries.density,← ofReal_norm]
  · intro k hk hk'
    rw [Pi.smul_apply,pair hu k hk hk',smul_zero]

section Projection
open scoped Gsqg.GraphFront
open Weighted (Front both)
variable {F : Front} {Z : ℕ → ℤ → Jet (both F) 2}
    {f ρ R B : ℝ}

def lower (Z : ℕ → ℤ → Jet (both F) 2) (n : ℕ) (i : ℤ) :=
  GraphFront.lower F (show 1 ≤ 2 by omega) (Z n i)

theorem frozen_lower (hR : 0 ≤ R) (h : Frozen f ρ R B Z) :
    Frozen f ρ R B (lower Z) := by
  have he (n i) : weight f ρ i * ‖lower Z n i‖ ≤ weight f ρ i * ‖Z n i‖ :=
    mul_le_mul_of_nonneg_left
      ((GraphInitial.lower_norm (show 1 ≤ 2 by omega) (Z n i)).trans_le
        (GraphInitial.size_le (show 1 ≤ 2 by omega) (Z n i))) (by unfold weight; positivity)
  have hs (n) := Summable.of_nonneg_of_le (fun _ => by unfold weight; positivity)
    (he n) (h.frequency n)
  have ht (n : ℕ) := mul_le_mul_of_nonneg_left
    ((hs n).tsum_le_tsum (he n) (h.frequency n)) (pow_nonneg hR (n+2))
  have hu := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hR _) (tsum_nonneg fun _ => by unfold weight; positivity))
    ht h.series
  exact ⟨hs,hu,(hu.tsum_le_tsum ht h.series).trans h.estimate⟩



/-- The projection used for the source estimate commutes with the
infinite tail, including on the complement of the integer sublattice. -/
theorem wave_lower (hR : 0 < R) (hρ : 0 ≤ ρ) (hf : 0 < f) (h : Frozen f ρ R B Z)
    {s : ℝ} (hs : s ∈ Ioc 0 R) (k : ℝ) :
    waveMode (lower Z) s k =
      GraphFront.lower F (show 1 ≤ 2 by omega) (waveMode Z s k) := by
  by_cases hk : k ∈ range integers
  · obtain ⟨i,rfl⟩ := hk
    have hu := (single_mode hR hρ hs.1 hs.2 (h.majorant hR hf le_rfl).1 i).1
    let π := (GraphFront.lower F (show 1 ≤ 2 by omega)).restrictScalars ℝ
    simp only [Mixed.integers_apply,waveMode,Mixed.assemble_int,tail]
    exact ((π.map_tsum hu.of_norm).trans (tsum_congr fun n => π.map_smul _ _)).symm
  · simp [waveMode,assemble,hk]

end Projection

end Gsqg.FirstWaveGrid
