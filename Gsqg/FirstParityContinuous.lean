module

public import Gsqg.FirstNonlinearOperator
public import Gsqg.FirstParity
public import Gsqg.FirstResidualIdentity
public import Gsqg.FirstNonlinear
public import Gsqg.SlowContinuous
public import Gsqg.SlowCoefficient

@[expose] public section

/-!
# Strong continuity of first-strip residual coefficients

In the first-strip selection the time supremum of the input has a small
summable horizontal moment. Integrate each homogeneous term directly
in the vertical jet space. The resulting geometric tail is uniform in
both time and horizontal position, including at the endpoint of the
smallness assumption. Recover one grid coefficient at a time by Fourier
averaging before imposing the projection to nonzero outputs.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal Gsqg.GraphFront
namespace Gsqg.FirstParityContinuous
open Weighted (Front both)
open VerticalJet (Jet component coordCLM)
open GraphLinear (Data)
open GraphLinearJet (space)
open Mixed (first firstGrid)
open FirstParity (Coeff wave)
open GraphRemainder (residualTerm)
open Multilinear (frequencies)
open StarProduct (synth)

variable {I : Type*} {N : ℕ} {F : Front} {D : ℝ}
    (hN : 0 < N) (P : Data (both F))
    {z : I → space (first N hN) P.L (both F)}

def size (P : Data (both F)) := SlowCoefficient.constant P.α P.c (fun y => P.p y) 1

theorem size_nonneg : 0 ≤ size P := SlowCoefficient.constant_nonneg ..

def cost (P : Data (both F)) (q : ℕ) :=
  size P * ((q+2 : ℕ) : ℝ)^2 * 8^(q+2)

theorem cost_nonneg (q : ℕ) : 0 ≤ cost P q := by
  have h := size_nonneg P
  unfold cost
  positivity

def cap (P : Data (both F)) (q : ℕ) := cost P q * (1/32)^(q+2)

theorem summable : Summable (cap P) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/4:ℝ)‖ < 1)).mul_left (size P)
  apply ((summable_nat_add_iff 2).mpr h).congr
  intro q
  rw [cap,cost,mul_assoc _ (8^(q+2)),← mul_pow]
  norm_num [mul_assoc]

/-- Keep the time supremum inside the frequency integral, with the same
set of frequencies for every input time. -/
theorem budget (hD : 1 ≤ D) (hl : P.L ≤ D)
    (hs : ENNReal.ofReal D *
      FirstNonlinear.jets N (fun _ => 0) (fun t => (z t).val) ≤ 1/32) :
    ∃ b : ℝ → ℝ, Integrable b (first N hN) ∧ (∀ k, 0 ≤ b k) ∧
      (∫ k, b k ∂first N hN) ≤ 1/32 ∧
      ∀ᵐ k ∂first N hN, ∀ s, (1+P.L*|k|) * ‖(z s).val k‖ ≤ b k := by
  let g := fun k => ⨆ t, KernelSeries.density P.L (z t).val k
  have hg := FirstNonlinear.atomic hN g
  have hb : (∫⁻ k, g k ∂first N hN) ≤ 1/32 := by
    have h := (FirstNonlinear.jets_plain (N := N) (r := fun _ => 0)
      P.scale hD hl (fun t => (z t).val)).trans hs
    simpa only [g,FirstNonlinear.plain,first,Mixed.atoms,lintegral_sum_measure,
      lintegral_dirac,Mixed.firstGrid_apply,Wiener.analytic,zero_mul,
      Real.exp_zero,ENNReal.ofReal_one,one_mul] using h
  have hf := (hb.trans_lt (by finiteness)).ne
  refine ⟨fun k => (g k).toReal,integrable_toReal_of_lintegral_ne_top hg hf,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · rw [integral_toReal hg (ae_lt_top' hg hf)]
    exact (ENNReal.toReal_mono (by finiteness) hb).trans_eq (by norm_num)
  filter_upwards [ae_lt_top' hg hf] with k hk
  intro s
  have h := ENNReal.toReal_mono hk.ne (le_iSup
    (fun t => KernelSeries.density P.L (z t).val k) s)
  rw [KernelSeries.density,Wiener.horizontal,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one,
    ENNReal.toReal_ofReal (mul_nonneg P.scale (abs_nonneg _)),toReal_eNorm,mul_comm] at h
  exact h

def family (v : space (first N hN) P.L (both F)) (q : ℕ) :=
  GraphLinearJet.family P (fun _ : Fin (q+2) => v)

def term (v : space (first N hN) P.L (both F)) (q : ℕ) (x : ℝ) :=
  ∫ k, (family hN P v q).coefficientJet x k ∂frequencies (Fin (q+2)) (first N hN)

theorem term_integrable (v : space (first N hN) P.L (both F)) (q : ℕ) (x : ℝ) :
    Integrable ((family hN P v q).coefficientJet x)
      (frequencies (Fin (q+2)) (first N hN)) := by
  have hd (a : Option (Fin (q+2)) → ℕ) := GraphSlots.vertical_domain (a := a) (family hN P v q) (le_refl (0:ℝ))
    (fun _ => GraphSlots.of_full (GraphLinearJet.space_graph P.scale v))
  exact (family hN P v q).coefficientJet_integrable x
    (hd 0 (by simp)) (fun a ha => hd a ha.le)

/-- Lift an almost everywhere statement to the finitely many input slots. -/
theorem lift {n : ℕ} {R : ℝ → Prop} (hr : ∀ᵐ k ∂first N hN, R k) :
    ∀ᵐ k ∂frequencies (Fin n) (first N hN), ∀ i, R (k i) :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => first N hN) i).ae hr

variable {b : ℝ → ℝ}

theorem dominated (hb : ∀ᵐ k ∂first N hN, ∀ s, (1+P.L*|k|) * ‖(z s).val k‖ ≤ b k)
    (s : I) (q : ℕ) (x : ℝ) :
    ∀ᵐ k ∂frequencies (Fin (q+2)) (first N hN),
      ‖(family hN P (z s) q).coefficientJet x k‖ ≤ cost P q * ∏ i, b (k i) := by
  filter_upwards [lift (n := q+2) hN hb] with k hk
  have h := SlowCoefficient.bound_phase (family hN P (z s) q) k x
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg P.scale (abs_nonneg (∑ i, k i))))) ?_
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (cost_nonneg P q))
  have hL := P.scale
  exact Finset.prod_le_prod₀ (fun i _ => by change 0 ≤ (1+P.L*|k i|) * ‖(z s).val (k i)‖; positivity)
    (fun i _ => hk i s)

theorem term_bound (hi : Integrable b (first N hN)) (hb₀ : ∀ k, 0 ≤ b k)
    (hh : (∫ k, b k ∂first N hN) ≤ 1/32)
    (hb : ∀ᵐ k ∂first N hN, ∀ s, (1+P.L*|k|) * ‖(z s).val k‖ ≤ b k)
    (s : I) (q : ℕ) (x : ℝ) :
    ‖term hN P (z s) q x‖ ≤ cap P q := by
  have hu := (Integrable.fintype_prod (fun _ : Fin (q+2) => hi)).const_mul (cost P q)
  unfold term
  refine (norm_integral_le_of_norm_le hu (dominated hN P hb s q x)).trans ?_
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : Fin (q+2) => first N hN) (fun _ => b)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (integral_nonneg hb₀) hh _) (cost_nonneg P q)

variable [TopologicalSpace I] [FirstCountableTopology I]

theorem term_continuous (hi : Integrable b (first N hN))
    (hb : ∀ᵐ k ∂first N hN, ∀ s, (1+P.L*|k|) * ‖(z s).val k‖ ≤ b k)
    (hz : ∀ j : ℤ, Continuous (fun t => (z t).val ((j:ℝ)/N))) (q : ℕ) :
    Continuous (fun p : I × ℝ => term hN P (z p.1) q p.2) := by
  have hu := (Integrable.fintype_prod (fun _ : Fin (q+2) => hi)).const_mul (cost P q)
  refine continuous_of_dominated (F := fun p : I × ℝ =>
    (family hN P (z p.1) q).coefficientJet p.2)
    (fun p => (term_integrable hN P (z p.1) q p.2).1)
    (fun p => dominated hN P hb p.1 q p.2) hu ?_
  have ht : ∀ᵐ k ∂first N hN, Continuous (fun t => (z t).val k) :=
    Mixed.ae_atoms_iff.mpr (fun j => hz j)
  filter_upwards [lift (n := q+2) hN ht] with k hk
  exact SlowContinuous.continuous_phase (α := P.α) (χ := P.χ) (c := P.c)
    (q := fun y => P.p y) (fun p : I × ℝ => family hN P (z p.1) q)
    (fun _ => k) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    continuous_const continuous_const (fun i => (hk i).comp continuous_fst) continuous_snd

theorem term_value (v : space (first N hN) P.L (both F)) (q : ℕ) (x : ℝ) (y : both F) :
    coordCLM (both F) 1 0 y (term hN P v q x) = residualTerm P 0 v 0 q x y := by
  rw [FirstResidualIdentity.origin,GraphDirectional.diagonal,GraphLinearJet.form_eq,
    term,← (coordCLM (both F) 1 0 y).integral_comp_comm (term_integrable hN P v q x)]
  exact integral_congr_ae (ae_of_all _ fun k =>
    (family hN P v q).coefficientJet_zero x k y)

variable {G : I → Coeff F}

theorem joint (hD : 1 ≤ D) (hl : P.L ≤ D)
    (hs : ENNReal.ofReal D *
      FirstNonlinear.jets N (fun _ => 0) (fun t => (z t).val) ≤ 1/32)
    (hz : ∀ j : ℤ, Continuous (fun t => (z t).val ((j:ℝ)/N)))
    (h : ∀ s t (y : both F), HasSum (fun q => residualTerm P 0 (z s) 0 q t y)
      (component (both F) 1 0 (synth (first N hN) (G s) t) y)) :
    Continuous (fun p : I × ℝ => synth (first N hN) (G p.1) p.2) ∧
      ∀ s x, ‖synth (first N hN) (G s) x‖ ≤ ∑' q, cap P q := by
  obtain ⟨b,hi,hb₀,hh,hb⟩ := budget hN P hD hl hs
  have hd := term_bound hN P hi hb₀ hh hb
  have he (s : I) (x : ℝ) :
      (∑' q, term hN P (z s) q x) = synth (first N hN) (G s) x := by
    have ht := (summable P).of_norm_bounded (fun q => hd s q x)
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    apply ContinuousMap.ext
    intro y
    have hy := ht.hasSum.map (coordCLM (both F) 1 0 y) (coordCLM (both F) 1 0 y).continuous
    simp only [Function.comp_def,term_value] at hy
    exact hy.unique (h s x y)
  constructor
  · simp_rw [← he]
    exact continuous_tsum (term_continuous hN P hi hb hz) (summable P)
      (fun q p => hd p.1 q p.2)
  intro s x
  rw [← he]
  have ht : Summable (fun q => ‖term hN P (z s) q x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hd s q x) (summable P)
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun q => hd s q x) (summable P))

theorem average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : I → ℝ → E) (hc : Continuous (fun p : I × ℝ => U p.1 p.2))
    {K : ℝ} (hb : ∀ s x, ‖U s x‖ ≤ K) (j : ℤ) (N : ℕ) :
    let A := fun s (x : ℝ) => wave (-j) x • U s ((N:ℝ)*x)
    Continuous (fun s => ∫ x in Icc (-π) π, A s x) ∧
    ∀ s, IntegrableOn (A s) (Icc (-π) π) := by
  intro A
  have hv (s : I) : Continuous (A s) := by
    have hw : Continuous (wave (-j)) := by unfold wave Multilinear.phase; fun_prop
    have h : Continuous (fun x : ℝ => (s,(N:ℝ)*x)) := by fun_prop
    exact hw.smul (hc.comp h)
  have hi (s : I) : IntegrableOn (A s) (Icc (-π) π) :=
    (hv s).continuousOn.integrableOn_compact isCompact_Icc
  have hA : Continuous (fun s => ∫ x in Icc (-π) π, A s x) := by
    refine continuous_of_dominated (F := A) (fun s => (hi s).1) ?_
      (integrableOn_const (C := K) (isCompact_Icc.measure_lt_top (μ := volume)).ne) ?_
    · intro s
      filter_upwards with x
      simp only [A,norm_smul,wave,Multilinear.norm_phase,one_mul]
      exact hb s _
    · filter_upwards with x
      have h : Continuous (fun s : I => (s,(N:ℝ)*x)) := by fun_prop
      exact (continuous_const (y := wave (-j) x)).smul (hc.comp h)
  exact ⟨hA,hi⟩

set_option maxHeartbeats 650000 in
/-- Recover a complete vertical jet, so that continuity is in the strong
norm including the first vertical derivative. -/
theorem extract (hG : ∀ s, Integrable (G s) (first N hN))
    (hc : Continuous (fun p : I × ℝ => synth (first N hN) (G p.1) p.2))
    {K : ℝ} (hb : ∀ s x, ‖synth (first N hN) (G s) x‖ ≤ K) (j : ℤ) :
    Continuous (fun s => G s ((j:ℝ)/N)) := by
  let A := fun s x => wave (-j) x • synth (first N hN) (G s) (N*x)
  obtain ⟨hA,hi⟩ := average (fun s => synth (first N hN) (G s)) hc hb j N
  refine ((continuous_const (y := ((↑(2*π : ℝ) : ℂ)⁻¹))).smul hA).congr ?_
  intro s
  symm
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  let L := coordCLM (both F) 1 0 y
  change L (G s (firstGrid N hN j)) =
    L (((↑(2*π : ℝ) : ℂ)⁻¹) • ∫ x in Icc (-π) π, A s x)
  rw [map_smul,← L.integral_comp_comm (hi s)]
  have hh := FirstParity.recover (L.integrable_comp (hG s)) j
  simp only [StarProduct.synth_map L (hG s)] at hh
  simpa only [A,map_smul,smul_eq_mul] using hh

/-- Every integrable representative of the actual residual has continuous
coefficients at every atom of the first grid, including the zero output. -/
theorem residual (hD : 1 ≤ D) (hl : P.L ≤ D)
    (hs : ENNReal.ofReal D *
      FirstNonlinear.jets N (fun _ => 0) (fun t => (z t).val) ≤ 1/32)
    (hz : ∀ j : ℤ, Continuous (fun t => (z t).val ((j:ℝ)/N)))
    (hG : ∀ s, Integrable (G s) (first N hN))
    (h : ∀ s t (y : both F), HasSum (fun q => residualTerm P 0 (z s) 0 q t y)
      (component (both F) 1 0 (synth (first N hN) (G s) t) y)) (j : ℤ) :
    Continuous (fun s => G s ((j:ℝ)/N)) := by
  obtain ⟨hc,hb⟩ := joint hN P hD hl hs hz h
  exact extract hN hG hc hb j

section First
open FirstSourceControl (Times R)
open FirstNonlinear (System Represents values jets)
open FirstMass (Family Admissible)
open KernelCutoff (fullData)
open FirstAnalyticMajorant (peak)
open Wiener (joint analytic)

variable {L l B : ℝ} {x : Family F} {U V : Times L → Coeff F}

theorem drop_radius (hr : ∀ t, 0 ≤ R L l t)
    (hu : ENNReal.ofReal D * jets N (R L l) U ≤ 1/32) :
    ENNReal.ofReal D * jets N (fun _ => 0) U ≤ 1/32 := by
  refine le_trans (mul_le_mul_right ?_ _) hu
  unfold jets FirstAnalyticMajorant.size peak
  refine tsum_le_tsum fun j => iSup_mono fun t => ?_
  apply mul_le_mul_left
  unfold Wiener.joint
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (Real.exp_monotone
    (mul_le_mul_of_nonneg_right (hr t) (abs_nonneg _)))

theorem projected (hc : ∀ j : ℤ, Continuous (fun t => U t ((j:ℝ)/N))) (j : ℤ) :
    ContinuousOn (FirstParity.projected hN U j) (Icc (-(L^40)) 0) := by
  by_cases hj : j = 0
  · subst j
    exact continuousOn_const (c := (0 : Jet (both F) 1))
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hc j).congr
  intro t
  exact (FirstParity.projected_apply hj t).symm

set_option maxHeartbeats 550000 in
/-- Apply the result separately to the finite-cutoff total graph and to
the full-kernel wave. Their difference preserves output parity and is
continuous before selection of nonzero modes. -/
theorem system (s : System hN P L l D B) (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hw : FirstParity.Input hN (values s.w))
    (hc : ∀ j : ℤ, Continuous (fun t => (s.w t).val ((j:ℝ)/N)))
    (hx : Admissible L l N x)
    (hG : Represents hN P 0 (s.w+s.u x) 0 U)
    (hH : Represents hN (fullData P) 0 s.w 0 V) :
    FirstParity.Output hN (U-V) ∧ ∀ j : ℤ, Continuous (fun t => (U-V) t ((j:ℝ)/N)) := by
  have hu : FirstParity.Input hN (values (s.u x)) :=
    FirstParity.admissible hN hx (s.grid x hx)
  have ha : FirstParity.Input hN (values (s.w+s.u x)) := hw.add hu
  have hg : FirstParity.Output hN U :=
    FirstParity.residual P (x := 0) (u := s.w+s.u x) (v := 0) hχ
      FirstParity.input_zero ha FirstParity.input_zero hG.integrable hG.series
  have hh : FirstParity.Output hN V :=
    FirstParity.residual (fullData P) (x := 0) (u := s.w) (v := 0) (fun _ => rfl)
      FirstParity.input_zero hw FirstParity.input_zero hH.integrable hH.series
  have ht (j : ℤ) : Continuous (fun t => ((s.w+s.u x) t).val ((j:ℝ)/N)) := by
    have he (t : Times L) : ((s.w+s.u x) t).val ((j:ℝ)/N) =
        (s.w t).val ((j:ℝ)/N) + x j t := by
      rw [← s.grid x hx t j]
      rfl
    simp_rw [he]
    exact (hc j).add (continuousOn_iff_continuous_domRestrict.mp (hx.cont j))
  have hs := s.small (FirstSourceControl.zero_mem L l N)
  rw [s.total_zero] at hs
  refine ⟨hg.sub hh,fun j => ?_⟩
  exact (residual hN P (z := s.w+s.u x) s.one s.upper
      (drop_radius s.radius (s.small hx)) ht hG.integrable hG.series j).sub
    (residual hN (fullData P) (z := s.w) s.one s.upper
      (drop_radius s.radius hs) hc hH.integrable hH.series j)

end First

end Gsqg.FirstParityContinuous
