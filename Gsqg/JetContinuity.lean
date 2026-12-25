module

public import Gsqg.PicardVelocity
public import Gsqg.CommonBounds

@[expose] public section

/-!
# Smooth dependence in ou:local(ii)

These lemmas identify uniform convergence of the spatial derivatives with
uniform convergence in all Sobolev norms, on an unshortened closed slab.
The estimates also apply to passive fields on the same flow.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ContDiff
namespace Gsqg.JetContinuity
open SobolevEmbedding PicardVelocity UniformDecay

variable {S α : ℝ} {u : ℕ → Path} {w : Path}

theorem vanishing_energy (h : Vanishing S u) (hu : Slices S u) (m : ℕ) :
    Tendsto (fun p : Samples => energy m (u p.1 p.2.1)) (slabFilter S) (𝓝 0) := by
  induction m generalizing u with
  | zero =>
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he := Metric.tendsto_nhds.mp (h 0) (√(ε/2)) (by positivity)
    rw [slabFilter, eventually_prod_principal_iff] at he ⊢
    filter_upwards [he] with i hi
    intro p hp
    have hb (x : Point) (_ : x ∈ cell) : |u i p.1 x| ≤ √(ε/2) := by
      simpa [Real.dist_eq, size, norm_iteratedFDeriv_zero] using (hi (p.1,x) ⟨hp.1,trivial⟩).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (energy_nonneg _ _)]
    refine (JetEnergy.energy_zero_le (hu i p.1 hp.1).1.continuous hb).trans_lt ?_
    rw [Real.sq_sqrt (by positivity)]
    exact half_lt_self hε
  | succ m ih =>
    have hs (e : Point) : Slices S (fun i => spatial e (u i)) :=
      fun i t ht => Decay.smooth_periodic_deriv (hu i t ht) e
    have ht := ((ih h hu).add (ih (h.spatial hu (1,0)) (hs _))).add
      (ih (h.spatial hu (0,1)) (hs _))
    rw [add_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [slab_time S] with p hp
    exact (JetEnergy.energy_succ (hu p.1 p.2.1 hp) m).symm

theorem energy_of_jets (h : Jets S u w) (hu : Slices S u)
    (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) (m : ℕ) :
    ConvergesAt (Icc 0 S) u w m := by
  intro ε hε
  have hs : Slices S (fun i => u i - w) := fun i t ht => smooth_sub (hu i t ht) (hw t ht)
  have he := (vanishing_energy ((jets_iff hu hw).mp h) hs m).eventually (gt_mem_nhds hε)
  rw [slabFilter, eventually_prod_principal_iff, eventually_atTop] at he
  obtain ⟨N,hN⟩ := he
  exact ⟨N,fun i hi t ht => hN i hi (t,0) ⟨ht,trivial⟩⟩

theorem jets_of_energy (h : ∀ m, ConvergesAt (Icc 0 S) u w m) (hu : Slices S u)
    (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) : Jets S u w := by
  apply (jets_iff hu hw).mpr
  intro m
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos := Shear.embedding_nonneg m
  let δ := ε / (Shear.embedding m + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N,hN⟩ := h (m + 2) (δ^2) (by positivity)
  rw [slabFilter, eventually_prod_principal_iff]
  filter_upwards [eventually_ge_atTop N] with i hi
  intro p hp
  rw [Real.dist_eq, sub_zero, size, abs_norm]
  have he : Shear.H (m + 2) (u i p.1 - w p.1) ≤ δ :=
    (Real.sqrt_le_sqrt (hN i hi p.1 hp.1).le).trans_eq (Real.sqrt_sq hδ.le)
  have hd := Shear.spatial_bound (smooth_sub (hu i p.1 hp.1) (hw p.1 hp.1)) m p.2
  refine (hd.trans (mul_le_mul_of_nonneg_left he hpos)).trans_lt ?_
  have hδε : (Shear.embedding m + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith

/-- Two descriptions of the topology used for the scalar and passive fields. -/
theorem jets_iff_energy (hu : Slices S u) (hw : ∀ t ∈ Icc 0 S, SmoothPeriodic (w t)) :
    Jets S u w ↔ ∀ m, ConvergesAt (Icc 0 S) u w m :=
  ⟨fun h => energy_of_jets h hu hw, fun h => jets_of_energy h hu hw⟩

/-- Uniform higher bounds and L² stability yield convergence at all orders. -/
theorem upgrade (hu : Slices S u) (hw : Regular S w)
    (hc : ConvergesAt (Icc 0 S) u w 0)
    (hb : ∀ n, ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy n (u i t) ≤ C)
    (m : ℕ) : ConvergesAt (Icc 0 S) u w m := by
  obtain ⟨C,hC⟩ := hb (2*m)
  obtain ⟨b,hb',hb₁⟩ := hw.bound (2*(2*m))
  obtain ⟨E,hE⟩ := hw.envelope_bound 0
  let B := fun k => b k * E
  have hB (t : ℝ) (ht : t ∈ Icc 0 S) : energy (2*m) (w t) ≤ ∑' k, B k := by
    refine (Decay.summable_sobolev (hw.slice ht) _).tsum_le_tsum ?_ (hb'.mul_right E)
    intro k
    have hd := hb₁ k t ht
    rw [sq, ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (Decay.sobolevWeight_le _ k)
      (norm_nonneg _)).trans hd) ((Decay.norm_fourier_le _ _).trans (hE t ht))
      (norm_nonneg _) ((mul_nonneg (pow_nonneg (Decay.weight_pos k).le _)
        (norm_nonneg _)).trans hd)
  let M := 2*(|C| + |∑' k, B k|) + 1
  have hM : 0 < M := by unfold M; positivity
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε^2 / M) (by positivity)
  refine ⟨N,fun i hi t ht => ?_⟩
  have hub : energy (2*m) (u i t - w t) ≤ M :=
    (energy_sub (hu i t ht) (hw.slice ht) _).trans (by
      unfold M
      linarith [hC i t ht, hB t ht, le_abs_self C, le_abs_self (∑' k, B k)])
  exact (sq_lt_sq₀ (energy_nonneg _ _) hε.le).mp
    (((interpolate (smooth_sub (hu i t ht) (hw.slice ht)) m).trans
      (mul_le_mul_of_nonneg_left hub (energy_nonneg _ _))).trans_lt
      ((lt_div_iff₀ hM).mp (hN i hi t ht)))

section Initial

variable {f : Field}

/-- Higher Sobolev orders dominate lower ones in the angular convention. -/
theorem energy_mono (hf : SmoothPeriodic f) : Monotone (fun n => energy n f) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [JetEnergy.energy_succ hf m]
  exact (le_add_of_nonneg_right (energy_nonneg _ _)).trans
    (le_add_of_nonneg_right (energy_nonneg _ _))

theorem coord_energy (hf : SmoothPeriodic f) (p : List (Fin 2)) (m : ℕ) :
    energy m (MixedDeriv.jet p f) ≤ energy (m + p.length) f := by
  induction p generalizing m with
  | nil => exact le_rfl
  | cons i p ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    refine le_trans ?_ (ih (m+1))
    rw [JetEnergy.energy_succ_jet hf p]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact (le_add_of_nonneg_left (energy_nonneg _ _)).trans
        (le_add_of_nonneg_right (energy_nonneg _ _))
    · exact le_add_of_nonneg_left (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _))

theorem coord_le (hf : SmoothPeriodic f) (p : List (Fin 2)) (m : ℕ) (hp : p.length ≤ m)
    (x : Point) :
    |MixedDeriv.jet p f x| ≤ Shear.embedding 0 * √(energy (2+m) f) := by
  have hs : SmoothPeriodic (MixedDeriv.jet p f) :=
    ⟨MixedDeriv.jet_smooth hf.1 p, MixedDeriv.jet_periodic hf.2 p⟩
  have h := Shear.spatial_bound hs 0 x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ((coord_energy hf p 2).trans (energy_mono hf (Nat.add_le_add_left hp _))))
      (Shear.embedding_nonneg 0))

def Initial (a : ℕ → Field) (f : Field) : Prop :=
  ∀ m, Tendsto (fun n => energy m (a n - f)) atTop (𝓝 0)

theorem Initial.uniform {a : ℕ → Field} (h : Initial a f) (ha : ∀ i, SmoothPeriodic (a i))
    (hf : SmoothPeriodic f) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i (p : List (Fin 2)), p.length ≤ m → ∀ x ∈ cell,
      |MixedDeriv.jet p (a i) x| ≤ A := by
  obtain ⟨C,hC⟩ := (h (2+m)).bddAbove_range
  let D := 2 * (energy (2+m) f + C)
  refine ⟨Shear.embedding 0 * √D, mul_nonneg (Shear.embedding_nonneg _) (Real.sqrt_nonneg _),
    fun i p hp x _ => ?_⟩
  have he : energy (2+m) (a i) ≤ D := by
    have h₁ := energy_sub hf (smooth_sub hf (ha i)) (2+m)
    rw [sub_sub_cancel] at h₁
    have h₂ : energy (2+m) (f - a i) = energy (2+m) (a i - f) := by
      unfold energy
      apply tsum_congr
      intro k
      simp only [Pi.sub_def, Parseval.fourier_sub hf.1.continuous (ha i).1.continuous,
        Parseval.fourier_sub (ha i).1.continuous hf.1.continuous, norm_sub_rev]
    rw [h₂] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hC (mem_range_self i))) (by norm_num))
  exact (coord_le (ha i) p m hp x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (Shear.embedding_nonneg _))

end Initial

section Coupling
open PicardEnergy

variable {f g F G : Field} {θ ψ q r : Path} {v V : Velocity}

/-- The two scalar errors obey one Gronwall inequality. Only derivatives
of the reference solution and its passive field enter the growth rate. -/
theorem coupled_bound (hα : α ≤ 1)
    (h : Solves α f S θ v) (h' : Solves α F S ψ V)
    (k : Step α S g θ q v) (k' : Step α S G ψ r V)
    {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (θ t) x‖ ≤ L)
    (hp : ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (q t) x‖ ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    EnergyUnique.energy (θ t) (ψ t) + EnergyUnique.energy (q t) (r t) ≤
      (EnergyUnique.energy f F + EnergyUnique.energy g G) * Real.exp (S * (3*L)) := by
  let E := fun t => EnergyUnique.energy (θ t) (ψ t) + EnergyUnique.energy (q t) (r t)
  have hc : ContinuousOn E (Icc 0 t) :=
    ((EnergyUnique.energy_continuous h h').add (PicardEnergy.energy_continuous k k')).mono
      (Icc_subset_Icc_right ht.2)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ d, HasDerivAt E d s ∧ d ≤ 3*L * E s := by
    have hs' := Ioo_subset_Ioo_right ht.2 hs
    have hs'' := Ioo_subset_Icc_self hs'
    refine ⟨_, (EnergyUnique.energy_derivative h h' hs').add
      (PicardEnergy.energy_derivative k k' hs'), ?_⟩
    have h1 := EnergyUnique.differential_inequality hα h h' hs'' (ha s hs'')
    have h2 := PicardEnergy.differential_inequality hα k k' hs'' (hp s hs'')
    unfold E
    linarith only [h1,h2,mul_nonneg hL (EnergyUnique.energy_nonneg (q s) (r s))]
  have hg := Lifetime.gronwall ht.1 hc (continuousOn_const (c := 3*L)) hd
  simp only [E,h.initial,h'.initial,k.initial,k'.initial,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
    (add_nonneg (EnergyUnique.energy_nonneg _ _) (EnergyUnique.energy_nonneg _ _)))

theorem energy_zero_flip (hf : SmoothPeriodic f) (hF : SmoothPeriodic F) :
    energy 0 (F - f) = ((2*π)^2)⁻¹ * EnergyUnique.energy f F := by
  rw [energy_zero (smooth_sub hF hf).1.continuous]
  simp only [EnergyUnique.energy, Pi.sub_apply, sub_sq_comm (F _) (f _)]

theorem coupled_normalized (hα : α ≤ 1)
    (h : Solves α f S θ v) (h' : Solves α F S ψ V)
    (k : Step α S g θ q v) (k' : Step α S G ψ r V)
    {L : ℝ} (hL : 0 ≤ L)
    (ha : ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (θ t) x‖ ≤ L)
    (hp : ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (q t) x‖ ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    energy 0 (ψ t - θ t) + energy 0 (r t - q t) ≤
      (energy 0 (F - f) + energy 0 (G - g)) * Real.exp (S * (3*L)) := by
  have h0 := left_mem_Icc.mpr h.positive.le
  have hf := Lifetime.slice h h0
  have hF := Lifetime.slice h' h0
  have hg := k.slice h0
  have hG := k'.slice h0
  rw [h.initial] at hf
  rw [h'.initial] at hF
  rw [k.initial] at hg
  rw [k'.initial] at hG
  rw [energy_zero_flip (Lifetime.slice h ht) (Lifetime.slice h' ht),
    energy_zero_flip (k.slice ht) (k'.slice ht),energy_zero_flip hf hF,
    energy_zero_flip hg hG,← mul_add,← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coupled_bound hα h h' k k' hL ha hp ht) (by positivity)

variable {a b : ℕ → Field} {A B : ℕ → Path} {U : ℕ → Velocity}

/-- Joint stability for active and passive fields on a common time slab. -/
theorem coupled_stability (hα : α ≤ 1)
    (h : Solves α f S θ v) (k : Step α S g θ q v)
    (h' : ∀ i, Solves α (a i) S (A i) (U i))
    (k' : ∀ i, Step α S (b i) (A i) (B i) (U i))
    (ha : Tendsto (fun i => energy 0 (a i - f)) atTop (𝓝 0))
    (hb : Tendsto (fun i => energy 0 (b i - g)) atTop (𝓝 0)) :
    ConvergesAt (Icc 0 S) A θ 0 ∧ ConvergesAt (Icc 0 S) B q 0 := by
  have rθ : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have rq : Regular S q := ⟨k.positive, k.smooth, k.periodic⟩
  obtain ⟨C,hC⟩ := regular_bounded rθ 1
  obtain ⟨D,hD⟩ := regular_bounded rq 1
  simp only [norm_iteratedFDeriv_one] at hC hD
  let L := |C| + |D|
  have hL : 0 ≤ L := by unfold L; positivity
  have hθ (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) (_ : x ∈ cell) :
      ‖fderiv ℝ (θ t) x‖ ≤ L :=
    (hC t ht x).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hq (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) (_ : x ∈ cell) :
      ‖fderiv ℝ (q t) x‖ ≤ L :=
    (hD t ht x).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have ht := (ha.add hb).mul_const (Real.exp (S * (3*L)))
  rw [add_zero, zero_mul] at ht
  constructor <;> intro ε hε <;>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε)) <;>
    refine ⟨N,fun i hi t hs => ?_⟩
  · exact (le_add_of_nonneg_right (energy_nonneg _ _)).trans_lt
      ((coupled_normalized hα h (h' i) k (k' i) hL hθ hq hs).trans_lt (hN i hi))
  · exact (le_add_of_nonneg_left (energy_nonneg _ _)).trans_lt
      ((coupled_normalized hα h (h' i) k (k' i) hL hθ hq hs).trans_lt (hN i hi))

theorem coupled_smooth (hα : α ≤ 1)
    (h : Solves α f S θ v) (k : Step α S g θ q v)
    (h' : ∀ i, Solves α (a i) S (A i) (U i))
    (k' : ∀ i, Step α S (b i) (A i) (B i) (U i))
    (ha : Tendsto (fun i => energy 0 (a i - f)) atTop (𝓝 0))
    (hb : Tendsto (fun i => energy 0 (b i - g)) atTop (𝓝 0))
    (hA : ∀ n, ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy n (A i t) ≤ C)
    (hB : ∀ n, ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy n (B i t) ≤ C) :
    (∀ m, ConvergesAt (Icc 0 S) A θ m) ∧ (∀ m, ConvergesAt (Icc 0 S) B q m) ∧
    Jets S A θ ∧ Jets S B q := by
  obtain ⟨h₁,h₂⟩ := coupled_stability hα h k h' k' ha hb
  have sA : Slices S A := fun i _ ht => Lifetime.slice (h' i) ht
  have sB : Slices S B := fun i _ ht => (k' i).slice ht
  have rθ : Regular S θ := ⟨h.positive, h.smooth, h.periodic⟩
  have rq : Regular S q := ⟨k.positive, k.smooth, k.periodic⟩
  have hA' := upgrade sA rθ h₁ hA
  have hB' := upgrade sB rq h₂ hB
  exact ⟨hA',hB',jets_of_energy hA' sA (fun _ ht => rθ.slice ht),
    jets_of_energy hB' sB (fun _ ht => rq.slice ht)⟩

/-- The smooth joint stability conclusion under a common finite integral
bound. The varying family needs no independent high-order estimates. -/
theorem common_interval (hα : α ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ v) (k : Step α S g θ q v)
    (h' : ∀ i, Solves α (a i) S (A i) (U i))
    (k' : ∀ i, Step α S (b i) (A i) (B i) (U i))
    (ha : Initial a f) (hb : Initial b g)
    {M : ENNReal} (hM : M ≠ ⊤)
    (hint : ∀ i, (∫⁻ t in Ico 0 S, gradSup (A i t)) ≤ M) :
    (∀ m, ConvergesAt (Icc 0 S) A θ m) ∧ (∀ m, ConvergesAt (Icc 0 S) B q m) ∧
    Jets S A θ ∧ Jets S B q := by
  have hs {F : Field} {W Y : Path} {V : Velocity} (s : Step α S F W Y V) : SmoothPeriodic F := by
    rw [← s.initial]
    exact s.slice (left_mem_Icc.mpr s.positive.le)
  have h₁ := ha.uniform (fun i => hs (CommonBounds.active_step (h' i)))
    (hs (CommonBounds.active_step h))
  have h₂ := hb.uniform (fun i => hs (k' i)) (hs k)
  exact coupled_smooth hα h k h' k' (ha 0) (hb 0)
    (CommonBounds.uniform_energy hC hop h' hM hint h₁)
    (CommonBounds.passive_energy hC hop h' hM hint h₁ k' h₂)

end Coupling

end Gsqg.JetContinuity
