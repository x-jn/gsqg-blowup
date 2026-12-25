module

public import Gsqg.GraphInitial

@[expose] public section

/-!
# Dissipation of the actual frozen family in §4

The generator is the one used in the graph estimates. The sign of its
frequency derivative follows from the strict comparisons of Lemma 2.4(i)
on each compressed space. The time derivative of the two parameters is
only required almost everywhere.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal InnerProductSpace
open Gsqg.Weighted (Front Pair H)
open Gsqg.WeightedBlock (Regime physical)
open Gsqg.GraphInitial (diagonal)
open Gsqg.Indefinite (energy block)
namespace Gsqg.GraphDissipation

section Inner
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

private theorem pack_formula (D K : V →L[ℂ] V) (x : Indefinite.Pair V) :
    energy (block (D.restrictScalars ℝ) (K.restrictScalars ℝ)) x =
      Coercivity.form D x.fst + Coercivity.form K x.snd := by
  rw [Indefinite.energy_block, energy, energy, real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ]
  rfl

private theorem positive_deriv {L : ℝ → V →L[ℝ] V} {k : ℝ} (hk : 0 < k)
    (hd : HasDerivAt L (deriv L k) k) (x : V)
    (hm : MonotoneOn (fun k => energy (L k) x) (Ioi 0)) :
    0 ≤ energy (deriv L k) x := by
  have h := ((hasDerivAt_const k x).inner ℝ (hd.clm_apply (hasDerivAt_const k x)))
  simp only [map_zero, add_zero, inner_zero_left] at h
  have hh := hm.derivWithin_nonneg (x := k)
  rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hk)] at hh
  exact le_trans hh h.deriv.le

private theorem velocity_norm (J : Indefinite.Exchange V) (L : V →L[ℝ] V)
    {k : ℝ} (hk : 0 < k) (x : V) : ‖Indefinite.velocity J k L x‖ = k * ‖L x‖ := by
  rw [Indefinite.velocity, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, Indefinite.norm_flat]

end Inner

section Diagonal
variable (F : Front)

/-- Form a real-linear block diagonal operator on the Hilbert pair. -/
def pack : ((H F →L[ℂ] H F) × (H F →L[ℂ] H F)) →L[ℝ] (Pair F →L[ℝ] Pair F) :=
  let i := WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)
  let r := ContinuousLinearMap.restrictScalarsL ℂ (H F) (H F) ℝ ℝ
  let m := ContinuousLinearMap.prodMapL ℝ (H F) (H F) (H F) (H F)
  let j := (ContinuousLinearMap.compL ℝ (Pair F) (H F × H F) (H F × H F)).flip
    i.toContinuousLinearMap
  let k := ContinuousLinearMap.compL ℝ (Pair F) (H F × H F) (Pair F) i.symm.toContinuousLinearMap
  k.comp (j.comp (m.comp (r.prodMap r)))

theorem pack_eq (D K : H F →L[ℂ] H F) :
    pack F (D,K) = block (D.restrictScalars ℝ) (K.restrictScalars ℝ) := rfl

theorem energy_pack (D K : H F →L[ℂ] H F) (x : Pair F) :
    energy (pack F (D,K)) x = Coercivity.form D x.fst + Coercivity.form K x.snd := by
  exact pack_formula D K x

/-- Twice the same multiplication by y on the positive branch. -/
def shear : Pair F →L[ℝ] Pair F :=
  pack F (FrozenParam.shear F, FrozenParam.shear F)

theorem shear_lower (x : Pair F) : 3/4 * ‖x‖^2 ≤ energy (shear F) x := by
  have h (u : H F) : 3/4 * ‖u‖^2 ≤ Coercivity.form (FrozenParam.shear F) u :=
    Weighted.mult_lower F (FrozenParam.coordinate F)
      (fun _ hx => (WeightedBlock.slab F hx).1) u
  rw [shear, energy_pack, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  exact add_le_add (h _) (h _)

variable {α : ℝ} (hα : 0 < α) (h1 : α < 1)

def frequency (k : ℝ) : Pair F →L[ℝ] Pair F :=
  diagonal F hα h1 k 0

theorem diagonal_split (k B : ℝ) :
    diagonal F hα h1 k B = B • shear F + frequency F hα h1 k := by
  change pack F (FrozenParam.family F hα h1 1 (k,B), FrozenParam.family F hα h1 (-1) (k,B)) =
    B • pack F (FrozenParam.shear F,FrozenParam.shear F) +
    pack F (FrozenParam.family F hα h1 1 (k,0), FrozenParam.family F hα h1 (-1) (k,0))
  rw [← map_smul, ← map_add]
  congr 1
  have hs : (0:ℝ) • FrozenParam.shear F = 0 := zero_smul ℝ (FrozenParam.shear F)
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    FrozenParam.family, hs, add_zero] <;> abel

set_option maxHeartbeats 800000 in
theorem freq_analytic {k : ℝ} (hk : 0 < k) :
    AnalyticAt ℝ (frequency F hα h1) k := by
  let T (s r : ℝ) := FrozenParam.family F hα h1 s (r,0)
  have h (s : ℝ) : AnalyticAt ℝ (T s) k :=
    AnalyticAt.comp₂ (f := id) (g := fun _ : ℝ => (0:ℝ)) (x := k)
      (h := FrozenParam.family F hα h1 s)
      (FrozenParam.family_analytic F hα h1 s (p := (k,0)) hk) analyticAt_id analyticAt_const
  exact AnalyticAt.comp₂ (h := ⇑(pack F)) (f := T 1) (g := T (-1)) (x := k)
    ((pack F).analyticAt _) (h 1) (h (-1))

theorem freq_derivative {k : ℝ} (hk : 0 < k) :
    HasDerivAt (frequency F hα h1) (deriv (frequency F hα h1) k) k :=
  (freq_analytic F hα h1 hk).differentiableAt.hasDerivAt

/-- Both scalar forms increase with frequency. -/
theorem frequency_monotone (x : Pair F) :
    MonotoneOn (fun k => energy (frequency F hα h1 k) x) (Ioi 0) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl|h
  · exact le_rfl
  let r : Regime := ⟨α,u,0,hα,h1,hu,le_rfl⟩
  let r' : Regime := ⟨α,v,0,hα,h1,hv,le_rfl⟩
  have hD (z : H F) : Coercivity.form (WeightedBlock.D F (physical r)) z ≤
      Coercivity.form (WeightedBlock.D F (physical r')) z := by
    by_cases hz : z = 0
    · simp [hz, Coercivity.form]
    exact (FrozenProjection.D_strictMono F r r' rfl huv le_rfl (.inl h) z hz).le
  have hK (z : H F) : Coercivity.form (WeightedBlock.K F (physical r)) z ≤
      Coercivity.form (WeightedBlock.K F (physical r')) z := by
    by_cases hz : z = 0
    · simp [hz, Coercivity.form]
    exact (FrozenProjection.K_strictMono F r r' rfl huv le_rfl (.inl h) z hz).le
  change energy (diagonal F hα h1 u 0) x ≤ energy (diagonal F hα h1 v 0) x
  rw [GraphInitial.diagonal_eq F r, GraphInitial.diagonal_eq F r',
    ← pack_eq, ← pack_eq, energy_pack, energy_pack]
  exact add_le_add (hD _) (hK _)

/-- Passage from strict comparisons to a nonnegative derivative uses
ordinary scalar differentiation of each fixed quadratic form. -/
theorem frequency_derivative_nonneg {k : ℝ} (hk : 0 < k) (x : Pair F) :
    0 ≤ energy (deriv (frequency F hα h1) k) x := by
  exact positive_deriv hk (freq_derivative F hα h1 hk) x (frequency_monotone F hα h1 x)

end Diagonal

section Time
variable (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    {a b Q : ℝ} {κ B : ℝ → ℝ} {K L : ℝ≥0}

/-- Local analyticity away from κ=0 suffices on the compact image of
the time interval. No common lower bound over all positive frequencies
is used. -/
theorem diagonal_lipschitz (hk : ∀ t ∈ Icc a b, 0 < κ t)
    (hκ : LipschitzOnWith K κ (Icc a b)) (hB : LipschitzOnWith L B (Icc a b)) :
    ∃ M, LipschitzOnWith M (fun t => diagonal F hα h1 (κ t) (B t)) (Icc a b) := by
  have hl : LocallyLipschitzOn (κ '' Icc a b) (frequency F hα h1) := by
    rintro _ ⟨t,ht,rfl⟩
    have hc : ContDiffAt ℝ 1 (frequency F hα h1) (κ t) :=
      (freq_analytic F hα h1 (hk t ht)).contDiffAt
    obtain ⟨C,s,hs,h⟩ := hc.exists_lipschitzOnWith
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hκ.continuousOn) hl
  have h₁ := hM.comp hκ (mapsTo_image _ _)
  have h₂ := ((ContinuousLinearMap.id ℝ ℝ).smulRight (shear F)).lipschitzWith
    |>.comp_lipschitzOnWith hB
  simp_rw [diagonal_split]
  exact ⟨_,h₂.add h₁⟩

/-- The (Λ1) decrease of B forces the derivative of the actual block
to be at most −1/(2Q³) times the identity, even at a spectral crossing. -/
theorem decreasing (hQ : 0 < Q) (hk : ∀ t ∈ Icc a b, 0 < κ t)
    (hκ : AntitoneOn κ (Icc a b)) (hB : AntitoneOn B (Icc a b))
    (dB : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -(1/Q^3)) :
    Indefinite.Decreasing (fun t => diagonal F hα h1 (κ t) (B t)) a b (1/(2*Q^3)) := by
  simp_rw [diagonal_split]
  refine Indefinite.decreasing_of_frozen (D' := deriv (frequency F hα h1))
    (by positivity) hB ?_ hκ (fun t ht => freq_derivative F hα h1 (hk t ht))
    (fun t ht => frequency_derivative_nonneg F hα h1 (hk t ht)) (shear_lower F)
  rwa [show -2 * (1/(2*Q^3)) = -(1/Q^3) by ring]

end Time

section Bounds
variable (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- Unnormalized norm control, keeping the original low-frequency cost. -/
def bound (α k B : ℝ) := 5/4 * B + WeightedBlock.D₀ α +
  2 * (FrozenKernel.g α * k ^ (α-1))

theorem pack_bound {C : ℝ} {D K : H F →L[ℂ] H F} (hD : ‖D‖ ≤ C) (hK : ‖K‖ ≤ C) :
    ‖pack F (D,K)‖ ≤ C := by
  have hC := (norm_nonneg D).trans hD
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have h₁ := (D.le_opNorm x.fst).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have h₂ := (K.le_opNorm x.snd).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)),
    WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add,
    ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

theorem diagonal_bound {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) :
    ‖diagonal F hα h1 k B‖ ≤ bound α k B := by
  let r : Regime := ⟨α,k,B,hα,h1,hk,hB⟩
  rw [GraphInitial.diagonal_eq F r, ← pack_eq]
  apply pack_bound F (FrozenProjection.D_norm F r)
  exact (norm_sub_le (Weighted.mult F (WeightedBlock.U F (physical r)))
    (WeightedBlock.T F (physical r) (-1))).trans (add_le_add (FrozenProjection.U_norm F r)
      (FrozenProjection.T_norm F r (-1) (by norm_num)))

theorem generator_bound {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (x : Pair F) :
    ‖GraphEnergy.generator F hα h1 k B x‖ ≤ k * bound α k B * ‖x‖ := by
  rw [← GraphInitial.diagonal_velocity F hα h1 hk hB, mul_assoc]
  refine (velocity_norm (Indefinite.flat (H F)) (diagonal F hα h1 k B) hk x).le.trans ?_
  exact mul_le_mul_of_nonneg_left
    (((diagonal F hα h1 k B).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (diagonal_bound F hα h1 hk hB) (norm_nonneg _))) hk.le

end Bounds

section Monotonicity

variable (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    {a b Q : ℝ} {κ B : ℝ → ℝ} {K L : ℝ≥0}

/-- Lemma 4.1 (ev:mon) on a non-degenerate time interval. The
coefficient paths are only Lipschitz. In particular this statement does
not require choosing a side of a spectral threshold. -/
theorem ev_mon (hab : a < b) (hQ : 0 < Q) (hk : ∀ t ∈ Icc a b, 0 < κ t)
    (hβ : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hκ : LipschitzOnWith K κ (Icc a b)) (hB : LipschitzOnWith L B (Icc a b))
    (hm : AntitoneOn κ (Icc a b)) (hn : AntitoneOn B (Icc a b))
    (dB : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -(1/Q^3))
    {X Y : ℝ → Pair F}
    (hX : Indefinite.Solves (Indefinite.flat (H F)) κ
      (fun t => diagonal F hα h1 (κ t) (B t)) X a b)
    (hY : Indefinite.Solves (Indefinite.flat (H F)) κ
      (fun t => diagonal F hα h1 (κ t) (B t)) Y a b) :
    (∀ t ∈ Icc a b, Indefinite.bracket (Indefinite.flat (H F)) (X t) (Y t) =
       Indefinite.bracket (Indefinite.flat (H F)) (X a) (Y a)) ∧
    (∃ M, LipschitzOnWith M (fun t => energy (diagonal F hα h1 (κ t) (B t)) (X t)) (Icc a b)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ e : ℝ,
      HasDerivAt (fun s => energy (diagonal F hα h1 (κ s) (B s)) (X s)) e t ∧
      e ≤ -(1/(2*Q^3)) * ‖X t‖ ^ 2 := by
  have hs : ∀ t ∈ Icc a b, Indefinite.Symmetric (diagonal F hα h1 (κ t) (B t)) :=
    fun t ht => GraphInitial.diagonal_symmetric F hα h1 (hk t ht) (hβ t ht)
  have hd := decreasing F hα h1 hQ hk hm hn dB
  refine ⟨Indefinite.bracket_constant _ hs hX hY, ?_,
    Indefinite.energy_dissipation _ hs hd hX⟩
  obtain ⟨_,hl⟩ := diagonal_lipschitz F hα h1 hk hκ hB
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (GraphEnergy.generator_continuousOn F hα h1 hk hκ.continuousOn hβ hB.continuousOn)
  have ha (t : ℝ) (ht : t ∈ Icc a b) (x : Pair F) :
      ‖GraphEnergy.generator F hα h1 (κ t) (B t) x‖ ≤ |C| * ‖x‖ :=
    ((GraphEnergy.generator F hα h1 (κ t) (B t)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hC t ht).trans (le_abs_self C)) (norm_nonneg _))
  obtain ⟨_,hx⟩ := Indefinite.solution_lipschitz _ hab hX (abs_nonneg C)
    (GraphInitial.velocity_bound hk hβ ha)
  exact Indefinite.energy_lipschitz hl hx

end Monotonicity

end Gsqg.GraphDissipation
