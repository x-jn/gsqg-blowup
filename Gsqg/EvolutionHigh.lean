module

public import Gsqg.GraphAC
public import Gsqg.CriticalWindow

@[expose] public section

/-!
# The high-frequency branch of Proposition 4.5

The operator equation is solved for every starting time, including both
endpoints. The estimates below use dissipation and the stable gap of the
actual energy blocks. No upper bound on the frequency is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal
open Gsqg.Weighted (Front H Pair)
open Gsqg.GraphInitial (diagonal)
open Gsqg.Indefinite (energy flat)
open Gsqg.CriticalWindow (critical critical_spec)
open Gsqg.CriticalBand (Thin)

namespace Gsqg.EvolutionHigh

open Gsqg.GraphAC (Propagator)

section Coercivity
open Gsqg.WeightedBlock (D K θ low d₀ D₀ physical)
open Gsqg.Dispersion (input regime)

variable {F : Front} {α : ℝ} (hα : 0 < α) (h1 : α < 1) (hf : Thin α F)

theorem energy_formula {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B) (v : Pair F) :
    energy (diagonal F hα h1 x B) v =
    Coercivity.form (D F (input hα h1 hB x)) v.fst +
    Coercivity.form (K F (input hα h1 hB x)) v.snd := by
  let r : WeightedBlock.Regime := ⟨α,x,B,hα,h1,hx,hB⟩
  have he : input hα h1 hB x = physical r := by simp [input, regime, hx, r]
  rw [he,GraphInitial.diagonal_eq F r, ← GraphDissipation.pack_eq, GraphDissipation.energy_pack]

/-- A two-sided energy comparison uniform for every nonnegative B and all
κ ≥ 2κ₀. Only the kernel exponent and front enter the constants. -/
theorem high_energy :
    ∃ c > 0, ∃ C > 0, ∀ x ≥ 2 * critical hα h1 hf 0, ∀ B ≥ 0, ∀ v : Pair F,
      c * (1+B) * ‖v‖^2 ≤ energy (diagonal F hα h1 x B) v ∧
      energy (diagonal F hα h1 x B) v ≤ C * (1+B) * ‖v‖^2 := by
  obtain ⟨l,hl,hd⟩ := CriticalWindow.stable_gap hα h1
  obtain ⟨m,_,hm,_,hk⟩ := WeightedBlock.uniform_bounds hα h1
  let z := critical hα h1 hf 0
  have hz : 0 < z := (critical_spec hα h1 hf le_rfl).pos
  let δ := min 1 z
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one hz, min_le_left ..⟩
  let β := min 1 (z ^ (1+α))
  have hβ : 0 < β := lt_min zero_lt_one (Real.rpow_pos_of_pos hz _)
  have hg := FrozenKernel.g_pos h1
  let C := 5/4 + |D₀ α| + 2 * (FrozenKernel.g α * z ^ (α-1))
  have hCp : 0 < C := by unfold C; positivity
  refine ⟨min (l*δ) (m*β), lt_min (mul_pos hl hδ.1) (mul_pos hm hβ),C,hCp,?_⟩
  intro x hx B hB v
  change 2*z ≤ x at hx
  have hzx : z ≤ x := by linarith
  have hxp := hz.trans_le hzx
  constructor
  · rw [energy_formula hα h1 hxp hB, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    apply add_le_add
    · refine le_trans ?_ (hd F hf δ hδ x (by change z + δ ≤ x; linarith [min_le_right 1 z]) B hB _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (min_le_left ..) (by positivity)) (sq_nonneg _)
    · have hth : β * (1+B) ≤ θ (input hα h1 hB x) := by
        simp only [θ, low, input, physical, regime, ite_eq_left hxp]
        have he := min_le_min (le_refl (1:ℝ))
          (Real.rpow_le_rpow hz.le hzx (show 0 ≤ 1+α by positivity))
        have hβ' : β ≤ 1 := min_le_left ..
        change β ≤ _ at he
        linarith [mul_le_mul_of_nonneg_right hβ' hB]
      refine le_trans ?_ (WeightedBlock.K_lower F _ (hk F (hf.small hα h1)
        (regime hα h1 hB x) rfl) _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity : 0 ≤ 1+B)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hth hm.le
  · refine (Indefinite.energy_upper (GraphDissipation.diagonal_bound F hα h1 hxp hB) v).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hK := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hz hzx (sub_nonpos.mpr h1.le)) hg.le
    have hC : 5/4 ≤ C := by
      unfold C
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (by positivity))
    unfold GraphDissipation.bound C
    unfold C at hC
    linarith [le_abs_self (D₀ α),mul_le_mul_of_nonneg_right hC hB]

end Coercivity

section Estimates

variable {F : Front} {α : ℝ} (hα : 0 < α) (h1 : α < 1) (hf : Thin α F)
    {a b Q : ℝ} {κ B : ℝ → ℝ} {K L : ℝ≥0}

private theorem norm_sq_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hb : ∀ v, c * ‖P v‖^2 ≤ C * ‖v‖^2) : ‖P‖^2 ≤ C / c := by
  have hr := div_nonneg hC hc.le
  have h : ‖P‖ ≤ Real.sqrt (C/c) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hr, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact hb v
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hr)

/-- Dissipation gives the precise shear ratio before either time regime is used.
The generator is bounded on each compact interval separately, with no such
bound entering the resulting estimate. -/
theorem high_ratio :
    ∃ R ≥ 1, ∀ {a b Q : ℝ} {κ B : ℝ → ℝ} {K L : ℝ≥0},
      a < b → 0 < Q → (∀ t ∈ Icc a b, 2 * critical hα h1 hf 0 ≤ κ t) →
      (∀ t ∈ Icc a b, 0 ≤ B t) →
      LipschitzOnWith K κ (Icc a b) → LipschitzOnWith L B (Icc a b) →
      AntitoneOn κ (Icc a b) → AntitoneOn B (Icc a b) →
      (∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -(1/Q^3)) →
      ∀ {Φ}, Propagator (fun t => GraphEnergy.generator F hα h1 (κ t) (B t)) a b Φ →
      ∀ u ∈ Icc a b, ∀ s ∈ Icc u b,
        ‖Φ s u‖^2 ≤ R * (1+B u) / (1+B s) := by
  obtain ⟨c,hc,C,hC,henergy⟩ := high_energy hα h1 hf
  refine ⟨max 1 (C/c), le_max_left .., ?_⟩
  intro a b Q κ B K L hab hQ hk hB hκ hβ hm hn dB Φ hΦ u hu s hs
  have hs' : s ∈ Icc a b := ⟨hu.1.trans hs.1,hs.2⟩
  have hk' (t : ℝ) (ht : t ∈ Icc a b) : 0 < κ t :=
    (mul_pos zero_lt_two (critical_spec hα h1 hf le_rfl).pos).trans_le (hk t ht)
  obtain ⟨_,hLip⟩ := GraphDissipation.diagonal_lipschitz F hα h1 hk' hκ hβ
  have hd := GraphDissipation.decreasing F hα h1 hQ hk' hm hn dB
  have hsym (t : ℝ) (ht : t ∈ Icc a b) :=
    GraphInitial.diagonal_symmetric F hα h1 (hk' t ht) (hB t ht)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ.continuous
  have hA (t : ℝ) (ht : t ∈ Icc a b) (v : Pair F) :
      ‖GraphEnergy.generator F hα h1 (κ t) (B t) v‖ ≤ |M| * ‖v‖ :=
    (GraphEnergy.generator F hα h1 (κ t) (B t)).le_of_opNorm_le
      ((hM t ht).trans (le_abs_self M)) v
  have hbound (v : Pair F) :
      c * (1+B s) * ‖Φ s u v‖^2 ≤ C * (1+B u) * ‖v‖^2 := by
    have hX := GraphAC.column_solves hk' hB hΦ hu v
    have hanti := (Indefinite.energy_antitone _ hab (by positivity : 0 ≤ 1/(2*Q^3))
      (abs_nonneg M) hLip hsym hd (GraphInitial.velocity_bound hk' hB hA) hX).1
    have hle := hanti hu hs' hs.1
    simp only [hΦ.initial u hu,ContinuousLinearMap.id_apply] at hle
    exact (henergy (κ s) (hk s hs') _ (hB s hs') _).1.trans
      (hle.trans (henergy (κ u) (hk u hu) _ (hB u hu) _).2)
  have hsu : 0 < 1+B u := by linarith [hB u hu]
  have hss : 0 < 1+B s := by linarith [hB s hs']
  refine (norm_sq_bound _ (mul_pos hc hss) (mul_pos hC hsu).le hbound).trans ?_
  rw [← div_div, ← div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) hsu.le) hss.le

/-- For the physical family the real-linear operator obtained from the
operator ODE also commutes with complex scalars. Its operator norm uses
the same pointwise inequality as a complex-linear map. -/
theorem complex_linear (hk : ∀ t ∈ Icc a b, 0 < κ t) (hB : ∀ t ∈ Icc a b, 0 ≤ B t)
    {Φ : ℝ → ℝ → Pair F →L[ℝ] Pair F}
    (hΦ : Propagator (fun t => GraphEnergy.generator F hα h1 (κ t) (B t)) a b Φ)
    {s u : ℝ} (hu : u ∈ Icc a b) (hs : s ∈ Icc a b) (z : ℂ) (x : Pair F) :
    Φ s u (z • x) = z • Φ s u x := by
  have hX : Indefinite.Curve (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      a b (fun t => z • Φ t u x) := by
    intro t ht
    exact ((hΦ.column hu x t ht).const_smul z).congr_deriv (by
      dsimp only
      rw [GraphEnergy.generator_apply F hα h1 (hk t ht) (hB t ht),
        GraphEnergy.generator_apply F hα h1 (hk t ht) (hB t ht),map_smul])
  simpa [hΦ.initial u hu] using (hΦ.represent hu hX hs).symm

end Estimates

section Main

private theorem ratio_to_norm {x R U V D : ℝ} (hx : 0 ≤ x) (hR : 1 ≤ R)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 2*R ≤ D) (hU' : U ≤ D)
    (h : x^2 ≤ R * (1+U) / (1+V)) : x ≤ D := by
  have hr := zero_lt_one.trans_le hR
  have hd : 1 ≤ D := by linarith
  have h₁ : x^2 ≤ R * (1+U) := by
    refine h.trans (div_le_self ?_ ?_) <;> first | positivity | linarith
  have h₂ : R * (1+U) ≤ (2*R)*D := by nlinarith [mul_le_mul_of_nonneg_left hU' hr.le]
  exact (sq_le_sq₀ hx (zero_le_one.trans hd)).mp
    (h₁.trans (h₂.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hD (zero_le_one.trans hd))))

variable {F : Front} {α : ℝ} (hα : 0 < α) (h1 : α < 1) (hf : Thin α F)

/-- The closed endpoint k = 7/2 is already in the strictly stable region
at every time. In particular it belongs to the set P of (ev:U) at sₑ. -/
theorem above_crossing {k x B : ℝ} (hk : 7/2 ≤ k)
    (hx : 3/4 * critical hα h1 hf 0 ≤ x) (hB : 0 ≤ B) :
    2 * critical hα h1 hf 0 ≤ x*k ∧ critical hα h1 hf B < x*k := by
  have hp := (critical_spec hα h1 hf le_rfl).pos
  have hxp : 0 < x := by linarith
  have hhigh : 2 * critical hα h1 hf 0 ≤ x*k := by
    linarith [mul_le_mul_of_nonneg_left hk hxp.le]
  have hdec := (CriticalWindow.critical_decreases hα h1 hf).antitoneOn
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hB) hB
  exact ⟨hhigh,by linarith⟩

/-- Proposition 4.5, high-frequency branch on the full closed range k ≥ 7/2.
The threshold for Q and the late-time bound are independent of k, B, λ and
the duration. The full interval has exactly the exponent CΛ of (Λ1). -/
theorem ev_E_high :
    ∃ C ≥ 1, ∀ {a e Q CΛ k : ℝ} {lam B : ℝ → ℝ} {K L : ℝ≥0},
      a < 0 → e ∈ Icc a 0 → C ≤ Q → 3 ≤ CΛ → 7/2 ≤ k →
      3/4 * critical hα h1 hf 0 ≤ lam 0 →
      (∀ t ∈ Icc a 0, 0 ≤ B t) →
      LipschitzOnWith K lam (Icc a 0) → LipschitzOnWith L B (Icc a 0) →
      AntitoneOn lam (Icc a 0) → AntitoneOn B (Icc a 0) →
      (∀ᵐ t ∂volume.restrict (Ioo a 0),
        lam t + B t + |deriv lam t| + |deriv B t| ≤ Q ^ CΛ ∧ 1/Q^3 ≤ -deriv B t) →
      (∀ t ∈ Icc e 0, |lam t - lam 0| + B t ≤ Q ^ (-(1/2:ℝ))) →
      ∃ Φ, Propagator (fun t => GraphEnergy.generator F hα h1 (lam t*k) (B t)) a 0 Φ ∧
        (∀ u ∈ Icc e 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ C) ∧
        (∀ u ∈ Icc a 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ Q ^ CΛ) := by
  obtain ⟨R,hR,hratio⟩ := high_ratio hα h1 hf
  have h1R : 1 ≤ 2*R := by linarith
  refine ⟨2*R,h1R,?_⟩
  intro a e Q CΛ k lam B K L ha he hQ hCΛ hk hf₀ hB hl hb hm hn hae hlate
  have hQ1 := h1R.trans hQ
  have hqp : 0 < Q := zero_lt_one.trans_le hQ1
  have hk' : 0 < k := by linarith
  have hz := (critical_spec hα h1 hf le_rfl).pos
  have hlam (t : ℝ) (ht : t ∈ Icc a 0) : 3/4 * critical hα h1 hf 0 ≤ lam t :=
    hf₀.trans (hm ht (right_mem_Icc.mpr ha.le) ht.2)
  have hhi (t : ℝ) (ht : t ∈ Icc a 0) : 2 * critical hα h1 hf 0 ≤ lam t*k :=
    (above_crossing hα h1 hf hk (hlam t ht) (hB t ht)).1
  have hp (t : ℝ) (ht : t ∈ Icc a 0) : 0 < lam t*k :=
    (mul_pos zero_lt_two hz).trans_le (hhi t ht)
  have hanti : AntitoneOn (fun t => lam t*k) (Icc a 0) :=
    fun _ hs _ ht hst => mul_le_mul_of_nonneg_right (hm hs ht hst) hk'.le
  have hκ : ∃ M, LipschitzOnWith M (fun t => lam t*k) (Icc a 0) :=
    ⟨_, ((ContinuousLinearMap.id ℝ ℝ).smulRight k).lipschitzWith
      |>.comp_lipschitzOnWith hl⟩
  obtain ⟨_,hκ⟩ := hκ
  have hd : ∀ᵐ t ∂volume.restrict (Ioo a 0), deriv B t ≤ -(1/Q^3) := by
    filter_upwards [hae] with t ht
    linarith [ht.2]
  obtain ⟨Φ,hΦ⟩ := GraphAC.propagator_exists
    (GraphEnergy.generator_continuousOn F hα h1 hp hκ.continuousOn hB hb.continuousOn)
  have hest := hratio ha hqp hhi hB hκ hb hanti hn hd hΦ
  refine ⟨Φ,hΦ,?_,?_⟩
  · intro u hu s hs
    have hu' := Icc_subset_Icc_left he.1 hu
    have hs' : s ∈ Icc a 0 := Icc_subset_Icc_left hu'.1 hs
    have hsmall : Q ^ (-(1/2:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by norm_num)
    exact ratio_to_norm (norm_nonneg _) hR (hB u hu') (hB s hs') le_rfl
      (by linarith [hlate u hu, abs_nonneg (lam u - lam 0)]) (hest u hu' s hs)
  · have hQ' : Q ≤ Q ^ CΛ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hQ1 (show (1:ℝ) ≤ CΛ by linarith)
    have hval : (fun t => max (B t) (Q ^ CΛ)) =ᵐ[volume.restrict (Icc a 0)]
        (fun _ => Q ^ CΛ) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [hae,ae_restrict_mem measurableSet_Ioo] with t ht ht'
      apply max_eq_right
      have hn := hlam t (Ioo_subset_Icc_self ht')
      linarith [ht.1, abs_nonneg (deriv lam t), abs_nonneg (deriv B t)]
    have hcl : Icc a 0 ⊆ closure (interior (Icc a 0)) := by rw [interior_Icc, closure_Ioo ha.ne]
    have hbound := Measure.eqOn_of_ae_eq hval (hb.continuousOn.sup continuousOn_const)
      continuousOn_const hcl
    intro u hu s hs
    exact ratio_to_norm (norm_nonneg _) hR (hB u hu) (hB s (Icc_subset_Icc_left hu.1 hs))
      (hQ.trans hQ') (max_eq_right_iff.mp (hbound hu)) (hest u hu s hs)

end Main
end Gsqg.EvolutionHigh
