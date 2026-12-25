module

public import Gsqg.StripLinearJets
public import Gsqg.Mixed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

/-! # Integrating the three graph estimates, equation (st:linn)

The zero atom is handled directly before integration. The constants are
uniform in frequency and the early-source multiplier uses the same power
of Q as the energy estimate.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Gsqg.GraphFront
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet)
open Gsqg.EvolutionFrozen (budget scaleQ radius)
open Gsqg.StripLinearSplit (fi JetBounds val)
open Gsqg.StripLinearLow (fv)
open Gsqg.StripLinearHigh (rate)
open Gsqg.Mixed (mixed)

namespace Gsqg.StripLinearNorm

set_option maxRecDepth 3000

variable {F : Front} {L Z T b k μ Q C D V V₀ V₁ W x y z l c₀ : ℝ}

def discount (L μ p : ℝ) := if |p-1| ≤ μ then (L^5)⁻¹ else 1

def loss (L μ p : ℝ) := if |p-1| ≤ μ then L⁻¹ else (L^17)⁻¹

def constant (C Z D b : ℝ) := 1 + |C| * (|Z|+b⁻¹) + 4*|D| *b⁻¹

theorem constant_one (C Z D : ℝ) (hb : 0 < b) : 1 ≤ constant C Z D b := by
  unfold constant
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem discount_bounds (hL : 1 ≤ L) (k : ℝ) :
    let μ := (L^40)⁻¹
    0 < discount L μ k ∧ discount L μ k ≤ 1 ∧
      μ ≤ L^2*μ ∧ L^2*μ ≤ discount L μ k := by
  intro μ
  have hp := zero_lt_one.trans_le hL
  have hm : 0 < μ := inv_pos.mpr (by positivity)
  have hs : L^2*μ ≤ (L^5)⁻¹ := by
    unfold μ
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ hL (by norm_num)
  have h₁ := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 5) hL)
  refine ⟨?_,?_,le_mul_of_one_le_left hm.le (one_le_pow₀ hL),?_⟩
  · unfold discount; split <;> positivity
  · unfold discount; split
    · exact h₁
    exact le_rfl
  · unfold discount; split
    · exact hs
    exact hs.trans h₁


theorem time_scale (hL : 1 ≤ L) (hb : 0 < b) (hl : b ≤ l) (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    let T := c₀*L/(l*(L^40)⁻¹)
    T*(L^78)⁻¹ ≤ b⁻¹ * (L^37)⁻¹ := by
  intro T
  have hp := zero_lt_one.trans_le hL
  have hlp := hb.trans_le hl
  have he : T*(L^78)⁻¹ = c₀ * l⁻¹ * (L^37)⁻¹ := by
    unfold T
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (inv_nonneg.mpr hlp.le) hc.2).trans (inv_anti₀ hb hl)) (by positivity)

theorem energy_scale (hL : 1 ≤ L) (hb : 0 < b) (hl : b ≤ l) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (Z p : ℝ) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    discount L μ p * rate Z p μ L T * (L^78)⁻¹ ≤ (|Z|+b⁻¹)*loss L μ p := by
  intro μ T
  have hp := zero_lt_one.trans_le hL
  have hlp := hb.trans_le hl
  have hz := hc.1
  have hT : 0 < T := div_pos (mul_pos hz hp) (mul_pos hlp (inv_pos.mpr (by positivity)))
  unfold rate
  split
  · unfold discount budget loss
    split
    · have he : (L^5)⁻¹ * (Z*L^2/μ^2) * (L^78)⁻¹ = Z * L⁻¹ := by
        unfold μ
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
    · have hs : Real.sqrt μ = (L^20)⁻¹ := by
        rw [show μ = ((L^20)⁻¹)^2 by unfold μ; rw [inv_pow,← pow_mul]]
        exact Real.sqrt_sq (by positivity)
      have he : 1 * (Z*L/(μ*Real.sqrt μ)) * (L^78)⁻¹ = Z * (L^17)⁻¹ := by
        rw [hs]
        unfold μ
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · have h₁ := (discount_bounds hL p).2.1
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hT.le h₁)
      (inv_nonneg.mpr (pow_nonneg hp.le _))).trans ((time_scale hL hb hl hc).trans ?_)
    refine mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) ?_ (by positivity) (by positivity)
    unfold loss
    split
    · exact inv_anti₀ hp (le_self_pow₀ hL (by norm_num))
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))


private theorem combine {d R P J H K : ℝ}
    (hd₁ : d ≤ 1)
    (hμd : μ ≤ L^2*μ) (hμd' : L^2*μ ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hv : 0 ≤ V) (hv₀ : 0 ≤ V₀) (hv₁ : 0 ≤ V₁) (hw : 0 ≤ W)
    (hp : 0 ≤ P) (hj : 0 ≤ J)
    (hE : d*x ≤ K*P*V + H*W) (hR : R ≤ K*J)
    (h₀ : y ≤ μ*x + R*V₀ + W) (h₁ : z ≤ L^2*μ*(x+y) + R*V₁ + W) :
    d*x + y + z ≤ 7*K*(P*V + J*(V₀+V₁) + H*W) := by
  have hk := zero_lt_one.trans_le hK
  have hh := zero_lt_one.trans_le hH
  have he' : y ≤ d*x + K*J*V₀ + W := by
    exact h₀.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (hμd.trans hμd') hx) (mul_le_mul_of_nonneg_right hR hv₀)) le_rfl)
  have hz' : z ≤ d*x + y + K*J*V₁ + W := by
    rw [mul_add] at h₁
    exact h₁.trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hμd' hx) (mul_le_of_le_one_left hy (hμd'.trans hd₁)))
      (mul_le_mul_of_nonneg_right hR hv₁)) le_rfl)
  have hW : W ≤ H*W := le_mul_of_one_le_left hw hH
  have hKW : H*W ≤ K*(H*W) := le_mul_of_one_le_left (by positivity) hK
  linarith only [hE,he',hz',hW,hKW,show 0 ≤ K*P*V by positivity,
    show 0 ≤ K*J*V₀ by positivity,show 0 ≤ K*J*V₁ by positivity]

theorem pointwise (hL : 1 ≤ L) (hb : 0 < b) (hl : b ≤ l) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) (n : ℕ) (p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : 0 ≤ V) (hv₀ : 0 ≤ V₀) (hv₁ : 0 ≤ V₁) (hw : 0 ≤ W) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    let r₀ := (L^78)⁻¹
    x ≤ C * rate Z p μ L T * r₀ * V + Q^n*W →
    y ≤ μ*x + 4*(D*T)*r₀*V₀ + W →
    z ≤ L^2*μ*(x+y) + 4*(D*T)*r₀*V₁ + W →
    discount L μ p * x + y + z ≤
      7*constant C Z D b*(loss L μ p*V + (L^37)⁻¹*(V₀+V₁) + Q^n*W) := by
  intro μ T r₀ he h₀ h₁
  obtain ⟨hd,hd',hm,hm'⟩ := discount_bounds hL p
  have hp := zero_lt_one.trans_le hL
  have ht : 0 < T := div_pos (mul_pos hc.1 hp) (mul_pos (hb.trans_le hl)
    (inv_pos.mpr (by positivity)))
  have hr : 0 < r₀ := inv_pos.mpr (by positivity)
  have hμ : 0 < μ := inv_pos.mpr (by positivity)
  have hP : 0 ≤ loss L μ p := by unfold loss; split <;> positivity
  have hH := one_le_pow₀ (n := n) hQ
  have hh := zero_lt_one.trans_le hH
  refine combine hd' hm hm' hx hy (constant_one _ _ _ hb) hH hv hv₀ hv₁ hw hP (by positivity)
    ?_ ?_ h₀ h₁
  · refine (mul_le_mul_of_nonneg_left he hd.le).trans ?_
    rw [mul_add,← mul_assoc _ _ V]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hv) (mul_le_of_le_one_left (by positivity) hd')
    have hrate : 0 ≤ rate Z p μ L T := by unfold rate budget; split_ifs <;> positivity
    have hconst : |C| * (|Z|+b⁻¹) ≤ constant C Z D b := by
      unfold constant
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
    rw [← mul_assoc,mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hconst hP)
    rw [mul_assoc,mul_assoc |C|]
    exact mul_le_mul (le_abs_self _) (energy_scale hL hb hl hc Z p) (by positivity) (abs_nonneg _)
  · have hconst : 4*|D| *b⁻¹ ≤ constant C Z D b := by
      unfold constant
      exact le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hconst (by positivity))
    rw [← mul_assoc 4,mul_assoc (4*D),mul_assoc (4*|D|)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      (time_scale hL hb hl hc) (by positivity) (by positivity)


variable {a h r₀ ω : ℝ} {n₇ : ℕ} {ρ : ℝ → ℝ}

def slots (Q μ a T h r₀ ω : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ)
    (f : ℝ → Jet (both F) 1) (L k : ℝ) : ℝ :=
  discount L μ |k| * fv Q a T h r₀ ω |k| ρ f +
    fi Q μ a T h r₀ ω |k| n₇ 0 ρ f + fi Q μ a T h r₀ ω |k| n₇ 1 ρ f

def output (Q μ a T h r₀ ω : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ)
    (f : ℝ → ℝ → Jet (both F) 1) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal ((1+|k|) * slots Q μ a T h r₀ ω n₇ ρ (f k) L k) ∂mixed

def rhs (L μ Q : ℝ) (n : ℕ) (v v₀ v₁ w : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal ((1+|k|) *
    (loss L μ |k| * v k + (L^37)⁻¹ * (v₀ k + v₁ k) + Q^n * w k)) ∂mixed

theorem zero_slots (Q μ a T h r₀ ω : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ)
    {f : ℝ → Jet (both F) 1} (hf : ∀ t ∈ Icc a 0, f t = 0) (ha : a ≤ 0) (L k : ℝ) :
    slots Q μ a T h r₀ ω n₇ ρ f L k = 0 := by
  have ht (t : Icc (-(Q^2)) (0:ℝ)) : f (max a (t:ℝ)) = 0 :=
    hf _ ⟨le_max_left _ _,max_le ha t.property.2⟩
  have : Nonempty (Icc (-(Q^2)) (0:ℝ)) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  simp [slots,fv,fi,ht,GraphEnergy.iota_norm,val]

theorem nonneg_slots (hq : 0 < Q) (hm : 0 < μ) (hr : 0 < r₀) (hw : 0 < ω)
    (a T h k : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ) (f : ℝ → Jet (both F) 1) :
    0 ≤ fv Q a T h r₀ ω k ρ f ∧ 0 ≤ fi Q μ a T h r₀ ω k n₇ 0 ρ f := by
  have hpos := StripLinearLow.weight_pos hr hw T h
  constructor
  · exact Real.iSup_nonneg fun t => div_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sqrt_nonneg _)) (hpos _).le
  · refine Real.iSup_nonneg fun t => div_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_
    unfold StripLinearSplit.denom
    refine mul_nonneg (hpos _).le ?_
    have he := EvolutionFrozen.radius_pos hr h (-T)
    have hu := EvolutionFrozen.radius_pos hr h t
    unfold StripLinearLow.slot
    split <;> positivity

/-- Pointwise information before integrating. Both estimates are on the
same path and norm, with no inequality assumed at the zero atom. -/
structure Bounds (Q μ L a T h r₀ ω C Z D : ℝ) (n n₇ : ℕ) (ρ : ℝ → ℝ)
    (f : ℝ → ℝ → Jet (both F) 1) (v v₀ v₁ w : ℝ → ℝ) : Prop where
  zero : ∀ t ∈ Icc a 0, f 0 t = 0
  zero_source : v 0 = 0 ∧ v₀ 0 = 0 ∧ v₁ 0 = 0 ∧ w 0 = 0
  estimates : ∀ᵐ k ∂mixed, k ≠ 0 →
    0 ≤ v k ∧ 0 ≤ v₀ k ∧ 0 ≤ v₁ k ∧ 0 ≤ w k ∧
    fv Q a T h r₀ ω |k| ρ (f k) ≤ C * rate Z |k| μ L T * r₀ * v k + Q^n*w k ∧
    JetBounds Q μ L a T h r₀ ω |k| D (v₀ k) (v₁ k) (w k) n₇ ρ (f k)

theorem st_linn (hL : 1 ≤ L) (hb : 0 < b) (hl : b ≤ l) (hc : c₀ ∈ Ioc (0:ℝ) 1)
    (hZ : 0 ≤ Z) (hQ : 1 ≤ Q) (ha : a ≤ 0) (hw : 0 < ω) {n : ℕ}
    {f : ℝ → ℝ → Jet (both F) 1} {v v₀ v₁ w : ℝ → ℝ} :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    let r₀ := (L^78)⁻¹
    Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ f v v₀ v₁ w →
    output Q μ a T h r₀ ω n₇ ρ f L ≤
      ENNReal.ofReal (7*constant C Z D b) * rhs L μ Q n v v₀ v₁ w := by
  intro μ T r₀ B
  have hp := zero_lt_one.trans_le hL
  have hm : 0 < μ := inv_pos.mpr (by positivity)
  have hr : 0 < r₀ := inv_pos.mpr (by positivity)
  have hk := zero_lt_one.trans_le (constant_one C Z D hb)
  rw [output,rhs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [B.estimates] with k he
  by_cases hzero : k = 0
  · subst k
    rw [zero_slots _ _ _ _ _ _ _ _ _ B.zero ha, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  obtain ⟨hv,hv₀,hv₁,hw',he,hj⟩ := he hzero
  obtain ⟨hx,hy⟩ := nonneg_slots (zero_lt_one.trans_le hQ) hm hr hw a T h |k| n₇ ρ (f k)
  have H := pointwise hL hb hl hc hZ hQ n |k| hx hy hv hv₀ hv₁ hw' he hj.1 hj.2
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 7*constant C Z D b),mul_left_comm (7*constant C Z D b)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (by positivity))


section Measurable

/-- Measurability does not require interchanging the two suprema or
smoothing the jump at -T. With fixed time, each summand is continuous on
the product of frequency and path space. -/
theorem measurable_slot {X : Type*} [NormedAddCommGroup X]
    {A d : ℝ} {den : ℝ → ℝ} {f : ℝ → ℝ → X} {G : X → ℝ}
    (hG : Continuous G) (hd : 0 < d)
    (hw : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), d ≤ den t)
    (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ≤ A)
    (path : ℝ → C(Icc (-(Q^2)) (0:ℝ), X)) (hm : AEStronglyMeasurable path mixed)
    (he : ∀ᵐ k ∂mixed, ∀ t : Icc (-(Q^2)) (0:ℝ), path k t = f k (max a t)) :
    AEMeasurable (fun k => ⨆ t : Icc (-(Q^2)) (0:ℝ),
      Real.exp (ρ t * |k|)*G (f k (max a t)) / den t) mixed := by
  let I := Icc (-(Q^2)) (0:ℝ)
  let U := ℝ × C(I,X)
  let : MeasurableSpace U := borel _
  let : BorelSpace U := ⟨rfl⟩
  let g (t : I) (u : U) := Real.exp (ρ t* |u.1|)*G (u.2 t)/den t
  have hb (u : U) : BddAbove (range fun t => g t u) := by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hG.comp u.2.continuous).continuousOn
    refine ⟨Real.exp (A* |u.1|)* |M|/d,forall_mem_range.mpr ?_⟩
    intro t
    have hd' := hd.trans_le (hw t t.property)
    have h₁ := (Real.le_norm_self _).trans ((hM t (mem_univ _)).trans (le_abs_self _))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (Real.exp_pos _).le) hd'.le).trans ?_
    have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hρ _ t.property) (abs_nonneg u.1))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
      hd'.le).trans (div_le_div_of_nonneg_left (by positivity) hd (hw t t.property))
  have hc (t : I) : Continuous (g t) := by
    have hx : Continuous (fun u : U => u.2 t) := (continuous_eval_const t).comp continuous_snd
    exact ((continuous_const.mul continuous_fst.abs).rexp.mul (hG.comp hx)).div_const _
  have hs : LowerSemicontinuous (fun u => ⨆ t, g t u) :=
    lowerSemicontinuous_ciSup hb (fun t => (hc t).lowerSemicontinuous)
  have hp : AEStronglyMeasurable (fun k => ((k,path k) : U)) mixed :=
    continuous_id.aestronglyMeasurable.prodMk hm
  refine (hs.measurable.comp_aemeasurable hp.aemeasurable).congr ?_
  filter_upwards [he] with k hk
  change (⨆ t, g t (k,path k)) = _
  exact iSup_congr (fun t => by simp only [g,hk t])

theorem measurable_slots {f : ℝ → ℝ → Jet (both F) 1} {δ A : ℝ} {n₆ : ℕ}
    (w : StripLinearSplit.Weights Q μ T h r₀ ω δ n₆ n₇)
    (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ≤ A)
    (path : ℝ → C(Icc (-(Q^2)) (0:ℝ), Jet (both F) 1))
    (hm : AEStronglyMeasurable path mixed)
    (he : ∀ᵐ k ∂mixed, ∀ t : Icc (-(Q^2)) (0:ℝ), path k t = f k (max a t)) (L : ℝ) :
    AEMeasurable (fun k => slots Q μ a T h r₀ ω n₇ ρ (f k) L k) mixed := by
  have hd : Measurable (fun k : ℝ => discount L μ |k|) :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hg : Continuous (GraphBounds.weightedNorm (m := 1) (E := both F) (GraphFront.phi F)) := by
    rw [show GraphBounds.weightedNorm (m := 1) (E := both F) (GraphFront.phi F) =
      fun x => Real.sqrt 2 * ‖GraphEnergy.iota F 1 x‖ from funext (GraphEnergy.iota_norm F 1)]
    exact continuous_const.mul (GraphEnergy.iota F 1).continuous.norm
  have hv : AEMeasurable (fun k => fv Q a T h r₀ ω |k| ρ (f k)) mixed :=
    measurable_slot hg w.omega (fun t _ => w.low t) hρ path hm he
  have hj (i : Fin 2) : AEMeasurable (fun k => fi Q μ a T h r₀ ω |k| n₇ i ρ (f k)) mixed := by
    have hc : Continuous (val (F := F) i) := (VerticalJet.coord _ _ i).continuous.norm
    exact measurable_slot hc (mul_pos (pow_pos (zero_lt_one.trans_le w.large) _)
      (EvolutionFrozen.radius_pos w.amp h (-T))) (fun t _ => w.floor i.val t) hρ path hm he
  exact ((hd.aemeasurable.mul hv).add (hj 0)).add (hj 1)

end Measurable


section First

/-- The first strip has T = L^40 exactly. Only the numerical bound on T
is involved in the substitution c₀ = 1/L and l = 1 below. -/
theorem first_pointwise (hL : 1 ≤ L) (hZ : 0 ≤ Z) (p : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : 0 ≤ V) (hv₀ : 0 ≤ V₀) (hv₁ : 0 ≤ V₁) :
    let μ := (L^40)⁻¹
    let T := L^40
    let r₀ := (L^78)⁻¹
    x ≤ C * rate Z p μ L T * r₀ * V →
    y ≤ μ*x + D*T*r₀*V₀ →
    z ≤ L^2*μ*(x+y) + D*T*r₀*V₁ →
    discount L μ p*x + y + z ≤
      7*constant C Z (D/4) 1*(loss L μ p*V + (L^37)⁻¹*(V₀+V₁)) := by
  intro μ T r₀ he h₀ h₁
  have hp := zero_lt_one.trans_le hL
  have hc : L⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨inv_pos.mpr hp,inv_le_one_of_one_le₀ hL⟩
  have hf := pointwise (z := z) (C := C) (D := D/4) hL zero_lt_one le_rfl hc hZ
    (le_refl (1:ℝ)) 0 p hx hy hv hv₀ hv₁ (le_refl (0:ℝ))
  have ht : L⁻¹*L/(1*(L^40)⁻¹) = L^40 := by rw [inv_mul_cancel₀ hp.ne',one_mul,one_div,inv_inv]
  have hm : 4*(D/4*L^40) = D*L^40 := by ring
  dsimp only at hf
  simp only [ht,mul_zero,add_zero,hm] at hf
  exact hf he h₀ h₁

/-- The discrete version of (st:linn), using the three slot estimates
in (st:lin1) at the nonzero grid points. -/
theorem st_lin1 {m : ℕ} (hm : 0 < m) {X Y Z₁ v v₀ v₁ : ℤ → ℝ}
    (hL : 1 ≤ L) (hZ : 0 ≤ Z) (hzero : X 0 = 0 ∧ Y 0 = 0 ∧ Z₁ 0 = 0) :
    let μ := (L^40)⁻¹
    let T := L^40
    let r₀ := (L^78)⁻¹
    let p := fun j : ℤ => |(j:ℝ)/(m:ℝ)|
    (∀ j : ℤ, 0 < p j →
      0 ≤ X j ∧ 0 ≤ Y j ∧ 0 ≤ v j ∧ 0 ≤ v₀ j ∧ 0 ≤ v₁ j ∧
      X j ≤ C * rate Z (p j) μ L T * r₀ * v j ∧
      Y j ≤ μ*X j + D*T*r₀*v₀ j ∧
      Z₁ j ≤ L^2*μ*(X j + Y j) + D*T*r₀*v₁ j) →
    (∑' j, ENNReal.ofReal ((1+p j)*(discount L μ (p j)*X j + Y j + Z₁ j))) ≤
      ENNReal.ofReal (7*constant C Z (D/4) 1) * ∑' j, ENNReal.ofReal ((1+p j) *
        (loss L μ (p j)*v j + (L^37)⁻¹*(v₀ j+v₁ j))) := by
  intro μ T r₀ p h
  have hc := zero_lt_one.trans_le (constant_one C Z (D/4) zero_lt_one)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  by_cases h₀ : j = 0
  · subst j
    rw [hzero.1,hzero.2.1,hzero.2.2,mul_zero,add_zero,add_zero,mul_zero,ENNReal.ofReal_zero]
    exact bot_le
  have hp : 0 < p j := abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr h₀) (Nat.cast_ne_zero.mpr hm.ne'))
  obtain ⟨hx,hy,hv,hv₀,hv₁,he,hj₀,hj₁⟩ := h j hp
  have H := first_pointwise hL hZ (p j) hx hy hv hv₀ hv₁ he hj₀ hj₁
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 7*constant C Z (D/4) 1),
    mul_left_comm (7*constant C Z (D/4) 1)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (by positivity))

end First


/-- The output estimates needed for integration follow from the energy
estimate and the equation and trace of the very same signed selection. -/
theorem Bounds.of_selection {α A CΛ : ℝ} {ha : 0 < α} {h1 : α < 1}
    {hf : CriticalBand.Thin α F} {n₆ : ℕ} {lam B : ℝ → ℝ}
    {f N : ℝ → ℝ → Jet (both F) 1} {z : ℝ → ℝ → ℂ} {v v₀ v₁ w : ℝ → ℝ}
    (s : StripLinearLow.Ready ha h1 hf Z C A c₀ L l n₆)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hx : StripLinearSplit.Large F ha h1 A b L)
    (hn : StripLinearSplit.required α CΛ n₆ ≤ n₇)
    (hzero : ∀ t ∈ Icc a 0, f 0 t = 0)
    (hctrl : v 0 = 0 ∧ v₀ 0 = 0 ∧ v₁ 0 = 0 ∧ w 0 = 0) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    let D := StripLinearSplit.price (StripLinearSplit.base F ha h1 A) b
    let n := StripLinearHigh.exponent α CΛ n₆
    EvolutionPhysical.Slab a T Q CΛ l lam B → StripLinearHigh.Strip a Q T l A ρ →
    (∀ᵐ k ∂mixed, k ≠ 0 →
      StripLinearLow.Raw Q μ a T h r₀ ω (StripLinearLow.tiny L) |k| (v k) (w k) lam ρ (N k) (z k) ∧
      StripLinearSplit.SourceJets Q μ T h r₀ ω (StripLinearLow.tiny L) |k| (v₀ k) (v₁ k) n₇ ρ (N k) (z k) ∧
      StripLinearHigh.Equation ha h1 k a lam B (N k) (z k) (f k) ∧
      ‖f k a‖ ≤ GraphEndpoint.factor Q (EvolutionSelected.degree α CΛ) 1 * ‖GraphEnergy.iota F 1 (f k a)‖ ∧
      fv Q a T h r₀ ω |k| ρ (f k) ≤
        StripLinearHigh.coeff A C * rate Z |k| μ L T * r₀ * v k + Q^n*w k) →
    Bounds Q μ L a T h r₀ ω (StripLinearHigh.coeff A C) Z D n n₇ ρ f v v₀ v₁ w := by
  intro Q μ h T r₀ ω D n slab strip H
  refine ⟨hzero,hctrl,?_⟩
  filter_upwards [H] with k hk
  intro hne
  obtain ⟨raw,jets,eq,trace,hv⟩ := hk hne
  exact ⟨raw.late,jets.zero,jets.first,raw.early,hv,
    StripLinearSplit.st_lin s hc hb hl hx hn hne slab strip raw jets eq trace⟩

end Gsqg.StripLinearNorm
