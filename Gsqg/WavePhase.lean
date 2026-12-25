module

public import Gsqg.GraphNegative
public import Gsqg.WaveSpectrum
public import Gsqg.GraphSymmetry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Reflection and the phase of the leading wave (nl:Se)

The anti-linear reflection acts on the weighted pair before we recover
a continuous representative. A nonzero fixed vector is obtained by
adding its reflection, or multiplying by i if the sum vanishes. The
normalization in C⁰ is real and hence preserves this reflection.
-/

noncomputable section
open Set Filter
open scoped ComplexConjugate Topology
namespace Gsqg.WavePhase

open Weighted (Front both Pair energy)
open WeightedBlock (Regime physical)
open WeightedConjugacy (block change)
open GraphSymmetry (reflect reflect_smul reflect_block fixed_iff graph_iff)
open GraphEnergy (iota iota_injective iota_apply toFun)
open WaveSpectrum (Leading)
open WaveResolvent (Space shift)
open scoped GraphFront

variable (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
variable {l μ z : ℝ}

theorem involutive (x : Pair F) : reflect F (reflect F x) = x := by
  apply (WeightedConjugacy.coords F).injective
  apply Prod.ext
  · change (reflect F (reflect F x)).fst = x.fst
    rw [GraphSymmetry.reflect_fst,GraphSymmetry.reflect_fst,star_star]
  · change (reflect F (reflect F x)).snd = x.snd
    rw [GraphSymmetry.reflect_snd,GraphSymmetry.reflect_snd,← neg_one_smul ℂ (star x.snd),
      WeightedFlow.star_scaled, map_neg, map_one, neg_one_smul, neg_neg, star_star]

/-- A nonzero real eigenspace invariant by the anti-linear reflection
contains a nonzero fixed vector even before simplicity is used. -/
theorem real_eigen (r : Regime) {x : Pair F} (hx : x ≠ 0)
    (he : block F (physical r) x = (z:ℂ) • x) :
    ∃ y : Pair F, y ≠ 0 ∧ reflect F y = y ∧ block F (physical r) y = (z:ℂ) • y := by
  by_cases h : x + reflect F x = 0
  · have hr : reflect F x = -x := by rw [eq_neg_iff_add_eq_zero,add_comm,h]
    refine ⟨Complex.I • x, smul_ne_zero Complex.I_ne_zero hx,?_,?_⟩
    · rw [reflect_smul,Complex.conj_I,hr,neg_smul,smul_neg,neg_neg]
    · rw [map_smul,he,smul_comm]
  refine ⟨x + reflect F x,h,?_,?_⟩
  · rw [map_add,involutive,add_comm]
  · rw [map_add,← reflect_block,he,reflect_smul,Complex.conj_ofReal,smul_add]

theorem to_block (hl : 0 < l) {e : Space F 0} (he : shift F ha h1 0 l z e = 0) :
    block F (physical ⟨α,l,0,ha,h1,hl,le_rfl⟩) (iota F 0 e) = (z:ℂ) • iota F 0 e := by
  have h := congrArg (iota F 0) he
  rw [WaveResolvent.shift_apply,map_sub,map_smul,map_zero,
    GraphEnergy.iota_generator F 0 ⟨α,l,0,ha,h1,hl,le_rfl⟩ e] at h
  exact (sub_eq_zero.mp h).symm

theorem to_graph (hε : F.ε ≤ 1/10) (hl : 0 < l) {w : Pair F}
    (hw : block F (physical ⟨α,l,0,ha,h1,hl,le_rfl⟩) w = (z:ℂ) • w) :
    ∃ v : Space F 0, iota F 0 v = w ∧ shift F ha h1 0 l z v = 0 := by
  obtain ⟨v,hv,he⟩ := WaveContinuous.lift F hε ha h1 hl z (energy F w) 0 (by
    rw [WaveContinuous.physical_input ha h1 hl, WeightedConjugacy.intertwine,
      hw, map_smul, sub_self, map_zero])
  refine ⟨v, (change F).injective ?_, by rw [WaveSpectrum.shift_eq]; exact he⟩
  rw [WeightedConjugacy.change_apply,WeightedConjugacy.change_apply,iota_apply,hv]

theorem shift_smul (hl : 0 < l) {e : Space F 0} (he : shift F ha h1 0 l z e = 0) (c : ℂ) :
    shift F ha h1 0 l z (c • e) = 0 := by
  apply iota_injective F 0
  have h := to_block F ha h1 hl he
  rw [WaveResolvent.shift_apply,map_sub,map_smul,map_zero,
    GraphEnergy.iota_generator F 0 ⟨α,l,0,ha,h1,hl,le_rfl⟩,map_smul,map_smul,h,smul_comm,sub_self]

def Symmetric {m : ℕ} (v : Space F m) : Prop :=
  ∀ y ∈ both F, toFun F m v (-y) = -conj (toFun F m v y)

/-- Normalize after lifting to the continuous space. No endpoint of a
general weighted representative is evaluated in this construction. -/
theorem normalize (hε : F.ε ≤ 1/10) (hl : 0 < l) {e : Space F 0}
    (hn : e ≠ 0) (he : shift F ha h1 0 l z e = 0) :
    ∃ v : Space F 0, ‖v‖ = 1 ∧ Symmetric F v ∧ shift F ha h1 0 l z v = 0 := by
  have hx : iota F 0 e ≠ 0 :=
    fun h => hn (iota_injective F 0 (h.trans (map_zero _).symm))
  obtain ⟨w,hw,hr,hs⟩ := real_eigen F _ hx (to_block F ha h1 hl he)
  obtain ⟨u,hu,he'⟩ := to_graph F ha h1 hε hl hs
  have hu' : u ≠ 0 := fun h => hw (by rw [← hu,h,map_zero])
  let c := (‖u‖ : ℂ)⁻¹
  refine ⟨c • u,?_,?_,shift_smul F ha h1 hl he' c⟩
  · rw [norm_smul,show c = (‖u‖:ℂ)⁻¹ from rfl,norm_inv,
      Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu')]
  · apply (graph_iff F 0 _).mp
    apply (fixed_iff F _).mp
    rw [map_smul,hu,reflect_smul,hr,show c = (‖u‖:ℂ)⁻¹ from rfl,map_inv₀,Complex.conj_ofReal]

/-- H1 as stated just in C⁰ already supplies the full leading datum.
Every higher-order bound has been obtained independently of the frequency. -/
theorem from_continuous (hε : F.ε ≤ 1/10) (hl : 0 < l) {e : Space F 0}
    (hn : ‖e‖ = 1) (he : shift F ha h1 0 l (l*μ) e = 0)
    (hu : ∀ v : Space F 0, shift F ha h1 0 l (l*μ) v = 0 → ∃ c : ℂ, v = c • e) :
    Leading F ha h1 l μ e := by
  have hd := WaveSpectrum.separated F ha h1 hε l hl (l*μ)
  refine ⟨hn,he,hu,WaveResolvent.eigen_smooth F ha h1 hε hl hd he,?_⟩
  intro m
  obtain ⟨u,hv,hs,hb⟩ := WaveResolvent.eigen_jets F ha h1 hε hl hd he m
  rw [hn,mul_one] at hb
  exact ⟨u,hv,hs,hb⟩

theorem choose_phase (hε : F.ε ≤ 1/10) (hl : 0 < l) {e : Space F 0}
    (he : Leading F ha h1 l μ e) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Leading F ha h1 l μ (c • e) ∧ Symmetric F (c • e) := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he.norm]; exact one_ne_zero)
  obtain ⟨v,hv,hs,hg⟩ := normalize F ha h1 hε hl hn he.equation
  obtain ⟨c,rfl⟩ := he.unique _ hg
  have hc := hv
  rw [norm_smul,he.norm,mul_one] at hc
  refine ⟨c,hc,from_continuous F ha h1 hε hl hv hg ?_,hs⟩
  intro u hu
  obtain ⟨d,rfl⟩ := he.unique _ hu
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  exact ⟨d/c,by rw [smul_smul,div_mul_cancel₀ _ hc']⟩

theorem sign_unique {u v : Space F 0} (hu : Leading F ha h1 l μ u)
    (hv : Leading F ha h1 l μ v) (hs : Symmetric F u) (ht : Symmetric F v) :
    v = u ∨ v = -u := by
  obtain ⟨c,rfl⟩ := hu.unique _ hv.equation
  have hn := hv.norm
  rw [norm_smul, hu.norm,mul_one] at hn
  have hu' := (fixed_iff F _).mpr ((graph_iff F 0 u).mpr hs)
  have hv' := (fixed_iff F _).mpr ((graph_iff F 0 _).mpr ht)
  rw [map_smul,reflect_smul,hu'] at hv'
  have hnu : iota F 0 u ≠ 0 := by
    intro e
    have h := hu.norm
    rw [iota_injective F 0 (e.trans (map_zero _).symm), norm_zero] at h
    exact zero_ne_one h
  have hc := (smul_left_injective ℂ hnu) hv'
  have hr : c = (c.re:ℂ) := by
    apply Complex.ext
    · exact rfl
    · have h := congrArg Complex.im hc
      rw [Complex.conj_im] at h
      rw [Complex.ofReal_im]
      linarith
  rw [hr,Complex.norm_real,Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).mp hn with h|h
  · left; rw [hr,h,Complex.ofReal_one,one_smul]
  · right; rw [hr,h,Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]

section Profile
variable {m : ℕ}

/-- The minus sign is the one used in (nl:Se). -/
def first (v : Space F m) (x y : ℝ) : ℝ :=
  -(2 * (toFun F m v y * Complex.exp (Complex.I * x)).re)

theorem expansion (v : Space F m) (x y : ℝ) :
    (first F v x y : ℂ) = -(toFun F m v y * Complex.exp (Complex.I * x) +
      conj (toFun F m v y) * Complex.exp (-Complex.I * x)) := by
  have h := Complex.add_conj (toFun F m v y * Complex.exp (Complex.I * x))
  rw [map_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal] at h
  rw [first,Complex.ofReal_neg,h]

theorem odd {v : Space F m} (hv : Symmetric F v) (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    first F v (-x) (-y) = -first F v x y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,expansion,expansion,hv y hy]
  simp only [map_neg,starRingEnd_self_apply,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg]
  ring

/-- Changing the unit complex phase merely translates the horizontal
coordinate of the physical first-order wave. -/
theorem phase_translation {c : ℂ} (hc : ‖c‖ = 1) (v : Space F m) (x y : ℝ) :
    first F (c • v) x y = first F v (x + c.arg) y := by
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  have hh : Complex.exp (Complex.I * ((x + c.arg : ℝ) : ℂ)) =
      Complex.exp (Complex.I * x) * c := by
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm Complex.I (c.arg:ℂ),h]
  rw [first,first,hh,toFun,map_smul,VerticalJet.rep_smul,Pi.smul_apply,smul_eq_mul,toFun]
  rw [mul_assoc c,mul_comm c,mul_assoc]

theorem periodic (v : Space F m) (y : ℝ) :
    Function.Periodic (fun x => first F v x y) (2*Real.pi) := by
  intro x
  change first F v (x + 2*Real.pi) y = first F v x y
  rw [first,first, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add,
    mul_comm Complex.I (2 * (Real.pi:ℂ)), Complex.exp_periodic]

theorem lift_symmetry {v : Space F m} {e : Space F 0}
    (h : VerticalJet.coord (both F) m 0 v = VerticalJet.coord (both F) 0 0 e)
    (he : Symmetric F e) : Symmetric F v := by
  unfold Symmetric toFun
  rw [h]
  exact he

end Profile


/-- The full normalized choice below the critical frequency. In particular
the phase condition in Proposition 3.18 is available together with the
same constants used for every nonresonant row. -/
theorem physical_modes :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let K := CriticalWindow.critical ha h1 h 0
      ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ᶠ l in 𝓝[<] K,
        let μ := WaveSpectrum.rate F ha h1 l
        l ∈ Ico (3/4*K) K ∧ μ ∈ Ioc (0:ℝ) 1 ∧
          (∃ e, Leading F ha h1 l μ e ∧ Symmetric F e) ∧
          WaveResolvent.Bounds F ha h1 l μ C M := by
  obtain ⟨ε,hε,hs⟩ := WaveSpectrum.physical ha h1
  refine ⟨min ε (1/10), by positivity, ?_⟩
  intro F hf h K
  obtain ⟨C,M,hu⟩ := hs F (le_min_iff.mp hf).1 h
  refine ⟨C,M,?_⟩
  filter_upwards [hu] with l hl
  obtain ⟨hl',hm,⟨e,he⟩,hb⟩ := hl
  have hk : 0 < K := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  have hp : 0 < l := (show 0 < 3/4*K by positivity).trans_le hl'.1
  obtain ⟨c,_,hv,ht⟩ := choose_phase F ha h1 (le_min_iff.mp hf).2 hp he
  exact ⟨hl',hm,⟨_,hv,ht⟩,hb⟩


section Recursion
open WaveSpectrum (family positive_seed recurrence)
open WaveResolvent (shift_apply pencil_apply linear Bounds costAll)
open VerticalJet (coord)
open WaveCoefficients (Forms Formal seed)
variable {C : ℝ} {M : ℕ → ℝ}

/-- Complex conjugation reverses the generator at the opposite signed
frequency, with the same real spectral shift. -/
theorem negative_seed (hl : 0 < l) {m : ℕ} {e : Space F m}
    (he : shift F ha h1 m l (l*μ) e = 0) :
    family F ha h1 m l μ 1 (-1) (GraphNegative.jet (both F) m e) = 0 := by
  let j := GraphNegative.jet (both F) m
  have hJ : j (GraphFront.graphOperator F ha h1 m l 0 e) =
      -GraphFront.graphOperator F ha h1 m l 0 (j e) :=
    GraphNegative.jet_operator F m ⟨α,l,0,ha,h1,hl,le_rfl⟩ e
  have h := congrArg j he
  rw [shift_apply, map_sub, hJ, map_zero] at h
  unfold j at h
  rw [GraphNegative.jet_smul, Complex.conj_ofReal] at h
  rw [family, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Nat.cast_one, one_mul,
    pencil_apply, linear, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hl.le)), neg_neg]
  exact h

/-- At every vertical order the same normalized growing eigenmode
determines both first-order coefficients. -/
theorem physical_recurrence (h : Bounds F ha h1 l μ C M) (hl : 0 < l)
    {e : Space F 0} (he : Leading F ha h1 l μ e) (m : ℕ) :
    ∃ v : Space F m, coord (both F) m 0 v = coord (both F) 0 0 e ∧
      ‖v‖ ≤ costAll F ha h1 m ∧
      ∀ D : Forms (Space F m), ∃! Z, Formal l (family F ha h1 m l μ) D
        (seed v (GraphNegative.jet (both F) m v)) Z := by
  obtain ⟨v,hv,hs,hb⟩ := he.lifts m
  exact ⟨v,hv,hb,fun D => recurrence F ha h1 h m D (positive_seed F ha h1 hl hs)
    (negative_seed F ha h1 hl hs)⟩


/-- The leading row as actually inserted into the recursion. -/
theorem row_one (m : ℕ) (v : Space F m) (x y : ℝ) :
    toFun F m (seed v (GraphNegative.jet (both F) m v) 1) y *
        Complex.exp (Complex.I * x) +
      toFun F m (seed v (GraphNegative.jet (both F) m v) (-1)) y *
        Complex.exp (-Complex.I * x) = (first F v x y : ℂ) := by
  have hn (u : Space F m) : toFun F m (-u) y = -toFun F m u y := by
    unfold toFun
    by_cases hy : y ∈ both F
    · rw [Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,map_neg]
      rfl
    rw [GraphExistence.rep_out _ hy,GraphExistence.rep_out _ hy,neg_zero]
  rw [expansion,show seed v (GraphNegative.jet (both F) m v) 1 = -v by simp [seed],
    show seed v (GraphNegative.jet (both F) m v) (-1) =
      -(GraphNegative.jet (both F) m v) by simp [seed],hn,hn,GraphNegative.toFun_jet]
  rw [neg_mul,neg_mul,neg_add]

/-- Support and size estimates for the same formal solution. -/
theorem row_control (h : Bounds F ha h1 l μ C M) {m : ℕ}
    {D : Forms (Space F m)} {v : Space F m}
    {Z : WaveCoefficients.Coeff (Space F m)}
    (hz : Formal l (family F ha h1 m l μ) D
      (seed v (GraphNegative.jet (both F) m v)) Z)
    (hd : WaveCoefficients.AddsModes D) (n : ℕ) (k : ℤ) :
    (Z n k ≠ 0 → 1 ≤ |k| ∧ |k| ≤ (n:ℤ) ∧ k % 2 = (n:ℤ) % 2) ∧
    (2 ≤ n → ‖Z n k‖ ≤ M m * WaveResolvent.theta μ k * ‖WaveCoefficients.Q D Z n k‖) :=
  ⟨hz.frequency (WaveSpectrum.invertible_tail F ha h1 h m) hd n k,
   fun hn => hz.bound (h.pos_m m).le (WaveSpectrum.estimate_tail F ha h1 h m) hn k⟩

end Recursion

end Gsqg.WavePhase
