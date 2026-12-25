module

public import Gsqg.SourceShear
public import Gsqg.LateOfRaw
public import Gsqg.LateContraction
public import Gsqg.SourceWindows
public import Gsqg.StripWaveAssembly
public import Gsqg.SlowResult
public import Gsqg.SlowDiagonal

@[expose] public section

/-!
# Source estimates at the joining time

Carry the same slow solution, atomic wave and graph perturbation through
the two windows in Lemma 5.8. The upper envelopes are functions of the
mixed frequency only. The late Fourier representative is used at the
join, including for the estimate on the closed early window.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.SourceShearWindows

open Weighted (Front both)
open LateSpace (Params J Space raw rep)
open SourceShear
open Mixed
open StripLinearLow (weight second slot tiny Raw)
open StripLinearSplit (denom SourceJets)
open SourceCutoff (Mass massCost)
open StarProduct (synth)

set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable {F : Front} {p : Params} {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {r w : I → ℝ} {M N : ℝ}

abbrev Profile (F : Front) := ℝ → ℝ → J F
abbrev Left (p : Params) := Icc p.a (-p.T)
abbrev Right (p : Params) := Icc (-p.T) 0
abbrev restrictTo {F : Front} (A : Set ℝ) (f : Profile F) :=
  fun t : A => f t
def w₂ (p : Params) := second p.T p.h p.r₀ p.ω p.δ
def w₁ (p : Params) := weight p.T p.h p.r₀ p.ω
def pert (p : Params) := denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ 1

theorem raise {g : ℝ → ℝ} (h : Mass g M) (hm : M ≤ N) : Mass g N :=
  ⟨h.pos,h.zero,h.summable,h.price.trans hm⟩

section Representation

theorem represented {f : Signal I (both F)} (h : Size r w f M)
    (hr : Continuous r) (hp : ∀ t, 0 ≤ r t) (hw : Continuous w) (hw' : ∀ t, 0 ≤ w t) :
    ∃ (B : I → ℝ → J F) (g : ℝ → ℝ), Mass g M ∧
      (∀ t, Integrable (B t) mixed ∧ synth mixed (B t) = f t) ∧
      (∀ k, Continuous fun t => B t k) ∧
      ∀ k t, Real.exp (r t * |k|) * ‖nonzero (B t) k‖ ≤ w t * g k := by
  obtain ⟨q,hq,hb,he⟩ := h
  let B (t : I) (k : ℝ) : J F := w t • ((W (r t) k)⁻¹ • q k t)
  let g := nonzero (fun k => ‖q k‖ / (1+|k|))
  have hmg : massCost g = nonzero (fun k => ‖q k‖) := by
    funext k
    by_cases h : k = 0
    · simp [h,massCost,g]
    unfold massCost g
    rw [nonzero_apply _ h,nonzero_apply _ h,mul_div_cancel₀ _ (by positivity)]
  have hi : Integrable (massCost g) mixed := by
    rw [hmg]
    exact hq.norm.indicator (measurableSet_singleton 0).compl
  refine ⟨B,g,⟨?_,nonzero_zero _,hi,?_⟩,?_,?_,?_⟩
  · intro k
    by_cases hk : k = 0
    · simp [hk,g]
    unfold g
    rw [nonzero_apply _ hk]
    positivity
  · refine (integral_mono hi hq.norm (fun k => ?_)).trans hb
    rw [hmg]
    by_cases hk : k = 0
    · simp [hk]
    rw [nonzero_apply _ hk]
  · intro t
    refine ⟨unweight_int hq t (w t) hp,?_⟩
    funext x
    rw [he,SourceShear.inv,synth,← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun k => by
      simp only [B,osc,mul_smul,Complex.coe_smul,smul_comm (_ : ℂ) (_ : ℝ)])
  · intro k
    have hc : Continuous fun t => W (r t) k := by unfold W; fun_prop
    exact hw.smul ((hc.inv₀ (fun _ => (W_pos _ _).ne')).smul (q k).continuous)
  intro k t
  by_cases hk : k = 0
  · simp [hk,g]
  unfold g
  rw [nonzero_apply _ hk,nonzero_apply _ hk,← mul_div_assoc,
    le_div_iff₀' (by positivity : 0 < 1+|k|),← mul_assoc]
  change W (r t) k * ‖B t k‖ ≤ _
  have hW := W_pos (r t) k
  simp only [B,norm_smul,Real.norm_of_nonneg (hw' t),Real.norm_of_nonneg (inv_nonneg.mpr hW.le)]
  rw [mul_left_comm,mul_inv_cancel_left₀ hW.ne']
  exact mul_le_mul_of_nonneg_left ((q k).norm_coe_le_norm t) (hw' t)

def Whole (p : Params) (f : Profile F) (B : Profile F) (g j : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc p.a 0, Integrable (B t) mixed ∧ synth mixed (B t) = f t) ∧
  (∀ k, StronglyMeasurable fun t => B t k) ∧
  ∀ᵐ k ∂mixed,
    (∀ t ∈ Left p, Real.exp (p.ρ t * |k|) * ‖nonzero (B t) k‖ ≤ p.ω * j k) ∧
    (∀ t ∈ Right p, Real.exp (p.ρ t * |k|) * ‖nonzero (B t) k‖ ≤ w₂ p t * g k) ∧
    ContinuousOn (fun t => B t k) (Left p) ∧ ContinuousOn (fun t => B t k) (Right p)

theorem glue {f : Profile F} (ha : p.a ≤ -p.T) (ht : 0 ≤ p.T)
    (hd : 0 ≤ p.δ)
    (h₀ : Size (fun t : Left p => p.ρ t) (fun _ => p.ω) (restrictTo (Left p) f) M)
    (h₁ : Size (fun t : Right p => p.ρ t) (fun t => w₂ p t) (restrictTo (Right p) f) N) :
    ∃ (B : Profile F) (g j : ℝ → ℝ), Mass g N ∧ Mass j M ∧ Whole p f B g j := by
  have hL (t : Left p) : t.val ∈ p.I :=
    ⟨p.ha.1.trans t.property.1,t.property.2.trans (neg_nonpos.mpr ht)⟩
  have hR (t : Right p) : t.val ∈ p.I :=
    ⟨p.ha.1.trans (ha.trans t.property.1),t.property.2⟩
  have hW : Continuous fun t : Right p => weight p.T p.h p.r₀ p.ω t := by
    have hEq : (fun t : Right p => weight p.T p.h p.r₀ p.ω t) =
        (fun t : Right p => EvolutionFrozen.radius p.h p.r₀ t + p.ω) :=
      funext fun t => ite_eq_right (not_lt.mpr t.property.1)
    rw [hEq]
    unfold EvolutionFrozen.radius
    fun_prop
  have h₂ : Continuous fun t : Right p => w₂ p t :=
    (hW.pow 2).add (continuous_const.mul hW)
  obtain ⟨A,j,hj,hA,hAc,hAL⟩ := represented h₀
    (p.continuous.comp_continuous continuous_subtypeVal hL)
    (fun t => (p.radius _ (hL t)).1) continuous_const (fun _ => p.w.omega.le)
  obtain ⟨C,g,hg,hC,hCc,hCR⟩ := represented h₁
    (p.continuous.comp_continuous continuous_subtypeVal hR)
    (fun t => (p.radius _ (hR t)).1) h₂ (fun t =>
      add_nonneg (sq_nonneg _) (mul_nonneg hd (p.w.omega.le.trans (p.w.low _))))
  let i₀ : Left p := ⟨-p.T,ha,le_rfl⟩
  let i₁ : Right p := ⟨-p.T,le_rfl,neg_nonpos.mpr ht⟩
  have hjoint : A i₀ =ᵐ[mixed] C i₁ :=
    StarProduct.synth_injective_ae (hA i₀).1 (hC i₁).1 ((hA i₀).2.trans (hC i₁).2.symm)
  let B (t : ℝ) := if t < -p.T then A (projIcc p.a (-p.T) ha t)
    else C (projIcc (-p.T) 0 (neg_nonpos.mpr ht) t)
  have left (t : ℝ) (h : t ∈ Left p) (h' : t < -p.T) : B t = A ⟨t,h⟩ := by
    unfold B
    rw [ite_eq_left h',projIcc_of_mem _ h]
  have right (t : ℝ) (h : t ∈ Right p) : B t = C ⟨t,h⟩ := by
    unfold B
    rw [ite_eq_right (not_lt.mpr h.1),projIcc_of_mem _ h]
  refine ⟨B,g,j,hg,hj,?_,?_,?_⟩
  · intro t ht'
    by_cases h : t < -p.T
    · rw [left t ⟨ht'.1,h.le⟩ h]
      exact hA _
    rw [right t ⟨not_lt.mp h,ht'.2⟩]
    exact hC _
  · intro k
    classical
    have x : Continuous fun t => A (projIcc p.a (-p.T) ha t) k :=
      (hAc k).comp continuous_projIcc
    have y : Continuous fun t => C (projIcc (-p.T) 0 (neg_nonpos.mpr ht) t) k :=
      (hCc k).comp continuous_projIcc
    convert x.stronglyMeasurable.piecewise (measurableSet_Iio (a := -p.T))
      y.stronglyMeasurable using 1
    funext t
    simp only [B,Set.piecewise,mem_Iio]
    split <;> rfl
    infer_instance
  filter_upwards [hjoint] with k hk
  constructor
  · intro t ht'
    rcases ht'.2.eq_or_lt with he|hl
    · subst t
      rw [right _ i₁.property]
      have hne : nonzero (A i₀) k = nonzero (C i₁) k := by
        by_cases e : k = 0
        · simp [e]
        rw [nonzero_apply _ e,nonzero_apply _ e,hk]
      have hu := hAL k i₀
      rw [hne] at hu
      exact hu
    rw [left t ht' hl]
    exact hAL k ⟨t,ht'⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht'
    rw [right t ht']
    exact hCR k ⟨t,ht'⟩
  · have x : Continuous fun t => A (projIcc p.a (-p.T) ha t) k :=
      (hAc k).comp continuous_projIcc
    refine x.continuousOn.congr (fun t ht' => ?_)
    simp only [projIcc_of_mem _ ht']
    rcases ht'.2.eq_or_lt with he|hl
    · subst t
      rw [right _ i₁.property]
      exact hk.symm
    rw [left t ht' hl]
  have y : Continuous fun t => C (projIcc (-p.T) 0 (neg_nonpos.mpr ht) t) k :=
    (hCc k).comp continuous_projIcc
  refine y.continuousOn.congr (fun t ht' => ?_)
  simp only [projIcc_of_mem _ ht']
  rw [right t ht']

end Representation

section Output
variable {g j : ℝ → ℝ} {f B : Profile F}

def row (B : Profile F) (k t : ℝ) := nonzero (B t) k

theorem Whole.controls (h : Whole p f B g j) (hg : Mass g N) (hj : Mass j M)
    (hμ : p.μ ≤ 1) (hd : 0 ≤ p.δ) (lam : ℝ → ℝ) :
    (∀ t, row B 0 t = 0) ∧
    ∀ᵐ k ∂mixed,
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω p.δ |k| (2*g k) (j k) lam p.ρ (row B k) 0 ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω p.δ |k| (g k) (g k) p.n₇ p.ρ (row B k) 0 := by
  refine ⟨fun _ => nonzero_zero _,?_⟩
  filter_upwards [h.2.2] with k hk
  have hm : StronglyMeasurable (row B k) := by
    change StronglyMeasurable (fun t => nonzero (B t) k)
    by_cases e : k = 0
    · simp only [e,nonzero_zero]; exact stronglyMeasurable_const
    simp only [nonzero_apply _ e]
    exact h.2.1 k

  have hc (t : ℝ) (ht : t ∈ Right p) (i : Fin 2) :
      Real.exp (p.ρ t * |k|) * StripLinearSplit.val i (row B k t) ≤
        w₂ p t * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i.val t * g k := by
    have hq := zero_lt_one.trans_le p.w.large
    have he := EvolutionFrozen.radius_pos p.w.amp p.h (-p.T)
    have hr := EvolutionFrozen.radius_pos p.w.amp p.h t
    have hs : 1 ≤ slot p.Q p.μ p.T p.h p.r₀ p.n₇ i.val t :=
      ((one_le_inv₀ (pow_pos p.w.pos _)).mpr (pow_le_one₀ p.w.pos.le hμ)).trans
        (le_add_of_nonneg_right (by positivity))
    have hp := p.w.omega.trans_le (p.w.low t)
    have hw : 0 ≤ w₂ p t := add_nonneg (sq_nonneg _) (mul_nonneg hd hp.le)
    exact (mul_le_mul_of_nonneg_left (VerticalJet.norm_coord_le _ _ i _) (Real.exp_pos _).le).trans
      ((hk.2.1 _ ht).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hw hs) (hg.pos k)))
  have hJ : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω p.δ |k| (g k) (g k) p.n₇ p.ρ (row B k) 0 :=
    ⟨hg.pos k,hg.pos k,fun t ht => by
      rw [Pi.zero_apply,norm_zero,mul_zero,add_zero]
      exact hc _ ht 0,fun _ ht => hc _ ht 1⟩
  refine ⟨⟨mul_nonneg (by norm_num) (hg.pos k),hj.pos k,hm.aestronglyMeasurable,
    aestronglyMeasurable_const,?_,?_,p.n₇,g k,g k,fun t ht => ⟨hJ.bound₀ _ ht,hJ.bound₁ _ ht⟩⟩,hJ⟩
  · intro t ht
    rw [Pi.zero_apply,norm_zero,mul_zero,add_zero]
    exact hk.1 t ht
  intro t ht
  rw [Pi.zero_apply,norm_zero,mul_zero,add_zero]
  refine (mul_le_mul_of_nonneg_left (SourceCutoff.weighted_le _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_left_comm (second _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (hk.2.1 _ ht) (by norm_num)

theorem base {Q L : ℝ} (hL : 0 ≤ L) (hg : Mass g N) (hj : Mass j M)
    (hs : 4*N ≤ Q ^ (-(1/6):ℝ)) (he : M ≤ Real.exp (-(L^(1/15:ℝ))) ^ (2/3:ℝ)) :
    LateContraction.Base Q L (fun k => 2*g k) g g j := by
  have h : Mass (fun k => 2*g k+g k+g k) (4*N) := by
    rw [show (fun k => 2*g k+g k+g k) = (fun k => 4*g k) by funext; ring]
    exact hg.scale (by norm_num)
  exact ⟨LateContraction.Cap.of_mass (raise h hs),
    (LateContraction.Cap.of_mass (raise hj he)).early hL⟩

theorem difference {L d : ℝ} {x : ℝ → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hg : Mass g N) (hj : Mass j M)
    (hs : 2*N ≤ (L^70)⁻¹*d) (hs' : 2*N ≤ d) (he : M ≤ tiny L*d) :
    LateContraction.Difference L 1 d x (fun k => 2*g k) g g j := by
  have h := hg.scale (show (0:ℝ) ≤ 2 by norm_num)
  refine LateContraction.Difference.of_mass (raise h hs)
    (ae_of_all _ fun k => le_add_of_nonneg_left (mul_nonneg zero_le_one
      (add_nonneg (hx _) (hx _)))) ?_ (raise hj he)
  rw [one_mul,show (fun k => g k + g k) = (fun k => 2*g k) by funext; ring]
  exact raise h hs'

end Output

section Perturb
open LateContraction (jet jet_nonneg jet_mass jet_point)

def graph (z : Space F p) : Profile F := fun t => synth mixed (fun k => raw z k t)

theorem graph_sub (z y : Space F p) : graph (z-y) = graph z - graph y := by
  funext t x
  have hi (u : Space F p) : Integrable (fun k => raw u k t) mixed :=
    eval_int (LateSpace.rep_integrable u) (p.clamp t)
  simp only [graph,synth,Pi.sub_apply]
  rw [← integral_sub (Push.integrable_phase (S := fun k => k) (hi z) measurable_id x)
    (Push.integrable_phase (S := fun k => k) (hi y) measurable_id x)]
  exact integral_congr_ae ((LateSpace.raw_sub z y).mono fun k hk => by simp only [hk,smul_sub])

omit [CompactSpace I] in
theorem restrict_meas {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [NormedAddCommGroup X] {s : I → A} (hs : Continuous s) {q : ℝ → C(A,X)}
    (hq : AEStronglyMeasurable q mixed) :
    AEStronglyMeasurable (fun k => (⟨fun t => q k (s t),
      (q k).continuous.comp hs⟩ : C(I,X))) mixed := by
  let R (u : C(A,X)) : C(I,X) := ⟨fun t => u (s t),u.continuous.comp hs⟩
  have hc : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.eval (hs.comp continuous_snd)
  exact hc.comp_aestronglyMeasurable hq

set_option maxHeartbeats 900000 in
theorem graph_size [Nonempty I] (z : Space F p) (s : I → ℝ) (hs : Continuous s)
    (ht : ∀ t, s t ∈ Icc p.a 0)
    (hw : Continuous w) (hw' : ∀ t, 0 < w t)
    (hb : ∀ t, ∀ i : Fin 2, denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val (s t) ≤ w t) :
    Size (fun t => p.ρ (s t)) w (fun t => graph z (s t)) ‖z‖ := by
  have hρ := p.continuous.comp_continuous hs (fun t =>
    show s t ∈ p.I from ⟨p.ha.1.trans (ht t).1,(ht t).2⟩)
  have hu : Continuous p.clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let R (k : ℝ) : Curve I (both F) := ⟨fun t => raw z k (s t),
    (LateSpace.raw_continuous z k).comp hs⟩
  have hm : AEStronglyMeasurable R mixed := restrict_meas (hu.comp hs) (LateSpace.rep_meas z)
  refine Size.of_slots hρ hw hw' R hm w (fun _ => le_rfl)
    (jet z 0) (jet z 1) (jet_mass z).summable (jet_mass z).price ?_
  refine ae_of_all _ fun k => ⟨jet_nonneg z _ _, fun t => ?_⟩
  have hi (i : Fin 2) := (jet_point z i k (ht t)).trans
    (mul_le_mul_of_nonneg_right (hb t i) (jet_nonneg z _ _))
  exact ⟨hi 0,hi 1⟩

variable {K : ℝ}

theorem denom_le (hμ : p.μ ≤ 1) (s : ℝ) (i : Fin 2) :
    denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val s ≤ pert p s := by
  have hi : i.val ≤ 1 := by omega
  have hn : (1+i.val)*p.n₇ ≤ (1+1)*p.n₇ := Nat.mul_le_mul_right p.n₇ (by omega)
  have hq := pow_le_pow_right₀ p.w.large hn
  unfold pert denom
  refine mul_le_mul_of_nonneg_left ?_ (p.w.omega.le.trans (p.w.low _))
  split
  · exact hq
  have hm := (one_le_inv₀ p.w.pos).mpr hμ
  rw [slot,slot,← inv_pow,← inv_pow]
  exact add_le_add (pow_le_pow_right₀ hm (by omega))
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq (EvolutionFrozen.radius_pos p.w.amp _ _).le)
      (EvolutionFrozen.radius_pos p.w.amp _ _).le)

theorem early_denom (hμ : p.μ = (p.L^40)⁻¹) (hk : 2*(p.L^200+p.Q^(2*p.n₇)) ≤ K)
    {s : ℝ} (hs : s ≤ -p.T) : pert p s ≤ K*p.ω := by
  have hx : p.Q^(2*p.n₇) ≤ p.L^200+p.Q^(2*p.n₇) := le_add_of_nonneg_left (by positivity)
  have hp : 0 < p.L := zero_lt_one.trans_le p.hL
  have hq := zero_lt_one.trans_le p.w.large
  have hu : 0 ≤ p.L^200+p.Q^(2*p.n₇) := by positivity
  rw [pert,denom,hμ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk p.w.omega.le)
  rw [mul_right_comm (2:ℝ)]
  refine mul_le_mul (p.w.high hs) ?_ ?_ (by have := p.w.omega; positivity)
  · split
    · exact hx
    next h =>
      have he := le_antisymm hs (not_lt.mp h)
      change lateFactor p.L p.Q p.T p.h p.r₀ p.n₇ s ≤ _
      rw [lateFactor_eq,he,mul_div_cancel_right₀ _ (EvolutionFrozen.radius_pos p.w.amp _ _).ne']
  split
  · positivity
  unfold slot
  have := EvolutionFrozen.radius_pos p.w.amp p.h (-p.T)
  have := EvolutionFrozen.radius_pos p.w.amp p.h s
  positivity

end Perturb

section Physical

open StripTimes (epsilon)
open GraphFront (lower)
open GraphInitial (lower_norm size_le)

variable {m : ℕ} {p₀ : SlowStrip.Scales}
  {α d l K C C₀ V M₀ D R f : ℝ}
  {ν β χ : ℝ → ℝ}
  {U : p₀.I → StripProjection.Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}

def slowMap (F : Front) {m : ℕ} (hm : 1 ≤ m) :
    VerticalJet.Jet (VerticalJet.domain F.ε) m →L[ℂ] J F :=
  (lower F hm).comp (SlowProjection.front F m).symm.toContinuousLinearEquiv.toContinuousLinearMap

def slowGraph (F : Front) (hm : 1 ≤ m) (u : p₀.Fourier (VerticalJet.domain F.ε) m)
    (τ : ℝ → p₀.I) : Profile F :=
  fun t => synth volume (fun k => slowMap F hm (SlowStrip.Scales.Symbol.raw u k (τ t)))

theorem slow_size (hm : 1 ≤ m) (h : SlowResult.Result F d l K ν χ β U u)
    (τ : ℝ → p₀.I) (s : I → ℝ) (ht : Continuous fun i => τ (s i))
    (hC : 1 ≤ C) (hf : 1 ≤ C*f) (hs : ∀ i, f ≤ p₀.scale (τ (s i)))
    (hr : Continuous r) (hr' : ∀ i, 0 ≤ r i) (hb : ∀ i, r i ≤ f/16) :
    Size r (fun _ => epsilon l ^ 3) (fun i => slowGraph F hm u τ (s i)) C := by
  have hJ (a) : ‖slowMap F hm a‖ ≤ ‖a‖ := by
    change ‖lower F hm ((SlowProjection.front F m).symm a)‖ ≤ _
    rw [lower_norm]
    exact (size_le hm _).trans_eq ((SlowProjection.front F m).symm.norm_map a)
  refine (Size.slowGraph u _ hJ _ ht h.gap hC hf hs hr hr' hb).normalize
    (pow_pos (Real.exp_pos _) _) ?_
  rw [mul_comm _ C]
  exact mul_le_mul_of_nonneg_left h.solution.2.1 (zero_le_one.trans hC)

def fundamental (F : Front) (z : ℝ → J F) : Profile F :=
  fun t => synth mixed (WaveVarying.modes z t)

def tail (F : Front) (L f : ℝ) (Z : ℕ → ℤ → VerticalJet.Jet (both F) 2) : Profile F :=
  fun t => synth mixed (StripWaveAssembly.mode L f Z t)

def pairCost (f V : ℝ) := 4 * Real.exp (f/16) * (1+V)

theorem tail_size [Nonempty I] {L : ℝ} {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}
    (hL : 0 < L) (h : StripWaveTail.Estimate L f N Z)
    (s : I → ℝ) (hs : Continuous s) (hs' : ∀ i, s i ≤ 0)
    (hr : Continuous r) (hr' : ∀ i, r i ≤ f/16)
    (hv : Continuous w) (hv' : ∀ i, 0 < w i)
    (hx : ∀ i, L^2 * StripWave.amplitude L f (s i)^2 ≤ w i) :
    Size r w (fun i => tail F L f Z (s i)) N := by
  let J₁ := lower F (Nat.le_succ 1)
  have hJ (a) : ‖J₁ a‖ ≤ ‖a‖ := by
    unfold J₁
    rw [lower_norm]
    exact size_le (Nat.le_succ 1) _
  exact Size.waveTail hL h J₁ J₁.continuous hJ s hs hs' hr hr' hv hv' hx

end Physical

def First (p : Params) (w : ℝ → ℝ) (f : Profile F) (M : ℝ) :=
  Size (fun t : Left p => p.ρ t) (fun t => w t) (restrictTo (Left p) f) M

def Last (p : Params) (w : ℝ → ℝ) (f : Profile F) (M : ℝ) :=
  Size (fun t : Right p => p.ρ t) (fun t => w t) (restrictTo (Right p) f) M

structure Inputs (p : Params) (ε C D N : ℝ) (u z Z : Profile F) : Prop where
  slow₀ : First p (fun _ => ε^3) u C
  slow₁ : Last p (fun _ => ε^3) u C
  pair₀ : First p (fun _ => p.ω) z D
  pair₁ : Last p (w₁ p) z D
  tail₀ : First p (fun _ => ε*p.ω) Z N
  tail₁ : Last p (fun t => p.L^2 * w₁ p t^2) Z N

section Inputs
open StripTimes (epsilon)
open StripWave (amplitude terminal)
open WaveVarying (lateWeight)

variable {m : ℕ} {p₀ : SlowStrip.Scales}
  {α d l K C C₀ V M₀ D R f Λ U₀ C₅ : ℝ}
  {ν β χ : ℝ → ℝ}
  {U : p₀.I → StripProjection.Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}
  {z : ℝ → J F} {v : J F} {κ : ℝ → ℝ}
  {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

/-- The same u, z and Z supply all six graph estimates. τ is the physical
inverse clock on the strip, with values in the closed slow time interval. -/
theorem inputs (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β U u)
    (τ : ℝ → p₀.I) (ht : ContinuousOn τ (Icc p.a 0))
    (hC : 1 ≤ C) (hf : 1 ≤ C*f)
    (hs : ∀ t ∈ Icc p.a 0, f ≤ p₀.scale (τ t))
    (hz : ContinuousOn z (Icc p.a 0))
    (hw : StripWaveAssembly.SourceReady p.a p.T p.Q p.L f Λ U₀ C₅ V N (epsilon l) κ z v Z)
    (hZ : StripWaveTail.Estimate p.L f N Z)
    (hn : C₅ + Λ + 2 ≤ (p.n₆:ℝ))
    (ha : p.a ≤ -p.T) (hT : 0 ≤ p.T) (hh : p.h = FirstScale.growth f p.L) (hr : p.r₀ = terminal p.L) (hR : p.R ≤ f/16)
    (he : p.L^2 * p.ω ≤ epsilon l) :
    Inputs p (epsilon l) C (pairCost f V) N
      (slowGraph F hm u τ) (fundamental F z) (tail F p.L f Z) := by
  have hL' := zero_lt_one.trans_le p.hL
  have H (t : Left p) : t.val ∈ Icc p.a 0 :=
    ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr hT)⟩
  have J' (t : Right p) : t.val ∈ Icc p.a 0 := ⟨ha.trans t.property.1,t.property.2⟩
  have hu' : Icc p.a 0 ⊆ p.I := Icc_subset_Icc p.ha.1 le_rfl
  have cL := p.continuous.comp_continuous continuous_subtypeVal (fun t => hu' (H t))
  have cR := p.continuous.comp_continuous continuous_subtypeVal (fun t => hu' (J' t))
  have bL (t : Left p) := (p.radius _ (hu' (H t))).2.trans hR
  have bR (t : Right p) := (p.radius _ (hu' (J' t))).2.trans hR
  have : Nonempty (Left p) := ⟨⟨-p.T,ha,le_rfl⟩⟩
  have : Nonempty (Right p) := ⟨⟨0,neg_nonpos.mpr hT,le_rfl⟩⟩

  have hω : p.ω = WaveVarying.base p.Q (p.n₆:ℝ) p.L f p.T := by
    rw [p.w.endpoint,hh,hr,WaveVarying.base,Real.rpow_natCast]
    rfl
  have hW (t : ℝ) : w₁ p t = lateWeight p.Q (p.n₆:ℝ) p.L f p.T t := by
    rw [w₁,hh,hr,hω]
    rfl
  have hWe (t : Right p) : w₁ p t = amplitude p.L f t + p.ω := by
    rw [hW,WaveVarying.late_eq t.property.1,hω]
  have cW : Continuous fun t : Right p => w₁ p t := by
    simp_rw [hWe]
    unfold amplitude
    fun_prop
  have pW (t : Right p) : 0 < w₁ p t := p.w.omega.trans_le (p.w.low _)
  obtain ⟨_,_,_,_,_,hI,hJ⟩ := hw _ hn
  refine ⟨slow_size hm hu τ _ (ht.comp_continuous continuous_subtypeVal H) hC hf
    (fun t => hs _ (H t)) cL (fun t => (p.radius _ (hu' (H t))).1) bL,
    slow_size hm hu τ _ (ht.comp_continuous continuous_subtypeVal J') hC hf
    (fun t => hs _ (J' t)) cR (fun t => (p.radius _ (hu' (J' t))).1) bR,?_,?_,?_,?_⟩
  · refine Size.pair _ (hz.comp_continuous continuous_subtypeVal H) cL bL
      continuous_const (fun _ => p.w.omega) ?_
    intro t
    rw [hω]
    exact (hI _ t.property).2.1
  · refine Size.pair _ (hz.comp_continuous continuous_subtypeVal J') cR bR cW pW ?_
    intro t
    rw [hW]
    exact (hJ _ t.property).2.1
  · refine tail_size hL' hZ _ continuous_subtypeVal (fun t => (H t).2)
      cL bL continuous_const (fun _ => mul_pos (Real.exp_pos _) p.w.omega) ?_
    intro t
    have hx : amplitude p.L f t ≤ p.ω := hω.symm ▸ (hI _ t.property).1
    rw [sq (amplitude _ _ _),← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans he)
      hx (StripWave.amplitude_pos hL' f _).le (Real.exp_pos _).le
  refine tail_size hL' hZ _ continuous_subtypeVal (fun t => t.property.2)
    cR bR (continuous_const.mul (cW.pow 2))
    (fun t => mul_pos (pow_pos hL' _) (pow_pos (pW t) _)) ?_
  intro t
  simp only [hWe]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (StripWave.amplitude_pos hL' f _).le
    (le_add_of_nonneg_right p.w.omega.le) _) (sq_nonneg _)

end Inputs

def resid (F : Front) (b : ℝ → ℝ) (u z Z : Profile F) : Profile F :=
  residual b (GraphFront.axis F 1) u (z+Z) Z

def diff (e b : ℝ → ℝ) (u z Z : Profile F) (x y : Space F p) : Profile F :=
  fourth e (GraphFront.axis F 1) (graph x - graph y) +
    fifth b u (z+Z) (graph x) (graph y) (graph x - graph y)

def baseCost (F : Front) (C D N : ℝ) :=
  ‖GraphFront.axis F 1‖*N + (C+1/2*(D+N))*(D+N)

def gain (F : Front) (C D N P H : ℝ) :=
  P * ‖GraphFront.axis F 1‖ + H * (C+((D+N)+1))

def latePrice (p : Params) := 3*p.L^400*p.Q^(-(1/2):ℝ)
def lateBase (p : Params) := 2*p.L^2*p.Q^(-(1/2):ℝ)

structure Clocks (p : Params) (ε K : ℝ) (e b : ℝ → ℝ) : Prop where
  start : p.a ≤ -p.T
  finish : 0 ≤ p.T
  param : p.μ = (p.L^40)⁻¹
  square : p.δ^2 = ε
  pos : 0 ≤ p.δ
  Kpos : 1 ≤ K
  enough : 2*(p.L^200+p.Q^(2*p.n₇)) ≤ K
  rate : p.μ ≤ 1/2
  tail₀ : ε*p.ω ≤ p.ω
  tail₁ : ∀ t ∈ Right p, p.L^2*w₁ p t^2 ≤ w₁ p t
  first : Rates (fun t : Left p => p.ρ t) (fun t => e t) (fun t => b t)
    (fun _ => ε^3) (fun _ => p.ω) (fun _ => ε*p.ω) (fun _ => K*p.ω)
    (fun _ => p.ω) (K*ε^2) (ε^2) (2*K*ε)
  last : Rates (fun t : Right p => p.ρ t) (fun t => e t) (fun t => b t)
    (fun _ => ε^3) (fun t => w₁ p t) (fun t => p.L^2*w₁ p t^2)
    (fun t => pert p t) (fun t => w₂ p t) ε (latePrice p) (lateBase p)

section Assembly

variable {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}

theorem Clocks.earlyZ (h : Clocks p ε K e b) (x : Space F p) :
    First p (fun _ => K*p.ω) (graph x) ‖x‖ := by
  have : Nonempty (Left p) := ⟨⟨-p.T,h.start,le_rfl⟩⟩
  refine graph_size x _ continuous_subtypeVal
    (fun t => ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr h.finish)⟩)
    h.first.perturb h.first.perturb_pos ?_
  exact fun t i => (denom_le (h.rate.trans (by norm_num)) _ i).trans
    (early_denom h.param h.enough t.property.2)

theorem Clocks.lateZ (h : Clocks p ε K e b) (x : Space F p) :
    Last p (pert p) (graph x) ‖x‖ := by
  have : Nonempty (Right p) := ⟨⟨0,neg_nonpos.mpr h.finish,le_rfl⟩⟩
  exact graph_size x _ continuous_subtypeVal
    (fun t => ⟨h.start.trans t.property.1,t.property.2⟩)
    h.last.perturb h.last.perturb_pos (fun t => denom_le (h.rate.trans (by norm_num)) _)

theorem estimates (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (x y : Space F p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    First p (fun _ => p.ω) (resid F b u z Z) (2*K*ε * baseCost F C D N) ∧
    Last p (w₂ p) (resid F b u z Z) (lateBase p * baseCost F C D N) ∧
    First p (fun _ => p.ω) (diff e b u z Z x y)
      (gain F C D N (K*ε^2) (ε^2) * ‖x-y‖) ∧
    Last p (w₂ p) (diff e b u z Z x y)
      (gain F C D N ε (latePrice p) * ‖x-y‖) := by
  have d₀ := h.earlyZ (x-y)
  have d₁ := h.lateZ (x-y)
  rw [graph_sub] at d₀ d₁
  have a₀ := h.earlyZ x
  have b₀ := h.earlyZ y
  have a₁ := h.lateZ x
  have b₁ := h.lateZ y
  unfold First at d₀ a₀ b₀
  unfold Last at d₁ a₁ b₁
  obtain ⟨hR₀,hF₀,hG₀⟩ := h.first.sources (fun _ => h.tail₀) (GraphFront.axis F 1)
    i.slow₀ i.pair₀ i.tail₀ (a₀.mono hx) (b₀.mono hy) d₀
  obtain ⟨hR₁,hF₁,hG₁⟩ := h.last.sources (fun t => h.tail₁ _ t.property) (GraphFront.axis F 1)
    i.slow₁ i.pair₁ i.tail₁ (a₁.mono hx) (b₁.mono hy) d₁
  refine ⟨?_,?_,?_,?_⟩
  · rw [baseCost,mul_add]
    exact hR₀
  · rw [baseCost,mul_add]
    exact hR₁
  · rw [gain,add_mul,mul_assoc,mul_assoc (ε^2)]
    exact hF₀.add hG₀ h.first.rad_pos
  · rw [gain,add_mul,mul_assoc,mul_assoc (latePrice p)]
    exact hF₁.add hG₁ h.last.rad_pos

end Assembly

section Budget
open StripTimes (q q_pos epsilon nextScale power_absorbed tendsto_q)

def baseGoal (Q : ℝ) := Q ^ (-(1/6):ℝ)/32
def joinGoal (L : ℝ) := Real.exp (-(L^(1/15:ℝ))) ^ (2/3:ℝ)/8
def diffGoal (L : ℝ) := (L^70)⁻¹/8
def earlyGoal (L : ℝ) := tiny L/8

structure Budget (F : Front) (L Q ε K C D N : ℝ) : Prop where
  base₀ : 2*K*ε * baseCost F C D N ≤ joinGoal L
  base₁ : 2*(2*L^2*Q^(-(1/2):ℝ) * baseCost F C D N) ≤ baseGoal Q
  diff₀ : gain F C D N (K*ε^2) (ε^2) ≤ earlyGoal L
  diff₁ : 2*gain F C D N ε (3*L^400*Q^(-(1/2):ℝ)) ≤ diffGoal L

/-- Explicit shares of the budget for the finite sum. The constants C,
D and N bound the slow, varying and tail inputs at the fixed front. -/
theorem budgets (F : Front) {C D N : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 ≤ N) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, Budget F (nextScale l) (q l) (epsilon l) (q l^m) C D N := by
  let A := ‖GraphFront.axis F 1‖
  let B := C + ((D+N)+1)
  let Y := baseCost F C D N
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  have hY : 0 ≤ Y := by unfold Y baseCost; positivity
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [hL.eventually_ge_atTop 1, tendsto_q.eventually_ge_atTop 1,
    early_absorb (16*Y) m (by norm_num : (2/3:ℝ) < 1),
    early_absorb (8*(A+B)) m (by norm_num : (1/2:ℝ)<1),
    early_absorb 1 1 (by norm_num : (0:ℝ)<1),late_absorb (128*Y),
    late_absorb (16*(A+3*B)),power_absorbed 1 ((5/4:ℝ)*70) (by norm_num : (0:ℝ)<1/3),
    eventually_gt_atTop (0:ℝ)] with l hL hQ he hj hi hb hd hp hl
  let Q := q l
  let L := nextScale l
  let E := epsilon l
  let K := Q^m
  have hq : 0 < Q := q_pos _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hE : 0 < E := Real.exp_pos _
  have hK : 1 ≤ K := one_le_pow₀ hQ
  have hQh : 0 ≤ Q^(-(1/2):ℝ) := (Real.rpow_pos_of_pos hq _).le
  have hsmall : E ≤ Q^(-(1/2):ℝ) := by
    rw [one_mul,pow_one,Real.rpow_zero,mul_comm] at hi
    exact (((le_div_iff₀ hq).mpr hi).trans_eq (one_div Q)).trans (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num))
  have hE' : E ≤ 1 := hsmall.trans (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num))
  have hK' : E^2 ≤ K*E^2 := le_mul_of_one_le_left (sq_nonneg _) hK
  have hP : K*E^2 ≤ K*E := mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hE.le hE' (by norm_num)) (zero_le_one.trans hK)
  have hbig : E ≤ L^400 * Q^(-(1/2):ℝ) :=
    hsmall.trans (le_mul_of_one_le_left hQh (one_le_pow₀ hL))
  rw [one_mul,Real.rpow_mul hl.le,show (70:ℝ) = ((70:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hp
  have hloss : Q^(-(1/3):ℝ) ≤ (L^70)⁻¹ := by
    rw [Real.rpow_neg hq.le]
    exact inv_anti₀ (by positivity : 0 < L^70) hp

  constructor
  · change 2*K*E*Y ≤ E^(2/3:ℝ)/8
    change 16*Y*K*E ≤ E^(2/3:ℝ) at he
    linarith only [he]
  · have hQ' : Q^(-(1/3):ℝ) ≤ Q^(-(1/6):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    change 2 * (2*L^2*Q^(-(1/2):ℝ)*Y) ≤ Q^(-(1/6):ℝ)/32
    change 128*Y*L^400*Q^(-(1/2):ℝ) ≤ Q^(-(1/3):ℝ) at hb
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by norm_num : 2 ≤ 400))
      (mul_nonneg hY hQh)
    linarith only [hb,hu,hQ']
  · change K*E^2*A+E^2*B ≤ tiny L/8
    have ht : tiny L = E^(1/2:ℝ) := by
      rw [StripLinearLow.tiny_eq_sqrt,Real.sqrt_eq_rpow]
      rfl
    rw [ht]
    change 8*(A+B)*K*E ≤ E^(1/2:ℝ) at hj
    linarith only [hj,mul_le_mul_of_nonneg_right hP hA,
      mul_le_mul_of_nonneg_right (hK'.trans hP) hB]
  · change 2*(E*A+3*L^400*Q^(-(1/2):ℝ)*B) ≤ (L^70)⁻¹/8
    change 16*(A+3*B)*L^400*Q^(-(1/2):ℝ) ≤ Q^(-(1/3):ℝ) at hd
    linarith only [hd,hloss,mul_le_mul_of_nonneg_right hbig hA]

end Budget

section Integrated
open LateContraction (Base Difference energy energy_nonneg ball)

def Channels (p : Params) (f : Profile F) (B : Profile F) (g j : ℝ → ℝ)
    (cost late : ℝ) : Prop :=
  Mass (fun k => 2*g k) late ∧ Mass g late ∧ Mass j cost ∧ Whole p f B g j ∧
  (∀ t, row B 0 t = 0) ∧
  ∀ lam : ℝ → ℝ, ∀ᵐ k ∂mixed,
    Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω p.δ |k| (2*g k) (j k) lam p.ρ (row B k) 0 ∧
    SourceJets p.Q p.μ p.T p.h p.r₀ p.ω p.δ |k| (g k) (g k) p.n₇ p.ρ (row B k) 0

theorem channels {f B : Profile F} {g j : ℝ → ℝ} {A D : ℝ}
    (s : Whole p f B g j) (hg : Mass g N) (hj : Mass j M)
    (hμ : p.μ ≤ 1) (hd : 0 ≤ p.δ) (hA : M ≤ A) (hD : 2*N ≤ D) :
    Channels p f B g j A D := by
  have hn : 0 ≤ N := (integral_nonneg (μ := mixed) (f := massCost g)
    (fun k => mul_nonneg (by positivity) (hg.pos k))).trans hg.price
  exact ⟨raise (hg.scale (by norm_num)) hD,raise hg (by linarith),raise hj hA,s,
    fun _ => nonzero_zero _,fun lam => (s.controls hg hj hμ hd lam).2⟩

variable {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}

/-- Actual source envelopes for r₂ and for T₄+T₅. All estimates for a
given component refer to one and the same Fourier representative. -/
theorem integrated (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hb : Budget F p.L p.Q ε K C D N)
    (x y : Space F p) (hx : ‖x‖ ≤ ball p.Q) (hy : ‖y‖ ≤ ball p.Q) :
    (∃ B g j,
      Channels p (resid F b u z Z) B g j (joinGoal p.L) (baseGoal p.Q) ∧
      Base p.Q p.L (fun k => 2*g k) g g j) ∧
    (∃ B g j,
      Channels p (diff e b u z Z x y) B g j
        (earlyGoal p.L*‖x-y‖) (diffGoal p.L*‖x-y‖) ∧
      Difference p.L 1 ‖x-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (x-y)))
        (fun k => 2*g k) g g j) := by
  have hball : ball p.Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p.w.large (by norm_num)
  have hμ := h.rate.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := estimates h i x y (hx.trans hball) (hy.trans hball)
  constructor
  · obtain ⟨B,g,j,hg,hj,hs⟩ := glue h.start h.finish h.pos h₀ h₁
    refine ⟨B,g,j,channels hs hg hj hμ h.pos hb.base₀ hb.base₁,
      base (zero_le_one.trans p.hL) hg hj ?_ ?_⟩
    · have hh := hb.base₁
      unfold baseGoal at hh
      unfold lateBase
      linarith only [hh,(Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) (-(1/6))).le]
    · exact hb.base₀.trans (div_le_self (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num))
  obtain ⟨B,g,j,hg,hj,hs⟩ := glue h.start h.finish h.pos h₂ h₃
  have he := mul_le_mul_of_nonneg_right hb.diff₀ (norm_nonneg (x-y))
  have hd := mul_le_mul_of_nonneg_right hb.diff₁ (norm_nonneg (x-y))
  rw [mul_assoc] at hd
  refine ⟨B,g,j,channels hs hg hj hμ h.pos he hd,
    difference (energy_nonneg (x-y)) hg hj ?_ ?_ ?_⟩
  · exact hd.trans (mul_le_mul_of_nonneg_right
      (div_le_self (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans p.hL) _)) (by norm_num))
      (norm_nonneg _))
  · refine hd.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (div_le_self (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans p.hL) _))
      (by norm_num)).trans (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL))
  exact he.trans (mul_le_mul_of_nonneg_right
    (div_le_self (Real.exp_pos _).le (by norm_num)) (norm_nonneg _))

end Integrated

section PhysicalClock
open StripTimes (q epsilon nextScale)
open FirstScale (growth duration)
open StripWave (terminal amplitude)
open TimeChange (Late clock)
open SourceCutoff (tiny_sq tiny_pos tiny_le)

variable {α C c₀ d T l f U K : ℝ} {m n₆ n₇ : ℕ} {g b bstar v : ℝ → ℝ}

structure Numbers (α C l f S K ω : ℝ) (n₇ : ℕ) : Prop where
  time : 0 < S
  frequency : 0 < f
  scale : 2 ≤ nextScale l
  large : 1 ≤ K
  enough : 2*(nextScale l^200+q l^(2*n₇)) ≤ K
  gap : 4*(q l^(2*n₇))^2 * ω ≤ tiny (nextScale l)
  small : tiny (nextScale l) ≤ 1
  rate : K*tiny (nextScale l) ≤ 1
  gap₁ : 2*K^3*epsilon l ≤ 1
  gap₂ : ω ≤ epsilon l^3
  old : ∀ p : ℝ, 1 ≤ p → q l * p ≤ q l^3 →
    C*p * q l ^ StripTimes.exponent α ≤ K
  near : 4*C/q l ≤ q l ^ (-(1/2):ℝ)

theorem numbers (hc : 0 < c₀) (hα : 3 + StripTimes.exponent α ≤ ((m+1:ℕ):ℝ))
    (hm : max 2 (2*n₇+1) ≤ m) (C : ℝ) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ f > 0,
      Numbers α C l f (duration c₀ f (nextScale l)) (q l ^ (m+1))
        (q l^n₆*amplitude (nextScale l) f (-duration c₀ f (nextScale l))) n₇ := by
  filter_upwards [threshold hc n₆ n₇ m hm,threshold hc n₆ n₇ (m+1) (by omega),
    clock_cutoff (C := C) (m := m+1) hα, StripTimes.tendsto_q.eventually_ge_atTop 2,
    eventually_ge_atTop (0:ℝ), (show Tendsto nextScale atTop atTop from
      tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)).eventually_ge_atTop 2]
    with l hl hr hp hq h0 hL
  intro f hf
  obtain ⟨_,_,hK,_,_,_,_⟩ := hl f hf
  obtain ⟨_,h₁,_,ht,he,hw,hd⟩ := hr f hf
  have hq' : 1 ≤ q l := by linarith
  have hq'' := StripTimes.q_pos l
  have hL' : 0 < nextScale l := by linarith
  have hh : q l * 1 ≤ q l^3 := by
    rw [mul_one]
    exact le_self_pow₀ hq' (by norm_num)
  refine ⟨by unfold duration growth; positivity,hf,hL,h₁,?_,hd,tiny_le l h0,
    ht,he,hw,fun p h₁ h₂ => (hp p h₁ h₂).1,(hp 1 le_rfl hh).2⟩
  rw [pow_succ (q l) m,mul_comm _ (q l)]
  exact mul_le_mul hq hK (by positivity) hq''.le

def parameters {S ω : ℝ}
    (hc : Late d T α C l (q l) S f g b bstar v)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇) : Params :=
  Params.physical (WaveVarying.slab (StripTimes.q_pos l).le h.time.le hc.coefficients).1 hw
    (one_le_two.trans h.scale) h.time

theorem clocks {S ω P : ℝ}
    (hc : Late d T α C l (q l) S f g b bstar v)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (hP : 1 ≤ P) (hH : q l * P ≤ q l^3)
    (hv : ContinuousOn v (Icc d T)) (hs : ContinuousOn bstar (Icc d T))
    (hb : ∀ x ∈ Icc d T, bstar x ∈ Icc 0 (C*P)) :
    Clocks (parameters hc hw h) (epsilon l) K
      (fun t => shear d T v b t - shear d T v bstar t) (shear d T v bstar) ∧
      (nextScale l)^2 * ω ≤ epsilon l := by
  have hL := one_le_two.trans h.scale
  have hK : (nextScale l)^200 + q l^(2*n₇) ≤ K := by
    have hq := StripTimes.q_pos l
    exact (le_mul_of_one_le_left (by positivity) one_le_two).trans h.enough
  have hK' : (nextScale l)^200 ≤ K :=
    (le_add_of_nonneg_right (pow_nonneg (StripTimes.q_pos _).le _)).trans hK
  obtain ⟨hε,hleft,hright⟩ := tail_cutoff hL hK' (show 0 < epsilon l from Real.exp_pos _)
    h.gap₁ h.gap₂
  have ht := hc.coefficients.start
  have ha : clock T v d ≤ -S := by linarith [h.time]
  have hμ : ((nextScale l)^40)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (h.scale.trans (le_self_pow₀ hL (by norm_num)))
  obtain ⟨h₁,h₂⟩ := clock_rates hc hv hs hb h.time h.frequency hw.large hL hw.mono hw.amp
    hw.endpoint hK h.gap (tiny_pos l) h.small (tiny_sq l) h.rate h.gap₁ h.gap₂
    (h.old P hP hH) h.near
  refine ⟨⟨ha,h.time.le,rfl,tiny_sq _,(tiny_pos _).le,h.large,h.enough,hμ,
    mul_le_of_le_one_left hw.omega.le hε,?_,h₁,h₂⟩,hleft⟩
  intro t ht'
  change (nextScale l)^2 * weight S (growth f (nextScale l)) (terminal (nextScale l)) ω t ^ 2 ≤
    weight S (growth f (nextScale l)) (terminal (nextScale l)) ω t
  change t ∈ Icc (-S) 0 at ht'
  rw [weight,ite_eq_right (not_lt.mpr ht'.1)]
  exact (late_tail h.scale h.frequency hw.omega.le hright ht'.2).2

end PhysicalClock

section SameSolution

open TimeChange (Late clock physical)
open StripTimes (q nextScale epsilon)
open FirstScale (growth)
open StripWave (terminal)

variable {p₀ : SlowStrip.Scales} {α C d l S f K ω : ℝ} {n₆ n₇ : ℕ}
  {g b bstar v : ℝ → ℝ}

def inverseClock (p₀ : SlowStrip.Scales) (d : ℝ) (v : ℝ → ℝ) (s : ℝ) :=
  p₀.clamp (physical d p₀.T v s)

theorem physical_frequency
    (hc : Late d p₀.T α C l (q l) S f g b bstar v)
    (hd : 0 ≤ d) (hS : 0 ≤ S) (heq : ∀ t : p₀.I, p₀.scale t = TimeChange.freq f p₀.T g t) :
    ContinuousOn (inverseClock p₀ d v) (TimeChange.span d p₀.T v) ∧
    ∀ t ∈ TimeChange.span d p₀.T v, f ≤ p₀.scale (inverseClock p₀ d v t) := by
  obtain ⟨_,hl⟩ := hc.rescale.lipschitz
  refine ⟨p₀.clamp_cont.comp_continuousOn hl.continuousOn,?_⟩
  intro t ht
  have h₀ : (0:ℝ) ∈ TimeChange.span d p₀.T v :=
    ⟨by linarith [hc.coefficients.start],le_rfl⟩
  have hx := hc.coefficients.monotone.1 ht h₀ ht.2
  rw [hc.coefficients.final] at hx
  have hy := hc.rescale.back ht
  rw [heq,inverseClock,SlowStrip.Scales.clamp,projIcc_of_mem _ (show
    physical d p₀.T v t ∈ p₀.I from ⟨hd.trans hy.1,hy.2⟩)]
  exact hx

variable {m : ℕ} {a K₀ C₀ V M₀ D R Λ U₀ C₅ P H : ℝ}
  {χ : ℝ → ℝ} {U : p₀.I → StripProjection.Class α D C₀ (D/(100*M₀)) R}
  {u : p₀.Fourier (VerticalJet.domain F.ε) m}
  {z : ℝ → J F} {v₀ : J F}
  {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

/-- At one scale, the graphs use the same physical speed, terminal time,
actual shear, frequency, varying profile and frozen coefficients. -/
theorem same_solution
    (hc : Late d p₀.T α C l (q l) S f g b bstar v)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (hP : 1 ≤ P) (hH : q l * P ≤ q l^3)
    (hv : ContinuousOn v (Icc d p₀.T)) (hs : ContinuousOn bstar (Icc d p₀.T))
    (hb : ∀ x ∈ Icc d p₀.T, bstar x ∈ Icc 0 (C*P))
    (hd : 0 ≤ d) (heq : ∀ t : p₀.I, p₀.scale t = TimeChange.freq f p₀.T g t)
    (hm : 1 ≤ m) (hu : SlowResult.Result F a l K₀ v χ bstar U u)
    (hC : 1 ≤ H) (hf : 1 ≤ H*f) (hf' : f ≤ U₀) (hV : 0 ≤ V)
    (hz : ContinuousOn z (Icc (clock p₀.T v d) 0))
    (ha : StripWaveAssembly.SourceReady (clock p₀.T v d) S (q l) (nextScale l)
      f Λ U₀ C₅ V N (epsilon l) (TimeChange.freq f p₀.T g ∘ physical d p₀.T v) z v₀ Z)
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ)) :
    let p := parameters hc hw h
    Clocks p (epsilon l) K
      (fun t => shear d p₀.T v b t - shear d p₀.T v bstar t) (shear d p₀.T v bstar) ∧
    Inputs p (epsilon l) H (pairCost U₀ V) N
      (slowGraph F hm u (inverseClock p₀ d v)) (fundamental F z) (tail F (nextScale l) f Z) := by
  intro p
  obtain ⟨hcl,he⟩ := clocks hc hw h hP hH hv hs hb
  obtain ⟨ht,hf₀⟩ := physical_frequency hc hd h.time.le heq
  have hi := inputs (p := p) hm hu (inverseClock p₀ d v) ht hC hf hf₀ hz ha hZ hn
    hcl.start h.time.le rfl rfl le_rfl he
  have hx : pairCost f V ≤ pairCost U₀ V := by
    unfold pairCost
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hf'
        (by norm_num))) (by norm_num)) (by positivity)
  exact ⟨hcl,hi.slow₀,hi.slow₁,Size.mono hi.pair₀ hx,Size.mono hi.pair₁ hx,hi.tail₀,hi.tail₁⟩

end SameSolution

open LateContraction (Base Difference energy ball)

/-- r₂ has one representative, independent of the two perturbations.
Each pair of perturbations has its own difference representative. -/
def Delivery (p : Params) (e b : ℝ → ℝ) (u z Z : Profile F) : Prop :=
  (∃ B g j,
    Channels p (resid F b u z Z) B g j (joinGoal p.L) (baseGoal p.Q) ∧
    Base p.Q p.L (fun k => 2*g k) g g j) ∧
  (∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ B g j,
    Channels p (diff e b u z Z x y) B g j (earlyGoal p.L*‖x-y‖) (diffGoal p.L*‖x-y‖) ∧
    Difference p.L 1 ‖x-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (x-y)))
      (fun k => 2*g k) g g j)

theorem delivery {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}
    (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hb : Budget F p.L p.Q ε K C D N) : Delivery p e b u z Z := by
  have h₀ : ‖(0 : Space F p)‖ ≤ ball p.Q := by
    rw [norm_zero]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) _).le
  exact ⟨(integrated h i hb 0 0 h₀ h₀).1,fun x y hx hy => (integrated h i hb x y hx hy).2⟩

section Datum

open StripTimes (q nextScale epsilon)
open FirstScale (growth)
open StripWave (terminal)
open MovingFrame (Frame Mat)
open TimeChange (Data Estimates Late speed transverse longitudinal freq clock physical)

variable {p₀ : SlowStrip.Scales} {α c C τ lo hi d l f S K ω : ℝ} {n₆ n₇ m : ℕ}
    {M₀ : ℝ → Mat} {Y : Frame p₀.T M₀} {b : ℝ → ℝ}
    {P a K₀ C₀ V D W₀ R Λ U₀ C₅ H : ℝ}
    {U : p₀.I → StripProjection.Class α D C₀ (D/(100*W₀)) R}
    {u : p₀.Fourier (VerticalJet.domain F.ε) m}
    {z : ℝ → J F} {v₀ : J F}
    {Z : ℕ → ℤ → VerticalJet.Jet (both F) 2}

set_option maxHeartbeats 950000 in
/-- Use (H2), the estimates of Lemma 5.2, the slow solution of Lemma
5.5 and the coefficients from the wave assembly on the same datum.
The only scale budgets here are proved in numbers and budgets. -/
theorem physical_delivery
    (hM : ContinuousOn M₀ p₀.I) (hdata : Data p₀.T P c C τ l (nextScale l) (q l) Y b)
    (hest : Estimates p₀.T P α c C τ l (q l) S lo hi f Y b) (hc : 0 < c)
    (hd : d ∈ Ioo (p₀.T-τ*l^40/P) p₀.T)
    (hclock : Late d p₀.T α C l (q l) S f Y.g b (transverse Y) (speed α (q l*P) p₀.T Y.g))
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K ω n₇)
    (heq : ∀ t : p₀.I, p₀.scale t = freq f p₀.T Y.g t)
    (hm : 1 ≤ m) (hu : SlowResult.Result F a l K₀
      (speed α (q l*P) p₀.T Y.g) (longitudinal Y) (transverse Y) U u)
    (hC : 1 ≤ H) (hf : 1 ≤ H*f) (hf' : f ≤ U₀) (hV : 0 ≤ V)
    (hz : ContinuousOn z (Icc (clock p₀.T (speed α (q l*P) p₀.T Y.g) d) 0))
    (ha : StripWaveAssembly.SourceReady (clock p₀.T (speed α (q l*P) p₀.T Y.g) d)
      S (q l) (nextScale l) f Λ U₀ C₅ V N (epsilon l)
      (freq f p₀.T Y.g ∘ physical d p₀.T (speed α (q l*P) p₀.T Y.g)) z v₀ Z)
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ))
    (hbud : Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U₀ V) N) :
    let v := speed α (q l*P) p₀.T Y.g
    let β := shear d p₀.T v (transverse Y)
    Delivery (parameters hclock hw h) (fun t => shear d p₀.T v b t - β t) β
      (slowGraph F hm u (inverseClock p₀ d v)) (fundamental F z) (tail F (nextScale l) f Z) := by
  intro v β
  obtain ⟨hv,hb,_⟩ := SlowResult.clock hM p₀.time_pos hest (lam₀ := p₀.scale)
    (fun t ht => heq ⟨t,ht⟩)
  have hp := zero_lt_one.trans_le hdata.scale
  have hd' : 0 ≤ d := (sub_nonneg.mpr hdata.window).trans hd.1.le
  have hi : Icc d p₀.T ⊆ p₀.I := Icc_subset_Icc hd' le_rfl
  have hs (t : ℝ) (ht : t ∈ Icc d p₀.T) : transverse Y t ∈ Icc 0 (C*P) := by
    obtain ⟨h₁,h₂⟩ := (hdata.h2.restrict hd.1.le).shear _ ht
    exact ⟨(mul_pos hc hp).le.trans h₁,h₂⟩
  obtain ⟨hr,hg⟩ := same_solution hclock hw h hdata.scale hdata.height
    (hv.mono hi) (hb.mono hi) hs hd' heq hm hu hC hf hf' hV hz ha hZ hn
  exact delivery hr hg hbud

end Datum


section Uniform

open StripTimes (q epsilon nextScale)
open StripWave (amplitude)
open FirstScale (duration)

/-- All numerical hypotheses of physical_delivery hold beyond one cut
independent of the terminal frequency, the slow datum and both inputs
to the contraction. The choice of the polynomial degree follows n₇. -/
theorem uniform (F : Front) (α C U : ℝ) {lo c₀ V : ℝ} (hlo : 0 < lo)
    (hc₀ : 0 < c₀) (hV : 0 ≤ V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ K H : ℝ,
      1 ≤ H ∧ Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U V) N ∧
      ∀ f ∈ Icc lo U, 1 ≤ H*f ∧
        Numbers α C l f (duration c₀ f (nextScale l)) K
          (q l^n₆ * amplitude (nextScale l) f (-duration c₀ f (nextScale l))) n₇ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (3 + StripTimes.exponent α)
  let m := max n (max 2 (2*n₇+1))
  have hα : 3 + StripTimes.exponent α ≤ ((m+1:ℕ):ℝ) :=
    hn.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))
  let H := 1 + lo⁻¹
  have hH : 1 ≤ H := le_add_of_nonneg_right (inv_nonneg.mpr hlo.le)
  have hD : 0 ≤ pairCost U V := by unfold pairCost; positivity
  filter_upwards [numbers hc₀ hα (show max 2 (2*n₇+1) ≤ m from le_max_right _ _) C n₆,
    budgets F (zero_le_one.trans hH) hD hN (m+1)] with l h h'
  refine ⟨q l^(m+1),H,hH,h',fun f hf => ⟨?_,h f (hlo.trans_le hf.1)⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.1 (zero_le_one.trans hH))
  unfold H
  rw [add_mul,inv_mul_cancel₀ hlo.ne']
  exact le_add_of_nonneg_left (by positivity)

end Uniform

end Gsqg.SourceShearWindows
