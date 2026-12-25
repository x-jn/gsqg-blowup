module

public import Gsqg.LateOfRaw

@[expose] public section

/-!
# Cutoff terms for the selected source in Proposition 5.9

Use the same continuous representatives and norm as the complete
contraction space. We only split off a vertical constant for T₂. The
two unit modes in r₁ use the varying graph of Lemma 5.6.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Gsqg.GraphFront

namespace Gsqg.SourceCutoffPrice
open Weighted (Front both)
open SourceCutoff (J Mass Prices)
open StripTimes (q nextScale epsilon)
open StripLinearLow (Raw tiny)
open StripLinearSplit (SourceJets)
open LateSpace (Params Space raw)
open LateContraction (jet jet_mass jet_point jet_nonneg Base Difference Cap)
open Mixed (mixed)
open EvolutionPhysical (Slab)
open WaveVarying (Graph modes)
open StripWave (mu terminal)
open StripLinearHigh (analytic)
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

variable {F : Front} {p : Params} {α d l lo f Λ : ℝ} {lam B Bhat : ℝ → ℝ}

/-- One time-independent density bounds all four slots. The scalar
is recombined only after the slots have been estimated. -/
def Priced (p : Params) (lam : ℝ → ℝ) (N : ℝ → ℝ → J F)
    (z : ℝ → ℝ → ℂ) (d : ℝ) : Prop :=
  ∃ g, Mass g d ∧ ∀ᵐ k ∂mixed, k ≠ 0 →
    Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| (g k) (g k) lam p.ρ (N k) (z k) ∧
    SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (g k) (g k) p.n₇ p.ρ (N k) (z k)

variable (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)

def regular (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :=
  SourceCutoff.remainder ha h1 hd F (lam s*k) (raw x k s)

def scalar (α d : ℝ) (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :=
  SourceCutoff.rank F (lam s*k) (raw x k s) (α := α) (d := d)

def fundamental (lam B Bhat : ℝ → ℝ) (z : ℝ → J F) (k s : ℝ) :=
  SourceCutoff.first ha h1 hd F (lam s*k) (B s) (Bhat s) (modes z s k)

theorem recombine (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :
    regular ha h1 hd lam x k s + GraphDuhamel.constant F (scalar α d lam x k s) =
      SourceCutoff.discrepancy ha h1 hd F (lam s*k) (raw x k s) :=
  (SourceCutoff.split ha h1 hd F _ _).symm

theorem regular_sub (lam : ℝ → ℝ) (x y : Space F p) :
    regular ha h1 hd lam (x-y) =ᵐ[mixed] regular ha h1 hd lam x - regular ha h1 hd lam y := by
  filter_upwards [LateSpace.raw_sub x y] with k hk
  funext s
  simp only [regular,Pi.sub_apply,hk,map_sub]

theorem scalar_sub (α d : ℝ) (lam : ℝ → ℝ) (x y : Space F p) :
    scalar α d lam (x-y) =ᵐ[mixed] scalar α d lam x - scalar α d lam y := by
  have hm (u v : J F) : SourceCutoff.mean F (u-v) =
      SourceCutoff.mean F u - SourceCutoff.mean F v := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← GraphDuhamel.constant_norm (F := F)]
    simp only [map_sub,SourceCutoff.mean_eq,sub_self,norm_zero]
  filter_upwards [LateSpace.raw_sub x y] with k hk
  funext s
  simp only [scalar,SourceCutoff.rank,Pi.sub_apply,hk,hm,mul_sub]

theorem Priced.congr {N N' : ℝ → ℝ → J F} {z z' : ℝ → ℝ → ℂ}
    (h : Priced p lam N z d) (hN : N =ᵐ[mixed] N') (hz : z =ᵐ[mixed] z') :
    Priced p lam N' z' d := by
  obtain ⟨g,hm,hg⟩ := h
  refine ⟨g,hm,?_⟩
  filter_upwards [hN,hz,hg] with k he he' hg
  rwa [← he,← he']

structure Matching (p : Params) (l f : ℝ) : Prop where
  Q : p.Q = q l
  L : p.L = nextScale l
  speed : p.μ = mu (nextScale l)
  growth : p.h = f * mu (nextScale l)
  height : p.r₀ = terminal (nextScale l)
  radius : p.ρ = analytic (q l) p.T f
  positive : 0 < p.T
  prices : Prices l p.μ p.T p.h p.r₀ p.ω p.n₆ p.n₇

theorem matching {a T ω : ℝ} {n₆ n₇ : ℕ}
    (sl : Slab a T (q l) Λ f lam B)
    (pr : Prices l (mu (nextScale l)) T (f*mu (nextScale l)) (terminal (nextScale l))
      ω n₆ n₇)
    (hL : 1 ≤ nextScale l) (hT : 0 < T) :
    Matching (Params.physical sl pr.weights hL hT) l f :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,hT,pr⟩

theorem lower (sl : Slab p.a p.T p.Q Λ f lam B) (hf : lo ≤ f) :
    ∀ s ∈ Icc p.a 0, lo ≤ lam s := by
  intro s hs
  exact hf.trans (sl.final.ge.trans (sl.anti hs ⟨sl.start_neg.le,le_rfl⟩ hs.2))

/-- Substitute the actual element of the Banach space in the
two-window estimate. No bound on the graph difference or separate
measurability hypothesis is needed. -/
theorem direction (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ : ℝ} {lam B : ℝ → ℝ}, Matching p l f → p.n₇ = n →
      Slab p.a p.T p.Q Λ f lam B → lo ≤ f → ∀ x : Space F p,
      Priced p lam (regular ha h1 hd lam x) (scalar α (SourceCutoff.length α M l) lam x)
        (epsilon l * ‖x‖) := by
  filter_upwards [SourceCutoff.T₂ ha h1 F M hlo n] with l h
  obtain ⟨hd,H⟩ := h
  refine ⟨hd,?_⟩
  intro p f Λ lam B hp hn sl hf x
  subst n
  have hl := lower sl hf
  obtain ⟨g,hg,hout⟩ := H hp.prices sl.join.1 (ρ := p.ρ) hl
    (u := raw x) (jet_mass x) (Eventually.of_forall fun k _ =>
      ⟨jet_nonneg x 0 k, jet_nonneg x 1 k,by
        rw [← hp.Q]
        exact fun _ hs => jet_point x 0 k hs, by
        rw [← hp.Q]
        exact fun _ hs => jet_point x 1 k hs⟩)
  refine ⟨g,hg,?_⟩
  filter_upwards [hout] with k hk
  intro hne
  have hu := (LateSpace.raw_continuous x k).continuousOn (s := Icc p.a 0)
  have hpos : ∀ s ∈ Icc p.a 0, 0 < lam s := fun s hs => hlo.trans_le (hl s hs)
  rw [hp.Q,hp.L]
  exact ⟨SourceCutoff.Output.T₂_raw ha h1 hd (hk hne) sl.lip.choose_spec.continuousOn
    hpos hne hu, (hk hne).jets⟩

theorem T₂ (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ : ℝ} {lam B : ℝ → ℝ}, Matching p l f → p.n₇ = n →
      Slab p.a p.T p.Q Λ f lam B → lo ≤ f → ∀ x y : Space F p,
      Priced p lam (regular ha h1 hd lam x - regular ha h1 hd lam y)
        (scalar α (SourceCutoff.length α M l) lam x - scalar α (SourceCutoff.length α M l) lam y)
        (epsilon l * ‖x-y‖) := by
  filter_upwards [direction ha h1 F M hlo n] with l h
  obtain ⟨hd,H⟩ := h
  refine ⟨hd,?_⟩
  intro p f Λ lam B hp hn sl hf x y
  exact (H hp hn sl hf (x-y)).congr
    (regular_sub ha h1 hd lam x y) (scalar_sub α _ lam x y)

/-- Restore the true exterior shear in the varying graph source. -/
theorem r₁ (F : Front) (M U V : ℝ) (hlo : 0 < lo) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ C : ℝ} {lam B Bhat : ℝ → ℝ}, Matching p l f →
      Slab p.a p.T p.Q Λ f lam B →
      (∀ s ∈ Icc p.a 0, |Bhat s - B s| ≤ epsilon l ^ 2) →
      ContinuousOn Bhat (Icc p.a 0) →
      ∀ {x v : J F} {X : ℝ → Weighted.Pair F} {z : ℝ → J F},
      Graph F ha h1 C (q l) (nextScale l) p.T p.a f lam B x v X z →
      C + 1/5 ≤ p.n₆ → lo ≤ f → f ≤ U → ‖v‖ ≤ V →
      Priced p lam (fundamental ha h1 hd lam B Bhat z) 0 (epsilon l) := by
  filter_upwards [SourceCutoff.r₁ ha h1 F M U V hlo] with l h
  obtain ⟨hd,H⟩ := h
  refine ⟨hd,?_⟩
  intro p f Λ C lam B Bhat hp sl hB hc x v X z hu hn hf hU hv
  have pr := hp.prices
  rw [hp.speed,hp.growth,hp.height] at pr
  have sl' := sl
  rw [hp.Q] at sl'
  obtain ⟨g,hg,hout⟩ := H pr sl' hB hu hp.positive hn hf hU hv
  refine ⟨g,hg,Eventually.of_forall fun k hne => ?_⟩
  have hpos : ∀ s ∈ Icc p.a 0, 0 < lam s := fun s hs => hlo.trans_le (lower sl hf s hs)
  rw [hp.Q,hp.L,hp.speed,hp.growth,hp.height,hp.radius]
  exact ⟨SourceCutoff.Output.r₁_raw ha h1 hd (hout k) sl.lip.choose_spec.continuousOn
    hpos sl.lipB.choose_spec.continuousOn hc hne (SourceCutoff.modes_continuous hu.continuous k),
    (hout k).jets⟩

section Reserves

/-- A single reserve works for the two full time windows, leaving room
for addition of the other terms of the nonlinear source. -/
structure Reserve (p : Params) (l : ℝ) : Prop where
  energy : epsilon l ≤ (p.L^70)⁻¹/16
  early : epsilon l ≤ tiny p.L/16
  late : epsilon l ≤ p.Q^(-(1/6):ℝ)/32
  initial : epsilon l ≤ epsilon l^(2/3:ℝ)/16

theorem reserve :
    ∀ᶠ l : ℝ in atTop, ∀ (p : Params), p.Q = q l → p.L = nextScale l → Reserve p l := by
  filter_upwards [StripTimes.strip_comparisons zero_lt_one zero_lt_one 2 1,
    StripTimes.power_absorbed 16 (5/4*70) zero_lt_one,
    StripTimes.tendsto_q.eventually_ge_atTop 32, eventually_gt_atTop (0:ℝ),
    SourceCutoff.epsilon_tends.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < (1/16:ℝ)^3))] with l hs hb hq hl he
  intro p hQ hL
  have hp := StripTimes.q_pos l
  have hq' : 1 ≤ q l := by linarith
  have hε : 0 < epsilon l := Real.exp_pos _
  have he' : epsilon l ≤ epsilon l^(2/3:ℝ)/16 := by
    have hh : epsilon l^(1/3:ℝ) ≤ 1/16 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num : (0:ℝ) ≤ 1/16)
      rw [← Real.rpow_mul_natCast hε.le]
      norm_num at he ⊢
      exact he.le
    rw [div_eq_mul_one_div]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [← Real.rpow_add hε]
    norm_num
  have hδ : epsilon l ≤ tiny (nextScale l)/16 := by
    refine he'.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    rw [StripLinearLow.tiny_eq_sqrt,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε
      (he.le.trans (by norm_num)) (by norm_num)
  have hsq : epsilon l ≤ (q l^2)⁻¹ := by
    have hh := hs.2.2.1
    rw [Real.rpow_neg hp.le, Real.rpow_two] at hh
    exact hh
  have hsmall : epsilon l ≤ (q l)⁻¹/32 := by
    apply hsq.trans
    rw [div_eq_mul_inv,← mul_inv,sq]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hq hp.le)
  refine ⟨?_,hL.symm ▸ hδ,?_,he'⟩
  · have hpos : 0 < nextScale l := Real.rpow_pos_of_pos hl _
    have hu : 16*nextScale l^70 ≤ q l := by
      rw [nextScale,← Real.rpow_mul_natCast hl.le]
      norm_num at hb ⊢
      exact hb
    rw [hL,div_eq_mul_inv,← mul_inv,mul_comm]
    exact hsq.trans (inv_anti₀ (by positivity) (hu.trans (le_self_pow₀ hq' (by norm_num))))
  · rw [hQ,Real.rpow_neg hp.le]
    exact hsmall.trans (div_le_div_of_nonneg_right (inv_anti₀ (by positivity)
      (Real.rpow_le_self_of_one_le hq' (by norm_num))) (by norm_num))

theorem raise {g : ℝ → ℝ} {c : ℝ} (h : Mass g d) (hd : d ≤ c) : Mass g c :=
  ⟨h.pos,h.zero,h.summable,h.price.trans hd⟩

theorem Priced.raise {N : ℝ → ℝ → J F} {z : ℝ → ℝ → ℂ} {c : ℝ}
    (h : Priced p lam N z d) (hd : d ≤ c) : Priced p lam N z c := by
  obtain ⟨g,hg,hz⟩ := h
  exact ⟨g,SourceCutoffPrice.raise hg hd,hz⟩

theorem Reserve.base (r : Reserve p l) {g : ℝ → ℝ} (h : Mass g (epsilon l)) :
    Base p.Q p.L g g g g := by
  have he := Cap.of_mass h
  have hc := (he.add he).add he
  have hp : 0 < epsilon l := Real.exp_pos _
  exact ⟨⟨by linarith [r.late],hc.meas,
    hc.bound.trans (ENNReal.ofReal_le_ofReal (by linarith [r.late]))⟩,
    Cap.of_mass (raise h (by linarith [r.early]))⟩

theorem Reserve.difference (r : Reserve p l) {g : ℝ → ℝ} (x : Space F p)
    (h : Mass g (epsilon l * ‖x‖)) :
    Difference p.L 1 ‖x‖ (LateContraction.energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw x))
      g g g g := by
  have he : 0 < epsilon l := Real.exp_pos _
  have hL : (p.L^70)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  have hc := Cap.of_mass h
  have hj := hc.add hc
  refine ⟨⟨g,Cap.of_mass (raise h (mul_le_mul_of_nonneg_right
      (show epsilon l ≤ (p.L^70)⁻¹ by linarith [r.energy]) (norm_nonneg x))),?_⟩,
    ⟨by positivity,hj.meas,hj.bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    Cap.of_mass (raise h (mul_le_mul_of_nonneg_right
      (show epsilon l ≤ tiny p.L by linarith [r.early]) (norm_nonneg x)))⟩
  · exact Eventually.of_forall fun k => ⟨h.pos k,
      le_add_of_nonneg_left (mul_nonneg zero_le_one
        (add_nonneg (LateContraction.energy_nonneg x _) (LateContraction.energy_nonneg x _)))⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [r.energy]) (norm_nonneg x)

end Reserves

section Physical
open TimeChange (physical speed freq transverse)
open MovingFrame (Frame Mat)

/-- Derive all coefficient hypotheses needed in the two estimates
from the same moving frame and inverse clock. -/
theorem coefficients {a T S C P : ℝ} {A : ℝ → Mat}
    {Y : Frame T A} {b : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (h : TimeChange.Late a T α C l (q l) S f Y.g b (transverse Y)
      (speed α (q l*P) T Y.g)) :
    let ν := speed α (q l*P) T Y.g
    let t := physical a T ν
    let s₀ := TimeChange.clock T ν a
    let lam := freq f T Y.g ∘ t
    let B := (fun r => b r / ν r) ∘ t
    let Bhat := (fun r => transverse Y r / ν r) ∘ t
    Slab s₀ S (q l) (2*StripTimes.exponent α + 3) f lam B ∧
    (∀ s ∈ Icc s₀ 0, |Bhat s-B s| ≤ epsilon l^2) ∧
    ContinuousOn Bhat (Icc s₀ 0) := by
  intro ν t s₀ lam B Bhat
  refine ⟨(WaveVarying.slab (StripTimes.q_pos l).le hS h.coefficients).1,
    (SourceCutoff.physical_data h le_rfl).2,?_⟩
  have sub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha le_rfl
  have hg := Y.positive T ⟨ha.trans h.rescale.start,le_rfl⟩
  have hv : ContinuousOn ν (Icc a T) := fun r hr =>
    (TimeChange.speed_derivative (χ := TimeChange.longitudinal Y) α (q l*P)
      hg (Y.positive r (sub hr)) (Y.dg r (sub hr))).continuousWithinAt.mono sub
  have he : ContinuousOn Y.e (Icc 0 T) := fun r hr => (Y.de r hr).continuousWithinAt
  have hj := MovingFrame.J.continuous.comp_continuousOn he
  have ht {u v : ℝ → Point} (hu : ContinuousOn u (Icc 0 T)) (hw : ContinuousOn v (Icc 0 T)) :
      ContinuousOn (fun r => MovingFrame.dot (u r) (A r (v r))) (Icc 0 T) :=
    (hu.fst.mul (hA.clm_apply hw).fst).add (hu.snd.mul (hA.clm_apply hw).snd)
  exact SourceCutoff.physical_hat_continuous h.rescale hv (((ht he hj).add (ht hj he)).mono sub)

end Physical

end Gsqg.SourceCutoffPrice
