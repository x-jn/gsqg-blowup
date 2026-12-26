module

public import Gsqg.Plane.Torus.LineInterface
public import Gsqg.Plane.Torus.Profiles
public import Gsqg.Plane.Torus.Chart
public import Gsqg.Plane.Torus.Holder
public import Gsqg.Plane.Torus.Background
public import Gsqg.Plane.Torus.Sobolev

/-!
# Physical trials at the chosen speed and scale
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

open Insertion

variable {X : Type} [TopologicalSpace X]
  {α β R δ s ε r κ N S B τ T : ℝ} {A : X → Data} {e : Bool} {f : Field}

structure Candidate (e : Bool) (F : Finset Mode) (s β ε r : ℝ) (b : Field) : Prop where
  smooth : SmoothPeriodic b
  symmetry : Symmetry e b
  support : ∀ x ∈ cell, r ≤ ‖x‖ → b x = 0
  lines : LineGap F b
  amplitude : ∀ x, ‖b x‖ < ε
  oscillation : Oscillation β ε b
  summable : Summable (Replica.energy s b)
  small : (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2

structure Trials (α R κ : ℝ) (e : Bool) (F : Finset Mode) (s β ε r N δ : ℝ)
    (f : Field) (A : X → Data) where
  b : X → Field
  P : X → E → ℝ
  G : X → E → ℝ
  J : X → E → ℝ
  m : ℝ
  l : ℝ
  data : ∀ x, Candidate e F s β ε r (b x)
  joint : Continuous fun z : X × Point => b z.1 z.2
  jp : Continuous fun z : X × E => P z.1 z.2
  jg : Continuous fun z : X × E => G z.1 z.2
  jj : Continuous fun z : X × E => J z.1 z.2
  initial : ∀ x, Initial α δ R κ (A x) (P x) (G x) (J x) m l κ κ
  equation : ∀ x, ∃ c : ℝ, ∀ y : E, (f + b x) (δ • L.symm y) / (N * δ^α) =
    P x y + G x y + J x y + c

def trialField (α N δ : ℝ) (q : Data) : Field := (N * δ^α) • lift δ q

def innerLift (δ : ℝ) (q : Data) (y : E) : ℝ := lift δ q (δ • L.symm y)

theorem trial_eq {d u : Data} (hr : 0 < R) (hN : 0 < N) (hd : 0 < δ)
    {g : E → ℝ} (h0 : ∀ y, f (δ • L.symm y) / (N * δ^α) =
      innerLift δ (flatten α N (cutoff hr) d δ) y + g y + f 0 / (N * δ^α))
    (q : Data) (y : E) :
    (f + trialField α N δ q) (δ • L.symm y) / (N * δ^α) =
      innerLift δ u y + g y + innerLift δ (q - raw α N hr d δ u) y + f 0 / (N * δ^α) := by
  have hA : N * δ^α ≠ 0 := by positivity
  rw [Pi.add_apply, add_div, h0, trialField, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_left₀ _ hA]
  simp only [innerLift, lift_apply, raw, sub_apply]
  abel

theorem joint_inner {Q : X → Data} (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ x, ∀ y : E, S < ‖y‖ → Q x y = 0) (hc : Continuous Q) :
    Continuous fun p : X × E => innerLift δ (Q p.1) p.2 :=
  (lift_joint hS hd hb hq hc).comp
    (continuous_fst.prodMk ((L.symm.continuous.comp continuous_snd).const_smul δ))

theorem make_initial {d u q : Data} {F : Finset Mode} {g : E → ℝ} {m l : ℝ}
    (hr : 0 < R) (hS : 10*R ≤ S) (hd : 0 < δ) (hb : δ*S < 1) (hk : 0 < κ)
    (hu : ∀ y, ‖u y‖ ≤ 2) (hs : ∀ y, u y ≠ 0 → ‖y‖ ≤ R/8)
    (hq : Profile e F R S κ B d q)
    (hg : Component δ R m l g) (hl : m^(1-α)*l^α ≤ κ) :
    Initial α δ R κ u (innerLift δ u) g (innerLift δ (q-d)) m l κ κ := by
  have hs' : ∀ y : E, S < ‖y‖ → u y = 0 := by
    intro y hy
    by_contra hn
    linarith only [hs y hn,hS,hr,hy]
  have hS' : 0 < S := lt_of_lt_of_le (by positivity) hS
  refine ⟨hu,hs,?_,?_,?_,?_,hg,
    lift_component hr hS hd hb hq.correction_support hk hq.correction_zero hq.correction_jets,
    hl,?_⟩
  · intro y hy
    exact lift_inner_ball hS' hd hb hs' y ((mul_le_mul_of_nonneg_left
      (by linarith only [hy,hS,hr] : ‖y‖ ≤ S) hd.le).trans hb.le)
  · exact (lift_smooth hS' hd hb hs').1.continuous.comp (L.symm.continuous.const_smul δ)
  · intro y
    obtain ⟨i,hi⟩ := lift_inner_repr hd u y
    rw [innerLift,hi]
    exact hu _
  · intro y hy
    obtain ⟨i,hi⟩ := lift_inner_repr hd u y
    rw [innerLift,hi] at hy
    refine ⟨i,?_⟩
    have h := (norm_L_symm _).trans (hs _ hy)
    rwa [map_sub, L.symm_apply_apply] at h
  · rw [← Real.rpow_add hk,sub_add_cancel,Real.rpow_one]

theorem candidate_small {F : Finset Mode}
    (ha : 0 < α) (hu : α < 1) (hs : s < 1 + α) (hβ : 0 < β) (hl : β < α) (hN : 0 < N)
    (hS : 0 < S) (hB : 0 < B) (he : 0 < ε) (hr : 0 < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {d q : Data}, Profile e F R S κ B d q →
      Candidate e F s β ε r (trialField α N δ q) := by
  have hlim : Tendsto (fun δ : ℝ => N * δ^α * B) (𝓝 0) (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto
    simpa only [Real.zero_rpow ha.ne', mul_zero, zero_mul] using (hpow.const_mul N).mul_const B
  filter_upwards [sobolev_small ha hu hs hN hS hB he, self_mem_nhdsWithin,
    oscillation_small hu hβ hl hN hS hB he,
    (hlim.eventually_lt_const he).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (div_pos one_pos hS)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (div_pos hr hS)).filter_mono nhdsWithin_le_nhds]
    with δ hsum hδ ho hA h₁ h₂
  have hd : 0 < δ := hδ
  have hb : δ * S < 1 := (lt_div_iff₀ hS).mp h₁
  intro d q hq
  have ht := lift_smooth hS hd hb hq.support
  have hreg : SmoothPeriodic (trialField α N δ q) :=
    ⟨ht.1.const_smul (N*δ^α), fun x k => congrArg ((N*δ^α) • ·) (ht.2 x k)⟩
  have heq (x : Point) (hx : x ∈ cell) :
      trialField α N δ q x = N * δ^α * q (δ⁻¹ • L x) := by
    rw [trialField, Pi.smul_apply, smul_eq_mul, lift_cell hS hd hb hq.support x hx]
  obtain ⟨hsum',hb'⟩ := hsum q _ hq.support hq.jets hreg heq

  refine ⟨hreg,?_,?_,?_,?_,ho hd hb q hq.support hq.jets,hsum',hb'⟩
  · intro h x
    exact congrArg ((N*δ^α) • ·) (lift_even hS hd hb hq.support (hq.parity h) x)
  · intro x hx hy
    rw [trialField, Pi.smul_apply,
      lift_support_cell hS hd hb hq.support ((lt_div_iff₀ hS).mp h₂) x hx hy, smul_zero]
  · intro k hk j t hj
    have hz : Plane.fourier q (δ • L ((j.1 : ℝ), (j.2 : ℝ))) = 0 := by
      rw [hj,map_smul,smul_smul]
      exact hq.lines k hk (δ*t)
    rw [trialField, Rescale.fourier_smul, lift_fourier hS hd hb hq.support j hz, mul_zero]
  · intro x
    rw [trialField,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ N*δ^α),
      lift_apply]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((SchwartzMap.norm_le_seminorm ℝ q
      _).trans (hq.jets 0 (by decide))) (by positivity)) hA

/-- The choice of speed precedes the choice of scale. All estimates and
the exact initial identity hold simultaneously in the trial parameter. -/
theorem trials [CompactSpace X] (ha : 0 < α) (hu : α < 1)
    (hR : 0 < R) (hk : 0 < κ)
    (hf : SmoothPeriodic f) (hp : Symmetry e f) (hs : s < 1 + α)
    (hβ : 0 < β) (hl : β < α) (he : 0 < ε) (hr : 0 < r) (F : Finset Mode)
    (hc : Continuous A) (hpar : ∀ x, Parity e (A x))
    (hamp : ∀ x y, ‖A x y‖ ≤ 2) (hsupp : ∀ x y, A x y ≠ 0 → ‖y‖ ≤ R/8) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Nonempty (Trials α R κ e F s β ε r N δ f A) := by
  obtain ⟨d,hd,hbg⟩ := background ha hu hR hk hf hp
  filter_upwards [hbg, eventually_ge_atTop (1 : ℝ)] with N hbgN hN
  have hn := one_pos.trans_le hN
  obtain ⟨S,B,hS,hB,hprof⟩ := profiles hu hN hR hk hd hc hpar hsupp F
  have hpS : 0 < S := lt_of_lt_of_le (by positivity) hS

  filter_upwards [hbgN,hprof,self_mem_nhdsWithin,
    (eventually_lt_nhds (div_pos one_pos hpS)).filter_mono nhdsWithin_le_nhds,
    candidate_small (F := F) (e := e) (κ := κ) (R := R) ha hu hs hβ hl hn hpS hB he hr]
    with δ hg hQ hδ hδS hq
  obtain ⟨g,m,l,hg,hm,h₀⟩ := hg
  obtain ⟨Q,hQ,hpr⟩ := hQ
  have hd' : 0 < δ := hδ
  have hb : δ*S < 1 := (lt_div_iff₀ hpS).mp hδS
  let U := fun x => raw α N hR d δ (A x)
  have hU : Continuous U := hc.sub continuous_const
  have hsA : ∀ x y, S < ‖y‖ → A x y = 0 := by
    intro x y hy
    by_contra hn'
    linarith only [hsupp x y hn',hS,hR,hy]
  have cg : Continuous g :=
    (show LipschitzWith ⟨l,hg.lpos.le⟩ g from lipschitzWith_iff_norm_sub_le.mpr hg.lip).continuous
  refine ⟨⟨fun x => trialField α N δ (Q x),
    fun x => innerLift δ (A x), fun _ => g, fun x => innerLift δ (Q x - U x),
    m,l,fun x => hq (hpr x),?_,joint_inner hpS hd' hb hsA hc, cg.comp continuous_snd,
    joint_inner (Q := fun x => Q x - U x) hpS hd' hb
      (fun x => (hpr x).correction_support) (hQ.sub hU),
    fun x => make_initial hR hS hd' hb hk (hamp x) (hsupp x) (hpr x) hg hm,
    fun x => ⟨f 0 / (N * δ^α),trial_eq hR hn hd' h₀ (Q x)⟩⟩⟩
  exact (lift_joint hpS hd' hb (fun x => (hpr x).support) hQ).const_smul (N*δ^α)

end Gsqg.Plane.Torus
