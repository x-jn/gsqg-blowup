module

public import Gsqg.SlowExternal
public import Gsqg.SlowFamily

@[expose] public section

/-!
# Continuity of the projected exterior terms in §5.11, Step 2

The dilation and the analytic weight vary with the input. For each jet order
the weighted coefficients nevertheless have a common compact frequency
support. Joint continuity followed by integration of the path norm gives
continuity in Bochner L¹, with the time supremum inside the integral.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology
namespace Gsqg.SlowExteriorLimit
set_option maxHeartbeats 850000
open SlowFixedContinuous (retime)
open SlowStrip.Scales SlowExternal SlowExternal.PolynomialData
open ExteriorSmooth VerticalJet

variable {X : Type*} [TopologicalSpace X]

/-- Continuous representatives with common compact support give continuous
L¹ classes. The parameter space need not be locally compact. -/
theorem continuous_classes {E : Type*} [NormedAddCommGroup E]
    {f : X → ℝ → E} {g : X → ℝ →₁[volume] E} {K : Set ℝ}
    (hk : IsCompact K) (hc : Continuous (Function.uncurry f))
    (hs : ∀ x k, k ∉ K → f x k = 0) (he : ∀ x, g x =ᵐ[volume] f x) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun y => ‖g y - g x‖ := by
    let d := fun y k => ‖f y k - f x k‖
    have hh : Continuous (Function.uncurry d) :=
      (hc.sub (hc.comp (show Continuous fun u : X × ℝ => (x,u.2) by fun_prop))).norm
    have ht : Continuous (fun y => ∫ k, d y k) := by
      rw [← continuousOn_univ]
      apply continuousOn_integral_of_compact_support hk hh.continuousOn
      intro y k _ hne
      simp [d,hs y k hne,hs x k hne]
    refine ht.congr fun y => ?_
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g y) (g x),he x,he y] with k hk' hx hy
    simp only [d,hk',Pi.sub_apply,hx,hy]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using h.tendsto x

variable {T lo c ε C B d R Ξ : ℝ} {n m N : ℕ} {χ : ℝ → ℝ}
    {Z : X → {p : SlowStrip.Scales // p.T = T}}

private theorem cutoff {k a : ℝ} (hl : 0 < lo) (ha : lo ≤ a)
    (hk : k ∉ Icc (-(2*Ξ/lo)) (2*Ξ/lo)) : 2*Ξ ≤ |a*k| := by
  have ht : 2*Ξ/lo ≤ |k| :=
    le_of_not_ge (fun h => hk (abs_le.mp h))
  rw [abs_mul,abs_of_pos (hl.trans_le ha)]
  exact ((div_le_iff₀' hl).mp ht).trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

/-- Each individual path admits a majorant without requiring continuity
of the choice of a majorant. -/
theorem majorant {p : SlowStrip.Scales} {F : p.I → Jets}
    (hl : 0 < lo) (ha : ∀ t : p.I, lo ≤ p.scale t)
    (hχ : Cut Ξ χ) (hF : Family C B d R N F) :
    ∃ ψ : ℝ → ℝ, Integrable ψ ∧ Majorizes p N χ F ψ := by
  let v := fun k : ℝ => fun u : (p.I × ExteriorPotential.Disc) =>
    p.scale u.1 * size N χ (F u.1) u.2 (p.scale u.1 * k)
  have hv : Continuous (Function.uncurry v) := by
    have hs : Continuous fun u : ℝ × (p.I × ExteriorPotential.Disc) => p.scale u.2.1 := by fun_prop
    have hm : Continuous fun u : ℝ × (p.I × ExteriorPotential.Disc) => (u.2.1, u.2.2, p.scale u.2.1 * u.1) :=
      continuous_snd.fst.prodMk (continuous_snd.snd.prodMk (hs.mul continuous_fst))
    obtain ⟨h₁,h₂⟩ := hF.joint hχ
      (show Continuous (fun z : ExteriorPotential.Disc => z.val) from continuous_subtypeVal)
    exact hs.mul (((h₁.comp hm).norm).add (h₂.comp hm).norm)
  let w := ContinuousMap.curry (⟨Function.uncurry v, hv⟩ : C(ℝ × (p.I × ExteriorPotential.Disc), ℝ))
  refine ⟨fun k => ‖w k‖,w.continuous.norm.integrable_of_hasCompactSupport ?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2*Ξ/lo)) (b := 2*Ξ/lo))
    intro k hk
    by_contra hne
    have hz : w k = 0 := by
      apply ContinuousMap.ext
      intro u
      obtain ⟨h₁,h₂⟩ := outside hχ (cutoff hl (ha u.1) hne) N (F u.1) u.2
      change v k u = 0
      simp [v,size,h₁,h₂]
    exact hk (by simp [hz])
  · intro t k z hz
    let u : (p.I × ExteriorPotential.Disc) := (t,⟨z,mem_closedBall_zero_iff.mpr hz⟩)
    exact (Real.le_norm_self (w k u)).trans ((w k).norm_coe_le_norm u)

abbrev FamilySpace (T ε : ℝ) (m : ℕ) :=
  ℝ →₁[volume] C(Icc (0:ℝ) T, Jet (domain ε) m)

section Polynomial
variable {b : X → ℝ → ℝ}
    (P : ∀ x, PolynomialData (retime (Z x)) n (b x))

/-- Simultaneous variation of the parameters, time and Fourier frequency.
The range of indices includes the constant polynomial case. -/
theorem path_joint
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (hp : ∀ i < n, Continuous (fun u : (X × Icc (0:ℝ) T) × ℝ =>
      (P u.1.1).coeff u.1.2 i u.2))
    (E : Set ℝ) [CompactSpace E] (m q : ℕ) :
    Continuous (Y := C(Icc (0:ℝ) T,Jet E m)) (fun u : X × ℝ => ((P u.1).path E m q u.2 : C(Icc (0:ℝ) T,Jet E m))) := by
  let g : X × ℝ → C(Icc (0:ℝ) T, Jet E m) := fun u => (P u.1).path E m q u.2
  refine ContinuousMap.continuous_of_continuous_uncurry g ?_
  have hv : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (u.1.1,u.2) := continuous_fst.fst.prodMk continuous_snd
  have hscl' : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (retime (Z u.1.1)).scale u.2 := hscl.comp hv
  have hb' : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (retime (Z u.1.1)).bar u.2 := hb.comp hv
  have hw : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (retime (Z u.1.1)).weight u.1.2 u.2 := by
    simp only [weight,exponent,radius,hc,show ∀ x, (retime (Z x)).T = T from fun _ => rfl]
    fun_prop
  have hj : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (P u.1.1).sheet E m q u.2 u.1.2 := by
    refine continuous_pi fun i => ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [sheet,ContinuousMap.coe_mk,poly,series_shift,series]
    apply continuous_finsetSum
    intro j h
    have hi : j + (q+i.val) < n := by have := Finset.mem_range.mp h; omega
    have hi' := (hp _ hi).comp ((hv.prodMk (hscl'.mul continuous_fst.snd)).comp
      (show Continuous (fun u : ((X × ℝ) × Icc (0:ℝ) T) × E => u.1) from continuous_fst))
    exact ((continuous_snd.subtypeVal.ofReal.pow j).div_const _).mul hi'
  have hJ := (PiLp.continuous_toLp 1 (fun _ : Fin (m+1) => C(E,ℂ))).comp hj
  have hx : Continuous fun u : ((X × ℝ) × Icc (0:ℝ) T) => (P u.1.1).jet E m q u.2 u.1.2 :=
    hJ.subtype_mk (fun u => ((P u.1.1).jet E m q u.2 u.1.2).property)
  exact (hw.mul hscl').smul hx

theorem lift_continuous
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (hp : ∀ i < n, Continuous (fun u : (X × Icc (0:ℝ) T) × ℝ =>
      (P u.1.1).coeff u.1.2 i u.2))
    (ho : ∀ x t i, i < n → ∀ ξ, 2*Ξ ≤ |ξ| → (P x).coeff t i ξ = 0)
    (hl : 0 < lo) (ha : ∀ x (t : Icc (0:ℝ) T), lo ≤ (retime (Z x)).scale t)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hi : ∀ x, Integrable (b x)) (m q : ℕ) :
    Continuous (Y := FamilySpace T ε m) (fun x => ((P x).lift (domain ε) m q (vertical_domain he') (hi x) : FamilySpace T ε m)) := by
  refine continuous_classes (X := X) (E := C(Icc (0:ℝ) T, Jet (domain ε) m))
    (isCompact_Icc (a := -(2*Ξ/lo)) (b := 2*Ξ/lo))
    (f := fun x => ((P x).path (domain ε) m q : ℝ → C(Icc (0:ℝ) T, Jet (domain ε) m)))
    (path_joint P hscl hb hc hp (domain ε) m q) ?_ ?_
  · intro x k hk
    apply ContinuousMap.ext
    intro t
    have hz : (P x).jet (domain ε) m q t k = 0 := by
      obtain ⟨h₁,h₂⟩ := domain_geometry he he'
      apply coord_zero_injective _ _ h₁ h₂
      rw [map_zero]
      apply ContinuousMap.ext
      intro y
      change iteratedDeriv (q + 0) ((P x).poly t k) (y:ℂ) = 0
      rw [poly,series_shift,series]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ho x t _ (by omega) _ (cutoff hl (ha x t) hk),mul_zero]
    simp [path,hz]
    rfl
  · intro x
    exact ((P x).path_int (domain ε) m q (vertical_domain he') (hi x)).coeFn_toL1

end Polynomial

private theorem unique {p : SlowStrip.Scales}
    {f g : p.Fourier (domain ε) m}
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : ∀ (t : p.I) x y, coord (domain ε) m 0 (SlowSynthesis.synthesis 0 f t x) y =
      coord (domain ε) m 0 (SlowSynthesis.synthesis 0 g t x) y) : f = g := by
  obtain ⟨h₁,h₂⟩ := domain_geometry he he'
  apply SlowSynthesis.synthesis_injective
  intro t x
  apply coord_zero_injective _ _ h₁ h₂
  exact ContinuousMap.ext (h t x)

variable [FirstCountableTopology X]
    {F : X → Icc (0:ℝ) T → Jets} {K : ℝ}

omit [FirstCountableTopology X] in
private theorem slice (hF : Family C B d R N (Function.uncurry F)) (x : X) :
    Family C B d R N (F x) :=
  ⟨fun t => hF.data (x,t), fun j hj y =>
    (hF.cont j hj y).comp (continuous_const.prodMk continuous_id)⟩

section Identify
variable {p : SlowStrip.Scales} {G : p.I → Jets} {ψ : ℝ → ℝ}

theorem vertical_lift (he : 0 < ε) (he' : ε ≤ 1/10)
    (hG : Family C B d R N G) (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1)
    (hψ : Majorizes p N χ G ψ) (hi : Integrable ψ)
    (Y : Coefficients p (domain ε) m N χ G K) (q : ℕ) :
    (vertical hG hχ hΞ hψ).lift (domain ε) m q (vertical_domain he')
      (hi.const_mul (cap p Ξ)) = Y.P q := by
  apply unique he he'
  intro t x y
  rw [lift_value,Y.Y_eq,sharp,series_shift,Nat.add_sub_add_right]
  simp only [vertical,low,Nat.add_assoc]

theorem horizontal_lift (he : 0 < ε) (he' : ε ≤ 1/10)
    (hG : Family C B d R N G) (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1)
    (hψ : Majorizes p N χ G ψ) (hi : Integrable ψ)
    (Y : Coefficients p (domain ε) m N χ G K) :
    (SlowExternal.horizontal hG hχ hΞ hψ).lift (domain ε) m 0 (vertical_domain he')
      (hi.const_mul (cap p Ξ)) = Y.g := by
  apply unique he he'
  intro t x y
  rw [lift_value,Y.X_eq,sharp_dx (hG.data t) hχ]
  simp only [Nat.sub_zero,Nat.add_zero,SlowExternal.horizontal]
  unfold series
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [(low_deriv hχ ((hG.data t).slice i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) _).deriv]
  rfl

end Identify

/-- Step 2 for every coefficient family representing this projected
polynomial. The constants used to realize the coefficients may be chosen
independently of the compact-support argument. -/
theorem continuous (Z : X → {p : SlowStrip.Scales // p.T = T})
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (hl : 0 < lo) (ha : ∀ x (t : Icc (0:ℝ) T), lo ≤ (retime (Z x)).scale t)
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hχ : Cut Ξ χ) (hΞ : 2*Ξ ≤ 1) (hF : Family C B d R N (Function.uncurry F))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain ε) m N χ (F x) K) :
    (∀ q, Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).P q : FamilySpace T ε m))) ∧
      Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).g : FamilySpace T ε m)) := by
  choose ψ hψ hm using fun x => majorant (p := retime (Z x)) hl (ha x) hχ (slice hF x)
  let b := fun x k => cap (retime (Z x)) Ξ * ψ x k
  have hi : ∀ x, Integrable (b x) := fun x => (hψ x).const_mul _
  constructor
  · intro q
    let P := fun x => vertical (slice hF x) hχ hΞ (hm x)
    have hp : ∀ i < N, Continuous (fun u : (X × Icc (0:ℝ) T) × ℝ =>
        (P u.1.1).coeff u.1.2 i u.2) := fun i h =>
      (hχ.continuous.comp continuous_snd).ofReal.mul (hF.joint_hat (show i+1 ≤ N by omega))
    have ho : ∀ x t i, i < N → ∀ ξ, 2*Ξ ≤ |ξ| → (P x).coeff t i ξ = 0 := by
      intro x t i _ ξ h
      simp [P,vertical,cutHat,hχ.outside ξ h]
    exact (lift_continuous (Z := Z) (b := b) P hscl hb hc hp ho hl ha he he' hi m q).congr
      (fun x => vertical_lift he he' (slice hF x) hχ hΞ (hm x) (hψ x) (Y x) q)
  · let P := fun x => SlowExternal.horizontal (slice hF x) hχ hΞ (hm x)
    have hp : ∀ i < N+1, Continuous (fun u : (X × Icc (0:ℝ) T) × ℝ =>
        (P u.1.1).coeff u.1.2 i u.2) := by
      intro i h
      have heq : ∀ x t ξ, hat (deriv (F x t i)) ξ = Complex.I * ξ * hat (F x t i) ξ :=
        fun x t => ((slice hF x).data t |>.slice i (by omega)).hat_deriv
      simp only [P,SlowExternal.horizontal,cutHat,heq]
      exact (hχ.continuous.comp continuous_snd).ofReal.mul
        ((continuous_const.mul continuous_snd.ofReal).mul (hF.joint_hat (show i ≤ N by omega)))
    have ho : ∀ x t i, i < N+1 → ∀ ξ, 2*Ξ ≤ |ξ| → (P x).coeff t i ξ = 0 := by
      intro x t i _ ξ h
      simp [P,SlowExternal.horizontal,cutHat,hχ.outside ξ h]
    exact (lift_continuous (Z := Z) (b := b) P hscl hb hc hp ho hl ha he he' hi m 0).congr
      (fun x => horizontal_lift he he' (slice hF x) hχ hΞ (hm x) (hψ x) (Y x))

open ExteriorPotential

/-- The projected physical exterior field, including its separate
horizontal driving term, at fixed strip scales. -/
theorem physical {α M D : ℝ}
    (Z : X → {p : SlowStrip.Scales // p.T = T})
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (hl : 0 < lo) (ha : ∀ x (t : Icc (0:ℝ) T), lo ≤ (retime (Z x)).scale t)
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hR : 2 ≤ R) (hM : 1 ≤ M) (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : X → Icc (0:ℝ) T → StripProjection.Class α D C (D/(100*M)) R}
    (hV : Continuous (Function.uncurry V))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain ε) m (order M)
      (window (bandwidth (constant C) M D)) (fun t => evalJets (potential (V x t))) K) :
    (∀ q, Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).P q : FamilySpace T ε m))) ∧
      Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).g : FamilySpace T ε m)) := by
  have hF := family hV hR (by positivity) hdR hD hC (order_bounds hM).1
  have hχ := window_cut (scales_of_choice hM (zero_lt_one.trans_le (const_ge hC)) hD hΞ).pos
  exact continuous (F := fun x t => evalJets (potential (V x t)))
    Z hscl hb hc hl ha he he' hχ hΞ hF Y

/-- The terminal value of the running minimum is locally bounded away
from zero. A global lower bound over the entire input space is unnecessary. -/
theorem physical_local {α M D : ℝ}
    (Z : X → {p : SlowStrip.Scales // p.T = T})
    (hscl : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).scale u.2))
    (hb : Continuous (fun u : X × Icc (0:ℝ) T => (retime (Z u.1)).bar u.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    (he : 0 < ε) (he' : ε ≤ 1/10)
    (hR : 2 ≤ R) (hM : 1 ≤ M) (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : X → Icc (0:ℝ) T → StripProjection.Class α D C (D/(100*M)) R}
    (hV : Continuous (Function.uncurry V))
    (Y : ∀ x, Coefficients (retime (Z x)) (domain ε) m (order M)
      (window (bandwidth (constant C) M D)) (fun t => evalJets (potential (V x t))) K) :
    (∀ q, Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).P q : FamilySpace T ε m))) ∧
      Continuous (Y := FamilySpace T ε m) (fun x => ((Y x).g : FamilySpace T ε m)) := by
  have H (x : X) :
      ∃ S ∈ 𝓝 x,
        (∀ q, ContinuousOn (Y := FamilySpace T ε m) (fun y => (Y y).P q) S) ∧
        ContinuousOn (Y := FamilySpace T ε m) (fun y => (Y y).g) S := by
    let p := retime (Z x)
    let l := p.bar T / 2
    have hl : 0 < l := half_pos (p.bar_pos T)
    let S := {y : X | l < (retime (Z y)).bar T}
    have hT : T ∈ Icc (0:ℝ) T := right_mem_Icc.mpr p.time_pos.le
    have ht : Continuous (fun y => (retime (Z y)).bar T) :=
      hb.comp (show Continuous (fun y : X => (y,(⟨T,hT⟩ : Icc (0:ℝ) T))) by fun_prop)
    have hx : S ∈ 𝓝 x := (isOpen_lt continuous_const ht).mem_nhds
      (show l < (retime (Z x)).bar T from half_lt_self (p.bar_pos T))
    have ha (y : S) (t : Icc (0:ℝ) T) : l ≤ (retime (Z y)).scale t :=
      (le_of_lt y.property).trans (((retime (Z y)).anti t.property hT t.property.2).trans
        ((retime (Z y)).lower t t.property))
    have hm : Continuous (fun u : S × Icc (0:ℝ) T => (u.1.val,u.2)) := by fun_prop
    have h := physical (X := S) (V := fun y => V y) (fun y => Z y)
      (hscl.comp hm) (hb.comp hm) (fun y => hc y) hl ha he he' hR hM hD hC hdR hΞ
      (hV.comp hm) (fun y => Y y)
    exact ⟨S,hx,fun q => continuousOn_iff_continuous_domRestrict.mpr (h.1 q),
      continuousOn_iff_continuous_domRestrict.mpr h.2⟩
  constructor
  · intro q
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨S,hS,h⟩ := H x
    exact (h.1 q).continuousAt hS
  · apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨S,hS,h⟩ := H x
    exact h.2.continuousAt hS

end Gsqg.SlowExteriorLimit
