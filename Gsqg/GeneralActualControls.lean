module

public import Gsqg.GeneralActualNorm

@[expose] public section

/-!
# Separate measurable majorants in the late source estimates

The selected equation needs only weighted controls on certain sums.
For Lemma 5.8 the estimates can be realized by four individually
measurable controls. At zero we retain seven separate budgets. For
differences we use the two-shift bound as the energy majorant and the
sum of the two jet bounds for both jets, at most doubling the constant.
-/

noncomputable section
namespace Gsqg.GeneralActualControls

open Set Filter MeasureTheory
open Weighted (Front)
open Mixed (mixed nonzero nonzero_apply)
open LateSpace (Params Space raw)
open LateContraction (Cap ball energy energy_nonneg)
open LateSourceAggregate (Source Scalar Cost Split Price uniform_sum baseJ baseI early raise mass_add)
open LateSourceScale (Realizes)
open LateSourcePhysical (Terms)
open SourceCutoff (Mass)
open GeneralActualNorm (RealDifference restrict_split pair)

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {F : Front}

section Abstract

variable {p : Params} {κ : ℝ → ℝ} {f N : Source F} {z : Scalar}
  {v v₀ v₁ w g : Cost} {A B d : ℝ}

def Measured (v v₀ v₁ w : Cost) :=
  AEMeasurable v mixed ∧ AEMeasurable v₀ mixed ∧ AEMeasurable v₁ mixed ∧ AEMeasurable w mixed

theorem measurable {v : Cost} (h : Mass v B) : AEMeasurable v mixed :=
  (Cap.of_mass h).meas

def ZeroEstimate (p : Params) (κ : ℝ → ℝ) (f : Source F) :=
  ∃ (N : Source F) (z : Scalar) (v v₀ v₁ w : Cost),
    N 0 = 0 ∧ z 0 = 0 ∧ Split p κ f N z v v₀ v₁ w ∧ Measured v v₀ v₁ w ∧
    (∀ k, 0 ≤ v k ∧ 0 ≤ v₀ k ∧ 0 ≤ v₁ k) ∧
    Mass (v+v₀+v₁) (p.Q^(-(1/6):ℝ)) ∧ Mass w (early p)

theorem zero_prices (h : Price p κ f (7 * baseJ p) (7 * baseI p)) :
    ZeroEstimate p κ f := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ := h
  refine ⟨_,_,v,v₀,v₁,w,Mixed.nonzero_zero N,Mixed.nonzero_zero z,
    restrict_split hs hs.zero (ae_of_all _ fun _ _ => ⟨rfl,rfl,rfl,rfl⟩),
    ⟨measurable hv,measurable h₀,measurable h₁,measurable hw⟩,
    fun k => ⟨hv.pos k,h₀.pos k,h₁.pos k⟩,
    raise (mass_add (mass_add hv h₀) h₁) ?_,raise hw ?_⟩
  · unfold baseJ
    have hq := Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) (-(1/6):ℝ)
    linarith
  unfold baseI
  have hpos : 0 < early p := by unfold early; positivity
  linarith

theorem zero_terms {U : Space F p → LateSourceScale.Field F p}
    (h : Terms p κ A U) (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ κ t)
    (hf : Realizes p f (U 0)) : Price p κ f (7 * baseJ p) (7 * baseI p) := by
  obtain ⟨_,_,_,_,_,_,_,he,⟨r₁,g₁,h₁⟩,⟨r₂,g₂,h₂⟩,⟨r₃,g₃,h₃⟩,
    ⟨r₄,g₄,h₄⟩,⟨r₅,g₅,h₅⟩,⟨r₆,g₆,h₆⟩,⟨r₇,g₇,h₇⟩⟩ := h.base
  rw [he] at hf
  have heq := hf.agrees (((((g₁.add g₂).add g₃).add g₄).add g₅).add g₆ |>.add g₇)
  have hr : ∀ i : Fin 7,
      Price p κ (![r₁,r₂,r₃,r₄,r₅,r₆,r₇] i) (baseJ p) (baseI p) := by
    intro i
    fin_cases i <;> assumption
  have hs := uniform_sum _ hl hr
  norm_num at hs
  exact hs.congr (by simpa [Fin.sum_univ_succ,add_assoc] using heq)

theorem enlarge (h : Split p κ f N z v v₀ v₁ w) (hg : g 0 = 0)
    (hv : ∀ k, v k ≤ g k) :
    Split p κ f N z g (v₀+v₁) (v₀+v₁) w := by
  have hz : (v₀+v₁) 0 = 0 := by simp [h.zero.2.1,h.zero.2.2.1]
  refine ⟨h.eq,⟨hg,hz,hz,h.zero.2.2.2⟩,?_⟩
  filter_upwards [h.bounds] with k hk
  intro hne
  obtain ⟨a,b⟩ := hk hne
  refine ⟨⟨a.late.trans (hv k),a.early,a.measurable,a.scalar,a.first,?_,a.jets⟩,
    LateParameters.price_raise (p := p) b (le_add_of_nonneg_right b.first)
      (le_add_of_nonneg_left b.zero)⟩
  intro t ht
  refine (a.last t ht).trans (mul_le_mul_of_nonneg_left (hv k) ?_)
  have hp := StripLinearLow.weight_pos p.w.amp p.w.omega p.T p.h t
  unfold StripLinearLow.second StripLinearLow.tiny
  positivity

theorem pair_meas {x : Cost} (hx : AEMeasurable x mixed) (hg : AEMeasurable g mixed) :
    AEMeasurable (nonzero (pair A x g)) mixed := by
  have h₁ : AEMeasurable (fun k => x (k-1)) mixed := by
    simpa using LateContraction.aeMeas_shift 1 hx
  have h₂ : AEMeasurable (fun k => x (k+1)) mixed := by
    simpa using LateContraction.aeMeas_shift (-1) hx
  exact ((aemeasurable_const.fun_mul (h₁.fun_add h₂)).fun_add hg).indicator
    (measurableSet_singleton (0:ℝ)).compl

def DifferenceEstimate (p : Params) (κ : ℝ → ℝ) (f : Source F) (x : Cost) (A d : ℝ) :=
  ∃ (N : Source F) (z : Scalar) (v v₀ v₁ w g : Cost),
    N 0 = 0 ∧ z 0 = 0 ∧ Split p κ f N z v v₀ v₁ w ∧ Measured v v₀ v₁ w ∧
    (∀ k, 0 ≤ v k ∧ v k ≤ pair A x g k) ∧
    (∀ k, 0 ≤ v₀ k ∧ 0 ≤ v₁ k) ∧
    Mass g ((p.L^70)⁻¹*d) ∧ Mass (v₀+v₁) (A*d) ∧
    Mass w (StripLinearLow.tiny p.L*d)

theorem difference {x : Cost} (h : RealDifference p κ f x A d)
    (hA : 0 ≤ A) (hx : ∀ k, 0 ≤ x k) (hm : AEMeasurable x mixed) :
    DifferenceEstimate p κ f x (2*A) d := by
  obtain ⟨N,z,v,v₀,v₁,w,g,hN,hz,hs,hv,_,hg,hj,hw⟩ := h
  let u := nonzero (pair A x g)
  have hu (k) : v k ≤ u k := by
    by_cases hk : k = 0
    · subst k
      simp [u,hs.zero.1]
    rw [show u k = pair A x g k from nonzero_apply _ hk]
    exact (hv k).2
  refine ⟨N,z,u,v₀+v₁,v₀+v₁,w,g,hN,hz,enlarge hs (Mixed.nonzero_zero _) hu,
    ⟨pair_meas hm (measurable hg),measurable hj,measurable hj,measurable hw⟩,
    ?_,fun k => ⟨hj.pos k,hj.pos k⟩,hg,?_,hw⟩
  · intro k
    refine ⟨(hv k).1.trans (hu k),?_⟩
    have hx' := add_nonneg (hx (k-1)) (hx (k+1))
    by_cases hk : k = 0
    · subst k
      rw [show u 0 = 0 from Mixed.nonzero_zero _,pair]
      exact add_nonneg (mul_nonneg (by positivity) hx') (hg.pos _)
    rw [show u k = pair A x g k from nonzero_apply _ hk]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith : A ≤ 2*A) hx') _
  · rw [mul_assoc,two_mul]
    exact mass_add hj hj

theorem zero_full {α d : ℝ} (ha : 0 < α) (hu : α < 1) (hd : 8 ≤ d)
    {U : Space F p → LateSourceScale.Field F p} (h : Terms p κ A U)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ κ t) (hf : Realizes p f (U 0)) :
    ZeroEstimate p κ (LateSourceParts.discrepancy ha hu hd κ (0 : Space F p) + f) := by
  apply zero_prices
  apply (zero_terms h hl hf).congr
  have hr := LateSpace.raw_sub (0 : Space F p) 0
  simp only [sub_self] at hr
  filter_upwards [hr] with k hk
  intro _
  filter_upwards with t
  simp only [Pi.add_apply,LateSourceParts.discrepancy,hk t,map_zero,zero_add]

def Controls (p : Params) (κ : ℝ → ℝ) (A : ℝ) (f : Space F p → Source F) :=
  ZeroEstimate p κ (f 0) ∧
  ∀ u v, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
    DifferenceEstimate p κ (f u - f v)
      (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-v))) A ‖u-v‖

end Abstract

open GeneralForcingFamily (assigned)
open GeneralSolved (forcing)

open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralExterior (Fields)
open GeneralSlowPath (Family)

variable {s : GeneralInputs.Params} {lo f U D V N R Z C' K : ℝ} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)

theorem zero (hd : 8 ≤ s.d) (i : GeneralInputs.Datum s) :
    ZeroEstimate (params A.scale.prepared w i) (w.trace i).κ (forcing A w y d hd i 0) := by
  let P := LateSourceBridge.fields A.scale.prepared (w.trace i) hd (assigned w y d i)
  have h := GeneralSolved.estimates A w y d hd i
  have hu := P.terms (GeneralQuadratic.quadratic A w y d i hd)
    (GeneralSource.actual A.scale w y d i hd).1
    (GeneralAssignedExterior.exterior A w y d i hd h.1)
  exact zero_full b.valid.alpha b.valid.upper hd hu (LateParameters.Prepared.nonneg (w.trace i))
    (h.2.1.represents 0 (LateSelection.zero_in_ball F _))

/-- Lemma 5.8 on the admissible input space. Both the discrete and
continuous parts use individually measurable controls, with no change
to the origin budget or to the small residual in the difference. -/
theorem st_src (hd : 8 ≤ s.d) (i : GeneralInputs.Datum s) :
    let p := params A.scale.prepared w i
    let κ := (w.trace i).κ
    let N₀ := forcing A w y d hd i
    Controls p κ
      (2 * (SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N + 2)) N₀ ∧
    ∀ z : LateSpectralLimit.Disc F p,
      LateSourceScale.Realizes p
        (N₀ z.val - LateSourceParts.discrepancy b.valid.alpha b.valid.upper hd κ z.val)
        (fun t X u => (GeneralEvolution.actual w i (Y i) z.val t X u : ℂ)) := by
  obtain ⟨h,hR⟩ := GeneralActualNorm.st_src A w y d hd i
  refine ⟨⟨zero A w y d hd i,?_⟩,hR⟩
  intro u v hu hv
  have hA := SourceCouplingPaid.A_nonneg b.valid.alpha b.valid.upper F he lo U V N
  exact difference (h.2 u v hu hv) (add_nonneg hA (by norm_num))
    (energy_nonneg (u-v)) (LateSpace.fv_meas (u-v))

end Gsqg.GeneralActualControls
