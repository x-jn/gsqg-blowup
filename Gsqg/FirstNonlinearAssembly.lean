module

public import Gsqg.FirstSourceControl
public import Gsqg.FirstNonlinearCut
public import Gsqg.FirstNonlinearT
public import Gsqg.FirstNonlinear
public import Gsqg.SourceQuadratic
public import Gsqg.SourceMajorant
public import Gsqg.FirstMass
public import Gsqg.FirstAnalyticMajorant

@[expose] public section

/-! # The quadratic term of the nonlinear forcing and first-strip source budgets. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open Gsqg.Mixed (first)
open Gsqg.FirstAnalyticMajorant (size peak)
open Gsqg.Wiener (joint analytic horizontal envelope bracket sandwich)
open Gsqg.SourceMajorant (Scaled)
open Gsqg.GraphFrequency (StripMeasure)
open Gsqg.VerticalJet (Jet component coord)
open Gsqg.GraphLinearJet (space)
open Gsqg.GraphLinear (Data tau)
open Gsqg.GraphRemainder (polynomial residualTerm changes envelopeInput kernelCost)
open Gsqg.KernelSeries (density)
open Gsqg.StarProduct (synth)

namespace Gsqg.FirstNonlinear
set_option maxRecDepth 3600
set_option maxHeartbeats 750000

variable {I : Type*} {N : ℕ} {r : I → ℝ} {E : Set ℝ} [CompactSpace E]
    {f g u v : I → ℝ → ℝ≥0∞} {K : ℝ≥0∞}

variable {L D : ℝ}


open Gsqg.GraphLinear (energyConstant)
open Gsqg.SourceQuadratic (tau₁)

set_option maxHeartbeats 750000 in
/-- The quadratic source difference at the actual time-varying radius.
One goes through the horizontal derivative on the full density and on
the energy slot, but the second distinguished energy input pays only
its weighted vertical L² size. -/
theorem quadratic (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (P : Data E) (hD : 1 ≤ D) (hu : P.L ≤ D) (hl : 1 ≤ D*P.L)
    (x u v : I → space (first N hN) P.L E)
    (hs : ENNReal.ofReal D * (jets N r (fun t => (x t).val) +
      jets N r (fun t => (u t).val) + jets N r (fun t => (v t).val)) ≤ 1/32) :
    let J := jets N r (fun t => (u t).val) + jets N r (fun t => (v t).val)
    let δ := fun t => (u t-v t).val
    ∃ G : I → ℝ → Jet E 1, (∀ s, Integrable (G s) (first N hN)) ∧
      (∀ s t (y : E), HasSum (fun q => residualTerm P (x s) (u s) (v s) q t y)
        (component E 1 0 (synth (first N hN) (G s) t) y)) ∧
      energy P N r G ≤ convCost D (2 * energyConstant P * polynomial 3) *
        (J * energy P N r δ) ∧
      jets N r G ≤ convCost D (kernelCost P * polynomial 4) * (J * jets N r δ) := by
  intro J δ
  let μ := first N hN
  let H := fun t => envelopeInput P (x t) (u t) (v t)
  let V := fun t => changes P (u t) (v t)
  let X := fun t => density P.L (x t).val
  let B := fun t => density P.L (u t).val
  let C := fun t => density P.L (v t).val
  have hm : StripMeasure μ := Or.inr ⟨N,hN,rfl⟩
  have hH (t) : Measurable (H t) := GraphRemainder.measurable_input _ _ _ _
  have hV (t) : Measurable (V t) := GraphRemainder.measurable_changes _ _ _

  have hx := jets_plain (N := N) (r := r) P.scale hD hu (fun t => (x t).val)
  have hb := jets_plain (N := N) (r := r) P.scale hD hu (fun t => (u t).val)
  have hc := jets_plain (N := N) (r := r) P.scale hD hu (fun t => (v t).val)
  have hv : plain N r V ≤ ENNReal.ofReal D * J := by
    unfold J
    rw [mul_add]
    exact (plain_add N r B C).trans (add_le_add hb hc)
  have hsmall : plain N r H ≤ 1/32 := by
    rw [mul_add,mul_add] at hs
    exact (plain_add N r (fun t => X t+B t) C).trans
      ((add_le_add ((plain_add N r X B).trans (add_le_add hx hb)) hc).trans hs)
  choose G hG he hg hτ using fun s =>
    SourceQuadratic.st_N2w P (x s) (u s) (v s) hm (hr s) ((same_time hN hH s).trans hsmall)
  refine ⟨G,fun s => (hG s).integrable (hr s),he,?_,?_⟩
  · refine (size_le (f := fun t => tau P (G t)) P.scale hD hl).trans
      (product hv (plain_le (f := fun t => tau P (δ t)) P.scale hD hu) ?_)
    exact plain_sandwich hN hr hV hH
      (fun t => SourceQuadratic.measurable_tau₁ P (u t-v t).property.1) hsmall hτ
  · refine (plain_jets P.scale hD hl G).trans (product hv (jets_plain P.scale hD hu δ) ?_)
    exact plain_sandwich hN hr hV hH
      (fun t => KernelSeries.measurable_density (u t-v t).property.1 P.L) hsmall
      (fun t => (hg t).full)


open KernelJetCutoff (cost fullCost)
open KernelCutoff (tail)

theorem cutoff_dependence (P : Data E) {d : ℝ} (hd : 0 < d) :
    convCost D (fullCost P d * polynomial 4) =
      convCost D (fullCost P 1 * polynomial 4) * ENNReal.ofReal (d^(-1-P.α)) := by
  have h (m : ℕ) : cost P d m = cost P 1 m * ENNReal.ofReal (d^(-1-P.α)) := by
    rw [cost,cost,tail,tail,Real.one_rpow,mul_one,← mul_assoc _ _ (d^(-1-P.α)),
      ENNReal.ofReal_mul' (by positivity)]
  rw [convCost,convCost,fullCost,fullCost,h 0,h 1,← add_mul]
  ac_rfl

theorem cutoff_power {C B d : ℝ} (hL : 1 ≤ L)
    (X : I → ℝ → Jet E 1) (P : Data E) (hX : jets N r X ≤ ENNReal.ofReal (B*(L^78)⁻¹))
    (c : 0 ≤ C) (b : 0 ≤ B) (hd : 0 < d)
    (hK : convCost D (fullCost P 1 * polynomial 4) ≤ ENNReal.ofReal C)
    (hsmall : C*B^2*d^(-1-P.α) ≤ (L^320)⁻¹) :
    convCost D (fullCost P d * polynomial 4) * (jets N r X * jets N r X) ≤
      ENNReal.ofReal (L^476)⁻¹ := by
  have hp := zero_lt_one.trans_le hL
  rw [cutoff_dependence P hd]
  refine (mul_le_mul' (mul_le_mul_left hK _) (mul_le_mul' hX hX)).trans ?_
  rw [← ENNReal.ofReal_mul c,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (L^156)⁻¹ by positivity)
  rw [show (L^476)⁻¹ = (L^320)⁻¹ * (L^156)⁻¹ by field_simp]
  refine le_trans (le_of_eq ?_) hu
  field_simp



section Packet
open Weighted (Front both)
open FirstSourceControl (Times R graph scalar budget)
open scoped Gsqg.GraphFront

variable {F : Front} {l : ℝ} {a b c : ℝ≥0∞}

abbrev Vector (L : ℝ) (F : Front) := Times L → ℝ → Jet (both F) 1
abbrev Scalar (L : ℝ) := Times L → ℝ → ℂ

/-- Common upper bounds on the four source components. The first
vertical derivative has 80 more powers available than the value. -/
structure Packet (L l : ℝ) (N : ℕ) (X : Vector L F) (z : Scalar L) (b : ℝ≥0∞) : Prop where
  en : FirstSourceControl.energy L l N X ≤ ENNReal.ofReal (L^157)⁻¹ * b
  zero : graph L l N 0 X ≤ b
  first : graph L l N 1 X ≤ ENNReal.ofReal (L^80) * b
  scalar : FirstSourceControl.scalar L l N z ≤ ENNReal.ofReal (L^157)⁻¹ * b

variable {X Y : Vector L F} {z w : Scalar L}

private theorem normalize (hp : 0 < L) :
    ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹) * ENNReal.ofReal (L^157)⁻¹ = ENNReal.ofReal L⁻¹ ∧
    ENNReal.ofReal (L^37)⁻¹ * ENNReal.ofReal ((L^40)⁻¹ ^ 3) = ENNReal.ofReal (L^157)⁻¹ ∧
    ENNReal.ofReal ((L^40)⁻¹ ^ 5) * ENNReal.ofReal (L^80) = ENNReal.ofReal ((L^40)⁻¹ ^ 3) := by
  constructor
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  constructor <;> rw [← ENNReal.ofReal_mul (by positivity)] <;> congr 1 <;> field_simp

theorem Packet.bound (hp : 0 < L) (H : Packet L l N X z b) :
    budget L l N X z ≤ 5 * ENNReal.ofReal L⁻¹ * b := by
  obtain ⟨h₁,h₂,h₃⟩ := normalize hp
  unfold budget
  refine (mul_le_mul_right (add_le_add (add_le_add H.en (mul_le_mul_right
    (add_le_add (mul_le_mul_right H.zero _) (mul_le_mul_right H.first _)) _))
    (mul_le_mul_right H.scalar 2)) _).trans_eq ?_
  rw [← mul_assoc _ (ENNReal.ofReal (L^80)) b,h₃,
    mul_add (ENNReal.ofReal (L^37)⁻¹),← mul_assoc (ENNReal.ofReal (L^37)⁻¹),
    h₂,← h₁]
  ring

theorem Packet.simple (hL : 1 ≤ L)
    (he : FirstSourceControl.energy L l N X ≤ ENNReal.ofReal (L^157)⁻¹ * b)
    (hj : jets N (R L l) X ≤ b)
    (hs : FirstSourceControl.scalar L l N z ≤ ENNReal.ofReal (L^157)⁻¹ * b) : Packet L l N X z b := by
  refine ⟨he,(FirstSourceControl.graph_le _ _ _ _ X).trans hj,
    (FirstSourceControl.graph_le _ _ _ _ X).trans (hj.trans ?_),hs⟩
  exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hL))

theorem scalar_zero (L l : ℝ) (N : ℕ) : scalar L l N 0 = 0 := by
  simp [scalar,size,peak]

theorem Packet.jet (hL : 1 ≤ L)
    (hj : jets N (R L l) X ≤ ENNReal.ofReal (L^157)⁻¹*b) : Packet L l N X 0 (2*b) := by
  refine Packet.simple hL (((FirstSourceControl.energy_jet hL l N X).trans
    (mul_le_mul_right hj 2)).trans_eq (mul_left_comm _ _ _)) (hj.trans ?_) ?_
  · exact mul_le_mul_left ((ENNReal.ofReal_le_one.mpr
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans (by norm_num)) _
  rw [scalar_zero]
  exact bot_le

theorem Packet.cut (hL : 1 ≤ L)
    (H : FirstNonlinearCut.Bound N (R L l) X z a)
    (ha : a ≤ ENNReal.ofReal (L^157)⁻¹*b) : Packet L l N X z b := by
  have hu : a ≤ b := ha.trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
    (inv_le_one_of_one_le₀ (one_le_pow₀ hL))))
  exact ⟨(FirstSourceControl.energy_le hL l N X).trans (H.tau.trans ha),
    H.sigma0.trans hu,H.sigma1.trans (hu.trans (le_mul_of_one_le_left'
      (ENNReal.one_le_ofReal.mpr (one_le_pow₀ hL)))),H.scalar.trans ha⟩

theorem energy_eq {P : Data (both F)} (hp : P.p = Weighted.p F)
    (X : I → ℝ → Jet (both F) 1) :
    energy P N r X = size N r (fun t k => ENNReal.ofReal
      (GraphBounds.weightedNorm (GraphFront.phi F) (X t k))) := by
  unfold energy
  congr 1
  funext t k
  exact FirstNonlinearT.tau_eq hp (X t) k

theorem Packet.quad (hL : 1 ≤ L) {P : Data (both F)} (hp : P.p = Weighted.p F)
    (he : energy P N (R L l) X ≤ c*ENNReal.ofReal (L^201)⁻¹*b)
    (hj : jets N (R L l) X ≤ c*ENNReal.ofReal (L^6)⁻¹*b) :
    Packet L l N X 0 (c*b) := by
  have hpos := zero_lt_one.trans_le hL
  refine Packet.simple hL ?_ ?_ ?_
  · rw [energy_eq hp] at he
    refine (FirstSourceControl.energy_le hL l N X).trans (he.trans ?_)
    rw [mul_assoc,mul_left_comm c]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num)))) _
  · exact hj.trans (mul_le_mul_left (mul_le_of_le_one_right'
      (ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))) _)
  · rw [scalar_zero]
    exact bot_le


theorem Packet.add (H : Packet L l N X z a) (J : Packet L l N Y w b) :
    Packet L l N (X+Y) (z+w) (a+b) := by
  constructor
  · rw [mul_add]
    exact (FirstSourceControl.energy_add _ _ _ _ _).trans (add_le_add H.en J.en)
  · exact (FirstSourceControl.graph_add _ _ _ _ _ _).trans (add_le_add H.zero J.zero)
  · rw [mul_add]
    exact (FirstSourceControl.graph_add _ _ _ _ _ _).trans (add_le_add H.first J.first)
  · rw [mul_add]
    exact (FirstSourceControl.scalar_add _ _ _ _ _).trans (add_le_add H.scalar J.scalar)

/-- After removing the three small terms and the negligible wave
discrepancy the zeros at the projected atom need no separate bound. -/
theorem origin_budget (hL : 1 ≤ L)
    {G U V W : Vector L F}
    (hg : FirstNonlinearCut.Bound N (R L l) G z (ENNReal.ofReal (L^476)⁻¹))
    (hu : jets N (R L l) U ≤ ENNReal.ofReal (L^476)⁻¹)
    (hv : jets N (R L l) V ≤ ENNReal.ofReal (L^476)⁻¹)
    (hw : jets N (R L l) W ≤ ENNReal.ofReal (L^476)⁻¹) :
    budget L l N (G+U+V+W) z ≤ 35 * ENNReal.ofReal (L^320)⁻¹ := by
  have hp := zero_lt_one.trans_le hL
  have he : ENNReal.ofReal (L^476)⁻¹ ≤ ENNReal.ofReal (L^157)⁻¹ * ENNReal.ofReal (L^319)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity),← mul_inv,← pow_add]
  have H := (((Packet.cut hL hg he).add (Packet.jet hL (hu.trans he))).add
    (Packet.jet hL (hv.trans he))).add (Packet.jet hL (hw.trans he))
  simp only [add_zero] at H
  refine (H.bound hp).trans_eq ?_
  rw [show ENNReal.ofReal (L^320)⁻¹ = ENNReal.ofReal L⁻¹ * ENNReal.ofReal (L^319)⁻¹ by
    rw [← ENNReal.ofReal_mul (by positivity),← mul_inv]; congr 1; field_simp]
  ring

theorem difference_budget (hL : 1 ≤ L)
    {P : Data (both F)} (hp : P.p = Weighted.p F)
    {T G U V W : Vector L F}
    (ht : budget L l N T 0 ≤ a * ENNReal.ofReal L⁻¹ * b)
    (he : energy P N (R L l) U ≤ c*ENNReal.ofReal (L^201)⁻¹*b)
    (hj : jets N (R L l) U ≤ c*ENNReal.ofReal (L^6)⁻¹*b)
    (hg : FirstNonlinearCut.Bound N (R L l) G z (ENNReal.ofReal (L^266)⁻¹*b))
    (hv : jets N (R L l) V ≤ ENNReal.ofReal (L^266)⁻¹*b)
    (hw : jets N (R L l) W ≤ ENNReal.ofReal (L^266)⁻¹*b) :
    budget L l N (T+U+G+V+W) z ≤
      (a+5*c+25) * ENNReal.ofReal L⁻¹ * b := by
  have hpos := zero_lt_one.trans_le hL
  have hi : ENNReal.ofReal (L^266)⁻¹*b ≤ ENNReal.ofReal (L^157)⁻¹*b := by
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num)))) _
  have H := (((Packet.quad hL hp he hj).add (Packet.cut hL hg hi)).add
    (Packet.jet hL (hv.trans hi))).add (Packet.jet hL (hw.trans hi))
  simp only [add_zero,zero_add] at H
  have hu := FirstSourceControl.budget_add L l N T (U+G+V+W) 0 z
  rw [zero_add,← add_assoc,← add_assoc,← add_assoc] at hu
  refine (hu.trans (add_le_add ht (H.bound hpos))).trans_eq ?_
  ring


open FirstMass (factor nm Admissible Symmetric Family)

theorem quarter {K H d : ℝ≥0∞} (hp : 0 < L)
    (hs : 4*H*K ≤ ENNReal.ofReal L) :
    H*(K*ENNReal.ofReal L⁻¹*d) ≤ d/4 := by
  rw [ENNReal.ofReal_inv_of_pos hp]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc
    _ = (4*H*K) * (ENNReal.ofReal L)⁻¹ * d := by ac_rfl
    _ ≤ ENNReal.ofReal L * (ENNReal.ofReal L)⁻¹ * d := by gcongr
    _ = d := by rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne'
                        ENNReal.ofReal_ne_top,one_mul]

theorem origin_quarter {H : ℝ≥0∞} (hL : 1 ≤ L)
    (hs : 4*H*35 ≤ ENNReal.ofReal L) :
    H * (35 * ENNReal.ofReal (L^320)⁻¹) ≤ ENNReal.ofReal ((L^250)⁻¹/4) := by
  have hp := zero_lt_one.trans_le hL
  have h := quarter (d := ENNReal.ofReal (L^250)⁻¹) hp hs
  have eq : ENNReal.ofReal ((L^250)⁻¹/4) = ENNReal.ofReal (L^250)⁻¹/4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [eq]
  refine le_trans ?_ h
  rw [mul_assoc 35,← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
  rw [← mul_inv,← pow_succ']
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))

theorem eventual {H K : ℝ≥0∞} (hH : H < ⊤) (hK : K < ⊤) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 4*H*35 ≤ ENNReal.ofReal L ∧ 4*H*K ≤ ENNReal.ofReal L := by
  have hh : 4*H*35 < ⊤ := by finiteness
  have hk : 4*H*K < ⊤ := by finiteness
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*H*35).toReal,
    eventually_ge_atTop (4*H*K).toReal] with L hl ha hb
  exact ⟨hl,(ENNReal.ofReal_toReal hh.ne).symm.trans_le (ENNReal.ofReal_le_ofReal ha),
    (ENNReal.ofReal_toReal hk.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hb)⟩

/-- The four terms at zero and five on differences give the
source operator of the first-strip fixed point problem. -/
theorem source {C Z M : ℝ} {P : Data (both F)} (hp : P.p = Weighted.p F)
    {A : Family F → Vector L F} {B : Family F → Scalar L}
    {f : Family F → Family F} {g : Family F → FirstMass.Scalar}
    (hL : 1 ≤ L) (h₀ : 4*factor C Z M*35 ≤ ENNReal.ofReal L)
    (h₁ : 4*factor C Z M*(a+5*c+25) ≤ ENNReal.ofReal L)
    (hm : ∀ x, Admissible L l N x → FirstSourceControl.Matches L N (A x) (B x) (f x) (g x))
    (hs : ∀ x, Admissible L l N x → Symmetric L (f x) (g x))
    (hbase : ∃ G U V W : Vector L F, A 0 = G+U+V+W ∧
      FirstNonlinearCut.Bound N (R L l) G (B 0) (ENNReal.ofReal (L^476)⁻¹) ∧
      jets N (R L l) U ≤ ENNReal.ofReal (L^476)⁻¹ ∧
      jets N (R L l) V ≤ ENNReal.ofReal (L^476)⁻¹ ∧
      jets N (R L l) W ≤ ENNReal.ofReal (L^476)⁻¹)
    (hdiff : ∀ x y, Admissible L l N x → Admissible L l N y →
      let d := nm L l N (x-y)
      ∃ T U G V W : Vector L F, A x-A y = T+U+G+V+W ∧
        budget L l N T 0 ≤ a*ENNReal.ofReal L⁻¹*d ∧
        energy P N (R L l) U ≤ c*ENNReal.ofReal (L^201)⁻¹*d ∧
        jets N (R L l) U ≤ c*ENNReal.ofReal (L^6)⁻¹*d ∧
        FirstNonlinearCut.Bound N (R L l) G (B x-B y) (ENNReal.ofReal (L^266)⁻¹*d) ∧
        jets N (R L l) V ≤ ENNReal.ofReal (L^266)⁻¹*d ∧
        jets N (R L l) W ≤ ENNReal.ofReal (L^266)⁻¹*d) :
    FirstMass.Source L l N C Z M f g := by
  refine FirstSourceControl.source hL hm hs ?_ ?_
  · obtain ⟨G,U,V,W,e,hg,hu,hv,hw⟩ := hbase
    rw [e]
    exact (mul_le_mul_right (origin_budget hL hg hu hv hw) _).trans (origin_quarter hL h₀)
  intro x y hx hy
  obtain ⟨T,U,G,V,W,e,ht,he,hj,hg,hv,hw⟩ := hdiff x y hx hy
  rw [e]
  exact (mul_le_mul_right (difference_budget hL hp ht he hj hg hv hw) _).trans
    (quarter (zero_lt_one.trans_le hL) h₁)

end Packet
end Gsqg.FirstNonlinear
