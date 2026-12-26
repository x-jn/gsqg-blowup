module

public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-! # Contraction on real corrections without spatial symmetry -/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal Topology

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params J ae_neg)
open GraphNegative (jet)
open LateSelection (Problem Scale Source slices)
open VerticalJet (Jet)
open StripLinearNorm (rhs Bounds st_linn)
open LateSelection.Scale (price powerCost)
open LateContraction (source_nonneg cost Small)
open LateContraction (readPath Resolves ball Base Difference energy)

set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {F : Front} {p : Params} {N M : Source F} {B : ℝ} {f : Space F p → Source F}

variable {A : ℝ} {n : ℕ} {v v₀ v₁ w : ℝ → ℝ}
variable {C Z D b l c₀ : ℝ} {K : Space F p → Space F p}

/-- The space norm here uses the same representatives as the estimates
on inputs. The map is tested only inside the ball. -/
theorem on_space (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (s : Small p.L p.Q A (cost C Z D b) n)
    (e : LateContraction.Estimates p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D A n p.n₇ p.ρ raw K) :
    ∃! z, ‖z‖ ≤ ball p.Q ∧ K z = z := by
  have m := model F p
  rw [hT,hμ,hr] at m e
  exact LateContraction.fixed hc hb hl hZ hA p.ha.2 p.w.omega s m e


theorem transport {f : ℝ → ℝ → Jet (both F) 1} {z : Space F p}
    (e : raw z =ᵐ[mixed] f)
    (h : Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ f v v₀ v₁ w) :
    Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ (raw z) v v₀ v₁ w := by
  refine ⟨fun t _ => raw_zero z t, h.zero_source, ?_⟩
  filter_upwards [e, h.estimates] with k hk hb
  rw [hk]
  exact hb

/-- A family of selected signed graphs before integration. No map
into the graph space, norm bound on the output, or fixed point is part
of this input. The two `Bounds` clauses use Lemma 5.7 at zero and on
the source difference. -/
structure Selected (p : Params) (C Z D A : ℝ) (n : ℕ)
    (κ : Space F p → ℝ → LateSpace.Path F p) : Prop where
  meas : ∀ u, ‖u‖ ≤ ball p.Q → AEStronglyMeasurable (κ u) mixed
  valid : ∀ u, ‖u‖ ≤ ball p.Q → ∀ᵐ k ∂mixed, Valid k (κ u k) (κ u (-k))
  zero : ∃ v v₀ v₁ w, Base p.Q p.L v v₀ v₁ w ∧
    Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ (readPath (κ 0)) v v₀ v₁ w
  sub : ∀ u z, ‖u‖ ≤ ball p.Q → ‖z‖ ≤ ball p.Q → ∃ v v₀ v₁ w,
    Difference p.L A ‖u-z‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-z))) v v₀ v₁ w ∧
    Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ (readPath (κ u-κ z)) v v₀ v₁ w

theorem realize (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    {x : ℝ → LateSpace.Path F p} (hm : AEStronglyMeasurable x mixed)
    (hv : ∀ᵐ k ∂mixed, Valid k (x k) (x (-k)))
    (B : Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ (readPath x) v v₀ v₁ w)
    {r : ℝ} (he : rhs p.L p.μ p.Q n v v₀ v₁ w ≤ ENNReal.ofReal r) :
    ∃ z : Space F p, rep z =ᵐ[mixed] x := by
  refine ofRaw x (readPath x) hm hv ?_ ?_
  · filter_upwards [hv] with k hk
    intro t
    rw [readPath,p.clamp_max,hk.ext]
  rw [hT,hμ,hr] at B ⊢
  rw [hμ] at he
  exact lt_of_le_of_lt ((st_linn p.hL hb hl hc hZ p.w.large p.ha.2 p.w.omega B).trans
    (mul_le_mul_right he _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

variable {κ : Space F p → ℝ → LateSpace.Path F p}

/-- Lift the base and the increment separately. This avoids assuming an
integrable or even finite output for each input before applying (5.19). -/
theorem Selected.lift (e : Selected p C Z D A n κ)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l) (hZ : 0 ≤ Z) (hA : 0 ≤ A)
    (hμ : p.μ = (p.L^40)⁻¹) (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (hL : 2 ≤ p.L) (u : Space F p) (hu : ‖u‖ ≤ ball p.Q) :
    ∃ z : Space F p, rep z =ᵐ[mixed] κ u := by
  have hQ := zero_lt_one.trans_le p.w.large
  have h₀ : ‖(0 : Space F p)‖ ≤ ball p.Q := by
    rw [norm_zero]
    exact Real.rpow_nonneg hQ.le _
  obtain ⟨v,v₀,v₁,w,hs,B⟩ := e.zero
  obtain ⟨y,hy⟩ := realize hc hb hl hZ hμ hT hr (e.meas _ h₀) (e.valid _ h₀) B
    (hs.bound p.hL hQ.le (source_nonneg B) p.μ n)
  obtain ⟨a,a₀,a₁,I,hd,B'⟩ := e.sub u 0 hu h₀
  have hm := (e.meas u hu).sub (e.meas 0 h₀)
  have hv : ∀ᵐ k ∂mixed, Valid k ((κ u-κ 0) k) ((κ u-κ 0) (-k)) := by
    filter_upwards [e.valid u hu,e.valid 0 h₀] with k hk hk'
    constructor
    · intro h t; simp [hk.zero h,hk'.zero h]
    · intro t; simp [hk.real,hk'.real]
    · intro t; simp [hk.ext,hk'.ext]
  have m := model F p
  have he := m.discounted (u-0)
  rw [hμ] at he
  have h := hd.bound hL hQ.le hA (norm_nonneg _) (m.meas _) (m.nonneg _) he n
  rw [← hμ] at h
  obtain ⟨z,hz⟩ := realize hc hb hl hZ hμ hT hr hm hv B' h
  refine ⟨z+y,?_⟩
  have hk := rep_sub (z+y) y
  rw [add_sub_cancel_right] at hk
  filter_upwards [hk,hz,hy] with k hk hz hy
  rw [hy] at hk
  exact sub_left_inj.mp (hk.symm.trans (show rep z k = κ u k - κ 0 k from hz))

theorem Selected.induced (e : Selected p C Z D A n κ)
    (hk : ∀ u, ‖u‖ ≤ ball p.Q → rep (K u) =ᵐ[mixed] κ u) :
    LateContraction.Estimates p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D A n p.n₇ p.ρ raw K := by
  constructor
  · obtain ⟨v,v₀,v₁,w,hs,B⟩ := e.zero
    refine ⟨v,v₀,v₁,w,hs,transport ?_ B⟩
    have hQ := zero_lt_one.trans_le p.w.large
    have h₀ : ‖(0 : Space F p)‖ ≤ ball p.Q := by
      rw [norm_zero]
      exact Real.rpow_nonneg hQ.le _
    filter_upwards [hk _ h₀] with k he
    funext t
    rw [raw,he,readPath]
  intro u z hu hz
  obtain ⟨v,v₀,v₁,w,hs,B⟩ := e.sub u z hu hz
  refine ⟨v,v₀,v₁,w,hs,transport ?_ B⟩
  filter_upwards [rep_sub (K u) (K z), hk u hu, hk z hz] with k h h₁ h₂
  funext t
  rw [raw,h,h₁,h₂,readPath,Pi.sub_apply]

/-- The fixed point conclusion of Proposition 5.9 in the original
mixed graph space of real corrections, as equality of Fourier representatives for almost
every frequency and all times. This includes every integer atom. -/
theorem st_z (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (s : Small p.L p.Q A (cost C Z D b) n)
    (e : Selected p C Z D A n κ) :
    ∃! z, ‖z‖ ≤ ball p.Q ∧ rep z =ᵐ[mixed] κ z := by
  classical
  have h : ∀ u, ∃ z, ‖u‖ ≤ ball p.Q → rep z =ᵐ[mixed] κ u := by
    intro u
    by_cases hu : ‖u‖ ≤ ball p.Q
    · obtain ⟨z,hz⟩ := e.lift hc hb hl hZ hA hμ hT hr s.size u hu
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose K hk using h
  obtain ⟨z,⟨hz,he⟩,hu⟩ := on_space hc hb hl hZ hA hμ hT hr s (e.induced hk)
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · have hh := hk z hz
    rw [he] at hh
    exact hh
  rintro y ⟨hy,hy'⟩
  exact hu y ⟨hy,rep_inj ((hk y hy).trans hy'.symm)⟩

variable {S : Problem F p}
variable (d : Scale S Z C A b c₀)

include d in
theorem selected (e : Estimates p S.lam B f)
    (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u)) :
    Selected p (StripLinearHigh.coeff A C) Z (price S A b) B (powerCost S)
      (fun u => S.result (f u)) := by
  have reg := fun u hu => regular S e u hu (h u hu)
  refine ⟨fun u hu => S.measurable (reg u hu).slices,
    fun u hu => Eventually.of_forall (result_valid S (f u)),?_,?_⟩
  · obtain ⟨_,_,v,v₀,v₁,w,h₀,base⟩ := e.zero
    have r := reg 0 (zero_in_ball F p)
    exact ⟨v,v₀,v₁,w,base,d.resolved (S.zero _) h₀.zero h₀.bounds h₀.eq
      r.integrable r.real (Eventually.of_forall fun _ _ _ _ => rfl)⟩
  intro u y hu hy
  obtain ⟨_,_,v,v₀,v₁,w,h₁,diff⟩ := e.sub u y hu hy
  have ru := reg u hu
  have ry := reg y hy
  have hd := Scale.split_integrable (S := S) h₁.bounds h₁.eq
  refine ⟨v,v₀,v₁,w,diff,d.resolved ?_ h₁.zero h₁.bounds h₁.eq hd ?_ (result_sub S ru ry)⟩
  · rw [Pi.sub_apply,S.zero,S.zero,sub_zero]
  filter_upwards [ru.real,ry.real] with k h₁ h₂
  intro hk
  filter_upwards [h₁ hk,h₂ hk] with t ht hu
  simp only [Pi.sub_apply,ht,hu,map_sub]

include d in
theorem fixed (e : Estimates p S.lam B f) (hB : 0 ≤ B)
    (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u))
    (small : LateContraction.Small p.L p.Q B (Scale.cost S A C Z b) (powerCost S)) :
    ∃! z, ‖z‖ ≤ ball p.Q ∧ rep z =ᵐ[mixed] S.result (f z) := by
  have ht := d.duration
  rw [d.stretch] at ht
  exact st_z d.time d.low d.lower d.rate hB d.mu ht d.initial small
    (selected d e h)

end Gsqg.Plane.RealStrip.Correction
