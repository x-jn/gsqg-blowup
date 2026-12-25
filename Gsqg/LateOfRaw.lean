module

public import Gsqg.LateContraction
public import Gsqg.LateSpace
public import Gsqg.SourceWindows

@[expose] public section

/-! # Integrated representative of the late graph

Lift the graph at zero and each difference using their own source
estimates. The solution is characterized by equality of Fourier paths
on one common set of full measure.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal NNReal Topology
namespace Gsqg.LateContraction
open Weighted (Front both)
open VerticalJet (Jet)
open Mixed (mixed)
open StripLinearNorm (rhs Bounds st_linn)

set_option maxRecDepth 3500
set_option maxHeartbeats 750000

variable {A : ℝ} {n : ℕ} {v v₀ v₁ w : ℝ → ℝ}

section Realization
open LateSpace (Params Space raw rep Valid)

variable {F : Front} {p : Params} {C Z D b l c₀ : ℝ} {K : Space F p → Space F p}

theorem model (F : Front) (p : Params) :
    Model p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ
      (LateSpace.raw (F := F) (p := p)) := by
  refine ⟨LateSpace.output_eq, LateSpace.fv_meas, LateSpace.fv_nonneg, fun z => ?_⟩
  exact (LateSpace.fi_nonneg z 0).and (LateSpace.fi_nonneg z 1)

/-- The space norm here uses the same representatives as the estimates
on inputs. The map is tested only inside the ball. -/
theorem on_space (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (s : Small p.L p.Q A (cost C Z D b) n)
    (e : Estimates p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D A n p.n₇ p.ρ raw K) :
    ∃! z, ‖z‖ ≤ ball p.Q ∧ K z = z := by
  have m := model F p
  rw [hT,hμ,hr] at m e
  exact fixed hc hb hl hZ hA p.ha.2 p.w.omega s m e

def readPath (y : ℝ → LateSpace.Path F p) (k t : ℝ) := y k (p.clamp t)

theorem rep_sub (x y : Space F p) :
    rep (x-y) =ᵐ[mixed] fun k => rep x k - rep y k := by
  filter_upwards [LateSpace.raw_sub x y] with k hk
  refine ContinuousMap.ext fun t => ?_
  change rep (x-y) k t = rep x k t - rep y k t
  rw [← LateSpace.raw_eq, ← LateSpace.raw_eq, ← LateSpace.raw_eq, hk]

theorem rep_inj {x y : Space F p} (h : rep x =ᵐ[mixed] rep y) : x = y := by
  apply LateSpace.ext
  filter_upwards [h] with k hk
  intro t _
  rw [raw,raw,hk]

theorem transport {f : ℝ → ℝ → Jet (both F) 1} {z : Space F p}
    (e : raw z =ᵐ[mixed] f)
    (h : Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ f v v₀ v₁ w) :
    Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D n p.n₇ p.ρ (raw z) v v₀ v₁ w := by
  refine ⟨fun t _ => LateSpace.raw_zero z t, h.zero_source, ?_⟩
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
  refine LateSpace.ofRaw x (readPath x) hm hv ?_ ?_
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
    · intro t; simp [hk.odd,hk'.odd]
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
    Estimates p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω C Z D A n p.n₇ p.ρ raw K := by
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
mixed graph space, as equality of Fourier representatives for almost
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

end Realization

section Frequency
open EvolutionPhysical (Slab)
open EvolutionFrozen (radius scaleQ)
open StripLinearLow (Raw Ready datum fv tiny)
open StripLinearHigh (graph reflect scalar rate coeff exponent)
open StripLinearSplit (JetBounds SourceJets fi)
open GraphDuhamel (constant)

variable {F : Front} {α a T Q μ L h ω r₀ k Z C CΛ b c₀ l : ℝ} {n₆ n₇ : ℕ}
  {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
  {lam B ρ : ℝ → ℝ}

/-- An explicit selector test for the actual signed source. Only values
on the physical interval matter. The split into a graph and a scalar is
recombined before applying the linear solution operator. -/
def Resolves (ha : 0 < α) (h1 : α < 1) (hf : CriticalBand.Thin α F)
    (sl : Slab a T Q CΛ l lam B) (hk : k ≠ 0) (μ : ℝ)
    (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) (f : ℝ → Jet (both F) 1) : Prop :=
  let hp := abs_pos.mpr hk
  ∃ x, datum ha h1 hf sl hp μ x ∧
    if 0 < k then
      ∃ g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0,
        EqOn f (graph ha h1 hf sl hp μ x g) (Icc a 0)
    else
      ∃ g : IntervalIntegrable (reflect N + fun t => constant F (scalar z t)) volume a 0,
        EqOn f (reflect (graph ha h1 hf sl hp μ x g)) (Icc a 0)

theorem slots_congr {f g : ℝ → Jet (both F) 1} (ht : a ≤ 0)
    (he : EqOn f g (Icc a 0)) (Q μ T h r₀ ω k : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ) :
    fv Q a T h r₀ ω k ρ f = fv Q a T h r₀ ω k ρ g ∧
      ∀ i : Fin 2, fi Q μ a T h r₀ ω k n₇ i ρ f = fi Q μ a T h r₀ ω k n₇ i ρ g := by
  have h' (t : Icc (-(Q^2)) (0:ℝ)) : f (max a t) = g (max a t) :=
    he ⟨le_max_left _ _,max_le ht t.property.2⟩
  simp [fv,fi,h']

/-- The four raw controls and the actual signed graph formula in §4
suffice to verify every output estimate in the fixed point argument. -/
theorem bounds_of_selection {f N : ℝ → ℝ → Jet (both F) 1} {z : ℝ → ℝ → ℂ}
    (s : StripLinearLow.Ready ha h1 hf Z C A c₀ L l n₆) (hC : 1 ≤ C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hx : StripLinearSplit.Large F ha h1 A b L)
    (hn : EvolutionEstimates.cost (EvolutionSelected.degree α CΛ) 1 ≤ n₆)
    (hn' : StripLinearSplit.required α CΛ n₆ ≤ n₇)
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
    ∀ sl : Slab a T Q CΛ l lam B, StripLinearHigh.Strip a Q T l A ρ →
    (∀ᵐ k ∂mixed, ∀ hk : k ≠ 0,
      StripLinearLow.Raw Q μ a T h r₀ ω (StripLinearLow.tiny L) |k| (v k) (w k) lam ρ (N k) (z k) ∧
      StripLinearSplit.SourceJets Q μ T h r₀ ω (StripLinearLow.tiny L) |k| (v₀ k) (v₁ k) n₇ ρ (N k) (z k) ∧
      Resolves ha h1 hf sl hk μ (N k) (z k) (f k)) →
    Bounds Q μ L a T h r₀ ω (StripLinearHigh.coeff A C) Z D n n₇ ρ f v v₀ v₁ w := by
  intro Q μ h T r₀ ω D n sl st H
  have hm : 0 < μ := inv_pos.mpr (pow_pos s.scale 40)
  refine ⟨hzero,hctrl,?_⟩
  filter_upwards [H] with k hk
  intro hne
  obtain ⟨src,jets,x,hd,he⟩ := hk hne
  have hp := abs_pos.mpr hne
  refine ⟨src.late,jets.zero,jets.first,src.early,?_⟩
  have applyPath (g : ℝ → Jet (both F) 1) (eq : EqOn (f k) g (Icc a 0))
      (sol : StripLinearHigh.Equation ha h1 k a lam B (N k) (z k) g)
      (trace : ‖g a‖ ≤ GraphEndpoint.factor Q (EvolutionSelected.degree α CΛ) 1 *
        ‖GraphEnergy.iota F 1 (g a)‖)
      (en : fv Q a T h r₀ ω |k| ρ g ≤ coeff A C * rate Z |k| μ L T * r₀ * v k + Q^n*w k) :
      fv Q a T h r₀ ω |k| ρ (f k) ≤ coeff A C * rate Z |k| μ L T * r₀ * v k + Q^n*w k ∧
        JetBounds Q μ L a T h r₀ ω |k| D (v₀ k) (v₁ k) (w k) n₇ ρ (f k) := by
    have hb' := StripLinearSplit.st_lin s hc hb hl hx hn' hne sl st src jets sol trace
    obtain ⟨h₀,h₁⟩ := slots_congr sl.start_neg.le eq Q μ T h r₀ ω |k| n₇ ρ
    simp only [JetBounds,h₀,h₁]
    exact ⟨en,hb'⟩
  by_cases hpos : 0 < k
  · rw [ite_eq_left hpos] at he
    obtain ⟨g,hg⟩ := he
    refine applyPath _ hg ?_
      (StripLinearHigh.trace_bound sl hp s.growth s.inverse s.control hm.le hd g)
      (StripLinearHigh.positive s hC hc hp hn sl st src x hd g)
    rw [StripLinearHigh.Equation,ite_eq_left hpos]
    exact StripLinearHigh.graph_solution ha h1 hf sl hp μ x g
  rw [ite_eq_right hpos] at he
  obtain ⟨g,hg⟩ := he
  have hneg := lt_of_le_of_ne (le_of_not_gt hpos) hne
  refine applyPath _ hg (StripLinearHigh.reflected_equation ha h1 hf sl hneg μ x g) ?_ ?_
  · rw [reflect, GraphNegative.jet_norm, GraphNegative.iota_jet, GraphNegative.pair_norm]
    exact StripLinearHigh.trace_bound sl hp s.growth s.inverse s.control hm.le hd g
  rw [StripLinearHigh.fv_reflect]
  exact StripLinearHigh.positive s hC hc hp hn sl st (StripLinearHigh.raw_reflect src) x hd g

end Frequency

section Controls

open LateSpace (Params Space raw rep)
open SourceCutoff (Mass massCost)
open StripLinearNorm (discount slots)
open StripLinearSplit (fi val denom)
open StripLinearLow (weight fv)

variable {F : Front} {p : Params} {d : ℝ}

theorem Cap.of_mass (h : Mass v d) : Cap v d :=
  Cap.of_integral h.pos h.summable h.price

theorem Difference.of_mass {L : ℝ} {g x : ℝ → ℝ}
    (hg : Mass g ((L^70)⁻¹*d))
    (hp : ∀ᵐ k ∂mixed, v k ≤ A*(x (k-1)+x (k+1)) + g k)
    (hj : Mass (fun k => v₀ k + v₁ k) (A*d))
    (hw : Mass w (StripLinearLow.tiny L*d)) : Difference L A d x v v₀ v₁ w :=
  ⟨⟨g,Cap.of_mass hg,hp.mono fun k hk => ⟨hg.pos k,hk⟩⟩,Cap.of_mass hj,Cap.of_mass hw⟩

variable (z : Space F p)

def jet (i : Fin 2) (k : ℝ) := fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ i p.ρ (raw z k)

def total (k : ℝ) := slots p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (raw z k) p.L k

theorem jet_nonneg (i : Fin 2) (k : ℝ) : 0 ≤ jet z i k :=
  Real.iSup_nonneg fun _ => div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (p.w.denom_pos _ _).le

theorem energy_nonneg (k : ℝ) : 0 ≤ energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k :=
  (StripLinearNorm.nonneg_slots (zero_lt_one.trans_le p.w.large)
    p.w.pos p.w.amp p.w.omega _ _ _ _ p.n₇ _ _).1

theorem total_mass : Mass (total z) ‖z‖ := by
  have h : massCost (total z) =ᵐ[mixed] fun k =>
      LateSpace.density k (LateSpace.Ambient.toModel z.val k) :=
    (LateSpace.density_ae z).mono fun _ hk => hk.symm
  refine ⟨fun k => add_nonneg (add_nonneg (mul_nonneg (p.discount_bounds k).1
    (energy_nonneg z k)) (jet_nonneg z 0 k)) (jet_nonneg z 1 k), ?_,
    (LateSpace.density.integrable _).congr h.symm, ?_⟩
  · exact StripLinearNorm.zero_slots _ _ _ _ _ _ _ _ _
      (fun t _ => LateSpace.raw_zero z t) p.ha.2 _ _
  exact (integral_congr_ae h).le

theorem jet_mass : Mass (fun k => jet z 0 k + jet z 1 k) ‖z‖ := by
  refine (total_mass z).drop (fun k => add_nonneg (jet_nonneg z 0 k) (jet_nonneg z 1 k))
    (fun k => add_le_add (le_add_of_nonneg_left (mul_nonneg (p.discount_bounds k).1
      (energy_nonneg z k))) le_rfl) ?_
  exact ((LateSpace.fi_meas z 0).fun_add (LateSpace.fi_meas z 1)).aestronglyMeasurable


theorem energy_mass : Mass (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z))
    (p.L^5 * ‖z‖) := by
  have hp := zero_lt_one.trans_le p.hL
  refine ((total_mass z).scale (show 0 ≤ p.L^5 by positivity)).drop (energy_nonneg z)
    (fun k => ?_) (LateSpace.fv_meas z).aestronglyMeasurable
  have hd : 1 ≤ p.L^5 * discount p.L p.μ |k| := by
    unfold discount
    split
    · rw [mul_inv_cancel₀ (by positivity)]
    rw [mul_one]
    exact one_le_pow₀ p.hL
  have he : discount p.L p.μ |k| * energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k ≤ total z k :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (jet_nonneg z 0 k)) (jet_nonneg z 1 k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 5))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (energy_nonneg z k) hd


private theorem slot_point {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : LateSpace.Window p) (T : LateSpace.J F →L[ℝ] Y) (k : ℝ)
    {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * ‖T (raw z k s)‖ ≤ b.d s *
    ⨆ t : p.I, Real.exp (p.ρ t * |k|) * ‖T (raw z k (max p.a t))‖ / b.d t := by
  let x := LateSpace.encode k (rep z k)
  let U (t : p.I) := Real.exp (p.ρ t * |k|) * ‖T (raw z k (max p.a t))‖ / b.d t
  have h : BddAbove (range U) := by
    refine ⟨(‖T‖ / b.lo) * ‖x‖, forall_mem_range.mpr fun t => ?_⟩
    refine le_trans ?_ (b.term T x t)
    unfold U
    rw [LateSpace.raw_eq]
    change _ ≤ ‖T (p.factor k t • rep z k t)‖ / b.d t
    rw [map_smul,norm_smul,Real.norm_of_nonneg (p.factor_pos _ _).le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _)))
      (norm_nonneg _)) (b.pos.le.trans (b.ge _))
  let t : p.I := ⟨s, p.ha.1.trans hs.1, hs.2⟩
  have hu := le_ciSup h t
  change Real.exp (p.ρ s * |k|) * ‖T (raw z k (max p.a s))‖ / b.d s ≤ _ at hu
  rw [max_eq_right hs.1] at hu
  rw [mul_comm (b.d s)]
  exact (div_le_iff₀ (b.pos.trans_le (b.ge _))).mp hu

theorem jet_point (i : Fin 2) (k : ℝ) {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * val i (raw z k s) ≤
      denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val s * jet z i k :=
  slot_point z (p.deriv i) (LateSpace.proj F i) k hs

theorem energy_point (k : ℝ) {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * GraphBounds.weightedNorm (GraphFront.phi F) (raw z k s) ≤
      weight p.T p.h p.r₀ p.ω s * energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k := by
  have h := slot_point z p.energy (LateSpace.en F) k hs
  simp only [LateSpace.en_norm] at h
  exact h

end Controls

end Gsqg.LateContraction
