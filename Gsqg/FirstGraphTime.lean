module

public import Gsqg.FirstRemainder
public import Gsqg.FirstSourceControl
public import Gsqg.FirstParity
public import Gsqg.FirstNonlinearExterior
public import Gsqg.FirstGraphInitial
public import Gsqg.FirstGraphBound
public import Gsqg.FirstExteriorContinuous

@[expose] public section

/-!
# First strip, Proposition 5.13 (v): dependence of the graph on the data

We compare two selected fixed points on the same closed ball. Changing
the data leaves the frozen selector and wave unchanged. An exterior
change is therefore measured at one common trial graph. The initial
graph is treated separately: selection leaves only a finite polynomial,
whose coefficients have lifts to vertical jets of every order.
-/

noncomputable section
namespace Gsqg.FirstGraphTime

open Set MeasureTheory Filter
open scoped ENNReal Gsqg.GraphFront Topology
open Weighted (Front both)
open VerticalJet (Jet coord)
open CriticalBand (Thin)
open CriticalWindow (critical)
open FirstMass (Admissible Source Family Scalar nm Small factor)
open FirstRemainder (Scale Space data Linear Selected data_surj data_mem data_nm)
open FirstLinear (freq coeff)
open FirstSourceControl (Matches R)
open FirstNonlinearExterior (mass)
open GraphEnergy (iota)
open Multilinear (phase norm_phase)

set_option maxHeartbeats 720000
set_option maxRecDepth 2400

variable {F : Front} {s : Scale} {α C Z U D δ : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
    {H H' : Family F → Family F} {b b' : Family F → Scalar}
    {x y : Family F}

structure Fixed (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (C Z D : ℝ)
    (H : Family F → Family F) (b : Family F → Scalar) (x : Family F) : Prop where
  source : Source s.L s.l s.m (coeff (critical ha h1 hf 0) C) Z D H b
  adm : Admissible s.L s.l s.m x
  sel : Selected s ha h1 hf (H x) (b x) x

variable (w : Linear s ha h1 hf C Z U D)
    (p : Fixed s ha h1 hf C Z D H b x) (q : Fixed s ha h1 hf C Z D H' b' y)

theorem exists_fixed (w : Linear s ha h1 hf C Z U D)
    (h : Source s.L s.l s.m (coeff (critical ha h1 hf 0) C) Z D H b) :
    ∃! x : Family F, Fixed s ha h1 hf C Z D H b x := by
  obtain ⟨x,⟨hx,hs⟩,hu⟩ := FirstRemainder.fixed w h
  exact ⟨x,⟨h,hx,hs⟩,fun y hy => hu y ⟨hy.adm,hy.sel⟩⟩

include w p q in
/-- Only the source difference at the second fixed point is needed.
The intermediate selection uses the first data at that same input. -/
theorem perturb (hδ : 0 ≤ δ) (h :
    Small s.L s.l s.m (coeff (critical ha h1 hf 0) C) Z D (H y - H' y) (b y - b' y)
      (ENNReal.ofReal δ)) :
    nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal (4/3*δ) := by
  obtain ⟨u,hu,rfl⟩ := data_surj (s := s) p.adm
  obtain ⟨v,hv,rfl⟩ := data_surj (s := s) q.adm
  obtain ⟨K,hK⟩ := FirstRemainder.operator w p.source
  have hk := hK v hv
  have hc := FirstRemainder.comparison w p.source hu hv p.sel hk
  rw [← map_sub,data_nm] at hc
  have ha' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hc
  obtain ⟨_,_,_,hm⟩ := p.source.controls _ q.adm
  obtain ⟨_,_,_,hn⟩ := q.source.controls _ q.adm
  have he := FirstRemainder.estimate w (FirstRemainder.sub w hm hn hk q.sel) h
  rw [← map_sub,data_nm] at he
  have hb' := (ENNReal.ofReal_le_ofReal_iff hδ).mp he
  rw [← map_sub,data_nm]
  apply ENNReal.ofReal_le_ofReal
  linarith only [ha',hb',norm_sub_le_norm_sub_add_norm_sub u (K v) v]

/-- Cost at a fixed scale for a change of the exterior potential in
the analytic jet norm. No scalar term is present in this difference. -/
def transfer (L : ℝ) :=
  (((L^78)⁻¹ ^ 2)⁻¹) * (2 + (L^37)⁻¹ * ((L^40)⁻¹ ^ 3 + (L^40)⁻¹ ^ 5))

theorem transfer_nonneg (L : ℝ) (hp : 0 < L) : 0 ≤ transfer L := by
  unfold transfer
  positivity

theorem transfer_le {X : s.I → ℝ → Jet (both F) 1}
    (h : mass s.m (R s.L s.l) X ≤ ENNReal.ofReal δ) :
    FirstSourceControl.budget s.L s.l s.m X 0 ≤ ENNReal.ofReal (transfer s.L * δ) := by
  have hp := s.pos
  have hs : FirstSourceControl.scalar s.L s.l s.m 0 = 0 := by
    simp [FirstSourceControl.scalar,FirstAnalyticMajorant.size,FirstAnalyticMajorant.peak]
  rw [FirstSourceControl.budget,hs,mul_zero,add_zero]
  have he := (FirstSourceControl.energy_jet s.level s.l s.m X).trans (mul_le_mul_right h 2)
  have hg (i : Fin 2) := (FirstSourceControl.graph_le s.L s.l s.m i X).trans h
  refine (mul_le_mul_right (add_le_add he (mul_le_mul_right
    (add_le_add (mul_le_mul_right (hg 0) _) (mul_le_mul_right (hg 1) _)) _)) _).trans_eq ?_
  unfold transfer
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_add,
    ENNReal.ofReal_ofNat]
  ring

def rate (C Z D L : ℝ) :=
  4/3 * (7 * StripLinearNorm.constant C Z (D/4) 1 * transfer L)

theorem constant_pos (C Z D : ℝ) : 0 < 7 * StripLinearNorm.constant C Z (D/4) 1 :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (StripLinearNorm.constant_one _ _ _ one_pos))

theorem rate_nonneg (C Z D : ℝ) (s : Scale) : 0 ≤ rate C Z D s.L :=
  mul_nonneg (by norm_num) (mul_nonneg (constant_pos C Z D).le (transfer_nonneg s.L s.pos))

include w p q in
/-- Apply the analytic estimate for the change of exterior data at one
common graph. The zero output is unrestricted by the matching condition. -/
theorem exterior {X : s.I → ℝ → Jet (both F) 1}
    (he : ∀ j : ℤ, j ≠ 0 → ∀ t : s.I, H y j t - H' y j t = X t (freq s.m j))
    (hb : b y = b' y) (hδ : 0 ≤ δ)
    (h : mass s.m (R s.L s.l) X ≤ ENNReal.ofReal δ) :
    nm s.L s.l s.m (x-y) ≤
      ENNReal.ofReal (rate (coeff (critical ha h1 hf 0) C) Z D s.L * δ) := by
  let A := coeff (critical ha h1 hf 0) C
  let B := 7 * StripLinearNorm.constant A Z (D/4) 1
  have hp : 0 < B := constant_pos A Z D
  have ht := transfer_nonneg s.L s.pos
  obtain ⟨_,_,_,hm⟩ := p.source.controls _ q.adm
  obtain ⟨_,_,_,hn⟩ := q.source.controls _ q.adm
  have hx : Matches s.L s.m X 0 (H y-H' y) (b y-b' y) :=
    ⟨he,by simp [hb],fun j hj => (hm.raw j hj).measurable.sub (hn.raw j hj).measurable,
      fun j hj => (hm.raw j hj).scalar.sub (hn.raw j hj).scalar⟩
  have hr : rate A Z D s.L * δ = 4/3 * (B * (transfer s.L * δ)) := by
    unfold rate B
    ring
  change _ ≤ ENNReal.ofReal (rate A Z D s.L * δ)
  rw [hr]
  apply perturb w p q (by positivity)
  apply FirstSourceControl.small s.level hx ENNReal.ofReal_lt_top
  rw [ENNReal.ofReal_mul hp.le]
  exact mul_le_mul_right (transfer_le (s := s) h) _

section Uniform

open FirstRemainder (encode d dp read read_apply extend_in lower Ambient)
open Mixed (first firstGrid integral_atoms)

def scale (s : Scale) := d s 0 + d s 1

theorem scale_pos (s : Scale) : 0 < scale s := add_pos (dp _ _) (dp _ _)

private theorem majorant (a : Space F s) (j : ℤ) (t : s.I) :
    ‖data F s a j t‖ ≤ scale s * ‖a.val j‖ := by
  change ‖read F s a.val j t‖ ≤ _
  rw [read_apply,extend_in _ t.property]
  let u := (encode s j F).symm (a.val j)
  have hh := lower s j u
  have he : ‖FirstRemainder.pack s j F u‖ = ‖a.val j‖ := by
    change ‖encode s j F u‖ = _
    rw [show encode s j F u = a.val j from (encode s j F).apply_symm_apply _]
  rw [he] at hh
  exact (u.norm_coe_le_norm t).trans hh

private theorem total (a : Space F s) (t : s.I) :
    Summable (fun j => ‖data F s a j t‖) ∧
      (∑' j, ‖data F s a j t‖) ≤ scale s * ‖a‖ := by
  have ha : Summable (fun j => ‖a.val j‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using a.val.memℓp.summable (by simp)
  have hm := ha.mul_left (scale s)
  have hb := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => majorant a j t) hm
  refine ⟨hb,(hb.tsum_le_tsum (fun j => majorant a j t) hm).trans_eq ?_⟩
  change _ = _ * ‖a.val‖
  rw [lp.norm_eq_tsum_rpow (by simp),tsum_mul_left]
  simp only [ENNReal.toReal_one,Real.rpow_one,div_one]

theorem coefficients (hx : Admissible s.L s.l s.m x) (t : s.I) :
    Summable (fun j => ‖x j t‖) := by
  obtain ⟨a,_,rfl⟩ := data_surj (s := s) hx
  exact (total a t).1

theorem difference (hx : Admissible s.L s.l s.m x) (hy : Admissible s.L s.l s.m y)
    (hδ : 0 ≤ δ) (h : nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal δ) (t : s.I) :
    Summable (fun j => ‖x j t - y j t‖) ∧
      (∑' j, ‖x j t-y j t‖) ≤ scale s * δ := by
  obtain ⟨a,_,rfl⟩ := data_surj (s := s) hx
  obtain ⟨b,_,rfl⟩ := data_surj (s := s) hy
  rw [← map_sub,data_nm] at h
  have ht := total (a-b) t
  rw [map_sub] at ht
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left
    ((ENNReal.ofReal_le_ofReal_iff hδ).mp h) (scale_pos _).le)⟩

def graph (s : Scale) (x : Family F) (t : s.I) (ξ : ℝ) :=
  ∑' j, phase (freq s.m j * ξ) • x j t

theorem graph_synth {X : ℝ → Jet (both F) 1} (hX : Integrable X (first s.m s.grid))
    (t : s.I) (he : ∀ j, X (freq s.m j) = x j t) (ξ : ℝ) :
    StarProduct.synth (first s.m s.grid) X ξ = graph s x t ξ := by
  have h := Push.integrable_phase (S := fun k => k) hX measurable_id ξ
  rw [StarProduct.synth,first,integral_atoms (g := firstGrid s.m s.grid) h]
  apply tsum_congr
  intro j
  simp only [phase,Mixed.firstGrid_apply,← he,freq,mul_comm Complex.I]

theorem uniform (hx : Admissible s.L s.l s.m x) (hy : Admissible s.L s.l s.m y)
    (hδ : 0 ≤ δ) (h : nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal δ) (t : s.I) (ξ : ℝ) :
    ‖graph s x t ξ - graph s y t ξ‖ ≤ scale s * δ := by
  have hs (v : Family F) (hv : Admissible s.L s.l s.m v) :
      Summable (fun j => phase (freq s.m j * ξ) • v j t) := by
    apply Summable.of_norm
    simpa only [norm_smul,norm_phase,one_mul] using coefficients hv t
  obtain ⟨hm,hb⟩ := difference hx hy hδ h t
  rw [graph,graph,← (hs x hx).tsum_sub (hs y hy)]
  simp_rw [← smul_sub]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_smul,norm_phase,one_mul] using hm
  · simpa only [norm_smul,norm_phase,one_mul] using hb

/-- Adding the same full wave at both data sets cancels exactly. -/
theorem vertical (hx : Admissible s.L s.l s.m x) (hy : Admissible s.L s.l s.m y)
    (hδ : 0 ≤ δ) (h : nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal δ)
    (t : s.I) (ξ : ℝ) (v : Jet (both F) 1) (i : Fin 2) (η : both F) :
    ‖coord (both F) 1 i (v + graph s x t ξ) η -
      coord (both F) 1 i (v + graph s y t ξ) η‖ ≤ scale s * δ := by
  rw [← sub_apply,← map_sub,add_sub_add_left_eq_sub]
  exact (VerticalJet.norm_coordCLM_le _ _ _ _ _).trans (uniform hx hy hδ h t ξ)

end Uniform

section Physical

/-- Displacement in the physical horizontal variable X. The wave is
common to all exterior data at the fixed scale. -/
def physical (s : Scale) (W : s.I → Point → ℝ) (x : Family F)
    (t : s.I) (z : Point) : ℝ :=
  W t z + (GraphEnergy.toFun F 1 (graph s x t (s.l*z.1)) z.2).re

theorem physical_eq (W : s.I → Point → ℝ) (t : s.I) (z : Point)
    {X : ℝ → Jet (both F) 1} (hX : Integrable X (Mixed.first s.m s.grid))
    (he : ∀ j, X (freq s.m j) = x j t) :
    physical s W x t z = W t z + (FirstParity.field s.grid X (s.l*z.1) z.2).re := by
  rw [physical,FirstParity.field,graph_synth hX t he]

theorem physical_le (hx : Admissible s.L s.l s.m x) (hy : Admissible s.L s.l s.m y)
    (hδ : 0 ≤ δ) (h : nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal δ)
    (W : s.I → Point → ℝ) (t : s.I) (z : Point) :
    dist (physical s W x t z) (physical s W y t z) ≤ scale s * δ := by
  rw [physical,physical,dist_add_left,Real.dist_eq,← Complex.sub_re,
    ← FirstParity.sensor_apply,← FirstParity.sensor_apply,← map_sub,FirstParity.sensor_apply]
  exact (Complex.abs_re_le_norm _).trans
    ((GraphBounds.rep_norm _ _).trans (uniform hx hy hδ h t _))

theorem physical_tendsto {I : Type*} {l : Filter I} {x : I → Family F} {d : I → ℝ}
    (hx : ∀ i, Admissible s.L s.l s.m (x i)) (hy : Admissible s.L s.l s.m y)
    (hd : ∀ i, 0 ≤ d i) (ht : Tendsto d l (𝓝 0))
    (h : ∀ i, nm s.L s.l s.m (x i-y) ≤ ENNReal.ofReal (d i))
    (W : s.I → Point → ℝ) :
    TendstoUniformly (fun i => (physical s W (x i)).uncurry) (physical s W y).uncurry l := by
  have ht' : Tendsto (fun i => scale s * d i) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (scale s)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with i hi v
  rw [dist_comm]
  exact (physical_le (hx i) hy (hd i) (h i) W v.1 v.2).trans_lt hi

end Physical

section Trace

/-- The time −L⁴⁰ is the original initial instant. -/
def start (s : Scale) : s.I := ⟨-s.T,left_mem_Icc.mpr (neg_nonpos.mpr s.time.le)⟩

theorem trace_series (hx : Admissible s.L s.l s.m x) (hy : Admissible s.L s.l s.m y)
    (W : s.I → Point → ℝ) (t : s.I) (z : Point) :
    (physical s W x t - physical s W y t) z =
      (∑' j, phase (freq s.m j*(s.l*z.1)) *
        GraphEnergy.toFun F 1 ((x-y) j t) z.2).re := by
  let a (j : ℤ) := phase (freq s.m j*(s.l*z.1))
  have hs (v : Family F) (hv : Admissible s.L s.l s.m v) :
      Summable (fun j => a j • v j t) := by
    apply Summable.of_norm
    simpa only [a,norm_smul,norm_phase,one_mul] using coefficients hv t
  rw [Pi.sub_apply,physical,physical,add_sub_add_left_eq_sub,← Complex.sub_re,
    ← FirstParity.sensor_apply,← FirstParity.sensor_apply,← map_sub,graph,graph,
    ← (hs x hx).tsum_sub (hs y hy),(FirstParity.sensor F z.2).map_tsum ((hs x hx).sub (hs y hy))]
  apply congrArg Complex.re
  apply tsum_congr
  intro j
  simp only [Pi.sub_apply,← smul_sub,map_smul,FirstParity.sensor_apply,smul_eq_mul,a]

include w p q in
theorem selected_sub :
    Selected s ha h1 hf (H x-H' y) (b x-b' y) (x-y) := by
  obtain ⟨_,_,_,hm⟩ := p.source.controls _ p.adm
  obtain ⟨_,_,_,hn⟩ := q.source.controls _ q.adm
  exact FirstRemainder.sub w hm hn p.sel q.sel

end Trace

section Initial

open LevelComparison (Bounded domain)

variable {n : ℕ} {K : ℝ}

def traceCost (s : Scale) (n : ℕ) (K : ℝ) :=
  2^n * ((1+4*s.l)^n * (K * (s.L^73)⁻¹))

include w p q in
/-- The initial difference is selected for the *difference* of the
sources. Thus its entire support consists of genuinely split modes, and
the smooth eigenfunction bounds may be applied to the difference itself. -/
theorem initial (hc : GraphEndpoint.Control ha h1 F (n+1) K) (hp : 0 ≤ K)
    (hδ : 0 ≤ δ) (h : nm s.L s.l s.m (x-y) ≤ ENNReal.ofReal δ)
    (W : s.I → Point → ℝ) :
    Bounded (domain F.ε) n (traceCost s n K * δ)
      (physical s W x (start s) - physical s W y (start s)) := by
  have hh := selected_sub w p q
  have ht : physical s W x (start s) - physical s W y (start s) =
      FirstGraphInitial.graph s.l s.T s.m (x-y) :=
    funext fun z => trace_series p.adm q.adm W (start s) z
  rw [ht,traceCost,mul_assoc,mul_assoc,mul_assoc]
  exact FirstGraphInitial.difference w.ready hh.graph hc hp s.grid hh.cont hδ h

variable {I : Type*} {l : Filter I} {d : I → ℝ}
    {a : I → Family F} {A : I → Family F → Family F} {B : I → Family F → Scalar}

include w q in
theorem initial_tendsto (hc : GraphEndpoint.Control ha h1 F (n+1) K) (hp : 0 ≤ K)
    (hfix : ∀ i, Fixed s ha h1 hf C Z D (A i) (B i) (a i))
    (hd : ∀ i, 0 ≤ d i) (ht : Tendsto d l (𝓝 0))
    (h : ∀ i, nm s.L s.l s.m (a i-y) ≤ ENNReal.ofReal (d i))
    (W : s.I → Point → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, Bounded (domain F.ε) n ε
      (physical s W (a i) (start s) - physical s W y (start s)) := by
  have hlim : Tendsto (fun i => traceCost s n K * d i) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (traceCost s n K)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi
  have hg := initial w (hfix i) q hc hp (hd i) (h i) W
  exact ⟨hg.reg,fun k hk z hz => (hg.bound k hk z hz).trans hi.le⟩

include w q in
theorem initial_profile (he : F.ε ≤ 1/10)
    (hc : GraphEndpoint.Control ha h1 F (n+2) K) (hp : 0 ≤ K)
    (hfix : ∀ i, Fixed s ha h1 hf C Z D (A i) (B i) (a i))
    (hd : ∀ i, 0 ≤ d i) (ht : Tendsto d l (𝓝 0))
    (h : ∀ i, nm s.L s.l s.m (a i-y) ≤ ENNReal.ofReal (d i))
    (W : s.I → Point → ℝ) {M : ℝ}
    (hr : Bounded (domain F.ε) (n+2) M (physical s W y (start s)))
    (hs : FirstGraphBound.Small F.ε (physical s W y (start s)))
    (hv : ∀ i, FirstGraphBound.Small F.ε (physical s W (a i) (start s)))
    (k : ℕ) (hk : k ≤ n+1) :
    TendstoUniformly (fun i => iteratedFDeriv ℝ k
        (LevelComparison.scalar (Weighted.p F) (physical s W (a i) (start s))))
      (iteratedFDeriv ℝ k (LevelComparison.scalar (Weighted.p F)
        (physical s W y (start s)))) l :=
  FirstGraphBound.uniform F he hr hs hv (initial_tendsto w q hc hp hfix hd ht h W) k hk

end Initial

section Data

open ExteriorRescaling (CellSource)
open FirstNonlinearExterior (Ball Operator)

/-- A change of the cell source affects only the composed exterior
potential. The common wave V and the other source terms J are held fixed.
The graph used for evaluation is specified on the whole lattice including
zero. The output identity is needed only away from zero. -/
def Exterior (s : Scale) (τ : ExteriorComposition.Scale α s.l s.m)
    (θ : C(s.I, CellSource)) (V : Family F) (J H : Family F → Family F) : Prop :=
  ∃ G G₁ A, Operator τ (both F) θ (R s.L s.l) G G₁ A ∧
    ∀ z, Admissible s.L s.l s.m z →
    ∃ X : Ball (both F) τ.count (R s.L s.l),
      (∀ j t, X.val t (freq s.m j) = V j t + z j t) ∧
      ∀ j : ℤ, j ≠ 0 → ∀ t : s.I, H z j t = J z j t + G X t (freq s.m j)

variable {τ : ExteriorComposition.Scale α s.l s.m}
    {θ θ' : C(s.I, CellSource)} {V : Family F} {J : Family F → Family F}

theorem radius (s : Scale) (t : s.I) : R s.L s.l t ∈ Icc 0 (s.l/16) :=
  let h := FirstAnalytic.bounds s.weight s.time t.property
  ⟨le_trans (by have := s.weight; positivity) h.1,h.2⟩

private theorem same_grid {X Y : Ball (both F) τ.count (R s.L s.l)}
    (h : ∀ j t, X.val t (freq s.m j) = Y.val t (freq s.m j)) :
    mass s.m (R s.L s.l) (X.val-Y.val) = 0 := by
  have he : ∀ j : ℤ, ∀ t, X.val t ((j:ℝ)/s.m) = Y.val t ((j:ℝ)/s.m) := h
  simp [mass,FirstAnalyticMajorant.size,FirstAnalyticMajorant.peak,he,← ofReal_norm]

def price (s : Scale) (τ : ExteriorComposition.Scale α s.l s.m)
    (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (C Z D : ℝ) :=
  rate (coeff (critical ha h1 hf 0) C) Z D s.L * FirstExteriorContinuous.cost τ

theorem price_nonneg (s : Scale) (τ : ExteriorComposition.Scale α s.l s.m)
    (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (C Z D : ℝ) :
    0 ≤ price s τ ha h1 hf C Z D :=
  mul_nonneg (rate_nonneg _ _ _ s) (FirstExteriorContinuous.cost_nonneg τ)

include w p in
/-- The data metric is the uniform distance of cell L¹ paths. Even if
the graph representatives off the grid are unrelated, the comparison
uses only the common lattice trace. -/
theorem lipschitz (q : Fixed s ha h1 hf C Z D H' b y)
    (he : F.ε ≤ 1/10) (h : Exterior s τ θ V J H) (h' : Exterior s τ θ' V J H') :
    nm s.L s.l s.m (x-y) ≤
      ENNReal.ofReal (price s τ ha h1 hf C Z D * dist θ θ') := by
  have : Nonempty s.I := ⟨start s⟩
  obtain ⟨G,G₁,A,ho,hu⟩ := h
  obtain ⟨G',G₁',A',ho',hu'⟩ := h'
  obtain ⟨X,hX,hx⟩ := hu y q.adm
  obtain ⟨Y,hY,hy⟩ := hu' y q.adm
  have hm := (FirstExteriorContinuous.data τ F he θ θ' (radius s) ho ho' X).1
  have hz := ho'.difference X Y
  rw [same_grid (τ := τ) (X := X) (Y := Y) (fun j t =>
    (hX j t).trans (hY j t).symm),mul_zero] at hz
  have hg : mass s.m (R s.L s.l) (G X-G' Y) ≤
      ENNReal.ofReal (FirstExteriorContinuous.cost τ * dist θ θ') := by
    have hh := FirstNonlinearExterior.mass_add τ.count (R s.L s.l) (G X-G' X) (G' X-G' Y)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans ((add_le_add hm hz).trans_eq (add_zero _))
  rw [price,mul_assoc]
  refine exterior w p q ?_ rfl (mul_nonneg (FirstExteriorContinuous.cost_nonneg τ) dist_nonneg) hg
  intro j hj t
  rw [hx j hj t,hy j hj t,add_sub_add_left_eq_sub]
  rfl


open LevelComparison (Bounded domain)

variable {I : Type*} {l : Filter I} {a : I → Family F} {A : I → Family F → Family F}
  {θₙ : I → C(s.I, CellSource)}

include w q in
/-- At fixed scale the same data variation controls the graph globally
on the entire time interval and the initial value in each finite order.
The constant in the latter estimate may depend on the order. -/
theorem stability
    (he : F.ε ≤ 1/10) (h' : Exterior s τ θ' V J H')
    (hfix : ∀ i, Fixed s ha h1 hf C Z D (A i) b' (a i))
    (hop : ∀ i, Exterior s τ (θₙ i) V J (A i))
    (ht : Tendsto θₙ l (𝓝 θ')) (W : s.I → Point → ℝ) :
    TendstoUniformly (fun i => (physical s W (a i)).uncurry)
        (physical s W y).uncurry l ∧
      ∀ n K, GraphEndpoint.Control ha h1 F (n+1) K → 0 ≤ K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Bounded (domain F.ε) n ε
        (physical s W (a i) (start s) - physical s W y (start s)) := by
  let d := fun i => price s τ ha h1 hf C Z D * dist (θₙ i) θ'
  have hd (i) : 0 ≤ d i := mul_nonneg (price_nonneg _ _ _ _ _ _ _ _) dist_nonneg
  have hlim : Tendsto d l (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      (ht.dist (tendsto_const_nhds (x := θ'))).const_mul (price s τ ha h1 hf C Z D)
  have hh i := lipschitz w (hfix i) q he (hop i) h'
  exact ⟨physical_tendsto (fun i => (hfix i).adm) q.adm hd hlim hh W,
    fun _ _ hc hp => initial_tendsto w q hc hp hfix hd hlim hh W⟩

/-- One thickness choice before the scale suffices for convergence at
all orders. Existence and identification of the nonlinear source are
kept separate from the dependence on that source. -/
theorem uniform_orders (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∀ F : Front, F.ε ≤ e → ∀ hf : Thin α F, ∀ s : Scale, ∀ C Z U D,
    Linear s ha h1 hf C Z U D →
    ∀ (τ : ExteriorComposition.Scale α s.l s.m) (V : Family F) (J : Family F → Family F)
      (b : Family F → Scalar) (H : Family F → Family F) (x : Family F)
      (θ : C(s.I,CellSource)), Fixed s ha h1 hf C Z D H b x → Exterior s τ θ V J H →
    ∀ (A : I → Family F → Family F) (a : I → Family F) (θₙ : I → C(s.I,CellSource)),
    (∀ i, Fixed s ha h1 hf C Z D (A i) b (a i)) →
    (∀ i, Exterior s τ (θₙ i) V J (A i)) →
    Tendsto θₙ l (𝓝 θ) → ∀ W : s.I → Point → ℝ,
    TendstoUniformly (fun i => (physical s W (a i)).uncurry)
        (physical s W x).uncurry l ∧
      ∀ n, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Bounded (domain F.ε) n ε
        (physical s W (a i) (start s) - physical s W x (start s)) := by
  obtain ⟨e,he,hc⟩ := GraphEndpoint.uniform ha h1
  refine ⟨min e (1/10),lt_min he (by norm_num),?_⟩
  intro F hF hf s C Z U D w τ V J b H x θ hx ho A a θₙ hfix hop ht W
  have h := stability w hx (le_min_iff.mp hF).2 ho hfix hop ht W
  refine ⟨h.1,fun n => ?_⟩
  obtain ⟨K,hK,hk⟩ := hc F (le_min_iff.mp hF).1 (n+1)
  exact h.2 n K (hk K le_rfl) hK.le


theorem physical_initial (hx : Admissible s.L s.l s.m x) (W : s.I → Point → ℝ) :
    physical s W x (start s) = W (start s) + FirstGraphInitial.graph s.l s.T s.m x := by
  have hz : physical s W (0 : Family F) (start s) = W (start s) := by
    funext z
    simp [physical,graph,GraphEnergy.toFun,VerticalJet.rep_zero]
  have hh : physical s W x (start s) - physical s W (0 : Family F) (start s) =
      FirstGraphInitial.graph s.l s.T s.m (x-0) :=
    funext fun z => trace_series hx (FirstSourceControl.zero_mem _ _ _) W (start s) z
  rw [hz,sub_zero] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

section Derivatives
variable {n : ℕ} {K : ℝ}

include w p in
theorem initial_regular (hc : GraphEndpoint.Control ha h1 F (n+1) K) (hp : 0 ≤ K)
    (W : s.I → Point → ℝ) (hW : ContDiffOn ℝ n (W (start s)) (domain F.ε)) :
    ContDiffOn ℝ n (physical s W x (start s)) (domain F.ε) := by
  rw [physical_initial p.adm]
  exact hW.add (FirstGraphInitial.difference w.ready p.sel.graph hc hp s.grid p.adm.cont
    (FirstRemainder.ball_pos s).le p.adm.ball).reg

include w q in
/-- In the initial graph estimate all derivatives are the within-set
derivatives on the two closed bands, including their endpoints. -/
theorem initial_derivatives (he : F.ε ≤ 1/10) (h' : Exterior s τ θ' V J H')
    (hfix : ∀ i, Fixed s ha h1 hf C Z D (A i) b' (a i))
    (hop : ∀ i, Exterior s τ (θₙ i) V J (A i))
    (ht : Tendsto θₙ l (𝓝 θ')) (W : s.I → Point → ℝ)
    (hc : GraphEndpoint.Control ha h1 F (n+1) K) (hp : 0 ≤ K)
    (hW : ContDiffOn ℝ n (W (start s)) (domain F.ε)) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ n
        (physical s W (a i) (start s)) (domain F.ε))
      (iteratedFDerivWithin ℝ n (physical s W y (start s)) (domain F.ε)) l (domain F.ε) := by
  have hh := (stability w q he h' hfix hop ht W).2 n K hc hp
  have hu : UniqueDiffOn ℝ (domain F.ε) := uniqueDiffOn_univ.prod (LevelGraph.unique_bands F.small.1)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hh (ε/2) (half_pos hε)] with i hi z hz
  have hb := hi.bound n le_rfl z hz
  rw [iteratedFDerivWithin_sub_apply
    (initial_regular w (hfix i) hc hp W hW _ hz)
    (initial_regular w q hc hp W hW _ hz) hu hz,← dist_eq_norm,dist_comm] at hb
  exact hb.trans_lt (half_lt_self hε)

end Derivatives
end Data
end Gsqg.FirstGraphTime
