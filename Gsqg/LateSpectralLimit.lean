module

public import Gsqg.EarlyUniform
public import Gsqg.LateSynthesis
public import Gsqg.LateSelectorBound
public import Gsqg.LateSelectorLimit
public import Gsqg.LateParameters
public import Gsqg.FixedPointLimit

@[expose] public section

/-!
# §5.11, Step 3(c). Continuity of the selected correction

The ambient comparison norm is L¹ of the uniform path norm on the entire
fixed time interval. Only the starting time and the subspace of paths
constant before that time vary. Frequency cutoffs are taken for the mixed
measure, including the atomic spectrum.
-/
noncomputable section
namespace Gsqg.LateSpectralLimit
open Set MeasureTheory Filter Topology
open scoped Gsqg.GraphFront NNReal
open Weighted (Front)
open LateSpace (Params Space rep)
open Mixed (mixed)
open LateContraction (ball)
open LateSynthesis (U radiusOK major)
open FixedPointLimit (Ball)

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

section Local

variable {E : Type*} [NormedAddCommGroup E]

def cut (j : ℕ) := Icc (-(j:ℝ)) (j:ℝ)

structure Local (v : ℝ → E) (w : ℕ → ℝ → E) : Prop where
  member : ∀ j, IntegrableOn v (cut j) mixed
  members : ∀ n j, IntegrableOn (w n) (cut j) mixed
  tendsto : ∀ j, Tendsto (fun n => ∫ k in cut j, ‖v k - w n k‖ ∂mixed) atTop (𝓝 0)

variable {v v' : ℝ → E} {w w' : ℕ → ℝ → E}

theorem Local.of_global (hv : Integrable v mixed) (hw : ∀ n, Integrable (w n) mixed)
    (h : Tendsto (fun n => ∫ k, ‖v k - w n k‖ ∂mixed) atTop (𝓝 0)) : Local v w where
  member _ := hv.integrableOn
  members n _ := (hw n).integrableOn
  tendsto _ := squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => setIntegral_le_integral (hv.sub (hw n)).norm
      (ae_of_all _ fun _ => norm_nonneg _)) h

theorem Local.of_L1 {u : ℝ →₁[mixed] E} {un : ℕ → ℝ →₁[mixed] E}
    (h : Tendsto un atTop (𝓝 u)) : Local (fun k => u k) (fun n k => un n k) := by
  refine Local.of_global (L1.integrable_coeFn u) (fun n => L1.integrable_coeFn (un n)) ?_
  have he (n : ℕ) : (∫ k, ‖u k - un n k‖ ∂mixed) = dist (un n) u := by
    rw [dist_comm,dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (un n)] with k hk
    rw [hk,Pi.sub_apply]
  simp_rw [he]
  exact tendsto_iff_dist_tendsto_zero.mp h

theorem Local.add (h : Local v w) (h' : Local v' w') :
    Local (v+v') (fun n => w n + w' n) where
  member j := (h.member j).add (h'.member j)
  members n j := (h.members n j).add (h'.members n j)
  tendsto j := by
    have he := (h.tendsto j).add (h'.tendsto j)
    rw [add_zero] at he
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ he
    intro n
    have hi := ((h.member j).sub (h.members n j)).norm
    have hi' := ((h'.member j).sub (h'.members n j)).norm
    refine le_trans ?_ (integral_add hi hi').le
    refine integral_mono (((h.member j).add (h'.member j)).sub
      ((h.members n j).add (h'.members n j))).norm (hi.add hi') ?_
    intro k
    simp only [Pi.add_apply,Pi.sub_apply,add_sub_add_comm]
    exact norm_add_le _ _

theorem Local.congr (h : Local v w) (hv : v =ᵐ[mixed] v') (hw : ∀ n, w n =ᵐ[mixed] w' n) :
    Local v' w' where
  member j := (h.member j).congr (ae_restrict_of_ae hv)
  members n j := (h.members n j).congr (ae_restrict_of_ae (hw n))
  tendsto j := (h.tendsto j).congr' (Eventually.of_forall fun n => integral_congr_ae
    (ae_restrict_of_ae (by filter_upwards [hv,hw n] with k hk hl; rw [hk,hl])))

end Local

variable {F : Front} {p : Params}

/-- Change only the physical start, without transporting the ambient space. -/
abbrev moved (p : Params) (a : p.I) : Params := { p with a := a.val, ha := a.property }

abbrev Disc (F : Front) (p : Params) := Ball (Space F p) (ball p.Q)
abbrev Ambient (F : Front) (p : Params) := ℝ →₁[mixed] LateSpace.Path F p

def embed (z : Space F p) : Ambient F p :=
  (LateSpace.rep_integrable z).toL1 (rep z)

theorem embed_ae (z : Space F p) : embed z =ᵐ[mixed] rep z :=
  (LateSpace.rep_integrable z).coeFn_toL1

theorem embed_dist (u v : Space F p) :
    dist (embed u) (embed v) = ∫ k, ‖rep u k - rep v k‖ ∂mixed := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (embed u) (embed v),embed_ae u,embed_ae v] with k h hu hv
  rw [h,Pi.sub_apply,hu,hv]

theorem embed_zero : embed (0 : Space F p) = 0 := by
  apply Lp.ext
  refine (embed_ae (0 : Space F p)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero (LateSpace.Path F p) 1 mixed).symm
  have hh := LateContraction.rep_sub (0 : Space F p) 0
  simp only [sub_self] at hh
  exact hh

theorem embed_lipschitz :
    LipschitzWith (LateSpace.bot p).toNNReal (fun z : Disc F p => embed z.val) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [Real.coe_toNNReal _ (LateSpace.bot_pos p).le,embed_dist,Subtype.dist_eq,dist_eq_norm]
  exact LateSpace.rep_distance _ _

theorem exponential (z : Space F p) {r : ℝ} (hr : radiusOK p r) (k : ℝ) :
    Real.exp (r * |k|) * ‖rep z k‖ ≤ major z k := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr ?_
  intro t
  rw [le_div_iff₀' (Real.exp_pos _)]
  have ht : Real.exp (r * |k|) ≤ p.factor k t := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hr.2 t) (abs_nonneg k))).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg k))
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by
    rw [← Real.norm_of_nonneg (p.factor_pos k t).le,← norm_smul]
    exact (LateSpace.encode k (rep z k)).norm_coe_le_norm t)

theorem major_bound (z : Disc F p) :
    (∫ k, major z.val k ∂mixed) ≤ LateSpace.bot p * ball p.Q :=
  (LateSynthesis.major_mass _).trans (mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp z.property) (LateSpace.bot_pos p).le)


def includePath {a : p.I} (z : Space F (moved p a)) : Ambient F p := embed (p := moved p a) z

theorem distance {a b : p.I} (u : Space F (moved p a)) (v : Space F (moved p b)) :
    dist (includePath u) (includePath v) = ∫ k, ‖rep u k - rep v k‖ ∂mixed := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (includePath u) (includePath v),embed_ae u,embed_ae v] with k h hu hv
  rw [h,Pi.sub_apply,includePath,hu,includePath,hv]

theorem wiener {a b : p.I} (u : Disc F (moved p a)) (v : Disc F (moved p b))
    {r : ℝ} (hr : radiusOK p r) :
    let D := fun k => ‖rep u.val k - rep v.val k‖
    Integrable (fun k => Real.exp (r * |k|) * D k) mixed ∧
      (∫ k, Real.exp (r * |k|) * D k ∂mixed) ≤
        LateSpace.bot p * ball p.Q + LateSpace.bot p * ball p.Q := by
  intro D
  have hu := LateSynthesis.major_integrable u.val
  have hv := LateSynthesis.major_integrable v.val
  have hbound (k : ℝ) : Real.exp (r * |k|) * D k ≤ (major u.val + major v.val) k := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (exponential u.val hr k) (exponential v.val hr k)
  have hi : Integrable (fun k => Real.exp (r * |k|) * D k) mixed := by
    refine (hu.add hv).mono' ?_ (ae_of_all _ ?_)
    · have hm : Continuous (fun k : ℝ => Real.exp (r * |k|)) := by fun_prop
      exact hm.aestronglyMeasurable.mul
        ((LateSpace.rep_meas u.val).sub (LateSpace.rep_meas v.val)).norm
    · intro k
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact hbound k
  refine ⟨hi,(integral_mono hi (hu.add hv) hbound).trans ?_⟩
  simp only [Pi.add_apply,integral_add hu hv]
  exact add_le_add (major_bound u) (major_bound v)

section Limit

variable {E : Type*} [NormedAddCommGroup E]
    {H : Type*} [NormedAddCommGroup H]
    {v : ℝ → E} {w : ℕ → ℝ → E} {z : ℝ → H} {y : ℕ → ℝ → H}
    {a : ℕ → p.I} {b : p.I} {x : Disc F (moved p b)}
    {xn : ∀ n, Disc F (moved p (a n))}

def err (v : ℝ → E) (w : ℕ → ℝ → E) (z : ℝ → H) (y : ℕ → ℝ → H) (n : ℕ) (k : ℝ) :=
  ‖v k - w n k‖ + ‖z k - y n k‖

/-- A local majorant for each cutoff, and almost-everywhere continuity
along subsequences at the frequencies where the input error vanishes. -/
theorem selection {r : ℝ} (hr : radiusOK p r) (hv : Local v w) (hz : Local z y)
    {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j)
    (hb : ∀ j, ∀ᵐ k ∂mixed.restrict (cut j), ‖rep x.val k‖ ≤ K j * (‖v k‖ + ‖z k‖))
    (hbn : ∀ n j, ∀ᵐ k ∂mixed.restrict (cut j),
      ‖rep (xn n).val k‖ ≤ K j * (‖w n k‖ + ‖y n k‖))
    (hsel : ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => err v w z y (σ i) k) atTop (𝓝 0) →
      Tendsto (fun i => rep (p := moved p (a (σ i))) (xn (σ i)).val k) atTop (𝓝 (rep x.val k))) :
    Tendsto (fun n => includePath (xn n).val) atTop (𝓝 (includePath x.val)) := by
  let D := fun n k => ‖rep x.val k - rep (xn n).val k‖
  have he (n : ℕ) : dist (includePath (xn n).val) (includePath x.val) = ∫ k, D n k ∂mixed :=
    (dist_comm _ _).trans (distance _ _)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  refine FixedPointLimit.tendsto_selected_frequencies
    (M := fun k => 2 * (‖v k‖ + ‖z k‖)) (R := err v w z y) hr.1
    (fun n => ((LateSpace.rep_integrable x.val).sub (LateSpace.rep_integrable (xn n).val)).norm)
    (fun _ => ae_of_all _ fun _ => norm_nonneg _) (fun n => (wiener x (xn n) hr).1)
    (fun n => (wiener x (xn n) hr).2)
    (fun j => (((hv.member j).norm).add (hz.member j).norm).const_mul _)
    (ae_of_all _ fun k => by positivity) ?_ ?_ ?_ hK ?_ ?_
  · exact fun j n => (((hv.member j).sub (hv.members n j)).norm).add
      ((hz.member j).sub (hz.members n j)).norm
  · exact fun _ => ae_of_all _ (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro j
    have ht := (hv.tendsto j).add (hz.tendsto j)
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (integral_add ((hv.member j).sub (hv.members n j)).norm
      ((hz.member j).sub (hz.members n j)).norm).symm
  · intro j n
    filter_upwards [hb j,hbn n j] with k hk hl
    refine (norm_sub_le _ _).trans ((add_le_add hk hl).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hK j)
    unfold err
    have ru := norm_sub_le (v k) (v k - w n k)
    have rz := norm_sub_le (z k) (z k - y n k)
    rw [sub_sub_cancel] at ru rz
    linarith only [ru,rz]
  · filter_upwards [hsel] with k hk σ hσ he'
    simpa [D] using (tendsto_const_nhds (x := rep x.val k) |>.sub (hk σ hσ he')).norm

end Limit

section Sources

open GraphDuhamel (constant)
open LateSelection (Problem Source)

abbrev Regular (F : Front) (p : Params) := ℝ → LateSpace.Path F p
abbrev Scalar (p : Params) := ℝ → C(p.I, ℂ)

/-- Weight the scalar, leaving its value at the origin immaterial. -/
def tag (z : Scalar p) : Scalar p := fun k => min 1 |k| • z k

theorem tag_norm (z : Scalar p) (k : ℝ) : ‖tag z k‖ = min 1 |k| * ‖z k‖ := by
  rw [tag,norm_smul,Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]

theorem tag_sub (z y : Scalar p) (k : ℝ) :
    ‖tag z k - tag y k‖ = min 1 |k| * ‖z k - y k‖ := by
  rw [tag,tag,← smul_sub (min 1 |k|) (z k) (y k),norm_smul,Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]

def Split (p : Params) (f : Source F) (v : Regular F p) (z : Scalar p) : Prop :=
  ∀ᵐ k ∂mixed, k ≠ 0 → ∀ r : p.I,
    f k (max p.a r) = v k r + constant F (z k r)

theorem Split.continuous {f : Source F} {v : Regular F p} {z : Scalar p}
    (h : Split p f v z) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (f k) (Icc p.a 0) := by
  filter_upwards [h] with k hk hn
  let θ : Icc p.a (0:ℝ) → p.I := fun t => ⟨t,Icc_subset_Icc_left p.ha.1 t.property⟩
  have hc : Continuous θ := continuous_subtypeVal.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (((v k).continuous.add ((constant F).continuous.comp (z k).continuous)).comp hc).congr ?_
  intro t
  exact ((show f k t = _ from (congrArg (f k) (max_eq_right t.property.1)).symm.trans
    (hk hn (θ t)))).symm

variable {v : Regular F p} {w : ℕ → Regular F p}
    {z : Scalar p} {y : ℕ → Scalar p} {a : ℕ → p.I} {b : p.I}
    {f : Source F} {g : ℕ → Source F}

theorem weighted_error (v w : LateSpace.Path F p) (z y : C(p.I,ℂ))
    (k : ℝ) (r : p.I) :
    min 1 |k| * dist (v r + constant F (z r)) (w r + constant F (y r)) ≤
      ‖v-w‖ + min 1 |k| * ‖z-y‖ := by
  have hn : 0 ≤ min 1 |k| := le_min zero_le_one (abs_nonneg _)
  rw [dist_eq_norm,add_sub_add_comm,← map_sub]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn).trans ?_
  rw [mul_add,GraphDuhamel.constant_norm]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
    ((v-w).norm_coe_le_norm r))
    (mul_le_mul_of_nonneg_left ((z-y).norm_coe_le_norm r) hn)

theorem extended
    (hf : Split (moved p b) f v z)
    (hg : ∀ n, Split (moved p (a n)) (g n) (w n) (y n)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ σ : ℕ → ℕ,
      Tendsto (fun i => err v w (tag z) (fun n => tag (y n)) (σ i) k) atTop (𝓝 0) →
      TendstoUniformlyOn (fun i r => g (σ i) k (max (a (σ i)).val r))
        (fun r => f k (max b.val r)) atTop p.I := by
  filter_upwards [hf,ae_all_iff.mpr hg] with k hf hg hk σ ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp := lt_min zero_lt_one (abs_pos.mpr hk)
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hp hε))] with i hi r hr
  have hw := weighted_error (v k) (w (σ i) k) (z k) (y (σ i) k) k ⟨r,hr⟩
  unfold err at hi
  rw [tag_sub] at hi
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [hf hk ⟨r,hr⟩,hg (σ i) hk ⟨r,hr⟩]
  exact hw.trans_lt hi

end Sources

section Iteration
open LateContraction (Selected Small cost)
open Function (IsFixedPt)

/-- Lift the actual a.e. selected rows to a map on each closed ball.
There is no need to define the selector outside the ball. -/
structure Iteration (κ : Space F p → ℝ → LateSpace.Path F p) where
  step : Disc F p → Disc F p
  rows : ∀ z, rep (step z).val =ᵐ[mixed] κ z.val
  contracts : ContractingWith (1/4) step

variable {κ : Space F p → ℝ → LateSpace.Path F p}

theorem Iteration.fixed (d : Iteration κ) (z : Disc F p)
    (hz : rep z.val =ᵐ[mixed] κ z.val) : IsFixedPt d.step z :=
  Subtype.ext (LateContraction.rep_inj ((d.rows z).trans hz.symm))

theorem ball_nonneg (p : Params) : 0 ≤ ball p.Q :=
  Real.rpow_nonneg (zero_le_one.trans p.w.large) _

def centre (F : Front) (p : Params) : Disc F p :=
  ⟨0,Metric.mem_closedBall_self (ball_nonneg p)⟩

theorem iteration {C Z D b l c₀ A : ℝ} {n : ℕ}
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hμ : p.μ = (p.L^40)⁻¹)
    (hT : p.T = c₀*p.L/(l*p.μ)) (hr : p.r₀ = (p.L^78)⁻¹)
    (s : Small p.L p.Q A (cost C Z D b) n) (e : Selected p C Z D A n κ) :
    Nonempty (Iteration κ) := by
  classical
  have h : ∀ u, ∃ z, ‖u‖ ≤ ball p.Q → rep z =ᵐ[mixed] κ u := by
    intro u
    by_cases hu : ‖u‖ ≤ ball p.Q
    · obtain ⟨z,hz⟩ := e.lift hc hb hl hZ hA hμ hT hr s.size u hu
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose K hk using h
  have e' := e.induced hk
  have m := LateContraction.model F p
  rw [hT,hμ,hr] at m e'
  obtain ⟨h₀,hK⟩ := LateContraction.contraction hc hb hl hZ hA p.ha.2 p.w.omega s m e'
  have hm (x : Disc F p) : K x.val ∈ Metric.closedBall 0 (ball p.Q) := by
    have hx := mem_closedBall_zero_iff.mp x.property
    have hu := hK x.val 0 hx (norm_zero.trans_le (ball_nonneg p))
    rw [sub_zero] at hu
    have ht := norm_add_le (K x.val - K 0) (K 0)
    rw [sub_add_cancel] at ht
    exact mem_closedBall_zero_iff.mpr (by linarith only [ht,hu,h₀,hx,ball_nonneg p])
  refine ⟨⟨fun x => ⟨K x.val,hm x⟩,fun x => hk x.val (mem_closedBall_zero_iff.mp x.property),
    by norm_num,LipschitzWith.of_dist_le_mul ?_⟩⟩
  intro x y
  change dist (K x.val) (K y.val) ≤ ((1/4 : ℝ≥0):ℝ) * dist x.val y.val
  rw [dist_eq_norm,dist_eq_norm]
  push_cast
  linarith only [hK x.val y.val (mem_closedBall_zero_iff.mp x.property)
    (mem_closedBall_zero_iff.mp y.property)]

end Iteration

section Family

variable {X : Type*} {a : X → p.I}
    {κ : ∀ x, Space F (moved p (a x)) → Regular F (moved p (a x))}
    {z : ∀ x, Disc F (moved p (a x))}

def spectrum (a : X → p.I) (z : ∀ x, Disc F (moved p (a x))) :
    X → EarlySpectral.Fourier p.Q F.ε := fun x => U (p := moved p (a x)) (z x).val

/-- The L¹ convergence in the comparison space is exactly the primed
convergence of the reindexed Fourier paths in the physical graph. -/
theorem primed_iff {x : X} {u : ℕ → X} :
    EarlySpectral.Primed (spectrum a z) x u ↔
      Tendsto (fun n => includePath (z (u n)).val) atTop (𝓝 (includePath (z x).val)) := by
  rw [EarlySpectral.Primed]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  have he (n : ℕ) : dist (includePath (z (u n)).val) (includePath (z x).val) =
      ∫ k, ‖spectrum a z x k - spectrum a z (u n) k‖ ∂mixed := by
    rw [dist_comm,distance]
    exact (LateSynthesis.distance_eq _ _).symm
  simp_rw [he]

/-- Lemma 5.12 for the same selected fixed points. Comparison of the
one-step images is required only on the individual closed balls. -/
theorem fixed (d : ∀ x, Iteration (κ x))
    (h : ∀ x, rep (z x).val =ᵐ[mixed] κ x (z x).val)
    {x : X} {u : ℕ → X}
    (hc : ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
      Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
      Tendsto (fun n => includePath ((d (u n)).step (w n)).val) atTop
        (𝓝 (includePath ((d x).step v).val))) :
    EarlySpectral.Primed (spectrum a z) x u := by
  let e : Option ℕ → X := fun i => i.elim x u
  let P := fun i => moved p (a (e i))
  let j : ∀ i, Disc F (P i) → Ambient F p := fun _ v => includePath v.val
  have hj (i) : LipschitzWith (LateSpace.bot p).toNNReal (j i) := embed_lipschitz
  have hstart (i) : j i (centre F (P i)) = 0 := embed_zero (p := P i)
  refine primed_iff.mpr (FixedPointLimit.tendsto_fixedPoints
    (X := fun i => Disc F (P i)) (R := ball p.Q) j hj (fun i => (d (e i)).step)
    (fun i => (d (e i)).contracts) (fun i => z (e i)) (fun i => centre F (P i))
    (fun i => (d (e i)).fixed _ (h _)) ?_ ?_ hc)
  · intro i
    exact Metric.mem_closedBall.mp (z (e i)).property
  · simp_rw [hstart]
    exact tendsto_const_nhds

end Family

section Selected
open LateSelectorBound (K K_congr bound K_nonneg)
open LateSelection (Problem Scale Source)

variable {v : Regular F p} {w : ℕ → Regular F p}
    {z : Scalar p} {y : ℕ → Scalar p} {a : ℕ → p.I} {b : p.I}
    {f : Source F} {g : ℕ → Source F}
    {Z C A lo c₀ : ℝ}
    {S : Problem F (moved p b)} {Sn : ∀ n, Problem F (moved p (a n))}
    {x : Disc F (moved p b)} {xn : ∀ n, Disc F (moved p (a n))}

/-- The required local bound is obtained from Lemma 5.7, including its
two jet slots, for the strip in each datum. -/
theorem row_bound (d : Scale S Z C A lo c₀)
    (hr : LateSelection.Regular (moved p b) f)
    (hf : Split (moved p b) f v z) (he : rep x.val =ᵐ[mixed] S.result f)
    (j : ℕ) : ∀ᵐ k ∂mixed.restrict (cut j), ‖rep x.val k‖ ≤
      K S Z C A lo j * (‖v k‖ + ‖tag z k‖) := by
  filter_upwards [ae_restrict_of_ae he,bound d hr hf j] with k he hb
  rw [he,tag_norm]
  exact hb

/-- A mixed L¹ limit of the split sources, and stability of selection
at individual frequencies, imply a global primed limit. The output
at the zero atom is handled directly. -/
theorem selected {r : ℝ} (hr : radiusOK p r)
    (d : Scale S Z C A lo c₀) (dn : ∀ n, Scale (Sn n) Z C A lo c₀)
    (hα : ∀ n, (Sn n).α = S.α) (hΛ : ∀ n, (Sn n).Λ = S.Λ)
    (hf : Split (moved p b) f v z)
    (hg : ∀ n, Split (moved p (a n)) (g n) (w n) (y n))
    (hfr : LateSelection.Regular (moved p b) f)
    (hgr : ∀ n, LateSelection.Regular (moved p (a n)) (g n))
    (hv : Local v w) (hz : Local (tag z) (fun n => tag (y n)))
    (he : rep x.val =ᵐ[mixed] S.result f)
    (hen : ∀ n, rep (xn n).val =ᵐ[mixed] (Sn n).result (g n))
    (hsel : ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      TendstoUniformlyOn (fun i r => g (σ i) k (max (a (σ i)).val r))
        (fun r => f k (max b.val r)) atTop p.I →
      Tendsto (fun i => (Sn (σ i)).result (g (σ i)) k) atTop (𝓝 (S.result f k))) :
    Tendsto (fun n => includePath (xn n).val) atTop (𝓝 (includePath x.val)) := by
  refine selection hr hv hz (K_nonneg d) (row_bound d hfr hf he) ?_ ?_
  · intro n j
    have hk : K (Sn n) Z C A lo = K S Z C A lo :=
      K_congr rfl rfl rfl rfl rfl rfl rfl (hα n) (hΛ n)
    rw [← hk]
    exact row_bound (dn n) (hgr n) (hg n) (hen n) j
  · filter_upwards [hsel,he,ae_all_iff.mpr hen,extended hf hg] with k hs he hen ht σ hσ h
    rw [he]
    by_cases hk : k = 0
    · subst k
      simp_rw [hen,Problem.zero]
      exact tendsto_const_nhds
    exact (hs σ hσ (ht hk σ h)).congr' (Eventually.of_forall fun i => (hen (σ i)).symm)

end Selected

section Part

/-- The properties needed to add one output to the remaining three in
the physical graph. -/
structure Output {X : Type*} [TopologicalSpace X] {Q e : ℝ}
    (start : X → ℝ) (Y : X → EarlySpectral.Fourier Q e) : Prop where
  integrable : ∀ x, Integrable (Y x) mixed
  extension : ∀ x, ∀ᵐ k ∂mixed, ∀ r t : EarlySpectral.Scale Q,
    r.val ≤ t.val → t.val = start x → Y x k r = Y x k t
  limit : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → EarlySpectral.Primed Y x u

theorem output {X : Type*} [TopologicalSpace X] {a : X → p.I}
    {z : ∀ x, Disc F (moved p (a x))}
    (h : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) →
      EarlySpectral.Primed (spectrum a z) x u) :
    Output (fun x => (a x).val) (spectrum a z) :=
  ⟨fun x => LateSynthesis.integrable (z x).val,
    fun x => LateSynthesis.extension (z x).val,h⟩

def changeQ {X : Type*} {Q Q' e : ℝ} (h : Q = Q')
    (Y : X → EarlySpectral.Fourier Q e) : X → EarlySpectral.Fourier Q' e :=
  h ▸ Y

theorem Output.change {X : Type*} [TopologicalSpace X] {Q Q' e : ℝ}
    {start : X → ℝ} {Y : X → EarlySpectral.Fourier Q e}
    (h : Output start Y) (hr : Q = Q') : Output start (changeQ hr Y) := by
  subst Q'
  exact h

open StripSpace StripSpace.Parameters StripSource StripMap FirstStretch
  MovingFrame EarlyKernel ComparisonAssembly Scales Outer

variable {d : Parameters} {γ c C τ c₀ lo hi CV Cw : ℝ}
    {v : Family d.enlarge (time (d.L 0))}
    {ha : 0 < d.α} {hu : d.α < 1} {hd : StripData.Conclusions d.enlarge}
    {n m : ℕ} {s : Stage (a := d) v ha hu hd c C τ n}
    {I : Inputs s γ GevreyBump.ρ CV Cw} {k : ComparisonGeneral.Constants}

theorem Output.part (P : Profiles I F k m c₀ lo hi)
    {q : ℝ} {start : d.enlarge.space → ℝ} {Y : d.enlarge.space → EarlySpectral.Fourier q F.ε}
    (h : Output start Y) (hq : q = Q (d.L 0) (n+1))
    (hs : ∀ x, start x = TimeChange.clock (time (d.L 0)) (EarlyUniform.rate s x)
      (P.clock.joining x)) :
    EarlyUniform.Part P (changeQ hq Y) := by
  have hh := h.change hq
  refine ⟨hh.integrable,?_,hh.limit⟩
  intro x
  rw [← hs x]
  exact hh.extension x

end Part

section Physical
open LateSelection (Problem Scale Source Input)

variable {Z C A lo c₀ B : ℝ}

/-- Data for one application of the selector on the whole closed ball.
The source is the same one used by Proposition 5.9. Its split is only
read at nonzero output frequencies. -/
structure Strip (F : Front) (p : Params) (Z C A lo c₀ B : ℝ) where
  S : Problem F p
  scale : Scale S Z C A lo c₀
  f : Space F p → Source F
  estimates : LateSourceAggregate.Estimates p S.lam B f
  nonneg : 0 ≤ B
  input : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u)
  small : LateContraction.Small p.L p.Q B (Scale.cost S A C Z lo) (Scale.powerCost S)
  reg : Disc F p → Regular F p
  scalar : Disc F p → Scalar p
  split : ∀ z, Split p (f z.val) (reg z) (scalar z)

namespace Strip
variable (d : Strip F p Z C A lo c₀ B)

theorem regular (z : Disc F p) : LateSelection.Regular p (d.f z.val) := by
  have h := mem_closedBall_zero_iff.mp z.property
  exact LateSelection.regular d.S d.estimates z.val h (d.input _ h)

def iterate : Iteration (fun u => d.S.result (d.f u)) :=
  Classical.choice (iteration d.scale.time d.scale.low d.scale.lower d.scale.rate d.nonneg
    d.scale.mu (by rw [d.scale.duration,d.scale.stretch]) d.scale.initial d.small
    (d.scale.selected d.estimates d.input))

def Solves (z : Disc F p) : Prop := rep z.val =ᵐ[mixed] d.S.result (d.f z.val)

theorem exists_unique : ∃! z, d.Solves z := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := d.scale.fixed d.estimates d.nonneg d.input d.small
  exact ⟨⟨z,mem_closedBall_zero_iff.mpr hz⟩,he,fun y hy =>
    Subtype.ext (hu y.val ⟨mem_closedBall_zero_iff.mp y.property,hy⟩)⟩

/-- The actual correction, unique as a Fourier class. -/
def solution : Disc F p := d.exists_unique.exists.choose

theorem solves : d.Solves d.solution := d.exists_unique.exists.choose_spec

end Strip
end Physical

section Steps
open LateSelectorLimit (Moving transfer)
variable {X : Type*} {a : X → p.I} {Z C A lo c₀ B : ℝ}
  (d : ∀ x, Strip F (moved p (a x)) Z C A lo c₀ B)

/-- Step 3(b). The analytic ball may change with the datum, and the
input convergence is measured in the unweighted physical path norm. -/
def Sources (x : X) (u : ℕ → X) : Prop :=
  ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
    Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
      Local ((d x).reg v) (fun n => (d (u n)).reg (w n)) ∧
      Local (tag ((d x).scalar v)) (fun n => tag ((d (u n)).scalar (w n)))

/-- Moving-slab data at the same physical parameters, with the same
canonical selector choices as in the pointwise limit. -/
def Varies (x : X) (u : ℕ → X) : Prop :=
  ∃ W : Moving (d x).S (fun n => a (u n)), ∀ n, W.problem n = (d (u n)).S

set_option maxHeartbeats 1200000 in
theorem step {x : X} {u : ℕ → X} {r : ℝ} (hr : radiusOK p r)
    (hs : Sources d x u) (hm : Varies d x u)
    (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x)))
    (hw : Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val))) :
    Tendsto (fun n => includePath ((d (u n)).iterate.step (w n)).val) atTop
      (𝓝 (includePath ((d x).iterate.step v).val)) := by
  obtain ⟨W,he⟩ := hm
  obtain ⟨hv,hz⟩ := hs w v hw
  have hd (n : ℕ) : LateSelection.Scale (W.problem n) Z C A lo c₀ := by
    rw [he]
    exact (d (u n)).scale
  refine selected (p := p) (a := fun n => a (u n)) (b := a x)
    (x := (d x).iterate.step v) (xn := fun n => (d (u n)).iterate.step (w n))
    hr (d x).scale hd (fun _ => rfl) (fun _ => rfl)
    ((d x).split v) (fun n => (d (u n)).split (w n))
    ((d x).regular v) (fun n => (d (u n)).regular (w n)) hv hz
    ((d x).iterate.rows v) ?_ ?_
  · intro n
    rw [he]
    exact (d (u n)).iterate.rows (w n)
  · exact transfer (N := (d x).f v.val) (Nn := fun n => (d (u n)).f (w n).val)
      W (fun n => (d (u n)).regular (w n)) ((d x).regular v)
      (fun n => ((d (u n)).split (w n)).continuous) ((d x).split v).continuous

/-- The same fixed point as in Proposition 5.9 converges, with convergence
in the full mixed primed norm. -/
theorem step_three {x : X} {u : ℕ → X} {r : ℝ} (hr : radiusOK p r)
    (hs : Sources d x u) (hm : Varies d x u)
    {z : ∀ x, Disc F (moved p (a x))} (hz : ∀ x, (d x).Solves (z x)) :
    EarlySpectral.Primed (spectrum a z) x u :=
  fixed (a := a) (z := z) (fun x => (d x).iterate) hz (step d hr hs hm)

theorem correction [TopologicalSpace X] {r : ℝ} (hr : radiusOK p r)
    (hs : ∀ x u, Tendsto u atTop (𝓝 x) → Sources d x u)
    (hm : ∀ x u, Tendsto u atTop (𝓝 x) → Varies d x u) :
    Output (fun x => (a x).val) (spectrum a (fun x => (d x).solution)) :=
  output (fun u x h => step_three d hr (hs x u h) (hm x u h) (fun x => (d x).solves))

theorem Sources.of_L1 {x : X} {u : ℕ → X}
    (h : ∀ (w : ∀ n, Disc F (moved p (a (u n)))) (v : Disc F (moved p (a x))),
      Tendsto (fun n => includePath (w n).val) atTop (𝓝 (includePath v.val)) →
        ∃ (V : Ambient F p) (Vn : ℕ → Ambient F p)
          (Z₀ : ℝ →₁[mixed] C(p.I,ℂ)) (Zn : ℕ → ℝ →₁[mixed] C(p.I,ℂ)),
          V =ᵐ[mixed] (d x).reg v ∧ (∀ n, Vn n =ᵐ[mixed] (d (u n)).reg (w n)) ∧
          Z₀ =ᵐ[mixed] tag ((d x).scalar v) ∧
          (∀ n, Zn n =ᵐ[mixed] tag ((d (u n)).scalar (w n))) ∧
          Tendsto Vn atTop (𝓝 V) ∧ Tendsto Zn atTop (𝓝 Z₀)) :
    Sources d x u := by
  intro w v hw
  obtain ⟨_,_,_,_,hv,hv',hz,hz',hu,hu'⟩ := h w v hw
  exact ⟨(Local.of_L1 hu).congr hv hv',(Local.of_L1 hu').congr hz hz'⟩

end Steps

section Prepared

set_option maxHeartbeats 1350000

open LateParameters (T Prepared)
open LateSelection (Source Input)
open StripTimes (q)

variable {α R x l Z C A b c₀ Λ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)

abbrev Frame (x l c₀ Λ : ℝ) := WaveTrace.Strip (T x l c₀) (q x) Λ l

/-- The inputs for the prepared slow and rapid scales consist only of
the actual source, its estimates and its continuous path split. -/
structure Data (w : Frame x l c₀ Λ) where
  f : Space F (P.params w) → Source F
  estimates : LateSourceAggregate.Estimates (P.params w) w.κ B f
  input : ∀ u : Space F (P.params w), ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)
  reg : Disc F (P.params w) → Regular F (P.params w)
  scalar : Disc F (P.params w) → Scalar (P.params w)
  split : ∀ z : Disc F (P.params w), Split (P.params w) (f z.val) (reg z) (scalar z)

variable {P} {X : Type*} {w : X → Frame x l c₀ Λ}
    (D : ∀ i, Data P (w i))

def Data.strip {v : Frame x l c₀ Λ} (d : Data P v) :
    Strip F (P.params v) Z C A b c₀ B :=
  ⟨P.problem v,P.scale v,d.f,d.estimates,P.budget,d.input,P.small,d.reg,d.scalar,d.split⟩

def Data.solution {v : Frame x l c₀ Λ} (d : Data P v) : Space F (P.params v) :=
  d.strip.solution.val

/-- The continuous branch is the one used for the physical equation. -/
theorem Data.equation {v : Frame x l c₀ Λ} (d : Data P v) :
    ‖d.solution‖ ≤ ball (q x) ∧
    rep d.solution =ᵐ[mixed] (P.problem v).result (d.f d.solution) ∧
    LateTime.Data ha h1 hf v.data (StripLinearLow.tiny (StripTimes.nextScale x))
      d.solution (d.f d.solution) := by
  have hs : ‖d.solution‖ ≤ ball (q x) := mem_closedBall_zero_iff.mp d.strip.solution.property
  have he : rep d.solution =ᵐ[mixed] (P.problem v).result (d.f d.solution) := d.strip.solves
  have hc := (d.split d.strip.solution).continuous
  exact ⟨hs,he,hc,(P.problem v).resolves_rep (d.strip.regular d.strip.solution) he,
    LateParameters.integrated (LateParameters.Prepared.nonneg v) d.estimates hs⟩

def starts (w : X → Frame x l c₀ Λ) (i : X) (j : X) :
    (P.params (w i)).I := ⟨(w j).start,(w j).start_bound,(w j).data.start_neg.le⟩

def datum (i : X) (j : X) :
    Strip F (moved (P.params (w i)) (starts (P := P) w i j)) Z C A b c₀ B :=
  (D j).strip

theorem varies {i : X} {u : ℕ → X}
    (hw : WaveTrace.Converges (fun n => w (u n)) (w i)) :
    Varies (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u := by
  refine ⟨LateSelectorLimit.Moving.ofStrips (P.problem (w i)) hw (fun n => P.spectral (w (u n))),?_⟩
  intro n
  rfl

/-- Step 3(c) applied to Proposition 5.9 at the scales of the actual
family. No selector convergence or operator norm hypotheses remain. -/
theorem prepared {i : X} {u : ℕ → X}
    (hw : WaveTrace.Converges (fun n => w (u n)) (w i))
    (hs : Sources (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u) :
    EarlySpectral.Primed (Q := q x) (e := F.ε) (fun j => U (p := P.params (w j)) ((D j).solution)) i u :=
  step_three (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) (P.radius_lower (w i)) hs (varies D hw)
    (z := fun j => (D j).strip.solution) (fun j => (D j).strip.solves)

theorem prepared_output [TopologicalSpace X]
    (hw : ∀ i u, Tendsto u atTop (𝓝 i) → WaveTrace.Converges (fun n => w (u n)) (w i))
    (hs : ∀ i u, Tendsto u atTop (𝓝 i) →
      Sources (p := P.params (w i)) (a := starts (P := P) w i) (datum D i) i u) :
    Output (Q := q x) (e := F.ε) (fun i => (w i).start)
      (fun i => U (p := P.params (w i)) ((D i).solution)) :=
  ⟨fun i => LateSynthesis.integrable ((D i).solution),
    fun i => LateSynthesis.extension ((D i).solution),
    fun u i h => prepared D (hw i u h) (hs i u h)⟩

end Prepared

end Gsqg.LateSpectralLimit
