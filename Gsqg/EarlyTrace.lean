module

public import Gsqg.EarlySuffix
public import Gsqg.LevelComparison
public import Gsqg.StripTimes
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# Trace of the late graph at the early terminal time

This file supplies the terminal data used in the early construction.
The comparison of level labels is intrinsic to the two closed bands.
Only the background graph pays the additional derivative. Ordered
coordinate derivative estimates are converted into bounds in the
curried operator norm used for the local construction.
-/

noncomputable section
open Set Filter Topology MeasureTheory Module
namespace Gsqg.EarlyTrace
open EarlyKernel EarlyTensor EarlySuffix Partials
open EarlyHigher (Time)
open EarlyLeibniz (part)
open EarlyVelocity (partialField)
open LevelComparison (domain rescale)

variable {T K L J : ℝ} {n i j : ℕ} {u b : Domain T → ℝ}

section Jets

/-- The hypotheses on scalar spatial derivatives in the manuscript. -/
structure Mixed (n : ℕ) (K : ℝ) (u : Domain T → ℝ) : Prop where
  smooth : ∀ t : Time T, ContDiff ℝ n (fun y => u (t,y))
  cont : ∀ i j : ℕ, i+j ≤ n → Continuous (part u i j)
  bound : ∀ i j : ℕ, i+j ≤ n → ∀ p, |part u i j p| ≤ K

theorem Mixed.coord (h : Mixed (n+1) K u) (q : Fin 2) :
    Mixed n K (partialField q u) := by
  have he (i j : ℕ) (hij : i+j ≤ n) :
      part (partialField q u) i j =
        part u (i+EarlyLeibniz.ix q) (j+EarlyLeibniz.iy q) := by
    funext p
    change mixed i j (Partials.coord q (fun y => u (p.1,y))) p.2 = _
    fin_cases q
    · exact LevelComparison.mixed_right isOpen_univ
        (h.smooth p.1).contDiffOn i j (by omega) (mem_univ _)
    · change mixed i j (Partials.coord 1 (fun y => u (p.1,y))) p.2 =
        mixed i (j+1) (fun y => u (p.1,y)) p.2
      rw [mixed,mixed,Function.iterate_succ_apply]
  have hq := EarlyLeibniz.step_size q
  refine ⟨fun t => contDiffOn_univ.mp (LevelComparison.smooth_coord_open isOpen_univ
    (h.smooth t).contDiffOn q),?_,?_⟩
  · intro i j hij
    rw [he i j hij]
    exact h.cont _ _ (by omega)
  · intro i j hij
    rw [he i j hij]
    exact h.bound _ _ (by omega)

private theorem along_axis (hu : BddJet n K u) (e : Point →L[ℝ] ℝ) (he : ‖e‖ ≤ 1) :
    BddJet n K (fun p => u p • e) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL : ‖L‖ ≤ 1 := by
    unfold L
    rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
    exact he
  have h := EarlyCoordinates.post (A := fun _ => L) continuous_const zero_le_one
    (fun _ => hL) hu
  rw [one_mul] at h
  exact h

theorem Mixed.jet (h : Mixed n K u) (hK : 0 ≤ K) : BddJet n (2^n*K) u := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,one_mul,BddJet,BoundJet]
    refine ⟨h.cont 0 0 le_rfl,fun p => ?_,by simp⟩
    rw [Real.norm_eq_abs]
    exact h.bound 0 0 le_rfl p
  | succ n ih =>
    have hX := along_axis (ih (h.coord 0)) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_fst_le ..)
    have hY := along_axis (ih (h.coord 1)) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_snd_le ..)
    have hd := hX.add hY
    rw [show 2^n*K + 2^n*K = 2^(n+1)*K by ring] at hd
    have he : (fun p => partialField 0 u p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialField 1 u p • ContinuousLinearMap.snd ℝ ℝ ℝ) = Dx u := by
      funext p
      apply ContinuousLinearMap.ext
      intro z
      have hz : z = z.1 • Basis.finTwoProd ℝ 0 + z.2 • Basis.finTwoProd ℝ 1 :=
        by ext <;> simp
      change Dx u p (Basis.finTwoProd ℝ 0) * z.1 +
        Dx u p (Basis.finTwoProd ℝ 1) * z.2 = Dx u p z
      conv_rhs => rw [hz,map_add,map_smul,map_smul]
      simp only [smul_eq_mul]
      ring
    have hd' : BddJet n (2^(n+1)*K) (Dx u) := by rw [← he]; exact hd
    refine BoundJet.succ (h.cont 0 0 (by omega)) ?_
      (fun t x => ((h.smooth t).differentiable (by simp) x).hasFDerivAt) hd'
    intro p
    rw [Real.norm_eq_abs]
    exact (h.bound 0 0 (by omega) p).trans (le_mul_of_one_le_left hK
      (one_le_pow₀ (by norm_num)))

theorem static_jet {f : Point → ℝ} (hf : ContDiff ℝ n f)
    (h : ∀ i j : ℕ, i+j ≤ n → ∀ x, |mixed i j f x| ≤ K) (hK : 0 ≤ K) :
    BddJet n (2^n*K) (fun p : Domain T => f p.2) := by
  have hh : Mixed n K (fun p : Domain T => f p.2) := by
    refine ⟨fun _ => hf,?_,fun i j hij p => h i j hij p.2⟩
    intro i j hij
    have hj := LevelComparison.iterate_open isOpen_univ hf.contDiffOn 1 j (by omega)
    have hi := LevelComparison.iterate_open isOpen_univ hj 0 i (by omega)
    exact (contDiffOn_univ.mp hi).continuous.comp continuous_snd
  exact hh.jet hK

/-- The two components of each truncated exterior velocity are estimated
separately in coordinate derivatives. -/
theorem vector_jet {V : Domain T → Point}
    (hx : Mixed n K (fun p => (V p).1)) (hy : Mixed n K (fun p => (V p).2))
    (hK : 0 ≤ K) : BddJet n (2^(n+1)*K) V := by
  have hX := EarlyCoordinates.post (A := fun _ => ContinuousLinearMap.inl ℝ ℝ ℝ)
    continuous_const zero_le_one (fun _ => ContinuousLinearMap.norm_inl_le_one ..) (hx.jet hK)
  have hY := EarlyCoordinates.post (A := fun _ => ContinuousLinearMap.inr ℝ ℝ ℝ)
    continuous_const zero_le_one (fun _ => ContinuousLinearMap.norm_inr_le_one ..) (hy.jet hK)
  have he : (fun p => ContinuousLinearMap.inl ℝ ℝ ℝ (V p).1 +
      ContinuousLinearMap.inr ℝ ℝ ℝ (V p).2) = V := by
    funext p
    ext <;> simp
  have h := hX.add hY
  rw [show (1:ℝ)*(2^n*K) + 1*(2^n*K) = 2^(n+1)*K by ring] at h
  rw [← he]
  exact h

end Jets

section Slices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Domain T → E}

/-- A bound for the spatial Hessian makes the difference quotient
error uniform over the whole plane and all times. -/
theorem joint_derivative (hc : Continuous v) (hK : 0 ≤ K)
    (h : ∀ t : Time T, BddJet 2 K (fun p : Domain T => v (t,p.2))) :
    Continuous (Dx v) := by
  rw [continuous_clm_apply]
  intro e
  apply continuous_of_uniform_approx_of_continuous
  intro U hU
  obtain ⟨ε,hε,hU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  let δ := ε / (K*‖e‖^2+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : K*‖e‖^2*δ < ε := by
    have he : δ*(K*‖e‖^2+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  let q := fun p : Domain T => (p.1,p.2 + δ • e)
  have hq : Continuous q := continuous_fst.prodMk (continuous_snd.add continuous_const)
  refine ⟨fun p => δ⁻¹ • (v (q p) - v p),continuous_const.smul ((hc.comp hq).sub hc),?_⟩
  intro p
  apply hU
  change dist (Dx v p e) (δ⁻¹ • (v (q p) - v p)) < ε
  have hr := (EarlySmooth.jet_good hK (n := 0) (h p.1)).rem p.1 (p.2 + δ • e) p.2
  change ‖v (q p) - v p - Dx v p (p.2 + δ • e - p.2)‖ ≤ K * ‖p.2 + δ • e - p.2‖^2 at hr
  rw [add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg hδ.le] at hr
  rw [dist_comm,dist_eq_norm,show δ⁻¹ • (v (q p) - v p) - Dx v p e =
    δ⁻¹ • (v (q p) - v p - δ • Dx v p e) by
      conv_rhs => rw [smul_sub,inv_smul_smul₀ hδ.ne'],
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hδ.le)).trans_lt <| by
    rw [inv_mul_lt_iff₀ hδ]
    convert mul_lt_mul_of_pos_left hsmall hδ using 1
    ring

/-- For data having derivatives of every fixed order, joint continuity
of the values plus uniform slice estimates suffice. This alternate input
is useful for cutoff exterior fields. -/
theorem joint_jet (hc : Continuous v) (hK : 0 ≤ K)
    (h : ∀ t : Time T, BddJet (n+1) K (fun p : Domain T => v (t,p.2))) : BddJet n K v := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    exact ⟨hc,fun p => (h p.1).bound p,by simp⟩
  | succ n ih =>
    have hd := joint_derivative hc hK (fun t => EarlySmooth.restrict_order
      (by omega : 2 ≤ n+1+1) (h t))
    exact BoundJet.succ hc (fun p => (h p.1).bound p)
      (fun t x => (h t).has t x) (ih hd (fun t => (h t).deriv))

end Slices


section Physical
open LevelVelocity (slice transport)
open EarlyCoordinates (drift)
open EarlyChain (Original)
open EarlyTransport (read_at)
variable {I : Set ℝ} {w : LevelGraph.Point → ℝ}
    {χ β ν : ℝ → ℝ} {V : Domain T → Point} {g : Point → Point}

/-- Restrict a physical graph scalar to the early closed interval. -/
def onTime (w : LevelGraph.Point → ℝ) (p : Domain T) := slice w p.1 p.2

theorem onTime_continuous (hI : Icc 0 T ⊆ I)
    (hw : ContinuousOn w (LevelGraph.cylinder I)) :
    Continuous (onTime (T := T) w) := by
  let emb := fun p : Domain T => ((p.1.val,p.2.1),p.2.2)
  exact hw.comp_continuous (f := emb) (by unfold emb; fun_prop)
    (fun p => ⟨⟨hI p.1.property,trivial⟩,trivial⟩)

/-- Identify the spatial Fréchet differential and the one-sided time
derivative of the graph, including a possible endpoint of I. -/
theorem transport_derivative (hI : Icc 0 T ⊆ I) (hi : UniqueDiffOn ℝ I)
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I))
    (t : Time T) (x v : Point)
    (he : transport I w (χ t) (β t) v t x.1 x.2 = 0) :
    HasDerivWithinAt (fun y => EarlyTransport.read (onTime (T := T) w) y x)
      (-(Dx (onTime w) (t,x) (v + drift χ β t x))) (Icc 0 T) t := by
  have ht := hI t.property
  let L := fderivWithin ℝ w (LevelGraph.cylinder I) ((t.val,x.1),x.2)
  have hd := (hw.differentiableOn one_ne_zero ((t.val,x.1),x.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have htime : HasDerivWithinAt (fun y => w ((y,x.1),x.2)) (L ((1,0),0)) I t :=
    hd.comp_hasDerivWithinAt (t := LevelGraph.cylinder I) t.val
      ((((hasDerivAt_id' t.val).prodMk (hasDerivAt_const t.val x.1)).prodMk
        (hasDerivAt_const t.val x.2)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,trivial⟩)
  have hspace : HasFDerivAt (slice w t)
      (L.comp (((0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) x :=
    hd.comp_hasFDerivAt (t := LevelGraph.cylinder I) x
      (((hasFDerivAt_const (𝕜 := ℝ) t.val x).prodMk
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      (Eventually.of_forall fun _ => ⟨⟨ht,trivial⟩,trivial⟩)
  let u := v + drift χ β t x
  have hu : L ((0,u.1),u.2) = Dx (onTime w) (t,x) u := by
    change _ = fderiv ℝ (slice w t) x u
    rw [hspace.fderiv]
    rfl
  rw [LevelVelocity.transport_differential hw hi ht] at he
  change L ((1,2*χ t*x.1 + β t*x.2 + v.1),v.2) = 0 at he
  have hz : (((1,2*χ t*x.1 + β t*x.2 + v.1),v.2) : LevelGraph.Point) =
      ((1,0),0) + ((0,u.1),u.2) := by simp [u,drift,add_comm]
  rw [hz,map_add,hu] at he
  refine ((htime.mono hI).congr_deriv (eq_neg_of_add_eq_zero_left he)).congr_of_mem ?_ t.property
  intro s hs
  rw [read_at _ ⟨s,hs⟩]
  rfl

theorem original (hI : Icc 0 T ⊆ I) (hi : UniqueDiffOn ℝ I)
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I))
    (he : ∀ t : Time T, ∀ x : Point, transport I w (χ t) (β t)
      (ν t • Kernel.convolve g (slice w t) x + V (t,x)) t x.1 x.2 = 0) :
    Original g ν χ β V (onTime w) :=
  fun t x => transport_derivative (χ := χ) (β := β) hI hi hw t x _ (he t x)

/-- For a slow graph with one further uniform slice estimate, the
comparison with the zero graph also gives joint control on the full
early interval. The terminal perturbation is not used here. -/
theorem background (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T δ : ℝ} {I : Set ℝ}, Icc 0 T ⊆ I → 0 ≤ δ → δ ≤ 1/4 →
    ∀ (F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ),
      (∀ t : Time T, LevelComparison.Bounded (domain B.ε) (n+1) δ (rescale F t (lam t))) →
      let w := LevelGraph.W (Weighted.p B) lam F
      ContinuousOn w (LevelGraph.cylinder I) →
      BddJet n C (onTime (T := T) w) ∧
      ∀ t : Time T, ∀ i j : ℕ, i+j ≤ n+1 → ∀ x,
        |mixed i j (slice w t - LevelComparison.scalar (Weighted.p B) 0) x| ≤ C*δ := by
  obtain ⟨C,hC,h⟩ := LevelComparison.terminal B he n
  refine ⟨C,hC,?_⟩
  intro T δ I hI hδ hs F lam hF w hw
  have h0 : LevelComparison.Bounded (domain B.ε) (n+2) (1/4) (fun _ => (0:ℝ)) := by
    refine ⟨contDiffOn_const,?_⟩
    intro k hk z hz
    cases k with
    | zero => rw [norm_iteratedFDerivWithin_zero]; norm_num
    | succ k => rw [iteratedFDerivWithin_const_of_ne (by omega : k+1 ≠ 0)]; simp
  let D : NNReal := ⟨δ,hδ⟩
  have hD : D ≤ 1/4 := by
    have ht : (D : ℝ) ≤ 1/4 := hs
    exact_mod_cast ht
  have hB (t : Time T) := h D hD (rescale F t (lam t)) 0 h0 (by rw [sub_zero]; exact hF t)
  refine ⟨joint_jet (onTime_continuous hI hw) hC (fun t => (hB t).1.early T),?_⟩
  intro t i j hij x
  exact (hB t).2.2.mixed i j hij x

/-- Uniform derivative loss for the slow graph. A fixed-order estimate
at the next order suffices without assuming time continuity of the
coordinate derivatives. -/
theorem background_mixed (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℝ in atTop, ∀ {T : ℝ} {I : Set ℝ}, Icc 0 T ⊆ I →
    ∀ (F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ),
      (∀ t : Time T, ContDiffOn ℝ (n+1:ℕ) (rescale F t (lam t)) (domain B.ε)) →
      (∀ t : Time T, ∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |mixed i j (rescale F t (lam t)) z| ≤ H*StripTimes.epsilon l^3) →
      let w := LevelGraph.W (Weighted.p B) lam F
      ContinuousOn w (LevelGraph.cylinder I) →
      BddJet n C (onTime (T := T) w) ∧
      ∀ t : Time T, ∀ i j : ℕ, i+j ≤ n+1 → ∀ x,
        |mixed i j (slice w t - LevelComparison.scalar (Weighted.p B) 0) x| ≤
          StripTimes.epsilon l^2 := by
  obtain ⟨C,hC,h⟩ := background B he n
  have hl : Tendsto StripTimes.nextScale atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hε : Tendsto StripTimes.epsilon atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp hl
  have hd : Tendsto (fun l => 2^(n+1) * (H*StripTimes.epsilon l^3)) atTop (𝓝 0) := by
    simpa using ((hε.pow 3).const_mul H).const_mul ((2:ℝ)^(n+1))
  have hs : Tendsto (fun l => C * 2^(n+1) * H * StripTimes.epsilon l) atTop (𝓝 0) := by
    simpa using hε.const_mul (C*2^(n+1)*H)
  refine ⟨C,hC,?_⟩
  filter_upwards [hd.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hs.eventually (ge_mem_nhds zero_lt_one)] with l hl hs
  intro T I hI F lam hc hm w hw
  have hx : 0 < StripTimes.epsilon l := Real.exp_pos _
  have hu : UniqueDiffOn ℝ (domain B.ε) :=
    uniqueDiffOn_univ.prod (LevelGraph.unique_bands B.small.1)
  obtain ⟨hW,hb⟩ := h (δ := 2^(n+1)*(H*StripTimes.epsilon l^3)) hI
    (by positivity) hl F lam (fun t =>
    LevelComparison.Bounded.of_mixed hu (LevelComparison.dense_domain B.small.1)
      (hc t) (by positivity) (hm t)) hw
  refine ⟨hW,fun t i j hij x => (hb t i j hij x).trans ?_⟩
  calc
    _ = (C*2^(n+1)*H*StripTimes.epsilon l) * StripTimes.epsilon l^2 := by ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hs

end Physical

section Trace
open LevelVelocity (slice)
open LevelGraph (W)
variable {B : Weighted.Front} {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
    {I : Set ℝ} {f g : Point → ℝ}

/-- The margins at the end of the early interval follow from
admissibility of the late graph and the mass on the positive band. -/
theorem end_profile (ha : LevelGraph.Admissible B.ε I (Weighted.p B) Z)
    (hi : UniqueDiffOn ℝ I) (ht : T ∈ I)
    (hz : ∀ x, ∀ y ∈ LevelGraph.bands B.ε, Z ((T,-x),-y) = -Z ((T,x),y)) :
    EndProfile (slice (W (Weighted.p B) lam Z) T) := by
  intro x
  exact ha.W_bounds hi ht x.1 x.2 hz
    (fun y hy => by rw [LevelVelocity.positive_p B y hy]; exact sq_nonneg _)
    (LevelVelocity.mass_p B)

/-- Derivative estimates for the discrepancy and a single background
slice give the uniform bound on the terminal scalar required for restart. -/
theorem from_error (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (hb : BddJet n L b) (he : ∀ x, b (⟨T,right_mem_Icc.mpr hT⟩,x) = g x)
    (hd : ContDiff ℝ n (f-g))
    (hh : ∀ i j : ℕ, i+j ≤ n → ∀ x, |mixed i j (f-g) x| ≤ J) :
    EndError n J f b ∧
    BddJet n (2^n*J+L) (fun p : Domain T => f p.2) := by
  let t : Time T := ⟨T,right_mem_Icc.mpr hT⟩
  constructor
  · intro t' ht'
    have ht : t' = t := Subtype.ext ht'
    rw [ht]
    have heq : (fun y => f y - b (t,y)) = f-g :=
      funext fun y => congrArg (f y - ·) (he y)
    rw [heq]
    exact hh
  · have h₀ := static_jet (T := T) hd hh hJ
    have h₁ := EarlyContinuation.reparam (S := T) (F := fun _ => t) continuous_const hb
    have heq : (fun p : Domain T => (f-g) p.2 + b (t,p.2)) = (fun p => f p.2) := by
      funext p
      rw [Pi.sub_apply,he,sub_add_cancel]
    rw [← heq]
    exact h₀.add h₁

/-- Complete terminal input for Lemma 5.10 from the terminal graph
comparison. The exponent is chosen independently of Q and T. -/
theorem terminal (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (A D : ℝ)
    (hA : 0 ≤ A) :
    ∃ D' : ℝ, ∀ Q err T : ℝ, 2 ≤ Q → 0 ≤ err →
      Q^((n+1:ℕ) + D + A*(n+1:ℕ)) * err ≤ 1/4 →
      ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ), lam T = Q^A →
      let S := rescale F T (lam T)
      let P := rescale Z T 1 - rescale F T 1
      ContDiffOn ℝ (n+2:ℕ) S (domain B.ε) →
      ContDiffOn ℝ (n+1:ℕ) P (domain B.ε) →
      (∀ i j : ℕ, i+j ≤ n+2 → ∀ z ∈ interior (domain B.ε),
        |mixed i j S z| ≤ (1/4)/2^(n+2)) →
      (∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |mixed i j P z| ≤ Q^D * err) →
      ∀ I : Set ℝ, LevelGraph.Admissible B.ε I (Weighted.p B) Z →
      UniqueDiffOn ℝ I → T ∈ I →
      (∀ x, ∀ y ∈ LevelGraph.bands B.ε, Z ((T,-x),-y) = -Z ((T,x),y)) →
      let W₀ := slice (W (Weighted.p B) lam Z) T
      let Wb := slice (W (Weighted.p B) lam F) T
      ∀ (b : Domain T → ℝ) (K : ℝ) (hT : 0 ≤ T), BddJet (n+2) K b →
      (∀ x, b (⟨T,right_mem_Icc.mpr hT⟩,x) = Wb x) →
      EndProfile W₀ ∧ EndError (n+1) (Q^D' * err) W₀ b ∧
        BddJet (n+1) (2^(n+1)*(Q^D'*err)+K) (fun p : Domain T => W₀ p.2) := by
  obtain ⟨D',h⟩ := LevelComparison.st_ut0_mixed B he n A D hA
  refine ⟨D',?_⟩
  intro Q err T hQ herr hsmall Z F lam hL S P hS hP hbg hE I ha hi ht hz W₀ Wb b K hT hb heq
  obtain ⟨hW,hB,hh⟩ := h Q err T hQ herr hsmall Z F lam hL hS hP hbg hE
  have hp : 0 < Q := by linarith
  exact ⟨end_profile ha hi ht hz,from_error hT (by positivity)
    (EarlySmooth.restrict_order (Nat.le_succ _) hb) heq (hW.sub hB) hh⟩

open Real StripTimes

/-- Large scales make the highest derivative of the graph error small
after rescaling, even with the coordinate-to-tensor norm loss. -/
theorem small_error (D : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, 2 ≤ q l ∧ q l^D * exp (-(c*nextScale l)) ≤ 1/4 := by
  filter_upwards [power_absorbed 2 0 (by norm_num : (0:ℝ) < 1),
    log_losses (log 4) D 0 (by norm_num : (0:ℝ) < 5/4)
      (by norm_num : (0:ℝ) < 5/4) hc] with l hq hl
  refine ⟨by simpa only [Real.rpow_zero,mul_one,Real.rpow_one] using hq,?_⟩
  have hp := q_pos l
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),
    ← log_le_log_iff (by positivity) zero_lt_one,
    log_mul (by positivity) (by norm_num),
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_rpow hp,log_one]
  unfold nextScale
  linarith

/-- At the actual strip scales the comparison error fits the terminal
budget with an exponent independent of the joining time and the data. -/
theorem eventual_terminal (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ)
    (A D H C₆ c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ J : ℝ, ∀ᶠ l : ℝ in atTop, ∀ T : ℝ,
      ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ), lam T = q l ^ A →
      let S := rescale F T (lam T)
      let P := rescale Z T 1 - rescale F T 1
      ContDiffOn ℝ (n+2:ℕ) S (domain B.ε) →
      ContDiffOn ℝ (n+1:ℕ) P (domain B.ε) →
      (∀ i j : ℕ, i+j ≤ n+2 → ∀ z ∈ interior (domain B.ε),
        |mixed i j S z| ≤ H * epsilon l ^ 3) →
      (∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |mixed i j P z| ≤ q l ^ D * LevelComparison.errorWeight c C₆ l) →
      ∀ I : Set ℝ, LevelGraph.Admissible B.ε I (Weighted.p B) Z →
      UniqueDiffOn ℝ I → T ∈ I →
      (∀ x, ∀ y ∈ LevelGraph.bands B.ε, Z ((T,-x),-y) = -Z ((T,x),y)) →
      let W₀ := slice (W (Weighted.p B) lam Z) T
      let Wb := slice (W (Weighted.p B) lam F) T
      ∀ (b : Domain T → ℝ) (K : ℝ) (hT : 0 ≤ T), BddJet (n+2) K b →
      (∀ x, b (⟨T,right_mem_Icc.mpr hT⟩,x) = Wb x) →
      EndProfile W₀ ∧ EndError (n+1) (q l ^ J * exp (-(c*nextScale l))) W₀ b ∧
        ∃ L, BddJet (n+1) L (fun p : Domain T => W₀ p.2) := by
  obtain ⟨D',h⟩ := LevelComparison.st_ut0_large B he n A D H C₆ c hA hc
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨D'+C₆,?_⟩
  filter_upwards [h,hl.eventually_ge_atTop 1] with l h hL
  intro T Z F lam hlam S P hS hP hbg hE I ha hi ht hz W₀ Wb b K hT hb heq
  obtain ⟨hW,hB,hh⟩ := h T Z F lam hlam hS hP hbg hE
  have hJ := LevelComparison.errorWeight_budget hL c C₆ D'
  have hp := q_pos l
  obtain ⟨h₁,h₂⟩ := from_error hT (J := q l ^ (D'+C₆) * exp (-(c*nextScale l)))
    (by positivity) (EarlySmooth.restrict_order (Nat.le_succ _) hb) heq (hW.sub hB)
    (fun i j hij x => (hh i j hij x).1.trans hJ)
  exact ⟨end_profile ha hi ht hz,h₁,_,h₂⟩

end Trace
end Gsqg.EarlyTrace
