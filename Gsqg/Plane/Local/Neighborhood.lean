module

public import Gsqg.Plane.Local.Dependence
public import Gsqg.Plane.Local.Solution
public import Gsqg.Plane.Local.PhysicalFlow
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Dependence through a regular endpoint

One fixed closed solution gives a neighborhood of data with solutions
through its entire interval. A finite number of interior restarts suffices
because the continuous size of that solution is bounded there. The solution
map on the resulting open set is continuous with values in continuous paths
in the Schwartz space. The estimates on velocity tensors hold on the entire
plane uniformly in time.
-/

@[expose] public section
noncomputable section

open Set Filter Gsqg.MixedDeriv
open scoped ContDiff Topology ENNReal

namespace Gsqg.Plane.Local

variable {α S T δ M : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

theorem continuous_low : Continuous low := by
  unfold low
  fun_prop

/-- A closed solution on a neighborhood can be prolonged on a smaller
neighborhood. The extension starts strictly inside its current interval. -/
private theorem extend_nearby (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (hM : ∀ t ∈ Icc 0 S, low (θ t) < M)
    (hδ : 0 < δ) (h0 : ∀ g : Data, low g ≤ M → ExistsThrough α g δ)
    (hT : 0 < T) (hTS : T ≤ S)
    (hw : ∀ᶠ g in 𝓝 f, ExistsThrough α g T) :
    ∀ᶠ g in 𝓝 f, ExistsThrough α g (T + δ/2) := by
  let W := {g : Data | ExistsThrough α g T}
  have hW : W ∈ 𝓝 f := hw
  let a : W := ⟨f,mem_of_mem_nhds hW⟩
  choose ψ v l using fun g : W => (show ExistsThrough α g.val T from g.property)
  obtain ⟨r,hr,hrt⟩ := exists_between
    (max_lt hT (sub_lt_self T (half_pos hδ)))
  obtain ⟨hr₀,hrδ⟩ := max_lt_iff.mp hr
  have hrT : r ∈ Icc 0 T := ⟨hr₀.le,hrt.le⟩
  have hrS : r ∈ Icc 0 S := ⟨hr₀.le,hrt.le.trans hTS⟩
  have he : ψ a r = θ r :=
    (agree (unique_closed ha hb) (l a) h hrT hrS).1
  have hc : Continuous (fun g : W => low (ψ g r)) :=
    continuous_low.comp (((continuous_family ha hb continuous_subtypeVal l).1).comp
      (continuous_id.prodMk (continuous_const :
        Continuous (fun _ : W => (⟨r,hrT⟩ : Icc (0:ℝ) T)))))
  have hm : low (ψ a r) < M := by rw [he]; exact hM r hrS
  rw [← nhdsWithin_eq_nhds.mpr hW]
  refine (eventually_nhds_subtype_iff W a (fun g => ExistsThrough α g (T + δ/2))).mp ?_
  filter_upwards [(hc.tendsto a).eventually (gt_mem_nhds hm)] with g hg
  obtain ⟨θ',u',h'⟩ := extend_from_interior (unique_closed ha hb)
    (l g) hr₀.le hrt (by linarith : T - r < δ) (h0 _ hg.le)
  exact ⟨θ',u',restrict h' (by linarith) (by linarith)⟩


private theorem restrict_nearby (hS : 0 < S) (hle : S ≤ T)
    (hw : ∀ᶠ g in 𝓝 f, ExistsThrough α g T) :
    ∀ᶠ g in 𝓝 f, ExistsThrough α g S := by
  filter_upwards [hw] with g hg
  obtain ⟨θ,u,h⟩ := hg
  exact ⟨θ,u,restrict h hS hle⟩

/-- A common short time on bounded sublevel sets suffices for the
openness of the regular data at each fixed horizon. -/
theorem isOpen_existsThrough_of_common (ha : 0 < α) (hb : α < 1)
    (h0 : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ g : Data, low g ≤ M → ExistsThrough α g δ)
    (S : ℝ) : IsOpen {g : Data | ExistsThrough α g S} := by
  rw [isOpen_iff_mem_nhds]
  rintro f ⟨θ,u,h⟩
  change ∀ᶠ g in 𝓝 f, ExistsThrough α g S
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_low.comp_continuousOn h.decay)).bddAbove
  have hM (t) (ht : t ∈ Icc 0 S) : low (θ t) < A + 1 :=
    lt_of_le_of_lt (hA ⟨t,ht,rfl⟩) (lt_add_one _)
  obtain ⟨δ,hδ,hlocal⟩ := h0 (A+1)
  have hm : low f < A + 1 := by
    simpa only [h.initial] using hM 0 (left_mem_Icc.mpr h.positive.le)
  by_contra hbad
  let T := fun n : ℕ => δ + n * (δ/2)
  have hstep (n : ℕ) : ∀ᶠ g in 𝓝 f, ExistsThrough α g (T n) := by
    induction n with
    | zero =>
      filter_upwards [(continuous_low.tendsto f).eventually (gt_mem_nhds hm)] with g hg
      simpa only [T, Nat.cast_zero, zero_mul, add_zero] using hlocal g hg.le
    | succ n ih =>
      have hT : T n < S := lt_of_not_ge fun hge =>
        hbad (restrict_nearby h.positive hge ih)
      have he : T (n+1) = T n + δ/2 := by simp [T, add_mul, add_assoc]
      rw [he]
      exact extend_nearby ha hb h hM hδ hlocal (by unfold T; positivity) hT.le ih
  obtain ⟨n,hn⟩ := exists_nat_gt (S / (δ/2))
  have ht : S < n * (δ/2) := (div_lt_iff₀ (half_pos hδ)).mp hn
  exact hbad (restrict_nearby h.positive (by unfold T; linarith) (hstep n))


/-- This controls lifetimes from below. It does not assert that data
with a short lifetime form an open subset. -/
theorem lowerSemicontinuous_lifetime_of_common (ha : 0 < α) (hb : α < 1)
    (h0 : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ g : Data, low g ≤ M → ExistsThrough α g δ) :
    LowerSemicontinuous (lifetime α) := by
  intro f b hb'
  obtain ⟨S,hs⟩ := lt_iSup_iff.mp hb'
  obtain ⟨hS,hbS⟩ := lt_iSup_iff.mp hs
  filter_upwards [(isOpen_existsThrough_of_common ha hb h0 S).mem_nhds hS] with g hg
  exact hbS.trans_le (closed_le_lifetime hg)

section Families

variable {X : Type*} [TopologicalSpace X] {F : X → Data}
    {Θ : X → ScalarPath} {U : X → VectorPath}

/-- Continuity as paths in the Schwartz space, endowed with the
compact-open topology in the time variable. -/
theorem continuous_paths (ha : 0 < α) (hb : α < 1)
    (hf : Continuous F) (h : ∀ a, Solves α (F a) S (Θ a) (U a)) :
    Continuous (fun a : X =>
      (⟨fun t => Θ a t.val, (h a).decay.domRestrict⟩ : C(Icc (0:ℝ) S, Data))) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_family ha hb hf h).1

/-- Joint continuity on a compact time interval gives a common
neighborhood of the parameter for every time. -/
theorem eventually_uniform_time {G : X × Icc (0:ℝ) S → ℝ} {a : X} {ε : ℝ}
    (hc : Continuous G) (he : ∀ t, G (a,t) < ε) :
    ∀ᶠ b in 𝓝 a, ∀ t, G (b,t) < ε := by
  have hs : ({a} : Set X) ×ˢ univ ⊆ G ⁻¹' Iio ε := by
    rintro ⟨b,t⟩ ⟨(rfl : b = a),_⟩
    exact he t
  obtain ⟨u, v, hu, _, hau, htv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_Iio.preimage hc) hs
  exact eventually_of_mem (hu.mem_nhds (singleton_subset_iff.mp hau)) fun _ hb t =>
    huv (mk_mem_prod hb (htv (mem_univ t)))


/-- Every spatial derivative of the velocity converges uniformly over
the entire plane and all times in the common interval. -/
theorem uniform_velocity_derivatives (ha : 0 < α) (hb : α < 1)
    (hf : Continuous F) (h : ∀ a, Solves α (F a) S (Θ a) (U a))
    (a : X) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ x : E,
      ‖iteratedFDeriv ℝ m (U b t) x - iteratedFDeriv ℝ m (U a t) x‖ < ε := by
  let G := fun z : X × Icc (0:ℝ) S =>
    Comparison.constant α * Comparison.size 0 m (Θ z.1 z.2.val - Θ a z.2.val)
  have hc : Continuous G :=
    continuous_const.mul ((Comparison.continuous_size 0 m).comp
      (((continuous_family ha hb hf h).1).sub ((h a).decay.domRestrict.comp continuous_snd)))
  have he (t) : G (a,t) < ε := by simpa [G,Comparison.size] using hε
  filter_upwards [eventually_uniform_time hc he] with b hb'
  intro t ht x
  rw [← dist_eq_norm, dist_comm, ((h a).law t ht).eq_velocity, ((h b).law t ht).eq_velocity]
  exact (Dependence.dist_velocity_tensor ha hb m _ _ x).trans_lt (hb' ⟨t,ht⟩)

end Families


/-- The set of data regular up to and including `S` is open. -/
theorem isOpen_existsThrough (ha : 0 < α) (hb : α < 1) (S : ℝ) :
    IsOpen {g : Data | ExistsThrough α g S} :=
  isOpen_existsThrough_of_common ha hb (common_interval ha hb) S

theorem lowerSemicontinuous_lifetime (ha : 0 < α) (hb : α < 1) :
    LowerSemicontinuous (lifetime α) :=
  lowerSemicontinuous_lifetime_of_common ha hb (common_interval ha hb)

/-- On a neighborhood of a regular datum the maximal solutions have the
same common time interval, with continuity of paths and uniform convergence
of velocity derivatives. -/
theorem regular_neighborhood (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) :
    ∃ W : Set Data, IsOpen W ∧ ∃ hf : f ∈ W, ∃ Θ : W → ScalarPath, ∃ U : W → VectorPath,
      (∀ g, Maximal α g.val (Θ g) (U g)) ∧
      (∃ l : ∀ g, Solves α g.val S (Θ g) (U g),
        Continuous (fun g =>
          (⟨fun t => Θ g t.val, (l g).decay.domRestrict⟩ : C(Icc (0:ℝ) S, Data)))) ∧
      EqOn (Θ ⟨f,hf⟩) θ (Icc 0 S) ∧ EqOn (U ⟨f,hf⟩) u (Icc 0 S) ∧
      ∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ g in 𝓝 (⟨f,hf⟩ : W), ∀ t ∈ Icc 0 S, ∀ x : E,
        ‖iteratedFDeriv ℝ m (U g t) x - iteratedFDeriv ℝ m (u t) x‖ < ε := by
  let W := {g : Data | ExistsThrough α g S}
  let a : W := ⟨f,θ,u,h⟩
  choose Θ U hm using fun g : W => exists_maximal ha hb g.val
  have l (g : W) := (hm g).solves S h.positive ((hm g).extendible S g.property)
  obtain ⟨hθ,hu⟩ := unique_closed ha hb (l a) h
  refine ⟨W,isOpen_existsThrough ha hb S,a.property,Θ,U,hm,
    ⟨l,continuous_paths ha hb continuous_subtypeVal l⟩,hθ,hu,?_⟩
  intro m ε hε
  filter_upwards [uniform_velocity_derivatives ha hb continuous_subtypeVal l a m hε] with g hg
  intro t ht x
  rw [← hu ht]
  exact hg t ht x


/-- A second, independently prescribed scalar can be transported by the
physical velocity up to the same closed endpoint. -/
theorem exists_passive_path (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) (g : Data) :
    ∃ ψ : ScalarPath, ContinuousOn ψ (Icc 0 S) ∧
      Passive S (pull g) (fun t => pull (ψ t)) (pullVelocity u) := by
  obtain ⟨C,hC,hK⟩ := K_bound ha hb
  have hv := physical ha hb h
  obtain ⟨M,hM⟩ := hv.bounded
  obtain ⟨b,hb'⟩ := passive h.positive (smooth_pull g) hv.smooth hM
  have step : Step C S (pull g) (fun t => pull (θ t)) b (pullVelocity u) := by
    refine ⟨hb',?_,hv.bounded⟩
    intro t ht p A hA hB x
    have he : jet p (K α (pull (θ t))) = K α (jet p (pull (θ t))) :=
      jet_KV ha hb (a := fun _ => pull (θ t)) (reg_pull 1 (θ t) [])
        p (left_mem_Icc.mpr zero_le_one)
    rw [pullVelocity_eq h ht, he]
    exact hK _ A (jet_smooth (smooth_pull _) p).continuous hA hB x
  have hr (p : Word) : R0 S true (J p b).uncurry := by
    refine ⟨(hb'.jet_smooth p).continuousOn,fun k _ => ?_⟩
    obtain ⟨D,hD,hd⟩ := step.frozen_jets (zero_le_one.trans hC) (pull_bound g)
      (Dependence.uniform_gauge h.decay 2) k p.length
    exact ⟨D,hD,fun z hz => hd z.1 hz.1 p le_rfl z.2⟩
  obtain ⟨ψ,hψ,he⟩ := schwartz_path hb'.smooth hr
  exact ⟨ψ,hψ,hb'.congr_scalar he⟩

theorem passive_path_unique (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) {g : Data} {ψ χ : ScalarPath}
    (p : Passive S (pull g) (fun t => pull (ψ t)) (pullVelocity u))
    (q : Passive S (pull g) (fun t => pull (χ t)) (pullVelocity u)) :
    EqOn ψ χ (Icc 0 S) := by
  intro t ht
  have he := ((physical ha hb h).pullback p ht).trans ((physical ha hb h).pullback q ht).symm
  ext x
  simpa only [pull,L.apply_symm_apply] using congrFun he (L.symm x)


namespace Dependence

/-- A finite collection of passive derivatives is controlled by initial
Schwartz seminorms of both the active and passive scalars. -/
theorem stability_passive (ha : 0 < α) (hb : α < 1)
    (h : Solves α f S θ u) {g : Data} {ψ : ScalarPath}
    (hc : ContinuousOn ψ (Icc 0 S))
    (p : Passive S (pull g) (fun t => pull (ψ t)) (pullVelocity u))
    (k m : ℕ) :
    ∃ M N : ℝ, 0 < M ∧ 0 < N ∧
      ∀ {f' g' : Data} {θ' ψ' : ScalarPath} {u' : VectorPath},
        Solves α f' S θ' u' → ContinuousOn ψ' (Icc 0 S) →
        Passive S (pull g') (fun t => pull (ψ' t)) (pullVelocity u') →
        M * gauge 2 m (f' - f) ≤ 1 →
        N * (M * gauge 2 m (f' - f) + gauge k m (g' - g)) ≤ 1 →
        ∀ t ∈ Icc 0 S,
          AtMost k m (pull (ψ' t - ψ t))
            (N * (M * gauge 2 m (f' - f) + gauge k m (g' - g))) := by
  obtain ⟨M,hM,hactive⟩ := stability_words ha hb h (le_refl 2) m
  obtain ⟨F,hF,hf⟩ := uniform_gauge h.decay 2 (m+1)
  obtain ⟨G,hG,hg⟩ := uniform_gauge hc k (m+1)
  obtain ⟨C,hC,hK⟩ := K_bound ha hb
  have hC' := zero_le_one.trans hC
  let A := F + G
  let B := growth C A k m + 1
  have hA : 0 ≤ A := add_nonneg hF hG
  have hB : 0 < B := by unfold B growth; positivity
  refine ⟨M,2 * Real.exp (2 * B * S),hM,by positivity,?_⟩
  intro f' g' θ' ψ' u' h' hc' p' hd hs t ht i hi x
  let d := M * gauge 2 m (f' - f)
  let D := d + gauge k m (g' - g)
  have hd₀ : 0 ≤ d := mul_nonneg hM.le (gauge_nonneg ..)
  have hD : gauge k m (g' - g) ≤ D := le_add_of_nonneg_left hd₀
  have hD₀ := (gauge_nonneg _ _ _).trans hD

  have hf' (s) (hs : s ∈ Icc 0 S) : AtMost 2 (m+1) (pull (θ s)) A :=
    fun j hj y => (hf s hs j hj y).trans (le_add_of_nonneg_right hG)
  have hg' (s) (hs : s ∈ Icc 0 S) : AtMost k (m+1) (pull (ψ s)) A :=
    fun j hj y => (hg s hs j hj y).trans (le_add_of_nonneg_left hF)
  have he := compare_passive p p' hc hc' hA hC' hD hg' (by
    intro s hst r hr _ y
    have hdr : d ≤ r := (le_add_of_nonneg_right (gauge_nonneg _ _ _)).trans hr
    refine velocity_pair ha hb hK h h' hst hA (hD₀.trans hr) le_rfl (hf' s hst) ?_ y
    intro j hj z
    exact (hactive h' hd s hst j hj z).trans hdr) i hi t ht x
  have he' := Comparison.undo_discount ht hB hD₀ he hs
  rw [abs_weighted] at he'
  exact he'

end Dependence


section PassiveDependence

variable {X : Type*} [TopologicalSpace X] {F G : X → Data}
    {Θ Ψ : X → ScalarPath} {U : X → VectorPath}

open Dependence

theorem continuous_passive (ha : 0 < α) (hb : α < 1)
    (hf : Continuous F) (hg : Continuous G) (h : ∀ a, Solves α (F a) S (Θ a) (U a))
    (hc : ∀ a, ContinuousOn (Ψ a) (Icc 0 S))
    (hp : ∀ a, Passive S (pull (G a)) (fun t => pull (Ψ a t)) (pullVelocity (U a))) :
    Continuous (fun z : X × Icc (0:ℝ) S => Ψ z.1 z.2.val) := by
  rw [continuous_iff_continuousAt]
  intro z
  let H : Data →L[ℝ] SchwartzMap Point ℝ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L
  have ht : Tendsto (fun q : X × Icc (0:ℝ) S =>
      H (Ψ q.1 q.2.val - Ψ z.1 q.2.val)) (𝓝 z) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ Point ℝ).tendsto_nhds]
    rintro ⟨k,m⟩ ε hε
    obtain ⟨M,N,hM,hN,hm⟩ := stability_passive ha hb (h z.1) (hc z.1) (hp z.1) k m
    let d := fun q : X × Icc (0:ℝ) S => M * gauge 2 m (F q.1 - F z.1)
    let D := fun q : X × Icc (0:ℝ) S => N * (d q + gauge k m (G q.1 - G z.1))
    have hd : Continuous d :=
      continuous_const.mul ((continuous_gauge _ _).comp
        ((hf.comp continuous_fst).sub continuous_const))
    have hD : Continuous D :=
      continuous_const.mul (hd.add ((continuous_gauge _ _).comp
        ((hg.comp continuous_fst).sub continuous_const)))
    have hd' : Tendsto d (𝓝 z) (𝓝 0) := by
      have hz : d z = 0 := by simp [d,gauge_zero]
      simpa only [hz] using hd.tendsto z
    have hD' : Tendsto D (𝓝 z) (𝓝 0) := by
      have hz : D z = 0 := by simp [D,d,gauge_zero]
      simpa only [hz] using hD.tendsto z
    have hv : Tendsto (fun q => 2^m * D q) (𝓝 z) (𝓝 0) := by
      simpa only [mul_zero] using hD'.const_mul (2^m)
    filter_upwards [hd'.eventually (gt_mem_nhds zero_lt_one),
      hD'.eventually (gt_mem_nhds zero_lt_one), hv.eventually (gt_mem_nhds hε)] with q hq hq' he
    have hn : 0 ≤ D q := mul_nonneg hN.le
      (add_nonneg (mul_nonneg hM.le (gauge_nonneg _ _ _)) (gauge_nonneg _ _ _))
    rw [sub_zero]
    exact (seminorm_of_atMost (g := H (Ψ q.1 q.2.val - Ψ z.1 q.2.val)) (k := k) (m := m) hn
      (hm (h q.1) (hc q.1) (hp q.1) hq.le hq'.le q.2.val q.2.property)).trans_lt he

  let T : SchwartzMap Point ℝ →L[ℝ] Data :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.symm
  have hd := (T.continuous.tendsto 0).comp ht
  have he (a : Data) : T (H a) = a := by
    ext x
    change a (L (L.symm x)) = a x
    rw [L.apply_symm_apply]
  have hr : Continuous (fun q : X × Icc (0:ℝ) S => Ψ z.1 q.2.val) :=
    (hc z.1).domRestrict.comp continuous_snd
  simpa only [ContinuousAt, Function.comp_def, map_zero, he, zero_add, sub_add_cancel] using
    hd.add (hr.tendsto z)

/-- Simultaneous existence and continuity in both initial data for the
passive transport driven by a family of physical solutions. -/
theorem passive_paths (ha : 0 < α) (hb : α < 1)
    (hf : Continuous F) (hg : Continuous G) (h : ∀ a, Solves α (F a) S (Θ a) (U a)) :
    ∃ Ψ : X → ScalarPath, ∃ hc : ∀ a, ContinuousOn (Ψ a) (Icc 0 S),
      (∀ a, Passive S (pull (G a)) (fun t => pull (Ψ a t)) (pullVelocity (U a))) ∧
      Continuous (fun a =>
        (⟨fun t => Ψ a t.val, (hc a).domRestrict⟩ : C(Icc (0:ℝ) S, Data))) := by
  choose Ψ hc hp using fun a => exists_passive_path ha hb (h a) (G a)
  exact ⟨Ψ,hc,hp,ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_passive ha hb hf hg h hc hp)⟩

/-- The passive family in the original Euclidean coordinates. Its value
is the initial function composed with the inverse physical flow, and the
equation holds with one-sided derivatives at both time faces. -/
theorem continuous_passive_pullback (ha : 0 < α) (hb : α < 1)
    (hf : Continuous F) (hg : Continuous G) (h : ∀ a, Solves α (F a) S (Θ a) (U a)) :
    ∃ Ψ : X → C(Icc (0:ℝ) S, Data), Continuous Ψ ∧
      (∀ a t x, Ψ a t x = G a (L ((physical ha hb (h a)).backward t.val (L.symm x)))) ∧
      ∃ ψ : X → ScalarPath, (∀ a t, Ψ a t = ψ a t.val) ∧
      (∀ a, ψ a 0 = G a) ∧
      (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × E => ψ a p.1 p.2) (Icc 0 S ×ˢ univ)) ∧
      (∀ a, ∀ t ∈ Icc 0 S, ∀ x : E, HasDerivWithinAt (fun r => ψ a r x)
        (-(fderiv ℝ (ψ a t : E → ℝ) x (U a t x))) (Icc 0 S) t) := by
  obtain ⟨ψ,hc,hp,hΨ⟩ := passive_paths ha hb hf hg h
  refine ⟨_,hΨ,?_,ψ,fun _ _ => rfl,fun a => initial_of_passive (hp a),?_,?_⟩
  · intro a t x
    have he := (physical ha hb (h a)).pullback (hp a) t.property
    change ψ a t.val x = _
    simpa only [Function.comp_apply,pull,L.apply_symm_apply] using congrFun he (L.symm x)
  · intro a
    let B : ℝ × E → Z := fun p => (p.1, L.symm p.2)
    have hB : ContDiff ℝ ∞ B := contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)
    have hm : MapsTo B (Icc 0 S ×ˢ univ) (Slab S) := fun _ ht => ⟨ht.1,trivial⟩
    refine ((hp a).smooth.comp hB.contDiffOn hm).congr ?_
    intro q _
    change ψ a q.1 q.2 = ψ a q.1 (L (L.symm q.2))
    rw [L.apply_symm_apply]
  · intro a t ht x
    have hd := (hp a).transport t ht (L.symm x)
    rw [pull_deriv,pullVelocity,L.apply_symm_apply,L.apply_symm_apply] at hd
    simpa only [pull,L.apply_symm_apply] using hd

end PassiveDependence

end Gsqg.Plane.Local
