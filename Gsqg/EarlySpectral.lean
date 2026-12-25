module

public import Gsqg.EarlyLate

@[expose] public section

/-!
# From extended path convergence to the physical graphs (§5.11, Step 4)

The paths below carry no analytic weight. The frequency integral is
outside the time supremum and uses the mixed measure, including all
integer atoms. The left endpoint of the common interval compares
the two physical joining values on the whole plane.
-/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal
namespace Gsqg.EarlySpectral

open VerticalJet (domain Jet)
open StarProduct (synth)
open GraphIncrement (profile)
open Mixed (mixed)
open EarlyLate (Graphs Converges joined)
open ClockContinuity (vel)
open TimeChange (clock freq)
open LevelGraph (bands)
open MovingFrame (Frame Mat)
open EarlyHigher (Time)
open EarlyKernel (Domain)

section Integral

variable {I : Type*} [MetricSpace I] [CompactSpace I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure ℝ} {F G : ℝ → C(I,E)}

omit [NormedSpace ℂ E] in
theorem evaluated (h : Integrable F μ) (t : I) :
    Integrable (fun k => F k t) μ :=
  h.norm.mono' ((continuous_eval_const t).comp_aestronglyMeasurable h.1)
    (Eventually.of_forall fun k => (F k).norm_coe_le_norm _)

/-- The inverse Fourier factor has absolute value one uniformly in
the entire horizontal direction. -/
theorem synth_le {f g : ℝ → E} (hf : Integrable f μ) (hg : Integrable g μ) (x : ℝ) :
    dist (synth μ f x) (synth μ g x) ≤ ∫ k, ‖f k - g k‖ ∂μ := by
  unfold synth
  rw [dist_eq_norm,← integral_sub (Push.integrable_phase (S := fun k => k) hf measurable_id x)
    (Push.integrable_phase (S := fun k => k) hg measurable_id x)]
  apply norm_integral_le_of_norm_le (hf.sub hg).norm
  filter_upwards with k
  simp only [← smul_sub,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,Pi.sub_apply,le_refl]

omit [NormedSpace ℂ E] in
theorem modulus (hf : Integrable F μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t s : I, dist t s < δ → (∫ k, ‖F k t - F k s‖ ∂μ) < ε := by
  let d (p : I × I) := ∫ k, ‖F k p.1 - F k p.2‖ ∂μ
  have hd : Continuous d := by
    unfold d
    refine continuous_of_dominated (F := fun p : I × I => fun k => ‖F k p.1 - F k p.2‖)
      (fun p => ((evaluated hf p.1).sub (evaluated hf p.2)).norm.1) ?_
      (hf.norm.add hf.norm) ?_
    · intro p
      filter_upwards with k
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add ((F k).norm_coe_le_norm _)
        ((F k).norm_coe_le_norm _))
    · filter_upwards with k
      exact (((F k).continuous.comp continuous_fst).sub ((F k).continuous.comp continuous_snd)).norm
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hd) ε hε
  refine ⟨δ,hδ,fun t s hts => ?_⟩
  have hh := h (a := (t,s)) (b := (t,t)) (by simpa [Prod.dist_eq,dist_comm s t] using hts)
  have he : d (t,t) = 0 := by simp [d]
  rw [he,Real.dist_eq,sub_zero] at hh
  exact lt_of_le_of_lt (le_abs_self _) hh

theorem synth_path (hf : Integrable F μ) (hg : Integrable G μ) (x : ℝ) (t : I) :
    dist (synth μ (fun k => F k t) x) (synth μ (fun k => G k t) x) ≤
      ∫ k, ‖F k - G k‖ ∂μ := by
  refine (synth_le (evaluated hf t) (evaluated hg t) x).trans ?_
  exact integral_mono (((evaluated hf t).sub (evaluated hg t)).norm) (hf.sub hg).norm
    (fun k => (F k - G k).norm_coe_le_norm t)

end Integral

section Graph

abbrev Scale (Q : ℝ) := Icc (-(Q^2)) (0:ℝ)
abbrev J (e : ℝ) := Jet (domain e) 1
abbrev Fourier (Q e : ℝ) := ℝ → C(Scale Q,J e)

variable {X : Type*} {Q e T : ℝ} {τ : X → ℝ} {ν : X → ℝ → ℝ}
  {G : X → LevelGraph.Point → ℝ} {u : ℕ → X} {x : X}

def ordinate (U : Fourier Q e) (s : Scale Q) (a y : ℝ) :=
  (profile (synth mixed (fun k => U k s) a) y).re

theorem graph_le (U V : Fourier Q e) (s t : Scale Q) (a : ℝ)
    {y : ℝ} (hy : y ∈ bands e) :
    dist (ordinate U s a y) (ordinate V t a y) ≤
      dist (synth mixed (fun k => U k s) a) (synth mixed (fun k => V k t) a) := by
  rw [Real.dist_eq,dist_eq_norm,ordinate,ordinate,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (GraphIncrement.norm_profile_sub _ _ (by rwa [LevelVelocity.domain_eq]))

theorem same_time {U V : Fourier Q e} (hU : Integrable U mixed)
    (hV : Integrable V mixed) (s : Scale Q) (a : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    dist (ordinate U s a y) (ordinate V s a y) ≤ ∫ k, ‖U k - V k‖ ∂mixed :=
  (graph_le U V s s a hy).trans (synth_path hU hV a s)

/-- The representation includes the constant left extension as used
in Step 3. Each interval ends at s = 0. -/
structure Represents (T Q e : ℝ) (τ : X → ℝ) (ν : X → ℝ → ℝ)
    (G : X → LevelGraph.Point → ℝ) (U : X → Fourier Q e) : Prop where
  member : ∀ x, Integrable (U x) mixed
  domain : ∀ x, ∀ t ∈ Icc (τ x) T, clock T (ν x) t ∈ Scale Q
  graph : ∀ x, ∀ t ∈ Icc (τ x) T, ∀ s : Scale Q,
    max s.val (clock T (ν x) (τ x)) = clock T (ν x) t →
    ∀ a, ∀ y ∈ bands e, G x ((t,a),y) = ordinate (U x) s a y

def Primed (U : X → Fourier Q e) (x : X) (u : ℕ → X) :=
  Tendsto (fun n => ∫ k, ‖U x k - U (u n) k‖ ∂mixed) atTop (𝓝 0)

variable {U : X → Fourier Q e}

theorem Represents.trace (h : Represents T Q e τ ν G U) (ht : ∀ x, τ x ≤ T)
    (x : X) (a : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    G x ((τ x,a),y) = ordinate (U x)
      ⟨-(Q^2),left_mem_Icc.mpr (neg_nonpos.mpr (sq_nonneg _))⟩ a y := by
  have hm : τ x ∈ Icc (τ x) T := left_mem_Icc.mpr (ht x)
  exact h.graph x _ hm _ (max_eq_right (h.domain x _ hm).1) a y hy

theorem Represents.converges (h : Represents T Q e τ ν G U)
    (ht : ∀ x, 0 ≤ τ x) (hc : ∀ x, TimeChange.Change (τ x) T (ν x))
    (hu : Primed U x u)
    (hk : TendstoUniformlyOn (fun n => clock T (ν (u n))) (clock T (ν x)) atTop (Icc 0 T)) :
    Converges τ T e G x u := by
  intro ε hε
  have hp := half_pos hε
  obtain ⟨δ,hδ,hd⟩ := modulus (h.member x) hp
  unfold Primed at hu
  filter_upwards [hu.eventually (gt_mem_nhds hp), Metric.tendstoUniformlyOn_iff.mp hk δ hδ]
    with n hn he t hm a y hy
  have hm₁ : t ∈ Icc (τ x) T := ⟨(le_max_right _ _).trans hm.1,hm.2⟩
  have hm₂ : t ∈ Icc (τ (u n)) T := ⟨(le_max_left _ _).trans hm.1,hm.2⟩
  let s : Scale Q := ⟨clock T (ν x) t,h.domain x t hm₁⟩
  let r : Scale Q := ⟨clock T (ν (u n)) t,h.domain (u n) t hm₂⟩
  have hs : dist s r < δ := he _ ⟨(ht x).trans hm₁.1,hm.2⟩
  have hmax (z : X) (hz : t ∈ Icc (τ z) T) :
      max (clock T (ν z) t) (clock T (ν z) (τ z)) = clock T (ν z) t :=
    max_eq_left ((hc z).strict.monotoneOn (left_mem_Icc.mpr (hc z).start) hz hz.1)
  rw [h.graph _ _ hm₁ s (hmax _ hm₁) _ _ hy,h.graph _ _ hm₂ r (hmax _ hm₂) _ _ hy]
  refine (dist_triangle _ (ordinate (U x) r a y) _).trans ?_
  have hb := (graph_le (U x) (U x) s r a hy).trans
    (synth_le (evaluated (h.member x) s) (evaluated (h.member x) r) a)
  exact (add_le_add (hb.trans (hd s r hs).le)
    ((same_time (h.member x) (h.member (u n)) r a hy).trans hn.le)).trans_eq (add_halves _)

/-- The integral definition agrees with convergence in the Bochner
space used by Lemma 5.12, with no choice of pointwise representatives
outside an almost-everywhere set. -/
theorem primed_iff (hf : ∀ i, Integrable (U i) mixed) :
    Primed U x u ↔ Tendsto (fun n => (hf (u n)).toL1 (U (u n))) atTop
      (𝓝 ((hf x).toL1 (U x))) := by
  rw [tendsto_iff_dist_tendsto_zero, Primed]
  have he (n : ℕ) :
      dist ((hf (u n)).toL1 (U (u n))) ((hf x).toL1 (U x)) =
        ∫ k, ‖U x k - U (u n) k‖ ∂mixed := by
    rw [dist_comm,dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf x).toL1 (U x)) ((hf (u n)).toL1 (U (u n))),
      (hf x).coeFn_toL1,(hf (u n)).coeFn_toL1] with k hk h₁ h₂
    rw [hk,Pi.sub_apply,h₁,h₂]
  simp_rw [he]

theorem Primed.add {V : X → Fourier Q e} (hU : ∀ i, Integrable (U i) mixed)
    (hV : ∀ i, Integrable (V i) mixed) (h : Primed U x u) (h' : Primed V x u) :
    Primed (U + V) x u := by
  have hsum (i : X) : Integrable ((U+V) i) mixed := (hU i).add (hV i)
  have he (i : X) : (hsum i).toL1 ((U+V) i) = (hU i).toL1 (U i) + (hV i).toL1 (V i) := by
    apply Lp.ext
    filter_upwards [(hsum i).coeFn_toL1,Lp.coeFn_add ((hU i).toL1 (U i))
      ((hV i).toL1 (V i)),(hU i).coeFn_toL1,(hV i).coeFn_toL1] with k hk h' h₁ h₂
    rw [hk,h']
    simp only [Pi.add_apply,h₁,h₂]
  apply (primed_iff hsum).mpr
  simp_rw [he]
  exact ((primed_iff hU).mp h).add ((primed_iff hV).mp h')

/-- It suffices to compare to the original synthesis on its genuine
time interval and to require the fixed constant extension to its left
as an almost-everywhere identity of coefficients. -/
theorem Represents.of_original
    (hi : ∀ x, Integrable (U x) mixed) (hc : ∀ x, TimeChange.Change (τ x) T (ν x))
    (hlo : ∀ x, -(Q^2) ≤ clock T (ν x) (τ x))
    (he : ∀ x, ∀ᵐ k ∂mixed, ∀ r s : Scale Q,
      r.val ≤ s.val → s.val = clock T (ν x) (τ x) → U x k r = U x k s)
    (hg : ∀ x, ∀ t ∈ Icc (τ x) T, ∀ s : Scale Q, s.val = clock T (ν x) t →
      ∀ a, ∀ y ∈ bands e, G x ((t,a),y) = ordinate (U x) s a y) :
    Represents T Q e τ ν G U := by
  have hm (x) (t) (ht : t ∈ Icc (τ x) T) : clock T (ν x) t ∈ Scale Q := by
    have ht' : clock T (ν x) t ∈ TimeChange.span (τ x) T (ν x) := by
      rw [← (hc x).onto]
      exact mem_image_of_mem _ ht
    exact ⟨(hlo x).trans ht'.1,ht'.2⟩
  refine ⟨hi,hm,?_⟩
  intro x t ht s hs a y hy
  rcases le_total (clock T (ν x) (τ x)) s.val with h|h
  · exact hg x t ht s ((max_eq_left h).symm.trans hs) a y hy
  let r : Scale Q := ⟨clock T (ν x) t,hm x t ht⟩
  have hr : r.val = clock T (ν x) (τ x) := hs.symm.trans (max_eq_right h)
  rw [hg x t ht r rfl a y hy]
  unfold ordinate
  have hh : synth mixed (fun k => U x k s) a = synth mixed (fun k => U x k r) a := by
    unfold synth
    apply integral_congr_ae
    filter_upwards [he x] with k hk
    rw [hk s r (h.trans_eq hr.symm) hr]
  rw [hh]

end Graph

section Sequence

variable {X : Type*} {T M H α D C d R γ c₁ L f Q Q₀ B C₀ l c e a target : ℝ}
    {F₀ : Weighted.Front}
    {A : X → ℝ → Mat} {F : ∀ x, Frame T (A x)}
    {τ : X → ℝ} {b₀ : X → ℝ → ℝ} {m : ℕ}
    {q : X × Time T → StripProjection.Class α D C d R} {θ : X × Time T → ExteriorGaussian.Source}
    {ht : ∀ x, τ x ∈ Icc 0 T} {w : ∀ x, Domain (τ x) → ℝ}
    {G : X → LevelGraph.Point → ℝ} {V : X → Velocity} {x : X} {u : ℕ → X}
    {U : X → Fourier Q₀ F₀.ε}

/-- The two joining times can be in either order. The resulting
convergence is global in space since the horizontal argument is
identical at the assigned frequency threshold. -/
theorem join (h : Graphs F₀ F M H f Q q θ G w V)
    (hc : Represents T Q₀ F₀.ε τ (vel α H F) G U)
    (ha : ∀ y, ClockContinuity.lam f F y (τ y) = target)
    (hu : Primed U x u) :
    TendstoUniformly (fun n => joined F₀ F f G w (u n) (τ (u n)))
      (joined F₀ F f G w x (τ x)) atTop := by
  obtain ⟨P,hp⟩ := LevelVelocity.front_bound F₀
  have hf (y : X) := LevelVelocity.frequency (F y) (h.mat y)
    ((h.time y).1.trans (h.time y).2) h.positive
    (show Icc (τ y) T ⊆ Icc 0 T from Icc_subset_Icc (h.time y).1.le le_rfl)
  have ht (y : X) : τ y ≤ T := (h.time y).2.le
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hε (4*(P:ℝ))
  unfold Primed at hu
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with n hn z
  rw [h.late (le_refl (τ x)),h.late (le_refl (τ (u n)))]
  refine lt_of_le_of_lt (EarlyLate.W_distance (X := z.1) (X' := z.1) (Y := z.2)
    (h.scalar x).admissible (h.scalar (u n)).admissible (uniqueDiffOn_Icc (h.time x).2)
    (uniqueDiffOn_Icc (h.time (u n)).2) (hf x).1 (hf (u n)).1
    (left_mem_Icc.mpr (ht x)) (left_mem_Icc.mpr (ht (u n))) hp hδ.le ?_) hd
  intro y hy
  have he : freq f T (F x).g (τ x) = freq f T (F (u n)).g (τ (u n)) :=
    (ha x).trans (ha (u n)).symm
  rw [he,hc.trace ht x _ hy,hc.trace ht (u n) _ hy]
  exact (same_time (hc.member x) (hc.member (u n)) _ _ hy).trans hn.le

variable [TopologicalSpace X] [FirstCountableTopology X]

/-- Reduction of (S5) to extended spectral convergence, with
projection and data topologies as in §5.11. -/
theorem outputs (h : Graphs F₀ F M H f Q q θ G w V)
    (hs : EarlyData.Solved m l c B C₀ M H f GevreyBump.ρ F q θ ht w)
    (hd : EarlyData.Data M γ c₁ L q θ)
    (hcoeff : ClockContinuity.Coefficients α H f Q₀ F b₀ τ)
    (hclock : ∀ x, TimeChange.Change (τ x) T (vel α H F x))
    (hc : Represents T Q₀ F₀.ε τ (vel α H F) G U)
    (hv : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → Primed U x u)
    (he : 0 < e) (ha : 0 < a) :
    (∀ z, Continuous fun x => EarlyData.initial R e a w x z) ∧
    (∀ k, Continuous fun x => UniformFun.ofFun
      (iteratedFDeriv ℝ k (EarlyData.initial R e a w x))) ∧
    Continuous fun x => UniformFun.ofFun
      (EarlyData.matrix α d GevreyBump.ρ T (joined F₀ F f G w) x) := by
  exact h.outputs hs hd hcoeff (fun u x hu =>
    hc.converges (fun y => (ht y).1) hclock (hv u x hu) (hcoeff.limits h.positive ht hu).clock)
    he ha

end Sequence
end Gsqg.EarlySpectral
