module

public import Gsqg.LateSelection

@[expose] public section

/-!
# The moving left endpoint in §5.11, Step 3(c)

At each nonexceptional frequency the positive selector is evaluated
on the whole fixed interval by constant continuation to the left.
The same canonical terminal data are used as in LateSelection.
The negative frequencies are recovered from reality, and zero is
handled separately since it is an atom of the mixed measure.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Topology
namespace Gsqg.LateSelectorLimit

open Weighted (Front both)
open LateSelection (Source Problem Regular)
open LateSpace (Params J ae_neg)
open Mixed (mixed)
open GraphNegative (jet)
open GraphContinuity (Forcing)
open GraphRegular (tests)
open EvolutionContinuity (extend)

set_option maxHeartbeats 900000
set_option maxRecDepth 4200

variable {F : Front} {p : Params} {a : ℕ → p.I} {S : Problem F p}

/-- The reference interval is not changed. Only the first active time moves. -/
abbrev move (p : Params) (a : p.I) : Params := {p with a := a.val, ha := a.property}

structure Moving (S : Problem F p) (a : ℕ → p.I) where
  lam : ℕ → ℝ → ℝ
  B : ℕ → ℝ → ℝ
  sl : ∀ n, EvolutionPhysical.Slab (a n) p.T p.Q S.Λ S.l (lam n) (B n)
  last : ∀ n, 0 < B n 0
  spectral : ∀ n, WaveTrace.Spectral S.hc S.cutoff p.μ
    (⟨a n,lam n,B n,sl n,last n⟩ : WaveTrace.Strip p.T p.Q S.Λ S.l)
  vary : WaveTrace.Converges
    (fun n => (⟨a n,lam n,B n,sl n,last n⟩ : WaveTrace.Strip p.T p.Q S.Λ S.l)) S.strip

abbrev Moving.problem (W : Moving S a) (n : ℕ) : Problem F (move p (a n)) where
  α := S.α
  ha := S.ha
  h1 := S.h1
  l := S.l
  Λ := S.Λ
  lam := W.lam n
  B := W.B n
  sl := W.sl n
  last := W.last n
  R := S.R
  hR := S.hR
  hc := S.hc
  growth := S.growth
  inverse := S.inverse
  spectral := W.spectral n

/-- Package an actual sequence of physical strips with common scales. -/
def Moving.ofStrips (S : Problem F p) {wn : ℕ → WaveTrace.Strip p.T p.Q S.Λ S.l}
    (hv : WaveTrace.Converges wn S.strip)
    (hs : ∀ i, WaveTrace.Spectral S.hc S.cutoff p.μ (wn i)) :
    Moving S (fun i => ⟨(wn i).start,(wn i).start_bound,(wn i).data.start_neg.le⟩) where
  lam i := (wn i).κ
  B i := (wn i).B
  sl i := (wn i).data
  last i := (wn i).positive
  spectral i := hs i
  vary := hv

theorem Moving.subseq (W : Moving S a) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    WaveTrace.Converges (fun i => (W.problem (σ i)).strip) S.strip :=
  ⟨W.vary.time.comp hσ,fun u hu => hσ.eventually (W.vary.stretch u hu),
    fun u hu => hσ.eventually (W.vary.shear u hu)⟩

theorem active (p : Params) {r : ℝ} (hr : r ∈ p.I) : max p.a r ∈ Icc p.a (0:ℝ) :=
  ⟨le_max_left _ _,max_le p.ha.2 hr.2⟩

def path (p : Params) (f : ℝ → J F) (hf : ContinuousOn f (Icc p.a 0)) :
    LateSpace.Path F p where
  toFun r := f (max p.a r)
  continuous_toFun := hf.comp_continuous (continuous_const.max continuous_subtypeVal)
    (fun r => active p r.property)

theorem path_limit {f : ℝ → J F} {fn : ℕ → ℝ → J F}
    (hn : ∀ i, ContinuousOn (fn i) (Icc (a i).val 0))
    (h : ContinuousOn f (Icc p.a 0))
    (ht : TendstoUniformlyOn (fun i r => fn i (max (a i).val r))
      (fun r => f (max p.a r)) atTop p.I) :
    Tendsto (fun i => path (move p (a i)) (fn i) (hn i)) atTop (𝓝 (path p f h)) :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp ht)

/-- The bound in the forcing space includes every member of the sequence. -/
def force (p : Params) (f : ℝ → J F) (hf : ContinuousOn f (Icc p.a 0))
    {M : ℝ} (hm : ‖path p f hf‖ ≤ M) : Forcing F 1 M p.a 0 where
  N := f
  nonneg := (norm_nonneg _).trans hm
  measurable := (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let r : p.I := ⟨t,p.ha.1.trans ht.1.le,ht.2⟩
    have hh := ((path p f hf).norm_coe_le_norm r).trans hm
    change ‖f (max p.a t)‖ ≤ M at hh
    rwa [max_eq_right ht.1.le] at hh

theorem selected_eq (S : Problem F p) (N : Source F) {k : ℝ} (hk : 0 < k)
    (h : ContinuousOn (N k) (Icc p.a 0)) {M : ℝ} (hm : ‖path p (N k) h‖ ≤ M)
    (t : p.I) :
    S.result N k t = extend p.a
      (WaveTrace.selected S.hc p.w.pos S.strip S.cutoff ⟨k,hk⟩ (force p (N k) h hm)) t := by
  rw [S.positive_eq N k hk ((force p (N k) h hm).integrable p.ha.2),← S.params_eq k hk]
  rfl

theorem at_interior {f : ℝ → J F} {fn : ℕ → ℝ → J F}
    (ht : TendstoUniformlyOn (fun i r => fn i (max (a i).val r))
      (fun r => f (max p.a r)) atTop p.I)
    (ha : Tendsto (fun i => (a i).val) atTop (𝓝 p.a))
    {t : ℝ} (hu : t ∈ Ioc p.a (0:ℝ)) :
    Tendsto (fun i => fn i t) atTop (𝓝 (f t)) := by
  have h := ht.tendsto_at (show t ∈ p.I from ⟨p.ha.1.trans hu.1.le,hu.2⟩)
  rw [max_eq_right hu.1.le] at h
  exact h.congr' ((ha.eventually (gt_mem_nhds hu.1)).mono
    (fun i hi => congrArg (fn i) (max_eq_right hi.le)))

abbrev Moving.reindex (W : Moving S a) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Moving S (fun i => a (σ i)) where
  lam i := W.lam (σ i)
  B i := W.B (σ i)
  sl i := W.sl (σ i)
  last i := W.last (σ i)
  spectral i := W.spectral (σ i)
  vary := W.subseq hσ

variable {Nn : ℕ → Source F} {N : Source F} {k : ℝ}

theorem path_tendsto {un : ℕ → LateSpace.Path F p} {u : LateSpace.Path F p} :
    Tendsto un atTop (𝓝 u) ↔ ∀ ε > 0, ∀ᶠ i in atTop, ∀ t : p.I, dist (u t) (un i t) < ε :=
  ContinuousMap.tendsto_iff_tendstoUniformly.trans Metric.tendstoUniformly_iff

theorem positive (W : Moving S a) (hk : 0 < k)
    (hr : k ∉ (tests S.hc S.strip.scene S.cutoff p.μ).exceptional)
    (hn : ∀ i, ContinuousOn (Nn i k) (Icc (a i).val 0))
    (h : ContinuousOn (N k) (Icc p.a 0))
    (ht : TendstoUniformlyOn (fun i r => Nn i k (max (a i).val r))
      (fun r => N k (max p.a r)) atTop p.I) :
    Tendsto (fun i => (W.problem i).result (Nn i) k) atTop (𝓝 (S.result N k)) := by
  let x := path p (N k) h
  let xn : ℕ → LateSpace.Path F p := fun i => path (move p (a i)) (Nn i k) (hn i)
  have hx : Tendsto xn atTop (𝓝 x) := path_limit hn h ht
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto xn hx).exists_norm_le
  let M := max C ‖x‖
  have hm : ∀ i, ‖xn i‖ ≤ M := fun i => (hC _ (mem_range_self i)).trans (le_max_left _ _)
  have h₀ : ‖x‖ ≤ M := le_max_right _ _
  have hu := WaveTrace.forced S.hc p.w.pos S.hR W.vary
    (k := ⟨k,hk⟩) hr (Nn := fun i => force (move p (a i)) (Nn i k) (hn i) (hm i))
    (N := force p (N k) h h₀)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht' => at_interior ht W.vary.time ht')
  apply (path_tendsto (p := p) (F := F)).mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu.uniform ε hε] with i hi r
  rw [selected_eq S N hk h h₀,selected_eq (W.problem i) (Nn i) hk (hn i) (hm i)]
  exact hi r r.property

/-- Reality of continuous representatives reaches both endpoints. -/
theorem reflection (S : Problem F p) (h : Regular p N)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ r ∈ p.I,
      N (-k) (max p.a r) = jet (both F) 1 (N k (max p.a r)) := by
  filter_upwards [h.real,hc,ae_neg hc] with k he hp hm hk r hr
  have hd : Icc p.a 0 ⊆ closure (interior (Icc p.a 0)) := by
    rw [interior_Icc,closure_Ioo S.sl.start_neg.ne]
  exact Measure.eqOn_of_ae_eq (he hk) (hm (neg_ne_zero.mpr hk))
    ((jet (both F) 1).continuous.comp_continuousOn (hp hk)) hd (active p hr)

theorem jet_dist (x y : J F) :
    dist (jet (both F) 1 x) (jet (both F) 1 y) = dist x y := by
  rw [dist_eq_norm,← map_sub,GraphNegative.jet_norm,dist_eq_norm]

theorem reflect_output (W : Moving S a) (σ : ℕ → ℕ)
    (ht : Tendsto (fun i => (W.problem (σ i)).result (Nn (σ i)) (-k)) atTop
      (𝓝 (S.result N (-k)))) :
    Tendsto (fun i => (W.problem (σ i)).result (Nn (σ i)) k) atTop (𝓝 (S.result N k)) := by
  apply (path_tendsto (p := p) (F := F)).mpr
  intro ε hε
  filter_upwards [(path_tendsto (p := p) (F := F)).mp ht ε hε] with i hi r
  rw [← S.real N k r,← (W.problem (σ i)).real (Nn (σ i)) k r,jet_dist]
  exact hi r

def MapsLimit (W : Moving S a) (Nn : ℕ → Source F) (N : Source F) (k : ℝ) :=
  ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
    TendstoUniformlyOn (fun i r => Nn (σ i) k (max (a (σ i)).val r))
      (fun r => N k (max p.a r)) atTop p.I →
    Tendsto (fun i => (W.problem (σ i)).result (Nn (σ i)) k) atTop
      (𝓝 (S.result N k))

theorem positive_limit (W : Moving S a)
    (hcn : ∀ n, ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (Nn n k) (Icc (a n).val 0))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, 0 < k → MapsLimit W Nn N k := by
  have hsrc : ∀ᵐ k ∂mixed, ∀ n, k ≠ 0 → ContinuousOn (Nn n k) (Icc (a n).val 0) :=
    ae_all_iff.mpr hcn
  have hreg : ∀ᵐ k ∂mixed, k ∉ (tests S.hc S.strip.scene S.cutoff p.μ).exceptional :=
    Exceptional.Spectral.ae_regular S.spectral |>.mono (fun _ hi => hi.1)
  filter_upwards [hreg,hsrc,hc] with k hr hpn hp hk σ hσ ht
  exact positive (W.reindex hσ) (N := N) (Nn := fun i => Nn (σ i)) hk hr
    (fun i => hpn (σ i) hk.ne') (hp hk.ne') ht

theorem zero_limit (W : Moving S a) : MapsLimit W Nn N 0 := by
  intro σ _ _
  have h : Tendsto (fun _ : ℕ => S.result N 0) atTop (𝓝 (S.result N 0)) := tendsto_const_nhds
  exact h.congr' (Eventually.of_forall fun i =>
    (S.zero N).trans ((W.problem (σ i)).zero (Nn (σ i))).symm)

theorem negative_limit (W : Moving S a) (hm : MapsLimit W Nn N (-k))
    (hsn : ∀ n, ∀ r ∈ p.I, Nn n (-k) (max (a n).val r) =
      jet (both F) 1 (Nn n k (max (a n).val r)))
    (hs : ∀ r ∈ p.I, N (-k) (max p.a r) = jet (both F) 1 (N k (max p.a r))) :
    MapsLimit W Nn N k := by
  intro σ hσ ht
  apply reflect_output W σ (Nn := Nn) (N := N) (k := k)
  apply hm σ hσ
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with i hi r hr'
  rw [hsn (σ i) r hr',hs r hr',jet_dist]
  exact hi r hr'

private theorem signed {P : ℝ → Prop} (h₀ : P 0)
    (hp : ∀ᵐ k ∂mixed, 0 < k → P k)
    (hm : ∀ᵐ k ∂mixed, k ≠ 0 → P (-k) → P k) :
    ∀ᵐ k ∂mixed, P k := by
  filter_upwards [hp,ae_neg hp,hm] with k h h' hi
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · exact h hk
  · exact h₀
  · exact hi hk.ne (h' (neg_pos.mpr hk))

/-- The null set is fixed before taking subsequences. In particular,
the zero frequency and all signed lattice modes survive this step. -/
theorem transfer (W : Moving S a)
    (hn : ∀ n, Regular (move p (a n)) (Nn n)) (h : Regular p N)
    (hcn : ∀ n, ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (Nn n k) (Icc (a n).val 0))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      TendstoUniformlyOn (fun i r => Nn (σ i) k (max (a (σ i)).val r))
        (fun r => N k (max p.a r)) atTop p.I →
      Tendsto (fun i => (W.problem (σ i)).result (Nn (σ i)) k) atTop
        (𝓝 (S.result N k)) := by
  change ∀ᵐ k ∂mixed, MapsLimit W Nn N k
  refine signed (P := MapsLimit W Nn N) (zero_limit W (Nn := Nn) (N := N))
    (positive_limit W (Nn := Nn) (N := N) hcn hc) ?_
  have hsym : ∀ᵐ k ∂mixed, ∀ n, k ≠ 0 → ∀ r ∈ p.I,
      Nn n (-k) (max (a n).val r) = jet (both F) 1 (Nn n k (max (a n).val r)) :=
    by
      apply ae_all_iff.mpr
      intro n
      have he := reflection (F := F) (p := move p (a n)) (N := Nn n)
        (W.problem n) (hn n) (hcn n)
      exact he
  filter_upwards [hsym,reflection S h hc] with k hsn hs hk hm
  exact negative_limit W (Nn := Nn) (N := N) (k := k) hm (fun n => hsn n hk) (hs hk)

end Gsqg.LateSelectorLimit
