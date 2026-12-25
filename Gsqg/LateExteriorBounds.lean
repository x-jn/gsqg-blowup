module

public import Gsqg.LateExteriorSpectrum
public import Gsqg.LateSourceScale
public import Gsqg.VariableBounds

@[expose] public section

/-!
# One exceptional set for the exterior estimates in Lemma 5.8

The Cauchy series on the common strip clock gives a continuous path in each
frequency. Bounds for the independently selected T₆, r₆ and r₇ at each time
can therefore be moved onto that same path. To cope with the jump in w at
−T, take a countable dense subset of the graph of the parameters, including
both the observation time and the value of w. The estimate extends to each
point of this graph, including its assigned value at the joining time.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateExteriorBounds

open LateExteriorLimit
open LateSpace (Params J)
open Weighted (Front both)
open Mixed (mixed nonzero)
open VerticalJet (Jet coord coordCLM)
open StarProduct (synth synth_map synth_injective_ae)
open SourceCutoff (Mass)
open SourceCutoffPrice (Matching Priced)
open StripLinearLow (weight tiny)
open StripSourceAverage (Bound total Majorant value)
open StripSourceResidual (Solution chosen charge clip_bound)
open ModeLeibniz (profile)

set_option maxRecDepth 5000
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 60000

variable {I : Set ℝ} [CompactSpace I] {E D : Set ℝ} [CompactSpace E] [CompactSpace D]
    {F : Front} {p : Params} {f₀ l A : ℝ} {lam : ℝ → ℝ}

/-- A common measurable frequency majorant for all the time slices
controls the norm with the time supremum inside the integral. -/
theorem small_path (v : Space I E) {G : Majorant} {ρ : I → ℝ}
    (hρ : ∀ t, 0 ≤ ρ t)
    (h : ∀ t : I, Bound (ρ t) (fun k => v k t) G)
    (hg : total G ≤ 1/32) : ‖v‖ ≤ 1/32 := by
  have hb : ∀ᵐ k ∂mixed, ∀ t : I, ENNReal.ofReal ‖v k t‖ ≤ G k := by
    refine Push.simultaneous_bound (G := fun k => v k) (p := normSeminorm ℝ _)
      continuous_norm ?_
    intro t
    filter_upwards [h t] with k hk
    change ENNReal.ofReal ‖v k t‖ ≤ G k
    rw [ofReal_norm]
    exact (le_mul_of_one_le_left (by positivity) (AnalyticGraph.one_le_joint 1 (hρ t) 1 k)).trans hk
  rw [L1.norm_eq_integral_norm,← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/32),
    ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn v)]
  have he : ENNReal.ofReal (1/32:ℝ) = 1/32 := by norm_num [ENNReal.ofReal_div_of_pos]
  rw [he]
  refine le_trans ?_ hg
  apply lintegral_mono_ae
  filter_upwards [hb] with k hk
  rw [← ofReal_norm]
  by_cases htop : G k = ⊤
  · simp [htop]
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  exact (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr
    (fun t => (ENNReal.ofReal_le_iff_le_toReal htop).mp (hk t))

def sample (p : Params) (v : Space p.I E) (k t : ℝ) := v k (p.clamp t)

theorem continuous_sample (v : Space p.I E) (k : ℝ) : Continuous (sample p v k) :=
  (v k).continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

theorem sample_sub (u v : Space p.I E) : sample p (u-v) =ᵐ[mixed] sample p u - sample p v := by
  filter_upwards [Lp.coeFn_sub u v] with k hk
  funext t
  simp only [sample,hk,Pi.sub_apply,sub_apply]

def W (p : Params) := weight p.T p.h p.r₀ p.ω

def estimate (p : Params) (g : ℝ → ℝ) (v : Space p.I E) (t : Icc p.a 0) (k : ℝ) :=
  Real.exp (p.ρ t * |k|) * (2 * ‖sample p v k t‖) ≤ tiny p.L * W p t / 2 * g k

/-- The time slices need not come from jointly measurable choices. -/
theorem simultaneous {g : ℝ → ℝ} {v : Space p.I E}
    (h : ∀ t, ∀ᵐ k ∂mixed, estimate p g v t k) :
    ∀ᵐ k ∂mixed, ∀ t, estimate p g v t k := by
  let index (t : Icc p.a 0) : p.I × ℝ × ℝ := (p.clamp t,p.ρ t,W p t)
  let left (k : ℝ) : C(range index,ℝ) :=
    ⟨fun p => Real.exp (p.val.2.1 * |k|) * (2 * ‖v k p.val.1‖),by fun_prop⟩
  let right (k : ℝ) : C(range index,ℝ) :=
    ⟨fun t => tiny p.L * t.val.2.2 / 2 * g k,by fun_prop⟩
  have hh : ∀ x : range index, ∀ᵐ k ∂mixed, left k x ≤ right k x := by
    rintro ⟨_,t,rfl⟩
    exact h t
  filter_upwards [VariableBounds.simultaneous hh] with k hk
  exact fun t => hk ⟨index t,t,rfl⟩

theorem price (m : Matching p l f₀) (ht : p.a ≤ -p.T)
    (hl : ∀ s ∈ Icc p.a 0, 0 ≤ lam s) {v : Space p.I (both F)} {g : ℝ → ℝ}
    (hm : Mass g A) (h : ∀ t, ∀ᵐ k ∂mixed, estimate p g v t k) :
    Priced p lam (sample p v) 0 A := by
  refine ⟨g,hm,?_⟩
  filter_upwards [simultaneous h] with k hk
  intro _
  have he (s : ℝ) (hs : s ∈ Icc p.a 0) :
      Real.exp (p.ρ s * |k|) * (2 * ‖sample p v k s‖ +
        (min 1 |k| + lam s * |k|) * ‖(0:ℂ)‖) ≤
          tiny (StripTimes.nextScale l) * W p s / 2 * g k := by
    simpa only [estimate,m.L,norm_zero,mul_zero,add_zero] using hk ⟨s,hs⟩
  have ho := SourceCutoff.criteria (N := sample p v k) (z := fun _ => 0) m.prices
    (hm.pos k) ht hl he
  rw [m.Q,m.L]
  exact ⟨ho.raw (continuous_sample v k).aestronglyMeasurable aestronglyMeasurable_const,ho.jets⟩


section Transfer

/-- No time-dependent choice of measurable representatives is used in the
identification. Compare integrable Fourier coefficients by synthesis. -/
theorem slice_unique (v : Space I E) (t : I) (e : E = D)
    (hl : VerticalJet.LocalPieces E) (hd : UniqueDiffOn ℝ E)
    {u : ℝ → Jet D 1} (hu : Integrable u mixed)
    (hx : ∀ x (y : E), eval x t y v =
      coordCLM D 1 0 ⟨y,e.subset y.property⟩ (synth mixed u x)) :
    ∀ᵐ k ∂mixed, ‖project v k t‖ = ‖nonzero u k‖ := by
  subst D
  have hi := SourceShear.eval_int (L1.integrable_coeFn v) t
  have ha : (fun k => v k t) =ᵐ[mixed] u := by
    apply synth_injective_ae hi hu
    funext x
    apply VerticalJet.coord_zero_injective _ _ hl hd
    rw [← synth_map _ hi]
    exact ContinuousMap.ext fun y => (LateExteriorLimit.eval_eq x t y v).symm.trans (hx x y)
  filter_upwards [ha,project_ae v] with k hk he
  rw [he]
  by_cases h : k = 0
  · simp [h]
  rw [Mixed.nonzero_apply _ h,Mixed.nonzero_apply _ h,hk]

def read (F : Front) (y : both F) : profile F.ε :=
  ⟨y,by rw [← KernelProfile.both_eq]; exact y.property⟩

abbrev Spectrum (F : Front) := ℝ → Jet (profile F.ε) 1
abbrev Physical (p : Params) (F : Front) := Icc p.a 0 → ℝ → profile F.ε → ℂ

variable {G H : Majorant} {P R : Physical p F} {U V : ℝ → Spectrum F}

abbrev Sol (p : Params) (l : ℝ) (lam : ℝ → ℝ) (G : Majorant)
    (P : Physical p F) (U : ℝ → Spectrum F) :=
  Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U

def coeff (p : Params) (G : Majorant) (U : ℝ → Spectrum F) (t : Icc p.a 0) :=
  chosen (F := F) p.ρ (W p) G U t

theorem envelope (m : Matching p l f₀) (G : Majorant)
    (U : ℝ → Spectrum F) (t : Icc p.a 0) (k : ℝ) :
    Real.exp (p.ρ t * |k|) * (2 * ‖nonzero (coeff p G U t) k‖) ≤
      tiny p.L * W p t / 2 * charge l G k := by
  rw [m.L]
  exact clip_bound (m.prices.weights.omega.le.trans (m.prices.weights.low t)) G l k (U t)

/-- A single physical difference, including all differences of the
rescaled exterior term at fixed data. -/
theorem single (m : Matching p l f₀) (ht : p.a ≤ -p.T)
    (hl : ∀ s ∈ Icc p.a 0, 0 ≤ lam s) (v : Space p.I (both F))
    (h : Sol p l lam G P U) (hg : Mass (charge l G) A)
    (he : ∀ t : Icc p.a 0, ∀ x (y : both F), eval x (p.clamp t) y v = P t x (read F y)) :
    Priced p lam (sample p (project v)) 0 A := by
  apply price m ht hl hg
  intro t
  have heq := slice_unique v (p.clamp t) (KernelProfile.both_eq F)
    (GraphFront.both_local F) (GraphFront.unique_diff F) (u := coeff p G U t)
    (h.integrable t) (fun x y => (he t x y).trans (h.inverse t x (read F y)).symm)
  filter_upwards [heq] with k hk
  unfold estimate sample
  rw [hk]
  exact envelope m G U t k

theorem envelope_add (m : Matching p l f₀) (G H : Majorant)
    (U V : ℝ → Spectrum F) (t : Icc p.a 0) (k : ℝ) :
    Real.exp (p.ρ t * |k|) * (2 * ‖nonzero (coeff p G U t + coeff p H V t) k‖) ≤
      tiny p.L * W p t / 2 * ((charge l G + charge l H) k) := by
  have he : nonzero (coeff p G U t + coeff p H V t) k =
      nonzero (coeff p G U t) k + nonzero (coeff p H V t) k := by
    by_cases hz : k = 0
    · simp [hz]
    simp only [Mixed.nonzero_apply _ hz,Pi.add_apply]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos _).le).trans ?_
  rw [Pi.add_apply,mul_add,mul_add,mul_add]
  exact add_le_add (envelope m G U t k) (envelope m H V t k)

/-- The two residuals r₆+r₇ are reconstructed separately and compared
to a single series before deleting the output atom. -/
theorem pair {B : ℝ} (m : Matching p l f₀) (ht : p.a ≤ -p.T)
    (hl : ∀ s ∈ Icc p.a 0, 0 ≤ lam s) (v : Space p.I (both F))
    (h : Sol p l lam G P U) (h' : Sol p l lam H R V)
    (hg : Mass (charge l G) A) (hh : Mass (charge l H) B)
    (he : ∀ t : Icc p.a 0, ∀ x (y : both F), eval x (p.clamp t) y v =
      P t x (read F y) + R t x (read F y)) :
    Priced p lam (sample p (project v)) 0 (A+B) := by
  apply price m ht hl (LateSourceAggregate.mass_add hg hh)
  intro t
  have hx (x : ℝ) (y : both F) : eval x (p.clamp t) y v =
      value (coeff p G U t + coeff p H V t) x (read F y) := by
    have h₁ : Integrable (coeff p G U t) mixed := h.integrable t
    have h₂ : Integrable (coeff p H V t) mixed := h'.integrable t
    rw [he,StripSourceResidual.value_add h₁ h₂]
    exact congrArg₂ (· + ·) (h.inverse t x (read F y)).symm (h'.inverse t x (read F y)).symm
  have heq := slice_unique v (p.clamp t) (KernelProfile.both_eq F)
    (GraphFront.both_local F) (GraphFront.unique_diff F)
    (u := coeff p G U t + coeff p H V t) ((h.integrable t).add (h'.integrable t)) hx
  filter_upwards [heq] with k hk
  unfold estimate sample
  rw [hk]
  exact envelope_add m G H U V t k

end Transfer


section Application

theorem project_sub (u v : Space I E) : project (u-v) = project u - project v := by
  apply Lp.ext
  filter_upwards [project_ae (u-v),project_ae u,project_ae v,
    Lp.coeFn_sub u v,Lp.coeFn_sub (project u) (project v)] with k hs hu hv he hf
  rw [hs,hf,Pi.sub_apply,hu,hv]
  by_cases hk : k = 0
  · simp [hk]
  rw [Mixed.nonzero_apply _ hk,Mixed.nonzero_apply _ hk,Mixed.nonzero_apply _ hk,he]
  rfl

variable (he : F.ε ≤ 1/10) (P R : LateExteriorLimit.Path p.I)
    (z u b : Space p.I (both F))
    {G H : Majorant} {U V : ℝ → Spectrum F} {X Y : Physical p F}

def term (p : Params) (he : F.ε ≤ 1/10) (P R : LateExteriorLimit.Path p.I)
    (z b : Space p.I (both F)) := sample p (source he P R z b)

theorem term_zero (s : ℝ) : term p he P R z b 0 s = 0 := by
  rw [term,sample,source_zero]
  rfl

theorem term_continuous (k : ℝ) : Continuous (term p he P R z b k) :=
  continuous_sample _ k

/-- The difference is priced against the selected T₆, which uses only the
full potential and the two perturbed graphs. The two slow terms cancel. -/
theorem difference (m : Matching p l f₀) (ht : p.a ≤ -p.T)
    (hl : ∀ s ∈ Icc p.a 0, 0 ≤ lam s)
    (hz : ‖z‖ ≤ 1/32) (hu : ‖u‖ ≤ 1/32)
    (h : Sol p l lam G X U) (hg : Mass (charge l G) A)
    (hx : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      (R.field (p.clamp t)).value mixed x ((y:ℂ) + eval x (p.clamp t) y z) -
        (R.field (p.clamp t)).value mixed x ((y:ℂ) + eval x (p.clamp t) y u) =
        X t x (read F y)) :
    Priced p lam (term p he P R z b - term p he P R u b) 0 A := by
  have h0 := single m ht hl (full he P R z b - full he P R u b) h hg
  have h1 : Priced p lam
      (sample p (project (full he P R z b - full he P R u b))) 0 A := by
    apply h0
    intro t x y
    rw [full,full,sub_sub_sub_cancel_right,map_sub,
      LateExteriorLimit.Path.eval_onGraph _ _ _ _ hz,LateExteriorLimit.Path.eval_onGraph _ _ _ _ hu]
    exact hx t x y
  rw [project_sub] at h1
  exact h1.congr (sample_sub _ _) EventuallyEq.rfl

/-- Price the initial residual directly on the continuous path used by
the convergence proof. -/
theorem residual {B : ℝ} (m : Matching p l f₀) (ht : p.a ≤ -p.T)
    (hl : ∀ s ∈ Icc p.a 0, 0 ≤ lam s)
    (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32)
    (h : Sol p l lam G X U) (h' : Sol p l lam H Y V)
    (hg : Mass (charge l G) A) (hh : Mass (charge l H) B)
    (hx : ∀ (t : Icc p.a 0) (x : ℝ) (y : both F),
      physical P R z b x (p.clamp t) y = X t x (read F y) + Y t x (read F y)) :
    Priced p lam (term p he P R z b) 0 (A+B) := by
  exact pair m ht hl (full he P R z b) h h' hg hh
    (fun t x y => (eval_full he P R z b hz hb x (p.clamp t) y).trans (hx t x y))

end Application

section Extension

/-- Constant extension is a single statement about the whole path. -/
def Extended (p : Params) (v : Space p.I E) : Prop :=
  ∀ᵐ k ∂mixed, ∀ t : p.I, v k (p.join t) = v k t

theorem Extended.projected {v : Space p.I E} (h : Extended p v) :
    Extended p (project v) := by
  filter_upwards [h,project_ae v] with k hk he
  intro t
  rw [he]
  by_cases hz : k = 0
  · simp [hz]
  rw [Mixed.nonzero_apply _ hz]
  exact hk t

theorem Extended.applied {v : Space p.I E} (h : Extended p v)
    (x : ℝ) (t : p.I) (y : E) : eval x (p.join t) y v = eval x t y v := by
  rw [LateExteriorLimit.eval_eq,LateExteriorLimit.eval_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with k hk
  simp only [CompositionFirst.part,hk]

theorem Extended.sample_eq {v : Space p.I E} (h : Extended p v) :
    ∀ᵐ k ∂mixed, ∀ r : p.I, sample p v k (max p.a r) = v k r := by
  filter_upwards [h] with k hk
  intro r
  rw [sample,p.clamp_max]
  exact hk r

theorem of_eval {v : Space p.I (both F)}
    (h : ∀ x (t : p.I) (y : both F), eval x (p.join t) y v = eval x t y v) :
    Extended p v := by
  have ha (t : p.I) : (fun k => v k (p.join t)) =ᵐ[mixed] fun k => v k t := by
    have hi := SourceShear.eval_int (L1.integrable_coeFn v)
    apply synth_injective_ae (hi (p.join t)) (hi t)
    funext x
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [← synth_map _ (hi (p.join t)),← synth_map _ (hi t)]
    exact ContinuousMap.ext fun y => (LateExteriorLimit.eval_eq x (p.join t) y v).symm.trans
      ((h x t y).trans (LateExteriorLimit.eval_eq x t y v))
  have hc : Continuous p.join := (continuous_const.max continuous_subtypeVal).subtype_mk _
  filter_upwards [ae_all_iff.mpr (fun n => ha (denseSeq p.I n))] with k hk
  exact fun t => congrFun ((denseRange_denseSeq p.I).equalizer
    ((v k).continuous.comp hc) (v k).continuous (funext hk)) t

theorem source_extended (he : F.ε ≤ 1/10) (P R : LateExteriorLimit.Path p.I)
    (z b : Space p.I (both F)) (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32)
    (h : ∀ x (t : p.I) y, physical P R z b x (p.join t) y = physical P R z b x t y) :
    Extended p (source he P R z b) := by
  apply Extended.projected
  apply of_eval
  intro x t y
  rw [eval_full he P R z b hz hb,eval_full he P R z b hz hb]
  exact h x t y

end Extension


section Clock

open TimeChange (Late transverse)
open ClockCoefficients ClockContinuity MovingFrame StripTimes LateExteriorSpectrum

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T α H C f S : ℝ} {M₀ : X → ℝ → Mat}
    {fr : ∀ x, Frame T (M₀ x)} {b₀ : X → ℝ → ℝ} {t₀ : X → ℝ}
    (data : Model X (Icc 0 T) α) (h : Coefficients α H f p.Q fr b₀ t₀)
    (hf : 0 < f) (ht : ∀ x, 0 ≤ t₀ x)
    (hj : ∀ x, ClockContinuity.lam f fr x (t₀ x) = p.Q ^ exponent α)
    (hc : ∀ x, Late (t₀ x) T α C l p.Q S f (fr x).g (b₀ x)
      (transverse (fr x)) (vel α H fr x))

omit [FirstCountableTopology X] in
theorem inverse_join (x : X) (ha : p.a = ClockContinuity.first T (vel α H fr) t₀ x) (s : p.I) :
    inverseTime h ht (x,p.join s) = inverseTime h ht (x,s) := by
  apply Subtype.ext
  change TimeChange.physical (t₀ x) T (vel α H fr x)
    (max (max p.a (s:ℝ)) (ClockContinuity.first T (vel α H fr) t₀ x)) =
    TimeChange.physical (t₀ x) T (vel α H fr x) (max (s:ℝ) (ClockContinuity.first T (vel α H fr) t₀ x))
  rw [← ha,max_eq_left (le_max_left p.a (s:ℝ)),max_comm]

/-- On real graphs the actual rescaled path uses the inverse physical time,
so it too is constant on the moving left extension. -/
theorem late_extended (he : F.ε ≤ 1/10)
    (x : X) (ha : p.a = ClockContinuity.first T (vel α H fr) t₀ x)
    {z b : Space p.I (both F)} (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32)
    (ez : Extended p z) (eb : Extended p b)
    (zr : ∀ (u : ℝ) (s : p.I) (y : both F), ∃ r : ℝ, eval u s y z = (r:ℂ))
    (br : ∀ (u : ℝ) (s : p.I) (y : both F), ∃ r : ℝ, eval u s y b = (r:ℂ)) :
    Extended p (late_source data h hf ht hj hc he x z b) := by
  apply source_extended he _ _ z b hz hb
  intro u s y
  obtain ⟨r,hr⟩ := zr u s y
  obtain ⟨a,ha'⟩ := br u s y
  rw [late_physical data h hf ht hj hc he x (p.join s) u y hz hb
    ((ez.applied u s y).trans hr) ((eb.applied u s y).trans ha'),
    late_physical data h hf ht hj hc he x s u y hz hb hr ha']
  unfold exterior
  rw [inverse_join h ht x ha s]

end Clock


section Realizes

theorem sample_integrable (v : Space p.I E) (s : ℝ) :
    Integrable (fun k => sample p v k s) mixed :=
  SourceShear.eval_int (L1.integrable_coeFn v) (p.clamp s)

theorem sample_joint (v : Space p.I (both F)) : LateSourceParts.Joint p (sample p v) := by
  have h : Continuous (fun z : C(p.I,Jet (both F) 1) × ℝ => z.1 (p.clamp z.2)) :=
    continuous_fst.eval ((continuous_const.max (continuous_snd.min continuous_const)).subtype_mk _)
  exact h.comp_aestronglyMeasurable
    ((L1.integrable_coeFn v).1.comp_fst.prodMk continuous_snd.aestronglyMeasurable)

theorem sample_value (v : Space p.I (both F)) (s x : ℝ) (y : both F) :
    LateSourceParts.value (sample p v) s x y = eval x (p.clamp s) y v := by
  rw [LateExteriorLimit.eval_eq]
  unfold LateSourceParts.value CompositionFirst.part sample
  rw [synth_map _ (SourceShear.eval_int (L1.integrable_coeFn v) (p.clamp s))]
  rfl

theorem centered (v : Space p.I (both F)) (s x : ℝ) (y : both F) :
    LateSourceParts.value (sample p (project v)) s x y -
    LateSourceParts.value (sample p (project v)) s 0 y =
    eval x (p.clamp s) y v - eval 0 (p.clamp s) y v := by
  rw [← sample_value,← sample_value]
  have hi (v : Space p.I (both F)) (x : ℝ) :=
    Push.integrable_phase (S := fun k => k) (sample_integrable v s) measurable_id x
  unfold LateSourceParts.value synth
  rw [← map_sub,← map_sub,← integral_sub (hi (project v) x) (hi (project v) 0),
    ← integral_sub (hi v x) (hi v 0)]
  apply congrArg
  apply integral_congr_ae
  filter_upwards [project_ae v] with k hk
  by_cases h : k = 0
  · simp [h]
  simp only [sample,hk,Mixed.nonzero_apply _ h]

theorem realizes (he : F.ε ≤ 1/10) (P R : LateExteriorLimit.Path p.I)
    (z b : Space p.I (both F)) (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32) :
    LateSourceScale.Realizes p (term p he P R z b)
      (fun t x y => physical P R z b x (p.clamp t) y) := by
  refine ⟨sample_joint _,fun _ => sample_integrable _ _,?_⟩
  intro s x y
  rw [term,source,centered,eval_full he P R z b hz hb,eval_full he P R z b hz hb]

end Realizes

end Gsqg.LateExteriorBounds
