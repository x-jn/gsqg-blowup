module

public import Gsqg.LateSpectralInput
public import Gsqg.LateQuadraticLimit
public import Gsqg.LateShearLimit

@[expose] public section

/-!
# Mixed convergence of the full remainder source (§5.11, Step 3b)

Use the compensated rank-one coefficient separately from the integrable
part. The latter is assembled from the wave multipliers, the two kernels,
the shear and the exterior field. In particular the frozen wave uses
r Z₁ + ζ₂, whereas the moving graph contains ℓ + ζ₂. The products are
taken before projection onto nonzero output frequencies.
-/

noncomputable section
namespace Gsqg.LateSourceLimit
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront
open Mixed (mixed)
open Weighted (Front both)
open EarlySpectral (Scale Primed)
open LateQuadraticLimit (Input Output backward Small frozen)
open LateSymbolLimit (clock background)
open LateExteriorLimit (project)
open LateRadiusLimit (Analytic)
open LateSpace (Params Space)
open LateSpectralLimit (Disc Ambient embed)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {Q T Λ l d α : ℝ}

/-- Fourier inputs on the extended physical clock, before adding z.
The two exterior paths include the reciprocal speed and frequency
rescaling. The second path is the whole truncated exterior stream. -/
structure Background (Q : ℝ) (F : Front) where
  slow : Input (Scale Q) F.ε
  ell : Input (Scale Q) F.ε
  tail : Input (Scale Q) F.ε
  first : Input (Scale Q) F.ε
  bhat : C(Scale Q,ℝ)
  P : LateExteriorLimit.Path (Scale Q)
  R : LateExteriorLimit.Path (Scale Q)

abbrev InputQ (Q : ℝ) (F : Front) := Input (Scale Q) F.ε
abbrev Row (Q : ℝ) (F : Front) := Output (Scale Q) F
abbrev Wave (T Q Λ l : ℝ) := WaveTrace.Strip T Q Λ l

def graph (h : Background Q F) (z : InputQ Q F) := h.slow + h.ell + h.tail + z
def frozenGraph (h : Background Q F) := h.first + h.tail

variable (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (w : Wave T Q Λ l) (h : Background Q F) (z : InputQ Q F)

def linear : Row Q F :=
  (LateSymbolLimit.waveCut ha h1 hd F w.data.frequency).act (clock w) (backward (I := Scale Q) F h.ell) +
    (LateSymbolLimit.waveFinite ha h1 hd F w.data.frequency).act (clock w) (backward (I := Scale Q) F h.tail) -
    (LateSymbolLimit.waveFrozen ha h1 hd F w.data.frequency le_rfl).act
      (clock w) (backward (I := Scale Q) F h.tail)

def quadratic (d : ℝ) : Row Q F :=
  project (LateQuadraticLimit.source he ha h1 d w (graph h z) h.slow (frozenGraph h))

def shear : Row Q F :=
  project (LateShearLimit.joined (background w) h.bhat
    (backward (I := Scale Q) F h.slow) (backward (I := Scale Q) F h.ell)
    (backward (I := Scale Q) F h.tail) (backward (I := Scale Q) F z))

def exterior : Row Q F :=
  LateExteriorLimit.source he h.P h.R (backward (I := Scale Q) F (graph h z)) (backward (I := Scale Q) F h.slow)

def residue : Row Q F :=
  linear ha h1 hd w h + quadratic he ha h1 w h z d + shear w h z + exterior he h z

structure Converges (hn : ℕ → Background Q F) (h : Background Q F) : Prop where
  slow : Tendsto (fun i => (hn i).slow) atTop (𝓝 h.slow)
  ell : Tendsto (fun i => (hn i).ell) atTop (𝓝 h.ell)
  tail : Tendsto (fun i => (hn i).tail) atTop (𝓝 h.tail)
  first : Tendsto (fun i => (hn i).first) atTop (𝓝 h.first)
  bhat : Tendsto (fun i => (hn i).bhat) atTop (𝓝 h.bhat)
  P : Tendsto (fun i => (hn i).P.data) atTop (𝓝 h.P.data)
  R : Tendsto (fun i => (hn i).R.data) atTop (𝓝 h.R.data)

structure AnalyticAt (ρ C : ℝ) (h : Background Q F) : Prop where
  slow : Analytic ρ C h.slow
  ell : Analytic ρ C h.ell
  tail : Analytic ρ C h.tail
  first : Analytic ρ C h.first

structure SmallAt (w : Wave T Q Λ l) (h : Background Q F) (z : InputQ Q F) : Prop where
  slow : Small (clock w).val h.slow
  graph : Small (clock w).val (graph h z)
  frozen : Small (frozen Q l) (frozenGraph h)

variable {w h z} {ρ C D : ℝ} {wn : ℕ → Wave T Q Λ l}
    {hn : ℕ → Background Q F} {zn : ℕ → InputQ Q F}

set_option maxHeartbeats 1800000 in
theorem linear_limit (hw : WaveTrace.Converges wn w) (hh : Converges hn h) :
    Tendsto (fun i => linear ha h1 hd (wn i) (hn i)) atTop (𝓝 (linear ha h1 hd w h)) := by
  have hc := (LateSymbolLimit.clocks hw).1
  have he' := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.ell
  have ht := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.tail
  have h₂ := hc.prodMk_nhds ht
  have hv := (((LateSymbolLimit.waveCut ha h1 hd F w.data.frequency).joint
    (I := Scale Q)).tendsto _).comp (hc.prodMk_nhds he')
  have hu := (((LateSymbolLimit.waveFinite ha h1 hd F w.data.frequency).joint
    (I := Scale Q)).tendsto _).comp h₂
  have hy := (((LateSymbolLimit.waveFrozen ha h1 hd F w.data.frequency le_rfl).joint
    (I := Scale Q)).tendsto _).comp h₂
  exact (hv.add hu).sub hy

theorem shear_limit (hw : WaveTrace.Converges wn w) (hh : Converges hn h)
    (hz : Tendsto zn atTop (𝓝 z)) :
    Tendsto (fun i => shear (wn i) (hn i) (zn i)) atTop (𝓝 (shear w h z)) := by
  have hb := (LateSymbolLimit.clocks hw).2.sub hh.bhat
  have hs := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.slow
  have hl := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.ell
  have ht := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.tail
  have hq := ((backward (I := Scale Q) F).continuous.tendsto _).comp hz
  have h₁ := ((LateSymbolLimit.shear_cont (I := Scale Q) F).tendsto _).comp
    (hb.prodMk_nhds (hl.add hq))
  have h₂ := LateShearLimit.full_tendsto hh.bhat (((hs.add hl).add ht).add hq) hs ht
  exact (LateExteriorLimit.project_continuous.tendsto _).comp (h₁.add h₂)

theorem backward_small {L : C(Scale Q,ℝ)} (hl : ∀ t, 0 ≤ L t)
    (hρ : 0 < ρ) (hz : Analytic ρ C z) (hs : Small L z) :
    ‖backward (I := Scale Q) F z‖ ≤ 1/64 := by
  rw [LateQuadraticLimit.norm_backward]
  obtain ⟨v, hv⟩ := hz.exists_weighted hρ L
  refine le_trans (b := ‖v‖) ?_ ((hv.norm_eq hl).trans_le hs)
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  apply integral_mono_ae (L1.integrable_coeFn z).norm (L1.integrable_coeFn v).norm
  filter_upwards [hv] with k hk
  apply (ContinuousMap.norm_le _ (norm_nonneg (v k))).mpr
  intro t
  refine le_trans ?_ ((v k).norm_coe_le_norm t)
  rw [hk t,norm_smul,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (norm_nonneg _) ((le_add_of_nonneg_right
    (mul_nonneg (hl t) (abs_nonneg k))).trans (le_abs_self _))

theorem AnalyticAt.graph (hh : AnalyticAt ρ C h) (hz : Analytic ρ D z) :
    Analytic ρ (C+C+C+D) (graph h z) :=
  ((hh.slow.add hh.ell).add hh.tail).add hz

theorem exterior_limit (hh : Converges hn h) (hz : Tendsto zn atTop (𝓝 z))
    (hρ : 0 < ρ) (ah : AnalyticAt ρ C h) (az : Analytic ρ D z)
    (hs : SmallAt w h z) :
    Tendsto (fun i => exterior he (hn i) (zn i)) atTop (𝓝 (exterior he h z)) := by
  have hp (t : Scale Q) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have h₁ := ((backward (I := Scale Q) F).continuous.tendsto _).comp
    (((hh.slow.add hh.ell).add hh.tail).add hz)
  have h₂ := ((backward (I := Scale Q) F).continuous.tendsto _).comp hh.slow
  have hg := backward_small (F := F) hp hρ (ah.graph az) hs.graph
  have hb := backward_small (F := F) hp hρ ah.slow hs.slow
  exact LateExteriorLimit.source_tendsto he (A := fun i => (hn i).P) (B := fun i => (hn i).R)
    (P₀ := h.P) (R₀ := h.R) hh.P hh.R h₁ h₂
    (h₁.norm.eventually (ge_mem_nhds (hg.trans_lt (by norm_num))))
    (h₂.norm.eventually (ge_mem_nhds (hb.trans_lt (by norm_num))))

theorem quadratic_limit (d : ℝ) (hw : WaveTrace.Converges wn w) (hh : Converges hn h)
    (hz : Tendsto zn atTop (𝓝 z)) (hρ : 0 < ρ)
    (ah : AnalyticAt ρ C h) (ahn : ∀ i, AnalyticAt ρ C (hn i))
    (az : Analytic ρ D z) (azn : ∀ i, Analytic ρ D (zn i)) (hs : SmallAt w h z) :
    Tendsto (fun i => quadratic he ha h1 (wn i) (hn i) (zn i) d) atTop
      (𝓝 (quadratic he ha h1 w h z d)) := by
  have hL := tendsto_subtype_rng.mp (LateSymbolLimit.clocks hw).1
  have hp (t : Scale Q) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have hb := LateQuadraticLimit.limit (LateQuadraticLimit.finite he ha h1 d)
    hρ ah.slow (fun i => (ahn i).slow) hh.slow hL hp hs.slow
  have hg := LateQuadraticLimit.limit (LateQuadraticLimit.finite he ha h1 d)
    hρ (ah.graph az) (fun i => (ahn i).graph (azn i)) (((hh.slow.add hh.ell).add hh.tail).add hz)
    hL hp hs.graph
  have hf := LateQuadraticLimit.limit (LateQuadraticLimit.whole he ha h1)
    hρ (ah.first.add ah.tail) (fun i => (ahn i).first.add (ahn i).tail)
    (hh.first.add hh.tail) tendsto_const_nhds (fun _ => w.data.frequency.le) hs.frozen
  exact (LateExteriorLimit.project_continuous.tendsto _).comp ((hg.sub hb).sub
    (LateShearLimit.times_tendsto (LateSymbolLimit.ratio_tendsto hw) hf))

theorem residue_limit (hw : WaveTrace.Converges wn w) (hh : Converges hn h)
    (hz : Tendsto zn atTop (𝓝 z)) (hρ : 0 < ρ)
    (ah : AnalyticAt ρ C h) (ahn : ∀ i, AnalyticAt ρ C (hn i))
    (az : Analytic ρ D z) (azn : ∀ i, Analytic ρ D (zn i)) (hs : SmallAt w h z) :
    Tendsto (fun i => residue he ha h1 hd (wn i) (hn i) (zn i)) atTop
      (𝓝 (residue he ha h1 hd w h z)) :=
  (((linear_limit ha h1 hd hw hh).add (quadratic_limit he ha h1 d hw hh hz hρ ah ahn az azn hs)).add
    (shear_limit hw hh hz)).add (exterior_limit he hh hz hρ ah az hs)

section Pull
open LateSpectralLimit (Local)
variable {I E : Type*} [MetricSpace I] [CompactSpace I] [NormedAddCommGroup E]

private theorem comp_le (v : C(I,E)) (p : C(I,I)) : ‖v.comp p‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun t => v.norm_coe_le_norm (p t))

private theorem comp_int (u : ℝ →₁[mixed] C(I,E)) (p : C(I,I)) :
    Integrable (fun k => (u k).comp p) mixed :=
  (L1.integrable_coeFn u).norm.mono' ((ContinuousMap.continuous_precomp p).comp_aestronglyMeasurable
    (L1.integrable_coeFn u).1) (Eventually.of_forall fun k => comp_le (u k) p)

/-- Joint continuity under precomposition by the moving join.
The majorant for dominated convergence involves only the fixed limiting path. -/
theorem comp_limit {u : ℝ →₁[mixed] C(I,E)} {un : ℕ → ℝ →₁[mixed] C(I,E)}
    {p : C(I,I)} {pn : ℕ → C(I,I)}
    (hu : Tendsto un atTop (𝓝 u)) (hp : Tendsto pn atTop (𝓝 p)) :
    Local (fun k => (u k).comp p) (fun n k => (un n k).comp (pn n)) := by
  refine Local.of_global (comp_int u p) (fun n => comp_int (un n) (pn n)) ?_
  have h := tendsto_integral_of_dominated_convergence (μ := mixed)
    (F := fun n k => ‖(u k).comp p - (u k).comp (pn n)‖) (f := fun _ => (0:ℝ))
    (fun k => ‖u k‖ + ‖u k‖)
    (fun n => ((comp_int u p).sub (comp_int u (pn n))).norm.1)
    ((L1.integrable_coeFn u).norm.add (L1.integrable_coeFn u).norm)
    (fun n => Eventually.of_forall fun k => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (comp_le _ _) (comp_le _ _)))
    (Eventually.of_forall fun k => by
      have hc : Continuous (fun r : C(I,I) => (u k).comp r) := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact (u k).continuous.comp (continuous_fst.eval continuous_snd)
      simp_rw [norm_sub_rev ((u k).comp p)]
      exact tendsto_iff_norm_sub_tendsto_zero.mp ((hc.tendsto p).comp hp))
  have h₀ := h.add (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [integral_zero,add_zero] at h₀
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ h₀
  intro n
  rw [L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  have hi := ((comp_int u p).sub (comp_int u (pn n))).norm
  have hj := ((L1.integrable_coeFn (un n)).sub (L1.integrable_coeFn u)).norm
  refine le_trans ?_ (integral_add hi hj).le
  refine integral_mono ((comp_int u p).sub (comp_int (un n) (pn n))).norm (hi.add hj) ?_
  intro k
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((u k).comp (pn n)) _).trans ?_
  exact add_le_add le_rfl ((comp_le (u k - un n k) (pn n)).trans_eq (norm_sub_rev ..))

end Pull

section Corrections
open LateSpectralLimit (moved includePath)
open LateContraction (ball)
open LateSpace (rep)
open LateSynthesis (radiusOK)

variable {p : Params}

def input (u : Space F p) : InputQ p.Q F :=
  (LateSynthesis.integrable u).toL1 (LateSynthesis.U u)

theorem input_analytic (u : Disc F p) (hr : radiusOK p ρ) :
    Analytic ρ (LateSpace.bot p * ball p.Q) (input u.val) := by
  have h := LateRadiusLimit.correction u.val hr
  exact ⟨h.exponential,h.bound.trans (mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp u.property) (LateSpace.bot_pos p).le)⟩

theorem input_dist {a b : p.I} (u : Space F (moved p a)) (v : Space F (moved p b)) :
    dist (input (p := moved p a) u) (input (p := moved p b) v) = dist (includePath u) (includePath v) := by
  rw [L1.dist_eq_integral_dist,LateSpectralLimit.distance,← LateSynthesis.distance_eq]
  apply integral_congr_ae
  filter_upwards [(LateSynthesis.integrable u).coeFn_toL1,
    (LateSynthesis.integrable v).coeFn_toL1] with k hu hv
  rw [dist_eq_norm,input,input,hu,hv]
  rfl

theorem input_limit {a : ℕ → p.I} {b : p.I} (un : ∀ i, Space F (moved p (a i)))
    (u : Space F (moved p b))
    (hu : Tendsto (fun i => includePath (un i)) atTop (𝓝 (includePath u))) :
    Tendsto (fun i => input (p := moved p (a i)) (un i)) atTop (𝓝 (input u)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  have he (i : ℕ) := input_dist (p := p) (a := a i) (b := b) (un i) u
  simpa only [he] using hu

end Corrections

section Common
open LateSpectralLimit (Data Sources Frame moved starts datum Local tag includePath)
open LateSpectralInput (reg scalar join tag_scalar)
open LateParameters (Prepared)
open LateContraction (ball)
open LateSpace (bot)
open LateSynthesis (radiusOK)
open StripTimes (q)

set_option maxHeartbeats 1700000

theorem join_cont (p : Params) :
    Continuous (fun a : p.I => (show C(p.I,p.I) from join (moved p a))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun x : p.I × p.I => max x.1.val x.2.val) :=
    continuous_fst.subtypeVal.max continuous_snd.subtypeVal
  exact hc.subtype_mk (fun x => show max x.1.val x.2.val ∈ p.I from
    ⟨x.1.property.1.trans (le_max_left _ _),max_le x.1.property.2 x.2.property.2⟩)

variable {R x Z A b c₀ B : ℝ} {n₆ n₇ : ℕ}
    {ha h1} {hf : CriticalBand.Thin α F}
    {P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇}
    {X : Type*} {W : X → Frame x l c₀ Λ} {H : X → Background (q x) F}
    {i : X} {u : ℕ → X}

theorem join_limit (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
    (hw : WaveTrace.Converges (fun n => W (u n)) (W i)) :
    Tendsto (fun n => (show C(Scale (q x),Scale (q x)) from join (P.params (W (u n)))))
      atTop (𝓝 (join (P.params (W i)))) := by
  have hj : Tendsto (fun n => starts (P := P) W i (u n)) atTop
      (𝓝 (starts (P := P) W i i)) := tendsto_subtype_rng.mpr hw.time
  exact ((join_cont _).tendsto _).comp hj

def term (W : Frame x l c₀ Λ) (H : Background (q x) F) (z : Space F (P.params W)) :
    Ambient F (P.params W) := residue he ha h1 hd W H (input z)

/-- §5.11 Step 3(b): the full physical residual, excluding only the
cutoff discrepancy. Only the limit graph needs the small weighted mass. -/
theorem term_limit (hw : WaveTrace.Converges (fun n => W (u n)) (W i))
    (hh : Converges (fun n => H (u n)) (H i))
    (hρ : 0 < ρ) (hr : ρ ≤ l/16/2) (ah : ∀ j, AnalyticAt ρ D (H j))
    (z : Disc F (P.params (W i))) (zn : ∀ n, Disc F (P.params (W (u n))))
    (hs : SmallAt (W i) (H i) (input z.val))
    (hz : Tendsto (fun n => (show Row (q x) F from embed (zn n).val))
      atTop (𝓝 (embed z.val))) :
    Tendsto (fun n => (show Row (q x) F from term (P := P) he hd (W (u n)) (H (u n)) (zn n).val))
      atTop (𝓝 (term (P := P) he hd (W i) (H i) z.val)) := by
  have hr' (j : X) : radiusOK (P.params (W j)) ρ :=
    ⟨hρ,fun t => hr.trans ((P.radius_lower _).2 t)⟩
  have hz' := input_limit (p := P.params (W i)) (a := fun n => starts (P := P) W i (u n))
    (b := starts (P := P) W i i) (fun n => (zn n).val) z.val hz
  exact residue_limit he ha h1 hd hw hh hz' hρ (ah i) (fun n => ah (u n))
    (input_analytic z (hr' i)) (fun n => input_analytic (zn n) (hr' (u n))) hs

/-- Feed the fully assembled integrable source and the weighted rank
term directly into the moving-slab limit theorem. -/
theorem common (data : ∀ j, Data P (W j))
    (hreg : ∀ j z, (data j).reg z =
      reg P (W j) hd (term (P := P) he hd (W j) (H j) z.val) z.val)
    (hscalar : ∀ j z, (data j).scalar z = scalar P (W j) hd z.val)
    (hw : WaveTrace.Converges (fun n => W (u n)) (W i))
    (hh : Converges (fun n => H (u n)) (H i))
    (hρ : 0 < ρ) (hr : ρ ≤ l/16/2) (ah : ∀ j, AnalyticAt ρ D (H j))
    (hs : ∀ z : Disc F (P.params (W i)), SmallAt (W i) (H i) (input z.val)) :
    Sources (p := P.params (W i)) (a := starts (P := P) W i) (datum data i) i u := by
  intro zn z hz
  change Local ((data i).reg z) (fun n => (data (u n)).reg (zn n)) ∧
    Local (tag ((data i).scalar z)) (fun n => tag ((data (u n)).scalar (zn n)))
  have hx : Tendsto (fun n => (show Row (q x) F from embed (zn n).val))
      atTop (𝓝 (embed z.val)) := hz
  have h₀ := (LateSymbolLimit.clocks hw).1.prodMk_nhds hx
  have h₁ := term_limit (P := P) he hd hw hh hρ hr ah z zn (hs z) hx
  have h₂ := comp_limit h₁ (join_limit P hw)
  have h₃ := (((LateSymbolLimit.regular ha h1 hd F (W i).data.frequency).joint
    (I := Scale (q x))).tendsto _).comp h₀
  have h₄ := (((LateSymbolLimit.scalar ha h1 hd F (W i).data.frequency).joint
    (I := Scale (q x))).tendsto _).comp h₀
  have heq (j : X) (v : Disc F (P.params (W j))) :=
    (congrArg tag (hscalar j v)).trans (tag_scalar P (W j) hd v.val)
  exact ⟨((Local.of_L1 h₃).add h₂).congr (EventuallyEq.of_eq (hreg i z).symm)
      (fun n => EventuallyEq.of_eq (hreg (u n) (zn n)).symm),
    (Local.of_L1 h₄).congr (EventuallyEq.of_eq (heq i z).symm)
      (fun n => EventuallyEq.of_eq (heq (u n) (zn n)).symm)⟩

end Common

end Gsqg.LateSourceLimit
