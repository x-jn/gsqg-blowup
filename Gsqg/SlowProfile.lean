module

public import Gsqg.EarlyTrace
public import Gsqg.SlowSynthesis

@[expose] public section

/-!
# Reading the slow Fourier solution on the two closed bands

In Lemma 5.5 the solution is first a function of time and the horizontal
coordinate taking values in a space of vertical jets. Evaluation must be
jointly differentiable even at the edges of each band. All derivatives
at an edge below are relative derivatives. Ordered mixed derivatives on
the interior are then identified with the corresponding Fourier jets.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.SlowProfile
open VerticalJet
open scoped ContDiff Classical

variable {m n i j : ℕ} {E : Set ℝ} [CompactSpace E]

/-- Real value of the j-th jet component, with zero extension off E. -/
def get (E : Set ℝ) [CompactSpace E] (m j : ℕ) (y : ℝ) : Jet E m →L[ℝ] ℝ :=
  if hy : y ∈ E then Complex.reCLM.comp
    (((ContinuousMap.evalCLM ℂ (⟨y,hy⟩ : E)).comp (component E m j)).restrictScalars ℝ)
  else 0

theorem get_mem {y : ℝ} (hy : y ∈ E) (u : Jet E m) :
    get E m j y u = (component E m j u ⟨y,hy⟩).re := by
  rw [get,dite_eq_left hy]
  rfl

theorem get_eq (u : Jet E m) (j : ℕ) (y : ℝ) :
    get E m j y u = (Compactness.rep (component E m j u) y).re := by
  by_cases hy : y ∈ E
  · rw [get_mem hy,Compactness.rep_of_mem _ hy]
  · simp [get,Compactness.rep,hy]

theorem get_bound (u : Jet E m) (j : ℕ) {y : ℝ} (hy : y ∈ E) :
    |get E m j y u| ≤ ‖u‖ := by
  rw [get_mem hy]
  exact (Complex.abs_re_le_norm _).trans
    (((component E m j u).norm_coe_le_norm _).trans (norm_component_le E m j u))

theorem get_deriv (hE : LocalPieces E) (hj : j < m) (u : Jet E m)
    {y : ℝ} (hy : y ∈ E) :
    HasDerivWithinAt (fun z => get E m j z u) (get E m (j+1) y u) E y := by
  simp_rw [get_eq]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y (deriv_component E m hE u hj hy)

section Joint
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {F : X → Jet E m}

def sheet (j : ℕ) (F : X → Jet E m) (z : X × ℝ) := get E m j z.2 (F z.1)

omit [NormedSpace ℝ X] in
theorem sheet_cont (hF : ContinuousOn F S) (j : ℕ) :
    ContinuousOn (sheet j F) (S ×ˢ E) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g := fun p : S ×ˢ E => component E m j (F p.val.1)
  have hg : Continuous g := (component E m j).continuous.comp
    (hF.comp_continuous (continuous_fst.comp continuous_subtypeVal) (fun p => p.property.1))
  have hy : Continuous (fun p : S ×ˢ E => (⟨p.val.2,p.property.2⟩ : E)) :=
    (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  exact (Complex.continuous_re.comp (hg.eval hy)).congr fun p =>
    (get_mem p.property.2 (F p.val.1)).symm

def differential (F : X → Jet E m) (j : ℕ) (D : X → X →L[ℝ] Jet E m) (z : X × ℝ) :
    X × ℝ →L[ℝ] ℝ :=
  ((get E m j z.2).comp (D z.1)).comp (ContinuousLinearMap.fst ℝ X ℝ) +
    sheet (j+1) F z • ContinuousLinearMap.snd ℝ X ℝ

theorem differential_apply (D : X → X →L[ℝ] Jet E m) (z v : X × ℝ) :
    differential F j D z v = get E m j z.2 (D z.1 v.1) + sheet (j+1) F z * v.2 := rfl

/-- Estimate the vertical change on the compact interval containing
the base point, after moving the horizontal parameters. This makes no
convexity assumption on the union of the two bands. -/
theorem sheet_has (hE : LocalPieces E) (hj : j < m)
    (hF : ContinuousOn F S) {D : X → X →L[ℝ] Jet E m}
    (hd : ∀ x ∈ S, HasFDerivWithinAt F (D x) S x)
    (z : X × ℝ) (hz : z ∈ S ×ˢ E) :
    HasFDerivWithinAt (sheet j F) (differential F j D z) (S ×ˢ E) z := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hh := half_pos hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp
    (sheet_cont hF (j+1) z hz) (ε/2) hh
  obtain ⟨K,hKE,_,hK,hzK,hnear⟩ := hE z.2 hz.2
  have hd' := (get E m j z.2).hasFDerivAt.comp_hasFDerivWithinAt z.1 (hd _ hz.1)
  have h₁ : Tendsto Prod.fst (𝓝[S ×ˢ E] z) (𝓝[S] z.1) :=
    (continuous_fst.continuousWithinAt).tendsto_nhdsWithin mapsTo_fst_prod
  have h₂ : Tendsto Prod.snd (𝓝[S ×ˢ E] z) (𝓝[E] z.2) :=
    (continuous_snd.continuousWithinAt).tendsto_nhdsWithin mapsTo_snd_prod
  filter_upwards [self_mem_nhdsWithin,h₁.eventually (hd'.isLittleO.bound hh),
    h₂ hnear,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with p hp hhor hpK hpz
  have hp' : dist p.1 z.1 < δ ∧ dist p.2 z.2 < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using hpz
  let U := K ∩ Metric.ball z.2 δ
  let G := fun y => sheet j F (p.1,y) - sheet (j+1) F z * y
  have hG (y : ℝ) (hy : y ∈ U) :
      HasDerivWithinAt G (sheet (j+1) F (p.1,y) - sheet (j+1) F z) U y := by
    simpa only [G,sheet,mul_one] using!
      ((get_deriv hE hj (F p.1) (hKE hy.1)).mono
        (show U ⊆ E from inter_subset_left.trans hKE)).sub
        ((hasDerivAt_id' y).const_mul (sheet (j+1) F z)).hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ U) :
      ‖sheet (j+1) F (p.1,y) - sheet (j+1) F z‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hc (show (p.1,y) ∈ S ×ˢ E from ⟨hp.1,hKE hy.1⟩)
      (by rw [Prod.dist_eq]; exact max_lt hp'.1 hy.2)).le
  have hver := (hK.inter (convex_ball z.2 δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hG hb ⟨hzK,Metric.mem_ball_self hδ⟩ ⟨hpK,hp'.2⟩
  let A := get E m j z.2 (D z.1 (p.1-z.1))
  change ‖sheet j F (p.1,z.2) - sheet j F z - A‖ ≤ ε/2 * ‖p.1-z.1‖ at hhor
  change ‖sheet j F p - sheet j F z - differential F j D z (p-z)‖ ≤ ε * ‖p-z‖
  rw [differential_apply,Prod.fst_sub,Prod.snd_sub]
  change ‖sheet j F p - sheet j F z - (A + sheet (j+1) F z * (p.2-z.2))‖ ≤ _
  rw [show sheet j F p - sheet j F z - (A + sheet (j+1) F z * (p.2-z.2)) =
    G p.2 - G z.2 + (sheet j F (p.1,z.2) - sheet j F z - A) by
      unfold G; rw [mul_sub]; change sheet j F (p.1,p.2) - _ - _ = _; abel]
  refine (norm_add_le _ _).trans ((add_le_add hver hhor).trans ?_)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le)).trans_eq (by ring)

theorem sheet_one [FiniteDimensional ℝ X] (hE : LocalPieces E)
    (hu : UniqueDiffOn ℝ E) (hs : UniqueDiffOn ℝ S)
    (hj : j < m) (hF : ContDiffOn ℝ 1 F S) :
    ContDiffOn ℝ 1 (sheet j F) (S ×ˢ E) := by
  let D := fderivWithin ℝ F S
  have hc : ContinuousOn D S := hF.continuousOn_fderivWithin hs le_rfl
  have hd : ContinuousOn (differential F j D) (S ×ˢ E) := by
    rw [continuousOn_clm_apply]
    intro v
    have h₁ := sheet_cont (hc.clm_apply (continuousOn_const (c := v.1))) j
    have h₂ := sheet_cont hF.continuousOn (j+1)
    exact h₁.add (h₂.mul continuousOn_const)
  rw [show (1 : ℕ∞ω) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hs.prod hu)]
  exact ⟨by simp,_,contDiffOn_zero.mpr hd,
    sheet_has hE hj hF.continuousOn (fun x hx =>
      (hF.differentiableOn one_ne_zero x hx).hasFDerivWithinAt)⟩

end Joint

section Spatial
open Partials
variable {G : ℕ → ℝ → Jet E m}

def Chain (G : ℕ → ℝ → Jet E m) : Prop :=
  ∀ i x, HasDerivAt (G i) (G (i+1) x) x

theorem Chain.cont (h : Chain G) (i : ℕ) : Continuous (G i) :=
  continuous_iff_continuousAt.mpr (fun x => (h i x).continuousAt)

def grad (G : ℕ → ℝ → Jet E m) (i j : ℕ) (z : Point) : Point →L[ℝ] ℝ :=
  sheet j (G (i+1)) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
  sheet (j+1) (G i) z • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem Chain.has (h : Chain G) (hE : LocalPieces E) (hj : j < m)
    (i : ℕ) (z : Point) (hz : z ∈ univ ×ˢ E) :
    HasFDerivWithinAt (sheet j (G i)) (grad G i j z) (univ ×ˢ E) z := by
  let D := fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (G (i+1) x)
  have hd : ∀ x ∈ univ, HasFDerivWithinAt (G i) (D x) univ x :=
    fun x _ => (h i x).hasFDerivAt.hasFDerivWithinAt
  have he : differential (G i) j D z = grad G i j z := by
    apply ContinuousLinearMap.ext
    intro v
    rw [differential_apply]
    change get E m j z.2 (v.1 • G (i+1) z.1) + _ =
      get E m j z.2 (G (i+1) z.1)*v.1 + sheet (j+1) (G i) z*v.2
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [← he]
  exact sheet_has hE hj (h.cont i).continuousOn hd z hz

theorem Chain.smooth (h : Chain G) (hE : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    (i j : ℕ) (hj : j+n ≤ m) :
    ContDiffOn ℝ n (sheet j (G i)) (univ ×ˢ E) := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact sheet_cont (h.cont i).continuousOn j
  | succ n ih =>
    have h₁ := (ih (i+1) j (by omega)).smul (contDiffOn_const
      (c := ContinuousLinearMap.fst ℝ ℝ ℝ))
    have h₂ := (ih i (j+1) (by omega)).smul (contDiffOn_const
      (c := ContinuousLinearMap.snd ℝ ℝ ℝ))
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_univ.prod hu)]
    exact ⟨by simp,grad G i j,h₁.add h₂,h.has hE (by omega) i⟩

theorem Chain.partial (h : Chain G) (hE : LocalPieces E) (hj : j < m) (i : ℕ) :
    EqOn (Partials.coord 0 (sheet j (G i))) (sheet j (G (i+1))) (interior (univ ×ˢ E)) ∧
    EqOn (Partials.coord 1 (sheet j (G i))) (sheet (j+1) (G i)) (interior (univ ×ˢ E)) := by
  have hd (z : Point) (hz : z ∈ interior (univ ×ˢ E)) :
      fderiv ℝ (sheet j (G i)) z = grad G i j z :=
    ((h.has hE hj i z (interior_subset hz)).hasFDerivAt
      (mem_interior_iff_mem_nhds.mp hz)).fderiv
  constructor <;> intro z hz <;> simp [Partials.coord,hd z hz,grad]

theorem Chain.vertical (h : Chain G) (hE : LocalPieces E) (hj : j ≤ m) :
    EqOn (mixed 0 j (sheet 0 (G 0))) (sheet j (G 0)) (interior (univ ×ˢ E)) := by
  induction j with
  | zero => intro z hz; rfl
  | succ j ih =>
    rw [show mixed 0 (j+1) (sheet 0 (G 0)) =
      Partials.coord 1 (mixed 0 j (sheet 0 (G 0))) by
        simp only [mixed,Function.iterate_zero_apply,Function.iterate_succ_apply']]
    exact (LevelComparison.coord_congr isOpen_interior (ih (by omega)) 1).trans
      (h.partial hE hj 0).2

/-- A derivative of total order m never differentiates the top
vertical component in the proof of the coordinate identities. -/
theorem Chain.identity (h : Chain G) (hE : LocalPieces E) (hij : i+j ≤ m) :
    EqOn (mixed i j (sheet 0 (G 0))) (sheet j (G i)) (interior (univ ×ˢ E)) := by
  induction i with
  | zero => exact h.vertical hE (by omega)
  | succ i ih =>
    rw [← coord_first_mixed]
    exact (LevelComparison.coord_congr isOpen_interior (ih (by omega)) 0).trans
      (h.partial hE (by omega) i).1

end Spatial

section Fourier
open SlowStrip SlowSynthesis
open Partials (mixed)
open LevelComparison (rescale)

variable {p : Scales} {ε : ℝ}
    {a : p.Flux (Jet (domain ε) m)} {f g : p.Fourier (domain ε) m}

/-- The graph as an ordinary real function, before horizontal rescaling. -/
def output (f : p.Fourier (domain ε) m) : LevelGraph.Point → ℝ :=
  sheet 0 (fun z => synthesis 0 f z.1 z.2)

theorem output_eq (f : p.Fourier (domain ε) m) (t x y : ℝ) :
    output f ((t,x),y) = (GraphIncrement.profile (synthesis 0 f t x) y).re := by
  unfold output sheet
  rw [get_eq]
  simp only [component_eq _ _ (Nat.zero_le m),GraphIncrement.profile]
  rfl

theorem initial (he : a.Evolves f g) (x y : ℝ) : output g ((0,x),y) = 0 := by
  simp only [output,sheet,SlowSynthesis.initial a he,map_zero]

theorem time_deriv (h : p.L ≤ p.c) (he : a.Evolves f g) (t : p.I) (x y : ℝ) :
    HasDerivWithinAt (fun s => output g ((s,x),y)) (get (domain ε) m 0 y (rhs a 0 f t x))
      p.I t :=
  (get (domain ε) m 0 y).hasFDerivAt.comp_hasDerivWithinAt t.val
    (SlowSynthesis.time_deriv a h he 0 t x)

theorem smooth (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 1 ≤ m)
    (h : p.L ≤ p.c) (hg : a.Evolves f g) :
    ContDiffOn ℝ 1 (output g) (LevelGraph.shape p.I (LevelGraph.bands ε)) := by
  rw [← LevelVelocity.domain_eq]
  obtain ⟨hp,hu⟩ := domain_geometry he he'
  exact sheet_one hp hu ((uniqueDiffOn_Icc p.time_pos).prod uniqueDiffOn_univ)
    (j := 0) hm (SlowSynthesis.contDiffOn a h hg 0)

def horizontal (f : p.Fourier (domain ε) m) (t : p.I) (i : ℕ) (x : ℝ) :=
  p.scale t ^ i • synthesis i f t (p.scale t * x)

theorem chain (h : p.L ≤ p.c) (t : p.I) : Chain (horizontal f t) := by
  intro i x
  have hd := ((horizontal_deriv h i f t (p.scale t * x)).scomp x
    ((hasDerivAt_id' x).const_mul (p.scale t))).const_smul (p.scale t ^ i)
  simpa only [horizontal,mul_one,smul_smul,pow_succ] using! hd

theorem rescale_eq (f : p.Fourier (domain ε) m) (t : p.I) :
    rescale (output f) t (p.scale t) = sheet 0 (horizontal f t 0) := by
  funext z
  simp only [rescale,output,sheet,horizontal,pow_zero,one_smul]

theorem horizontal_norm (h : p.L ≤ p.c) (t : p.I) (i : ℕ) (x : ℝ) :
    ‖horizontal f t i x‖ ≤ i.factorial * ‖f‖ := by
  have hb := physical_estimate h f t i x
  rw [physical_deriv h] at hb
  exact hb

theorem point_bound (h : p.L ≤ p.c) (t : p.I) (x : ℝ) : ‖synthesis 0 f t x‖ ≤ ‖f‖ := by
  have hp : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hb := horizontal_norm (f := f) h t 0 (x / p.scale t)
  simpa only [horizontal,mul_div_cancel₀ x hp.ne',pow_zero,one_smul,Nat.factorial_zero,
    Nat.cast_one,one_mul] using hb

theorem spatial (he : 0 < ε) (he' : ε ≤ 1/10) (h : p.L ≤ p.c) (t : p.I) :
    ContDiffOn ℝ m (rescale (output f) t (p.scale t)) (LevelComparison.domain ε) := by
  rw [rescale_eq,LevelComparison.domain,← LevelVelocity.domain_eq]
  obtain ⟨hp,hu⟩ := domain_geometry he he'
  exact (chain h t).smooth hp hu 0 0 (by omega)

/-- No frequency derivative of a majorant is used. The horizontal
factor in the physical variables is differentiated before applying
the coordinate projections. -/
theorem mixed_bound (he : 0 < ε) (he' : ε ≤ 1/10) (h : p.L ≤ p.c)
    (t : p.I) (hij : i+j ≤ m) {z : Point} (hz : z ∈ interior (LevelComparison.domain ε)) :
    |mixed i j (rescale (output f) t (p.scale t)) z| ≤ i.factorial * ‖f‖ := by
  rw [LevelComparison.domain,← LevelVelocity.domain_eq] at hz
  rw [rescale_eq,(chain h t).identity (domain_geometry he he').1 hij hz]
  exact (get_bound _ _ (interior_subset hz).2).trans (horizontal_norm h t i z.1)

theorem physical (he : 0 < ε) (he' : ε ≤ 1/10) (h : p.L ≤ p.c)
    {l : ℝ} (hf : ‖f‖ ≤ StripTimes.epsilon l ^ 3) (t : p.I) (i j : ℕ)
    (hij : i+j ≤ m) (z : Point) (hz : z ∈ interior (LevelComparison.domain ε)) :
    |mixed i j (rescale (output f) t (p.scale t)) z| ≤ m.factorial * StripTimes.epsilon l^3 :=
  (mixed_bound he he' h t hij hz).trans (mul_le_mul
    (by exact_mod_cast Nat.factorial_le (show i ≤ m by omega)) hf (norm_nonneg _) (by positivity))



/-- The small solution is in the actual two-band level-set class.
In particular the one-sided derivatives in the class are computed
from the first vertical component of the jet. -/
theorem admissible (B : Weighted.Front) {f g : p.Fourier (domain B.ε) m}
    {a : p.Flux (Jet (domain B.ε) m)}
    (he' : B.ε ≤ 1/10) (hm : 1 ≤ m) (h : p.L ≤ p.c)
    (hg : a.Evolves f g) (hb : ‖g‖ ≤ 1/32) :
    LevelGraph.Admissible B.ε p.I (Weighted.p B) (output g) := by
  have hz := smooth B.small.1 he' hm h hg
  refine ⟨B.small.1,he',(LevelVelocity.smooth_p B).continuous,Weighted.p_odd B,
    LevelVelocity.support_p B,hz,?_,?_⟩
  · rintro ⟨⟨t,x⟩,y⟩ hp
    have hy : y ∈ domain B.ε := by rw [LevelVelocity.domain_eq]; exact hp.2
    exact (get_bound _ _ hy).trans ((point_bound h ⟨t,hp.1.1⟩ x).trans hb)
  · rintro ⟨⟨t,x⟩,y⟩ hp
    have hy : y ∈ domain B.ε := by rw [LevelVelocity.domain_eq]; exact hp.2
    have hD : HasDerivWithinAt (fun s => output g ((t,x),s))
        (get (domain B.ε) m 1 y (synthesis 0 g t x)) (LevelGraph.bands B.ε) y := by
      rw [← LevelVelocity.domain_eq]
      exact get_deriv (domain_geometry B.small.1 he').1 (j := 0) hm (synthesis 0 g t x) hy
    have hd := (hz.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt
      (s := LevelGraph.bands B.ε) y
      (((hasDerivAt_const y (t,x)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ hu ↦ ⟨hp.1,hu⟩)
    have hu := LevelGraph.unique_bands B.small.1 y hp.2
    change ‖fderivWithin ℝ (output g) (LevelGraph.shape p.I (LevelGraph.bands B.ε))
      ((t,x),y) (0,1)‖ ≤ _
    rw [← hd.derivWithin hu]
    change ‖derivWithin (fun s ↦ output g ((t,x),s)) (LevelGraph.bands B.ε) y‖ ≤ _
    rw [hD.derivWithin hu,Real.norm_eq_abs]
    exact (get_bound _ _ hy).trans ((point_bound h ⟨t,hp.1.1⟩ x).trans hb)

theorem horizontal_output (h : p.L ≤ p.c) (t : p.I) (x y : ℝ) :
    HasDerivAt (fun z => output f ((t,z),y))
      (get (domain ε) m 0 y (synthesis 1 f t x)) x :=
  (get (domain ε) m 0 y).hasFDerivAt.comp_hasDerivAt x
    (horizontal_deriv h 0 f t x)

/-- Real-space level equation, with the horizontal derivative applied
only to the high linear and nonlinear fluxes. -/
theorem equation (h : p.L ≤ p.c) (he : a.Evolves f g) (t : p.I) (x y : ℝ) :
    HasDerivWithinAt (fun s => output g ((s,x),y))
      (output (a.low f + a.drive) ((t,x),y) + p.scale t *
        deriv (fun z => output (a.high f + a.series.sum f) ((t,z),y)) x) p.I t := by
  have ht := time_deriv h he t x y
  rw [rhs_eq a h,(horizontal_deriv h 0 _ _ _).deriv,map_add,map_smul,smul_eq_mul] at ht
  rw [(horizontal_output h t x y).deriv]
  exact ht

end Fourier
section Scalar
open SlowStrip StripTimes
open Partials (mixed)
open LevelComparison (rescale scalar)
open LevelVelocity (slice)
open LevelGraph (W cylinder)
open EarlyTensor (BddJet)
open EarlyTrace (onTime)

theorem initial_scalar (B : Weighted.Front) {p : Scales}
    {f g : p.Fourier (domain B.ε) m} {a : p.Flux (Jet (domain B.ε) m)}
    (hg : a.Evolves f g) :
    slice (W (Weighted.p B) p.scale (output g)) 0 = scalar (Weighted.p B) 0 := by
  rw [← LevelComparison.scalar_eq]
  have h0 : rescale (output g) 0 (p.scale 0) = 0 := by
    funext z
    exact initial hg _ _
  rw [h0]

/-- Lemma 5.5(ii), the full physical-space estimate, uniformly in the
scale data, interval, and flux. The order is m = n+1. The difference
bound includes order m, and joint jet continuity is obtained through
order m-1 without taking a time derivative of a top spatial derivative. -/
theorem eventual_scalar (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℝ in atTop, ∀ (p : Scales)
      (a : p.Flux (Jet (domain B.ε) (n+1))) (f g : p.Fourier (domain B.ε) (n+1)),
      p.L ≤ p.c → ContDiffOn ℝ 1 p.scale p.I → a.Evolves f g →
      ‖g‖ ≤ epsilon l ^ 3 →
      let w := W (Weighted.p B) p.scale (output g)
      LevelGraph.Admissible B.ε p.I (Weighted.p B) (output g) ∧
      ContDiffOn ℝ 1 w (cylinder p.I) ∧
      slice w 0 = scalar (Weighted.p B) 0 ∧
      BddJet n C (onTime (T := p.T) w) ∧
      ∀ t : p.I, ∀ i j : ℕ, i+j ≤ n+1 → ∀ x,
        |mixed i j (slice w t - scalar (Weighted.p B) 0) x| ≤ epsilon l^2 := by
  obtain ⟨C,hC,hs⟩ := EarlyTrace.background_mixed B he n (n+1).factorial (by positivity)
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hε : Tendsto epsilon atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp hl
  have h₃ : Tendsto (fun l => epsilon l^3) atTop (𝓝 0) := by simpa using hε.pow 3
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,h₃.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with l hb hsmall
  intro p a f g h hd hg hsize w
  have ha := admissible B he (by omega) h hg (hsize.trans hsmall)
  have hu : UniqueDiffOn ℝ p.I := uniqueDiffOn_Icc p.time_pos
  have hw : ContDiffOn ℝ 1 w (cylinder p.I) :=
    (((ha.pos_component hu).smooth_W hu hd).add
      ((ha.neg_component hu).smooth_W hu hd)).congr (fun _ hx => ha.W_split p.scale hx)
  refine ⟨ha,hw,initial_scalar B hg,?_⟩
  exact hb (T := p.T) (I := p.I) Set.Subset.rfl (output g) p.scale
    (spatial B.small.1 he h) (physical B.small.1 he h hsize) hw.continuousOn

end Scalar

end Gsqg.SlowProfile
