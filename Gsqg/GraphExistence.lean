module

public import Gsqg.Graph
public import Gsqg.VerticalProduct
public import Gsqg.Forced
public import Gsqg.Compactness
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# The graph equation on a closed pair of intervals (Lemma 4.7)

The kernel only needs to be specified on the difference set, inside [-3,3].
The convolution acts on the full vertical jet of the zero extension of pf.
The forcing is integrable in time. No time continuity of its representative is
assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Gsqg.GraphExistence

open Gsqg.Compactness (rep rep_of_mem)

abbrev Window := Icc (-3:ℝ) 3

/-- Clamp only the kernel argument. This does not modify any evaluation on
the difference set of the two faces. -/
def extend (K : C(Window, ℂ)) (v : ℝ) : ℂ :=
  K (projIcc (-3) 3 (by norm_num) v)

theorem extend_continuous (K : C(Window, ℂ)) : Continuous (extend K) :=
  K.continuous.comp continuous_projIcc

theorem extend_bound (K : C(Window, ℂ)) (v : ℝ) : ‖extend K v‖ ≤ ‖K‖ :=
  K.norm_coe_le_norm _

theorem extend_diff {E : Set ℝ} (hE : E ⊆ Icc (-5/4) (5/4))
    (G : C(ℝ, ℂ)) {y z : ℝ} (hy : y ∈ E) (hz : z ∈ E) :
    extend (G.restrict Window) (y-z) = G (y-z) := by
  obtain ⟨hy₁, hy₂⟩ := hE hy
  obtain ⟨hz₁, hz₂⟩ := hE hz
  have h : y-z ∈ Window := ⟨by linarith, by linarith⟩
  unfold extend
  rw [projIcc_of_mem _ h]
  rfl

section Extension
variable {E : Set ℝ}

theorem rep_out (f : C(E,ℂ)) {x : ℝ} (hx : x ∉ E) : rep f x = 0 := by
  simp [rep, hx]

theorem rep_continuousOn (f : C(E,ℂ)) : ContinuousOn (rep f) E := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : E.domRestrict (rep f) = f := by
    funext x
    exact rep_of_mem _ x.property
  rw [he]
  exact f.continuous

theorem rep_continuous (hE : IsClosed E) (f : C(E,ℂ))
    (hf : ∀ y ∈ frontier E, rep f y = 0) : Continuous (rep f) := by
  have hc : ContinuousOn (rep f) (closure Eᶜ) := by
    refine (continuousOn_const (c := (0 : ℂ))).congr ?_
    intro y hy
    by_cases h : y ∈ E
    · exact hf y (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure h, hy⟩)
    · exact rep_out _ h
  have hu := (rep_continuousOn f).union_of_isClosed hc hE isClosed_closure
  apply continuousOn_univ.mp
  exact hu.mono (by intro x _; exact or_iff_not_imp_left.mpr fun h => subset_closure h)

/-- There is no jump at the boundary. At a boundary point both the value
and the next jet component must vanish to glue the two derivatives. -/
theorem rep_derivative (hE : IsClosed E) {f d : C(E,ℂ)}
    (hd : ∀ y ∈ E, HasDerivWithinAt (rep f) (rep d y) E y)
    (hf : ∀ y ∈ frontier E, rep f y = 0)
    (hdz : ∀ y ∈ frontier E, rep d y = 0) (x : ℝ) :
    HasDerivAt (rep f) (rep d x) x := by
  by_cases hx : x ∈ E
  · by_cases hi : x ∈ interior E
    · exact (hd x hx).hasDerivAt (mem_interior_iff_mem_nhds.mp hi)
    have hb : x ∈ frontier E := ⟨subset_closure hx, hi⟩
    have hc : HasDerivWithinAt (rep f) (rep d x) Eᶜ x := by
      rw [hdz x hb]
      exact (hasDerivWithinAt_const x Eᶜ (0:ℂ)).congr
        (fun _ h => rep_out _ h) (hf x hb)
    have h := (hd x hx).union hc
    rwa [union_compl_self, hasDerivWithinAt_univ] at h
  · rw [rep_out _ hx]
    exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
      ((hE.isOpen_compl.eventually_mem hx).mono fun _ h => rep_out _ h)

variable [CompactSpace E]

theorem rep_integrable (f : C(E,ℂ)) : Integrable (rep f) := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  exact ((rep_continuousOn f).integrableOn_compact hE).integrable_of_forall_notMem_eq_zero
    fun _ hx => rep_out _ hx

theorem rep_hasCompactSupport (f : C(E,ℂ)) : HasCompactSupport (rep f) := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  apply hE.of_isClosed_subset isClosed_closure
  exact closure_minimal (fun x hx => by_contra fun hn => hx (rep_out f hn)) hE.isClosed

/-- A bounded operator on a single vertical coordinate. -/
def smear (K : C(Window,ℂ)) (f : C(E,ℂ)) : C(E,ℂ) :=
  ⟨fun y => Graph.graphConvolution (extend K) (rep f) y,
    by
      have hb : BddAbove (range (fun v => ‖extend K v‖)) :=
        ⟨‖K‖, by rintro _ ⟨v, rfl⟩; exact extend_bound _ v⟩
      have hc := hb.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
        (extend_continuous K) (rep_integrable f)
      exact hc.comp continuous_subtypeVal⟩

theorem smear_apply (K : C(Window,ℂ)) (f : C(E,ℂ)) (y : E) :
    smear K f y = ∫ z in E, extend K (y-z) * rep f z := by
  change (∫ v, extend K v * rep f (y-v)) = _
  rw [← integral_sub_left_eq_self _ volume (y:ℝ)]
  simp only [sub_sub_self]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz => by
    rw [rep_out f hz, mul_zero]

theorem smear_norm (K : C(Window,ℂ)) (f : C(E,ℂ)) :
    ‖smear K f‖ ≤ volume.real E * ‖K‖ * ‖f‖ := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro y
  rw [smear_apply, mul_assoc, mul_comm (volume.real E)]
  refine norm_setIntegral_le_of_norm_le_const hE.measure_lt_top fun z hz => ?_
  rw [norm_mul, rep_of_mem f hz]
  exact mul_le_mul (extend_bound _ _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

theorem smear_integrable (K : C(Window,ℂ)) (f : C(E,ℂ)) (y : E) :
    IntegrableOn (fun z => extend K (y-z) * rep f z) E := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  exact (((extend_continuous K).comp
    (continuous_const.sub continuous_id)).continuousOn.mul
      (rep_continuousOn f)).integrableOn_compact hE

def smearLinear (E : Set ℝ) [CompactSpace E] :
    C(Window,ℂ) →ₗ[ℂ] C(E,ℂ) →ₗ[ℂ] C(E,ℂ) where
  toFun K :=
    { toFun := smear K
      map_add' := by
        intro f g
        ext1 y
        rw [add_apply, smear_apply, smear_apply, smear_apply,
          ← integral_add (smear_integrable K f y) (smear_integrable K g y)]
        apply setIntegral_congr_fun
          (isCompact_iff_compactSpace.mpr (by infer_instance : CompactSpace E)).measurableSet
        intro z hz
        simp only [rep_of_mem _ hz, add_apply, mul_add]
      map_smul' := by
        intro c f
        ext1 y
        simp only [RingHom.id_apply, smul_apply, smear_apply]
        rw [← integral_smul]
        apply setIntegral_congr_fun
          (isCompact_iff_compactSpace.mpr (by infer_instance : CompactSpace E)).measurableSet
        intro z hz
        simp only [rep_of_mem _ hz, smul_apply, smul_eq_mul]
        ring }
  map_add' := by
    intro K L
    ext1 f
    change smear (K+L) f = smear K f + smear L f
    ext1 y
    rw [add_apply, smear_apply, smear_apply, smear_apply,
      ← integral_add (smear_integrable K f y) (smear_integrable L f y)]
    simp only [extend, add_apply, add_mul]
  map_smul' := by
    intro c K
    ext1 f
    change smear (c • K) f = c • smear K f
    ext1 y
    rw [smul_apply, smear_apply, smear_apply, ← integral_smul]
    simp only [extend, smul_apply, smul_eq_mul, mul_assoc]

/-- Operator norm continuity in the kernel on the fixed window. -/
def smearCLM (E : Set ℝ) [CompactSpace E] :
    C(Window,ℂ) →L[ℂ] C(E,ℂ) →L[ℂ] C(E,ℂ) :=
  (smearLinear E).mkContinuous₂ (volume.real E) smear_norm

theorem smearCLM_apply (K : C(Window,ℂ)) (f : C(E,ℂ)) : smearCLM E K f = smear K f := rfl

theorem smear_diff (K : C(Window,ℂ)) {f d : C(E,ℂ)}
    (hd : ∀ y ∈ E, HasDerivWithinAt (rep f) (rep d y) E y)
    (hf : ∀ y ∈ frontier E, rep f y = 0)
    (hdz : ∀ y ∈ frontier E, rep d y = 0)
    (y : ℝ) (hy : y ∈ E) :
    HasDerivWithinAt (rep (smearCLM E K f)) (rep (smearCLM E K d) y) E y := by
  have hE : IsClosed E := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hr := rep_derivative hE hd hf hdz
  have hder : deriv (rep f) = rep d := funext fun x => (hr x).deriv
  have hc : ContDiff ℝ 1 (rep f) := by
    rw [contDiff_one_iff_deriv, hder]
    exact ⟨fun x => (hr x).differentiableAt, rep_continuous hE d hdz⟩
  have h := (rep_hasCompactSupport f).hasDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) ((extend_continuous K).locallyIntegrable (μ := volume)) hc y
  rw [hder] at h
  rw [rep_of_mem _ hy]
  refine h.hasDerivWithinAt.congr_of_mem ?_ hy
  intro z hz
  rw [rep_of_mem _ hz]
  rfl

end Extension

section Evolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a b s : ℝ}

/-- The strong initial-value problem on the whole closed time interval.
The initial time can lie anywhere in the interval. -/
def Solves (A : ℝ → X →L[ℝ] X) (g : ℝ → X) (a b s : ℝ) (x : X) (u : ℝ → X) : Prop :=
  AbsolutelyContinuousOnInterval u a b ∧ u s = x ∧
  ∀ᵐ t, t ∈ Icc a b → HasDerivAt u (A t (u t) + g t) t

/-- Identify absolutely continuous solutions with integral solutions, including
the endpoint data. This supplies uniqueness for strong solutions, without
assuming differentiability at every time. -/
theorem solves_iff_mild {A : ℝ → X →L[ℝ] X} {g u : ℝ → X} {x : X}
    (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) :
    Solves A g a b s x u ↔ Indefinite.Mild A g a b s x u := by
  have hab := hs.1.trans hs.2
  constructor
  · rintro ⟨hu, hu₀, hdu⟩
    have huc := hu.continuousOn
    rw [uIcc_of_le hab] at huc
    refine ⟨huc, ?_⟩
    let v t := A t (u t) + g t
    have hv : IntervalIntegrable v volume a b :=
      ((hA.clm_apply huc).intervalIntegrable_of_Icc hab).add hg
    have hZ := hu.sub (Indefinite.primitive_ac hv (Icc_subset_uIcc hs) x)
    have hd : ∀ᵐ t, t ∈ uIcc a b →
        HasDerivAt (fun t => u t - (x + ∫ r in s..t, v r)) 0 t := by
      filter_upwards [hdu, hv.ae_hasDerivAt_integral] with t ht hv' h
      have H : HasDerivAt u (v t) t := ht (by rwa [uIcc_of_le hab] at h)
      have hz := H.sub ((hv' h s (Icc_subset_uIcc hs)).const_add x)
      rw [sub_self] at hz
      exact hz
    obtain ⟨c, hc⟩ := hZ.const_of_ae_hasDerivAt_zero hd
    have hz : c = 0 := by simpa [hu₀] using (hc s (Icc_subset_uIcc hs)).symm
    intro t ht
    exact sub_eq_zero.mp ((hc t (Icc_subset_uIcc ht)).trans hz)
  · intro h
    obtain ⟨hu, hd⟩ := Indefinite.mild_regularity hA hg hs h
    refine ⟨hu, by simpa using h.2 s hs, ?_⟩
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
    exact (ae_restrict_iff' measurableSet_Icc).mp hd

theorem strong_exists_unique {A : ℝ → X →L[ℝ] X} {g : ℝ → X}
    (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) (x : X) :
    ∃ u, Solves A g a b s x u ∧ ∀ w, Solves A g a b s x w → EqOn u w (Icc a b) := by
  obtain ⟨u, hu, huniq⟩ := Indefinite.mild_exists_unique hA hg hs x
  exact ⟨u, (solves_iff_mild hA hg hs).mpr hu, fun w hw =>
    huniq w ((solves_iff_mild hA hg hs).mp hw)⟩

omit [CompleteSpace X] in
/-- The equation commutes with a continuous linear embedding into the
energy space if it intertwines the generators. Equality is local in time. -/
theorem intertwine {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℝ → X →L[ℝ] X} {B : ℝ → Y →L[ℝ] Y} {g u : ℝ → X} {x : X}
    (ι : X →L[ℝ] Y) (hcomm : ∀ t ∈ Icc a b, ∀ z, ι (A t z) = B t (ι z))
    (hu : Solves A g a b s x u) :
    Solves B (fun t => ι (g t)) a b s (ι x) (fun t => ι (u t)) := by
  refine ⟨ι.lipschitzWith.comp_absolutelyContinuousOnInterval hu.1, congrArg ι hu.2.1, ?_⟩
  filter_upwards [hu.2.2] with t h ht
  have he := ι.hasFDerivAt.comp_hasDerivAt t (h ht)
  rw [map_add, hcomm t ht] at he
  exact he

end Evolution

section GraphOperator

open Gsqg.VerticalJet

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- Flatness through order m. This ensures that extension by zero can
precede differentiation in the convolution. -/
def Flat (u : Jet E m) : Prop :=
  ∀ i, ∀ y ∈ frontier E, rep (coord E m i u) y = 0

variable (hE : LocalPieces E) (P : Jet E m →L[ℂ] Jet E m) (hP : ∀ f, Flat (P f))

/-- Apply the convolution coordinate by coordinate after multiplying by
a flat profile. No derivative is placed on the kernel. -/
def convolveJet (K : C(Window,ℂ)) (f : Jet E m) : Jet E m :=
  VerticalJet.mk E m (fun i => smearCLM E K (coord E m i (P f)))
    (fun i => smear_diff K (VerticalJet.deriv E m hE (P f) i)
      (hP f i.castSucc) (hP f i.succ))

theorem coord_convolveJet (K : C(Window,ℂ)) (f : Jet E m) (i : Fin (m+1)) :
    coord E m i (convolveJet hE P hP K f) = smearCLM E K (coord E m i (P f)) := rfl

def convolveJetLinear : C(Window,ℂ) →ₗ[ℂ] Jet E m →ₗ[ℂ] Jet E m where
  toFun K :=
    { toFun := convolveJet hE P hP K
      map_add' := by
        intro f g
        apply VerticalJet.ext E m
        intro i
        simp only [map_add, coord_convolveJet]
      map_smul' := by
        intro c f
        apply VerticalJet.ext E m
        intro i
        simp only [RingHom.id_apply, map_smul, coord_convolveJet] }
  map_add' := by
    intro K L
    ext1 f
    change convolveJet hE P hP (K+L) f =
      convolveJet hE P hP K f + convolveJet hE P hP L f
    apply VerticalJet.ext E m
    intro i
    simp only [map_add, coord_convolveJet, add_apply]
  map_smul' := by
    intro c K
    ext1 f
    change convolveJet hE P hP (c • K) f = c • convolveJet hE P hP K f
    apply VerticalJet.ext E m
    intro i
    simp only [map_smul, coord_convolveJet, smul_apply]

theorem norm_convolveJet (K : C(Window,ℂ)) (f : Jet E m) :
    ‖convolveJet hE P hP K f‖ ≤ volume.real E * ‖P‖ * ‖K‖ * ‖f‖ := by
  calc
    _ = ∑ i, ‖smear K (coord E m i (P f))‖ := by
      simp only [norm_eq_sum E m (convolveJet _ _ _ _ _), coord_convolveJet, smearCLM_apply]
    _ ≤ ∑ i, volume.real E * ‖K‖ * ‖coord E m i (P f)‖ :=
      Finset.sum_le_sum fun i _ => smear_norm K _
    _ = volume.real E * ‖K‖ * ‖P f‖ := by rw [← Finset.mul_sum, ← norm_eq_sum]
    _ ≤ volume.real E * ‖K‖ * (‖P‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm _) (by positivity)
    _ = _ := by ring

/-- The kernel-to-operator map is linear and continuous in the uniform
norm on the fixed window, for every vertical order. -/
def convolveJetCLM : C(Window,ℂ) →L[ℂ] Jet E m →L[ℂ] Jet E m :=
  (convolveJetLinear hE P hP).mkContinuous₂ (volume.real E * ‖P‖)
    (norm_convolveJet hE P hP)

theorem coord_convolveJetCLM (K : C(Window,ℂ)) (f : Jet E m) (i : Fin (m+1)) (y : E) :
    coord E m i (convolveJetCLM hE P hP K f) y =
      ∫ z in E, extend K (y-z) * rep (coord E m i (P f)) z :=
  smear_apply K _ y


/-- The real-linear form of the complex graph generator, for a general
multiplier D (specialized to multiplication by U below). -/
def generator (κ : ℝ) (K : C(Window,ℂ)) (D : Jet E m →L[ℂ] Jet E m) :
    Jet E m →L[ℝ] Jet E m :=
  ((Complex.I * (κ : ℂ)) • (convolveJetCLM hE P hP K - D)).restrictScalars ℝ

theorem generator_apply (κ : ℝ) (K : C(Window,ℂ)) (D : Jet E m →L[ℂ] Jet E m)
    (f : Jet E m) : generator hE P hP κ K D f =
      (Complex.I * (κ : ℂ)) • (convolveJetCLM hE P hP K f - D f) := rfl

variable {a b s : ℝ} {κ : ℝ → ℝ} {K : ℝ → C(Window,ℂ)}
    {D : ℝ → Jet E m →L[ℂ] Jet E m}

theorem generator_continuousOn (hκ : ContinuousOn κ (Icc a b))
    (hK : ContinuousOn K (Icc a b)) (hD : ContinuousOn D (Icc a b)) :
    ContinuousOn (fun t => generator hE P hP (κ t) (K t) (D t)) (Icc a b) :=
  (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hκ)).smul
      (((convolveJetCLM hE P hP).continuous.comp_continuousOn hK).sub hD))

theorem source_integrable {N : ℝ → Jet E m} (hab : a ≤ b)
    (hκ : ContinuousOn κ (Icc a b)) (hN : IntervalIntegrable N volume a b) :
    IntervalIntegrable (fun t => (Complex.I * (κ t : ℂ)) • N t) volume a b := by
  apply hN.continuousOn_smul
  rw [uIcc_of_le hab]
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hκ)

end GraphOperator


section Profile

open Gsqg.VerticalJet

variable (E : Set ℝ) [CompactSpace E] (m : ℕ)

/-- Restriction of the first m derivatives of a profile to the two faces. -/
def restrictProfile {p : ℝ → ℂ} (hp : ContDiff ℝ m p) : Jet E m :=
  let u (i : Fin (m+1)) : C(E,ℂ) :=
    ⟨fun x => iteratedDeriv i.val p x,
      (hp.continuous_iteratedDeriv i.val (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).comp
        continuous_subtypeVal⟩
  VerticalJet.mk E m u (by
    intro i y hy
    rw [rep_of_mem _ hy]
    change HasDerivWithinAt _ (iteratedDeriv (i.val+1) p y) E y
    rw [iteratedDeriv_succ]
    have h := hp.differentiable_iteratedDeriv i.val (by exact_mod_cast i.isLt)
    exact (h y).hasDerivAt.hasDerivWithinAt.congr_of_mem
      (fun x hx => rep_of_mem _ hx) hy)

theorem coord_restrictProfile {p : ℝ → ℂ} (hp : ContDiff ℝ m p)
    (i : Fin (m+1)) (y : E) :
    coord E m i (restrictProfile E m hp) y = iteratedDeriv i.val p y := rfl

/-- Every derivative of the profile available to the equation vanishes on
the boundary, as a consequence of its support and global regularity. -/
theorem flat_restrictProfile {p : ℝ → ℂ} (hp : ContDiff ℝ m p)
    (hs : tsupport p ⊆ E) : Flat (restrictProfile E m hp) := by
  intro i y hy
  have hE : IsClosed E := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  rw [rep_of_mem _ (hE.frontier_subset hy), coord_restrictProfile]
  have hc := hp.continuous_iteratedDeriv i.val (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  have h₀ : EqOn (iteratedDeriv i.val p) (fun _ => 0) Eᶜ := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hs (Graph.jet_support _ _ h)))
  rw [frontier_eq_closure_inter_closure] at hy
  exact h₀.closure hc continuous_const hy.2

variable {E m}

theorem flat_prod {p : Jet E m} (hp : Flat p) (f : Jet E m) :
    Flat (prodCLM E m p f) := by
  intro i y hy
  have hE : IsClosed E := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hy' := hE.frontier_subset hy
  rw [rep_of_mem _ hy', coord_prod, sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjm : j ≤ m := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    (Nat.le_of_lt_succ i.isLt)
  have hz := hp ⟨j, Nat.lt_succ_of_le hjm⟩ y hy
  rw [rep_of_mem _ hy'] at hz
  rw [smul_apply, mul_apply, component_eq E m hjm, hz, zero_mul, smul_zero]

variable (hE : LocalPieces E) {p : Jet E m} (hp : Flat p)
    (κ : ℝ → ℝ) (K : ℝ → C(Window,ℂ)) (U N : ℝ → Jet E m)

/-- The graph equation as a strong equation for a C^m(E)-valued path. -/
def GraphSolution (a b s : ℝ) (x : Jet E m) (f : ℝ → Jet E m) : Prop :=
  Solves (fun t => generator hE (prodCLM E m p) (flat_prod hp)
    (κ t) (K t) (prodCLM E m (U t)))
    (fun t => (Complex.I * (κ t : ℂ)) • N t) a b s x f

variable {κ K U N} {a b s : ℝ}

/-- Lemma 4.7(i), existence and uniqueness. A single datum at any time
determines an absolutely continuous path, in either time direction.
L¹ forcing suffices. -/
theorem graph_exists_unique (hκ : ContinuousOn κ (Icc a b))
    (hK : ContinuousOn K (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hN : IntervalIntegrable N volume a b) (hs : s ∈ Icc a b) (x : Jet E m) :
    ∃ f, GraphSolution hE hp κ K U N a b s x f ∧
      ∀ g, GraphSolution hE hp κ K U N a b s x g → EqOn f g (Icc a b) :=
  strong_exists_unique (generator_continuousOn hE (prodCLM E m p) (flat_prod hp)
    hκ hK ((prodCLM E m).continuous.comp_continuousOn hU))
    (source_integrable (hs.1.trans hs.2) hκ hN) hs x


variable {hE hp} {x : Jet E m} {f : ℝ → Jet E m}

theorem GraphSolution.continuousOn (hf : GraphSolution hE hp κ K U N a b s x f) :
    ContinuousOn f (Icc a b) := hf.1.continuousOn.mono Icc_subset_uIcc

theorem GraphSolution.coord_ac (hf : GraphSolution hE hp κ K U N a b s x f)
    (i : Fin (m+1)) (y : E) :
    AbsolutelyContinuousOnInterval (fun t => coord E m i (f t) y) a b :=
  (coordCLM E m i y).lipschitzWith.comp_absolutelyContinuousOnInterval hf.1

/-- The simultaneous a.e. derivative formula at every point and order.
This permits taking suprema in y without selecting an exceptional set
depending on y. -/
theorem GraphSolution.coord_eq (hf : GraphSolution hE hp κ K U N a b s x f) :
    ∀ᵐ t, t ∈ Icc a b → ∀ i : Fin (m+1), ∀ y : E,
      HasDerivAt (fun r => coord E m i (f r) y)
        (Complex.I * (κ t : ℂ) *
          ((∫ z in E, extend (K t) (y-z) * rep (coord E m i (prodCLM E m p (f t))) z)
            - coord E m i (prodCLM E m (U t) (f t)) y + coord E m i (N t) y)) t := by
  filter_upwards [hf.2.2] with t ht ht' i y
  have h := ((coordCLM E m i y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (ht ht')
  have he : ∀ w, (coordCLM E m i y).restrictScalars ℝ w = coordCLM E m i y w := fun _ => rfl
  simp only [he, generator_apply,
    map_add, map_smul, map_sub, smul_eq_mul, coordCLM_apply, coord_convolveJetCLM] at h
  rw [mul_add]
  exact h

/-- Agreement with the whole-line kernel in the paper. Both integration
and evaluation use the actual profile, including the values at both ends
of the two faces. -/
theorem GraphSolution.pointwise {G : ℝ → C(ℝ,ℂ)}
    (hsub : E ⊆ Icc (-5/4) (5/4))
    (hf : GraphSolution hE hp κ (fun t => (G t).restrict Window) U N a b s x f) :
    ∀ᵐ t, t ∈ Icc a b → ∀ y : E,
      HasDerivAt (fun r => coord E m 0 (f r) y)
        (Complex.I * (κ t : ℂ) *
          (-(coord E m 0 (U t) y) * coord E m 0 (f t) y +
            (∫ z in E, G t (y-z) * (rep (coord E m 0 p) z * rep (coord E m 0 (f t)) z))
            + coord E m 0 (N t) y)) t := by
  filter_upwards [hf.coord_eq] with t ht ht' y
  have h := ht ht' 0 y
  simp only [coord_zero_prod, rep_mul, Pi.mul_apply, mul_apply] at h
  have he : (∫ z in E, extend ((G t).restrict Window) (y-z) *
      (rep (coord E m 0 p) z * rep (coord E m 0 (f t)) z)) =
      ∫ z in E, G t (y-z) * (rep (coord E m 0 p) z * rep (coord E m 0 (f t)) z) := by
    apply setIntegral_congr_fun (isCompact_iff_compactSpace.mpr
      (by infer_instance : CompactSpace E)).measurableSet
    intro z hz
    simp only [extend_diff hsub _ y.property hz]
  rw [he, sub_eq_neg_add, ← neg_mul] at h
  exact h

end Profile
end Gsqg.GraphExistence
