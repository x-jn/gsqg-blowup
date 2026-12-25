module

public import Gsqg.VerticalJet
public import Gsqg.ModeContinuity

@[expose] public section

/-!
# From Banach-valued modes to the multilinear physical integral

Section 3, `nl:M`, `nl:Dn` and `nl:Dnx`. A free slot carries a continuous
profile. A paid slot carries the graph of its continuous derivative on
the two components, with the sum of the two sup norms. The scalar extension
to the line and its joint measurability are derived from these data.
-/

noncomputable section

open MeasureTheory Set Function
open Gsqg.Multilinear Gsqg.CauchyKernel Gsqg.ModeContinuity

namespace Gsqg.KernelFubini

section Symmetry

variable {ι : Type*} [Fintype ι]

/-- The differentiated kernel with its factorial and the original amplitudes
is unchanged under simultaneous relabeling of the amplitudes and frequencies. -/
theorem original_permute (e : Equiv.Perm ι) (m : ℕ) (G : ℝ → ℝ → ℝ)
    (q : ℝ → ℂ) (l y : ℝ) (g : ι → ℝ → ℂ) (k : ι → ℝ) :
    original m G q l y (g ∘ e) (k ∘ e) = original m G q l y g k := by
  funext r t
  unfold original
  exact congrArg (fun z : ℂ =>
    (-(q t * (↑(iteratedDeriv m (G r) (y-t)) : ℂ)) / ((m+1).factorial : ℂ)) * z)
    (Equiv.prod_comp e (fun i => g i y - phase (-(l * k i * r)) * g i t))

/-- Symmetry of the integrated mode (nl:M). -/
theorem mode_permute (e : Equiv.Perm ι) (K : ℝ × ℝ → ℂ) (l y : ℝ)
    (a : ι → ℝ → ℝ → ℂ) (k : ι → ℝ) :
    mode K l y (a ∘ e) (k ∘ e) = mode K l y a k := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact congrArg (K z * ·) (Equiv.prod_comp e (fun i => a i (k i) y -
    phase (-(l * k i * z.1)) * a i (k i) (y-z.2)))

theorem spectral_permute (e : Equiv.Perm ι) (K : ℝ × ℝ → ℂ) (l y x : ℝ)
    (a : ι → ℝ → ℝ → ℂ) (k : ι → ℝ) :
    spectral K l y (a ∘ e) x (k ∘ e) = spectral K l y a x k := by
  rw [spectral, spectral, mode_permute, show (∑ i, (k ∘ e) i) = ∑ i, k i from Equiv.sum_comp e k]

/-- The product measure is invariant under reindexing, including at atoms.
Consequently the entire form in (3.19) is symmetric in the inputs. -/
theorem form_permute (μ : Measure ℝ) [SigmaFinite μ] (e : Equiv.Perm ι)
    (K : ℝ × ℝ → ℂ) (l y x : ℝ) (a : ι → ℝ → ℝ → ℂ) :
    (∫ k, spectral K l y (a ∘ e) x k ∂frequencies ι μ) =
      ∫ k, spectral K l y a x k ∂frequencies ι μ := by
  have h := measurePreserving_arrowCongr' (fun _ : ι => μ) (fun _ : ι => μ)
    e.symm (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id μ)
  refine (h.integral_comp' (spectral K l y (a ∘ e) x)).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (spectral_permute e K l y x a))

end Symmetry

section Extension

variable {X : Type*} [MeasurableSpace X] {E : Set ℝ} [CompactSpace E]

/-- Zero extension is jointly measurable in an arbitrary measurable parameter
and in height. Compactness of E also makes its inclusion a Borel embedding. -/
theorem ext_uncurry {A : X → C(E, ℂ)} (hA : StronglyMeasurable A) :
    Measurable (uncurry (fun x => ModeContinuity.ext (A x))) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  let T := Prod.map (id : X → X) (Subtype.val : E → ℝ)
  have hT : MeasurableEmbedding T :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hEc.measurableSet)
  let F := fun p : X × E => A p.1 p.2
  have hF : Measurable F :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun y x => A x y)
      (fun x => (A x).continuous) (fun y => (ContinuousMap.measurable_eval y).comp
        hA.measurable)).comp measurable_swap
  have heq : uncurry (fun x => ModeContinuity.ext (A x)) =
      Function.extend T F (fun _ => 0) := by
    funext p
    rcases p with ⟨x,t⟩
    by_cases ht : t ∈ E
    · rw [uncurry_apply_pair, ext_apply _ ht]
      exact (hT.injective.extend_apply F (fun _ => 0) (x,⟨t,ht⟩)).symm
    · simp only [uncurry_apply_pair, ModeContinuity.ext]
      rw [Function.extend_apply' _ _ _ (by
            rintro ⟨u,hu⟩
            exact ht (hu ▸ u.property)),
          Function.extend_apply' _ _ _ (by
            rintro ⟨u,hu⟩
            exact ht ((show (u.2:ℝ) = t from congrArg Prod.snd hu) ▸ u.2.property))]
  rw [heq]
  exact hT.measurable_extend hF measurable_const


omit [CompactSpace E] in
theorem ext_eq_rep (f : C(E,ℂ)) : ModeContinuity.ext f = Compactness.rep f := by
  funext y
  by_cases hy : y ∈ E
  · rw [ext_apply f hy, Compactness.rep_of_mem _ hy]
  · rw [ModeContinuity.ext, Function.extend_apply' _ _ _ (by
          rintro ⟨t,ht⟩
          exact hy (ht ▸ t.property))]
    simp [Compactness.rep, hy]

theorem rep_uncurry {A : X → C(E, ℂ)} (hA : StronglyMeasurable A) :
    Measurable (uncurry (fun x => Compactness.rep (A x))) := by
  simpa only [ext_eq_rep] using ext_uncurry hA

end Extension

open Gsqg.VerticalJet (Jet component pair_component)

section Data

variable {ι : Type*} {s : Finset ι} {m : ι → ℕ}
    {E Jp Jm : Set ℝ} [CompactSpace E]

/-- The geometric requirements for the disjoint positive and negative
intervals. Nondegeneracy permits the relative derivative at an endpoint. -/
structure Geometry (E Jp Jm : Set ℝ) : Prop where
  union : E = Jp ∪ Jm
  plus : Convex ℝ Jp
  minus : Convex ℝ Jm
  closed : ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), IsCompact J
  regular : ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), UniqueDiffOn ℝ J
  separation : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|
  diameter : ∀ u ∈ E, ∀ v ∈ E, |u-v| ≤ 3

omit [CompactSpace E] in
theorem geometry_intervals {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 10)
    (hp : Jp = Icc (1-ε) (1+ε)) (hm : Jm = Icc (-1-ε) (-1+ε)) (hE : E = Jp ∪ Jm) :
    Geometry E Jp Jm := by
  obtain ⟨_,_,_,_,ht,ht',hs,hd⟩ := profile_intervals hε₀ hε hp hm hE
  refine ⟨hE,ht,ht',?_,?_,hs,hd⟩
  · intro J hJ
    rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl <;>
      first | rw [hp]; exact isCompact_Icc | rw [hm]; exact isCompact_Icc
  · intro J hJ
    rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl
    · rw [hp]; exact uniqueDiffOn_Icc (by linarith)
    · rw [hm]; exact uniqueDiffOn_Icc (by linarith)

variable (A : ∀ i, ℝ → Jet E (m i)) (d : ι → ℕ)

/-- Height profile of a single horizontal Fourier coefficient. -/
def amplitude (i : ι) (k : ℝ) := component E (m i) (d i) (A i k)

/-- Extend only for the formulas on the line. -/
def scalar (i : ι) (k : ℝ) := ModeContinuity.ext (amplitude A d i k)

/-- The free slots are measured in C⁰ even when smoother data are supplied. -/
def slope (s : Finset ι) [DecidableEq ι] (i : ι) (k : ℝ) : C(E,ℂ) :=
  if i ∈ s then component E (m i) (d i+1) (A i k) else 0

theorem scalar_measurable (ha : ∀ i, StronglyMeasurable (A i)) (i : ι) :
    Measurable (uncurry (scalar A d i)) :=
  ext_uncurry ((component E (m i) (d i)).continuous.comp_stronglyMeasurable (ha i))

theorem scalar_continuous (i : ι) (k : ℝ) : ContinuousOn (scalar A d i k) E := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (amplitude A d i k).continuous using 1
  funext y
  exact ext_apply _ y.2

variable [DecidableEq ι]

theorem scalar_derivative (geom : Geometry E Jp Jm) (hm : ∀ i ∈ s, d i < m i)
    (i : ι) (hi : i ∈ s) (k : ℝ) (J : Set ℝ) (hJ : J ∈ ({Jp,Jm} : Set (Set ℝ))) :
    DifferentiableOn ℝ (scalar A d i k) J ∧ ∀ t ∈ J,
      derivWithin (scalar A d i k) J t = ModeContinuity.ext (slope A d s i k) t := by
  have hsub : J ⊆ E ∧ Convex ℝ J := by
    rw [geom.union]
    rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl
    · exact ⟨subset_union_left,geom.plus⟩
    · exact ⟨subset_union_right,geom.minus⟩
  have hd := pair_component E (m i) (A i k) (hm i hi)
    J hsub.1 (geom.closed J hJ) hsub.2
  simp only [scalar, amplitude, slope, ite_eq_left hi, ext_eq_rep]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt,
    fun t ht => (hd t ht).derivWithin (geom.regular J hJ t ht)⟩


/-- The actual sup-norm bounds of the two sorts of slots. -/
def size (s : Finset ι) (i : ι) (k : ℝ) :=
  ‖amplitude A d i k‖ + ‖slope A d s i k‖

/-- Assemble the varying scale, frequencies, profiles, and derivatives
as a single parameter of the continuous map proved in Lemma 3.6. -/
def params (geom : Geometry E Jp Jm) (hd : ∀ i ∈ s, d i < m i)
    {l : ℝ} (hl : 0 ≤ l) (k : ι → ℝ) : Params s E Jp Jm :=
  ⟨(l, k, fun i => amplitude A d i (k i), fun i => slope A d s i (k i)),
    hl, fun i hi => by simp [slope, hi],
    fun i hi => scalar_derivative A d geom hd i hi (k i)⟩

/-- Arbitrary measurable choices of both scale and frequency parameters
are allowed. No continuity in the Fourier variable is required. -/
theorem params_measurable {X : Type*} [MeasurableSpace X]
    (geom : Geometry E Jp Jm) (hd : ∀ i ∈ s, d i < m i)
    (hA : ∀ i, StronglyMeasurable (A i))
    {l : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlm : Measurable l)
    {k : X → ι → ℝ} (hk : ∀ i, Measurable (fun x => k x i)) :
    Measurable (fun x => params A d geom hd (hl x) (k x)) := by
  have ha : Measurable (fun x i => amplitude A d i (k x i)) :=
    Measurable.of_eval fun i =>
      ((component E (m i) (d i)).continuous.comp_stronglyMeasurable (hA i)).measurable.comp (hk i)
  have hb : Measurable (fun x i => slope A d s i (k x i)) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ s
    · simp only [slope, ite_eq_left hi]
      exact ((component E (m i) (d i+1)).continuous.comp_stronglyMeasurable
        (hA i)).measurable.comp (hk i)
    · simp only [slope, ite_eq_right hi]
      exact measurable_const
  exact (hlm.prodMk ((Measurable.of_eval hk).prodMk (ha.prodMk hb))).subtype_mk

variable [Fintype ι]

/-- Strong measurability in the sup norm of the output of Lemma 3.6,
including when both the scale and the frequency tuple are variable. -/
theorem mode_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (geom : Geometry E Jp Jm) (hd : ∀ i ∈ s, d i < m i)
    (hA : ∀ i, StronglyMeasurable (A i))
    {l : X → ℝ} (hl : ∀ x, 0 ≤ l x) (hlm : Measurable l)
    {k : X → ι → ℝ} (hk : ∀ i, Measurable (fun x => k x i))
    (M : C(Params s E Jp Jm, C(E,ℂ))) :
    StronglyMeasurable (fun x => M (params A d geom hd (hl x) (k x))) :=
  by
    let _ : BorelSpace (Params s E Jp Jm) :=
      Subtype.borelSpace (α := ℝ × (ι → ℝ) × (ι → C(E,ℂ)) × (ι → C(E,ℂ))) _
    exact (M.continuous.measurable.comp
      (params_measurable A d geom hd hA hl hlm hk)).stronglyMeasurable

variable {μ : Measure ℝ} {l : ℝ}

/-- All hypotheses of the kernel inversion theorem follow from the
strongly measurable jet data and the two displayed L¹ assumptions.
The vertical derivative index d may vary from term to term. -/
theorem inputs (geom : Geometry E Jp Jm) (hn : s.card + 2 = Fintype.card ι)
    (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l) (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ) :
    ∀ y ∈ E, Inputs μ s l y E (scalar A d) (size A d s) := by
  refine inputs_of_components geom.union geom.plus geom.minus geom.separation hn hl
    (scalar_measurable A d hA) ?_ ?_ ?_ ?_
  · intro i k u hu
    rw [scalar, ext_apply _ hu]
    exact ((amplitude A d i k).norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro i hi k J hJ
    obtain ⟨h₁,h₂⟩ := scalar_derivative A d geom hd i hi k J hJ
    refine ⟨h₁, fun u hu => ?_⟩
    have hu' : u ∈ E := by
      rw [geom.union]
      rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl
      · exact Or.inl hu
      · exact Or.inr hu
    rw [h₂ u hu, ext_apply _ hu']
    exact ((slope A d s i k).norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · intro i hi
    unfold size
    simpa only [slope, ite_eq_right hi, norm_zero, add_zero, amplitude] using hf i hi
  · intro i hi
    simpa only [size, slope, ite_eq_left hi, amplitude] using hw i hi


variable [Nonempty E] [SigmaFinite μ] {α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- Equations (3.19) and (3.20) for any differentiated tuple with the
two-free-slot hypotheses. The raw joint absolute convergence precedes
the Bochner integral of the continuous output. -/
theorem term_inversion (x : ℝ) (geom : Geometry E Jp Jm) (hn : s.card + 2 = Fintype.card ι)
    (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l) (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0) :
    let L := coefficient (Fintype.card ι - 1) α c χ q
    (∀ y ∈ E, Integrable (raw L l x (scalar A d) y) (Multilinear.joint ι μ)) ∧
    ∃ f : (ι → ℝ) → C(E, ℂ), (∀ k y, f k y = spectral (L y) l y (scalar A d) x k) ∧
      Integrable f (frequencies ι μ) ∧ ∀ y : E,
        (∫ k, f k ∂frequencies ι μ) y =
          ∫ r : ℝ, ∫ t in E, L y (r, (y:ℝ)-t) * ∏ i,
            (Multilinear.inverse μ (scalar A d i) x y -
             Multilinear.inverse μ (scalar A d i) (x-l*r) t) := by
  let qE : C(E,ℂ) := ⟨fun y => q y, hq.comp continuous_subtypeVal⟩
  have hqb (t : ℝ) : ‖q t‖ ≤ ‖qE‖ := by
    by_cases h : t ∈ E
    · exact qE.norm_coe_le_norm ⟨t,h⟩
    · rw [hs _ h, norm_zero]; exact norm_nonneg _
  exact kernel_inversion x h₀ h₁ hc hχ hχb hq hqb hs geom.diameter
    (inputs A d geom hn hd hl hA hf hw) (scalar_continuous A d)

/-- Continuous-function-valued integrability with the same slotwise
integrability conditions as the differentiated forms in (3.21). -/
theorem term_integrable (x : ℝ) (geom : Geometry E Jp Jm) (hn : s.card + 2 = Fintype.card ι)
    (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l) (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0) :
    ∃ f : (ι → ℝ) → C(E,ℂ), (∀ k y, f k y = spectral
      (coefficient (Fintype.card ι-1) α c χ q y) l y
      (fun i k => Compactness.rep (component E (m i) (d i) (A i k))) x k) ∧
        Integrable f (frequencies ι μ) := by
  obtain ⟨_,f,he,hi,_⟩ :=
    term_inversion A d x geom hn hd hl hA hf hw h₀ h₁ hc hχ hχb hq hs
  refine ⟨f,?_,hi⟩
  have h : scalar A d = fun i k => Compactness.rep (component E (m i) (d i) (A i k)) := by
    funext i k
    exact ext_eq_rep _
  rw [h] at he
  exact he

end Data


section Physical

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {l x y : ℝ}
    {q : ℝ → ℂ} {χ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {E : Set ℝ} {α c : ℝ} {a : ι → ℝ → ℝ → ℂ}

/-- Original physical integrand of (3.20), in the variables r and y'.
The actual product cutoff is differentiated, not just its homogeneous part. -/
def physical (μ : Measure ℝ) (G : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (l x y : ℝ)
    (a : ι → ℝ → ℝ → ℂ) (r t : ℝ) : ℂ :=
  (-(q t * (↑(iteratedDeriv (Fintype.card ι-1) (G r) (y-t)) : ℂ)) /
      ((Fintype.card ι).factorial : ℂ)) *
    ∏ i, (Multilinear.inverse μ (a i) x y - Multilinear.inverse μ (a i) (x-l*r) t)

/-- Restore the original physical kernel and the original vertical variable
after Fubini. The identity is only needed outside a set of horizontal
displacements of measure zero. -/
theorem physical_identification (hE : MeasurableSet E) (hn : 1 ≤ Fintype.card ι)
    (hs : ∀ t ∉ E, q t = 0) (hdiam : ∀ t ∈ E, |y-t| ≤ 3)
    (hG : ∀ r v, |v| ≤ 3 → iteratedDeriv (Fintype.card ι-1) (G r) v =
      χ r * iteratedDeriv (Fintype.card ι-1) (potential α c r) v)
    (hi : Integrable (fun z : ℝ × ℝ =>
      coefficient (Fintype.card ι-1) α c χ q y z * ∏ i, (Multilinear.inverse μ (a i) x y -
        Multilinear.inverse μ (a i) (x-l*z.1) (y-z.2))) strip) :
    Integrable (uncurry (physical μ G q l x y a)) (volume.prod (volume.restrict E)) ∧
      (∫ r : ℝ, ∫ t in E, coefficient (Fintype.card ι-1) α c χ q y (r,y-t) *
        ∏ i, (Multilinear.inverse μ (a i) x y - Multilinear.inverse μ (a i) (x-l*r) t)) =
      ∫ r : ℝ, ∫ t in E, physical μ G q l x y a r t := by
  let L := coefficient (Fintype.card ι-1) α c χ q y
  let F := fun z : ℝ × ℝ => L z * ∏ i, (Multilinear.inverse μ (a i) x y -
      Multilinear.inverse μ (a i) (x-l*z.1) (y-z.2))
  have hF : ∀ z, F z ≠ 0 → y-z.2 ∈ E := by
    intro z hz
    by_contra h
    exact hz (by simp [F,L,coefficient,hs _ h])
  have hr : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
  have he (r : ℝ) (hr : r ≠ 0) (t : ℝ) (ht : t ∈ E) :
      L (r,y-t) * ∏ i, (Multilinear.inverse μ (a i) x y -
        Multilinear.inverse μ (a i) (x-l*r) t) = physical μ G q l x y a r t := by
    have hz : (r,y-t) ≠ (0 : ℝ × ℝ) := fun h => hr (congrArg Prod.fst h)
    simp only [L,coefficient, ite_eq_right hz, sub_sub_cancel,physical,hG r _ (hdiam t ht),
      Nat.sub_add_cancel hn]
  constructor
  · refine (shifted_integrable hi hF hdiam).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with p hp ht
    simp only [sub_sub_cancel]
    exact he p.1 hp p.2 ht
  · refine integral_congr_ae ?_
    filter_upwards [hr] with r hne
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hE] with t ht
    exact he r hne t ht

end Physical

end Gsqg.KernelFubini
