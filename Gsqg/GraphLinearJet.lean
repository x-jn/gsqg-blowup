module

public import Gsqg.GraphLinear
public import Gsqg.GraphTame

@[expose] public section

/-!
# The graph forms as symmetric multilinear maps

The common domain used in (nl:N1) and (nl:N2) consists of the actual
C¹(E) coefficients integrable together with their scaled horizontal
derivatives. Multilinearity is proved on the absolutely integrable joint
kernel from (3.19), so no exchange depends on a formal power series.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphLinearJet
open GraphLinear GraphFrequency GraphSlots VerticalJet AnalyticGraph ModeIntegral
open Multilinear (raw delta frequencies spectral)
open Compactness (rep)

variable {μ : Measure ℝ} {L : ℝ} {E : Set ℝ} [CompactSpace E] {q : ℕ}

/-- Actual function representatives of the first-order graph space. -/
def space (μ : Measure ℝ) (L : ℝ) (E : Set ℝ) [CompactSpace E] :
    Submodule ℝ (ℝ → Jet E 1) where
  carrier := {v | StronglyMeasurable v ∧ Integrable v μ ∧ Integrable (dX L v) μ}
  zero_mem' := by
    refine ⟨stronglyMeasurable_zero,integrable_zero _ _ _,?_⟩
    rw [show dX L (0 : ℝ → Jet E 1) = 0 by funext k; simp [dX]]
    exact integrable_zero _ _ _
  add_mem' := by
    rintro f g ⟨hf,hf',hf''⟩ ⟨hg,hg',hg''⟩
    refine ⟨hf.add hg,hf'.add hg',?_⟩
    exact (hf''.add hg'').congr (ae_of_all _ fun k => by simp [dX,smul_add])
  smul_mem' := by
    rintro c f ⟨hf,hf',hf''⟩
    refine ⟨stronglyMeasurable_const.smul hf,hf'.smul c,?_⟩
    exact (hf''.smul c).congr (ae_of_all _ fun k => by
      simp only [Pi.smul_apply,dX]; exact smul_comm _ _ _)

theorem space_graph (hL : 0 ≤ L) (f : space μ L E) :
    IsGraph μ 1 0 L (f : ℝ → Jet E 1) := by
  have h : StronglyMeasurable f.val ∧ Integrable f.val μ ∧ Integrable (dX L f.val) μ := f.property
  refine ⟨h.1.aestronglyMeasurable,?_⟩
  rw [mass_succ h.1.aestronglyMeasurable hL,mass_zero,mass_zero]
  exact ENNReal.add_lt_top.mpr ⟨hasFiniteIntegral_iff_eNorm.mp h.2.1.2,
    hasFiniteIntegral_iff_eNorm.mp h.2.2.2⟩

def ofGraph {f : ℝ → Jet E 1} {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (h : IsGraph μ 1 ρ L f) (hf : StronglyMeasurable f) : space μ L E :=
  ⟨f,hf,h.integrable hρ,(h.dx hL).1.integrable hρ⟩

variable (P : Data E) (v : Fin (q+2) → space μ P.L E)

def family : Family (Fin (q+2)) E 1 where
  α := P.α
  c := P.c
  ε := P.ε
  lambda := P.L
  χ := P.χ
  q := fun t => (P.p t : ℂ)
  A := fun i => (v i).val
  alpha_pos := P.small
  alpha_lt := P.upper
  scale := P.scale
  small := P.signed.small.1
  upper := P.signed.small.2
  shape := P.shape
  nonneg := P.positive
  card := by simp
  order := le_rfl
  cutoff := P.cutoff
  cutoff_bound := P.bounded
  regular := (Complex.ofRealCLM.contDiff.comp P.signed.regular).of_le (by simp)
  support := by intro t ht; simp [P.signed.supported t (by rwa [← P.shape])]
  measurable := fun i => (v i).property.1

def profiles (i : Fin (q+2)) (t : ℝ) := rep (component E 1 0 ((v i).val t))

def kernel (P : Data E) (q : ℕ) :=
  CauchyKernel.coefficient (Fintype.card (Fin (q+2))-1) P.α P.c P.χ (fun t => (P.p t : ℂ))

def jointTerm (x : ℝ) (y : E) := raw (kernel P q) P.L x (profiles P v) y

variable [SigmaFinite μ]

theorem joint_integrable (x : ℝ) (y : E) :
    Integrable (jointTerm P v x y) (Multilinear.joint (Fin (q+2)) μ) := by
  let F := family P v
  have hd := vertical_domain F (μ := μ) (a := 0) (le_refl 0)
    (fun i => of_full (space_graph P.scale (v i))) (by simp)
  obtain ⟨s,hcard,hord,hf,hw⟩ := hd
  have geom : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.signed.small.1 P.signed.small.2 rfl rfl P.shape
  have : Nonempty E := ⟨y⟩
  have h := (KernelFubini.term_inversion (m := fun _ => 1) F.A (fun _ => 0)
    x geom hcard hord P.scale F.measurable hf hw P.small P.upper P.positive P.cutoff
    P.bounded F.regular.continuous F.support).1 y y.property
  have he : KernelFubini.scalar (m := fun _ => 1) F.A (fun _ => 0) = profiles P v := by
    funext i t
    exact ext_eq_rep _
  rw [he] at h
  exact h

theorem joint_formula (x : ℝ) (y : E) :
    (∫ t, jointTerm P v x y t ∂Multilinear.joint (Fin (q+2)) μ) =
      (family P v).form μ 0 x y := by
  rw [jointTerm,Multilinear.joint_eq x (joint_integrable P v x y)]
  simp only [Family.form, Family.term, Pi.zero_apply, iteratedDeriv_zero]
  rfl

omit [SigmaFinite μ] in
theorem profiles_update (i : Fin (q+2)) (f : space μ P.L E) (x : ℝ) (y : E)
    (t : (Fin (q+2) → ℝ) × ℝ × ℝ) :
    jointTerm P (Function.update v i f) x y t =
      kernel P q y t.2 *
        (delta P.L x y (fun k => rep (component E 1 0 (f.val k))) (t.1 i) t.2 *
          ∏ j ∈ Finset.univ \ {i}, delta P.L x y (profiles P v j) (t.1 j) t.2) := by
  let b := fun j => delta P.L x y (profiles P v j) (t.1 j) t.2
  let u := delta P.L x y (fun k => rep (component E 1 0 (f.val k))) (t.1 i) t.2
  have he : (fun j => delta P.L x y (profiles P (Function.update v i f) j) (t.1 j) t.2) =
      Function.update b i u := by
    funext j
    by_cases hj : j = i
    · subst j; simp [profiles,u,delta]
    · simp [profiles,b,hj,delta]
  change _ * (∏ j, delta _ _ _ (profiles P (Function.update v i f) j) (t.1 j) t.2) = _
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ i)]

public def canonical (n : ℕ) : DecidableEq (Fin n) := inferInstance

/-- The form in physical variables as an actual symmetric multilinear map. -/
def form (P : Data E) (μ : Measure ℝ) [SigmaFinite μ] (q : ℕ) (x : ℝ) (y : E) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (q+2) => space μ P.L E) ℂ where
  toFun v := ∫ t, jointTerm P v x y t ∂Multilinear.joint (Fin (q+2)) μ
  map_update_add' := by
    intro inst v i f g
    have he : inst = canonical (q+2) := Subsingleton.elim _ _
    subst inst
    unfold canonical
    rw [← integral_add (joint_integrable P _ x y) (joint_integrable P _ x y)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [Pi.add_apply, profiles_update, Submodule.coe_add, map_add, rep_add, delta]
    ring
  map_update_smul' := by
    intro inst v i c f
    have he : inst = canonical (q+2) := Subsingleton.elim _ _
    subst inst
    unfold canonical
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    simp only [profiles_update, Submodule.coe_smul_of_tower, Pi.smul_apply, delta,
      RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,rep_smul,smul_eq_mul]
    ring

theorem form_eq (x : ℝ) (y : E) : form P μ q x y v = (family P v).form μ 0 x y :=
  joint_formula P v x y

theorem form_symmetric (x : ℝ) (y : E) (e : Equiv.Perm (Fin (q+2))) :
    form P μ q x y (v ∘ e) = form P μ q x y v := by
  rw [form_eq,form_eq]
  simp only [Family.form,Family.term,Pi.zero_apply,iteratedDeriv_zero]
  exact KernelFubini.form_permute μ e (kernel P q y) P.L y x (profiles P v)

end Gsqg.GraphLinearJet
