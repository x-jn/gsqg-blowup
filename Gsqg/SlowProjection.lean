module

public import Gsqg.SlowSymmetry
public import Gsqg.KernelIdentification

@[expose] public section

/-!
# Compatibility of the slow solutions and finite-cutoff symbols

The ball in a higher vertical order contracts into the lower-order ball
without any constant. Since the real equation only depends on the zeroth
coordinate, its uniqueness at the lower order proves compatibility without
an intertwining hypothesis on the infinite nonlinear series. We also
identify the two presentations of the closed bands used by §§2 and 3.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.SlowProjection
open VerticalJet SlowStrip SlowSynthesis SlowSymmetry
open SlowProfile (output)
open SlowLinear (LinearPart)
open Weighted (both Front)
open scoped GraphFront

variable {p : Scales} {m n : ℕ} {ε α C : ℝ}

section Lift

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Apply a vertical linear map to the weighted Bochner density. -/
def lift (p : Scales) (L : X →L[ℂ] Y) : p.Space X →L[ℂ] p.Space Y :=
  (L.compLeftContinuous ℂ p.I).compLpL 1 volume

theorem lift_bound (L : X →L[ℂ] Y) : ‖lift p L‖ ≤ ‖L‖ := by
  refine (ContinuousLinearMap.norm_compLpL_le (p := 1) (μ := volume) (L.compLeftContinuous ℂ p.I)).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro g
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact (L.le_opNorm (g t)).trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm t)
    (norm_nonneg _))

theorem lift_raw (L : X →L[ℂ] Y) (f : p.Space X) :
    ∀ᵐ k, ∀ t : p.I, Scales.Symbol.raw (lift p L f) k t = L (Scales.Symbol.raw f k t) := by
  filter_upwards [(L.compLeftContinuous ℂ p.I).coeFn_compLpL f] with k hk
  intro t
  unfold Scales.Symbol.raw lift
  rw [hk,L.map_smul_of_tower]
  rfl

theorem lift_synthesis [CompleteSpace X] [CompleteSpace Y] (L : X →L[ℂ] Y)
    (f : p.Space X) (t : p.I) (x : ℝ) :
    synthesis 0 (lift p L f) t x = L (synthesis 0 f t x) := by
  unfold synthesis
  rw [← L.integral_comp_comm (SlowProduct.Product.integrable_wave f t x)]
  apply integral_congr_ae
  filter_upwards [lift_raw L f] with k hk
  simp only [wave,hk,map_smul]

end Lift

section Lower

variable {D : Set ℝ} [CompactSpace D]

def lower (h : n ≤ m) : Jet D m →L[ℂ] Jet D n :=
  derivativeCLM D m (show 0+n ≤ m by simpa)

def project (h : n ≤ m) (f : p.Fourier D m) : p.Fourier D n := lift p (lower h) f

theorem project_bound (h : n ≤ m) (f : p.Fourier D m) : ‖project h f‖ ≤ ‖f‖ := by
  let L := lift p (lower (D := D) h)
  have hb : ‖L‖ ≤ 1 :=
    (lift_bound _).trans (norm_derivativeCLM_le _ _ _)
  exact (L.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

theorem value_project (h : n ≤ m) (f : p.Fourier (domain ε) m) (t : p.I) (x y : ℝ) :
    value (project h f) t x y = value f t x y := by
  rw [value,project,lift_synthesis]
  rfl

theorem valid_project (h : n ≤ m) {f : p.Fourier (domain ε) m} (hf : Valid f) :
    Valid (project h f) := by
  intro t x y hy
  rw [value_project h f t,value_project h f t]
  exact hf t x y hy

end Lower
section Compatibility

variable {B : Front} {G : Point → ℝ} {ν β : ℝ → ℝ} {Ψ : ℝ → Point → ℝ}
    {R : ℝ} {a : p.Flux (Jet (domain B.ε) n)} {f : p.Fourier (domain B.ε) m}
    {g : p.Fourier (domain B.ε) n}

theorem output_project (h : n ≤ m) (f : p.Fourier (domain ε) m) :
    output (project h f) = output f := by
  funext z
  obtain ⟨⟨t,x⟩,y⟩ := z
  rw [← value_re,← value_re]
  have he (j : ℕ) (u : p.Fourier (domain ε) j) :
      value u t x y = value u (p.clamp t) x y := by
    simp only [value,synthesis,wave,p.clamp_eq]
  rw [he n,he m f,value_project]

theorem equation_project (h : n ≤ m) (hf : Equation B G ν β Ψ f) :
    Equation B G ν β Ψ (project h f) := by
  unfold Equation force
  rw [output_project]
  exact hf

/-- Compatibility uses the lower-order contraction only. No assumption
about commuting two solution operators is needed. -/
theorem consistent (he : B.ε ≤ 1/10) (h : n ≤ m) (hl : p.L ≤ p.c)
    (hs : a.Small R) (ha : Represents B G ν β Ψ a R)
    (hf : Valid f) (hf' : ‖f‖ ≤ R) (hf'' : Equation B G ν β Ψ f)
    (hg : Valid g) (hg' : ‖g‖ ≤ R) (hg'' : Equation B G ν β Ψ g) :
    project h f = g ∧ output f = output g := by
  have hb := (project_bound h f).trans hf'
  have hu := ha.evolves he hl (valid_project h hf) hb (equation_project h hf'')
  have heq := (a.solve hs).unique ⟨hb,hu⟩ ⟨hg',ha.evolves he hl hg hg' hg''⟩
  exact ⟨heq,(output_project h f).symm.trans (congrArg output heq)⟩

end Compatibility
section Reindex

variable {D E : Set ℝ} [CompactSpace D] [CompactSpace E]

def reindex (h : D = E) (m : ℕ) : Jet D m ≃ₗᵢ[ℂ] Jet E m := by
  subst E
  exact LinearIsometryEquiv.refl ℂ _

theorem reindex_rep (h : D = E) (u : Jet D m) (i : Fin (m+1)) :
    Compactness.rep (coord E m i (reindex h m u)) = Compactness.rep (coord D m i u) := by
  subst E
  rfl

def transfer (h : D = E) (a : LinearPart p (Jet D m) α C) :
    LinearPart p (Jet E m) α C := by
  subst E
  exact a

theorem transfer_apply (h : D = E) (a : LinearPart p (Jet D m) α C)
    (z : ℝ × p.I) (u : Jet D m) :
    (transfer h a).M z (reindex h m u) = reindex h m (a.M z u) := by
  subst E
  rfl

theorem both_eq (B : Front) : both B = domain B.ε :=
  (LevelVelocity.both_eq B).trans (LevelVelocity.domain_eq B.ε).symm

def front (B : Front) (m : ℕ) : Jet (both B) m ≃ₗᵢ[ℂ] Jet (domain B.ε) m :=
  reindex (both_eq B) m

theorem front_eq (B : Front) (u : Jet (both B) m) (i : Fin (m+1))
    {y : ℝ} (hy : y ∈ both B) :
    coord (domain B.ε) m i (front B m u) ⟨y,both_eq B ▸ hy⟩ =
      coord (both B) m i u ⟨y,hy⟩ := by
  have h := congrFun (reindex_rep (both_eq B) u i) y
  rw [Compactness.rep_of_mem _ (show y ∈ domain B.ε from both_eq B ▸ hy),
    Compactness.rep_of_mem _ hy] at h
  exact h

end Reindex
section Symbol

open GevreyBump (ρ)
open KernelInfinity (coeff)
open KernelAssembly (finiteSymbol)
open GraphFront (axis signed)
open GraphIncrement (profile)

variable {d : ℝ}

/-- The same finite-cutoff symbol as in the expansion by multilinear
kernels. Its second term includes the full shear before cancellation. -/
theorem symbol_formula (B : Front) (m : ℕ) (he : B.ε ≤ 1/10)
    (hα : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (u : Jet (both B) m) (y : both B) :
    coord (both B) m 0 (SlowSymbol.symbol hα h₁ hd B m κ u) y =
      finiteSymbol ρ d α (coeff α) (signed B) (domain B.ε) κ y (profile (front B m u)) := by
  have hy : (y:ℝ) ∈ domain B.ε := both_eq B ▸ y.property
  have hy' : |(y:ℝ)| < 3/2 := by linarith [GraphIncrement.abs_vertical he hy]
  have hS := KernelIdentification.finite_shear hα h₁ (KernelProfile.Signed.front B he)
    TruncatedDrift.gevrey_window hd hy'
  rw [SlowSymbol.symbol_formula hα h₁ hd B m he,finiteSymbol]
  unfold profile front signed
  rw [hS,reindex_rep,Compactness.rep_of_mem _ y.property,neg_mul,neg_add_eq_sub]
  rw [← both_eq B]
  have hi := TruncatedFrequency.finite_transform hα h₁ (show 0 < d by linarith) κ
  simp only [coeff,hi,mul_assoc]



/-- The actual linear part on the vertical space used by the slow graph. -/
def Symbol (B : Front) (d : ℝ) (ν β : C(p.I,ℝ))
    (a : LinearPart p (Jet (domain B.ε) m) α C) : Prop :=
  ∀ k : ℝ, ∀ t : p.I, ∀ (u : Jet (domain B.ε) m) (y : domain B.ε),
    coord (domain B.ε) m 0 (a.M (k,t) u) y =
      (ν t : ℂ) * finiteSymbol ρ d α (coeff α) (signed B) (domain B.ε)
        (p.scale t * k) y (profile u) - (β t : ℂ) * (y:ℂ) * profile u y

theorem transfer_symbol (B : Front) (he : B.ε ≤ 1/10)
    (hα : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    {a : LinearPart p (Jet (both B) m) α C} {ν β : C(p.I,ℝ)}
    (ha : ∀ k : ℝ, ∀ t : p.I,
      a.M (k,t) = ν t • SlowSymbol.symbol hα h₁ hd B m (p.scale t * k) -
        β t • prodCLM (both B) m (axis B m)) :
    Symbol B d ν β (transfer (both_eq B) a) := by
  intro k t u y
  obtain ⟨v,rfl⟩ := (front B m).surjective u
  have hy : (y:ℝ) ∈ both B := (both_eq B).symm ▸ y.property
  let z : both B := ⟨y,hy⟩
  have hT : (transfer (both_eq B) a).M (k,t) (front B m v) =
      front B m (a.M (k,t) v) := transfer_apply _ _ _ _
  have hz (w : Jet (both B) m) : coord (domain B.ε) m 0 (front B m w) y =
      coord (both B) m 0 w z := front_eq B w 0 hy
  have hP : profile (front B m v) y = coord (both B) m 0 v z :=
    (Compactness.rep_of_mem _ y.property).trans (hz v)
  rw [hT,hz,ha]
  simp only [sub_apply,smul_apply,map_sub,
    ContinuousLinearMap.map_smul_of_tower,
    symbol_formula B m he hα h₁ hd,coord_zero_prod,mul_apply]
  rw [axis,GraphExistence.coord_restrictProfile,Fin.val_zero,iteratedDeriv_zero,hP]
  simp only [Complex.real_smul,mul_assoc]
  rfl

theorem linear_part (B : Front) (m : ℕ) (he : B.ε ≤ 1/10)
    (hα : 0 < α) (h₁ : α < 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d : ℝ, 8 ≤ d → ∀ H : ℝ, 0 ≤ H →
      ∀ ν β : C(p.I,ℝ), (∀ t, ‖ν t‖ ≤ H) → (∀ t, ‖β t‖ ≤ H) →
      ∃ a : LinearPart p (Jet (domain B.ε) m) α (H*c), Symbol B d ν β a := by
  obtain ⟨c,hc,hs⟩ := SlowSymbol.linear_part (p := p) hα h₁ B m
  refine ⟨c,hc,?_⟩
  intro d hd H hH ν β hν hβ
  obtain ⟨a,ha⟩ := hs d hd H hH ν β hν hβ
  exact ⟨_,transfer_symbol B he hα h₁ hd ha⟩

end Symbol

end Gsqg.SlowProjection
