module

public import Gsqg.SourceCutoffPrice
public import Gsqg.WaveSymmetry

@[expose] public section

/-!
# Conjugation and central reflection of the source multipliers

For both kernels the signed density is odd on the two faces. The
centered velocity coefficient is odd as well. The proof treats zero
frequency with the same centered kernels that define the operators.
-/

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront

namespace Gsqg.SourceLinearReflection
open SourceCutoff (J Op)
open GraphFront (signed profile profile_eq)
open GraphExistence (Window smear smear_apply coord_convolveJetCLM)
open VerticalJet (Jet coord prodCLM coord_zero_prod rep_mul)
open Weighted (Front both)
open Compactness (rep rep_of_mem)
open GraphNegative (jet)
open WaveKernel (value)
open WaveSymmetry (sigma sigma_apply jet_apply value_neg face)

set_option maxRecDepth 4000
set_option maxHeartbeats 500000

variable (F : Front)

theorem reflect (f : ℝ → ℂ) :
    (∫ z in both F, f z) = ∫ z in both F, f (-z) := by
  have hs : Neg.neg ⁻¹' both F = both F := by ext z; exact face F
  conv => lhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
    measurableEmbedding_neg.restrict_map,hs,measurableEmbedding_neg.integral_map]

def drift (H : ℝ → ℝ) (y : ℝ) :=
  ∫ z in both F, (H (y-z) : ℂ) * signed F z

def integralPart (K : ℝ → ℝ) (u : J F) (y : ℝ) :=
  ∫ z in both F, (K (y-z) : ℂ) * (signed F z * value F 1 u z)

def action (K H : ℝ → ℝ) (u : J F) (y : ℝ) :=
  integralPart F K u y - drift F H y * value F 1 u y

theorem drift_odd {H : ℝ → ℝ} (hH : ∀ y, H (-y) = H y) (y : ℝ) :
    drift F H (-y) = -drift F H y := by
  rw [drift,drift,reflect,← integral_neg]
  simp only [show ∀ z : ℝ, -y - -z = -(y-z) by intro z; ring,
    hH,signed,Weighted.p_odd,Complex.ofReal_neg,mul_neg]

theorem integral_reflect {K : ℝ → ℝ} (hK : ∀ y, K (-y) = K y) (u : J F) (y : ℝ) :
    integralPart F K u (-y) = integralPart F K (sigma F 1 u) y := by
  rw [integralPart,integralPart,reflect]
  simp only [show ∀ z : ℝ, -y - -z = -(y-z) by intro z; ring,hK,
    signed,Weighted.p_odd,Complex.ofReal_neg,sigma_apply,neg_mul,mul_neg]

theorem action_star (K H : ℝ → ℝ) (u : J F) (y : ℝ) :
    conj (action F K H u y) = action F K H (jet (both F) 1 u) y := by
  simp only [action,integralPart,drift,jet_apply,map_sub,map_mul,← integral_conj,
    signed,Complex.conj_ofReal]

theorem action_reflect {K H : ℝ → ℝ} (hK : ∀ y, K (-y) = K y)
    (hH : ∀ y, H (-y) = H y) (u : J F) (y : ℝ) :
    action F K H u (-y) = action F K H (sigma F 1 u) y := by
  rw [action,action,integral_reflect F hK,drift_odd F hH,sigma_apply,neg_mul,mul_neg]

theorem laws {L : ℝ → Op F} {κ : ℝ} {K H : ℝ → ℝ}
    (hK : ∀ y, K (-y) = K y) (hH : ∀ y, H (-y) = H y)
    (hneg : L (-κ) = L κ)
    (hL : ∀ u, ∀ y ∈ both F, value F 1 (L κ u) y = action F K H u y)
    (u : J F) :
    jet (both F) 1 (L (-κ) u) = L κ (jet (both F) 1 u) ∧
    sigma F 1 (L (-κ) u) = -L κ (sigma F 1 u) := by
  rw [hneg]
  constructor
  · apply WaveSymmetry.ext
    intro y hy
    rw [jet_apply,hL _ _ hy,hL _ _ hy,action_star]
  apply WaveSymmetry.ext
  intro y hy
  rw [sigma_apply,value_neg,hL _ _ ((face F).mpr hy),hL _ _ hy,action_reflect F hK hH]

theorem drift_value (D : J F) (W : C(Window,ℂ)) (H : ℝ → ℝ)
    (hD : ∀ y : both F, coord (both F) 1 0 D y =
      smear W (coord (both F) 1 0 (profile F 1)) y)
    (hw : ∀ v ∈ Window, GraphExistence.extend W v = (H v : ℂ)) (y : both F) :
    coord (both F) 1 0 D y = drift F H y := by
  rw [hD,smear_apply,profile_eq,drift]
  apply setIntegral_congr_fun (GraphFront.both_compact F).measurableSet
  intro z hz
  exact congrArg (· * signed F z) (hw _ (SlowSymbol.diff_mem F y z hz))

theorem formula (D : J F) (W : C(Window,ℂ)) (K H : ℝ → ℝ)
    (hD : ∀ y : both F, coord (both F) 1 0 D y = drift F H y)
    (hw : ∀ v ∈ Window, GraphExistence.extend W v = (K v : ℂ))
    (u : J F) (y : ℝ) (hy : y ∈ both F) :
    value F 1 ((SlowSymbol.convolution F 1 W - prodCLM (both F) 1 D) u) y =
      action F K H u y := by
  let y' : both F := ⟨y,hy⟩
  rw [value,rep_of_mem _ hy]
  simp only [SlowSymbol.convolution,sub_apply,map_sub,
    coord_convolveJetCLM,coord_zero_prod,rep_mul,profile_eq,Pi.mul_apply,
    mul_apply,hD,action,integralPart,value,rep_of_mem _ hy]
  refine congrArg (fun w : ℂ => w - drift F H y * coord (both F) 1 0 u y') ?_
  apply setIntegral_congr_fun (GraphFront.both_compact F).measurableSet
  intro z hz
  exact congrArg (· * (signed F z * value F 1 u z)) (hw _ (SlowSymbol.diff_mem F y' z hz))

variable {α d : ℝ}

theorem cutoff_even (α d κ y : ℝ) :
    TruncatedFrequency.finite α d κ (-y) = TruncatedFrequency.finite α d κ y := by
  simp only [TruncatedFrequency.finite,CauchyKernel.cutoff,CauchyKernel.potential,neg_div,
    GevreyBump.even,neg_sq]

theorem uncut_even (α κ y : ℝ) :
    FrozenKernel.G α κ (-y) = FrozenKernel.G α κ y := by
  rw [← FrozenKernel.G_abs α κ (-y), abs_neg, FrozenKernel.G_abs]

theorem cutoff_flip (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ) :
    SlowSymbol.kernel ha h1 hd (-κ) = SlowSymbol.kernel ha h1 hd κ := by
  ext y : 1
  change (TruncatedFrequency.finite α d (-κ) y : ℂ) = (TruncatedFrequency.finite α d κ y : ℂ)
  simp only [TruncatedFrequency.finite,neg_mul,Real.cos_neg]

theorem centered_value (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (v : ℝ) (hv : v ∈ Window) :
    GraphExistence.extend (SlowSymbol.centered ha h1 hd) v =
      ((TruncatedFrequency.finite α d 0 v - TruncatedFrequency.gamma α d 0 : ℝ) : ℂ) := by
  rw [GraphExistence.extend,projIcc_of_mem _ hv,Complex.ofReal_sub]
  rfl

theorem uncut_value (ha : 0 < α) (h1 : α < 1) {κ : ℝ} (hk : 0 ≤ κ)
    (v : ℝ) (hv : v ∈ Window) :
    GraphExistence.extend ((GraphFront.kernel ha h1 κ).restrict Window) v =
      (FrozenKernel.G α κ v : ℂ) := by
  rw [GraphExistence.extend,projIcc_of_mem _ hv]
  exact GraphFront.kernel_apply ha h1 hk v

/-- Both symmetries for the finite, centered cutoff on both faces.
No nonzero assumption is required on the frequency. -/
theorem finite (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (F : Front) (κ : ℝ) (u : J F) :
    jet (both F) 1 (SlowSymbol.symbol ha h1 hd F 1 (-κ) u) =
      SlowSymbol.symbol ha h1 hd F 1 κ (jet (both F) 1 u) ∧
    sigma F 1 (SlowSymbol.symbol ha h1 hd F 1 (-κ) u) =
      -SlowSymbol.symbol ha h1 hd F 1 κ (sigma F 1 u) := by
  let H := fun v => TruncatedFrequency.finite α d 0 v - TruncatedFrequency.gamma α d 0
  refine laws F (L := SlowSymbol.symbol ha h1 hd F 1) (κ := κ) (H := H)
    (cutoff_even α d κ) (fun y => by simp only [H,cutoff_even]) ?_ ?_ u
  · simp only [SlowSymbol.symbol,ContinuousMap.coe_mk,cutoff_flip]
  exact formula F (SlowSymbol.drift ha h1 hd F 1) (SlowSymbol.kernel ha h1 hd κ)
    _ H (drift_value F _ (SlowSymbol.centered ha h1 hd) H (fun _ => rfl)
      (centered_value ha h1 hd)) (SlowSymbol.extend_kernel ha h1 hd κ)

/-- The full symbol has the same signs as the finite cutoff, including
the renormalized vertical kernel at zero. -/
theorem full (ha : 0 < α) (h1 : α < 1) (F : Front) (κ : ℝ) (u : J F) :
    jet (both F) 1 (SourceCutoff.full ha h1 F (-κ) u) =
      SourceCutoff.full ha h1 F κ (jet (both F) 1 u) ∧
    sigma F 1 (SourceCutoff.full ha h1 F (-κ) u) =
      -SourceCutoff.full ha h1 F κ (sigma F 1 u) := by
  refine laws F (L := SourceCutoff.full ha h1 F) (κ := κ)
    (uncut_even α |κ|) (uncut_even α 0) ?_ ?_ u
  · simp only [SourceCutoff.full,abs_neg]
  exact formula F (GraphFront.base F 1 ha h1)
    ((GraphFront.kernel ha h1 |κ|).restrict Window) _ _
    (drift_value F _ ((GraphFront.kernel ha h1 0).restrict Window) _
      (fun _ => rfl) (uncut_value ha h1 le_rfl)) (uncut_value ha h1 (abs_nonneg _))

section Errors

open GraphFront (axis)
open GraphDuhamel (constant constant_value)

theorem constant_laws (z : ℂ) :
    jet (both F) 1 (constant F z) = constant F (conj z) ∧
    sigma F 1 (constant F z) = -constant F z := by
  constructor
  · apply WaveSymmetry.ext
    intro y hy
    rw [jet_apply,value,value,rep_of_mem _ hy,rep_of_mem _ hy,constant_value,constant_value]
  apply WaveSymmetry.ext
  intro y hy
  rw [sigma_apply,value_neg,value,rep_of_mem _ ((face F).mpr hy),
    rep_of_mem _ hy,constant_value,constant_value]

theorem product_laws (u v : J F) :
    jet (both F) 1 (prodCLM (both F) 1 u v) =
      prodCLM (both F) 1 (jet (both F) 1 u) (jet (both F) 1 v) ∧
    sigma F 1 (prodCLM (both F) 1 u v) =
      -prodCLM (both F) 1 (sigma F 1 u) (sigma F 1 v) := by
  refine ⟨GraphNegative.jet_prod F 1 u v,?_⟩
  have he (a b : J F) (y : ℝ) :
      value F 1 (prodCLM (both F) 1 a b) y = value F 1 a y * value F 1 b y := by
    rw [value,coord_zero_prod,rep_mul,Pi.mul_apply]
    rfl
  apply WaveSymmetry.ext
  intro y _
  rw [sigma_apply,value_neg,he,he,sigma_apply,sigma_apply,neg_mul_neg]

theorem axis_laws :
    jet (both F) 1 (axis F 1) = axis F 1 ∧ sigma F 1 (axis F 1) = axis F 1 := by
  have he (y : ℝ) (hy : y ∈ both F) : value F 1 (axis F 1) y = (y:ℂ) := by
    rw [value,rep_of_mem _ hy,axis,GraphExistence.coord_restrictProfile]
    simp
  constructor
  · apply WaveSymmetry.ext
    intro y hy
    rw [jet_apply,he _ hy,Complex.conj_ofReal]
  apply WaveSymmetry.ext
  intro y hy
  rw [sigma_apply,he _ ((face F).mpr hy),he _ hy,Complex.ofReal_neg,neg_neg]

theorem discrepancy (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (κ : ℝ) (u : J F) :
    jet (both F) 1 (SourceCutoff.discrepancy ha h1 hd F (-κ) u) =
      SourceCutoff.discrepancy ha h1 hd F κ (jet (both F) 1 u) ∧
    sigma F 1 (SourceCutoff.discrepancy ha h1 hd F (-κ) u) =
      -SourceCutoff.discrepancy ha h1 hd F κ (sigma F 1 u) := by
  obtain ⟨h₁,h₂⟩ := finite ha h1 hd F κ u
  obtain ⟨h₃,h₄⟩ := full ha h1 F κ u
  simp only [SourceCutoff.discrepancy,sub_apply,map_sub,h₁,h₂,h₃,h₄]
  constructor
  · trivial
  abel

theorem first (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (κ B Bhat : ℝ) (u : J F) :
    jet (both F) 1 (SourceCutoff.first ha h1 hd F (-κ) B Bhat u) =
      SourceCutoff.first ha h1 hd F κ B Bhat (jet (both F) 1 u) ∧
    sigma F 1 (SourceCutoff.first ha h1 hd F (-κ) B Bhat u) =
      -SourceCutoff.first ha h1 hd F κ B Bhat (sigma F 1 u) := by
  obtain ⟨h₁,h₂⟩ := discrepancy ha h1 hd F κ u
  obtain ⟨hm,hn⟩ := product_laws F (axis F 1) u
  obtain ⟨hr,hs⟩ := axis_laws F
  simp only [SourceCutoff.first,map_add,GraphNegative.jet_smul,map_smul,Complex.conj_ofReal,
    h₁,h₂,hm,hn,hr,hs,smul_neg]
  constructor
  · trivial
  abel

theorem mean (u : J F) :
    conj (SourceCutoff.mean F u) = SourceCutoff.mean F (jet (both F) 1 u) ∧
    SourceCutoff.mean F u = SourceCutoff.mean F (sigma F 1 u) := by
  have he (v : J F) : SourceCutoff.mean F v =
      ∫ z in both F, signed F z * value F 1 v z := rfl
  constructor
  · simp only [he,← integral_conj,map_mul,signed,Complex.conj_ofReal,jet_apply]
  rw [he,he,reflect]
  simp only [signed,Weighted.p_odd,Complex.ofReal_neg,sigma_apply,mul_neg,neg_mul]

theorem rank (α d : ℝ) (F : Front) (κ : ℝ) (u : J F) :
    conj (SourceCutoff.rank F (-κ) u (α := α) (d := d)) =
      SourceCutoff.rank F κ (jet (both F) 1 u) (α := α) (d := d) ∧
    SourceCutoff.rank F (-κ) u (α := α) (d := d) =
      SourceCutoff.rank F κ (sigma F 1 u) (α := α) (d := d) := by
  have he : SourceCutoff.singular α d (-κ) = SourceCutoff.singular α d κ := by
    simp only [SourceCutoff.singular,TruncatedFrequency.gamma,TruncatedFrequency.finite,
      neg_mul,Real.cos_neg,abs_neg]
  rw [SourceCutoff.rank,SourceCutoff.rank,SourceCutoff.rank,he,map_mul,Complex.conj_ofReal]
  exact ⟨congrArg _ (mean F u).1,congrArg _ (mean F u).2⟩

theorem remainder (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (F : Front) (κ : ℝ) (u : J F) :
    jet (both F) 1 (SourceCutoff.remainder ha h1 hd F (-κ) u) =
      SourceCutoff.remainder ha h1 hd F κ (jet (both F) 1 u) ∧
    sigma F 1 (SourceCutoff.remainder ha h1 hd F (-κ) u) =
      -SourceCutoff.remainder ha h1 hd F κ (sigma F 1 u) := by
  have he (k : ℝ) (v : J F) : SourceCutoff.remainder ha h1 hd F k v =
      SourceCutoff.discrepancy ha h1 hd F k v -
        constant F (SourceCutoff.rank F k v (α := α) (d := d)) := by
    rw [SourceCutoff.split,add_sub_cancel_right]
  obtain ⟨h₁,h₂⟩ := discrepancy ha h1 hd F κ u
  obtain ⟨hr,hs⟩ := rank α d F κ u
  obtain ⟨hc,hv⟩ := constant_laws F (SourceCutoff.rank F (-κ) u (α := α) (d := d))
  constructor
  · rw [he,he,map_sub,h₁,hc,hr]
  rw [he,he,map_sub,h₂,hv,hs]
  abel

end Errors

section Inputs
open StripWave (pair)
open WaveVarying (modes)
open SourceCutoffPrice (regular scalar fundamental)
open LateSpace (Space Params raw)

theorem pair_criterion (a : ℝ → ℂ) (y : ℝ)
    (h : ∀ x : ℝ, pair a (-x) (-y) = -pair a x y) :
    a (-y) = -conj (a y) := by
  have h₀ : a (-y) + conj (a (-y)) = -(a y + conj (a y)) := by
    simpa only [pair,neg_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using h 0
  let x := Real.pi/2
  have hp : Complex.exp (Complex.I * (x : ℂ)) = Complex.I := by
    rw [mul_comm,show (x:ℂ) = Real.pi/2 by simp [x],Complex.exp_pi_div_two_mul_I]
  have hn : Complex.exp (-Complex.I * (x : ℂ)) = -Complex.I := by
    rw [show -Complex.I * (x : ℂ) = (-Real.pi:ℂ)/2 * Complex.I by simp [x]; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  have h₁ : -a (-y) + conj (a (-y)) = -a y + conj (a y) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    have hh := h x
    rw [pair,pair,Complex.ofReal_neg,neg_mul_neg,show Complex.I * -(x:ℂ) = -Complex.I * x by ring] at hh
    rw [hp,hn] at hh
    linear_combination hh
  linear_combination (h₀ - h₁) / 2

theorem harmonic {z : ℝ → J F} {s : ℝ}
    (h : ∀ x, ∀ y ∈ both F, WaveVarying.ell z s (-x) (-y) = -WaveVarying.ell z s x y)
    (k : ℝ) :
    jet (both F) 1 (modes z s (-k)) = modes z s k ∧
      sigma F 1 (modes z s (-k)) = modes z s k := by
  have hs : sigma F 1 (z s) = jet (both F) 1 (z s) := by
    apply WaveSymmetry.ext
    intro y hy
    rw [sigma_apply,jet_apply]
    exact neg_eq_iff_eq_neg.mpr
      (pair_criterion (GraphEnergy.toFun F 1 (z s)) y (fun x => h x y hy))
  have ht : sigma F 1 (jet (both F) 1 (z s)) = z s := by
    rw [← hs]
    apply WaveSymmetry.ext
    intro y _
    rw [sigma_apply,sigma_apply,neg_neg,neg_neg]
  by_cases hk : |k| = 1
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hk with rfl | rfl
    · norm_num [modes,GraphNegative.jet_involutive (both F) 1 (z s),ht]
    norm_num [modes,hs]
  rw [SourceCutoff.modes_off _ _ _ hk,
    SourceCutoff.modes_off _ _ _ (by rwa [abs_neg]),map_zero,map_zero]
  exact ⟨rfl,rfl⟩

variable {p : Params} {lam : ℝ → ℝ}

theorem regular_laws (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :
    jet (both F) 1 (regular ha h1 hd lam x (-k) s) = regular ha h1 hd lam x k s ∧
    sigma F 1 (regular ha h1 hd lam x (-k) s) = -regular ha h1 hd lam x k s := by
  simpa only [regular,mul_neg,LateSpace.raw_real,LateSpace.raw_odd] using
    remainder ha h1 hd F (lam s*k) (raw x (-k) s)

theorem scalar_laws (α d : ℝ) (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :
    conj (scalar α d lam x (-k) s) = scalar α d lam x k s ∧
    scalar α d lam x (-k) s = scalar α d lam x k s := by
  simpa only [scalar,mul_neg,LateSpace.raw_real,LateSpace.raw_odd] using
    rank α d F (lam s*k) (raw x (-k) s)

theorem fundamental_laws {a C Q L T f : ℝ} {x v : J F} {X : ℝ → Weighted.Pair F}
    {ha : 0 < α} {h1 : α < 1} (hd : 8 ≤ d) {B : ℝ → ℝ}
    (Bhat : ℝ → ℝ) {z : ℝ → J F}
    (h : WaveVarying.Graph F ha h1 C Q L T a f lam B x v X z)
    (k : ℝ) {s : ℝ} (hs : s ∈ Icc a 0) :
    jet (both F) 1 (fundamental ha h1 hd lam B Bhat z (-k) s) =
      fundamental ha h1 hd lam B Bhat z k s ∧
    sigma F 1 (fundamental ha h1 hd lam B Bhat z (-k) s) =
      -fundamental ha h1 hd lam B Bhat z k s := by
  obtain ⟨hr,ho⟩ := harmonic F (z := z) (s := s)
    (fun u y hy => (h.symmetry s hs u y hy).2) k
  simpa only [fundamental,mul_neg,hr,ho] using
    first ha h1 hd F (lam s*k) (B s) (Bhat s) (modes z s (-k))

end Inputs

end Gsqg.SourceLinearReflection
