module

public import Gsqg.Coercivity
public import Gsqg.WeightedBlock
public import Gsqg.FrozenAnalytic
public import Gsqg.Band
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The simple dispersion branch in §2.7

Use the pencil D + r K⁻¹ with r = τ². This avoids differentiating a
noncommutative operator square root. The extra rank-one term in the pencil
fixes the eigenvector coefficient along the profile. An analytic scalar
implicit equation then gives a signed continuation, even at threshold.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter Set InnerProductSpace Gsqg.Coercivity

namespace Gsqg.Dispersion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A simple real root of an analytic equation with Banach parameters.
The conclusion identifies any nearby continuous selection, including a
one-sided one at the end of the unstable band. -/
theorem implicit_branch {F : X × ℝ → ℝ} {a : X} {t c : ℝ}
    (hF : AnalyticAt ℝ F (a, t)) (hd : HasDerivAt (fun r => F (a,r)) c t)
    (hc : c ≠ 0) :
    ∃ g : X → ℝ, AnalyticAt ℝ g a ∧ g a = t ∧
      ∀ᶠ p in 𝓝 (a,t), F p = F (a,t) → g p.1 = p.2 := by
  let L := fderiv ℝ F (a,t)
  have hL : L (0,1) = c :=
    (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).unique hd
  have hdecomp (x : X) (r : ℝ) : L (x,r) = L (x,0) + r*c := by
    rw [show (x,r) = (x,0) + r • ((0,1) : X × ℝ) by simp, map_add, map_smul, hL, smul_eq_mul]
  let P := (ContinuousLinearMap.fst ℝ X ℝ).prod L
  have hinj : Function.Injective P := by
    rintro ⟨x,r⟩ ⟨y,s⟩ h
    change (x,L (x,r)) = (y,L (y,s)) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    rw [hdecomp x r, hdecomp x s] at h
    rw [mul_right_cancel₀ hc (add_left_cancel h)]
  have hsurj : Function.Surjective P := by
    rintro ⟨x,r⟩
    refine ⟨(x,(r-L (x,0))/c), Prod.ext rfl ?_⟩
    change L (x,_) = r
    rw [hdecomp, div_mul_cancel₀ _ hc, add_sub_cancel]
  let e : (X × ℝ) ≃L[ℝ] (X × ℝ) := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  let f : X × ℝ → X × ℝ := fun p => (p.1,F p)
  have hf : HasStrictFDerivAt f (e : (X × ℝ) →L[ℝ] (X × ℝ)) (a,t) :=
    (ContinuousLinearMap.fst ℝ X ℝ).hasStrictFDerivAt.prodMk hF.hasStrictFDerivAt
  let W := hf.toOpenPartialHomeomorph f
  have hw : AnalyticAt ℝ W.symm (f (a,t)) :=
    W.analyticAt_symm' (i := e) hf.mem_toOpenPartialHomeomorph_source
      (analyticAt_fst.prod hF) hf.hasFDerivAt.fderiv
  refine ⟨fun x => (W.symm (x,F (a,t))).2, ?_, ?_, ?_⟩
  · exact analyticAt_snd.comp (hw.comp (f := fun y : X => (y,F (a,t)))
      (analyticAt_id.prod analyticAt_const))
  · exact congrArg Prod.snd hf.localInverse_apply_image
  · filter_upwards [hf.eventually_left_inverse] with p hp he
    rw [← he]
    exact congrArg Prod.snd hp

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K D : E →L[ℂ] E} {u : E} {g r : ℝ}

/-- The symmetric pencil before fixing the coefficient of the null vector. -/
def pencil (K D : E →L[ℂ] E) (r : ℝ) := D + r • Ring.inverse K

/-- Adding the rank-one projection makes the pencil invertible at its root. -/
def corrected (K D : E →L[ℂ] E) (u : E) (r : ℝ) := pencil K D r + rankOne ℂ u u

theorem pencil_apply (x : E) :
    pencil K D r x = D x + (r : ℂ) • Ring.inverse K x := by
  change D x + r • Ring.inverse K x = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem form_pencil (x : E) : form (pencil K D r) x = form D x + r * form (Ring.inverse K) x := by
  rw [form, pencil_apply, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem inv_right (hi : IsUnit K) (x : E) : K (Ring.inverse K x) = x :=
  congrArg (fun A : E →L[ℂ] E => A x) (Ring.mul_inverse_cancel K hi)

theorem inv_left (hi : IsUnit K) (x : E) : Ring.inverse K (K x) = x :=
  congrArg (fun A : E →L[ℂ] E => A x) (Ring.inverse_mul_cancel K hi)

variable [CompleteSpace E]

theorem inv_pos (hK : 0 ≤ K) (hi : IsUnit K) {x : E} (hx : x ≠ 0) :
    0 < form (Ring.inverse K) x :=
  pos_of_mul_pos_right ((pow_pos (norm_pos_iff.mpr hx) 2).trans_le
    (inverse_form hK (inv_right hi) x)) (norm_nonneg _)

theorem pencil_symm (hK : 0 ≤ K) (hs : D.toLinearMap.IsSymmetric) :
    (pencil K D r).toLinearMap.IsSymmetric := by
  have hi := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.of_nonneg hK).ringInverse
  rw [pencil, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact hs.add (hi.smul (Complex.conj_ofReal _))

theorem pencil_gap (hK : 0 ≤ K) (hi : IsUnit K) (hd : Gap D (innerSL ℂ u) g) (hr : 0 ≤ r) :
    Gap (pencil K D r) (innerSL ℂ u) g := by
  intro x hx
  by_cases h : x = 0
  · simp [h, form]
  rw [form_pencil]
  exact (hd x hx).trans (le_add_of_nonneg_right (mul_nonneg hr (inv_pos hK hi h).le))

/-- A normalized null vector gives an explicit solution of the corrected
equation. Invertibility follows from the gap, including surjectivity. -/
theorem corrected_unit (hK : 0 ≤ K) (hi : IsUnit K) (hs : D.toLinearMap.IsSymmetric)
    (hd : Gap D (innerSL ℂ u) g) (hg : 0 < g) (hr : 0 ≤ r)
    {v : E} (hn : ⟪u, v⟫_ℂ = 1) (hv : pencil K D r v = 0) :
    IsUnit (corrected K D u r) ∧ Ring.inverse (corrected K D u r) u = v := by
  let T := corrected K D u r
  have happ (w : E) : T w = pencil K D r w + ⟪u,w⟫_ℂ • u := rfl
  have htv : T v = u := by simp [happ, hv, hn]
  have ht : T.toLinearMap.IsSymmetric :=
    (pencil_symm hK hs).add (isSymmetric_rankOne_self u)
  have htg : Gap T (innerSL ℂ u) g := by
    intro w hw
    have h := pencil_gap hK hi hd hr w hw
    change ⟪u,w⟫_ℂ = 0 at hw
    simpa [form, happ, hw] using h
  have htunit : IsUnit T := by
    rw [← spectrum.zero_notMem_iff ℂ]
    intro hz
    obtain ⟨w, hw, htw⟩ := htg.eigen ht hg (by simpa using hz)
    change ⟪u,w⟫_ℂ = 1 at hw
    rw [← htv, ht.apply_clm, htw] at hw
    simp at hw
  exact ⟨htunit, (congrArg (fun x => Ring.inverse T x) htv.symm).trans (inv_left htunit v)⟩

/-- Spectral data at and below threshold, expressed without a choice of
square root, inverse square root or moving eigenbasis. -/
structure Root (K D : E →L[ℂ] E) (u : E) (r : ℝ) : Prop where
  pos : 0 ≤ K
  unit : IsUnit K
  symm : D.toLinearMap.IsSymmetric
  gap : ∃ g, 0 < g ∧ Gap D (innerSL ℂ u) g
  nonneg : 0 ≤ r
  null : ∃ v : E, ⟪u,v⟫_ℂ = 1 ∧ pencil K D r v = 0

/-- Include the critical nullspace by allowing r = 0 in the congruence
argument of Lemma 2.5. -/
theorem root_of_spectrum {b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    (hl : ∀ x, b * ‖x‖ ^ 2 ≤ form K x)
    (hs : D.toLinearMap.IsSymmetric) (hd : Gap D (innerSL ℂ u) g) (hg : 0 < g)
    (hr : 0 ≤ r) (ht : ((-r : ℝ) : ℂ) ∈ spectrum ℂ (CFC.sqrt K ∘L D ∘L CFC.sqrt K)) :
    Root K D u r := by
  let R := CFC.sqrt K
  let H := R ∘L D ∘L R
  obtain ⟨hR, hsq, _, hrl, hH, _⟩ := sqrt_data hK hl hs
  have hgap : Gap H (innerSL ℂ u ∘L R) (g * b) := hd.congruence hg.le hR hrl
  obtain ⟨w, hn, hw⟩ := hgap.eigen hH ((neg_nonpos.mpr hr).trans_lt (mul_pos hg hb)) ht
  have hi := unit_of_lower hb hl
  refine ⟨hK, hi, hs, ⟨g,hg,hd⟩, hr, R w, hn, ?_⟩
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1
  rw [pencil_apply, map_add, map_smul, map_zero, inv_right hi, hsq]
  change R (H w) + (r : ℂ) • R w = 0
  rw [hw, map_smul, Complex.ofReal_neg, neg_smul, neg_add_cancel]

theorem Root.invert (h : Root K D u r) :
    IsUnit (Dispersion.corrected K D u r) ∧
    ⟪u, Ring.inverse (Dispersion.corrected K D u r) u⟫_ℂ = 1 ∧
    pencil K D r (Ring.inverse (Dispersion.corrected K D u r) u) = 0 := by
  obtain ⟨_, hg, hd⟩ := h.gap
  obtain ⟨v, hn, hv⟩ := h.null
  obtain ⟨hi, heq⟩ := corrected_unit h.pos h.unit h.symm hd hg h.nonneg hn hv
  rw [heq]
  exact ⟨hi,hn,hv⟩

/-- The singular pencil is nonnegative. Subtracting the null vector
removes the coefficient along the profile without changing the form. -/
theorem Root.lower (h : Root K D u r) (x : E) : 0 ≤ form (pencil K D r) x := by
  obtain ⟨_, hg, hd⟩ := h.gap
  obtain ⟨v, hn, hv⟩ := h.null
  have hperp : innerSL ℂ u (x - ⟪u,x⟫_ℂ • v) = 0 := by
    simp [inner_sub_right, inner_smul_right, hn]
  have ha := (mul_nonneg hg.le (sq_nonneg _)).trans (pencil_gap h.pos h.unit hd h.nonneg _ hperp)
  have hb : ⟪v, pencil K D r x⟫_ℂ = 0 := by
    rw [← (pencil_symm h.pos h.symm).apply_clm, hv, inner_zero_left]
  simpa [form, hv, inner_sub_left, inner_smul_left, hb] using ha

omit [CompleteSpace E] in
theorem variation (A B : E →L[ℂ] E) (x : E) :
    form A x - form B x ≤ ‖A-B‖ * ‖x‖^2 := by
  calc
    _ = (⟪x,(A-B) x⟫_ℂ).re := by
      change _ = (⟪x,A x - B x⟫_ℂ).re
      rw [inner_sub_right]
      rfl
    _ ≤ ‖x‖ * ‖(A-B) x‖ := re_inner_le_norm (𝕜 := ℂ) x ((A-B) x)
    _ ≤ ‖x‖ * (‖A-B‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((A-B).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem remove_form {x : E} {δ C : ℝ} (hK : 0 ≤ K) (hi : IsUnit K)
    (hx : ⟪u,x⟫_ℂ = 1) (hC : 0 ≤ C) (h : δ * form (Ring.inverse K) x ≤ C * ‖x‖^2) :
    δ ≤ ‖K‖ * C := by
  have hx0 : x ≠ 0 := by intro he; simp [he] at hx
  by_cases hδ : δ ≤ 0
  · exact hδ.trans (mul_nonneg (norm_nonneg _) hC)
  apply (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx0) 2)).mp
  calc
    _ ≤ δ * (‖K‖ * form (Ring.inverse K) x) :=
      mul_le_mul_of_nonneg_left (inverse_form hK (inv_right hi) x) (le_of_not_ge hδ)
    _ = ‖K‖ * (δ * form (Ring.inverse K) x) := mul_left_comm ..
    _ ≤ ‖K‖ * (C * ‖x‖^2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := (mul_assoc ..).symm

/-- Perturbing only the operators in the pencil evaluated at s bounds
the displacement of the root. No continuity of eigenvectors is needed. -/
theorem Root.deviation {K' D' : E →L[ℂ] E} {s : ℝ}
    (h : Root K D u r) (h' : Root K' D' u s) :
    |r - s| ≤ ‖K‖ * ‖pencil K D s - pencil K' D' s‖ := by
  obtain ⟨v, hn, hv⟩ := h.null
  obtain ⟨w, hn', hw⟩ := h'.null
  have hv0 : form (pencil K D r) v = 0 := by simp [form, hv]
  have hw0 : form (pencil K' D' s) w = 0 := by simp [form, hw]
  have hv' := h'.lower v
  have hw' := h.lower w
  have hvb := variation (pencil K' D' s) (pencil K D s) v
  have hwb := variation (pencil K D s) (pencil K' D' s) w
  rw [norm_sub_rev] at hvb
  rw [form_pencil] at hv0 hw'
  rw [form_pencil (K := K)] at hvb hwb
  apply abs_sub_le_iff.mpr
  constructor
  · apply remove_form h.pos h.unit hn (norm_nonneg _)
    linarith
  · apply remove_form h.pos h.unit hn' (norm_nonneg _)
    linarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
/-- Continuity at every point with a nonnegative simple root, relative
to any parameter set on which the spectral data are known. -/
theorem Root.tendsto {k d : X → E →L[ℂ] E} {a : X} {q : X → ℝ} {l : Filter X}
    (h : Root (k a) (d a) u r) (hk : Tendsto k l (𝓝 (k a))) (hd : Tendsto d l (𝓝 (d a)))
    (hq : ∀ᶠ x in l, Root (k x) (d x) u (q x)) :
    Tendsto q l (𝓝 r) := by
  have hi := (analyticOnNhd_inverse (𝕜 := ℝ) _ h.unit).continuousAt.tendsto.comp hk
  have ht : Tendsto (fun x => pencil (k x) (d x) r - pencil (k a) (d a) r) l (𝓝 0) := by
    simpa only [pencil, Function.comp_apply, sub_self] using
      (hd.add (hi.const_smul r)).sub_const (pencil (k a) (d a) r)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [hq] with x hx
    simpa only [Real.norm_eq_abs] using hx.deviation h
  · simpa using hk.norm.mul ht.norm

/-- The Schur vector and its scalar coefficient are real analytic at
every point where the corrected pencil and K are units. -/
def vector (K D : E →L[ℂ] E) (u : E) (r : ℝ) := Ring.inverse (corrected K D u r) u

def coeff (u v : E) : ℝ := (⟪u,v⟫_ℂ).re

omit [CompleteSpace E] [CompleteSpace X] in
theorem analytic_coeff {a : X} {v : X → E} (u : E) (hv : AnalyticAt ℝ v a) :
    AnalyticAt ℝ (fun x => coeff u (v x)) a :=
  (Complex.reCLM.analyticAt _).comp ((((innerSL ℂ u).restrictScalars ℝ).analyticAt _).comp hv)

omit [CompleteSpace X] in
theorem analytic_corrected {k d : X → E →L[ℂ] E} {q : X → ℝ} {a : X}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a) (hq : AnalyticAt ℝ q a) (hi : IsUnit (k a))
    (u : E) :
    AnalyticAt ℝ (fun x => corrected (k x) (d x) u (q x)) a :=
  (hd.add (hq.smul ((analyticOnNhd_inverse (𝕜 := ℝ) _ hi).comp hk))).add analyticAt_const

omit [CompleteSpace X] in
theorem analytic_vector {k d : X → E →L[ℂ] E} {q : X → ℝ} {a : X}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a) (hq : AnalyticAt ℝ q a)
    (hi : IsUnit (k a)) (ht : IsUnit (corrected (k a) (d a) u (q a))) :
    AnalyticAt ℝ (fun x => vector (k x) (d x) u (q x)) a := by
  exact (((ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ).analyticAt _).comp
    ((analyticOnNhd_inverse (𝕜 := ℝ) _ ht).comp
      (f := fun x => corrected (k x) (d x) u (q x)) (analytic_corrected hk hd hq hi u))

/-- The derivative of the scalar equation in r is strictly negative.
The finite difference identity avoids interchanging differentiation and
spectral projections. -/
theorem Root.simple (h : Root K D u r) :
    ∃ c : ℝ, c < 0 ∧ HasDerivAt (fun s => coeff u (vector K D u s)) c r := by
  let v := vector K D u r
  let f := fun s => coeff v (Ring.inverse K (vector K D u s))
  have hn : ⟪u,v⟫_ℂ = 1 := h.invert.2.1
  have hv : v ≠ 0 := by intro he; simp [he] at hn
  have ht := h.invert.1
  have hv' : corrected K D u r v = u := inv_right ht u
  have hs : (corrected K D u r).toLinearMap.IsSymmetric :=
    (pencil_symm h.pos h.symm).add (isSymmetric_rankOne_self u)
  have ha : AnalyticAt ℝ (vector K D u) r :=
    analytic_vector analyticAt_const analyticAt_const analyticAt_id h.unit ht
  have hf : AnalyticAt ℝ f r :=
    analytic_coeff v ((((Ring.inverse K).restrictScalars ℝ).analyticAt _).comp ha)
  have hta : AnalyticAt ℝ (corrected K D u) r :=
    analytic_corrected analyticAt_const analyticAt_const analyticAt_id h.unit u
  refine ⟨-f r, neg_neg_of_pos (inv_pos h.pos h.unit hv), ?_⟩
  have he : (fun s => coeff u (vector K D u s)) =ᶠ[𝓝 r] fun s => 1 - (s-r)*f s := by
    filter_upwards [hta.continuousAt.eventually (Units.isOpen.mem_nhds ht)] with s hs'
    let w := vector K D u s
    have hw : corrected K D u s w = u := inv_right hs' u
    have hw' : corrected K D u r w + ((s-r : ℝ) : ℂ) • Ring.inverse K w = u := by
      conv_rhs => rw [← hw]
      change pencil K D r w + rankOne ℂ u u w + _ = pencil K D s w + rankOne ℂ u u w
      rw [pencil_apply, pencil_apply, Complex.ofReal_sub, sub_smul]
      abel
    have ha' := congrArg (fun y => (⟪v,y⟫_ℂ).re) hw'
    have hnv : (⟪v,u⟫_ℂ).re = 1 := by rw [← inner_conj_symm, hn]; simp
    rw [inner_add_right, ← hs.apply_clm, hv', inner_smul_right, hnv,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at ha'
    exact eq_sub_of_add_eq ha'
  have hh := (((hasDerivAt_id r).sub_const r).mul hf.differentiableAt.hasDerivAt).const_sub 1
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa using hh

/-- Analytic signed extension of the squared growth, with parameters in a
Banach space. The filter permits one-sided information at the endpoints
and at shear B = 0. -/
theorem Root.extension {k d : X → E →L[ℂ] E} {a : X} {q : X → ℝ} {l : Filter X}
    (h : Root (k a) (d a) u r) (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a)
    (hl : l ≤ 𝓝 a) (hq : ∀ᶠ x in l, Root (k x) (d x) u (q x)) :
    ∃ f : X → ℝ, AnalyticAt ℝ f a ∧ f a = r ∧ f =ᶠ[l] q := by
  let F : X × ℝ → ℝ := fun p => coeff u (vector (k p.1) (d p.1) u p.2)
  have hF : AnalyticAt ℝ F (a,r) := by
    apply analytic_coeff
    exact analytic_vector (k := k ∘ Prod.fst) (d := d ∘ Prod.fst) (q := Prod.snd)
      (hk.comp analyticAt_fst) (hd.comp analyticAt_fst) analyticAt_snd h.unit h.invert.1
  obtain ⟨c,hc,hc'⟩ := h.simple
  obtain ⟨f,hf,hfa,hfe⟩ := implicit_branch hF hc' hc.ne
  have ht : Tendsto (fun x => (x, q x)) l (𝓝 (a,r)) :=
    (tendsto_id.mono_left hl).prodMk_nhds (h.tendsto (hk.continuousAt.mono_left hl)
      (hd.continuousAt.mono_left hl) hq)
  refine ⟨f,hf,hfa,?_⟩
  filter_upwards [hq,ht.eventually hfe] with x hx he
  apply he
  simp only [F, coeff, vector, h.invert.2.1, hx.invert.2.1]

/-- Inside the unstable parameter region the branch itself is analytic. -/
theorem analytic_root {k d : X → E →L[ℂ] E} {a : X} {q : X → ℝ}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a)
    (hq : ∀ᶠ x in 𝓝 a, Root (k x) (d x) u (q x)) : AnalyticAt ℝ q a := by
  obtain ⟨_, hf, _, he⟩ := hq.self_of_nhds.extension hk hd le_rfl hq
  exact hf.congr he

/-- The simple threshold of D in 2.4 gives the endpoint datum at r = 0. -/
theorem root_at_threshold (hK : 0 ≤ K) (hi : IsUnit K)
    (hs : D.toLinearMap.IsSymmetric) (hd : Gap D (innerSL ℂ u) g)
    (hg : 0 < g) (hz : 0 ∈ spectrum ℂ D) : Root K D u 0 := by
  obtain ⟨v, hn, hv⟩ := hd.eigen hs hg (by simpa using hz)
  refine ⟨hK, hi, hs, ⟨g,hg,hd⟩, le_rfl, v, hn, ?_⟩
  simp [pencil_apply, hv]

/-- All scalar inputs of Lemma 2.11 now follow from the root data,
analytic K and D, and the two-sided estimates of Lemma 2.7(i). -/
theorem band_data {k d : ℝ → E →L[ℂ] E} {q : ℝ → ℝ} {α L a A : ℝ}
    (hα : 0 < α) (hL : 0 < L) (ha : 0 < a) (hA : 0 < A)
    (hk : AnalyticOnNhd ℝ k (Ioc 0 L)) (hd : AnalyticOnNhd ℝ d (Ioc 0 L))
    (hq : ∀ x ∈ Ioo 0 L, Root (k x) (d x) u (q x))
    (hz : Root (k L) (d L) u 0)
    (hsize : ∀ x ∈ Ioo 0 L, a * x ^ (2 * α) * (L - x) ≤ q x ∧
      q x ≤ A * x ^ (2 * α) * (L - x)) :
    ∃ κ₂ c C, SpectralBounds.RateData α κ₂ L c C (Band.rate L q) := by
  have hL' : L ∈ Ioc 0 L := ⟨hL,le_rfl⟩
  have hq' : ∀ᶠ x in 𝓝[<] L, Root (k x) (d x) u (q x) := by
    filter_upwards [Ioo_mem_nhdsLT hL] with x hx
    exact hq x hx
  obtain ⟨f,hf,hfz,hfe⟩ := hz.extension (hk L hL') (hd L hL') nhdsWithin_le_nhds hq'
  apply Band.data_of_analytic hα hL ha hA hsize _ hf hfz hfe
  intro x hx
  have hx' : x ∈ Ioc 0 L := ⟨hx.1,hx.2.le⟩
  apply analytic_root (u := u) (hk x hx') (hd x hx')
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact hq y hy

/-- Normalize the Schur vector v by ⟨v,K⁻¹v⟩. The real positive factor
fixes the phase exactly as in the pair of Lemma 2.5(iii). -/
def pair (K D : E →L[ℂ] E) (u : E) (r : ℝ) : E × E :=
  let v := vector K D u r
  let w := Ring.inverse K v
  let b := (Real.sqrt (coeff v w))⁻¹
  (b • v, b • w)

theorem Root.vector_pos (h : Root K D u r) :
    0 < coeff (vector K D u r) (Ring.inverse K (vector K D u r)) := by
  have hn : ⟪u, vector K D u r⟫_ℂ = 1 := h.invert.2.1
  exact inv_pos h.pos h.unit (by intro he; simp [he] at hn : vector K D u r ≠ 0)

theorem Root.mode (h : Root K D u r) : IsMode K D u (-r) (pair K D u r) := by
  let v := vector K D u r
  let w := Ring.inverse K v
  let b := (Real.sqrt (coeff v w))⁻¹
  have hn : ⟪u,v⟫_ℂ = 1 := h.invert.2.1
  have hv : pencil K D r v = 0 := h.invert.2.2
  rw [pencil_apply] at hv
  have hd : D v = ((-r : ℝ) : ℂ) • w := by
    rw [Complex.ofReal_neg, neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  have hi := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (IsSelfAdjoint.of_nonneg h.pos).ringInverse
  have hc : ⟪v,w⟫_ℂ = (coeff v w : ℂ) := (hi.coe_re_inner_self_apply v).symm
  have hp : 0 < coeff v w := h.vector_pos
  have hb : 0 < b := inv_pos_of_pos (Real.sqrt_pos.mpr hp)
  have he : b*b*coeff v w = 1 := by
    rw [← sq, show b = _ from rfl, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  change IsMode K D u (-r) (b • v, b • w)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) b v, RCLike.real_smul_eq_coe_smul (K := ℂ) b w]
  refine ⟨?_,?_,?_,b,hb,?_⟩
  · change K ((b : ℂ) • w) = (b : ℂ) • v
    rw [map_smul, show K w = v from inv_right h.unit v]
  · change D ((b : ℂ) • v) = ((-r : ℝ) : ℂ) • ((b : ℂ) • w)
    rw [map_smul, hd, smul_comm]
  · change ⟪(b : ℂ) • v,(b : ℂ) • w⟫_ℂ = 1
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, he, Complex.ofReal_one]
  · change ⟪u, (b : ℂ) • v⟫_ℂ = (b : ℂ)
    rw [inner_smul_right, hn, mul_one]

omit [CompleteSpace X] in
theorem analytic_sqrt {f : X → ℝ} {a : X} (hf : AnalyticAt ℝ f a) (hp : 0 < f a) :
    AnalyticAt ℝ (fun x => Real.sqrt (f x)) a := by
  have hs : AnalyticAt ℝ Real.sqrt (f a) := by
    apply (((analyticAt_log hp).mul (analyticAt_const (v := (1/2 : ℝ)))).rexp).congr
    filter_upwards [lt_mem_nhds hp] with x hx
    exact ((Real.sqrt_eq_rpow x).trans (Real.rpow_def_of_pos hx _)).symm
  exact hs.comp hf

/-- Restriction of the complex operators lets us work with real analytic
functions and the real Fréchet derivative in the two parameters. -/
def asReal : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ E E ℝ ℝ).toContinuousLinearMap

omit [CompleteSpace X] in
theorem analytic_pair {k d : X → E →L[ℂ] E} {q : X → ℝ} {a : X}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a) (hq : AnalyticAt ℝ q a)
    (h : Root (k a) (d a) u (q a)) :
    AnalyticAt ℝ (fun x => pair (k x) (d x) u (q x)) a := by
  let v := fun x => vector (k x) (d x) u (q x)
  let w := fun x => Ring.inverse (k x) (v x)
  have hv : AnalyticAt ℝ v a := analytic_vector hk hd hq h.unit h.invert.1
  have hi := (analyticOnNhd_inverse (𝕜 := ℝ) _ h.unit).comp hk
  have hw : AnalyticAt ℝ w a :=
    ((ContinuousLinearMap.apply ℝ E).analyticAt_bilinear _).comp₂ hv
      ((asReal.analyticAt _).comp hi)
  let _ := InnerProductSpace.rclikeToReal ℂ E
  have hc : AnalyticAt ℝ (fun x => coeff (v x) (w x)) a :=
    ((innerSL ℝ).analyticAt_bilinear _).comp₂ hv hw
  have hb := (analytic_sqrt hc h.vector_pos).inv (Real.sqrt_pos.mpr h.vector_pos).ne'
  exact (hb.smul hv).prod (hb.smul hw)

/-- The signed continuation is analytic jointly with the normalized mode.
No choice of phases is made on a parameter-dependent eigenspace. -/
theorem Root.extension_pair {k d : X → E →L[ℂ] E} {a : X} {q : X → ℝ} {l : Filter X}
    (h : Root (k a) (d a) u r) (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a)
    (hl : l ≤ 𝓝 a) (hq : ∀ᶠ x in l, Root (k x) (d x) u (q x)) :
    ∃ f : X → ℝ, AnalyticAt ℝ f a ∧ f a = r ∧ f =ᶠ[l] q ∧
      AnalyticAt ℝ (fun x => pair (k x) (d x) u (f x)) a ∧
      ∀ᶠ x in l, IsMode (k x) (d x) u (-(q x)) (pair (k x) (d x) u (f x)) := by
  obtain ⟨f,hf,hfa,heq⟩ := h.extension hk hd hl hq
  refine ⟨f,hf,hfa,heq,analytic_pair hk hd hf (hfa.symm ▸ h),?_⟩
  filter_upwards [heq,hq] with x he hx
  rw [he]
  exact hx.mode

/-- Lemma 2.7(ii), on an arbitrary real analytic parameter curve in
the open band. Both derivatives of the normalized pair are justified by
the analytic construction. -/
theorem root_derivative {k d : ℝ → E →L[ℂ] E} {q : ℝ → ℝ} {a : ℝ}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a)
    (hq : ∀ᶠ x in 𝓝 a, Root (k x) (d x) u (q x)) :
    let p := pair (k a) (d a) u (q a)
    deriv q a = q a * form (deriv k a) p.2 - form (deriv d a) p.1 := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let p := fun x => pair (k x) (d x) u (q x)
  have h := hq.self_of_nhds
  have ht := analytic_root hk hd hq
  have hp : AnalyticAt ℝ p a := analytic_pair hk hd ht h
  have hkr : HasDerivAt (asReal ∘ k) (asReal (deriv k a)) a :=
    asReal.hasFDerivAt.comp_hasDerivAt a hk.differentiableAt.hasDerivAt
  have hdr : HasDerivAt (asReal ∘ d) (asReal (deriv d a)) a :=
    asReal.hasFDerivAt.comp_hasDerivAt a hd.differentiableAt.hasDerivAt
  have sk := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.of_nonneg h.pos)
  have hn : inner ℝ (p a).1 (p a).2 = 1 := by
    change (⟪(p a).1,(p a).2⟫_ℂ).re = 1
    rw [show ⟪(p a).1,(p a).2⟫_ℂ = 1 from h.mode.2.2.1, Complex.one_re]
  have he := SpectralBounds.RateData.rate_derivative hkr.differentiableAt hdr.differentiableAt
    (analyticAt_fst.comp hp).differentiableAt (analyticAt_snd.comp hp).differentiableAt
    ht.differentiableAt sk.restrictScalars h.symm.restrictScalars
    (hq.mono fun _ hx => hx.mode.1) (by
      filter_upwards [hq] with x hx
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← neg_smul]
      exact (Complex.ofReal_neg _ ▸ hx.mode.2.1)) hn
  rw [hkr.deriv, hdr.deriv] at he
  exact he

/-- No extra threshold eigenvector is needed when m = 0. The nonempty
spectrum is justified using the unit profile. -/
theorem threshold_of_inf (hu : ‖u‖ = 1) (hK : 0 ≤ K) (hi : IsUnit K)
    (hs : D.toLinearMap.IsSymmetric) (hd : Gap D (innerSL ℂ u) g)
    (hg : 0 < g) (hm : sInf (spectrum ℝ D) = 0) : Root K D u 0 := by
  have hun : u ≠ 0 := by intro h; simp [h] at hu
  let _ : Nontrivial E := ⟨u,0,hun⟩
  have ha := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  have hn : (spectrum ℝ D).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty D ha
  have hz := (spectrum.isCompact ℝ D).sInf_mem hn
  rw [hm] at hz
  exact root_at_threshold hK hi hs hd hg (by simpa using spectrum.algebraMap_mem ℂ hz)

/-- Removing the cutoff in ϑ = B + min(1,κ^(1+α)) costs at most this
factor, evaluated at the upper end L of the band. -/
def cap (α L : ℝ) := max 1 (L ^ (1 + α))

theorem cap_pos (α L : ℝ) : 0 < cap α L := zero_lt_one.trans_le (le_max_left ..)

theorem compare_weight {α B x L : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (hx : x ∈ Ioo 0 L) :
    (B + x ^ (1 + α)) / cap α L ≤ B + min 1 (x ^ (1 + α)) ∧
      B + min 1 (x ^ (1 + α)) ≤ B + x ^ (1 + α) := by
  refine ⟨(div_le_iff₀ (cap_pos α L)).mpr ?_, add_le_add_right (min_le_right ..) _⟩
  have h1 : 1 ≤ cap α L := le_max_left ..
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right hB h1) ?_
  rw [min_mul_of_nonneg _ _ (cap_pos α L).le, one_mul]
  exact le_min ((Real.rpow_le_rpow hx.1.le hx.2.le (by positivity)).trans (le_max_right ..))
    (le_mul_of_one_le_right (Real.rpow_nonneg hx.1.le _) h1)

/-- The common envelope for squared growth in the two shear regimes
of Lemma 2.7(i). -/
def shape (α B x L : ℝ) :=
  (1 - x / L) * (x ^ (2 * α) + B * x ^ (-(1-α)))

theorem shear_estimates {α B x L a A c C m q : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B) (hx : x ∈ Ioo 0 L)
    (hc : 0 < c) (hC : 0 < C)
    (hm : a * (x ^ (-(1 - α)) * (1 - x / L)) ≤ |m| ∧
      |m| ≤ A * (x ^ (-(1 - α)) * (1 - x / L)))
    (hq : c * |m| * (B + min 1 (x ^ (1+α))) ≤ q ∧
      q ≤ 2*C * |m| * (B + min 1 (x ^ (1+α)))) :
    c * a / cap α L * shape α B x L ≤ q ∧ q ≤ 2*C*A * shape α B x L := by
  have hw := compare_weight hα hB hx
  have hxp := hx.1
  have hL := hx.1.trans hx.2
  have hm' : 0 < 1 - x / L := sub_pos.mpr ((div_lt_one hL).mpr hx.2)
  have he : shape α B x L =
      (x ^ (-(1 - α)) * (1 - x / L)) * (B + x ^ (1 + α)) := by
    rw [shape, show 2 * α = -(1 - α) + (1 + α) by ring, Real.rpow_add hx.1]
    ring
  rw [he]
  have hp := cap_pos α L
  constructor
  · refine le_trans (b := (c * (a * (x ^ (-(1 - α)) * (1 - x / L)))) *
      ((B + x ^ (1 + α)) / cap α L)) (by ring_nf; exact le_rfl) ?_
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hm.1 hc.le) hw.1
      (by positivity) (by positivity)) hq.1
  · refine hq.2.trans ?_
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 2*C)) hw.2
      (by positivity) (mul_nonneg (by positivity) ((abs_nonneg _).trans hm.2))) ?_
    exact le_of_eq (by ring)

theorem Root.unique {s : ℝ} (h : Root K D u r) (h' : Root K D u s) : r = s := by
  have he := h.deviation h'
  simpa [sub_eq_zero] using he

/-- A canonical nonnegative selection. When the spectral criterion has
no solution we use the clipped value zero. -/
def value (K D : E →L[ℂ] E) (u : E) : ℝ := by
  classical
  exact if h : ∃ r, Root K D u r then h.choose else 0

theorem Root.eq_value (h : Root K D u r) : value K D u = r := by
  classical
  unfold value
  split
  · next hv => exact hv.choose_spec.unique h
  · next hn => exact (hn ⟨r,h⟩).elim

/-- Bundled derivative identity for applying the general Hilbert-space
result to an L² space with several scalar-restriction instances. -/
def DerivativeLaw (k d : ℝ → E →L[ℂ] E) (q : ℝ → ℝ) (u : E) (a : ℝ) : Prop :=
  let p := pair (k a) (d a) u (q a)
  deriv q a = q a * form (deriv k a) p.2 - form (deriv d a) p.1

theorem derivative_law {k d : ℝ → E →L[ℂ] E} {q : ℝ → ℝ} {a : ℝ}
    (hk : AnalyticAt ℝ k a) (hd : AnalyticAt ℝ d a)
    (hq : ∀ᶠ x in 𝓝 a, Root (k x) (d x) u (q x)) : DerivativeLaw k d q u a :=
  root_derivative hk hd hq

end Operators

section Front

open Weighted WeightedBlock

/-- Squared growth and the distinguished normalized vector in the
weighted-front model. -/
def square (F : Front) (P : Data) : ℝ := value (K F P) (D F P) (profile F)

def modes (F : Front) (P : Data) : H F × H F :=
  pair (K F P) (D F P) (profile F) (square F P)

variable {F : Front} {P : Data} {d c C δ : ℝ}

/-- The construction coincides with the entire spectral branch from 2.5,
including its phase-fixed real eigenvectors. -/
theorem front_root (h : Bounds F P d c C δ) (hm : m F P < 0) :
    Root (K F P) (D F P) (profile F) (square F P) ∧ 0 < square F P ∧
      Unstable F P d c C (Real.sqrt (square F P)) ∧
      RealPair F P (Real.sqrt (square F P)) (modes F P) := by
  obtain ⟨τ,ht⟩ := spectrum_of_negative F P h hm
  have hg : 0 < 3*d*(1+P.B) := by have := h.hd; have := P.hB; positivity
  have hb := mul_pos h.hc (θ_pos P)
  have hτ := pow_pos ht.positive 2
  have hs := (ht.low_spectrum _ ((neg_neg_of_pos hτ).trans (mul_pos hg hb))).mpr rfl
  have hr : Root (K F P) (D F P) (profile F) (τ ^ 2) :=
    root_of_spectrum (K_nonneg F P h) hb (K_lower F P h) (D_symm F P)
      (D_gap F P h) hg hτ.le hs
  have he : square F P = τ^2 := hr.eq_value
  rw [modes, he, Real.sqrt_sq ht.positive.le]
  refine ⟨hr, hτ, ht, ?_⟩
  obtain ⟨p,hp⟩ := ht.mode.exists
  have hu := unique_mode (K_nonneg F P h) hb (K_lower F P h)
    (D_symm F P) (D_gap F P h) hg (neg_neg_of_pos hτ) hs
  rw [hu.unique hr.mode hp.1]
  exact hp

theorem front_threshold (h : Bounds F P d c C δ) (hm : m F P = 0) :
    Root (K F P) (D F P) (profile F) 0 ∧ square F P = 0 := by
  have hg : 0 < 3*d*(1+P.B) := by have := h.hd; have := P.hB; positivity
  have hr := threshold_of_inf (unit F) (K_nonneg F P h) (K_unit F P h)
    (D_symm F P) (D_gap F P h) hg hm
  exact ⟨hr,hr.eq_value⟩

/-- Analyticity and the derivative formula now require only the input
operators and pointwise bounds, not an eigenvalue selection. -/
theorem front_analytic {P : X → Data} {a : X}
    (hk : AnalyticAt ℝ (fun x => K F (P x)) a)
    (hd : AnalyticAt ℝ (fun x => D F (P x)) a)
    (h : ∀ᶠ x in 𝓝 a, Bounds F (P x) d c C δ ∧ m F (P x) < 0) :
    AnalyticAt ℝ (fun x => square F (P x)) a ∧ AnalyticAt ℝ (fun x => modes F (P x)) a := by
  have hr := h.mono fun _ hx => (front_root hx.1 hx.2).1
  have hq := analytic_root (u := profile F) (q := fun x => square F (P x)) hk hd hr
  exact ⟨hq, analytic_pair hk hd hq hr.self_of_nhds⟩

theorem front_derivative {P : ℝ → Data} {a : ℝ}
    (hk : AnalyticAt ℝ (fun x => K F (P x)) a)
    (hd : AnalyticAt ℝ (fun x => D F (P x)) a)
    (h : ∀ᶠ x in 𝓝 a, Bounds F (P x) d c C δ ∧ m F (P x) < 0) :
    DerivativeLaw (fun x => K F (P x)) (fun x => D F (P x))
      (fun x => square F (P x)) (profile F) a :=
  derivative_law hk hd (h.mono fun _ hx => (front_root hx.1 hx.2).1)

/-- Positive-frequency input to the weighted-front operators. The value
at nonpositive arguments is immaterial for all local analytic statements. -/
def regime {α B : ℝ} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B) (x : ℝ) : Regime :=
  ⟨α, if 0 < x then x else 1, B, ha, h1, by split <;> first | assumption | exact zero_lt_one, hb⟩

def input {α B : ℝ} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B) (x : ℝ) : Data :=
  physical (regime ha h1 hb x)

variable {α B L a A : ℝ} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B)

/-- The two-sided part of Lemma 2.7(i) is uniform in thickness and shear
once the corresponding bounds on the bottom of D are available. -/
theorem physical_bounds_sq (he : error α F.ε ≤ d₀ α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Ioo 0 L,
      let P := input ha h1 hb x
      m F P < 0 →
      (a * (x ^ (-(1 - α)) * (1 - x / L)) ≤ |m F P| ∧
        |m F P| ≤ A * (x ^ (-(1 - α)) * (1 - x / L))) →
      Root (K F P) (D F P) (profile F) (square F P) ∧ 0 < square F P ∧
      RealPair F P (Real.sqrt (square F P)) (modes F P) ∧
      c * a / cap α L * shape α B x L ≤ square F P ∧
      square F P ≤ 2*C*A * shape α B x L := by
  obtain ⟨c,C,hc,hC,hb'⟩ := uniform_bounds ha h1
  refine ⟨c,C,hc,hC,?_⟩
  intro x hx P hm hm'
  obtain ⟨hr,hp,hu,hv⟩ := front_root (P := P) (hb' F he (regime ha h1 hb x) rfl) hm
  refine ⟨hr,hp,hv,shear_estimates ha hb hx hc hC hm' ?_⟩
  have ht : θ P = B + min 1 (x ^ (1+α)) := by
    simp [P, input, physical, regime, θ, low, hx.1]
  have hlo : c * |m F P| * θ P ≤ Real.sqrt (square F P) ^ 2 := hu.lower
  have hhi : Real.sqrt (square F P) ^ 2 ≤ 2*C * |m F P| * θ P := hu.upper
  rw [ht, Real.sq_sqrt hp.le] at hlo hhi
  exact ⟨hlo,hhi⟩

open MeasureTheory FrozenKernel
open scoped BoundedContinuousFunction

/-- The signed kernel as a function of a member of the Banach space C_b.
Evenness is only needed for symmetry, not for the continuous linear map. -/
def liftKernel (F : Front) (s : ℝ) (f : ℝ →ᵇ ℝ) : BoundedKernel F where
  M := fun z => ↑(f (z.1-z.2) + s * f (z.1+z.2))
  measurable := (Complex.continuous_ofReal.comp
    ((f.continuous.comp (continuous_fst.sub continuous_snd)).add (continuous_const.mul
      (f.continuous.comp (continuous_fst.add continuous_snd))))).measurable
  C := (1 + |s|) * ‖f‖
  nonneg := by positivity
  bound := by
    intro x _ y _
    rw [Complex.norm_real, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (by
      rw [norm_mul, Real.norm_eq_abs s]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)))

/-- Continuous linear action of the frequency kernel on the weighted
space in §2. The bound is in operator norm, not only pointwise in the mode. -/
def kernelMap (F : Front) (s : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (H F →L[ℂ] H F) := by
  let T : (ℝ →ᵇ ℝ) →ₗ[ℝ] (H F →L[ℂ] H F) :=
    { toFun := fun f => operator F (liftKernel F s f)
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro y
        apply ext_inner_left ℂ
        intro x
        change ⟪x,operator F (liftKernel F s (f+g)) y⟫_ℂ =
          ⟪x,operator F (liftKernel F s f) y + operator F (liftKernel F s g) y⟫_ℂ
        rw [inner_add_right, operator_pairing, operator_pairing, operator_pairing,
          ← integral_add (pairing_integrable F _ x y) (pairing_integrable F _ x y)]
        apply integral_congr_ae
        filter_upwards with z
        simp [pairing, liftKernel]
        ring
      map_smul' := by
        intro a f
        apply ContinuousLinearMap.ext
        intro y
        apply ext_inner_left ℂ
        intro x
        change ⟪x,operator F (liftKernel F s (a • f)) y⟫_ℂ =
          ⟪x,a • operator F (liftKernel F s f) y⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a (operator F _ y), inner_smul_right,
          operator_pairing, operator_pairing, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        simp [pairing, liftKernel]
        ring }
  exact T.mkContinuous (1 + |s|) fun f => operator_le F (liftKernel F s f)

theorem kernelMap_apply (F : Front) (s : ℝ) (f : ℝ →ᵇ ℝ) :
    kernelMap F s f = operator F (liftKernel F s f) := rfl

theorem kernelMap_bound (F : Front) (s : ℝ) : ‖kernelMap F s‖ ≤ 1 + |s| :=
  (kernelMap F s).opNorm_le_bound (by positivity) (fun f => operator_le F (liftKernel F s f))

theorem kernelMap_physical (F : Front) (s : ℝ) {x : ℝ} (hx : 0 < x) :
    kernelMap F s (Gmap α x) = T F (input ha h1 hb x) s := by
  rw [kernelMap_apply]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  rw [T, operator_pairing, operator_pairing]
  apply integral_congr_ae
  filter_upwards with w
  simp only [pairing, liftKernel, Gmap_apply h1 hx, kernel, M, input, physical, regime,
    physicalKernel, ite_eq_left hx]

/-- Operator-norm analyticity of the two signed kernels. The field U_B
is independent of the positive frequency. -/
theorem physical_analytic (F : Front) :
    AnalyticOnNhd ℝ (fun x => K F (input ha h1 hb x)) (Ioi 0) ∧
    AnalyticOnNhd ℝ (fun x => D F (input ha h1 hb x)) (Ioi 0) := by
  let W := mult F (U F (input ha h1 hb 1))
  have ht (s : ℝ) : AnalyticOnNhd ℝ (fun y => W - T F (input ha h1 hb y) s) (Ioi 0) := by
    intro x hx
    have hg := Gmap_analytic h1 x hx
    have ht' : AnalyticAt ℝ (fun y => kernelMap F s (Gmap α y)) x :=
      ((kernelMap F s).analyticAt _).comp hg
    refine analyticAt_const.sub (ht'.congr ?_)
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact kernelMap_physical ha h1 hb F s hy
  exact ⟨ht (-1), ht 1⟩

/-- Data supplied by Lemma 2.4 to the rest of the dispersion argument.
There are no assumptions here about the growth rate or its modes. -/
structure Bottom (F : Front) {α B : ℝ} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B)
    (L a A : ℝ) : Prop where
  band : 0 < L
  lower : 0 < a
  upper : 0 < A
  endpoint : m F (input ha h1 hb L) = 0
  negative : ∀ x ∈ Ioo 0 L, m F (input ha h1 hb x) < 0
  scale : ∀ x ∈ Ioo 0 L, a * (x ^ (-(1 - α)) * (1 - x / L)) ≤ |m F (input ha h1 hb x)| ∧
    |m F (input ha h1 hb x)| ≤ A * (x ^ (-(1 - α)) * (1 - x / L))

/-- Canonical choice for q on the band, independent of a spectral gap
constant and of the constants used to estimate the spectrum. -/
def physicalSquare (F : Front) (x : ℝ) := square F (input ha h1 hb x)

variable {ha h1 hb}

/-- Full physical branch in 2.7(i)-(ii), for arbitrary nonnegative shear.
The signed continuation touches zero at L and the squared physical growth
κ²τ² extends continuously by zero at both endpoints. -/
theorem Bottom.branch (h : Bottom F ha h1 hb L a A)
    (he : error α F.ε ≤ d₀ α) :
    let q := physicalSquare ha h1 hb F
    (∀ x ∈ Ioo 0 L, 0 < q x ∧ RealPair F (input ha h1 hb x)
      (Real.sqrt (q x)) (modes F (input ha h1 hb x))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Ioo 0 L,
      c * shape α B x L ≤ q x ∧ q x ≤ C * shape α B x L) ∧
    AnalyticOnNhd ℝ q (Ioo 0 L) ∧
    AnalyticOnNhd ℝ (fun x => modes F (input ha h1 hb x)) (Ioo 0 L) ∧
    (∃ f : ℝ → ℝ, AnalyticAt ℝ f L ∧ f L = 0 ∧ f =ᶠ[𝓝[<] L] q) ∧
    ContinuousOn (fun x => Band.growth L q x ^ 2) (Icc 0 L) ∧
    AnalyticOnNhd ℝ (fun x => Band.growth L q x ^ 2) (Ioo 0 L) := by
  intro q
  obtain ⟨hk,hd⟩ := physical_analytic ha h1 hb F
  obtain ⟨c,C,hc,hC,ht⟩ := physical_bounds_sq (L := L) (a := a) (A := A) ha h1 hb he
  have hp (x : ℝ) (hx : x ∈ Ioo 0 L) := ht x hx (h.negative x hx) (h.scale x hx)
  have hq (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 ≤ q x := (hp x hx).2.1.le
  have ha' : AnalyticOnNhd ℝ q (Ioo 0 L) := by
    intro x hx
    apply analytic_root (u := profile F) (hk x hx.1) (hd x hx.1)
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hp y hy).1
  have hu : 0 < 2*C*A := mul_pos (by positivity) h.upper
  refine ⟨fun x hx => ⟨(hp x hx).2.1,(hp x hx).2.2.1⟩,
    ⟨c*a/cap α L,2*C*A,div_pos (mul_pos hc h.lower) (cap_pos α L),hu,
      fun x hx => (hp x hx).2.2.2⟩, ha', ?_, ?_, ?_, Band.growth_sq_analytic hq ha'⟩
  · intro x hx
    exact analytic_pair (hk x hx.1) (hd x hx.1) (ha' x hx) (hp x hx).1
  · obtain ⟨_,_,_,_,hb'⟩ := uniform_bounds ha h1
    have hz := (front_threshold (P := input ha h1 hb L)
      (hb' F he (regime ha h1 hb L) rfl) h.endpoint).1
    apply hz.extension (k := fun x => K F (input ha h1 hb x))
      (d := fun x => D F (input ha h1 hb x)) (hk L h.band) (hd L h.band) nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT h.band] with x hx
    exact (hp x hx).1
  · apply Band.growth_sq_continuous (A := 2*C*A) (B := B) ha h.band hq ha'
    intro x hx
    rw [mul_assoc (2*C*A)]
    exact (hp x hx).2.2.2.2

/-- In the zero-shear case this discharges the full analytic input to
the frequency selectors of §2.11, starting at the bottom estimates of D. -/
theorem Bottom.selectors {hz : 0 ≤ (0 : ℝ)} (h : Bottom F ha h1 hz L a A)
    (he : error α F.ε ≤ d₀ α) :
    ∃ κ₂ c C, SpectralBounds.RateData α κ₂ L c C (Band.rate L (physicalSquare ha h1 hz F)) := by
  obtain ⟨_,⟨c,C,hc,hC,hs⟩,han,_,⟨f,hf,hfz,hfe⟩,_⟩ := h.branch he
  have hl := h.band
  apply Band.data_of_analytic ha hl (div_pos hc hl) (div_pos hC hl) _ han hf hfz hfe
  intro x hx
  have ht (b : ℝ) : b / L * x ^ (2*α) * (L-x) = b * shape α 0 x L := by
    simp only [shape, zero_mul, add_zero]
    field_simp
  rw [ht,ht]
  exact hs x hx

end Front

end Gsqg.Dispersion
