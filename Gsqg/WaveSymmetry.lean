module

public import Gsqg.WaveCompatibility

@[expose] public section

/-!
# Reality and central parity of the physical wave (nl:N6a)

Two real-linear transformations act on the coefficient recurrence.
Conjugation of the profile and negative reflection of the two closed
faces both reverse the horizontal mode. The latter changes the sign of
the kernel multiplier before multiplication by the horizontal factor.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.WaveSymmetry

open Weighted (Front both Pair)
open GraphFront (signed graphOperator)
open GraphEnergy (iota iota_coordinates toFun)
open VerticalJet (coord)
open GraphNegative (jet)
open Compactness (rep rep_of_mem)
open WaveKernel (forms matrix diff kernel integrand value)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Formal seed factor Coeff)
open Multilinear (phase strip)

variable (F : Front) (m : ℕ) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (he : F.ε ≤ 1/10) (l : ℝ) (hl : 0 ≤ l) (hm : 1 ≤ m) {i : ℕ}

theorem face {y : ℝ} : -y ∈ both F ↔ y ∈ both F := by
  simp only [Weighted.both,mem_union,mem_preimage,neg_neg,or_comm]

def mirror (f : C(↥(both F),ℂ)) (i : ℕ) : C(↥(both F),ℂ) where
  toFun y := (-1:ℂ)^(i+1) * f ⟨-y.1,(face F).mpr y.property⟩
  continuous_toFun := continuous_const.mul (f.continuous.comp
    (continuous_subtypeVal.neg.subtype_mk (fun y => (face F).mpr y.property)))

theorem mirror_rep (f : C(↥(both F),ℂ)) (i : ℕ) (y : ℝ) :
    rep (mirror F f i) y = (-1:ℂ)^(i+1) * rep f (-y) := by
  by_cases hy : y ∈ both F
  · rw [rep_of_mem _ hy,rep_of_mem _ ((face F).mpr hy)]
    rfl
  rw [GraphExistence.rep_out _ hy,GraphExistence.rep_out _ (mt (face F).mp hy),mul_zero]

/-- Negative reflection in y, including the derivative signs. -/
def sigma : Space F m →ₗ[ℂ] Space F m where
  toFun u := VerticalJet.mk (both F) m (fun i => mirror F (coord (both F) m i u) i.val)
    (by
      intro i y hy
      have hd := VerticalJet.deriv _ _ (GraphFront.both_local F) u i _ ((face F).mpr hy)
      have hc := hd.scomp y (hasDerivAt_id' y).neg.hasDerivWithinAt
        (fun _ ht => (face F).mpr ht)
      have h := hc.const_mul ((-1:ℂ)^(i.val+1))
      rw [mirror_rep]
      simp only [Fin.val_succ,pow_succ,neg_one_smul,mul_neg,mul_one,neg_mul] at h ⊢
      refine h.congr_of_mem ?_ hy
      intro z _
      rw [mirror_rep]
      simp only [Fin.val_castSucc,pow_succ,mul_neg,mul_one,neg_mul,Function.comp_apply])
  map_add' u v := by
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [map_add]
    simp only [VerticalJet.coord_mk,map_add]
    apply ContinuousMap.ext
    intro x
    simp [mirror,mul_add]
  map_smul' c u := by
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [map_smul]
    simp only [VerticalJet.coord_mk,map_smul,RingHom.id_apply]
    apply ContinuousMap.ext
    intro x
    simp [mirror,mul_left_comm]

theorem sigma_apply (u : Space F m) (y : ℝ) :
    value F m (sigma F m u) y = -value F m u (-y) := by
  change rep (mirror F (coord (both F) m 0 u) 0) y = _
  rw [mirror_rep,pow_one,neg_one_mul]
  rfl

theorem jet_apply (u : Space F m) (y : ℝ) :
    value F m (jet (both F) m u) y = conj (value F m u y) :=
  GraphNegative.toFun_jet F m u y

theorem ext {u v : Space F m} (h : ∀ y ∈ both F, value F m u y = value F m v y) : u = v := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simpa only [value,rep_of_mem _ y.property] using h y y.property

theorem iota_sigma (u : Space F m) :
    iota F m (sigma F m u) = WithLp.toLp 2 ((iota F m u).fst,-(iota F m u).snd) := by
  have h : ∀ᵐ y ∂Weighted.μ F,
      (iota F m (sigma F m u)).fst y = (iota F m u).fst y ∧
      (iota F m (sigma F m u)).snd y = (-(iota F m u).snd) y := by
    filter_upwards [iota_coordinates F m u,iota_coordinates F m (sigma F m u),
      Lp.coeFn_neg (iota F m u).snd] with y hu hv hn
    rw [hv.1,hv.2,hn,Pi.neg_apply,hu.1,hu.2]
    simp only [show toFun F m = value F m from rfl,sigma_apply,neg_neg]
    constructor <;> ring_nf
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (Lp.ext (h.mono fun _ hx => hx.1)) (Lp.ext (h.mono fun _ hx => hx.2))

theorem sigma_operator (r : WeightedBlock.Regime) (u : Space F m) :
    sigma F m (graphOperator F r.hα r.h1 m r.κ r.B u) =
      -graphOperator F r.hα r.h1 m r.κ r.B (sigma F m u) := by
  apply GraphEnergy.iota_injective F m
  rw [iota_sigma,map_neg,GraphEnergy.iota_generator F m r,GraphEnergy.iota_generator F m r,
    iota_sigma]
  let P := WeightedBlock.physical r
  let v := iota F m u
  change WithLp.toLp 2 ((-Complex.I * P.κ) • WeightedBlock.K F P v.snd,
      -((-Complex.I * P.κ) • WeightedBlock.D F P v.fst)) =
    WithLp.toLp 2 (-((-Complex.I * P.κ) • WeightedBlock.K F P (-v.snd)),
      -((-Complex.I * P.κ) • WeightedBlock.D F P v.fst))
  rw [map_neg,smul_neg,neg_neg]

theorem strip_reflected (f : ℝ × ℝ → ℂ) :
    (∫ z, f (-z) ∂strip) = ∫ z, f z ∂strip := by
  let S := (univ : Set ℝ) ×ˢ Icc (-3 : ℝ) 3
  have hs : Neg.neg ⁻¹' S = S := by
    ext z
    simp [S,neg_le,and_comm]
  have hp : MeasurePreserving Neg.neg (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he := hp.setIntegral_preimage_emb measurableEmbedding_neg f S
  rw [hs] at he
  have hstrip : (volume : Measure (ℝ × ℝ)).restrict S = strip := by
    unfold S
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  simpa only [hstrip] using he

theorem potential_flip (α c r v : ℝ) (j : ℕ) :
    iteratedDeriv j (CauchyKernel.potential α c (-r)) (-v) =
       (-1:ℝ)^j * iteratedDeriv j (CauchyKernel.potential α c r) v := by
  have he : CauchyKernel.potential α c (-r) = fun t => CauchyKernel.potential α c r (-t) := by
    funext t
    simp [CauchyKernel.potential]
  rw [he,iteratedDeriv_comp_neg,neg_neg,smul_eq_mul]

theorem kernel_flip (α : ℝ) (hi : 2 ≤ i) (y : ℝ) (z : ℝ × ℝ) :
    kernel F α i (-y) (-z) = (-1:ℂ)^i * kernel F α i y z := by
  unfold kernel CauchyKernel.coefficient
  by_cases h : z = 0
  · simp [h]
  rw [ite_eq_right (neg_ne_zero.mpr h),ite_eq_right h]
  simp only [Prod.fst_neg,Prod.snd_neg,potential_flip,signed,neg_sub_neg,
    show z.2 - y = -(y-z.2) by ring,Weighted.p_odd,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_one]
  have hp : (-1:ℂ)^i = (-1:ℂ)^(i-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ i by omega)]
  rw [hp]
  ring_nf

theorem kernel_real (α : ℝ) (i : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    conj (kernel F α i y z) = kernel F α i y z := by
  by_cases h : z = 0 <;> simp [kernel,CauchyKernel.coefficient,GraphFront.signed,h]

theorem mirror_diff (t : ℤ) (u : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    diff F l m (-t) u (-y) (-z) = -diff F l m t (sigma F m u) y z := by
  simp [diff,sigma_apply,neg_sub]
  ring_nf

theorem jet_diff (t : ℤ) (u : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    conj (diff F l m (-t) u y z) = diff F l m t (jet (both F) m u) y z := by
  simp [diff,phase,jet_apply,← Complex.exp_conj]

theorem value_neg (u : Space F m) (y : ℝ) : value F m (-u) y = -value F m u y := by
  rw [← neg_one_smul ℂ u]
  rw [value,value,map_smul,VerticalJet.rep_smul,Pi.smul_apply,neg_one_smul]

theorem value_matrix (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    {y : ℝ} (hy : y ∈ both F) :
    value F m (matrix F he ha h1 l hl m hm i t a) y =
       ∫ z, integrand F l m α t a y z ∂strip := by
  rw [value,rep_of_mem _ hy]
  exact WaveKernel.matrix_apply F he ha h1 l hl m hm hi t a ⟨y,hy⟩

theorem jet_matrix (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m) :
    jet (both F) m (matrix F he ha h1 l hl m hm i (-t) a) =
      matrix F he ha h1 l hl m hm i t (fun j => jet (both F) m (a j)) := by
  apply ext
  intro y hy
  rw [jet_apply,value_matrix F m ha h1 he l hl hm hi _ _ hy,
    value_matrix F m ha h1 he l hl hm hi _ _ hy,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [integrand,map_mul,kernel_real,map_prod,Pi.neg_apply,jet_diff]

theorem sigma_matrix (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m) :
    sigma F m (matrix F he ha h1 l hl m hm i (-t) a) =
      -matrix F he ha h1 l hl m hm i t (fun j => sigma F m (a j)) := by
  apply ext
  intro y hy
  rw [sigma_apply,value_neg,value_matrix F m ha h1 he l hl hm hi _ _ ((face F).mpr hy),
    value_matrix F m ha h1 he l hl hm hi _ _ hy,neg_inj,← strip_reflected]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [integrand,kernel_flip F α hi,Pi.neg_apply,mirror_diff,Finset.prod_neg,
    Finset.card_univ,Fintype.card_fin]
  rw [mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- Finite products can be conjugated before total-frequency projection,
with no condition at the zero output. -/
theorem reverse_forms (M : WaveCoefficients.Atoms E)
    (hz : ∀ i, 2 ≤ i → ∀ t a, (∃ j, a j = 0) → M i t a = 0)
    (L : E →ₗ[ℝ] E)
    (hM : ∀ i, 2 ≤ i → ∀ t a k,
      L (factor l (-k) • M i (-t) a) = factor l k • M i t (fun j => L (a j)))
    (i : ℕ) (hi : 2 ≤ i) (g : Fin i → ℤ → E) (k : ℤ)
    (hf : ∀ j, (Function.support (g j)).Finite) :
    L (factor l (-k) • WaveCoefficients.atomic M i g (-k)) =
       factor l k • WaveCoefficients.atomic M i (fun j t => L (g j (-t))) k := by
  let P := Fintype.piFinset (fun j => (hf j).toFinset)
  let R (t : Fin i → ℤ) := if ∑ j, t j = -k then M i t (fun j => g j (t j)) else 0
  let S (t : Fin i → ℤ) := if ∑ j, t j = k then M i t (fun j => L (g j (-(t j)))) else 0
  have hzero (t : Fin i → ℤ) (ht : t ∉ P) : ∃ j, g j (t j) = 0 := by
    by_contra! hn
    exact ht (Fintype.mem_piFinset.mpr fun j => (hf j).mem_toFinset.mpr (hn j))
  change L (factor l (-k) • ∑' t, R t) = factor l k • ∑' t, S t
  rw [← (Equiv.neg (Fin i → ℤ)).tsum_eq S]
  change _ = factor l k • ∑' t, S (-t)
  rw [tsum_eq_sum (s := P),tsum_eq_sum (s := P),Finset.smul_sum,Finset.smul_sum,map_sum]
  · apply Finset.sum_congr rfl
    intro t _
    simp only [R,S,Pi.neg_apply,Finset.sum_neg_distrib,neg_neg,neg_eq_iff_eq_neg]
    split
    · simpa only [neg_neg,Pi.neg_apply] using hM i hi (-t) (fun j => g j (t j)) k
    · simp
  · intro t ht
    have h : ∃ j, L (g j (t j)) = 0 := by
      obtain ⟨j,hj⟩ := hzero t ht
      exact ⟨j,by rw [hj,map_zero]⟩
    simp [S,hz i hi (-t) (fun j => L (g j (t j))) h]
  · intro t ht
    simp [R,hz i hi t (fun j => g j (t j)) (hzero t ht)]

end Reverse

section Recursion

variable {μ C : ℝ} {M : ℕ → ℝ}
  (b : Bounds F ha h1 l μ C M)
  {v : Space F m} {Z : Coeff (Space F m)}
  (hz : Formal l (WaveSpectrum.family F ha h1 m l μ) (forms F he ha h1 l hl m hm)
    (seed v (jet (both F) m v)) Z)
  (hp : 0 < l)

theorem linear_flip (L : Space F m →ₗ[ℝ] Space F m)
    (hL : ∀ x, 0 < x → ∀ u,
      L (graphOperator F ha h1 m x 0 u) = -graphOperator F ha h1 m x 0 (L u))
    (x : ℝ) (hx : x ≠ 0) (u : Space F m) :
    L (WaveResolvent.linear F ha h1 m (-x) u) =
      WaveResolvent.linear F ha h1 m x (L u) := by
  unfold WaveResolvent.linear
  rcases lt_or_gt_of_ne hx with hx|hx
  · rw [ite_eq_left (neg_pos.mpr hx),ite_eq_right hx.not_gt]
    exact hL (-x) (neg_pos.mpr hx) u
  rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hx.le)),ite_eq_left hx,neg_neg]
  change L (-graphOperator F ha h1 m x 0 u) = graphOperator F ha h1 m x 0 (L u)
  rw [map_neg,hL x hx,neg_neg]

include b hz hp in
theorem invariant (L : Space F m →ₗ[ℝ] Space F m)
    (hL : ∀ x, 0 < x → ∀ u,
      L (graphOperator F ha h1 m x 0 u) = -graphOperator F ha h1 m x 0 (L u))
    (hM : ∀ i, 2 ≤ i → ∀ t a k,
      L (factor l (-k) • matrix F he ha h1 l hl m hm i (-t) a) =
      factor l k • matrix F he ha h1 l hl m hm i t (fun j => L (a j)))
    (hv : L v = jet (both F) m v) (hw : L (jet (both F) m v) = v)
    (n : ℕ) (k : ℤ) : L (Z n (-k)) = Z n k := by
  have hS := WaveSpectrum.invertible_tail F ha h1 b m
  have hstart (j : ℤ) :
      L (seed v (jet (both F) m v) (-j)) = seed v (jet (both F) m v) j := by
    by_cases h : j = 1
    · simp [seed,h,hw]
    by_cases h' : j = -1
    · simp [seed,h',hv]
    simp [seed,h,h',neg_eq_iff_eq_neg]
  have hlin (p : ℕ) (_ : 1 ≤ p) (j : ℤ) (hj : j ≠ 0) (u : Space F m) :
      L (WaveSpectrum.family F ha h1 m l μ p (-j) u) =
        WaveSpectrum.family F ha h1 m l μ p j (L u) := by
    simp only [WaveSpectrum.family,Int.cast_neg,mul_neg,WaveResolvent.pencil_apply,
      Complex.coe_smul,map_sub,map_smul]
    rw [linear_flip F m ha h1 L hL _ (mul_ne_zero hp.ne' (by exact_mod_cast hj))]
  have hu := hz.map (hz.support hS (WaveKernel.adds F he ha h1 l hl m hm))
    L Neg.neg neg_zero (fun _ => neg_ne_zero.mpr) hstart hlin
    (fun i hi g j _ hf => reverse_forms l _ (WaveKernel.zero F he ha h1 l hl m hm)
      L hM i hi g j hf)
  exact congrFun (congrFun (hu.unique hz hS) n) k

include b hz hp in
theorem reality (n : ℕ) (k : ℤ) : jet (both F) m (Z n (-k)) = Z n k := by
  apply invariant F m ha h1 he l hl hm b hz hp (jet (both F) m).toLinearMap _ _ rfl
    (GraphNegative.jet_involutive (both F) m v)
  · intro x hx u
    exact GraphNegative.jet_operator F m ⟨α,x,0,ha,h1,hx,le_rfl⟩ u
  intro i hi t a j
  simp only [ContinuousLinearMap.coe_coe,GraphNegative.jet_smul,
    jet_matrix F m ha h1 he l hl hm hi]
  simp [factor]

include b hz hp in
theorem central (hv : WavePhase.Symmetric F v) (n : ℕ) (k : ℤ) :
    sigma F m (Z n (-k)) = Z n k := by
  have hσ : sigma F m v = jet (both F) m v := by
    apply ext
    intro y hy
    rw [sigma_apply,jet_apply]
    exact neg_eq_iff_eq_neg.mpr (hv y hy)
  have hσ' : sigma F m (jet (both F) m v) = v := by
    rw [← hσ]
    apply ext
    intro y _
    rw [sigma_apply,sigma_apply,neg_neg,neg_neg]
  apply invariant F m ha h1 he l hl hm b hz hp ((sigma F m).restrictScalars ℝ) _ _ hσ hσ'
  · intro x hx u
    exact sigma_operator F m ⟨α,x,0,ha,h1,hx,le_rfl⟩ u
  intro i hi t a j
  simp only [LinearMap.restrictScalars_apply,map_smul,sigma_matrix F m ha h1 he l hl hm hi]
  simp [factor]


open scoped ContDiff

/-- The trigonometric polynomial multiplying the nth power of r. -/
def row (W : Coeff (Space F m)) (n : ℕ) (x y : ℝ) :=
  ∑' k : ℤ, value F m (W n k) y * phase (k*x)

include b hz in
theorem row_finite (n : ℕ) (x y : ℝ) :
    row F m Z n x y = ∑ k ∈ WaveCoefficients.window n, value F m (Z n k) y * phase (k*x) := by
  apply tsum_eq_sum
  intro k hk
  have ht : Z n k = 0 := by
    by_contra hn
    exact hk (Finset.mem_Icc.mpr (abs_le.mp ((WaveKernel.row F he ha h1 l hl hm b hz n k).1
      hn).2.1))
  simp [value,ht,VerticalJet.rep_zero]

include b hz hp in
theorem row_real (n : ℕ) (x y : ℝ) : ((row F m Z n x y).re : ℂ) = row F m Z n x y := by
  apply Complex.conj_eq_iff_re.mp
  unfold row
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k => value F m (Z n k) y * phase (k*x)))
  apply tsum_congr
  intro k
  have hc := reality F m ha h1 he l hl hm b hz hp n (-k)
  rw [neg_neg] at hc
  simp [map_mul,← jet_apply,hc,phase,← Complex.exp_conj]

include b hz hp in
theorem row_odd (hv : WavePhase.Symmetric F v) (n : ℕ) (x y : ℝ) :
    row F m Z n (-x) (-y) = -row F m Z n x y := by
  unfold row
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => value F m (Z n k) (-y) * phase (k * -x)), ← tsum_neg]
  apply tsum_congr
  intro k
  have hc := congrArg (fun a => value F m a y) (central F m ha h1 he l hl hm b hz hp hv n k)
  rw [sigma_apply,neg_eq_iff_eq_neg] at hc
  simp only [Equiv.neg_apply,hc,Int.cast_neg,neg_mul,mul_neg,neg_neg]

theorem row_periodic (W : Coeff (Space F m)) (n : ℕ) (y : ℝ) :
    Function.Periodic (fun x => row F m W n x y) (2*Real.pi) := by
  intro x
  apply tsum_congr
  intro k
  have he : phase (k*(x+2*Real.pi)) = phase (k*x) := by
    unfold phase
    push_cast
    rw [show Complex.I * (k * ((x:ℂ)+2*Real.pi)) =
        Complex.I * (k*x) + k * (2*Real.pi*Complex.I) by ring,
      Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he]

include b hz hp in
theorem row_smooth {e : Space F 0} (hv : coord (both F) m 0 v = coord (both F) 0 0 e)
    (hE : WaveSpectrum.Leading F ha h1 l μ e) (hs : WavePhase.Symmetric F e) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => row F m Z n p.1 p.2) (univ ×ˢ both F) := by
  simp_rw [row_finite F m ha h1 he l hl hm b hz]
  apply ContDiffOn.sum
  intro k _
  have h := (WaveKernel.smooth F he ha h1 l hl hm b hv hz hp hE hs n k).1
  apply ContDiffOn.mul
  · exact h.comp contDiffOn_snd (fun _ hx => hx.2)
  exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_const.mul contDiffOn_fst))).cexp


include b hp in
/-- Proposition 3.18(a). Uniqueness is among all formal solutions with
the given first row, without imposing smoothness, symmetry or a Fourier
cutoff on competitors. -/
theorem formal_wave {e : Space F 0}
    (hE : WaveSpectrum.Leading F ha h1 l μ e) (hs : WavePhase.Symmetric F e) :
    ∃ u : Space F m, coord (both F) m 0 u = coord (both F) 0 0 e ∧
      WavePhase.Symmetric F u ∧ ‖u‖ ≤ WaveResolvent.costAll F ha h1 m ∧
      ∃ W : Coeff (Space F m),
        let sol := Formal l (WaveSpectrum.family F ha h1 m l μ) (forms F he ha h1 l hl m hm)
          (seed u (jet (both F) m u))
        sol W ∧ (∀ Y, sol Y → Y = W) ∧
        ∀ n, (∀ k, W n k ≠ 0 → 1 ≤ |k| ∧ |k| ≤ (n:ℤ) ∧ k % 2 = (n:ℤ) % 2) ∧
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => row F m W n p.1 p.2) (univ ×ˢ both F) ∧
          (∀ y, Function.Periodic (fun x => row F m W n x y) (2*Real.pi)) ∧
          ∀ x y, ((row F m W n x y).re : ℂ) = row F m W n x y ∧
            row F m W n (-x) (-y) = -row F m W n x y := by
  obtain ⟨u,hu,hsu,hb,W,hw,unique⟩ := WaveKernel.physical F he ha h1 l hl hm b hp hE hs
  refine ⟨u,hu,hsu,hb,W,hw,unique,fun n => ?_⟩
  exact ⟨fun k => (WaveKernel.row F he ha h1 l hl hm b hw n k).1,
    row_smooth F m ha h1 he l hl hm b hw hp hu hE hs n,
    row_periodic F m W n,fun x y =>
      ⟨row_real F m ha h1 he l hl hm b hw hp n x y,
       row_odd F m ha h1 he l hl hm b hw hp hsu n x y⟩⟩

end Recursion

end Gsqg.WaveSymmetry
