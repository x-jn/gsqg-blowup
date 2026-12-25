module

public import Gsqg.FirstPeriodize
public import Gsqg.LevelVelocity
public import Gsqg.EarlyTensor
public import Gsqg.Quotient

@[expose] public section

/-!
# Transport of the first strip across the periodic seam

For Proposition 5.13(i) we work on closed time sets. The sole velocity
comparison needed in passing from the plane to the physical torus is on
the active vertical bands. At the seam and away from the bands the
gradient vanishes.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff
namespace Gsqg.FirstTransport

open FirstPeriodize (lift chart offset n centered)
open LevelVelocity (slice transport Kd)
open LevelGraph (cylinder bands W)
open EarlyKernel (Domain)
open EarlyTensor (BddJet)

section Bounds

variable {T δ : ℝ}

theorem bounded {E : Type*} [NormedAddCommGroup E] (g : Domain T → E)
    (hc : Continuous g) (hp : ∀ t, Periodic (fun x => g (t,x))) :
    ∃ K : ℝ, ∀ z, ‖g z‖ ≤ K := by
  have hs : IsCompact ((univ : Set (Icc (0:ℝ) T)) ×ˢ cell) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K,?_⟩
  rintro ⟨t,z⟩
  obtain ⟨k,hk⟩ := Plateau.reduce_to_cell z
  have he : g (t,z) = g (t,z-lattice k) := by
    simpa only [sub_add_cancel] using hp t (z-lattice k) k
  rw [he]
  exact hK (t,z-lattice k) ⟨trivial,hk⟩

/-- A compactness bound for the first complete space jet. The time
endpoints require the relative differential in the product cylinder. -/
theorem bddJet {W : Path} (hT : 0 < T)
    (hw : ContDiffOn ℝ 1 (Function.uncurry W) (Icc 0 T ×ˢ univ))
    (hp : ∀ t ∈ Icc 0 T, Periodic (W t)) :
    ∃ K, BddJet 1 K (fun p : Domain T => W p.1 p.2) := by
  let I := Icc 0 T ×ˢ (univ : Set Point)
  let A : Domain T → ℝ × Point := fun p => (p.1,p.2)
  let B : Point →L[ℝ] ℝ × Point := (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Point)
  let D := fun p : Domain T => fderiv ℝ (W p.1) p.2
  have hc : Continuous A := by unfold A; fun_prop
  have hm : ∀ p : Domain T, A p ∈ I := fun p => ⟨p.1.property,trivial⟩
  have hs : UniqueDiffOn ℝ I := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hf (p : Domain T) : HasFDerivAt (W p.1)
      ((fderivWithin ℝ (Function.uncurry W) I (A p)).comp B) p.2 :=
    (hw.differentiableOn one_ne_zero (A p) (hm p)).hasFDerivWithinAt.comp_hasFDerivAt
      (t := I) p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1.val p.2).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) p.2)) (Eventually.of_forall fun _ => ⟨p.1.property,trivial⟩)
  have hD : Continuous D := by
    have h := ((hw.continuousOn_fderivWithin hs le_rfl).comp_continuous hc hm).clm_comp
      (continuous_const (y := B))
    exact h.congr (fun p => (hf p).fderiv.symm)
  have hv : Continuous (fun p : Domain T => W p.1 p.2) :=
    hw.continuousOn.comp_continuous hc hm
  obtain ⟨M,hM⟩ := bounded D hD (fun t => Quotient.periodic_fderiv (hp t t.property))
  obtain ⟨L,hL⟩ := bounded _ hv (fun t => hp t t.property)
  exact ⟨max L M,hv,fun p => le_max_of_le_left (hL p),
    fun t z => (hf (t,z)).differentiableAt,hD,fun p => le_max_of_le_right (hM p),by simp⟩

/-- The vertical margins in the level estimates imply that the whole
support of the spatial differential lies in the safe bands. -/
theorem support {w : Field} (hd : 0 < δ) (hu : δ ≤ 1)
    (hw : ∀ z : Point, (|z.2| ≤ 86/100 → w z = 1) ∧ (114/100 ≤ |z.2| → w z = 0))
    (z : Point) (hc : z ∈ cell) (hg : fderiv ℝ (lift δ w) z ≠ 0) :
    17/20*δ ≤ |z.2| ∧ |z.2| ≤ 23/20*δ := by
  have hz : ∀ u : Point, 6/5 ≤ |u.2| → w u = 0 :=
    fun u h => (hw u).2 (by linarith)
  have hx : |z.2 - 2*π*(0:ℤ)| ≤ π := by
    simpa using abs_le.mpr (show -π ≤ z.2 ∧ z.2 ≤ π from ⟨hc.1.2,hc.2.2⟩)
  have h := FirstPeriodize.lift_local hd hu hz hx
  have hv : |(chart δ 0 z).2| = |z.2|/δ := by
    simp [FirstPeriodize.chart_abs hd]
  have ht : Continuous (fun u => |(chart δ 0 u).2|) := by unfold chart; fun_prop
  have hne (c : ℝ) (he : lift δ w =ᶠ[𝓝 z] fun _ => c) : False := by
    apply hg
    rw [he.fderiv_eq]
    exact fderiv_const_apply c
  constructor
  · by_contra! hlt
    have hp : |(chart δ 0 z).2| < 86/100 := by rw [hv,div_lt_iff₀ hd]; linarith
    exact hne 1 (h.trans ((ht.continuousAt.eventually (gt_mem_nhds hp)).mono fun u h =>
      (hw _).1 h.le))
  · by_contra! hlt
    have hp : 114/100 < |(chart δ 0 z).2| := by rw [hv,lt_div_iff₀ hd]; linarith
    exact hne 0 (h.trans ((ht.continuousAt.eventually (lt_mem_nhds hp)).mono fun u h =>
      (hw _).2 h.le))

end Bounds

section Dilation
variable {δ : ℝ} {I : Set ℝ} {w : Path}
    (hd : 0 < δ) (hu : δ ≤ 1)
    (hz : ∀ t ∈ I, ∀ z : Point, 6/5 ≤ |z.2| → w t z = 0)

include hd hu hz in
/-- Simultaneous chart around time and space, with one-sided time
neighbourhoods at both endpoints. -/
theorem joint {m : ℕ∞ω} (hc : ContDiffOn ℝ m (Function.uncurry w) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (fun t => lift δ (w t))) (I ×ˢ univ) := by
  rintro ⟨t,z⟩ h
  let k := n z
  let B : ℝ × Point → ℝ × Point := fun p => (p.1,chart δ k p.2)
  have hb : ContDiff ℝ m B := by unfold B chart; fun_prop
  have hs : MapsTo B (I ×ˢ univ) (I ×ˢ univ) := fun _ hp => ⟨hp.1,trivial⟩
  apply ((hc.comp hb.contDiffOn hs) (t,z) h).congr_of_eventuallyEq_of_mem _ h
  have h0 : |z.2-2*π*k| < 2*π-6/5*δ :=
    (centered z).trans_lt (by linarith [Real.pi_gt_three])
  have hf : Continuous (fun p : ℝ × Point => |p.2.2-2*π*k|) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (hf.continuousAt.eventually (gt_mem_nhds h0)),self_mem_nhdsWithin] with p hp hm
  exact FirstPeriodize.lift_chart hd hu (hz p.1 hm.1) hp

theorem gradient {g : Field} {z : Point} {k : ℤ} (hd : 0 < δ) (hu : δ ≤ 1)
    (hw : ∀ u : Point, 6/5 ≤ |u.2| → g u = 0)
    (hs : DifferentiableAt ℝ g (chart δ k z))
    (hc : |z.2-2*π*k| ≤ π) (v : Point) :
    fderiv ℝ (lift δ g) z v = fderiv ℝ g (chart δ k z) (δ⁻¹ • v) := by
  have h : HasFDerivAt (chart δ k) (δ⁻¹ • ContinuousLinearMap.id ℝ Point) z :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (offset k)).const_smul δ⁻¹
  have hr := (hs.hasFDerivAt.comp z h).congr_of_eventuallyEq
    (FirstPeriodize.lift_local hd hu hw hc)
  rw [hr.fderiv]
  rfl

include hd hu hz in
theorem equation {t : ℝ} (ht : t ∈ I) (v : Point → Point) (hv : Periodic v)
    (hs : Differentiable ℝ (w t))
    (he : ∀ x : Point, |x.2| ≤ (2*π/δ)/2 →
      HasDerivWithinAt (fun r => w r x) (-(fderiv ℝ (w t) x (δ⁻¹ • v (δ • x)))) I t)
    (z : Point) : HasDerivWithinAt (fun r => lift δ (w r) z)
      (-(fderiv ℝ (lift δ (w t)) z (v z))) I t := by
  have hc : |(chart δ (n z) z).2| ≤ (2*π/δ)/2 := by
    rw [FirstPeriodize.chart_abs hd]
    exact (div_le_div_of_nonneg_right (centered z) hd.le).trans_eq (by ring)
  have hp : v (δ • chart δ (n z) z) = v z := by
    rw [chart,smul_inv_smul₀ hd.ne']
    have h : lattice (0,n z) = offset (n z) := by simp [lattice,offset]
    rw [← hv (z-offset (n z)) (0,n z),h,sub_add_cancel]
  have hw := he _ hc
  rw [hp] at hw
  rw [gradient hd hu (hz t ht) (hs _) (centered z)]
  exact hw

end Dilation

section Level

variable {I : Set ℝ} {w : LevelGraph.Point → ℝ}

theorem slice_joint {m : ℕ∞ω} (hc : ContDiffOn ℝ m w (cylinder I)) :
    ContDiffOn ℝ m (Function.uncurry (slice w)) (I ×ˢ univ) :=
  hc.comp ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ h => ⟨⟨h.1,trivial⟩,trivial⟩)

theorem slice_derivative (hc : ContDiffOn ℝ 1 w (cylinder I))
    (hi : UniqueDiffOn ℝ I) {t : ℝ} (ht : t ∈ I) (z v : Point)
    (he : transport I w 0 0 v t z.1 z.2 = 0) :
    HasDerivWithinAt (fun s => slice w s z) (-(fderiv ℝ (slice w t) z v)) I t := by
  let D := fderivWithin ℝ w (cylinder I) ((t,z.1),z.2)
  have hd := (hc.differentiableOn one_ne_zero ((t,z.1),z.2)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have htime : HasDerivWithinAt (fun s => slice w s z) (D ((1,0),0)) I t :=
    hd.comp_hasDerivWithinAt (t := cylinder I) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t z.1)).prodMk
        (hasDerivAt_const t z.2)).hasDerivWithinAt) (fun _ h => ⟨⟨h,trivial⟩,trivial⟩)
  have hspace : HasFDerivAt (slice w t)
      (D.comp (((0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
    hd.comp_hasFDerivAt (t := cylinder I) z
      (((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      (Eventually.of_forall fun _ => ⟨⟨ht,trivial⟩,trivial⟩)
  rw [LevelVelocity.transport_differential hc hi ht] at he
  simp only [mul_zero,zero_mul,add_zero,zero_add] at he
  have heq : (((1,v.1),v.2) : LevelGraph.Point) = ((1,0),0) + ((0,v.1),v.2) := by simp
  rw [heq,map_add] at he
  rw [hspace.fderiv]
  exact htime.congr_deriv (eq_neg_of_add_eq_zero_left he)

end Level

section First

variable {δ l α d : ℝ} {B : Weighted.Front} {I : Set ℝ}
  {Z : LevelGraph.Point → ℝ} {Ψ : ℝ → Field}

def plane (B : Weighted.Front) (l : ℝ) (Z : LevelGraph.Point → ℝ) : Path :=
  slice (W (Weighted.p B) (fun _ => l) Z)

def first (B : Weighted.Front) (l δ : ℝ) (Z : LevelGraph.Point → ℝ) : Path :=
  fun t => lift δ (plane B l Z t)

structure Shape (δ : ℝ) (I : Set ℝ) (u : Path) : Prop where
  reg : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ)
  periodic : ∀ t ∈ I, Periodic (u t)
  even : ∀ t ∈ I, ∀ z, u t (-z) = u t z
  range : ∀ t ∈ I, ∀ z, u t z ∈ Icc (0:ℝ) 1
  one : ∀ t ∈ I, ∀ z : Point, |z.2| ≤ 3/4*δ → u t z = 1
  zero : ∀ t ∈ I, ∀ z : Point, |z.2| ≤ π → 5/4*δ ≤ |z.2| → u t z = 0
  active : ∀ t ∈ I, ∀ z ∈ cell, fderiv ℝ (u t) z ≠ 0 →
    17/20*δ ≤ |z.2| ∧ |z.2| ≤ 23/20*δ

variable (A : LevelGraph.Admissible B.ε I (Weighted.p B) Z)
  (hi : UniqueDiffOn ℝ I)
  (ho : ∀ t ∈ I, ∀ x, ∀ y ∈ bands B.ε, Z ((t,-x),-y) = -Z ((t,x),y))
  (hp : ∀ t ∈ I, ∀ x, ∀ y ∈ bands B.ε, Z ((t,x+l*(2*π/δ)),y) = Z ((t,x),y))

include A hp in
theorem plane_period {t : ℝ} (ht : t ∈ I) (X Y : ℝ) :
    plane B l Z t (X+2*π/δ,Y) = plane B l Z t (X,Y) := by
  unfold plane slice
  rw [LevelGraph.W_eq_profile,LevelGraph.W_eq_profile]
  unfold MovingJoin.profile
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ bands B.ε
  · simp only [indicator,mem_ofPred_eq,mul_add,hp t ht _ y hy]
  simp [indicator,A.support_bands hy]

include A hi ho in
theorem plane_bounds (l : ℝ) {t : ℝ} (ht : t ∈ I) (z : Point) :
    plane B l Z t z ∈ Icc (0:ℝ) 1 ∧
    (|z.2| ≤ 86/100 → plane B l Z t z = 1) ∧
    (114/100 ≤ |z.2| → plane B l Z t z = 0) :=
  A.W_bounds (lam := fun _ => l) hi ht z.1 z.2 (ho t ht)
    (fun y hy => (LevelVelocity.positive_p B y hy).symm ▸ sq_nonneg _)
    (LevelVelocity.mass_p B)

include A hi ho in
theorem plane_zero (l : ℝ) (t : ℝ) (ht : t ∈ I) (z : Point) (hz : 6/5 ≤ |z.2|) :
    plane B l Z t z = 0 :=
  (plane_bounds A hi ho l ht z).2.2 (by linarith)

include A hi in
theorem level_regular (l : ℝ) :
    ContDiffOn ℝ 1 (W (Weighted.p B) (fun _ => l) Z) (cylinder I) := by
  simpa using A.W_smooth hi 0 (contDiffOn_const (c := l))
    (LevelVelocity.smooth_p B) (by simpa using A.smooth)

include A hi ho hp in
theorem shape (hd : 0 < δ) (hu : δ ≤ 1) : Shape δ I (first B l δ Z) := by
  have hz := plane_zero A hi ho l
  have hw (t : ℝ) (ht : t ∈ I) (z : Point) :
      plane B l Z t z ∈ Icc (0:ℝ) 1 ∧
      (|z.2| ≤ 3/4 → plane B l Z t z = 1) ∧
      (6/5 ≤ |z.2| → plane B l Z t z = 0) :=
    ⟨(plane_bounds A hi ho l ht z).1,fun h => (plane_bounds A hi ho l ht z).2.1
      (by linarith),hz t ht z⟩
  exact ⟨joint hd hu hz (slice_joint (level_regular A hi l)),
    fun _ ht => FirstPeriodize.periodic hd hu (hz _ ht) (plane_period A hp ht),
    fun _ ht => FirstPeriodize.even hd hu (hz _ ht) (fun z =>
      A.W_even (lam := fun _ => l) hi ht z.1 z.2 (ho _ ht)),
    fun _ ht _ => (hw _ ht _).1,
    fun _ ht => FirstPeriodize.one hd hu (hw _ ht),
    fun _ ht => FirstPeriodize.zero hd hu (hw _ ht),
    fun _ ht => support hd hu (fun z => (plane_bounds A hi ho l ht z).2)⟩

open LevelVelocity (Gd)
open GevreyBump (ρ)

include A hi ho in
/-- The transition-band graph equation gives transport by the actual
physical velocity. No value of the analytic stream off the bands is used.
The factor δ⁻¹ converts physical velocity into strip coordinates. -/
theorem level (hd : 0 < δ) (hu : δ ≤ 1) (hα : 0 < α) (ha : α < 1)
    (hd' : 0 < d) (hl : 0 < l) (hc : IsClosed I)
    (hΨ : ∀ t ∈ I, ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ (Ψ t) (X,Y))
    (hlev : ∀ t ∈ I, ∀ x, ∀ y ∈ bands B.ε, HasDerivWithinAt (fun s => Z ((s,x),y))
      (l * deriv (LevelGraph.bracket (Gd ρ α d) (Weighted.p B)
        (fun _ => l) Z 1 0 (Ψ t) t y) x) I t)
    {t : ℝ} (ht : t ∈ I) (v : Point → Point) (hv : Periodic v)
    (hmatch : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      δ⁻¹ • v (δ • z) = Kd ρ α d (plane B l Z t) z + MatrixContinuity.rotatedGradient (Ψ t) z)
    (z : Point) :
    HasDerivWithinAt (fun r => first B l δ Z r z)
      (-(fderiv ℝ (first B l δ Z t) z (v z))) I t := by
  obtain ⟨hw,hv'⟩ := LevelVelocity.level (ν := fun _ => 1) (χ := fun _ => 0)
    (β := fun _ => 0) (lam := fun _ => l) GevreyBump.cutoff hα ha hd' A hi hc
    contDiffOn_const (fun t _ => by simpa using hasDerivWithinAt_const t I l)
    (fun _ _ => hl.ne') hΨ hlev
  apply equation hd hu (plane_zero A hi ho l) ht v hv
    ((LevelVelocity.slice_smooth hw ht).differentiable one_ne_zero) _ z
  intro u _
  apply slice_derivative hw hi ht
  let a := Kd ρ α d (plane B l Z t) u
  let b := δ⁻¹ • v (δ • u)
  have h := hv' t ht u.1 u.2 (b-a) (fun hlo hhi => by
    change δ⁻¹ • v (δ • u) - a = _
    rw [hmatch u hlo hhi,add_comm,add_sub_cancel_right])
  change transport I _ 0 0 ((1:ℝ) • a + (b-a)) t u.1 u.2 = 0 at h
  rw [one_smul,show a+(b-a) = b by abel] at h
  exact h

end First

section Period
open FirstPeriodize (extend)

variable {δ : ℝ} {w : Field} {u : Path} {I : Set ℝ}

/-- The two periods are exactly 2π/δ in the large strip coordinates. -/
theorem periodic_extension (hd : 0 < δ) (hp : Periodic (lift δ w))
    (z : Point) (k : Mode) :
    extend δ w (z + (2*π/δ*k.1,2*π/δ*k.2)) = extend δ w z := by
  have h : δ • ((2*π/δ*k.1,2*π/δ*k.2) : Point) = lattice k := by
    ext <;> simp [lattice] <;> field_simp
  rw [extend,smul_add,h,hp]
  rfl

theorem smooth_extension {m : ℕ∞ω} (hs : ContDiff ℝ m (lift δ w)) :
    ContDiff ℝ m (extend δ w) :=
  hs.comp (show ContDiff ℝ m (fun z : Point => δ • z) by fun_prop)

theorem joint_extension {m : ℕ∞ω}
    (hc : ContDiffOn ℝ m (Function.uncurry (fun t => lift δ (u t))) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (fun t => extend δ (u t))) (I ×ˢ univ) :=
  hc.comp (show ContDiffOn ℝ m (fun p : ℝ × Point => (p.1,δ • p.2)) (I ×ˢ univ) by fun_prop)
    (fun _ h => ⟨h.1,trivial⟩)

/-- Equation (st:Wper) holds on the full double-periodic plane. -/
theorem extended_equation (hd : 0 < δ) {t : ℝ} (v : Point → Point)
    (hs : Differentiable ℝ (lift δ (u t)))
    (h : ∀ z : Point, HasDerivWithinAt (fun r => lift δ (u r) z)
      (-(fderiv ℝ (lift δ (u t)) z (v z))) I t) (z : Point) :
    HasDerivWithinAt (fun r => extend δ (u r) z)
      (-(fderiv ℝ (extend δ (u t)) z (δ⁻¹ • v (δ • z)))) I t := by
  have hc : HasFDerivAt (fun z : Point => δ • z) (δ • ContinuousLinearMap.id ℝ Point) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_smul δ
  have he : HasFDerivAt (extend δ (u t))
      ((fderiv ℝ (lift δ (u t)) (δ • z)).comp (δ • ContinuousLinearMap.id ℝ Point)) z :=
    (hs (δ • z)).hasFDerivAt.comp z hc
  have heq : (δ • ContinuousLinearMap.id ℝ Point) (δ⁻¹ • v (δ • z)) = v (δ • z) :=
    smul_inv_smul₀ hd.ne' _
  rw [he.fderiv,ContinuousLinearMap.comp_apply,heq]
  exact h _

end Period

end Gsqg.FirstTransport
