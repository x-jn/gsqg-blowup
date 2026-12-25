module

public import Gsqg.EarlyVelocity
public import Gsqg.EarlyLeibniz

@[expose] public section

/-!
# The integrated mixed-derivative identity for the early bootstrap

This module connects the differential equation for the perturbation
with the finite double sums and weights of (st:comm). The transport
relation at the highest order uses only derivatives along trajectories.
All coefficients of the drift, including the shear, are retained.
-/

noncomputable section
open Set Filter Topology MeasureTheory Module
namespace Gsqg.EarlyResidual
open EarlyKernel EarlyTensor EarlyCoordinates EarlyCommutation EarlyLeibniz
open EarlyCommutator EarlyHigher
open EarlyTransport (read_at)
variable {T s K L A B : ℝ} {u w : Domain T → ℝ} {V F : Domain T → Point}
    {χ r a c p : ℝ → ℝ} {m i j : ℕ}

def stretch (χ : ℝ → ℝ) (u : Domain T → ℝ) (i j : ℕ) (z : Domain T) :=
  ((i:ℝ)*2*χ z.1) * part u i j z

def shearTerm (r : ℝ → ℝ) (u : Domain T → ℝ) (i j : ℕ) (z : Domain T) :=
  ((j:ℝ)*r z.1) * part u (i+1) (j-1) z

/-- The unweighted source contains the stretching term. This term
cancels only when differentiating the final weight. -/
def raw (χ r : ℝ → ℝ) (u w : Domain T → ℝ) (V F : Domain T → Point)
    (i j : ℕ) (z : Domain T) :=
  0 - (stretch χ u i j z + shearTerm r u i j z +
    terms true u V i j z + terms false w F i j z)

theorem shear_step (hu : BddJet m K u) (hr : ContinuousOn r (Icc 0 T)) (h : i+j < m)
    (q : Fin 2) :
    Step q (shearTerm r u i j)
      (fun z => ((j:ℝ)*r z.1) * part u (i+1+ix q) (j-1+iy q) z) := by
  by_cases hz : j = 0
  · subst j
    unfold shearTerm
    simp only [Nat.cast_zero,zero_mul]
    exact Step.const q (0:ℝ)
  · exact (part_step hu (i := i+1) (j := j-1) (by omega) q).scale
      (A := fun t => (j:ℝ)*r t)
      (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hr))

theorem grad_linear (hu : BddJet m K u) (h : i+j < m)
    (z : Domain T) (b : ℝ) :
    grad u i j z (b,0) = b * part u (i+1) j z := by
  have heq : (b,(0:ℝ)) = b • e 0 := by simp [e]
  rw [heq,map_smul,smul_eq_mul]
  exact congrArg (b * ·) ((part_step hu h 0).eqn z)

theorem raw_step (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hv : BddJet m A V) (hf : BddJet m B F)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (h : i+j < m) (q : Fin 2) :
    Step q (raw χ r u w V F i j)
      (fun z => raw χ r u w V F (i+ix q) (j+iy q) z +
        grad u i j z (Dx (full χ r V) z (e q))) := by
  have ht := (part_step hu h q).scale (A := fun t => (i:ℝ)*2*χ t)
    (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hχ))
  have hs := shear_step hu hr h q
  have hc := terms_step (skip := true) hu hv h h (by simp) q
  have hq := terms_step (skip := false) hw hf h (by omega) (by omega) q
  refine ((Step.const q (0:ℝ)).sub (((ht.add hs).add hc).add hq)).congr ?_
  intro z
  have hfull := full_deriv (χ := χ) (r := r)
    (EarlySmooth.restrict_order (by omega : 1 ≤ m) hv) z.1 z.2
  have he : Dx (full χ r V) z = linear χ r z.1 + Dx V z := hfull.fderiv
  rw [he,add_apply,linear_eq,map_add]
  simp only [raw,stretch,shearTerm,drift,grad_linear hu h,Bool.false_eq_true,
    ite_true,ite_false]
  fin_cases q
  · norm_num [ix,iy,e]
    ring
  · by_cases hj : j = 0
    · subst j
      norm_num [ix,iy,e]
      ring
    · norm_num [ix,iy,e,Nat.sub_add_cancel (by omega : 1 ≤ j)]
      ring

def forcingTerm (w : Domain T → ℝ) (F : Domain T → Point) (z : Domain T) : ℝ :=
  -(Dx w z (F z))

theorem raw_zero :
    raw χ r u w V F 0 0 = forcingTerm w F := by
  funext z
  simp [raw,stretch,shearTerm,terms,sumTerms,forcingTerm,gradients,vvalues,values,
    Partials.mixed,Dx]

/-- The equation for the scalar implies the material identity at every
order through m, with no Eulerian derivative of the order-m tensor. -/
theorem raw_along (hs : 0 ≤ s) (hm : 1 ≤ m)
    (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hv : BddJet m A V) (hf : BddJet m B F)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hp : ∀ t : Time T, 0 < a t)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (hc : ∀ t : Time T, HasDerivWithinAt c (-(a t*r t)) (Icc 0 T) t)
    (h : Law s (full χ r V) u (forcingTerm w F))
    (hij : i+j ≤ m) :
    Along s (full χ r V) (part u i j) (raw χ r u w V F i j) := by
  have hv₁ := EarlySmooth.restrict_order hm hv
  obtain ⟨D,hD⟩ := full_regular hv₁ hχ hr
  have step {k l : ℕ} (hkl : k+l < m) (q : Fin 2)
      (H : Along s (full χ r V) (part u k l) (raw χ r u w V F k l)) :
      Along s (full χ r V) (part u (k+ix q) (l+iy q))
        (raw χ r u w V F (k+ix q) (l+iy q)) := by
    have hU := part_step hu hkl q
    have hR := raw_step hu hw hv hf hχ hr hkl q
    obtain ⟨_,_,h₁⟩ := hU.reg.bounded
    obtain ⟨_,_,h₂⟩ := hR.reg.bounded
    have hl := H.law hs h₁ (characteristics hv₁ hp ha hc)
    have hd := hl.raise hs h₁ h₂ hD (e q)
    have he : direction (e q) (part u k l) = part u (k+ix q) (l+iy q) :=
      funext hU.eqn
    have he' : comm (part u k l) (raw χ r u w V F k l) (full χ r V) (e q) =
        raw χ r u w V F (k+ix q) (l+iy q) := by
      funext z
      unfold EarlyCommutation.comm
      rw [hR.eqn]
      exact add_sub_cancel_right _ _
    rwa [he,he'] at hd
  have hy (l : ℕ) (hl : l ≤ m) :
      Along s (full χ r V) (part u 0 l) (raw χ r u w V F 0 l) := by
    induction l with
    | zero =>
      rw [raw_zero]
      exact h.along hs (EarlySmooth.restrict_order hm hu)
    | succ l ih => exact step (k := 0) (l := l) (by omega) 1 (ih (by omega))
  induction i with
  | zero => exact hy j (by omega)
  | succ i ih => exact step (k := i) (l := j) (by omega) 0 (ih (by omega))

theorem raw_continuous (hm : 1 ≤ m)
    (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hv : BddJet m A V) (hf : BddJet m B F)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hij : i+j ≤ m) : Continuous (raw χ r u w V F i j) := by
  have hv₁ := EarlySmooth.restrict_order hm hv
  obtain ⟨_,hD⟩ := full_regular hv₁ hχ hr
  have step {k l : ℕ} (hkl : k+l < m) (q : Fin 2) :
      Continuous (raw χ r u w V F (k+ix q) (l+iy q)) := by
    have h₁ := raw_step hu hw hv hf hχ hr hkl q
    have h₂ := part_step hu hkl q
    have hc : Continuous (fun z => Dx (raw χ r u w V F k l) z (e q)) :=
      h₁.reg.reg.deriv.cont.clm_apply continuous_const
    have hh : Continuous (fun z => grad u k l z (Dx (full χ r V) z (e q))) :=
      h₂.reg.reg.deriv.cont.clm_apply (hD.continuous.clm_apply continuous_const)
    have he := hc.sub hh
    apply he.congr
    intro z
    change Dx (raw χ r u w V F k l) z (e q) - grad u k l z (Dx (full χ r V) z (e q)) = _
    rw [h₁.eqn, add_sub_cancel_right]
  rcases i with _|i
  · rcases j with _|j
    · rw [raw_zero]
      exact (hw.deriv.cont.clm_apply hf.cont).neg
    · exact step (k := 0) (l := j) (by omega) 1
  · exact step (k := i) (l := j) (by omega) 0

def source (p r : ℝ → ℝ) (u w : Domain T → ℝ) (V F : Domain T → Point)
    (k : EarlyBootstrap.Jet m) (t : ℝ) (x : Point) : ℝ :=
  EarlyTransport.read
    (fun z : Domain T => term (p z.1) (r z.1) u w V F z.1 z.2 k) t x

theorem source_at (k : EarlyBootstrap.Jet m) (t : Time T) (x : Point) :
    source p r u w V F k t x = term (p t) (r t) u w V F t x k :=
  read_at _ t x

theorem source_eq (k : EarlyBootstrap.Jet m) (t : Time T) (x : Point) :
    term (p t) (r t) u w V F t x k =
      p t ^ k.val.1.val * (raw χ r u w V F k.val.1.val k.val.2.val (t,x) +
        stretch χ u k.val.1.val k.val.2.val (t,x)) := by
  unfold term EarlyCommutator.residual raw terms shearTerm part
  ring

theorem source_continuous (hm : 1 ≤ m)
    (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hv : BddJet m A V) (hf : BddJet m B F)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T))
    (k : EarlyBootstrap.Jet m) :
    Continuous (fun z : Domain T => term (p z.1) (r z.1) u w V F z.1 z.2 k) := by
  have hR := raw_continuous hm hu hw hv hf hχ hr k.property
  have hW : Continuous (part u k.val.1.val k.val.2.val) :=
    (EarlyRestart.mixed_bdd (i := k.val.1.val) (j := k.val.2.val) (n := 0)
      hu (by simpa using k.property)).cont
  simp_rw [source_eq (χ := χ)]
  exact ((continuousOn_iff_continuous_domRestrict.mp hp).comp continuous_fst |>.pow _).mul
    (hR.add ((continuous_const.mul
      ((continuousOn_iff_continuous_domRestrict.mp hχ).comp continuous_fst)).mul hW))

theorem weight_derivative (i : ℕ) (t : Time T)
    (hp : HasDerivWithinAt p (2*χ t*p t) (Icc 0 T) t) :
    HasDerivWithinAt (fun r => p r ^ i)
      (p t ^ i * ((i:ℝ)*2*χ t)) (Icc 0 T) t := by
  apply (hp.pow i).congr_deriv
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ_sub_one,pow_succ]
    ring

/-- The integrated identity supplied to the weighted estimation lemma. -/
theorem transported (hs : 0 ≤ s) (hm : 1 ≤ m)
    (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hv : BddJet m A V) (hf : BddJet m B F)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hpos : ∀ t : Time T, 0 < a t)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (hc : ∀ t : Time T, HasDerivWithinAt c (-(a t*r t)) (Icc 0 T) t)
    (hp : ∀ t : Time T, HasDerivWithinAt p (2*χ t*p t) (Icc 0 T) t)
    (h : Law s (full χ r V) u (forcingTerm w F)) :
    EarlyBootstrap.TransportedJet p (EarlyRestart.D m u) (source p r u w V F) s T := by
  intro k t ht x
  let t₀ : Time T := ⟨t,hs.trans ht.1,ht.2⟩
  obtain ⟨X,hX,hx⟩ := characteristics (EarlySmooth.restrict_order hm hv) hpos ha hc t₀ x
  have hcP : ContinuousOn p (Icc 0 T) := fun u hu => (hp ⟨u,hu⟩).continuousWithinAt
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc (hs.trans ht.1) le_rfl
  have hR : ContinuousOn (fun y => source p r u w V F k y (X y)) (Icc t T) :=
    (read_along (source_continuous hm hu hw hv hf hχ hr hcP k) hX).mono hsub
  refine ⟨X,hx,hR.intervalIntegrable_of_Icc ht.2,?_⟩
  let i := k.val.1.val
  let j := k.val.2.val
  let G := fun y => p y ^ i * EarlyTransport.read (part u i j) y (X y)
  have hA := raw_along hs hm hu hw hv hf hχ hr hpos ha hc h k.property X hX
  have hd (y : ℝ) (hy : y ∈ Icc t T) :
      HasDerivWithinAt G (source p r u w V F k y (X y)) (Icc t T) y := by
    let z : Time T := ⟨y,hsub hy⟩
    have h₁ := (hA z (ht.1.trans hy.1)).mono (Icc_subset_Icc ht.1 le_rfl)
    have h₂ := (weight_derivative i z (hp z)).mono hsub
    apply (h₂.mul h₁).congr_deriv
    show _ = source p r u w V F k z (X z)
    rw [source_at,source_eq (χ := χ),read_at _ z]
    unfold stretch
    ring
  have hI := integrate ht.2 hd hR
  have he (y : Time T) : G y = p y ^ i * EarlyRestart.D m u k y (X y) := by
    unfold G
    rw [read_at _ y,EarlyRestart.D_at]
    rfl
  have hT : T ∈ Icc 0 T := right_mem_Icc.mpr (t₀.property.1.trans t₀.property.2)
  rw [he ⟨T,hT⟩,he t₀,hx] at hI
  rw [hI,sub_sub_cancel]

section Perturbation
open EarlyContinuation EarlyVelocity EarlyUnique
variable {g : Point → Point} {ν : ℝ → ℝ} {E E₁ : Domain T → Point} {M : ℝ}

/-- Lift the physical scalar equation into the unweighted transport form.
This does not impose a full-domain evolution outside the suffix. -/
theorem law_total (h : On (rhs g ν χ r E) s T u) :
    Law s (full χ r (velocity (scaled (fun t => ν t) g) E u)) u (fun _ => 0) := by
  intro t ht x
  rw [scaled_velocity,full,add_comm (drift χ r t x),zero_sub]
  exact h t ⟨ht,t.property.2⟩ x

/-- Subtract two solutions with a common coarse field. The additional
forcing uses the velocity of u and the perturbing exterior field. -/
theorem law_difference (hm : 1 ≤ m) (hu : BddJet m K u) (hw : BddJet (m+1) L w)
    (hk : GoodKernel (S := T) M (scaled (fun t => ν t) g))
    (h : On (rhs g ν χ r (E+E₁)) s T (u+w))
    (hb : On (rhs g ν χ r E) s T w) :
    Law s (full χ r (velocity (scaled (fun t => ν t) g) (E+E₁) (u+w))) u
      (forcingTerm w (velocity (scaled (fun t => ν t) g) E₁ u)) := by
  let k : Time T → Point → Point := scaled (fun t => ν t) g
  let v := full χ r (velocity k (E+E₁) (u+w))
  let b := full χ r (velocity k E w)
  have hsplit (p : Domain T) : v p = b p + velocity k E₁ u p := by
    unfold v b full
    rw [velocity_split hk hu (EarlySmooth.restrict_order (by omega : m ≤ m+1) hw)]
    simp only [velocity,Pi.add_apply]
    abel
  intro t ht x
  have h₀ := (law_total h t ht x).sub (law_total hb t ht x)
  have hd : Dx (u+w) (t,x) = Dx u (t,x) + Dx w (t,x) :=
    ((EarlySmooth.restrict_order hm hu).has t x).add
      ((EarlySmooth.restrict_order (by omega : 1 ≤ m+1) hw).has t x) |>.fderiv
  have he : ∀ y, EarlyTransport.read (u+w) y x - EarlyTransport.read w y x =
      EarlyTransport.read u y x := by
    intro y
    by_cases hy : y ∈ Icc 0 T <;> simp [EarlyTransport.read,hy]
  simp only [Pi.sub_def,he] at h₀
  apply h₀.congr_deriv
  change 0 - Dx (u+w) (t,x) (v (t,x)) - (0 - Dx w (t,x) (b (t,x))) =
    -(Dx w (t,x) (velocity k E₁ u (t,x))) - Dx u (t,x) (v (t,x))
  rw [hd,hsplit,add_apply,map_add,map_add]
  abel


/-- Replacing the exterior field by its cutoff is harmless for the
background if the cutoff is one wherever the gradient is nonzero. -/
theorem cutoff_background {η : Point → ℝ}
    (h : On (rhs g ν χ r E) s T w)
    (hsupp : ∀ t : Time T, s ≤ t.val → ∀ x, Dx w (t,x) ≠ 0 → η x = 1) :
    On (rhs g ν χ r (fun z => η z.2 • E z)) s T w := by
  intro t ht x
  apply (h t ht x).congr_deriv
  change -(Dx w (t,x) (_ + E (t,x) + drift χ r t x)) =
    -(Dx w (t,x) (_ + η x • E (t,x) + drift χ r t x))
  by_cases hz : Dx w (t,x) = 0
  · simp [hz]
  · rw [hsupp t ht.1 x hz,one_smul]

/-- The horizontal derivative weight determined by the moving frame. -/
theorem weight_ratio (hpos : ∀ t : Time T, 0 < a t)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (t : Time T) :
    HasDerivWithinAt (fun r => a T / a r) (2*χ t*(a T / a t)) (Icc 0 T) t := by
  have h₀ := (hpos t).ne'
  have hd := (hasDerivWithinAt_const t.val (Icc 0 T) (a T)).div (ha t) h₀
  convert hd using 1
  field_simp
  ring

end Perturbation

end Gsqg.EarlyResidual
