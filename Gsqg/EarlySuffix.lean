module

public import Gsqg.EarlyResidual
public import Gsqg.EarlyMass
public import Gsqg.EarlyVertical

@[expose] public section

/-!
# Closed suffix estimates in Lemma 5.10

The restart criterion requires estimates which hold uniformly for every
suffix solution. We restrict the equation to that suffix before applying
the vertical displacement bound. In particular neither the velocity
bound nor the commuted equation uses values of the chosen extension to
the left of its initial point.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.EarlySuffix
open EarlyKernel EarlyTensor EarlyCoordinates EarlyContinuation EarlyVertical
open EarlyVelocity EarlyMass EarlyRestart EarlyExistence EarlyResidual
open EarlyTransport (read_at)
open EarlyHigher (Time)
open EarlyChain (Original)

variable {T K L A M C Z ε : ℝ} {n : ℕ} {s : Time T} {g : Point → Point}
    {w b : Domain T → ℝ} {V F : Domain T → Point} {f : Point → ℝ}
    {ν χ r lam : ℝ → ℝ}

/-- Bounds on the scalar projected from the terminal graph. -/
def EndProfile (f : Point → ℝ) : Prop :=
  ∀ x, f x ∈ Icc (0:ℝ) 1 ∧ (|x.2| ≤ 86/100 → f x = 1) ∧
    (114/100 ≤ |x.2| → f x = 0)

theorem slab (s : Time T) : Slab T s.val (T-s.val) :=
  ⟨s.property.1,sub_nonneg.mpr s.property.2,le_of_eq (add_sub_cancel _ _)⟩

theorem restricted (h : On (rhs g ν χ r V) s.val T w) :
    Original g (shift s ν) (shift s χ) (shift s r)
      ((slab s).restrict V) ((slab s).restrict w) := by
  intro t x
  let J := slab s
  have hd : HasDerivWithinAt (fun y => s.val+y) 1 (Icc 0 (T-s.val)) t :=
    (hasDerivWithinAt_id t.val (Icc _ _)).const_add _
  have hm : MapsTo (fun y => s.val+y) (Icc 0 (T-s.val)) (Icc s.val T) := by
    intro y hy
    exact ⟨le_add_of_nonneg_right hy.1,(J.time ⟨y,hy⟩).property.2⟩
  have hh := (h (J.time t) (hm t.property) x).comp t.val hd hm
  rw [mul_one] at hh
  refine hh.congr_of_mem ?_ t.property
  intro u hu
  let r' : Time (T-s.val) := ⟨u,hu⟩
  change EarlyTransport.read (J.restrict w) r' x = EarlyTransport.read w (J.time r') x
  rw [read_at _ r',read_at _ (J.time r')]
  rfl

theorem strip_unit (h : Strip (5/4) C g) : StripBound g C := by
  intro u hu hs x
  have hb : ∀ y, |u y| ≤ 1 := by simpa only [Real.norm_eq_abs] using hu
  exact (h u 1 zero_le_one hb
    (fun y hy => Classical.byContradiction fun he => hy.not_ge (hs y he)) x).trans_eq (mul_one _)

theorem shifted_speed (s : Time T) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hν : ContinuousOn ν (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ ν t)
    (hi : (∫ y in (0:ℝ)..T, ν y) ≤ Z) (hsmall : Z*C + T*ε ≤ 1/100) :
    (∫ y in (0:ℝ)..(T-s.val), shift s ν y) * C + (T-s.val)*ε ≤ 1/100 := by
  unfold shift
  rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
  exact (add_le_add (mul_le_mul_of_nonneg_right (EarlyMass.Data.mass_tail s hν hn hi) hC)
    (mul_le_mul_of_nonneg_right (sub_le_self _ s.property.1) hε)).trans hsmall

/-- On a suffix, the shear and the kernel are simply restrictions of the
ones chosen globally. Bounds for the physical velocity only require the
strip mass, not the whole-plane mass. -/
theorem tail_profile (hm : 1 ≤ n)
    (hp : ∀ t : Time T, 0 < lam t)
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hr : ContinuousOn r (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ ν t) (hi : (∫ y in (0:ℝ)..T, ν y) ≤ Z)
    (hk : GoodKernel (S := T) M (kernel g lam (shear T lam r) ν))
    (hg : Strip (5/4) C g) (hC : 0 ≤ C)
    (hv : BddJet n ε V) (hε : 0 ≤ ε) (hsmall : Z*C + T*ε ≤ 1/100)
    (hf : EndProfile f) (hw : Tail n (rhs g ν χ r V) f s w) :
    ∀ t : Time T, s.val ≤ t.val → Profile w t (85/100) (115/100) := by
  let J := slab s
  have hl : ContinuousOn lam (Icc 0 T) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  have hshift : Continuous (fun y => s.val+y) := continuous_const.add continuous_id
  have hν' : ContinuousOn (shift s ν) (Icc 0 (T-s.val)) :=
    hν.comp hshift.continuousOn (fun t ht => (J.time ⟨t,ht⟩).property)
  have ht : Profile (J.restrict w) ⟨T-s.val,right_mem_Icc.mpr J.length⟩
      (86/100) (114/100) := by
    intro x
    have he : J.time ⟨T-s.val,right_mem_Icc.mpr J.length⟩ =
        ⟨T,right_mem_Icc.mpr (s.property.1.trans s.property.2)⟩ :=
      Subtype.ext (add_sub_cancel _ _)
    simp only [Slab.restrict,he,hw.terminal]
    exact hf x
  obtain ⟨_,hw'⟩ := hw.bounded
  have hP := physical_profile (a := shift s lam) (c := shift s (shear T lam r))
    (g := g) (ν := shift s ν) (χ := shift s χ) (r := shift s r) J.length
    (fun t => hp (J.time t))
    (shift_deriv J (b := fun t => -2*χ t*lam t) ha)
    (shift_deriv J (b := fun t => -(lam t*r t)) (shear_deriv hl hr))
    (J.kernel hk) (J.bound (EarlySmooth.restrict_order hm hv))
    (J.bound (EarlySmooth.restrict_order hm hw')) (restricted hw.equation) ht
    (strip_unit hg) hC (fun t => hn _ (J.time t).property) hν' hε
    (fun p => (norm_snd_le _).trans ((J.bound hv).bound p))
    (shifted_speed s hC hε hν hn hi hsmall)
  intro t hst
  let q : Time (T-s.val) := ⟨t.val-s.val, sub_nonneg.mpr hst,
    sub_le_sub_right t.property.2 s.val⟩
  have he : J.time q = t := Subtype.ext (add_sub_cancel _ _)
  intro x
  have hh := hP q x
  simp only [Slab.restrict,he] at hh
  exact hh

section Uniform
open Partials
variable {d : EarlyMass.Data} {Q E a J : ℝ} {P : ℝ → ℝ}

/-- A mixed-derivative bound on the terminal discrepancy. -/
def EndError (n : ℕ) (J : ℝ) (f : Point → ℝ) (b : Domain T → ℝ) : Prop :=
  ∀ (t : Time T), t.val = T → ∀ i j : ℕ, i+j ≤ n → ∀ x,
    |mixed i j (fun y => f y - b (t,y)) x| ≤ J

theorem terminal (hw : Tail n (rhs g ν χ r V) f s w) (ht : EndError n J f b) :
    ∀ k x, |D n (fun p => w p - b p) k T x| ≤ J := by
  intro k x
  let t : Time T := ⟨T,right_mem_Icc.mpr (s.property.1.trans s.property.2)⟩
  rw [D_at (t := t)]
  have he : (fun y => w (t,y) - b (t,y)) = (fun y => f y - b (t,y)) :=
    funext fun y => congrArg (· - b (t,y)) (hw.terminal y)
  rw [he]
  exact ht t rfl _ _ k.property x

theorem tail_estimates (hm : 1 ≤ d.m)
    (h : Budget d T Q E a Z J A ν r (ratio lam T) P)
    (hp : ∀ t : Time T, 0 < lam t)
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hg : Integrable g) (hstrip : Strip (5/4) d.strip g)
    (hv : BddJet d.m d.ext (V+F)) (hf : BddJet d.m d.source F)
    (hb : BddJet (d.m+1) d.bg b) (he : Original g ν χ r V b)
    (hbs : ∀ t : Time T, ∀ y : Point, (5/4:ℝ) < |y.2| → b (t,y) = 0)
    (ht : EndError d.m J f b)
    (hw : Tail d.m (rhs g ν χ r (V+F)) f s w)
    (hprof : ∀ t : Time T, s.val ≤ t.val → Profile w t (85/100) (115/100)) :
    Estimates d.m T d.N Q E a (ratio lam T) P (d.linear ν) (d.quadratic ν)
      (fun _ => d.error) s (fun p => w p - b p) := by
  let u := fun p => w p - b p
  have hsum : u+b = w := funext fun z => sub_add_cancel _ _
  have hν : Continuous (fun t : Time T => ν t) :=
    continuousOn_iff_continuous_domRestrict.mp h.nu
  obtain ⟨_,hk⟩ := scaled_good hg hν
  obtain ⟨_,hw'⟩ := hw.bounded
  have hu := subtract hw' (EarlySmooth.restrict_order (Nat.le_succ _) hb)
  have hv' := velocity_bdd (u := u+b) hk
    (hu.add (EarlySmooth.restrict_order (Nat.le_succ _) hb)) hv
  have hf' := velocity_bdd hk hu hf
  have hfull : On (rhs g ν χ r (V+F)) s.val T (u+b) := by rw [hsum]; exact hw.equation
  have hbg : On (rhs g ν χ r V) s.val T b := fun t _ x =>
    (he t x).mono (Icc_subset_Icc s.property.1 le_rfl)
  have heq := law_difference hm hu hb hk hfull hbg
  have hl : ContinuousOn lam (Icc 0 T) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  have htr := transported (p := ratio lam T) s.property.1 hm hu hb hv' hf'
    hχ hr hp ha (shear_deriv hl hr) (weight_ratio hp ha) heq
  have hus (t : Time T) (hts : s.val ≤ t.val) (y : Point) (hy : (5/4:ℝ) < |y.2|) :
      u (t,y) = 0 := by
    have hz := (hprof t hts y).2.2 (le_trans (by norm_num : (115/100:ℝ) ≤ 5/4) hy.le)
    unfold u
    rw [hz,hbs t y hy,sub_self]
  exact h.estimates hg hstrip hu hb hv hf hus (fun t _ => hbs t)
    (fun t _ x _ _ hij => vvalues_bound hv t x hij)
    (fun t _ x _ _ hij => vvalues_bound hf t x hij)
    (terminal hw ht) htr (fun t _ x k => source_at k t x)

variable {α D : ℝ} {ρ : ℝ → ℝ}

/-- Every suffix obeys the same estimates. All quantitative data in
this statement concern the frame, the background, exterior fields,
the kernel strip constant and the terminal scalar. -/
theorem uniform (hm : 1 ≤ d.m)
    (h : Budget d T Q E a Z J A ν r (ratio lam T) P)
    (hp : ∀ t : Time T, 0 < lam t)
    (ha : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t)
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < D) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0)
    (hstrip : Strip (5/4) d.strip (Kernel.velocity (Kernel.potential α c₀ ρ D⁻¹)))
    (hv : BddJet d.m d.ext (V+F)) (hf : BddJet d.m d.source F)
    (hb : BddJet (d.m+1) d.bg b)
    (he : Original (Kernel.velocity (Kernel.potential α c₀ ρ D⁻¹)) ν χ r V b)
    (hbs : ∀ t : Time T, ∀ y : Point, (5/4:ℝ) < |y.2| → b (t,y) = 0)
    (ht : EndError d.m J f b) (hprof : EndProfile f)
    (hsmall : Z*d.strip + T*d.ext ≤ 1/100) :
    UniformEstimates d.m A (rhs
      (Kernel.velocity (Kernel.potential α c₀ ρ D⁻¹)) ν χ r (V+F)) f b ∧
    ∀ s w, Tail d.m (rhs (Kernel.velocity (Kernel.potential α c₀ ρ D⁻¹))
      ν χ r (V+F)) f s w → ∀ t : Time T, s.val ≤ t.val → Profile w t (85/100) (115/100) := by
  have hl : ContinuousOn lam (Icc 0 T) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  obtain ⟨_,_,hk⟩ := ScaledKernel.early_kernel
    (continuousOn_iff_continuous_domRestrict.mp hl) hp
    (continuousOn_iff_continuous_domRestrict.mp (shear_cont hl hr))
    (continuousOn_iff_continuous_domRestrict.mp h.nu) hα h1 hd c₀ hρ hs
  have hg := Kernel.velocity_integrable α c₀ hα h1 hρ hs (inv_pos.mpr hd)
  have htP (s w) (hw : Tail d.m (rhs (Kernel.velocity (Kernel.potential α c₀ ρ D⁻¹))
      ν χ r (V+F)) f s w) :=
    tail_profile hm hp ha hr h.nu h.nu_nonneg h.nu_mass hk hstrip d.hc hv d.he hsmall hprof hw
  refine ⟨?_,htP⟩
  intro s w hw
  have hE := tail_estimates hm h hp ha hχ hr hg hstrip hv hf hb he hbs ht hw (htP s w hw)
  exact ⟨_,_,_,_,_,_,_,_,_,hE, fun t ht =>
    h.unweight t ⟨s.property.1.trans ht.1,ht.2⟩⟩

end Uniform
end Gsqg.EarlySuffix
