module

public import Gsqg.ComparisonAssembly
public import Gsqg.EarlyFinal
public import Gsqg.LevelVelocity

@[expose] public section

/-!
# The joins and residual of the later strips

Identify the two closed-slab derivatives, including their time components,
by applying the same material equation to the common spatial trace.
Estimate the residual only in the region where the projected field is
used, and separate the two contributions to the vertical budget.
-/

noncomputable section
namespace Gsqg.ComparisonResidual

open Set Filter MeasureTheory Real MovingFrame TimeChange EarlyKernel
open EarlyTransport (read read_at)
open LevelVelocity (slice transport)
open scoped Topology ContDiff

set_option maxRecDepth 10000

def slab (I : Set ℝ) := I ×ˢ (univ : Set Point)

variable {T a b τ : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {k : Point → Point} {ν : ℝ → ℝ} {V : Velocity} {W U : Path}
  {I : Set ℝ} {t : ℝ}

def motion (F : Frame T M) (k : Point → Point) (ν : ℝ → ℝ) (V : Velocity)
    (W : Path) (t : ℝ) (z : Point) :=
  ν t • Kernel.convolve k (W t) z + V t z + F.drift t z

structure Solves (I : Set ℝ) (F : Frame T M) (k : Point → Point)
    (ν : ℝ → ℝ) (V : Velocity) (W : Path) : Prop where
  smooth : ContDiffOn ℝ 1 W.uncurry (slab I)
  material : ∀ t ∈ I, ∀ z : Point,
    fderivWithin ℝ W.uncurry (slab I) (t,z) (1,motion F k ν V W t z) = 0

theorem Solves.congr (h : Solves I F k ν V W) (he : ∀ t ∈ I, U t = W t) :
    Solves I F k ν V U := by
  have he' : EqOn U.uncurry W.uncurry (slab I) := fun p hp =>
    congrFun (he _ hp.1) _
  refine ⟨h.smooth.congr (fun _ hp => he' hp),?_⟩
  intro t ht z
  rw [fderivWithin_congr (x := (t,z)) he' (congrFun (he t ht) z),motion,he _ ht]
  exact h.material t ht z

theorem spatial (hw : ContDiffOn ℝ 1 W.uncurry (slab I)) (ht : t ∈ I) (z v : Point) :
    fderivWithin ℝ W.uncurry (slab I) (t,z) (0,v) = fderiv ℝ (W t) z v := by
  have hd := (hw.differentiableOn one_ne_zero (t,z) ⟨ht,trivial⟩).hasFDerivWithinAt
  have hs := hd.comp_hasFDerivAt z
    ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  exact (congrArg (fun L : Point →L[ℝ] ℝ => L v) hs.fderiv).symm

/-- The material equation determines the entire differential from the
spatial slice. No extension beyond either time face is involved. -/
theorem Solves.form (h : Solves I F k ν V W) (ht : t ∈ I) (z : Point) (p : ℝ × Point) :
    fderivWithin ℝ W.uncurry (slab I) (t,z) p =
      fderiv ℝ (W t) z (p.2 - p.1 • motion F k ν V W t z) := by
  have hp : p = p.1 • ((1,motion F k ν V W t z) : ℝ × Point) +
      (0,p.2 - p.1 • motion F k ν V W t z) := by
    ext <;> simp
  conv_lhs => rw [hp,map_add,map_smul,h.material t ht,smul_zero,zero_add]
  exact spatial h.smooth ht z _

private theorem off {s : Set (ℝ × Point)} (hs : IsClosed s)
    {p : ℝ × Point} (hp : p ∉ s) (D : (ℝ × Point) →L[ℝ] ℝ) :
    HasFDerivWithinAt W.uncurry D s p := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε _
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hp)] with y hy hy'
  exact False.elim (hy' hy)

theorem glue {A B : Set ℝ} (ha : IsClosed A) (hb : IsClosed B)
    (ua : UniqueDiffOn ℝ A) (ub : UniqueDiffOn ℝ B) (u : UniqueDiffOn ℝ (A ∪ B))
    (h₁ : Solves A F k ν V W) (h₂ : Solves B F k ν V W) :
    Solves (A ∪ B) F k ν V W := by
  classical
  let d₁ := fderivWithin ℝ W.uncurry (slab A)
  let d₂ := fderivWithin ℝ W.uncurry (slab B)
  let D := fun p : ℝ × Point => if p.1 ∈ A then d₁ p else d₂ p
  have e₁ : EqOn D d₁ (slab A) := fun p hp => ite_eq_left hp.1
  have e₂ : EqOn D d₂ (slab B) := by
    intro p hp
    by_cases h : p.1 ∈ A
    · rw [e₁ (show p ∈ slab A from ⟨h,trivial⟩)]
      apply ContinuousLinearMap.ext
      intro v
      exact (h₁.form h p.2 v).trans (h₂.form hp.1 p.2 v).symm
    · exact ite_eq_right h
  have ca : IsClosed (slab A) := ha.prod isClosed_univ
  have cb : IsClosed (slab B) := hb.prod isClosed_univ
  have hv : slab (A ∪ B) = slab A ∪ slab B := union_prod
  have hd : ContinuousOn D (slab (A ∪ B)) := by
    rw [hv]
    exact ((h₁.smooth.continuousOn_fderivWithin (ua.prod uniqueDiffOn_univ) le_rfl).congr e₁
      ).union_of_isClosed
        ((h₂.smooth.continuousOn_fderivWithin (ub.prod uniqueDiffOn_univ) le_rfl).congr e₂) ca cb
  have H (p : ℝ × Point) : HasFDerivWithinAt W.uncurry (D p) (slab (A ∪ B)) p := by
    rw [hv]
    apply HasFDerivWithinAt.union
    · by_cases hp : p ∈ slab A
      · rw [e₁ hp]
        exact (h₁.smooth.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      · exact off ca hp _
    · by_cases hp : p ∈ slab B
      · rw [e₂ hp]
        exact (h₂.smooth.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      · exact off cb hp _
  have hu : UniqueDiffOn ℝ (slab (A ∪ B)) := u.prod uniqueDiffOn_univ
  constructor
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    exact ⟨by simp,D,contDiffOn_zero.mpr hd,fun p _ => H p⟩
  · intro r hr z
    rw [(H (r,z)).fderivWithin (hu _ ⟨hr,trivial⟩)]
    rcases hr with hr|hr
    · rw [e₁ (show (r,z) ∈ slab A from ⟨hr,trivial⟩)]
      exact h₁.material r hr z
    · rw [e₂ (show (r,z) ∈ slab B from ⟨hr,trivial⟩)]
      exact h₂.material r hr z

def splice (τ : ℝ) (U W : Path) : Path := fun t => if t ≤ τ then U t else W t

theorem before (U W : Path) (ht : t ≤ τ) : splice τ U W t = U t := ite_eq_left ht

theorem after (h : U τ = W τ) (ht : τ ≤ t) : splice τ U W t = W t := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact (before U W le_rfl).trans h
  · exact ite_eq_right (not_le.mpr ht)

theorem splice_solves (ha : a < τ) (hb : τ < b)
    (h₁ : Solves (Icc a τ) F k ν V U) (h₂ : Solves (Icc τ b) F k ν V W)
    (h : U τ = W τ) :
    Solves (Icc a b) F k ν V (splice τ U W) := by
  rw [← Icc_union_Icc_eq_Icc ha.le hb.le]
  exact glue isClosed_Icc isClosed_Icc (uniqueDiffOn_Icc ha) (uniqueDiffOn_Icc hb)
    (by rw [Icc_union_Icc_eq_Icc ha.le hb.le]; exact uniqueDiffOn_Icc (ha.trans hb))
    (h₁.congr fun _ ht => before U W ht.2) (h₂.congr fun _ ht => after h ht.1)

/-- The same equation in the late graph coordinates ((t,X),Y) and
the outer coordinates (t,(X,Y)). -/
def reorder : (ℝ × Point) →L[ℝ] LevelGraph.Point :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.toContinuousLinearMap

theorem late {w : LevelGraph.Point → ℝ} (hi : UniqueDiffOn ℝ I)
    (h : ContDiffOn ℝ 1 w (LevelGraph.cylinder I))
    (he : ∀ t ∈ I, ∀ z : Point,
      transport I w (longitudinal F t) (transverse F t)
        (ν t • Kernel.convolve k (slice w t) z + V t z) t z.1 z.2 = 0) :
    Solves I F k ν V (slice w) := by
  have hm : MapsTo reorder (slab I) (LevelGraph.cylinder I) :=
    fun _ hp => ⟨⟨hp.1,trivial⟩,trivial⟩
  refine ⟨h.comp reorder.contDiff.contDiffOn hm,?_⟩
  intro t ht z
  have hp : (t,z) ∈ slab I := ⟨ht,trivial⟩
  have hd := (h.differentiableOn one_ne_zero _ (hm hp)).hasFDerivWithinAt.comp (t,z)
    reorder.hasFDerivAt.hasFDerivWithinAt hm
  have hd' := hd.fderivWithin ((hi.prod uniqueDiffOn_univ) _ hp)
  have hv := he t ht z
  rw [LevelVelocity.transport_differential h hi ht] at hv
  change fderivWithin ℝ (w ∘ reorder) (slab I) (t,z) _ = 0
  rw [hd',ContinuousLinearMap.comp_apply]
  let u := ν t • Kernel.convolve k (slice w t) z + V t z
  change fderivWithin ℝ w (LevelGraph.cylinder I) ((t,z.1),z.2)
    ((1,u.1 + (2*longitudinal F t*z.1 + transverse F t*z.2)),u.2+0) = 0
  rw [add_zero,add_comm u.1]
  exact hv

theorem early {w : Domain τ → ℝ} {v : Domain τ → Point} (hp : 0 < τ)
    (hw : ContDiffOn ℝ 1 (read w).uncurry (slab (Icc 0 τ)))
    (he : EarlyChain.Original k ν (longitudinal F) (transverse F) v w)
    (hv : ∀ (t : Icc 0 τ) z, v (t,z) = V t z) :
    Solves (Icc 0 τ) F k ν V (read w) := by
  refine ⟨hw,?_⟩
  intro r hr z
  let t : Icc 0 τ := ⟨r,hr⟩
  let d := fderivWithin ℝ (read w).uncurry (slab (Icc 0 τ)) (r,z)
  have hd := (hw.differentiableOn one_ne_zero (r,z) ⟨hr,trivial⟩).hasFDerivWithinAt
  have hd' := hd.comp_hasDerivWithinAt (s := Icc 0 τ) (t := slab (Icc 0 τ)) r
      (((hasDerivAt_id' r).prodMk (hasDerivAt_const r z)).hasDerivWithinAt)
      (fun _ h => ⟨h,trivial⟩)
  have ht : d (1,0) = _ := (hd'.derivWithin (uniqueDiffOn_Icc hp r hr)).symm.trans
    ((he t z).derivWithin (uniqueDiffOn_Icc hp r hr))
  have hs : read w r = fun y => w (t,y) := funext (read_at w t)
  have hu : motion F k ν V (read w) r z =
      ν r • Kernel.convolve k (fun y => w (t,y)) z + v (t,z) + F.drift r z := by
    rw [motion,hs,hv]
  let u := motion F k ν V (read w) r z
  change d (1,u) = 0
  have hx : d (0,u) = EarlyTensor.Dx w (t,z) u := by
    rw [show d (0,u) = _ from spatial hw hr z u,hs]
    rfl
  rw [show ((1,u) : ℝ × Point) = (1,0)+(0,u) by simp,map_add,hx,ht,
    show u = _ from hu]
  exact neg_add_cancel _

section Join

variable {w : Domain τ → ℝ} {v₀ v₁ : Domain τ → Point} {m : ℕ} {l c : ℝ}
  {η : Point → ℝ} {bg : Domain τ → ℝ} {p : LevelGraph.Point → ℝ}

def joined (w : Domain τ → ℝ) (p : LevelGraph.Point → ℝ) : Path :=
  splice τ (read w) (slice p)

theorem joined_before (w : Domain τ → ℝ) (p : LevelGraph.Point → ℝ) (t : Icc 0 τ) :
    joined w p t = fun z => w (t,z) :=
  (before _ _ t.property.2).trans (funext (read_at w t))

theorem terminal (hp : 0 < τ)
    (h : EarlyFinal.Solution m l c k ν (longitudinal F) (transverse F)
      η v₀ v₁ bg (slice p τ) w) : read w τ = slice p τ := by
  let t : Icc 0 τ := ⟨τ,right_mem_Icc.mpr hp.le⟩
  exact (funext (read_at w t)).trans (funext (h.final t rfl))

theorem joined_solves (hp : 0 < τ) (ht : τ < T) (hm : 1 ≤ m)
    (h : EarlyFinal.Solution m l c k ν (longitudinal F) (transverse F)
      η v₀ v₁ bg (slice p τ) w)
    (hv : ∀ (t : Icc 0 τ) z, v₀ (t,z) + v₁ (t,z) = V t z)
    (hw : ContDiffOn ℝ 1 p (LevelGraph.cylinder (Icc τ T)))
    (he : ∀ t ∈ Icc τ T, ∀ z : Point,
      transport (Icc τ T) p (longitudinal F t) (transverse F t)
        (ν t • Kernel.convolve k (slice p t) z + V t z) t z.1 z.2 = 0) :
    Solves (Icc 0 T) F k ν V (joined w p) :=
  splice_solves hp ht (early hp (h.smooth hp hm) h.original hv)
    (late (uniqueDiffOn_Icc ht) hw he) (terminal hp h)

end Join

section Budget
open ComparisonAssembly

theorem rate_bound {R A : ℝ} (hR : 0 ≤ R) (U : Velocity) (t : ℝ)
    (h : ∀ z : Point, |z.1| ≤ R/2 → |z.2| ≤ 1/2 → |(U t z).2| ≤ A) :
    supRate R U t ≤ A := by
  have : Nonempty (inner R) := ⟨⟨0,by simp; positivity,by norm_num⟩⟩
  exact ciSup_le fun z => h _ z.property.1 z.property.2

/-- The envelope on each half may be different. The endpoint τ is
included in both estimates. -/
theorem budget {R A B : ℝ} {u : Velocity} {e f : ℝ → ℝ} (hR : 0 ≤ R)
    (hτ : 0 ≤ τ) (ht : τ ≤ T)
    (hu : Continuous (fun q : Icc 0 T × Point => u q.1 q.2))
    (he : IntervalIntegrable e volume 0 τ) (hf : IntervalIntegrable f volume τ T)
    (hA : (∫ t in (0:ℝ)..τ, e t) ≤ A) (hB : (∫ t in τ..T, f t) ≤ B)
    (h₁ : ∀ t ∈ Icc 0 τ, ∀ z : Point, |z.1| ≤ R/2 → |z.2| ≤ 1/2 → |(u t z).2| ≤ e t)
    (h₂ : ∀ t ∈ Icc τ T, ∀ z : Point, |z.1| ≤ R/2 → |z.2| ≤ 1/2 → |(u t z).2| ≤ f t) :
    (∫ t in (0:ℝ)..T, supRate R u t) ≤ A+B := by
  have hi := (supRate_control (U := u) (hτ.trans ht) hu R).1
  have hi₁ := hi.mono_set (show uIcc 0 τ ⊆ uIcc 0 T from by
    rw [uIcc_of_le hτ,uIcc_of_le (hτ.trans ht)]
    exact Icc_subset_Icc le_rfl ht)
  have hi₂ := hi.mono_set (show uIcc τ T ⊆ uIcc 0 T from by
    rw [uIcc_of_le ht,uIcc_of_le (hτ.trans ht)]
    exact Icc_subset_Icc hτ le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  exact add_le_add ((intervalIntegral.integral_mono_on hτ hi₁ he
    (fun t ht => rate_bound hR u t (h₁ t ht))).trans hA)
    ((intervalIntegral.integral_mono_on ht hi₂ hf
    (fun t ht => rate_bound hR u t (h₂ t ht))).trans hB)

end Budget

section Physical
open StripSpace StripSource Scales ComparisonAssembly ComparisonScales

variable {a : Parameters} {C CV Cw Cρ γ : ℝ} {j : ℕ}
  {ρ : ℝ → ℝ} {N : a.space → ℝ → Mat} {Y : ∀ x, Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry Y j C γ} {v : Family a (b^40)} {x : a.space}
  {E : Exterior G v ρ CV Cw} {V₀ V₁ : Velocity}

def weight {P : ℝ → Mat} (F : Frame (b^40) P) (α : ℝ) (j : ℕ) :=
  speed α (H b (j+1)) (b^40) F.g

def kernel (α : ℝ) (ρ : ℝ → ℝ) (b Cw : ℝ) (j : ℕ) :=
  VelocityPhysical.cutoff α ρ (cutoffLength α b Cw j)

/-- Domains of the exterior comparisons. The true projected velocity is
queried only on the local box and the rough field only away from its source. -/
structure Approximation (E : Exterior G v ρ CV Cw) (x : a.space) (V₀ V₁ : Velocity) : Prop where
  analytic : ∀ t : Icc 0 (b^40), ∀ z : Point,
    |z.1| ≤ Widths.Rb a.α (L b j)/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
    ‖StripProjection.coord (E.V (x,t)) [] z - V₀ t z‖ ≤ exp (-3 * depth b Cw j)
  rough : ∀ t : Icc 0 (b^40), ∀ z : Point,
    |z.1| ≤ Widths.Rb a.α (L b j)/2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
    V₁ t z = Kernel.convolve (HeatAnalytic.plane a.α) (v.source G.m γ (x,t)) z

theorem exponent_margin (hQ : 2 ≤ Q b (j+1)) (hC : 0 ≤ Cw) :
    2 * Q b (j+1) * exp (-3 * depth b Cw j) ≤ exp (-2 * depth b Cw j) := by
  have hQ₂ : Q b (j+1)^2 ≤ depth b Cw j := by
    rw [depth,← Real.rpow_two]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h₀ := Real.add_one_le_exp (depth b Cw j)
  have hp : 2 * Q b (j+1) ≤ exp (depth b Cw j) := by nlinarith only [h₀,hQ,hQ₂]
  refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- The residual in S1 contains only the difference of the projected
field and its analytic approximation. The self and rough terms cancel. -/
theorem residual (hs : Solves (Icc 0 (b^40)) (Y x) (kernel a.α ρ b Cw j)
      (weight (Y x) a.α j) (V₀+V₁) W)
    (hA : Approximation E x V₀ V₁) (hQ : 2 ≤ Q b (j+1)) (hC : 0 ≤ Cw)
    (t : Icc 0 (b^40)) (z : Point) (hz : |z.1| ≤ Widths.Rb a.α (L b j)/2)
    (hy : |z.2| ∈ Icc (3/4:ℝ) (5/4)) (hg : gradSize (W t) z ≤ Q b (j+1)) :
    |fderivWithin ℝ W.uncurry (slab (Icc 0 (b^40))) (t.val,z)
      (1,(Y x).drift t z + assigned E x W t z)| ≤ exp (-2*depth b Cw j) := by
  have he : (Y x).drift t z + assigned E x W t z -
      motion (Y x) (kernel a.α ρ b Cw j) (weight (Y x) a.α j) (V₀+V₁) W t z =
      StripProjection.coord (E.V (x,t)) [] z - V₀ t z := by
    simp only [motion,assigned,Pi.add_apply,hA.rough t z hz hy,self,weight,kernel]
    abel
  rw [hs.form t.property]
  simp only [one_smul,he]
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (W t) z).le_opNorm _).trans
    ((mul_le_mul ((StripMollify.derivative_le_twice_gradient _ _).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num))) (hA.analytic t z hz hy)
      (norm_nonneg _) (by positivity : 0 ≤ 2*Q b (j+1))).trans (exponent_margin hQ hC))

end Physical

/-- The margins from the early construction extend over the late
interval, which gives the support needed for (S4). -/
structure Profile (I : Set ℝ) (Q : ℝ) (W : Path) : Prop where
  even : ∀ t ∈ I, ∀ z, W t (-z) = W t z
  range : ∀ t ∈ I, ∀ z, W t z ∈ Icc (0:ℝ) 1
  plateau : ∀ t ∈ I, ∀ z : Point, |z.2| ≤ 85/100 → W t z = 1
  support : ∀ t ∈ I, ∀ z : Point, 115/100 ≤ |z.2| → W t z = 0
  gradient : ∀ t ∈ I, ∀ z, gradSize (W t) z ≤ Q

variable {q : ℝ}

theorem Profile.paste (h₁ : Profile (Icc 0 τ) q U) (h₂ : Profile (Icc τ T) q W) :
    Profile (Icc 0 T) q (splice τ U W) := by
  have hp (P : Field → Prop) (hU : ∀ t ∈ Icc 0 τ, P (U t)) (hW : ∀ t ∈ Icc τ T, P (W t)) :
      ∀ t ∈ Icc 0 T, P (splice τ U W t) := by
    intro t ht
    by_cases h : t ≤ τ
    · rw [before _ _ h]
      exact hU _ ⟨ht.1,h⟩
    · rw [splice,ite_eq_right h]
      exact hW _ ⟨le_of_not_ge h,ht.2⟩
  exact ⟨hp (fun f => ∀ z, f (-z) = f z) h₁.even h₂.even,
    hp (fun f => ∀ z, f z ∈ Icc (0:ℝ) 1) h₁.range h₂.range,
    hp (fun f => ∀ z : Point, |z.2| ≤ 85/100 → f z = 1) h₁.plateau h₂.plateau,
    hp (fun f => ∀ z : Point, 115/100 ≤ |z.2| → f z = 0) h₁.support h₂.support,
    hp (fun f => ∀ z, gradSize f z ≤ q) h₁.gradient h₂.gradient⟩

theorem Profile.of_early {w : Domain τ → ℝ}
    (h : ∀ t, EarlyVertical.Profile w t (85/100) (115/100))
    (he : ∀ t : Icc 0 τ, ∀ z, w (t,-z) = w (t,z))
    (hg : ∀ t : Icc 0 τ, ∀ z, gradSize (fun y => w (t,y)) z ≤ q) :
    Profile (Icc 0 τ) q (read w) := by
  have hs (r : ℝ) (hr : r ∈ Icc 0 τ) : read w r = fun y => w (⟨r,hr⟩,y) :=
    funext (read_at w ⟨r,hr⟩)
  constructor <;> intro r hr <;> rw [hs r hr]
  · exact he _
  · exact fun z => (h _ z).1
  · exact fun z => (h _ z).2.1
  · exact fun z => (h _ z).2.2
  · exact hg _

theorem gradient_of_operator {f : Field} {z : Point} (h : ‖fderiv ℝ f z‖ ≤ q/2) :
    gradSize f z ≤ q := by
  have hn : 0 ≤ q := by linarith [norm_nonneg (fderiv ℝ f z)]
  have hc (e : Point) (he : ‖e‖ = 1) : (fderiv ℝ f z e)^2 ≤ (q/2)^2 := by
    have hh := (fderiv ℝ f z).le_opNorm e
    rw [Real.norm_eq_abs,he,mul_one] at hh
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hh.trans h) 2
  refine Real.sqrt_le_iff.mpr ⟨hn,?_⟩
  nlinarith only [hc (1,0) (by simp [Prod.norm_def]),hc (0,1) (by simp [Prod.norm_def]),
    sq_nonneg q]

theorem Profile.of_late {w : LevelGraph.Point → ℝ}
    (h : ∀ t ∈ I, ∀ X Y : ℝ, w ((t,-X),-Y) = w ((t,X),Y) ∧
      w ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧ (|Y| ≤ 86/100 → w ((t,X),Y) = 1) ∧
      (114/100 ≤ |Y| → w ((t,X),Y) = 0))
    (hg : ∀ t ∈ I, ∀ z : Point, ‖fderiv ℝ (slice w t) z‖ ≤ q/2) :
    Profile I q (slice w) :=
  ⟨fun _ ht z => (h _ ht z.1 z.2).1,fun _ ht z => (h _ ht z.1 z.2).2.1,
    fun _ ht z hz => (h _ ht z.1 z.2).2.2.1 (by linarith),
    fun _ ht z hz => (h _ ht z.1 z.2).2.2.2 (by linarith),
    fun _ ht z => gradient_of_operator (hg _ ht z)⟩

/-- A bound on the vertical velocity on the entire central band. -/
structure Vertical (a b : ℝ) (k : Point → Point) (ν : ℝ → ℝ) (W : Path)
    (e : ℝ → ℝ) (A : ℝ) : Prop where
  integrable : IntervalIntegrable e volume a b
  cost : (∫ t in a..b, e t) ≤ A
  bound : ∀ t ∈ Icc a b, ∀ z : Point, |z.2| ≤ 1/2 →
    |(ν t • Kernel.convolve k (W t) z).2| ≤ e t

theorem Vertical.of_early {w : Domain τ → ℝ} {D A : ℝ}
    (h : IntervalIntegrable (fun t => ν t * D) volume 0 τ ∧
      (∫ t in (0:ℝ)..τ, ν t * D) ≤ A ∧
      ∀ (t : Icc 0 τ) (z : Point),
        |(ν t • Kernel.convolve k (fun y => w (t,y)) z).2| ≤ ν t * D) :
    Vertical 0 τ k ν (read w) (fun t => ν t * D) A := by
  refine ⟨h.1,h.2.1,?_⟩
  intro t ht z _
  rw [show read w t = fun y => w (⟨t,ht⟩,y) from funext (read_at w ⟨t,ht⟩)]
  exact h.2.2 ⟨t,ht⟩ z

section Result
open StripSpace StripSource Scales ComparisonAssembly ComparisonScales

variable {a : Parameters} {C CV Cw Cρ γ : ℝ} {j : ℕ}
  {ρ : ℝ → ℝ} {N : a.space → ℝ → Mat} {Y : ∀ x, Frame (b^40) (N x)}
  {G : AssignedExterior.Geometry Y j C γ} {v : Family a (b^40)} {x : a.space}
  {E : Exterior G v ρ CV Cw} {V₀ V₁ : Velocity} {m : ℕ} {B : ℕ → ℝ}
  {q₀ : Field}

/-- All spatial, transport and integral claims of S1–S3 at fixed order m. -/
structure Result (E : Exterior G v ρ CV Cw) (x : a.space) (W : Path) (q₀ : Field)
    (m : ℕ) (B : ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 W.uncurry (slab (Icc 0 (b^40)))
  profile : Profile (Icc 0 (b^40)) (Q b (j+1)) W
  residual : ∀ t : Icc 0 (b^40), ∀ z : Point, |z.1| ≤ Widths.Rb a.α (L b j)/2 →
    |fderivWithin ℝ W.uncurry (slab (Icc 0 (b^40))) (t.val,z)
      (1,(Y x).drift t z + assigned E x W t z)| ≤ exp (-2*depth b Cw j)
  integral : (∫ t in (0:ℝ)..b^40, supRate (Widths.Rb a.α (L b j))
    (self a.α (Y x) j ρ Cw W) t) ≤ γ/8
  initial : StripMollify.S3 (Widths.Rb a.α (L b j)) (Widths.w (L b j))
    (depth b Cw j) m B (W 0) q₀

theorem residual_global (hs : Solves (Icc 0 (b^40)) (Y x) (kernel a.α ρ b Cw j)
      (weight (Y x) a.α j) (V₀+V₁) W)
    (hA : Approximation E x V₀ V₁) (hQ : 2 ≤ Q b (j+1)) (hC : 0 ≤ Cw)
    (hp : Profile (Icc 0 (b^40)) (Q b (j+1)) W)
    (t : Icc 0 (b^40)) (z : Point) (hz : |z.1| ≤ Widths.Rb a.α (L b j)/2) :
    |fderivWithin ℝ W.uncurry (slab (Icc 0 (b^40))) (t.val,z)
      (1,(Y x).drift t z + assigned E x W t z)| ≤ exp (-2*depth b Cw j) := by
  by_cases hy : |z.2| ∈ Icc (3/4:ℝ) (5/4)
  · exact residual hs hA hQ hC t z hz hy (hp.gradient _ t.property z)
  have he : ∃ c : ℝ, W t =ᶠ[𝓝 z] (fun _ => c) := by
    rcases lt_or_ge |z.2| (3/4) with h|h
    · refine ⟨1,?_⟩
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)] with y h'
      exact hp.plateau _ t.property y (h'.le.trans (by norm_num))
    · have h' : 5/4 < |z.2| := lt_of_not_ge (fun hu => hy ⟨h,hu⟩)
      refine ⟨0,?_⟩
      filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h')] with y h''
      exact hp.support _ t.property y ((by norm_num : (115/100:ℝ) ≤ 5/4).trans h''.le)
  obtain ⟨c,hc⟩ := he
  rw [hs.form t.property,hc.fderiv_eq,fderiv_const_apply]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact (exp_pos _).le

def Result.strip (s : Result E x W q₀ m B) (hα : 0 < a.α) (h1 : a.α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (hQ : 2 ≤ Q b (j+1)) (hC : 2 ≤ Cw) :
    ComparisonAssembly.Strip E x q₀ W :=
  of_closed hα h1 hc hQ hC s.smooth s.profile.range
    (fun _ ht z hz => s.profile.plateau _ ht z (hz.trans (by norm_num)))
    (fun _ ht z hz => s.profile.support _ ht z ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hz))
    s.profile.gradient (fun t z hz _ => s.residual t z hz) s.integral s.initial.center_error



set_option maxHeartbeats 750000 in
/-- Close S1–S3 from the two scalar equations, the smoothing error,
the two budgets and the initial mollification. The same graph trace
appears in the early terminal value and the late scalar, and the result
tests the actual assigned field including the original rough source. -/
theorem combine {l c : ℝ} {η : Point → ℝ} {bg w : Domain τ → ℝ}
    {v₀ v₁ : Domain τ → Point} {p : LevelGraph.Point → ℝ}
    {u₀ u₁ : ℝ → ℝ} {B₀ B₁ : ℝ}
    (hα : 0 < a.α) (h1 : a.α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hQ : 2 ≤ Q b (j+1)) (hC : 0 ≤ Cw) (hm : 1 ≤ m) (hp : 0 < τ) (ht : τ < b^40)
    (hA : Approximation E x V₀ V₁)
    (h : EarlyFinal.Solution m l c (kernel a.α ρ b Cw j) (weight (Y x) a.α j)
      (longitudinal (Y x)) (transverse (Y x)) η v₀ v₁ bg (slice p τ) w)
    (hv : ∀ (t : Icc 0 τ) z, v₀ (t,z) + v₁ (t,z) = (V₀+V₁) t z)
    (he : ∀ t : Icc 0 τ, ∀ z, w (t,-z) = w (t,z))
    (hg : ∀ t : Icc 0 τ, ∀ z, gradSize (fun y => w (t,y)) z ≤ Q b (j+1))
    (hw : ContDiffOn ℝ 1 p (LevelGraph.cylinder (Icc τ (b^40))))
    (hs : ∀ t ∈ Icc τ (b^40), ∀ z : Point,
      transport (Icc τ (b^40)) p (longitudinal (Y x) t) (transverse (Y x) t)
        (self a.α (Y x) j ρ Cw (slice p) t z + (V₀+V₁) t z) t z.1 z.2 = 0)
    (hl : Profile (Icc τ (b^40)) (Q b (j+1)) (slice p))
    (hearly : Vertical 0 τ (kernel a.α ρ b Cw j) (weight (Y x) a.α j) (read w) u₀ B₀)
    (hlate : Vertical τ (b^40) (kernel a.α ρ b Cw j) (weight (Y x) a.α j) (slice p) u₁ B₁)
    (hbudget : B₀+B₁ ≤ γ/8)
    (h₃ : StripMollify.S3 (Widths.Rb a.α (L b j)) (Widths.w (L b j))
      (depth b Cw j) m B (fun y => w (⟨0,left_mem_Icc.mpr hp.le⟩,y)) q₀) :
    Result E x (joined w p) q₀ m B := by
  have hsol := joined_solves hp ht hm h hv hw hs
  have hprofile : Profile (Icc 0 (b^40)) (Q b (j+1)) (joined w p) :=
    (Profile.of_early h.profile he hg).paste hl
  refine ⟨hsol.smooth,hprofile,residual_global hsol hA hQ hC hprofile,?_,?_⟩
  · have hcont := self_cont (Y x) hα h1 hc hsol.smooth.continuousOn hprofile.range j Cw
    have hR : 0 ≤ Widths.Rb a.α (L b j) := zero_le_one.trans (one_le_radius hα b j)
    refine (budget (u := self a.α (Y x) j ρ Cw (joined w p))
      hR hp.le ht.le hcont hearly.integrable hlate.integrable
      hearly.cost hlate.cost ?_ ?_).trans hbudget
    · intro t htime z _ hy
      rw [self,joined,before _ _ htime.2]
      exact hearly.bound t htime z hy
    · intro t htime z _ hy
      rw [self,joined,after (terminal hp h) htime.1]
      exact hlate.bound t htime z hy
  · rw [show joined w p 0 = _ from joined_before w p ⟨0,left_mem_Icc.mpr hp.le⟩]
    exact h₃

end Result
end Gsqg.ComparisonResidual
