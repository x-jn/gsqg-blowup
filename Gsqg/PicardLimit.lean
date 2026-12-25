module

public import Gsqg.PicardEnergy
public import Gsqg.PicardVelocity
public import Gsqg.JointSmooth
public import Gsqg.RegularLimit
public import Gsqg.PicardJets
public import Gsqg.JetEnergy

@[expose] public section

/-!
# Passage to the limit in the frozen-velocity iteration

We bootstrap all time derivatives by using the bilinear transport operator.
The Fourier multiplier commutes with time differentiation on the closed
slab. Spatial and temporal differentiation commute there by the same
coefficient calculation and Fourier uniqueness.
-/

noncomputable section

open Gsqg.UniformDecay Gsqg.Synthesis Gsqg.PicardEnergy Set Filter
open scoped ContDiff Topology

namespace Gsqg.PicardLimit

variable {S α t : ℝ} {a b d : Path} {u : Velocity} {f : Field}

/-- A regular family differentiated in either order has the same mixed
partial derivatives, including on the two time faces. -/
theorem time_spatial (ha : Regular S a) (v : Point) (ht : t ∈ Icc 0 S) :
    time S (spatial v a) t = spatial v (time S a) t := by
  have hp := (ha.spatial_reg v).time_reg.slice ht
  have hq := (ha.time_reg.spatial_reg v).slice ht
  refine FourierUnique.fourier_injective hp.1.continuous hq.1.continuous hp.2 hq.2 ?_
  intro k
  let c := Complex.I * ((v.1 : ℂ) * k.1 + (v.2 : ℂ) * k.2)
  have hc (r : ℝ) (hr : r ∈ Icc 0 S) :
      fourier (spatial v a r) k = c * fourier (a r) k :=
    Parseval.directional ((ha.slice hr).1.of_le (by simp)) (ha.slice hr).2 v k
  have hd := (ha.spatial_reg v).coeff_deriv k ht
  have he : HasDerivWithinAt (fun r => fourier (spatial v a r) k)
      (c * fourier (time S a t) k) (Icc 0 S) t :=
    ((ha.coeff_deriv k ht).const_mul c).congr_of_mem hc ht
  have hu := uniqueDiffOn_Icc ha.positive t ht
  have hf := ha.time_reg.slice ht
  exact ((hd.derivWithin hu).symm.trans (he.derivWithin hu)).trans
    (Parseval.directional (hf.1.of_le (by simp)) hf.2 v k).symm

/-- The sign is chosen so that the field is the time derivative of b
when b is transported by the velocity of a. -/
def rhs (α : ℝ) (a b : Path) : Path :=
  fun t x => -(fderiv ℝ (b t) x (velocity α (a t) x))

theorem rhs_regular (hα : α ≤ 1) (ha : Regular S a) (hb : Regular S b) :
    Regular S (rhs α a b) where
  positive := ha.positive
  smooth := ((ContDiffOn.fderiv_right (n := ∞) (f := b) isOpen_univ hb.smooth).clm_apply
    (JointSmooth.velocity_smooth hα ha)).neg
  periodic r hr x k := by
    unfold rhs
    rw [Quotient.periodic_fderiv (hb.periodic r hr) x k, velocity_periodic α (a r) x k]

theorem rhs_slice (hα : α ≤ 1) (ha : SmoothPeriodic (a t)) (hb : SmoothPeriodic (b t)) :
    SmoothPeriodic (rhs α a b t) := by
  refine ⟨((hb.1.fderiv_right (m := ∞) (by simp)).clm_apply
    (Synthesis.velocity_smooth (hα.trans (by norm_num)) ha)).neg, ?_⟩
  intro x k
  unfold rhs
  rw [Quotient.periodic_fderiv hb.2 x k, velocity_periodic α (a t) x k]

theorem rhs_time (hα : α ≤ 1) (ha : Regular S a) (hb : Regular S b) (ht : t ∈ Icc 0 S) :
    time S (rhs α a b) t = rhs α (time S a) b t + rhs α a (time S b) t := by
  funext x
  have hu := JointSmooth.velocity_time_deriv hα ha ht x
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hs (v : Point) := (hb.spatial_reg v).time_deriv ht x
  have hX := hs (1,0)
  have hY := hs (0,1)
  rw [time_spatial hb _ ht] at hX hY
  have h := ((h₁.mul hX).add (h₂.mul hY)).neg
  have hf (z : Point) : (ContinuousLinearMap.fst ℝ ℝ ℝ) z = z.1 := rfl
  have hg (z : Point) : (ContinuousLinearMap.snd ℝ ℝ ℝ) z = z.2 := rfl
  have hD : HasDerivWithinAt (fun r => rhs α a b r x)
      ((rhs α (time S a) b t + rhs α a (time S b) t) x) (Icc 0 S) t := by
    refine (h.congr_deriv ?_).congr_of_mem ?_ ht
    · simp only [Pi.add_apply, rhs, Function.comp_apply, hf,
        hg, spatial]
      rw [EnergyUnique.gradient_components _ (velocity α (time S a t) x),
        EnergyUnique.gradient_components _ (velocity α (a t) x)]
      ring
    · intro r _
      simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, rhs, Function.comp_apply,
        hf, hg, spatial]
      rw [EnergyUnique.gradient_components _ (velocity α (a r) x)]
  exact hD.derivWithin (uniqueDiffOn_Icc ha.positive t ht)

theorem regular_step (h : Step α S f a b u) : Regular S b :=
  ⟨h.positive,h.smooth,h.periodic⟩

theorem step_time (hα : α ≤ 1) (h : Step α S f a b u) (ha : Regular S a) :
    EqOn (time S b) (rhs α a b) (Icc 0 S) := by
  intro t ht
  have hα' := hα.trans (show (1 : ℝ) ≤ 2 by norm_num)
  have he := FourierUnique.velocity_unique (h.velocity ht).continuous
    (Synthesis.velocity_smooth hα' (ha.slice ht)).continuous (h.velocityPeriodic t ht)
      (velocity_periodic _ _) (h.law t ht) (velocity_law hα' (ha.slice ht))
  funext x
  have hd := h.transport t ht x
  rw [he] at hd
  exact hd.derivWithin (uniqueDiffOn_Icc h.positive t ht)

open SobolevEmbedding

variable {A B : ℕ → Path} {V : ℕ → Velocity}

/-- Smooth convergence in space, uniformly over the closed time interval. -/
def Spatial (S : ℝ) (A : ℕ → Path) (a : Path) : Prop :=
  (∀ t ∈ Icc 0 S, SmoothPeriodic (a t)) ∧
  ∀ m, TendstoUniformlyOn (fun i => jet m (A i)) (jet m a) atTop (Icc 0 S ×ˢ univ)

theorem Spatial.uniform (h : Spatial S A a) :
    TendstoUniformlyOn (fun i => Function.uncurry (A i)) a.uncurry atTop (Icc 0 S ×ˢ univ) := by
  have h0 := (continuousMultilinearCurryFin0 ℝ Point ℝ).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn (h.2 0)
  simp only [jet, iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] at h0
  exact h0

theorem Spatial.shift (h : Spatial S A a) : Spatial S (fun i => A (i+1)) a := by
  refine ⟨h.1, fun m => Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  exact (tendsto_add_atTop_nat 1).eventually
    (Metric.tendstoUniformlyOn_iff.mp (h.2 m) ε hε)

theorem Spatial.of_shift (h : Spatial S (fun i => A (i+1)) a) : Spatial S A a := by
  refine ⟨h.1, fun m => Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp (h.2 m) ε hε)
  refine eventually_atTop.2 ⟨N+1, ?_⟩
  intro i hi
  cases i with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
  | succ i => exact hN i (Nat.le_of_succ_le_succ hi)

theorem Spatial.congr (h : Spatial S A a) (he : ∀ i, EqOn (A i) (B i) (Icc 0 S)) :
    Spatial S B a := by
  refine ⟨h.1, fun m => (h.2 m).congr (Eventually.of_forall fun i p hp => ?_)⟩
  unfold jet
  rw [he i hp.1]

theorem Spatial.neg (h : Spatial S A a) : Spatial S (fun i => -(A i)) (-a) := by
  constructor
  · intro t ht
    exact ⟨(h.1 t ht).1.neg, fun x k => congrArg Neg.neg ((h.1 t ht).2 x k)⟩
  · intro m
    unfold jet
    simp only [Pi.neg_apply, iteratedFDeriv_neg_apply]
    exact (h.2 m).neg

theorem Spatial.add (ha : Spatial S A a) (hb : Spatial S B b)
    (hA : ∀ i, Regular S (A i)) (hB : ∀ i, Regular S (B i)) :
    Spatial S (fun i => A i + B i) (a + b) := by
  constructor
  · intro t ht
    exact ⟨(ha.1 t ht).1.add (hb.1 t ht).1, fun x k => congrArg₂ (· + ·)
      ((ha.1 t ht).2 x k) ((hb.1 t ht).2 x k)⟩
  · intro m
    refine (((ha.2 m).add (hb.2 m)).congr
      (F' := fun i => jet m (A i + B i)) (Eventually.of_forall ?_)).congr_right ?_
    · intro i p hp
      exact (iteratedFDeriv_add_apply
        ((((hA i).slice hp.1).1.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := p.2))
        ((((hB i).slice hp.1).1.of_le (by simp)).contDiffAt (x := p.2))).symm
    · intro p hp
      exact (iteratedFDeriv_add_apply
        (((ha.1 p.1 hp.1).1.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := p.2))
        (((hb.1 p.1 hp.1).1.of_le (by simp)).contDiffAt (x := p.2))).symm

/-- Despite the one-step lag the time derivative has exactly the same
limiting transport law, with no preselected velocity or solution. -/
theorem time_limit (hA : ∀ i, Regular S (A i)) (ha : Spatial S A a)
    (hb : Spatial S (fun i => time S (A i)) b) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => a r x) (b t x) (Icc 0 S) t := by
  have hcomp : MapsTo (fun r => (r,x)) (Icc 0 S) (Icc 0 S ×ˢ (univ : Set Point)) :=
    fun _ hr => ⟨hr,trivial⟩
  exact RegularLimit.closed_derivative (F := fun i r => A i r x) (G := fun i r => time S (A i) r x)
    (p := fun r => a r x) (q := fun r => b r x)
    (hA 0).positive ((ha.uniform.comp (fun r => (r,x))).mono hcomp)
    ((hb.uniform.comp (fun r => (r,x))).mono hcomp)
    (fun i => (hA i).time_reg.smooth.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) hcomp)
    (fun i _ hr => (hA i).time_deriv hr x) ht

def TimeLimits (S : ℝ) (n : ℕ) (A : ℕ → Path) : Prop :=
  ∀ k : ℕ, k ≤ n → ∃ a : Path, Spatial S (fun i => (time S)^[k] (A i)) a

variable {n : ℕ}

theorem TimeLimits.shift (h : TimeLimits S n A) : TimeLimits S n (fun i => A (i+1)) := by
  intro k hk
  obtain ⟨a,ha⟩ := h k hk
  exact ⟨a,ha.shift⟩

theorem TimeLimits.down (h : TimeLimits S (n+1) A) : TimeLimits S n A :=
  fun k hk => h k (Nat.le_succ_of_le hk)

theorem TimeLimits.time_step (h : TimeLimits S (n+1) A) :
    TimeLimits S n (fun i => time S (A i)) := by
  intro k hk
  obtain ⟨a,ha⟩ := h (k+1) (Nat.succ_le_succ hk)
  exact ⟨a,ha⟩

theorem time_congr (he : EqOn a b (Icc 0 S)) (m : ℕ) :
    EqOn ((time S)^[m] a) ((time S)^[m] b) (Icc 0 S) := by
  induction m with
  | zero => exact he
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro t ht
    funext x
    exact derivWithin_congr (fun r hr => congrFun (ih hr) x) (congrFun (ih ht) x)

theorem time_add (ha : Regular S a) (hb : Regular S b) (m : ℕ) :
    EqOn ((time S)^[m] (a + b)) ((time S)^[m] a + (time S)^[m] b) (Icc 0 S) := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    intro t ht
    funext x
    have hd := ((ha.iterate_time m).time_deriv ht x).add ((hb.iterate_time m).time_deriv ht x)
    exact (hd.congr_of_mem
      (f₁ := fun r => (time S)^[m] (a+b) r x) (fun _ hr => congrFun (ih hr) x) ht).derivWithin
        (uniqueDiffOn_Icc ha.positive t ht)

theorem TimeLimits.add (ha : TimeLimits S n A) (hb : TimeLimits S n B)
    (hA : ∀ i, Regular S (A i)) (hB : ∀ i, Regular S (B i)) :
    TimeLimits S n (fun i => A i + B i) := by
  intro k hk
  obtain ⟨a,ha⟩ := ha k hk
  obtain ⟨b,hb⟩ := hb k hk
  exact ⟨a+b, (ha.add hb (fun i => (hA i).iterate_time k) (fun i => (hB i).iterate_time k)).congr
    (fun i => (time_add (hA i) (hB i) k).symm)⟩

theorem Spatial.rhs_convergence (ha : Spatial S A a) (hb : Spatial S B b)
    (hα : α ≤ 1) (hA : ∀ i, Regular S (A i)) (hB : ∀ i, Regular S (B i)) :
    Spatial S (fun i => rhs α (A i) (B i)) (rhs α a b) := by
  obtain ⟨h₁,h₂⟩ := PicardVelocity.Jets.velocity ha.2 hα hA ha.1
  let D : Path → Path := fun c t x => (velocity α (c t) x).1
  let E : Path → Path := fun c t x => (velocity α (c t) x).2
  have hD (i : ℕ) : Regular S (D (A i)) :=
    ⟨(hA i).positive, (JointSmooth.velocity_smooth hα (hA i)).fst,
      fun r _ x k => congrArg Prod.fst (velocity_periodic α (A i r) x k)⟩
  have hE (i : ℕ) : Regular S (E (A i)) :=
    ⟨(hA i).positive, (JointSmooth.velocity_smooth hα (hA i)).snd,
      fun r _ x k => congrArg Prod.snd (velocity_periodic α (A i r) x k)⟩
  have hα' : α ≤ 2 := hα.trans (by norm_num)
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) : SmoothPeriodic (D a t) :=
    ⟨(Synthesis.velocity_smooth hα' (ha.1 t ht)).fst,
      fun x k => congrArg Prod.fst (velocity_periodic α (a t) x k)⟩
  have he (t : ℝ) (ht : t ∈ Icc 0 S) : SmoothPeriodic (E a t) :=
    ⟨(Synthesis.velocity_smooth hα' (ha.1 t ht)).snd,
      fun x k => congrArg Prod.snd (velocity_periodic α (a t) x k)⟩
  let ad (c d : Path) : Path := fun t x => fderiv ℝ (d t) x (velocity α (c t) x)
  have hp : Spatial S (fun i => ad (A i) (B i)) (ad a b) := by
    refine ⟨?_, PicardVelocity.Jets.advect hb.2 h₁ h₂ hB hD hE hb.1 hd he⟩
    intro t ht
    refine ⟨((hb.1 t ht).1.fderiv_right (m := ∞) (by simp)).clm_apply
      (Synthesis.velocity_smooth hα' (ha.1 t ht)), ?_⟩
    intro x k
    unfold ad
    rw [Quotient.periodic_fderiv (hb.1 t ht).2 x k, velocity_periodic α (a t) x k]
  exact hp.neg

/-- Every differentiated product has a limit. The induction only uses
the one-derivative Leibniz rule, avoiding a choice of binomial convention. -/
theorem TimeLimits.rhs_limits (hα : α ≤ 1) (hA : ∀ i, Regular S (A i))
    (hB : ∀ i, Regular S (B i)) (ha : TimeLimits S n A) (hb : TimeLimits S n B) :
    TimeLimits S n (fun i => rhs α (A i) (B i)) := by
  induction n generalizing A B with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    obtain ⟨a,ha⟩ := ha 0 le_rfl
    obtain ⟨b,hb⟩ := hb 0 le_rfl
    exact ⟨_, ha.rhs_convergence hb hα hA hB⟩
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact ih hA hB ha.down hb.down 0 (Nat.zero_le _)
    | succ k =>
      have h₁ := ih (fun i => (hA i).time_reg) hB ha.time_step hb.down
      have h₂ := ih hA (fun i => (hB i).time_reg) ha.down hb.time_step
      have hsum := h₁.add h₂ (fun i => rhs_regular hα (hA i).time_reg (hB i))
        (fun i => rhs_regular hα (hA i) (hB i).time_reg)
      obtain ⟨d,hd⟩ := hsum k (Nat.le_of_succ_le_succ hk)
      refine ⟨d, hd.congr ?_⟩
      intro i
      rw [Function.iterate_succ_apply]
      exact (time_congr (fun _ ht => rhs_time hα (hA i) (hB i) ht) k).symm

theorem all_limits (hα : α ≤ 1) (h : ∀ i, Step α S f (A i) (A (i+1)) (V i))
    (hA : ∀ i, Regular S (A i)) (ha : Spatial S A a) (n : ℕ) : TimeLimits S n A := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact ⟨a,ha⟩
  | succ n ih =>
    intro k hk
    cases k with
    | zero => exact ⟨a,ha⟩
    | succ k =>
      have hres := TimeLimits.rhs_limits hα hA (fun i => hA (i+1)) ih ih.shift
      obtain ⟨d,hd⟩ := hres k (Nat.le_of_succ_le_succ hk)
      refine ⟨d, Spatial.of_shift (A := fun i => (time S)^[k+1] (A i)) (hd.congr ?_)⟩
      intro i
      rw [Function.iterate_succ_apply]
      exact (time_congr (step_time hα (h i) (hA i)) k).symm

theorem regular_iterate (h : ∀ i, Step α S f (A i) (A (i+1)) (V i))
    (h0 : ∀ t ∈ Icc 0 S, A 0 t = f) : ∀ i, Regular S (A i) := by
  intro i
  cases i with
  | zero =>
    have hf : SmoothPeriodic f := by
      rw [← (h 0).initial]
      exact (h 0).slice (left_mem_Icc.mpr (h 0).positive.le)
    refine ⟨(h 0).positive, ?_, fun t ht => by rw [h0 t ht]; exact hf.2⟩
    exact (hf.1.comp contDiff_snd).contDiffOn.congr fun p hp => congrFun (h0 _ hp.1) _
  | succ i => exact regular_step (h i)

theorem Spatial.transport (ha : Spatial S A a) (hα : α ≤ 1)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) (hA : ∀ i, Regular S (A i))
    (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => a r x) (rhs α a a t x) (Icc 0 S) t := by
  have hdt : Spatial S (fun i => time S (A (i+1))) (rhs α a a) :=
    (ha.rhs_convergence ha.shift hα hA (fun i => hA (i+1))).congr
      (fun i => (step_time hα (h i) (hA i)).symm)
  exact time_limit (fun i => hA (i+1)) ha.shift hdt ht x

theorem Spatial.initial (ha : Spatial S A a)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) : a 0 = f := by
  funext x
  have hconv := ha.shift.uniform.tendsto_at (x := (0,x))
    ⟨left_mem_Icc.mpr (h 0).positive.le, trivial⟩
  exact tendsto_nhds_unique hconv (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (congrFun (h i).initial x).symm))

/-- Recover full smoothness up to both faces via the time derivatives of
the Fourier coefficients, then pass the actual transport law to the limit. -/
theorem Spatial.solves (ha : Spatial S A a) (hα : α ≤ 1)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) (hA : ∀ i, Regular S (A i)) :
    ∃ u, Solves α f S a u := by
  have hr : Regular S a :=
    RegularLimit.regular_limit hA ha.1 ha.2 (fun n => all_limits hα h hA ha n n le_rfl)
  exact (JointSmooth.solves_iff_scalar hα).mpr
    ⟨hr, ha.initial h, fun _ ht x => ha.transport hα h hA ht x⟩

variable {L M C : ℝ}

/-- The actual Picard limit on the closed slab, with convergence in every
Sobolev norm and in the spatial smooth topology. The control of the
velocity and time derivatives is derived, not part of the input. -/
theorem solution_limit (hα : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) (h0 : ∀ t ∈ Icc 0 S, A 0 t = f)
    (hg : ∀ i t, t ∈ Icc 0 S → ∀ x ∈ cell, ‖fderiv ℝ (A (i+1) t) x‖ ≤ L)
    (hb : ∀ m, ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy m (A i t) ≤ C) :
    ∃ a u, Solves α f S a u ∧ Spatial S A a ∧ ∀ m, ConvergesAt (Icc 0 S) A a m := by
  have hA := regular_iterate h h0
  obtain ⟨a,hs,hj,hc⟩ := SobolevEmbedding.picard_limit
    (fun i _ ht => (hA i).slice ht) (PicardEnergy.cauchy hα hL h h0 hg) hb
  have ha : Spatial S A a := ⟨hs,hj⟩
  obtain ⟨u,hu⟩ := ha.solves hα h hA
  exact ⟨a,u,hu,ha,hc⟩

theorem exists_through (hα : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) (h0 : ∀ t ∈ Icc 0 S, A 0 t = f)
    (hg : ∀ i t, t ∈ Icc 0 S → ∀ x ∈ cell, ‖fderiv ℝ (A (i+1) t) x‖ ≤ L)
    (hb : ∀ m, ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S → energy m (A i t) ≤ C) :
    ExistsThrough α f S := by
  obtain ⟨a,u,hau,_⟩ := solution_limit hα hL h h0 hg hb
  exact ⟨a,u,hau⟩

/-- In ou:local(i) the time interval only depends on an initial gradient
bound and the fixed-exponent velocity operator norm. All higher constants
may depend on the individual smooth datum. -/
theorem common_interval (hα : α ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : Uniqueness.OperatorBound α C) (hf : SmoothPeriodic f)
    (hg : (gradSup f).toReal ≤ M) (hS : S ≤ Picard.duration C M)
    (h : ∀ i, Step α S f (A i) (A (i+1)) (V i)) (h0 : ∀ t ∈ Icc 0 S, A 0 t = f) :
    ExistsThrough α f S :=
  exists_through hα (Picard.radius_nonneg hM) h h0
    (fun i t ht x _ => Picard.uniform_gradient hC hM hb hf hg hS h h0 (i+1) t ht x)
    (JetEnergy.uniform_energy h h0 (PicardJets.common_interval hC hM hb hf hg hS h h0))

end Gsqg.PicardLimit
