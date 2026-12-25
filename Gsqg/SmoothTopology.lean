module

public import Gsqg.Openness
public import Gsqg.LocalTheory
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.CompactOpen

@[expose] public section

/-!
# The solution operator in the smooth topology, ou:local(ii)

The space of fields is topologized by uniform convergence of each word
of coordinate derivatives on a period cell. We use the compact-open
topology on continuous paths into that space, on the full closed interval.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Gsqg.SmoothTopology
open MixedDeriv PicardJets JetContinuity SobolevEmbedding UniformDecay
open PicardEnergy (Step)

/-- A real, smooth, periodic field, with no restriction on its mean. -/
structure D where
  val : Field
  smooth : SmoothPeriodic val

local instance : CompactSpace cell := isCompact_iff_compactSpace.mp Gradient.cell_compact

/-- The standard coordinate seminorms include the empty word. -/
def observe (f : D) (p : List (Fin 2)) : C(cell, ℝ) :=
  ⟨fun x => MixedDeriv.jet p f.val x, (jet_smooth f.smooth.1 p).continuous.comp continuous_subtypeVal⟩

instance : TopologicalSpace D := TopologicalSpace.induced observe inferInstance

theorem inducing : IsInducing observe := IsInducing.induced observe

instance : FirstCountableTopology D := inducing.firstCountableTopology

theorem embedding : IsEmbedding observe := by
  refine ⟨inducing,?_⟩
  rintro ⟨f,hf⟩ ⟨g,hg⟩ he
  have h : f = g := by
    funext x
    obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
    rw [hf.2, hg.2]
    exact congrArg (fun z => z [] (⟨y,hy⟩ : cell)) he
  cases h
  rfl

instance : T2Space D := embedding.t2Space

variable {a : ℕ → D} {f : D}

theorem jet_sub (f g : D) (p : Word) :
    MixedDeriv.jet p (f.val - g.val) = MixedDeriv.jet p f.val - MixedDeriv.jet p g.val := by
  rw [sub_eq_add_neg, jet_add (g := -g.val) f.smooth.1 g.smooth.1.neg, jet_neg, sub_eq_add_neg]

theorem coordinates (ha : Tendsto a atTop (𝓝 f)) (p : Word) :
    Tendsto (fun i => energy 0 (MixedDeriv.jet p ((a i).val - f.val))) atTop (𝓝 0) := by
  have ht := tendsto_pi_nhds.mp (inducing.tendsto_nhds_iff.mp ha) p
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht (√(ε/2)) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (energy_nonneg _ _)]
  have hB (x : Point) (hx : x ∈ cell) :
      |MixedDeriv.jet p ((a i).val - f.val) x| ≤ √(ε/2) := by
    have hb := hi ⟨x,hx⟩
    rw [dist_comm, Real.dist_eq] at hb
    rw [jet_sub, Pi.sub_apply]
    exact hb.le
  have hf := smooth_sub (a i).smooth f.smooth
  refine (JetEnergy.energy_zero_le (jet_smooth hf.1 p).continuous hB).trans_lt ?_
  rw [Real.sq_sqrt (by positivity)]
  exact half_lt_self hε

theorem initial (ha : Tendsto a atTop (𝓝 f)) :
    Initial (fun i => (a i).val) f.val := by
  have hd (m : ℕ) (p : Word) :
      Tendsto (fun i => energy m (MixedDeriv.jet p ((a i).val - f.val))) atTop (𝓝 0) := by
    induction m generalizing p with
    | zero => exact coordinates ha p
    | succ m ih =>
      have h := ((ih p).add (ih (0 :: p))).add (ih (1 :: p))
      rw [add_zero,add_zero] at h
      exact h.congr' (Eventually.of_forall fun i =>
        (JetEnergy.energy_succ_jet (smooth_sub (a i).smooth f.smooth) p m).symm)
  exact fun m => hd m []

theorem tendsto (ha : Initial (fun i => (a i).val) f.val) : Tendsto a atTop (𝓝 f) := by
  rw [inducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro p
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have ht := (ha (2 + p.length)).sqrt.const_mul (Shear.embedding 0)
  rw [Real.sqrt_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro x
  rw [dist_comm, Real.dist_eq]
  have h := coord_le (smooth_sub (a i).smooth f.smooth) p p.length le_rfl x
  rw [jet_sub,Pi.sub_apply] at h
  exact h.trans_lt hi

theorem tendsto_iff : Tendsto a atTop (𝓝 f) ↔ Initial (fun i => (a i).val) f.val :=
  ⟨initial,tendsto⟩

variable {α S : ℝ}

/-- Data admitting a smooth solution strictly beyond the reference time. -/
def domain (α S : ℝ) : Set D := {f | ENNReal.ofReal S < lifetime α f.val}

theorem isOpen_domain (hα : 0 < α) (h1 : α < 1) (hS : 0 < S) :
    IsOpen (domain α S) := by
  rw [← isClosed_compl_iff]
  apply IsSeqClosed.isClosed
  intro a f ha hlim hf
  obtain ⟨θ,v,h⟩ := Lifetime.closed_of_lt_lifetime hS hf
  have ht := Openness.nearby_lifetimes h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (LocalTheory.local_theory hα h1) h (fun i => (a i).smooth)
    (initial hlim)
  obtain ⟨i,hi⟩ := ht.exists
  exact ha i hi

variable {θ : Path}

/-- A jointly regular periodic field defines a continuous C∞-valued path. -/
def curve (h : Regular S θ) : C(Icc 0 S, D) where
  toFun t := ⟨θ t,h.slice t.property⟩
  continuous_toFun := by
    apply inducing.continuous_iff.mpr
    apply continuous_pi
    intro p
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (h.jet_reg p).smooth.continuousOn.comp_continuous
      (continuous_subtypeVal.prodMap continuous_subtypeVal)
      (fun z => ⟨z.1.property,trivial⟩)

/-- Uniform convergence in all spatial norms handles moving times, even at
a face of the cylinder. -/
theorem moving_time {w : ℕ → Path} (hw : ∀ i, Regular S (w i)) (h : Regular S θ)
    (hc : ∀ m, ConvergesAt (Icc 0 S) w θ m)
    {T : ℕ → Icc 0 S} {t : Icc 0 S} (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun i => curve (hw i) (T i)) atTop (𝓝 (curve h t)) := by
  have hr := initial (((curve h).continuous.tendsto t).comp ht)
  apply tendsto
  intro m
  have h₁ : Tendsto (fun i => energy m (w i (T i) - θ (T i))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N,hN⟩ := hc m ε hε
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (energy_nonneg _ _)]
    exact hN i hi _ (T i).property
  have h₂ : Tendsto (fun i => energy m (θ t - θ (T i))) atTop (𝓝 0) := by
    apply (hr m).congr'
    filter_upwards with i
    change energy m (θ (T i) - θ t) = _
    unfold energy
    apply tsum_congr
    intro k
    have hf := (h.slice (T i).property).1.continuous
    have hg := (h.slice t.property).1.continuous
    simp only [Pi.sub_def, Parseval.fourier_sub hf hg, Parseval.fourier_sub hg hf, norm_sub_rev]
  have hd := (h₁.add h₂).const_mul 2
  rw [add_zero,mul_zero] at hd
  apply squeeze_zero (fun _ => energy_nonneg _ _) _ hd
  intro i
  have he := energy_sub (smooth_sub ((hw i).slice (T i).property) (h.slice (T i).property))
    (smooth_sub (h.slice t.property) (h.slice (T i).property)) m
  rw [sub_sub_sub_cancel_right] at he
  exact he

abbrev Input (α S : ℝ) := (domain α S) × D
abbrev Output (S : ℝ) := C(Icc 0 S, D) × C(Icc 0 S, D)

/-- A family of solutions for the initial pairs, sharing the velocity between
the active and passive transport equations at each input. -/
structure Family (α S : ℝ) where
  active : Input α S → Path
  velocity : Input α S → Velocity
  passive : Input α S → Path
  solves : ∀ z, Solves α z.1.val.val S (active z) (velocity z)
  step : ∀ z, Step α S z.2.val (active z) (passive z) (velocity z)

namespace Family

theorem exists_family (hS : 0 < S) (α : ℝ) : Nonempty (Family α S) := by
  choose a v ha using (fun z : Input α S => Lifetime.closed_of_lt_lifetime hS z.1.property)
  have hf (z : Input α S) : FrozenTransport.Frozen S (v z) :=
    ⟨hS,(ha z).velocitySmooth,(ha z).velocityPeriodic⟩
  choose q hq hi hp using (fun z : Input α S =>
    FrozenTransport.passive (hf z) z.2.smooth (FlowSmooth.smooth_backwards hS))
  refine ⟨a,v,q,ha,fun z => ?_⟩
  exact ⟨hS,hi z,fun _ ht => (Lifetime.slice (ha z) ht).1.continuous,(hq z).smooth,
    (ha z).velocitySmooth,(hq z).periodic,(ha z).velocityPeriodic,(ha z).law,hp z⟩

variable (F : Family α S)

theorem active_reg (z : Input α S) : Regular S (F.active z) :=
  ⟨(F.solves z).positive,(F.solves z).smooth,(F.solves z).periodic⟩

theorem passive_reg (z : Input α S) : Regular S (F.passive z) := regular_step (F.step z)

def output (z : Input α S) : Output S :=
  (curve (F.active_reg z),curve (F.passive_reg z))

theorem joint (hα : 0 < α) (h1 : α < 1) :
    Continuous (fun z : Input α S × Icc 0 S =>
      ((F.output z.1).1 z.2,(F.output z.1).2 z.2)) := by
  apply SeqContinuous.continuous
  intro a z hz
  have hθ := initial (continuous_subtypeVal.continuousAt.tendsto.comp hz.fst_nhds.fst_nhds)
  have hq := initial hz.fst_nhds.snd_nhds
  obtain ⟨hc,hd,_⟩ := Openness.continuous_dependence h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (LocalTheory.local_theory hα h1) (F.solves z.1) (F.step z.1)
    (fun i => F.solves (a i).1) (fun i => F.step (a i).1) hθ hq
  exact (moving_time (fun i => F.active_reg (a i).1) (F.active_reg z.1) hc hz.snd_nhds).prodMk_nhds
    (moving_time (fun i => F.passive_reg (a i).1) (F.passive_reg z.1) hd hz.snd_nhds)

theorem continuous (hα : 0 < α) (h1 : α < 1) : Continuous F.output :=
  (ContinuousMap.continuous_of_continuous_uncurry (fun z => (F.output z).1)
    (F.joint hα h1).fst).prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun z => (F.output z).2) (F.joint hα h1).snd)

end Family

/-- The output is uniquely determined on the closed interval. In
particular the passive field is the pullback by the very same flow that
transports the active scalar. -/
def Represents (z : Input α S) (y : Output S) : Prop :=
  ∃ θ v q, ∃ h : Solves α z.1.val.val S θ v, Step α S z.2.val θ q v ∧
    ∀ t : Icc 0 S, (y.1 t).val = θ t ∧ (y.2 t).val = q t ∧
      q t = z.2.val ∘ (Transport.flow h ⟨0,left_mem_Icc.mpr h.positive.le⟩ t).symm

theorem Family.represents (F : Family α S) (z : Input α S) :
    Represents z (F.output z) := by
  refine ⟨F.active z,F.velocity z,F.passive z,F.solves z,F.step z,fun t => ⟨rfl,rfl,?_⟩⟩
  have hp := Transport.passive_pullback (F.solves z)
    ⟨0,left_mem_Icc.mpr (F.solves z).positive.le⟩ t (F.step z).smooth (F.step z).transport
  simpa only [(F.step z).initial] using hp

theorem represents_unique (h1 : α ≤ 1) {z : Input α S} {y r : Output S}
    (hy : Represents z y) (hr : Represents z r) : y = r := by
  obtain ⟨θ,v,q,h,k,he⟩ := hy
  obtain ⟨φ,u,p,h',k',he'⟩ := hr
  obtain ⟨hθ,hv⟩ := EnergyUnique.unique_closed h1 h h'
  have hp (t) (ht : t ∈ Icc 0 S) (x) :
      HasDerivWithinAt (fun s => p s x) (-(fderiv ℝ (p t) x (v t x))) (Icc 0 S) t := by
    rw [hv ht]
    exact k'.transport t ht x
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    apply embedding.injective
    have hval := (he t).1.trans ((hθ t.property).trans (he' t).1.symm)
    funext j
    apply ContinuousMap.ext
    intro x
    simp only [observe, ContinuousMap.coe_mk, hval]
  · apply ContinuousMap.ext
    intro t
    have ht := Transport.passive_pullback h ⟨0,left_mem_Icc.mpr h.positive.le⟩ t k'.smooth hp
    simp only [k'.initial] at ht
    have hval := (he t).2.1.trans ((he t).2.2.trans (ht.symm.trans (he' t).2.1.symm))
    apply embedding.injective
    funext j
    apply ContinuousMap.ext
    intro x
    simp only [observe, ContinuousMap.coe_mk, hval]

/-- Lemma ou:local(ii) with the compact-open topology on paths into the
space of smooth periodic functions. The input domain is the true maximal
lifespan superlevel set. -/
theorem solution_map (hα : 0 < α) (h1 : α < 1) (hS : 0 < S) :
    IsOpen (domain α S) ∧ ∃ F : C(Input α S, Output S),
      ∀ z y, Represents z y ↔ y = F z := by
  obtain ⟨F⟩ := Family.exists_family hS α
  refine ⟨isOpen_domain hα h1 hS, ⟨F.output,F.continuous hα h1⟩,fun z y => ⟨?_,?_⟩⟩
  · exact fun hy => represents_unique h1.le hy (F.represents z)
  · intro hy
    rw [hy]
    exact F.represents z

/-- At time zero the two outputs are the specified data. The two paths
also extend to a common strictly positive smooth interval. -/
theorem solution_map_zero (hα : 0 < α) (h1 : α < 1) :
    domain α 0 = univ ∧ ∃ F : C(Input α 0, Output 0),
      ∀ z, ∃ S : ℝ, ∃ θ v q, Solves α z.1.val.val S θ v ∧ Step α S z.2.val θ q v ∧
        ∀ t : Icc (0 : ℝ) 0, ((F z).1 t).val = θ t ∧ ((F z).2 t).val = q t := by
  have hd (x : D) : x ∈ domain α 0 := by
    obtain ⟨_,_,h,_⟩ := LocalTheory.local_theory hα h1 x.val x.smooth
    simpa only [domain, mem_ofPred_eq, ENNReal.ofReal_zero] using h.positive
  refine ⟨eq_univ_of_forall hd,?_⟩
  let F : Input α 0 → Output 0 := fun z =>
    (ContinuousMap.const _ z.1.val, ContinuousMap.const _ z.2)
  have hc : Continuous F :=
    (ContinuousMap.continuous_of_continuous_uncurry (fun z => (F z).1)
      continuous_fst.fst.subtypeVal).prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun z => (F z).2) continuous_fst.snd)
  refine ⟨⟨F,hc⟩,fun z => ?_⟩
  obtain ⟨S,hS,hex⟩ := Lifetime.lt_lifetime_iff.mp z.1.property
  obtain ⟨θ,v,h⟩ := hex
  have hv : FrozenTransport.Frozen S v := ⟨hS,h.velocitySmooth,h.velocityPeriodic⟩
  obtain ⟨q,hq,hi,hp⟩ := FrozenTransport.passive hv z.2.smooth (FlowSmooth.smooth_backwards hS)
  refine ⟨S,θ,v,q,h,⟨hS,hi,fun _ ht => (Lifetime.slice h ht).1.continuous,
    hq.smooth,h.velocitySmooth,hq.periodic,h.velocityPeriodic,h.law,hp⟩,fun t => ?_⟩
  rw [show (t : ℝ) = 0 from le_antisymm t.property.2 t.property.1]
  exact ⟨h.initial.symm,hi.symm⟩

/-- Parameter dependence for the shared-flow construction of ou:map.
An arbitrary continuous family of active and passive inputs may be used. -/
theorem continuous_family {X : Type*} [TopologicalSpace X]
    (hα : 0 < α) (h1 : α < 1) {f g : X → D} (hf : Continuous f) (hg : Continuous g)
    {θ q : X → Path} {v : X → Velocity}
    (ha : ∀ x, Solves α (f x).val S (θ x) (v x))
    (hb : ∀ x, Step α S (g x).val (θ x) (q x) (v x)) (hS : 0 < S) :
    Continuous (fun x => (curve (regular_step (CommonBounds.active_step (ha x))),
      curve (regular_step (hb x)))) := by
  have hd (x : X) : f x ∈ domain α S :=
    (LocalTheory.closed_iff hα h1 (f x).smooth hS).mp ⟨θ x,v x,ha x⟩
  let Z : X → Input α S := fun x => (⟨f x,hd x⟩,g x)
  have hz : Continuous Z := (hf.subtype_mk hd).prodMk hg
  obtain ⟨_,F,hF⟩ := solution_map hα h1 hS
  refine (F.continuous.comp hz).congr (fun x => Eq.symm ?_)
  apply (hF (Z x) _).mp
  refine ⟨θ x,v x,q x,ha x,hb x,fun t => ⟨rfl,rfl,?_⟩⟩
  have hp := Transport.passive_pullback (ha x)
    ⟨0,left_mem_Icc.mpr (ha x).positive.le⟩ t (hb x).smooth (hb x).transport
  simpa only [(hb x).initial] using hp

end Gsqg.SmoothTopology
