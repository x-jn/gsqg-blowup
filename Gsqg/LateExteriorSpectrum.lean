module

public import Gsqg.ExteriorSmooth
public import Gsqg.ExteriorJets
public import Gsqg.CompositionCauchy
public import Gsqg.LateExteriorLimit

@[expose] public section

/-!
# Full potential on the extended late clock, §5.11 Steps 1 and 3

The unweighted Taylor coefficient at order zero has to be kept here.
Its fixed-scale bound follows by using zero horizontal derivatives in
the Gevrey moment estimate. The mixed density is set to zero at every
integer after dilation. The inverse frequency transform is unchanged.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.CompositionCauchy

namespace Gsqg.LateExteriorSpectrum

open ExteriorSmooth (Jets Family Cut Scales sharpHat sharp cutHat)
open ExteriorJets (discs mode potential)
open ExteriorGaussian (Source density normalization region slab)
open ClockCoefficients (NZ Input Scale Spectrum)
open CompositionCauchy (Field)
open Mixed (mixed integers)

set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 60000

variable {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    {α C B d R Ξ M : ℝ} {N : ℕ} {χ : ℝ → ℝ} {G : Jets}

theorem discs_region : discs ⊆ region :=
  fun _ hz => ExteriorGaussian.closedBall_region (Or.inl hz)
    (Metric.mem_closedBall_self (by norm_num))

theorem disc_bound (z : discs) : ‖z.val‖ ≤ 2 :=
  (discs_region z.property).2.2.le.trans (by norm_num)

/-- A fixed-scale bound on the potential for continuity in the data. -/
theorem unweighted (hg : ExteriorSmooth.Data C B d R N G) (hs : Scales C d Ξ N)
    (hχ : Cut Ξ χ) (ξ : ℝ) (z : discs) :
    ‖sharpHat N χ G ξ z‖ ≤ Real.exp 2 * (2*R*C*B) := by
  have hR := hg.pos
  have hC := hg.C_nonneg
  have hB := hg.B_nonneg
  refine ExteriorSmooth.series_le (disc_bound z) (by positivity) fun q hq => ?_
  have hq' := Nat.le_of_lt_succ hq
  have h := (hg.gevrey q hq').moment_le (hg.slice q hq') hR hC hB hg.d_pos
    (n := 0) (N := N) (by omega) ξ
  rw [pow_zero,one_mul] at h
  exact ((hχ.norm_le _ _).trans h).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀
      (ExteriorSmooth.ratio_nonneg hC hg.d_pos N) hs.ratio_le))

theorem joint [FirstCountableTopology X] [FirstCountableTopology I]
    {U : X × I → Jets} (hU : Family C B d R N U) (hχ : Cut Ξ χ) :
    Continuous fun z : (X × I) × discs × NZ =>
      sharpHat N χ (U z.1) z.2.2 z.2.1 := by
  have hξ : Continuous (fun z : (X × I) × discs × NZ => z.2.2.val) :=
    continuous_snd.snd.subtypeVal
  have hz : Continuous (fun z : (X × I) × discs × NZ => z.2.1.val) :=
    continuous_snd.fst.subtypeVal
  unfold sharpHat ExteriorSmooth.series
  refine continuous_finsetSum _ fun j hj => ?_
  have ht := (hU.joint_hat (q := j) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).comp
    (continuous_fst.prodMk hξ)
  exact ((hz.pow j).div_const _).mul (((hχ.continuous.comp hξ).ofReal).mul ht)

/-- Smooth and rough data at physical time, with constants fixed before
varying either the data or the clock. -/
structure Model (X I : Type*) [TopologicalSpace X] [TopologicalSpace I] (α : ℝ) where
  C : ℝ
  B : ℝ
  d : ℝ
  R : ℝ
  N : ℕ
  Ξ : ℝ
  χ : ℝ → ℝ
  M : ℝ
  U : X × I → Jets
  θ : X × I → Source
  pos : 0 < α
  subcritical : α < 1
  family : Family C B d R N U
  scales : Scales C d Ξ N
  cut : Cut Ξ χ
  cont : Continuous θ
  nonneg : 0 ≤ M
  mass : ∀ w, ‖θ w‖ ≤ M
  support : ∀ w, ∀ᵐ p ∂volume, θ w p ≠ 0 → p ∈ slab

namespace Model

def ofRough {γ c₁ L R' : ℝ} {U : X × I → Jets} {θ : X × I → Source}
    (ha : 0 < α) (h1 : α < 1) (hU : Family C B d R N U)
    (hs : Scales C d Ξ N) (hχ : Cut Ξ χ) (hθ : Continuous θ)
    (hγ : γ ≤ 1/16) (hr : 0 ≤ R')
    (h : ∀ w, ExteriorGaussian.Rough R' γ c₁ L (θ w)) : Model X I α :=
  ⟨C,B,d,R,N,Ξ,χ,R'*Real.exp (-(c₁*L)),U,θ,ha,h1,hU,hs,hχ,hθ,by positivity,
    fun w => (h w).mass hγ hr, fun w => (h w).in_slab hγ⟩

variable [FirstCountableTopology X] [FirstCountableTopology I] (D : Model X I α)

def input : Input X I discs α D.Ξ (Real.exp 2 * (2*D.R*D.C*D.B))
    (ExteriorGaussian.jetCost 0 α (normalization α) D.M) where
  F w y ξ := sharpHat D.N D.χ (D.U w) ξ y
  G := mode 0 α D.θ
  jointF := joint D.family D.cut
  jointG := (continuous_const (y := normalization α)).smul
    (ExteriorGaussian.continuous_jets (X := (X × I) × discs × NZ) 0 D.subcritical
      continuous_snd.snd.subtypeVal continuous_snd.fst.subtypeVal
      (D.cont.comp continuous_fst) (fun z => z.2.2.property) (fun z => Or.inl z.2.1.property))
  cutoff_nonneg := D.scales.pos.le
  cutoff := D.scales.le
  support w y _ξ h := (ExteriorSmooth.outside D.cut h D.N (D.U w) y).1
  first w y ξ := unweighted (D.family.data w) D.scales D.cut ξ y
  second w y _ξ hk := ExteriorGaussian.jet_bound 0 D.subcritical hk _ (D.mass w) (Or.inl y.property)
  nonneg := (ExteriorGaussian.input 0 D.subcritical (normalization α) D.cont D.nonneg D.mass).nonneg

end Model


variable {J : Set ℝ} [CompactSpace J] {c A B₀ : ℝ}

theorem mixed_measurable (S : Spectrum X J discs) (x : X) :
    StronglyMeasurable (S.mixed x) := by
  have h : S.mixed x = (range integers)ᶜ.indicator (S.density x) := by
    funext k
    by_cases hk : k ∈ range integers
    · obtain ⟨n,rfl⟩ := hk
      simp [Set.indicator,show (n:ℝ) ∈ range integers from ⟨n,rfl⟩]
    · simp [Spectrum.mixed,Mixed.ofDensity,Mixed.assemble,hk]
  rw [h]
  exact (S.measurable x).indicator (countable_range integers).measurableSet.compl

theorem continuous_data [FirstCountableTopology X] [Nonempty J] (S : Spectrum X J discs) :
    Continuous (fun x => (S.integrable_mixed x).toL1 (S.mixed x)) := by
  let g := fun x => (S.integrable_mixed x).toL1 (S.mixed x)
  have he (x : X) : g x =ᵐ[mixed] S.mixed x := (S.integrable_mixed x).coeFn_toL1
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (S.mixed_L1 (w := id) (l := 𝓝 x) tendsto_id).congr' (Eventually.of_forall fun y => ?_)
  change _ = ‖g y - g x‖
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (g y) (g x),he x,he y] with k hk hx hy
  simp only [id,hk,Pi.sub_apply,hx,hy]

namespace Model


/-- Keeping the same smooth family and clock but turning off the slab
source gives the field evaluated at the background graph. -/
def smooth (D : Model X I α) : Model X I α :=
  { D with
    θ := fun _ => 0
    cont := continuous_const
    mass := fun _ => by simpa using D.nonneg
    support := fun _ => by
      filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure Point)] with p hp
      exact fun hn => (hn hp).elim }

theorem potential_smooth (D : Model X I α) (w : X × I) (p : Point) :
    potential α (D.smooth.θ w) p = 0 := by
  change potential α 0 p = 0
  unfold potential
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure Point)] with q hq
  simp only [hq,Pi.zero_apply,mul_zero]

def sum (D : Model X I α) (w : X × I) (ξ : ℝ) (z : ℂ) :=
  sharpHat D.N D.χ (D.U w) ξ z + normalization α • density α ξ (D.θ w) z

theorem analytic (D : Model X I α) (w : X × I) {ξ : ℝ} (hk : ξ ≠ 0) :
    DifferentiableOn ℂ (D.sum w ξ) (interior discs) := by
  have hF : DifferentiableOn ℂ (sharpHat D.N D.χ (D.U w) ξ) (interior discs) :=
    fun z _ => (ExteriorSmooth.series_deriv D.N _ z).differentiableAt.differentiableWithinAt
  have hG := (ExteriorGaussian.holomorphic D.subcritical hk (D.θ w)).mono
    (interior_subset.trans discs_region)
  unfold sum
  simp only [Complex.real_smul]
  exact hF.add (differentiableOn_const _ |>.mul hG)

variable [FirstCountableTopology X] [FirstCountableTopology I] (D : Model X I α)
    (σ : X × J → I) (hσ : Continuous σ) (L : Scale X J c A B₀)

def spectrum : Spectrum X J discs :=
  (D.input.retime σ hσ).spectrum L D.pos D.subcritical

omit [CompactSpace J] in
theorem density_apply (x : X) (t : J) {k : ℝ} (hk : k ≠ 0) (z : discs) :
    (D.spectrum σ hσ L).density x k (t,z) =
      (L.b (x,t) * L.a (x,t)) • D.sum (x,σ (x,t)) (L.a (x,t) * k) z := by
  rw [Spectrum.density_apply _ _ hk]
  simp only [spectrum,Input.spectrum,Input.scaled,Input.retime,input,mode,iteratedDeriv_zero,sum]

theorem holo (x : X) (t : J) (k : ℝ) :
    DifferentiableOn ℂ (Compactness.rep (((D.spectrum σ hσ L).mixed x k).curry t))
      (interior discs) := by
  by_cases h : k ∈ range integers
  · obtain ⟨n,rfl⟩ := h
    refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
    rw [Compactness.rep_of_mem _ (interior_subset hz)]
    simp
  · have hk : k ≠ 0 := by rintro rfl; exact h ⟨0,by simp⟩
    have ha := (L.hc.trans_le (L.a_mem (x,t)).1).ne'
    have he := D.analytic (x,σ (x,t)) (mul_ne_zero ha hk)
    refine ((differentiableOn_const ((L.b (x,t) * L.a (x,t) : ℝ) : ℂ)).mul he).congr
      fun z hz => ?_
    rw [Compactness.rep_of_mem _ (interior_subset hz)]
    change (D.spectrum σ hσ L).mixed x k (t,⟨z,_⟩) = _
    rw [Spectrum.mixed,Mixed.ofDensity,Mixed.assemble,dite_eq_right h,D.density_apply σ hσ L x t hk,
      Complex.real_smul]
    rfl

def field (x : X) (t : J) : CompositionCauchy.Field where
  data k := ((D.spectrum σ hσ L).mixed x k).curry t
  measurable := Measurable.stronglyMeasurable (ContinuousMap.measurable_iff_eval.mpr
    fun z => (continuous_eval_const (t,z)).measurable.comp
      (mixed_measurable (D.spectrum σ hσ L) x).measurable)
  holo := D.holo σ hσ L x t

open ExteriorSmooth (wave wave_int)

private theorem smooth_int (hg : ExteriorSmooth.Data C B d R N G) (hχ : Cut Ξ χ) (z : ℂ) :
    Integrable (fun ξ => sharpHat N χ G ξ z) := by
  unfold sharpHat ExteriorSmooth.series
  refine integrable_finsetSum (Finset.range (N+1))
    (f := fun q ξ => z^q / (Nat.factorial q : ℂ) * cutHat χ (G q) ξ) fun q hq => ?_
  exact (ExteriorSmooth.cutHat_int hχ
    (hg.slice q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))).const_mul _

private theorem wave_eq (g : ℝ → ℂ) (u : ℝ) :
    (∫ ξ, wave u ξ * g ξ) = StarProduct.synth volume g u := by
  unfold StarProduct.synth
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul]
  unfold wave
  push_cast
  ring_nf

omit [FirstCountableTopology X] [FirstCountableTopology I] in
theorem physical (w : X × I) (u : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs) :
    (∫ ξ, wave u ξ * D.sum w ξ y) =
      sharp D.N D.χ (D.U w) u y + (potential α (D.θ w) (u,y) : ℂ) := by
  have hg := D.family.data w
  have hi := smooth_int hg D.cut y
  have hj := ExteriorGaussian.density_integrable D.pos D.subcritical (D.θ w) (discs_region hy)
  simp only [sum,mul_add]
  rw [integral_add (wave_int hi u) (wave_int hj u),ExteriorSmooth.sharp_synth hg D.cut]
  rw [wave_eq (fun ξ => normalization α • density α ξ (D.θ w) y),
    ExteriorGaussian.synthesis D.pos D.subcritical (D.θ w) (D.support w) u (discs_region hy)]
  rfl

private theorem rescale {a : ℝ} (ha : 0 < a) (b u : ℝ) (g : ℝ → ℂ) :
    (∫ k : ℝ, Complex.exp (↑(k*u) * Complex.I) * ((b*a) • g (a*k))) =
      b • (∫ ξ, wave (u/a) ξ * g ξ) := by
  let f := fun ξ => wave (u/a) ξ * g ξ
  have he (k : ℝ) : wave (u/a) (a*k) = Complex.exp (↑(k*u) * Complex.I) := by
    unfold wave
    congr 1
    push_cast
    have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  calc
    _ = ∫ k, b • a • f (a*k) := by
      apply integral_congr_ae
      filter_upwards with k
      simp only [f,he,Complex.real_smul,Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_smul,integral_smul,Measure.integral_comp_mul_left f,
        abs_of_pos (inv_pos.mpr ha),smul_inv_smul₀ ha.ne']


theorem hat (x : X) (t : J) (k : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (D.field σ hσ L x t).hat k z = (D.spectrum σ hσ L).mixed x k (t,⟨z,hz⟩) :=
  Compactness.rep_of_mem _ hz

theorem hat_int (x : X) (t : J) (n : ℤ) {z : ℂ} (hz : z ∈ discs) :
    (D.field σ hσ L x t).hat n z = 0 := by
  rw [D.hat σ hσ L x t _ hz,Spectrum.mixed_int]
  rfl

private theorem field_synth (x : X) (t : J) (h : Integrable (D.field σ hσ L x t).ψ mixed)
    (u : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs) :
    (D.field σ hσ L x t).value mixed u y = L.b (x,t) •
      (sharp D.N D.χ (D.U (x,σ (x,t))) (u / L.a (x,t)) y +
        (potential α (D.θ (x,σ (x,t))) (u / L.a (x,t),y) : ℂ)) := by
  have hi := (D.field σ hσ L x t).value_integrable h u hy
  rw [CompositionCauchy.Field.value,Mixed.integral_mixed hi]
  simp only [D.hat_int σ hσ L x t _ hy,mul_zero,tsum_zero,add_zero]
  rw [← D.physical (x,σ (x,t)) _ hy,
    ← rescale (L.hc.trans_le (L.a_mem (x,t)).1) (L.b (x,t)) u
      (fun ξ => D.sum (x,σ (x,t)) ξ y)]
  apply integral_congr_ae
  filter_upwards [(D.spectrum σ hσ L).mixed_ae x,Measure.ae_ne volume (0:ℝ)] with k he hk
  rw [D.hat σ hσ L x t k hy,he,D.density_apply σ hσ L x t hk]

open LateExteriorLimit (Space eval)
open ModeLeibniz (profile)
variable [Nonempty J]

/-- Input for the Taylor composition in Step 3. The entire potential is
retained until the composition has been formed. -/
def path (x : X) : LateExteriorLimit.Path J where
  field := D.field σ hσ L x
  raw := (D.spectrum σ hσ L).mixed x
  agrees _ _ _ := rfl
  mem := (D.spectrum σ hσ L).integrable_mixed x

theorem path_continuous : Continuous fun x => (D.path σ hσ L x).data :=
  continuous_data (D.spectrum σ hσ L)

theorem synthesis (x : X) (t : J) (u : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs) :
    ((D.path σ hσ L x).field t).value mixed u y = L.b (x,t) •
      (sharp D.N D.χ (D.U (x,σ (x,t))) (u / L.a (x,t)) y +
        (potential α (D.θ (x,σ (x,t))) (u / L.a (x,t),y) : ℂ)) :=
  D.field_synth σ hσ L x t ((D.path σ hσ L x).integrable t) u hy

variable {ε : ℝ} (he : ε ≤ 1/10)

/-- Strong continuity in the integral of the supremum over the extended
clock, including the vertical derivative of the composition. -/
theorem compose_continuous {Z : X → Space J (profile ε)}
    (hZ : Continuous Z) (hs : ∀ x, ‖Z x‖ ≤ 1/32) :
    Continuous fun x => (D.path σ hσ L x).compose he (Z x) :=
  continuous_iff_continuousAt.mpr fun x =>
    LateExteriorLimit.Path.compose_tendsto he ((D.path_continuous σ hσ L).tendsto x)
      (hZ.tendsto x) (Eventually.of_forall hs)

/-- Physical identity on a real graph at every extended time. -/
theorem compose_synthesis (x : X) (t : J) (u : ℝ) (y : profile ε)
    (Z : Space J (profile ε)) (hs : ‖Z‖ ≤ 1/32) {v : ℝ} (hv : eval u t y Z = (v:ℂ)) :
    eval u t y ((D.path σ hσ L x).compose he Z) = L.b (x,t) •
      (sharp D.N D.χ (D.U (x,σ (x,t))) (u / L.a (x,t)) (y.val + v : ℝ) +
        (potential α (D.θ (x,σ (x,t))) (u / L.a (x,t),y.val + v) : ℂ)) := by
  have hmem : ((y.val + v : ℝ) : ℂ) ∈ discs := by
    apply CompositionCauchy.disc_inclusion he y.property
    rw [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_add,add_sub_cancel_left,← hv]
    exact ((LateExteriorLimit.norm_eval u t y Z).trans hs).trans (by norm_num)
  rw [LateExteriorLimit.Path.eval_compose _ he Z hs,hv,← Complex.ofReal_add]
  exact D.synthesis σ hσ L x t u hmem

end Model

open ClockCoefficients ClockContinuity MovingFrame TimeChange StripTimes

variable [FirstCountableTopology X] {T H f l Q S : ℝ} {M₀ : X → ℝ → Mat}
    {F : ∀ x, Frame T (M₀ x)} {b₀ : X → ℝ → ℝ} {t₀ : X → ℝ}
    (D : Model X (Icc 0 T) α)
    (h : Coefficients α H f Q F b₀ t₀) (hf : 0 < f)
    (ht : ∀ x, 0 ≤ t₀ x) (hj : ∀ x, lam f F x (t₀ x) = Q ^ exponent α)
    (he : ∀ x, Late (t₀ x) T α C l Q S f (F x).g (b₀ x) (transverse (F x)) (vel α H F x))

local instance window_nonempty (q : ℝ) : Nonempty (Window q) :=
  ⟨⟨0,neg_nonpos.mpr (sq_nonneg q),le_rfl⟩⟩

def late : X → LateExteriorLimit.Path (Window Q) :=
  D.path _ (continuous_inverseTime h ht) (lateScale h hf hj he)

theorem late_continuous : Continuous fun x => (late D h hf ht hj he x).data :=
  D.path_continuous _ (continuous_inverseTime h ht) (lateScale h hf hj he)

/-- The new spatial frequency is measured in x = λ(t) X. Both the
spatial scale and the reciprocal speed use the clamped inverse time. -/
theorem late_synthesis (x : X) (s : Window Q) (u : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs) :
    let t := inverseTime h ht (x,s)
    let a := lam f F x t
    let b := (vel α H F x t)⁻¹
    ((late D h hf ht hj he x).field s).value mixed u y =
      b • (sharp D.N D.χ (D.U (x,t)) (u / a) y +
        (potential α (D.θ (x,t)) (u / a,y) : ℂ)) :=
  D.synthesis _ (continuous_inverseTime h ht) (lateScale h hf hj he) x s u hy

open LateExteriorLimit (Space eval)
open ModeLeibniz (profile)

theorem late_compose_continuous {ε : ℝ} (hε : ε ≤ 1/10)
    {Z : X → Space (Window Q) (profile ε)}
    (hZ : Continuous Z) (hs : ∀ x, ‖Z x‖ ≤ 1/32) :
    Continuous fun x => (late D h hf ht hj he x).compose hε (Z x) :=
  D.compose_continuous _ (continuous_inverseTime h ht) (lateScale h hf hj he) hε hZ hs

/-- Evaluation at the physical abscissa after graph composition. -/
theorem late_on_graph {ε : ℝ} (hε : ε ≤ 1/10) (x : X) (s : Window Q)
    (r : ℝ) (y : profile ε) (Z : Space (Window Q) (profile ε)) (hs : ‖Z‖ ≤ 1/32)
    {v : ℝ} (hv : eval (lam f F x (inverseTime h ht (x,s)) * r) s y Z = (v:ℂ)) :
    let t := inverseTime h ht (x,s)
    eval (lam f F x t * r) s y ((late D h hf ht hj he x).compose hε Z) =
      (vel α H F x t)⁻¹ • (sharp D.N D.χ (D.U (x,t)) r (y.val + v : ℝ) +
        (potential α (D.θ (x,t)) (r,y.val + v) : ℂ)) := by
  let L := lateScale h hf hj he
  have ha := (L.hc.trans_le (L.a_mem (x,s)).1).ne'
  have hZ := D.compose_synthesis _ (continuous_inverseTime h ht) L hε x s
    (L.a (x,s) * r) y Z hs hv
  rw [mul_div_cancel_left₀ _ ha] at hZ
  exact hZ


theorem smooth_on_graph {ε : ℝ} (hε : ε ≤ 1/10) (x : X) (s : Window Q)
    (r : ℝ) (y : profile ε) (Z : Space (Window Q) (profile ε)) (hs : ‖Z‖ ≤ 1/32)
    {v : ℝ} (hv : eval (lam f F x (inverseTime h ht (x,s)) * r) s y Z = (v:ℂ)) :
    let t := inverseTime h ht (x,s)
    eval (lam f F x t * r) s y ((late D.smooth h hf ht hj he x).compose hε Z) =
      (vel α H F x t)⁻¹ • sharp D.N D.χ (D.U (x,t)) r (y.val + v : ℝ) := by
  have hZ := late_on_graph D.smooth h hf ht hj he hε x s r y Z hs hv
  dsimp only at hZ
  rw [D.potential_smooth,Complex.ofReal_zero,add_zero] at hZ
  exact hZ

open scoped Gsqg.GraphFront
open Weighted (Front both)

variable {W : Front} (hW : W.ε ≤ 1/10)

/-- The exterior term of the selected source in the late equation,
with projection only after subtracting the slow-background term. -/
def late_source (x : X) (Z V : Space (Window Q) (both W)) :=
  LateExteriorLimit.source hW (late D.smooth h hf ht hj he x) (late D h hf ht hj he x) Z V

theorem late_source_continuous {Z V : X → Space (Window Q) (both W)}
    (hZ : Continuous Z) (hV : Continuous V)
    (hs : ∀ x, ‖Z x‖ ≤ 1/32) (hb : ∀ x, ‖V x‖ ≤ 1/32) :
    Continuous fun x => late_source D h hf ht hj he hW x (Z x) (V x) :=
  continuous_iff_continuousAt.mpr fun x =>
    LateExteriorLimit.source_tendsto hW ((late_continuous D.smooth h hf ht hj he).tendsto x)
      ((late_continuous D h hf ht hj he).tendsto x) (hZ.tendsto x) (hV.tendsto x)
      (Eventually.of_forall hs) (Eventually.of_forall hb)


/-- The unprojected physical coefficient in (st:N), in the variable x. -/
def exterior (x : X) (s : Window Q) (u y z b : ℝ) : ℂ :=
  let t := inverseTime h ht (x,s)
  let r := u / lam f F x t
  (vel α H F x t)⁻¹ •
    (sharp D.N D.χ (D.U (x,t)) r (y + z : ℝ) +
      (potential α (D.θ (x,t)) (r,y + z) : ℂ) -
      sharp D.N D.χ (D.U (x,t)) r (y + b : ℝ))

include hW in
theorem late_physical (x : X) (s : Window Q) (u : ℝ) (y : both W)
    {Z V : Space (Window Q) (both W)} (hs : ‖Z‖ ≤ 1/32) (hb : ‖V‖ ≤ 1/32)
    {z b : ℝ} (hz : eval u s y Z = (z:ℂ)) (hv : eval u s y V = (b:ℂ)) :
    LateExteriorLimit.physical (late D.smooth h hf ht hj he x) (late D h hf ht hj he x)
      Z V u s y = exterior D h ht x s u y z b := by
  have hmz := LateExteriorLimit.shifted_mem hW Z hs u s y
  have hmb := LateExteriorLimit.shifted_mem hW V hb u s y
  rw [hz,← Complex.ofReal_add] at hmz
  rw [hv,← Complex.ofReal_add] at hmb
  unfold LateExteriorLimit.physical
  rw [hz,hv,← Complex.ofReal_add,← Complex.ofReal_add,
    late_synthesis D h hf ht hj he x s u hmz,
    late_synthesis D.smooth h hf ht hj he x s u hmb]
  dsimp only [exterior]
  rw [D.potential_smooth,Complex.ofReal_zero,add_zero,smul_sub]
  rfl

open VerticalJet (Jet coordCLM)

theorem late_source_slice (x : X) (s : Window Q)
    {Z V : Space (Window Q) (both W)} (hs : ‖Z‖ ≤ 1/32) (hb : ‖V‖ ≤ 1/32)
    {z b : ℝ → both W → ℝ}
    (hz : ∀ (u : ℝ) (y : both W), eval u s y Z = (z u y : ℂ)) (hv : ∀ (u : ℝ) (y : both W), eval u s y V = (b u y : ℂ))
    {g : ℝ → Jet (both W) 1} (hg : Integrable g mixed)
    (heq : ∀ (u : ℝ) (y : both W), coordCLM (both W) 1 0 y (StarProduct.synth mixed g u) =
      exterior D h ht x s u y (z u y) (b u y)) :
    (fun k => late_source D h hf ht hj he hW x Z V k s) =ᵐ[mixed] Mixed.nonzero g :=
  LateExteriorLimit.source_slice hW (late D.smooth h hf ht hj he x) (late D h hf ht hj he x)
    Z V hs hb s hg fun u y =>
    (heq u y).trans (late_physical D h hf ht hj he hW x s u y hs hb (hz u y) (hv u y)).symm

end Gsqg.LateExteriorSpectrum
