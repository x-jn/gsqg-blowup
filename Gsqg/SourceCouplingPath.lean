module

public import Gsqg.SourceCouplingUniform
public import Gsqg.SourceQuadratic

@[expose] public section

/-!
# Construction of the T₁ and r₄ paths in Lemma 5.8

Use the time-dependent multilinear pushforward for the quadratic
remainder. Three such paths give the differential or the mixed term.
Only the input Fourier paths and their normalized bounds are required.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.SourceCoupling
open GraphFrequency Mixed SourceMajorant VerticalJet
open GraphLinear (Data)
open GraphLinearJet (space)
open KernelSeries (density measurable_density)
open GraphRemainder (residualTerm envelopeInput)
open GraphDirectional (diagonal)
open StarProduct (synth)
open Wiener (bracket)
open BackgroundRemainder (synth_sub)

variable {μ : Measure ℝ} [SigmaFinite μ] {E : Set ℝ} [CompactSpace E]
    {J : Type*} [TopologicalSpace J] [SecondCountableTopology J] [T2Space J]
    [CompactSpace J] [Nonempty J]
    {U F M T : Profile} {P : Data E} {R l : J → ℝ}

/-- Each time has its own horizontal stretching. -/
abbrev Family (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E] (l : J → ℝ) :=
  ∀ s, space μ (l s) E

structure TimeData (μ : Measure ℝ) (P : Data E) (l : J → ℝ) where
  nonneg : ∀ s, 0 ≤ l s
  scale : Continuous l
  x : Family μ E l
  z : Family μ E l
  hx : ∀ k, Continuous fun s => (x s).val k
  hz : ∀ k, Continuous fun s => (z s).val k

def TimeData.input (d : TimeData μ P l) :
    SourceQuadratic.Inputs μ (fun s => atScale P (l s) (d.nonneg s)) where
  base := P
  hp _ := rfl
  hα _ := rfl
  hc _ := rfl
  hχ _ := rfl
  hL := d.scale
  x := d.x
  u := d.z
  v := fun _ => 0
  hx := d.hx
  hu := d.hz
  hv := fun _ => continuous_const

def TimeData.envelope (d : TimeData μ P l) (s : J) :=
  density (l s) (d.x s).val + density (l s) (d.z s).val

def TimeData.residual (d : TimeData μ P l) (s : J) (a : ℝ) (y : E) (q : ℕ) :=
  residualTerm (atScale P (l s) (d.nonneg s)) (d.x s) (d.z s) 0 q a y

/-- Absolute convergence in the integral of the time supremum. -/
structure Represents (μ : Measure ℝ) (H : J → ℝ → E → ℕ → ℂ)
    (W : ℝ → C(J, Jet E 1)) : Prop where
  integrable : Integrable W μ
  slices : ∀ s, Integrable (fun k => W k s) μ
  sum : ∀ s a (y : E), HasSum (H s a y)
    (component E 1 0 (synth μ (fun k => W k s) a) y)

variable {d : TimeData μ P l}

omit [SigmaFinite μ] [Nonempty J] [SecondCountableTopology J] [T2Space J] in
theorem Represents.sub {A B : J → ℝ → E → ℕ → ℂ} {W V : ℝ → C(J, Jet E 1)}
    (h : Represents μ A W) (g : Represents μ B V) :
    Represents μ (A-B) (W-V) := by
  refine ⟨h.integrable.sub g.integrable,fun s => (h.slices s).sub (g.slices s),?_⟩
  intro s a y
  change HasSum (A s a y - B s a y)
    (component E 1 0 (synth μ ((fun k => W k s) - (fun k => V k s)) a) y)
  rw [synth_sub (h.slices s) (g.slices s),map_sub,sub_apply]
  exact (h.sum s a y).sub (g.sum s a y)

omit [Nonempty J] [SecondCountableTopology J] [T2Space J] [CompactSpace J] in
theorem TimeData.input_eq (d : TimeData μ P l) (s : J) :
    envelopeInput (atScale P (l s) (d.nonneg s))
      (d.input.x s) (d.input.u s) (d.input.v s) = d.envelope s := by
  have h₀ : density (l s) (0 : space μ (l s) E).val = 0 := by
    funext k
    change ‖(0 : Jet E 1)‖ₑ * _ = 0
    simp [← ofReal_norm]
  change d.envelope s + density (l s) (0 : space μ (l s) E).val = _
  rw [h₀,add_zero]

theorem TimeData.exists_residual (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s) (hs : bracket μ 0 U ≤ 1/32)
    (he : ∀ s, Scaled μ (R s) (d.envelope s) 1 U) :
    ∃ W, Represents μ d.residual W := by
  obtain ⟨p,hx,hu,hv,_,hi⟩ := d.input.exists_path hm hr hs
    (fun s => by rw [d.input_eq]; exact he s)
  refine ⟨p.coeff,hi,p.integrable,?_⟩
  intro s a y
  have hh := p.identity s a y
  rw [hx,hu,hv] at hh
  exact hh

def TimeData.base (d : TimeData μ P l) (v : Family μ E l)
    (hv : ∀ k, Continuous fun s => (v s).val k) : TimeData μ P l :=
  ⟨d.nonneg,d.scale,fun _ => 0,v,fun _ => continuous_const,hv⟩

theorem residual_one (P : Data E) (x z : space μ P.L E) (a : ℝ) (y : E) (q : ℕ) :
    residualTerm P x z 0 q a y = diagonal P (x+z) a y q -
      diagonal P x a y q - GraphDirectional.first P x z a y q := by
  simpa only [one_smul] using GraphDirectional.residual_eq P x z 1 a y q

theorem residual_zero (P : Data E) (z : space μ P.L E) (a : ℝ) (y : E) (q : ℕ) :
    residualTerm P 0 z 0 q a y = diagonal P z a y q := by
  have h₀ : diagonal P (0 : space μ P.L E) a y q = 0 :=
    (GraphLinearJet.form P μ q a y).map_coord_zero 0 rfl
  rw [residual_one,zero_add,h₀,GraphDirectional.first_zero,sub_zero,sub_zero]

omit [Nonempty J] [SecondCountableTopology J] [T2Space J] [CompactSpace J] in
theorem TimeData.diagonal_eq (d : TimeData μ P l) (v : Family μ E l)
    (hv : ∀ k, Continuous fun s => (v s).val k) (s : J) (a : ℝ) (y : E) (q : ℕ) :
    (d.base v hv).residual s a y q =
      diagonal (atScale P (l s) (d.nonneg s)) (v s) a y q :=
  residual_zero (atScale P (l s) (d.nonneg s)) (v s) a y q

set_option maxHeartbeats 500000 in
theorem TimeData.exists_diagonal (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s) (hs : bracket μ 0 U ≤ 1/32)
    (he : ∀ s, Scaled μ (R s) (d.envelope s) 1 U)
    (v : Family μ E l) (hv : ∀ k, Continuous fun s => (v s).val k)
    (hb : ∀ s k, density (l s) (v s).val k ≤ d.envelope s k) :
    ∃ W, Represents μ
      (fun s => diagonal (atScale P (l s) (d.nonneg s)) (v s)) W := by
  have hu (s : J) : (d.base v hv).envelope s = density (l s) (v s).val := by
    funext k
    change density (l s) (0 : space μ (l s) E).val k + density (l s) (v s).val k = _
    have h₀ : density (l s) (0 : space μ (l s) E).val k = 0 := by
      change ‖(0 : Jet E 1)‖ₑ * _ = 0
      simp [← ofReal_norm]
    rw [h₀,zero_add]
  have hc (s : J) : Scaled μ (R s) ((d.base v hv).envelope s) 1 U := by
    rw [hu]
    exact (he s).mono (measurable_density (v s).property.1 _) (he s).right
      (Eventually.of_forall (hb s)) (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨W,hW⟩ := (d.base v hv).exists_residual hm hr hs hc
  have ee : (d.base v hv).residual =
      fun s => diagonal (atScale P (l s) (d.nonneg s)) (v s) :=
    funext fun s => funext fun a => funext fun y => funext (d.diagonal_eq v hv s a y)
  rw [ee] at hW
  exact ⟨W,hW⟩

def TimeData.diff (d : TimeData μ P l) (s : J) :=
  GraphDirectional.first (atScale P (l s) (d.nonneg s)) (d.x s) (d.z s)

def TimeData.differenceTerms (d : TimeData μ P l) (s : J) :=
  diagonal (atScale P (l s) (d.nonneg s)) (d.x s + d.z s) -
    diagonal (atScale P (l s) (d.nonneg s)) (d.x s)

/-- Q(x+z)−Q(x) as an absolutely integrable path. -/
theorem TimeData.exists_difference (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s) (hs : bracket μ 0 U ≤ 1/32)
    (he : ∀ s, Scaled μ (R s) (d.envelope s) 1 U) :
    ∃ W, Represents μ d.differenceTerms W := by
  obtain ⟨A,hA⟩ := d.exists_diagonal hm hr hs he (fun s => d.x s + d.z s)
    (fun k => (d.hx k).add (d.hz k)) (fun s k =>
      GraphRemainder.density_add (l s) (d.x s).val (d.z s).val k)
  obtain ⟨B,hB⟩ := d.exists_diagonal hm hr hs he d.x d.hx (fun _ _ => by
    simp only [TimeData.envelope,Pi.add_apply]; exact le_self_add)
  exact ⟨A-B,hA.sub hB⟩

/-- DQ(x)z = Q(x+z)−Q(x)−R(x,z,0), term by term. -/
theorem TimeData.exists_direction (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s) (hs : bracket μ 0 U ≤ 1/32)
    (he : ∀ s, Scaled μ (R s) (d.envelope s) 1 U) :
    ∃ W, Represents μ d.diff W := by
  obtain ⟨A,hA⟩ := d.exists_difference hm hr hs he
  obtain ⟨B,hB⟩ := d.exists_residual hm hr hs he
  have eq : d.diff = d.differenceTerms - d.residual := by
    funext s a y q
    have h := residual_one (atScale P (l s) (d.nonneg s))
      (d.x s) (d.z s) a y q
    simp only [TimeData.diff,TimeData.differenceTerms,TimeData.residual,Pi.sub_apply,h]
    exact (sub_sub_cancel _ _).symm
  rw [eq]
  exact ⟨A-B,hA.sub hB⟩

/-- The mixed Hamiltonian is synthesized on the same time interval. -/
theorem TimeData.exists_cross (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s) (hs : bracket μ 0 U ≤ 1/32)
    (he : ∀ s, Scaled μ (R s) (d.envelope s) 1 U) :
    ∃ W : ℝ → C(J, Jet E 1), Integrable W μ ∧
      (∀ s, Integrable (fun k => W k s) μ) ∧
      ∀ s a (y : E), component E 1 0 (synth μ (fun k => W k s) a) y =
        Q (atScale P (l s) (d.nonneg s)) (d.x s + d.z s) a y -
        Q (atScale P (l s) (d.nonneg s)) (d.x s) a y -
        Q (atScale P (l s) (d.nonneg s)) (d.z s) a y := by
  obtain ⟨A,hA⟩ := d.exists_diagonal hm hr hs he (fun s => d.x s + d.z s)
    (fun k => (d.hx k).add (d.hz k)) (fun s k =>
      GraphRemainder.density_add (l s) (d.x s).val (d.z s).val k)
  obtain ⟨B,hB⟩ := d.exists_diagonal hm hr hs he d.x d.hx (fun _ _ => by
    simp only [TimeData.envelope,Pi.add_apply]; exact le_self_add)
  obtain ⟨C,hC⟩ := d.exists_diagonal hm hr hs he d.z d.hz (fun _ _ => by
    simp only [TimeData.envelope,Pi.add_apply]; exact le_add_self)
  have hh := (hA.sub hB).sub hC
  refine ⟨A-B-C,hh.integrable,hh.slices,?_⟩
  intro s a y
  unfold Q
  rw [(hA.sum s a y).tsum_eq,(hB.sum s a y).tsum_eq,(hC.sum s a y).tsum_eq]
  exact (hh.sum s a y).unique (((hA.sum s a y).sub (hB.sum s a y)).sub (hC.sum s a y))


variable {e w t b : J → ℝ≥0∞} {V : Profile} {a r : ℝ≥0∞}
    {B L Y : J → ℝ → Jet E 1}

omit [SigmaFinite μ] in
theorem envelope_size (hu : Measurable U) (hv : Measurable V) :
    bracket μ 0 (r • U + a • V) ≤ r * moment μ U + a * bracket μ 0 V := by
  have h : Measurable (r • U) := measurable_const.fun_mul hu
  have g : Measurable (a • V) := measurable_const.fun_mul hv
  have he : bracket μ 0 (r • U + a • V) = r * bracket μ 0 U + a * bracket μ 0 V := by
    rw [Wiener.bracket_eq (h.add g),Wiener.bracket_eq hu,Wiener.bracket_eq hv]
    simp only [Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
    rw [lintegral_add_left (measurable_const.fun_mul hu),lintegral_const_mul _ hu,
      lintegral_const_mul _ hv]
  rw [he]
  exact add_le_add (mul_le_mul_right (moment_zero_bound hu) _) le_rfl

/-- T₁ coefficient paths from the three graph inputs and ζ. Only the
undifferentiated Wiener mass of the density of ζ is needed. -/
theorem TimeData.direction_path (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s)
    (h : ∀ s, Inputs μ (atScale P (l s) (d.nonneg s)) (R s)
      (B s) (L s) (Y s) (e s) (w s) (t s) F M T)
    (hx : ∀ s, (d.x s).val = B s + L s + Y s)
    (hz : ∀ s, Scaled μ (R s) (density (l s) (d.z s).val) (b s) V)
    (ha : ∀ s, b s ≤ a) (hb : ∀ s, e s+w s+t s ≤ r)
    (hs : r * moment μ (F+M+T) + a * bracket μ 0 V ≤ 1/32) :
    ∃ W : ℝ → C(J, Jet E 1), Integrable W μ ∧
      ∃ p : ∀ s, Direction μ (atScale P (l s) (d.nonneg s)) (R s) (e s) (w s) (t s)
        F M T (fun k => W k s), (∀ s, (p s).x = d.x s) ∧ (∀ s, (p s).z = d.z s) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hsmall := (envelope_size (r := r) (a := a) (μ := μ) (h j).joint.right
    (hz j).right).trans hs
  have he (s : J) : Scaled μ (R s) (d.envelope s) 1 (r • (F+M+T) + a • V) := by
    rw [TimeData.envelope,hx]
    exact ((h s).joint.relax (hb s) (h s).joint.right (Eventually.of_forall fun _ => le_rfl)).add
      ((hz s).relax (ha s) (hz s).right (Eventually.of_forall fun _ => le_rfl))
  obtain ⟨W,hW⟩ := d.exists_direction hm hr hsmall he
  exact ⟨W,hW.integrable,fun s => ⟨B s,L s,Y s,h s,d.x s,d.z s,hx s,hW.slices s,hW.sum s⟩,
    fun _ => rfl,fun _ => rfl⟩

/-- The slow–wave mixed term needs only the background inputs. -/
theorem TimeData.cross_path (d : TimeData μ P l) (hm : StripMeasure μ)
    (hr : ∀ s, 0 ≤ R s)
    (h : ∀ s, Inputs μ (atScale P (l s) (d.nonneg s)) (R s)
      (B s) (L s) (Y s) (e s) (w s) (t s) F M T)
    (hx : ∀ s, (d.x s).val = B s)
    (hz : ∀ s, (d.z s).val = L s + Y s)
    (hb : ∀ s, e s+w s+t s ≤ r) (hs : r * moment μ (F+M+T) ≤ 1/32) :
    ∃ W : ℝ → C(J, Jet E 1), Integrable W μ ∧
      ∃ p : ∀ s, Cross μ (atScale P (l s) (d.nonneg s)) (R s) (e s) (w s) (t s)
        F M T (fun k => W k s), (∀ s, (p s).x = d.x s) ∧ (∀ s, (p s).z = d.z s) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hu := (h j).joint.right
  have hsmall : bracket μ 0 (r • (F+M+T)) ≤ 1/32 := by
    apply (moment_zero_bound (show Measurable (r • (F+M+T)) from measurable_const.fun_mul hu)).trans
    rwa [moment_scale _ hu]
  have he (s : J) : Scaled μ (R s) (d.envelope s) 1 (r • (F+M+T)) := by
    rw [TimeData.envelope,hx,hz]
    obtain ⟨h₁,h₂⟩ := two_inputs (h s)
    have hh := h₁.add h₂
    refine hh.mono hh.left (measurable_const.fun_mul hu)
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun k => ?_)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
    rw [← add_mul,← add_assoc]
    exact mul_le_mul_left (hb s) _
  obtain ⟨W,hW,hi,he⟩ := d.exists_cross hm hr hsmall he
  exact ⟨W,hW,fun s => ⟨B s,L s,Y s,h s,d.x s,d.z s,hx s,hz s,hi s,he s⟩,
    fun _ => rfl,fun _ => rfl⟩


variable {W : ℝ → C(J, Jet E 1)} {V₀ V₁ : Profile}

omit [T2Space J] [SecondCountableTopology J] [Nonempty J] in
theorem TimeData.realized (d : TimeData μ P l) (hi : Integrable W μ)
    (p : ∀ s, Direction μ (atScale P (l s) (d.nonneg s)) (R s) (e s) (w s) (t s)
      F M T (fun k => W k s))
    (hx : ∀ s, (p s).x = d.x s) (hz : ∀ s, (p s).z = d.z s) :
    Represents μ d.diff W := by
  refine ⟨hi,fun s => (p s).integrable,?_⟩
  intro s a y
  have he := (p s).evaluates a y
  rw [hx s,hz s] at he
  exact he

set_option maxRecDepth 4000 in
/-- The energy estimate on J with the actual synthesized coefficient,
starting from the normalized background and direction inputs. -/
theorem TimeData.late_energy (d : TimeData μ P l) {L₀ ε : ℝ} {w : J → ℝ} {A D : ℝ≥0∞}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (hε : 0 ≤ ε) (hw : ∀ s, 0 < w s) (hl : 2 ≤ L₀)
    (hδ : Real.sqrt ε ≤ (L₀⁻¹)^76) (hr : ∀ s, w s ≤ 2*(L₀⁻¹)^78)
    (h : ∀ s, Inputs μ (atScale P (l s) (d.nonneg s)) (R s)
      (B s) (L s) (Y s) (ENNReal.ofReal (ε^3)) (ENNReal.ofReal (w s))
        (ENNReal.ofReal (L₀^2*(w s)^2)) F M T)
    (hx : ∀ s, (d.x s).val = B s + L s + Y s)
    (hz : ∀ s, Scaled μ (R s) (density (l s) (d.z s).val) (b s) U)
    (ha : ∀ s, b s ≤ a)
    (hb : ∀ s, ENNReal.ofReal (ε^3) + ENNReal.ofReal (w s) +
      ENNReal.ofReal (L₀^2*(w s)^2) ≤ r)
    (hs : r * moment μ (F+M+T) + a * bracket μ 0 U ≤ 1/32)
    (hv : ∀ s, Scaled μ (R s) (GraphLinear.tau P (d.z s).val) (ENNReal.ofReal (w s)) V)
    (hM : moment μ M ≤ A) (hV : moment μ V ≤ ENNReal.ofReal (L₀^5) * D) :
    ∃ W err, Represents μ d.diff W ∧
      supWeight (fun s => w₂ ε (w s)) R (energyPath P W) ≤ᵐ[μ] leading P A V + err ∧
      moment μ err ≤ energyCost P (moment μ (F+M+T)) * (ENNReal.ofReal ((L₀⁻¹)^71) * D) := by
  obtain ⟨W,hi,p,hX,hZ⟩ := d.direction_path hm hR h hx hz ha hb hs
  obtain ⟨err,he,herr⟩ := T₁_uniform hm hR hε hw hl hδ hr p
    (fun s => by rw [hZ s]; exact hv s) hb (le_self_add.trans hs) hM hV
  exact ⟨W,err,d.realized hi p hX hZ,he,herr⟩

/-- Both vertical jet controls for the same representative. -/
theorem TimeData.graph (d : TimeData μ P l)
    {d₀ d₁ : J → ℝ≥0∞} {b₀ b₁ : J → ℝ} {c : ℝ≥0∞}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (h : ∀ s, Inputs μ (atScale P (l s) (d.nonneg s)) (R s)
      (B s) (L s) (Y s) (e s) (w s) (t s) F M T)
    (hx : ∀ s, (d.x s).val = B s + L s + Y s)
    (hz : ∀ s, Scaled μ (R s) (density (l s) (d.z s).val) (b s) U)
    (ha : ∀ s, b s ≤ a) (hb : ∀ s, e s+w s+t s ≤ r)
    (hs : r * moment μ (F+M+T) + a * bracket μ 0 U ≤ 1/32)
    (hz₀ : ∀ s, Scaled μ (R s) (value (d.z s).val 0) (d₀ s) V₀)
    (hz₁ : ∀ s, Scaled μ (R s) (value (d.z s).val 1) (d₁ s) V₁)
    (hb₀ : ∀ s, 0 < b₀ s) (hb₁ : ∀ s, 0 < b₁ s)
    (hd : ∀ s, d₀ s ≤ d₁ s)
    (h₀ : ∀ s, (e s + w s + t s) * d₀ s ≤ ENNReal.ofReal (b₀ s) * c)
    (h₁ : ∀ s, (e s + w s + t s) * d₁ s ≤ ENNReal.ofReal (b₁ s) * c) :
    ∃ W, Represents μ d.diff W ∧
      supWeight b₀ R (valuePath W 0) ≤ᵐ[μ] graphControl (K₀ P * c) μ r (F+M+T) V₀ ∧
      supWeight b₁ R (valuePath W 1) ≤ᵐ[μ]
        graphControl (K₁ P * c) μ r (F+M+T) V₁ + graphControl (K₁ P * c) μ r (F+M+T) V₀ := by
  obtain ⟨W,hi,p,hX,hZ⟩ := d.direction_path hm hR h hx hz ha hb hs
  exact ⟨W,d.realized hi p hX hZ,T₁_graph_uniform hm hR p
    (fun s => by rw [hZ s]; exact hz₀ s) (fun s => by rw [hZ s]; exact hz₁ s)
    hb (le_self_add.trans hs) hb₀ hb₁ hd h₀ h₁⟩

/-- The slow–wave interaction, starting from the inputs on either
interval and estimating the integral of the normalized time supremum. -/
theorem TimeData.mixed (d : TimeData μ P l) {w : J → ℝ} {e : ℝ≥0∞}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (h : ∀ s, Inputs μ (atScale P (l s) (d.nonneg s)) (R s)
      (B s) (L s) (Y s) e (ENNReal.ofReal (w s)) (t s) F M T)
    (hx : ∀ s, (d.x s).val = B s)
    (hz : ∀ s, (d.z s).val = L s + Y s)
    (hb : ∀ s, e + ENNReal.ofReal (w s) + t s ≤ r)
    (hs : r * moment μ (F+M+T) ≤ 1/32) (hw : ∀ s, 0 < w s)
    (ht : ∀ s, t s ≤ ENNReal.ofReal (w s))
    (hu : ∀ s, ENNReal.ofReal (w s)+t s ≤ 1) :
    ∃ W : ℝ → C(J, Jet E 1), Integrable W μ ∧
      (∀ s a (y : E), component E 1 0 (synth μ (fun k => W k s) a) y =
        Q (atScale P (l s) (d.nonneg s)) (d.x s + d.z s) a y -
        Q (atScale P (l s) (d.nonneg s)) (d.x s) a y -
        Q (atScale P (l s) (d.nonneg s)) (d.z s) a y) ∧
      moment μ (supWeight w R (normPath W)) ≤
        (2*e) * (mixedCost P * (moment μ (F+M+T) * 2 * moment μ (F+M+T)) +
          residualCost P * (moment μ (F+M+T) * moment μ (F+M+T) * moment μ (F+M+T) * 2)) := by
  obtain ⟨W,hi,p,hX,hZ⟩ := d.cross_path hm hR h hx hz hb hs
  refine ⟨W,hi,?_,r₄_uniform hm hR p hb hs hw ht hu⟩
  intro s a y
  have he := (p s).evaluates a y
  rw [hX s,hZ s] at he
  exact he


omit [T2Space J] in
/-- The energy and vertical estimates select the same path up to
one exceptional set, even if their constructions are run separately. -/
theorem TimeData.unique {W' : ℝ → C(J, Jet E 1)} (d : TimeData μ P l) (hm : StripMeasure μ)
    (hW : Represents μ d.diff W) (hV : Represents μ d.diff W') :
    W =ᵐ[μ] W' := by
  let φ := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : space μ P.L E))
  have he (s : J) : ∀ᵐ k ∂μ, W k s = W' k s :=
    BackgroundRemainder.jet_unique hm φ.pieces φ.unique (hW.slices s) (hV.slices s)
      (fun a y => (hW.sum s a y).unique (hV.sum s a y))
  filter_upwards [ae_all_iff.mpr fun n => he (TopologicalSpace.denseSeq J n)] with k hk
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq J).equalizer
    (W k).continuous (W' k).continuous (funext hk))

end Gsqg.SourceCoupling
