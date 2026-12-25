module

public import Gsqg.SourceCoupling

@[expose] public section

/-!
# Time envelopes for the sources in Lemma 5.8

The constants are unchanged under variations of λ. The common
exceptional set is obtained after identifying each Fourier density
through its inverse transform, prior to integration.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.SourceCoupling
open GraphFrequency Mixed SourceMajorant VerticalJet
open Wiener (analytic star measurable_star measurable_sandwich)
open GraphLinear (Data tau)
open StarProduct (synth)

variable {μ : Measure ℝ} [SigmaFinite μ] {ρ : ℝ}
  {E : Set ℝ} [CompactSpace E] {P : Data E} {x z : GraphLinearJet.space μ P.L E}
  {F M T V U V₀ V₁ : Profile} {e w t A r a b : ℝ≥0∞}
  {B L Y : ℝ → Jet E 1} {G : ℕ → ℝ → Jet E 1}

/-- This error excludes the leading translations. -/
def energyError (P : Data E) (μ : Measure ℝ) (r a : ℝ≥0∞) (U V : Profile) : Profile :=
  a • ((2 * H P) • star μ U V + (15 * D P) • tailCore μ r U V)

def energyCost (P : Data E) (m : ℝ≥0∞) :=
  2 * H P * m + 15 * D P * (m * m * 2)

theorem energyCost_lt {m : ℝ≥0∞} (P : Data E) (hm : m < ⊤) : energyCost P m < ⊤ := by
  have hh := (finite_constants P).2.2
  unfold energyCost
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hh.1) hm,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hh.2)
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hm hm) (by norm_num))⟩

theorem energyError_mass (P : Data E) (hm : StripMeasure μ)
    (hu : Measurable U) (hv : Measurable V) (hs : r * moment μ U ≤ 1/32) :
    moment μ (energyError P μ r a U V) ≤ energyCost P (moment μ U) * (a * moment μ V) := by
  have h₁ : Measurable (star μ U V) := measurable_star ..
  have h₂ : Measurable (tailCore μ r U V) := measurable_sandwich ..
  have h₃ : Measurable ((2 * H P) • star μ U V) := measurable_const.fun_mul h₁
  have h₄ : Measurable ((15 * D P) • tailCore μ r U V) := measurable_const.fun_mul h₂
  rw [energyError,moment_scale _ (h₃.add h₄),moment_add h₃,moment_scale _ h₁,moment_scale _ h₂]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right (moment_star hm hu hv) _)
    (mul_le_mul_right (tail_mass hm hu hv hs) _)) _).trans_eq ?_
  unfold energyCost
  ring

set_option maxRecDepth 4000 in
/-- The power 5 is charged to the integrated error only. -/
theorem energyError_rate {l : ℝ} {d : ℝ≥0∞} (P : Data E) (hm : StripMeasure μ)
    (hu : Measurable U) (hv : Measurable V) (hs : r * moment μ U ≤ 1/32)
    (hl : 0 < l) (hV : moment μ V ≤ ENNReal.ofReal (l^5) * d) :
    moment μ (energyError P μ r (ENNReal.ofReal ((l⁻¹)^76)) U V) ≤
      energyCost P (moment μ U) * (ENNReal.ofReal ((l⁻¹)^71) * d) := by
  refine (energyError_mass P hm hu hv hs).trans (mul_le_mul_right
    ((mul_le_mul_right hV _).trans_eq ?_) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have he : (l⁻¹)^76*l^5 = (l⁻¹)^71 := by
    rw [show 76 = 71+5 from rfl,pow_add,mul_assoc,inv_pow,inv_pow,inv_mul_cancel₀
      (pow_ne_zero _ hl.ne'),mul_one]
  rw [he]

def leading (P : Data E) (A : ℝ≥0∞) (V : Profile) : Profile :=
  fun k => H P * A * (V (k-1)+V (k+1))

theorem T₁_normalized (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : Inputs μ P ρ B L Y e w t F M T) (hx : x.val = B+L+Y)
    (hz : Scaled μ ρ (tau P z.val) w V) (hmass : moment μ M ≤ A)
    (hr : e+w+t ≤ r) (hG : Coefficients P x z G)
    (hw : w*w ≤ b) (h₁ : (e+t)*w ≤ 2*a*b)
    (h₂ : (e+w+t)*(e+w+t)*w ≤ 15*a*b) :
    ∀ᵐ k ∂μ, analytic ρ k * tau P (series G) k ≤
      b * (leading P A V + energyError P μ r a (F+M+T) V) k := by
  filter_upwards [T₁_energy hm hρ h hx hz hmass hr hG] with k hk
  rw [mul_assoc A w w] at hk
  refine hk.trans ((add_le_add (mul_le_mul_right (add_le_add
    (mul_le_mul_left (mul_le_mul_right hw A) _) (mul_le_mul_left h₁ _)) _)
    (mul_le_mul_right (mul_le_mul_left h₂ _) _)).trans_eq ?_)
  simp only [leading,energyError,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def w₂ (ε w : ℝ) := w^2 + Real.sqrt ε * w

set_option maxRecDepth 4000 in
theorem late_controls {ε w l : ℝ} (hε : 0 ≤ ε) (hw : 0 ≤ w)
    (hl : 2 ≤ l) (hδ : Real.sqrt ε ≤ (l⁻¹)^76) (hr : w ≤ 2*(l⁻¹)^78) :
    let a := ENNReal.ofReal ((l⁻¹)^76)
    let b := ENNReal.ofReal (w₂ ε w)
    let e := ENNReal.ofReal (ε^3)
    let u := ENNReal.ofReal w
    let t := ENNReal.ofReal (l^2*w^2)
    u*u ≤ b ∧ (e+t)*u ≤ 2*a*b ∧ (e+u+t)*(e+u+t)*u ≤ 15*a*b ∧
      (e+u+t)*u ≤ 2*b := by
  have hp : 0 < l := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := late_regime hε hw hl hδ hr
  have hi := ENNReal.ofReal_le_ofReal h₁
  have hj := ENNReal.ofReal_le_ofReal h₂
  have hk := ENNReal.ofReal_le_ofReal h₃
  have h₀ : w*w ≤ w₂ ε w := by
    unfold w₂
    rw [sq]
    exact le_add_of_nonneg_right (by positivity)
  have ht := ENNReal.ofReal_le_ofReal h₀
  rw [sq (ε^3+w+l^2*w^2)] at hj
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ w)] at ht
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(l⁻¹)^76),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2)] at hi
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 15*(l⁻¹)^76),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 15)] at hj
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2)] at hk
  norm_num only [ENNReal.ofReal_ofNat] at hi hj hk
  exact ⟨ht,hi,hj,hk⟩


/-- Changing λ changes the kernel and graph inputs. All constants in
the bounds are independent of this scale. -/
def atScale (P : Data E) (l : ℝ) (hl : 0 ≤ l) : Data E :=
  { P with L := l, scale := hl }

/-- The three background inputs, the direction, and the inverse
transform of the actual source. No bounds on the source are assumed. -/
structure Direction (μ : Measure ℝ) [SigmaFinite μ] (P : Data E) (ρ : ℝ) (e w t : ℝ≥0∞)
    (F M T : Profile) (W : ℝ → Jet E 1) where
  B : ℝ → Jet E 1
  L : ℝ → Jet E 1
  Y : ℝ → Jet E 1
  control : Inputs μ P ρ B L Y e w t F M T
  x : GraphLinearJet.space μ P.L E
  z : GraphLinearJet.space μ P.L E
  add : x.val = B+L+Y
  integrable : Integrable W μ
  evaluates : ∀ a (y : E), HasSum (GraphDirectional.first P x z a y)
    (component E 1 0 (synth μ W a) y)

section
variable {W : ℝ → Jet E 1}

theorem Direction.resolve (h : Direction μ P ρ e w t F M T W)
    (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hr : e+w+t ≤ r) (hs : r * moment μ (F+M+T) ≤ 1/32) :
    ∃ G, Coefficients P h.x h.z G ∧ W =ᵐ[μ] series G := by
  have hx := h.control.small hρ hr hs
  rw [← h.add] at hx
  obtain ⟨G,hG⟩ := coefficients P h.x h.z hm hx
  exact ⟨G,hG,hG.identify hm h.integrable h.evaluates⟩

end

variable {J : Type*} [TopologicalSpace J] [SecondCountableTopology J]
  {R lambda : J → ℝ} {hscale : ∀ s, 0 ≤ lambda s}

def energyPath (P : Data E) (W : ℝ → C(J, Jet E 1)) (k : ℝ) : C(J, ℝ) :=
  ⟨fun s => ‖GraphLinear.energy P (component E 1 0 (W k s))‖,
    ((GraphLinear.energy P).continuous.comp
      ((component E 1 0).continuous.comp (W k).continuous)).norm⟩

def valuePath (W : ℝ → C(J, Jet E 1)) (i : ℕ) (k : ℝ) : C(J, ℝ) :=
  ⟨fun s => ‖component E 1 i (W k s)‖,
    ((component E 1 i).continuous.comp (W k).continuous).norm⟩

def normPath (W : ℝ → C(J, Jet E 1)) (k : ℝ) : C(J, ℝ) :=
  ⟨fun s => ‖W k s‖, (W k).continuous.norm⟩

variable {W : ℝ → C(J, Jet E 1)}

set_option maxRecDepth 4000 in
/-- The leading pair translates the energy control without the L⁵
loss. The estimate holds off one frequency-null set, for all times
including the joining endpoint. -/
theorem T₁_uniform {l ε : ℝ} {w : J → ℝ} {d : ℝ≥0∞}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (hε : 0 ≤ ε) (hw : ∀ s, 0 < w s) (hl : 2 ≤ l)
    (hδ : Real.sqrt ε ≤ (l⁻¹)^76) (hr : ∀ s, w s ≤ 2*(l⁻¹)^78)
    (p : ∀ s, Direction μ (atScale P (lambda s) (hscale s)) (R s)
      (ENNReal.ofReal (ε^3)) (ENNReal.ofReal (w s)) (ENNReal.ofReal (l^2*(w s)^2))
      F M T (fun k => W k s))
    (hz : ∀ s, Scaled μ (R s) (tau P (p s).z.val) (ENNReal.ofReal (w s)) V)
    (ha : ∀ s, ENNReal.ofReal (ε^3) + ENNReal.ofReal (w s) +
      ENNReal.ofReal (l^2*(w s)^2) ≤ r)
    (hs : r * moment μ (F+M+T) ≤ 1/32) (hM : moment μ M ≤ A)
    (hV : moment μ V ≤ ENNReal.ofReal (l^5) * d) [Nonempty J] :
    ∃ err : Profile, supWeight (fun s => w₂ ε (w s)) R (energyPath P W) ≤ᵐ[μ]
      leading P A V + err ∧
      moment μ err ≤ energyCost P (moment μ (F+M+T)) * (ENNReal.ofReal ((l⁻¹)^71) * d) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨energyError P μ r (ENNReal.ofReal ((l⁻¹)^76)) (F+M+T) V,?_,
    energyError_rate P hm (p j).control.joint.right (hz j).right hs (by linarith) hV⟩
  refine sup_control (fun s => by have := hw s; unfold w₂; positivity) fun s => ?_
  obtain ⟨G,hG,hW⟩ := (p s).resolve hm (hR s) (ha s) hs
  obtain ⟨h₀,h₁,h₂,-⟩ := late_controls hε (hw s).le hl hδ (hr s)
  have hc := T₁_normalized hm (hR s) (p s).control (p s).add (hz s) hM
    (ha s) hG h₀ h₁ h₂
  filter_upwards [hc,hW] with k hk he
  change analytic (R s) k * ENNReal.ofReal ‖GraphLinear.energy P
    (component E 1 0 (W k s))‖ ≤ _
  change W k s = _ at he
  rw [he,ofReal_norm,GraphLinear.energy_eNorm]
  exact hk


def graphControl (c : ℝ≥0∞) (μ : Measure ℝ) (r : ℝ≥0∞) (U Z : Profile) :=
  c • body μ r U Z

theorem graphControl_mass (hm : StripMeasure μ) (hu : Measurable U) (hv : Measurable V)
    (hs : r * moment μ U ≤ 1/32) :
    moment μ (graphControl a μ r U V) ≤ a * (moment μ U * 2 * moment μ V) := by
  have hb : Measurable (body μ r U V) := measurable_sandwich ..
  rw [graphControl,moment_scale _ hb]
  exact mul_le_mul_right (body_mass hm hu hv hs) _

/-- On J the two output denominators are w₂Λᵢ and the multiplier
a is 2. On I the common denominator is ωₑ and a is Qᶜε². -/
theorem T₁_graph_uniform {e w t d₀ d₁ : J → ℝ≥0∞} {b₀ b₁ : J → ℝ}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (p : ∀ s, Direction μ (atScale P (lambda s) (hscale s)) (R s)
      (e s) (w s) (t s) F M T (fun k => W k s))
    (hz₀ : ∀ s, Scaled μ (R s) (value (p s).z.val 0) (d₀ s) V₀)
    (hz₁ : ∀ s, Scaled μ (R s) (value (p s).z.val 1) (d₁ s) V₁)
    (ha : ∀ s, e s + w s + t s ≤ r)
    (hs : r * moment μ (F+M+T) ≤ 1/32)
    (hb₀ : ∀ s, 0 < b₀ s) (hb₁ : ∀ s, 0 < b₁ s)
    (hd : ∀ s, d₀ s ≤ d₁ s)
    (h₀ : ∀ s, (e s + w s + t s) * d₀ s ≤ ENNReal.ofReal (b₀ s) * a)
    (h₁ : ∀ s, (e s + w s + t s) * d₁ s ≤ ENNReal.ofReal (b₁ s) * a) :
    supWeight b₀ R (valuePath W 0) ≤ᵐ[μ] graphControl (K₀ P * a) μ r (F+M+T) V₀ ∧
    supWeight b₁ R (valuePath W 1) ≤ᵐ[μ]
      graphControl (K₁ P * a) μ r (F+M+T) V₁ + graphControl (K₁ P * a) μ r (F+M+T) V₀ := by
  have h (s : J) : ∀ᵐ k ∂μ,
      analytic (R s) k * ENNReal.ofReal (valuePath W 0 k s) ≤ K₀ P *
        ((e s+w s+t s) * d₀ s * body μ r (F+M+T) V₀ k) ∧
      analytic (R s) k * ENNReal.ofReal (valuePath W 1 k s) ≤ K₁ P *
        ((e s+w s+t s) * d₁ s * body μ r (F+M+T) V₁ k +
          (e s+w s+t s) * d₀ s * body μ r (F+M+T) V₀ k) := by
    obtain ⟨G,hG,hW⟩ := (p s).resolve hm (hR s) (ha s) hs
    have hc := T₁_graph hm (hR s) (p s).control (p s).add (hz₀ s) (hz₁ s) (ha s) hG
    filter_upwards [hc,hW] with k hk he
    change W k s = _ at he
    simp only [valuePath,ContinuousMap.coe_mk,he,ofReal_norm]
    exact hk
  constructor
  · refine sup_control hb₀ fun s => ?_
    filter_upwards [h s] with k hk
    refine hk.1.trans ((mul_le_mul_right (mul_le_mul_left (h₀ s) _) _).trans_eq ?_)
    simp only [graphControl,Pi.smul_apply,smul_eq_mul]
    ring
  · refine sup_control hb₁ fun s => ?_
    filter_upwards [h s] with k hk
    have h' := (mul_le_mul_right (hd s) _).trans (h₁ s)
    refine hk.2.trans ((mul_le_mul_right (add_le_add (mul_le_mul_left (h₁ s) _)
      (mul_le_mul_left h' _)) _).trans_eq ?_)
    simp only [graphControl,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem graph_late_payment {v u t b C : ℝ≥0∞} (h : (v+u+t)*u ≤ 2*b) :
    (v+u+t)*(u*C) ≤ b*C*2 := by
  rw [← mul_assoc]
  exact (mul_le_mul_left h C).trans_eq (by ac_rfl)

theorem graph_early_payment {v u t b δ C : ℝ≥0∞} (h : v+u+t ≤ δ) :
    (v+u+t)*(b*C) ≤ b*(C*δ) :=
  (mul_le_mul_left h _).trans_eq (by ac_rfl)

/-- The mixed source identified by its inverse transform alone. -/
structure Cross (μ : Measure ℝ) [SigmaFinite μ] (P : Data E) (ρ : ℝ) (e w t : ℝ≥0∞)
    (F M T : Profile) (W : ℝ → Jet E 1) where
  B : ℝ → Jet E 1
  L : ℝ → Jet E 1
  Y : ℝ → Jet E 1
  control : Inputs μ P ρ B L Y e w t F M T
  x : GraphLinearJet.space μ P.L E
  z : GraphLinearJet.space μ P.L E
  slow : x.val = B
  wave : z.val = L+Y
  integrable : Integrable W μ
  evaluates : ∀ a (y : E), component E 1 0 (synth μ W a) y =
    Q P (x+z) a y - Q P x a y - Q P z a y

theorem Cross.bound {Y₀ : ℝ → Jet E 1} (h : Cross μ P ρ e w t F M T Y₀)
    (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hr : e+w+t ≤ r) (hs : r * moment μ (F+M+T) ≤ 1/32) (hw : w+t ≤ 1) :
    ∀ᵐ k ∂μ, analytic ρ k * ‖Y₀ k‖ₑ ≤ e*(w+t) * r₄Major P μ r (F+M+T) k := by
  obtain ⟨X,hX,hb⟩ := r₄ hm hρ h.control h.slow h.wave hr hs hw
  let φ := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : GraphLinearJet.space μ P.L E))
  have eq := BackgroundRemainder.jet_unique hm φ.pieces φ.unique h.integrable hX.integrable
    (fun a y => (h.evaluates a y).trans (hX.evaluates a y).symm)
  filter_upwards [hb,eq] with k hk he
  rw [he]
  exact (mul_le_mul_right (jet_bound X P.L k).2 _).trans hk


/-- This uses b=w on J or b=ωₑ on I. Given t≤w, the mixed
source has moment at most 2e times a constant uniform in time. -/
theorem r₄_uniform {w : J → ℝ} {t : J → ℝ≥0∞}
    (hm : StripMeasure μ) (hR : ∀ s, 0 ≤ R s)
    (p : ∀ s, Cross μ (atScale P (lambda s) (hscale s)) (R s)
      e (ENNReal.ofReal (w s)) (t s) F M T (fun k => W k s))
    (ha : ∀ s, e + ENNReal.ofReal (w s) + t s ≤ r)
    (hs : r * moment μ (F+M+T) ≤ 1/32) (hw : ∀ s, 0 < w s)
    (ht : ∀ s, t s ≤ ENNReal.ofReal (w s))
    (hu : ∀ s, ENNReal.ofReal (w s)+t s ≤ 1) [Nonempty J] :
    moment μ (supWeight w R (normPath W)) ≤
      (2*e) * (mixedCost P * (moment μ (F+M+T) * 2 * moment μ (F+M+T)) +
        residualCost P * (moment μ (F+M+T) * moment μ (F+M+T) * moment μ (F+M+T) * 2)) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h : Measurable (r₄Major P μ r (F+M+T)) := by
    unfold r₄Major higher body
    exact (measurable_const.fun_mul (measurable_sandwich ..)).add
      (measurable_const.fun_mul (measurable_sandwich ..))
  refine le_trans (sup_moment (H := (2*e) • r₄Major P μ r (F+M+T)) hw ?_) ?_
  · intro s
    filter_upwards [(p s).bound hm (hR s) (ha s) hs (hu s)] with k hk
    change analytic (R s) k * ENNReal.ofReal ‖W k s‖ ≤ _
    rw [ofReal_norm]
    change analytic (R s) k * ‖W k s‖ₑ ≤
      e*(ENNReal.ofReal (w s)+t s) * r₄Major P μ r (F+M+T) k at hk
    refine hk.trans ((mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl (ht s)) _) _).trans_eq ?_)
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · rw [moment_scale _ h]
    exact mul_le_mul_right (r₄_mass P hm (p j).control.joint.right hs) _


section Inputs

variable {a : J → ℝ}

omit [SigmaFinite μ] in
theorem supWeight_scale {N : ℝ → C(J,ℝ)}
    (hN : ∀ s, Measurable fun k => N k s) (s : J) (ha : 0 < a s) :
    Scaled μ (R s) (fun k => ENNReal.ofReal (N k s)) (ENNReal.ofReal (a s))
      (supWeight a R N) := by
  refine ⟨(hN s).ennreal_ofReal,Push.measurable_weighted_sup _ _ hN,
    Eventually.of_forall fun k => ?_⟩
  have h : ENNReal.ofReal (N k s) * Push.radiusWeight (a s)⁻¹ (R s) k ≤ supWeight a R N k :=
    le_iSup (fun t => ENNReal.ofReal (N k t) * Push.radiusWeight (a t)⁻¹ (R t) k) s
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  have he : Push.radiusWeight (a s)⁻¹ (R s) k =
      ENNReal.ofReal (a s)⁻¹ * analytic (R s) k :=
    ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)
  simp only [Pi.mul_apply]
  rw [he,mul_left_comm (ENNReal.ofReal (a s)),← mul_assoc (ENNReal.ofReal (a s)),
    ← ENNReal.ofReal_mul ha.le,mul_inv_cancel₀ ha.ne',ENNReal.ofReal_one,one_mul,mul_comm]

def densityPath (hl : Continuous lambda) (W : ℝ → C(J, Jet E 1)) (k : ℝ) : C(J, ℝ) :=
  ⟨fun s => ‖W k s‖ * (1 + lambda s * |k|),
    (W k).continuous.norm.mul (continuous_const.add (hl.mul continuous_const))⟩

omit [SigmaFinite μ] in
theorem density_scale (hl : Continuous lambda) (s : J) (hs : 0 ≤ lambda s)
    (hW : ∀ s, StronglyMeasurable fun k => W k s) (ha : 0 < a s) :
    Scaled μ (R s) (KernelSeries.density (lambda s) (fun k => W k s)) (ENNReal.ofReal (a s))
      (supWeight a R (densityPath hl W)) := by
  have he : KernelSeries.density (lambda s) (fun k => W k s) =
      fun k => ENNReal.ofReal (densityPath hl W k s) := by
    funext k
    simp only [KernelSeries.density,Wiener.horizontal,densityPath,ContinuousMap.coe_mk,
      ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,
      ENNReal.ofReal_add zero_le_one (mul_nonneg hs (abs_nonneg _)),ENNReal.ofReal_one]
  rw [he]
  exact supWeight_scale (N := densityPath hl W)
    (fun t => (hW t).norm.measurable.mul
      (measurable_const.add (measurable_const.mul continuous_abs.measurable))) s ha

omit [SigmaFinite μ] in
theorem energy_scale (P : Data E) (s : J)
    (hW : ∀ s, StronglyMeasurable fun k => W k s) (ha : 0 < a s) :
    Scaled μ (R s) (tau P fun k => W k s) (ENNReal.ofReal (a s))
      (supWeight a R (energyPath P W)) := by
  have hm (t : J) : Measurable fun k => energyPath P W k t :=
    ((GraphLinear.energy P).continuous.comp_stronglyMeasurable
      ((component E 1 0).continuous.comp_stronglyMeasurable (hW t))).norm.measurable
  have hh := supWeight_scale (μ := μ) (N := energyPath P W) (R := R) hm s ha
  simp only [energyPath,ContinuousMap.coe_mk,ofReal_norm,GraphLinear.energy_eNorm] at hh
  exact hh

omit [SigmaFinite μ] in
theorem value_scale (s : J) (i : ℕ)
    (hW : ∀ s, StronglyMeasurable fun k => W k s) (ha : 0 < a s) :
    Scaled μ (R s) (value (fun k => W k s) i) (ENNReal.ofReal (a s))
      (supWeight a R (valuePath W i)) := by
  have hm (t : J) : Measurable fun k => valuePath W i k t :=
    ((component E 1 i).continuous.comp_stronglyMeasurable (hW t)).norm.measurable
  have hh := supWeight_scale (μ := μ) (N := valuePath W i) (R := R) hm s ha
  simp only [valuePath,ContinuousMap.coe_mk,ofReal_norm] at hh
  exact hh

end Inputs

end Gsqg.SourceCoupling
