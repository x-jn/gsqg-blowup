module

public import Gsqg.GeneralExterior
public import Gsqg.GeneralClock
public import Gsqg.LateExteriorIdentity
public import Gsqg.LateSourceReality

@[expose] public section

/-!
# The same exterior fields in the spectral and physical late equations

For the independent paths (H3) and (H4) the comparison interval uses
the clamped inverse clock. On the actual terminal interval the clamp
is inactive. The spectral composition then synthesizes the prescribed
potential, including the reciprocal speed and the smooth subtraction
on the slow graph. No input coefficient is removed before composition.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.GeneralExteriorIdentity

open GeneralInputs (Params)
open GeneralExterior (Fields coarse src potential)
open GeneralClock (Clock rate)
open ExteriorPotential (projectedReal projected constant)
open ExteriorSmooth (order)
open StripSourceSix (LateData Input)
open LateExteriorSpectrum (Model exterior late late_physical)
open LateExteriorIdentity (extend clamp_val displace slow)
open ClockCoefficients (Window inverseTime)
open ClockContinuity (lam vel first Coefficients)
open StripTimes (exponent)
open TimeChange (transverse)
open Weighted (Front both)
open LateExteriorLimit (Space eval)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f : ℝ} (h : Fields s) (b : Clock s lo hi f)

/-- Full physical-time model, using the very same cutoff and rough
representative that determine the early solution. -/
def model : Model (GeneralInputs.Datum s) s.I s.α :=
  let scales := ExteriorSmooth.scales_of_choice h.order
    (zero_lt_one.trans_le (ExteriorPotential.const_ge h.valid.hV)) h.scale h.cut
  Model.ofRough h.valid.alpha h.valid.upper
    (ExteriorPotential.family (coarse s).continuous h.radius h.cutoff h.size
      h.scale h.valid.hV (ExteriorSmooth.order_bounds h.order).1)
    scales (ExteriorSmooth.window_cut scales.pos) (src s).continuous h.valid.hg'
    s.R_pos.le (fun z => z.1.rough z.2)

theorem balanced : LateSourceReality.Balanced (model h) := by
  refine ⟨fun w x y => ?_,fun w => w.1.even w.2⟩
  exact ExteriorPotential.real_and_even (w.1.p w.2) h.radius h.valid.hV h.scale h.order x y

/-- Both the smooth and the combined input are paths on the fixed
comparison clock. Their data converge in the integral of the uniform
time norm for every convergent sequence of physical inputs. -/
def path (J : Model (GeneralInputs.Datum s) s.I s.α) : GeneralInputs.Datum s → LateExteriorLimit.Path (Window s.Q) :=
  late J b.coefficients b.pos (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

theorem path_continuous (J : Model (GeneralInputs.Datum s) s.I s.α) :
    Continuous fun x => (path b J x).data :=
  LateExteriorSpectrum.late_continuous J b.coefficients b.pos (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

theorem convergence {r : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s} (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (path b (model h).smooth (r n)).data) atTop
        (𝓝 (path b (model h).smooth x).data) ∧
    Tendsto (fun n => (path b (model h) (r n)).data) atTop (𝓝 (path b (model h) x).data) :=
  ⟨((path_continuous b (model h).smooth).tendsto x).comp hr,
    ((path_continuous b (model h)).tendsto x).comp hr⟩

local instance window_nonempty (q : ℝ) : Nonempty (Window q) :=
  ⟨⟨0,neg_nonpos.mpr (sq_nonneg q),le_rfl⟩⟩

theorem even (x : GeneralInputs.Datum s) : LateSourceReality.EvenPath (path b (model h) x) := by
  unfold path late
  exact (balanced h).path _ _ _ x

theorem even_smooth (x : GeneralInputs.Datum s) :
    LateSourceReality.EvenPath (path b (model h).smooth x) := by
  unfold path late
  exact (balanced h).background.path _ _ _ x

/-- Restrict the physical fields and the identical clock for the local estimates. -/
def localData (x : GeneralInputs.Datum s) : LateData s.α (constant s.CV) s.c₁ lo s.CM s.l where
  t₀ := b.joining x
  T := s.T
  f := f
  H := s.H
  S := FirstScale.duration s.c₀ f s.L
  C' := s.C
  γ := s.γ
  g := x.frame.g
  b := x.b₀
  bstar := transverse x.frame
  floor := b.frequency.1
  thin := h.valid.hg'
  late := (b.join x).late
  join := (b.join x).boundary
  φ t := ExteriorPotential.potential (x.p (extend (b.mem x).1 t))
  θ t := x.θ (extend (b.mem x).1 t)
  smooth t := ExteriorPotential.gevrey (x.p (extend (b.mem x).1 t))
    h.radius h.cutoff h.size h.scale h.valid.hV
  rough t := x.rough (extend (b.mem x).1 t)

def input (x : GeneralInputs.Datum s) : Input (Icc (b.joining x) s.T) :=
  (localData h b x).input h.valid.alpha h.valid.upper
    (zero_lt_one.trans_le (ExteriorPotential.const_ge h.valid.hV))
    (zero_le_one.trans h.valid.hM) b.positive h.cut

theorem theta_continuous (x : GeneralInputs.Datum s) :
    Continuous (localData h b x).θ :=
  x.θ.continuous.comp (continuous_subtypeVal.subtype_mk _)

theorem jets_measurable (x : GeneralInputs.Datum s) (n : ℕ) (hn : n ≤ order s.M) :
    let d := localData h b x
    Measurable (fun p : Icc d.t₀ d.T × ℝ => ExteriorSmooth.evalJets (d.φ p.1) n p.2) := by
  have he : Continuous (extend (T := s.T) (b.mem x).1) :=
    continuous_subtypeVal.subtype_mk _
  have a := ExteriorPotential.family (x.p.continuous.comp he) h.radius h.cutoff
    h.size h.scale h.valid.hV (ExteriorSmooth.order_bounds h.order).1
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Icc (b.joining x) s.T =>
      ExteriorSmooth.evalJets (ExteriorPotential.potential (x.p (extend (b.mem x).1 t))) n)
    (a.cont n hn) (fun t => ((a.data t).slice n hn).smooth.continuous.measurable)

theorem continuous_rate (x : GeneralInputs.Datum s) :
    let d := localData h b x
    ContinuousOn (TimeChange.speed s.α d.H d.T d.g) (Icc d.t₀ d.T) :=
  (b.join x).continuous

def stream (x : GeneralInputs.Datum s) := LateSlowPiece.stream s.M (fun t => x.p t)

def graphValue (t : s.I) (x : GeneralInputs.Datum s) (ν r y z w : ℝ) : ℂ :=
  ν⁻¹ • (projected (x.p t) s.M r (y+z : ℝ) +
    (ExteriorJets.potential s.α (x.θ t) (r,y+z) : ℂ) -
    projected (x.p t) s.M r (y+w : ℝ))

theorem graphValue_re (t : s.I) (x : GeneralInputs.Datum s) (ν r y z w : ℝ) :
    (graphValue t x ν r y z w).re =
      (potential x t (r,y+z) - stream x t (r,y+w)) / ν := by
  unfold stream LateSlowPiece.stream potential
  rw [EarlyTransport.read_at,EarlyTransport.read_at]
  simp only [graphValue,projectedReal,Complex.real_smul,Complex.mul_re,Complex.sub_re,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]
  rw [mul_comm]

theorem point (x : GeneralInputs.Datum s) (t : Icc (b.joining x) s.T) (r y z w : ℝ) :
    let d := input h b x
    d.physical t r (y+z) - StripSourceResidual.potential d t r ((y:ℂ) + (w:ℂ)) =
      graphValue (extend (b.mem x).1 t) x (rate x t) (r / TimeChange.freq f s.T x.frame.g t)
        y z w := by
  dsimp only
  rw [← Complex.ofReal_add,graphValue,smul_sub]
  rfl

section Inverse

variable {q : ℝ}
    (hc : Coefficients s.α s.H f q (fun x : GeneralInputs.Datum s => x.frame) (fun x => x.b₀) b.joining)

theorem at_window (x : GeneralInputs.Datum s) (σ : Window q) (r y z w : ℝ) :
    let t := inverseTime hc (fun i => (b.mem i).1) (x,σ)
    exterior (model h) hc (fun i => (b.mem i).1) x σ r y z w =
      graphValue t x (rate x t) (r / TimeChange.freq f s.T x.frame.g t) y z w := by
  rfl

theorem inverse_eq (x : GeneralInputs.Datum s) (σ : Window q) (hσ : first s.T rate b.joining x ≤ (σ:ℝ)) :
    (inverseTime hc (fun i => (b.mem i).1) (x,σ):ℝ) =
      TimeChange.physical (b.joining x) s.T (rate x) σ := by
  change TimeChange.physical (b.joining x) s.T (rate x)
    (max σ.val (first s.T rate b.joining x)) = _
  rw [max_eq_left hσ]

theorem exterior_re (x : GeneralInputs.Datum s) (σ : Window q) (r y z w : ℝ)
    (hσ : first s.T rate b.joining x ≤ (σ:ℝ)) :
    let t := TimeChange.physical (b.joining x) s.T (rate x) σ
    let X := r / TimeChange.freq f s.T x.frame.g t
    (exterior (model h) hc (fun i => (b.mem i).1) x σ r y z w).re =
      (potential x t (X,y+z) - stream x t (X,y+w)) / rate x t := by
  dsimp only
  rw [at_window,graphValue_re,inverse_eq b hc x σ hσ]

end Inverse

open StripSourceResidual (back)
open StripSourceTransfer (Coeff Span RealValued align)

variable {p : LateSpace.Params} {F : Front}
    (hp : Coefficients s.α s.H f p.Q (fun i : GeneralInputs.Datum s => i.frame) (fun i => i.b₀) b.joining)
    (x : GeneralInputs.Datum s) (hs : p.a = first s.T rate b.joining x)

include hs in
theorem clamp_ge (t : Span p) : first s.T rate b.joining x ≤ (p.clamp t).val := by
  rw [clamp_val,← hs]
  exact t.property.1

theorem inverse_back (t : Span p) :
    inverseTime hp (fun i => (b.mem i).1) (x,p.clamp t) =
      extend (b.mem x).1 (back (localData h b x) (align hs t)) := by
  apply Subtype.ext
  rw [inverse_eq b hp x _ (clamp_ge b x hs t),clamp_val]
  rfl

variable (B Z : Span p → Coeff F) (z : LateSpace.Space F p)

def aligned : LateSourceScale.Field F p :=
  let τ := back (localData h b x) ∘ align hs
  LateSourceExterior.full (input h b x) τ B Z z

variable (hB : ∀ t, RealValued (F := F) (B t))

include hB in
theorem aligned_eq (t : Span p) (r : ℝ) (y : both F) :
    aligned h b x hs B Z z t r y =
      exterior (model h) hp (fun i => (b.mem i).1) x (p.clamp t) r y
        (displace Z z t r y) (slow B t r y) := by
  dsimp only [aligned,LateSourceExterior.full,LateSourcePhysical.read]
  rw [hB t r,at_window,inverse_back h b hp x hs t]
  exact point h b x (back (localData h b x) (align hs t)) r y
    (displace Z z t r y) (slow B t r y)

include hB hp in
theorem aligned_re (t : Span p) (r : ℝ) (y : both F) :
    let T := TimeChange.physical (b.joining x) s.T (rate x) t
    let X := r / TimeChange.freq f s.T x.frame.g T
    (aligned h b x hs B Z z t r y).re =
      (potential x T (X,y.val+displace Z z t r y) -
        stream x T (X,y.val+slow B t r y)) / rate x T := by
  dsimp only
  rw [aligned_eq h b hp x hs B Z z hB,
    exterior_re h b hp x _ _ _ _ _ (clamp_ge b x hs t),clamp_val]

variable (hj : ∀ i : GeneralInputs.Datum s, TimeChange.freq f s.T i.frame.g (b.joining i) =
      p.Q ^ exponent s.α)
    (hc : ∀ i : GeneralInputs.Datum s, TimeChange.Late (b.joining i) s.T s.α s.C s.l p.Q
      (FirstScale.duration s.c₀ f s.L) f i.frame.g i.b₀ (transverse i.frame) (rate i))

include hB in
/-- On the true span the spectral source realizes the difference of the
physical potentials. This identity still includes the full horizontal
constant in the data before composition. -/
theorem aligned_realizes (he : F.ε ≤ 1/10)
    (V W : Space p.I (both F)) (hV : ‖V‖ ≤ 1/32) (hW : ‖W‖ ≤ 1/32)
    (hv : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y V = (displace Z z t r y : ℂ))
    (hw : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y W = (slow B t r y : ℂ)) :
    let d := model h
    let P := late d.smooth hp b.pos (fun i => (b.mem i).1) hj hc x
    let R := late d hp b.pos (fun i => (b.mem i).1) hj hc x
    LateSourceScale.Realizes p (LateExteriorBounds.term p he P R V W) (aligned h b x hs B Z z) := by
  intro d P R
  have h' := LateExteriorBounds.realizes he P R V W hV hW
  have hu (t : Span p) (r : ℝ) (y : both F) :
      aligned h b x hs B Z z t r y = LateExteriorLimit.physical P R V W r (p.clamp t) y :=
    (aligned_eq h b hp x hs B Z z hB t r y).trans
      (late_physical d hp b.pos (fun i => (b.mem i).1) hj hc he x _ r y hV hW
        (hv t r y) (hw t r y)).symm
  refine ⟨h'.joint,h'.integrable,fun t r y => ?_⟩
  rw [hu,hu]
  exact h'.values t r y

section Source

open LateSourceLimit (Wave Background AnalyticAt SmallAt graph backward_small)
open LateQuadraticLimit (backward)

variable {T Λ ℓ C D ρ : ℝ} (hd : 8 ≤ s.d)
  (w : Wave T p.Q Λ ℓ) (g : Background p.Q F)
  (hP : g.P = late (model h).smooth hp b.pos (fun i => (b.mem i).1) hj hc x)
  (hR : g.R = late (model h) hp b.pos (fun i => (b.mem i).1) hj hc x)
  (he : F.ε ≤ 1/10) (hρ : 0 < ρ) (ag : AnalyticAt ρ C g)
  (az : LateRadiusLimit.Analytic ρ D (LateSourceLimit.input z))
  (small : SmallAt w g (LateSourceLimit.input z))

include hP hR he hρ ag az small in
/-- Evaluate the actual exterior summand of the nonlinear source at any
pair of real synthesized graph heights, before the output projection. -/
theorem evaluation (t : Span p) (r : ℝ) (y : both F) {v u : ℝ}
    (hv : eval r (p.clamp t) y (backward (I := p.I) F (graph g (LateSourceLimit.input z))) = (v:ℂ))
    (hu : eval r (p.clamp t) y (backward (I := p.I) F g.slow) = (u:ℂ)) :
    (LateSourceRealizes.potential p h.valid.alpha h.valid.upper hd w g).exterior z t r y =
      exterior (model h) hp (fun i => (b.mem i).1) x (p.clamp t) r y v u := by
  have hw (σ : p.I) : 0 ≤ (LateSymbolLimit.clock w).val σ :=
    w.data.frequency.le.trans ((LateSymbolLimit.clock w).property σ)
  have h₁ := backward_small (F := F) hw hρ (ag.graph az) small.graph
  have h₂ := backward_small (F := F) hw hρ ag.slow small.slow
  dsimp only [LateSourceRealizes.potential]
  rw [hP,hR]
  exact late_physical (model h) hp b.pos (fun i => (b.mem i).1) hj hc he x (p.clamp t) r y
    (h₁.trans (by norm_num)) (h₂.trans (by norm_num)) hv hu

include hs hP hR he hρ ag az small in
theorem real_part (t : Span p) (r : ℝ) (y : both F) {v u : ℝ}
    (hv : eval r (p.clamp t) y (backward (I := p.I) F (graph g (LateSourceLimit.input z))) = (v:ℂ))
    (hu : eval r (p.clamp t) y (backward (I := p.I) F g.slow) = (u:ℂ)) :
    let T := TimeChange.physical (b.joining x) s.T (rate x) t
    let X := r / TimeChange.freq f s.T x.frame.g T
    ((LateSourceRealizes.potential p h.valid.alpha h.valid.upper hd w g).exterior z t r y).re =
      (potential x T (X,y.val+v) - stream x T (X,y.val+u)) / rate x T := by
  dsimp only
  rw [evaluation h b hp x z hj hc hd w g hP hR he hρ ag az small t r y hv hu,
    exterior_re h b hp x _ _ _ _ _ (clamp_ge b x hs t),clamp_val]

end Source

/-- The convergence survives nonlinear composition and subsequent removal
of the output atom, in the integrated uniform path norm. It suffices
that the limiting real shifts belong to the open convergence balls. -/
theorem source_tendsto {F : Front} (he : F.ε ≤ 1/10)
    {r : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s} (hr : Tendsto r atTop (𝓝 x))
    {Z V : ℕ → Space (Window s.Q) (both F)} {z v : Space (Window s.Q) (both F)}
    (hZ : Tendsto Z atTop (𝓝 z)) (hV : Tendsto V atTop (𝓝 v))
    (hz : ‖z‖ < 1/32) (hv : ‖v‖ < 1/32) :
    let P := path b (model h).smooth
    let R := path b (model h)
    Tendsto (fun n => LateExteriorLimit.source he (P (r n)) (R (r n)) (Z n) (V n)) atTop
      (𝓝 (LateExteriorLimit.source he (P x) (R x) z v)) := by
  intro P R
  exact LateExteriorLimit.source_tendsto he (A := P ∘ r) (B := R ∘ r)
    (P₀ := P x) (R₀ := R x) (convergence h b hr).1 (convergence h b hr).2 hZ hV
    (hZ.norm.eventually (ge_mem_nhds hz)) (hV.norm.eventually (ge_mem_nhds hv))

end Gsqg.GeneralExteriorIdentity
