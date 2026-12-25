module

public import Gsqg.LocalExistence
public import Gsqg.FlowSmooth
public import Gsqg.OperatorBound

@[expose] public section

/-!
# The smooth maximal solution, ou:local(i)

The constants may depend on the fixed exponent. No choice of initial
mean, symmetry or compatibility at the origin is needed here.
-/

noncomputable section
open Filter Set
open scoped ENNReal Topology

namespace Gsqg.LocalTheory

variable {α S T t : ℝ} {f : Field} {θ : Path} {u : Velocity}

/-- Existence on a common interval for smooth data of bounded gradient. -/
theorem uniform_duration (hα : 0 < α) (h1 : α < 1) :
    Lifetime.UniformDuration α (fun g => (gradSup g).toReal) :=
  LocalExistence.uniform_duration h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (fun _ => FlowSmooth.smooth_backwards)

/-- The complete statement of ou:local(i) for the multiplier of in:eq.
The solution includes the induced velocity. Maximality includes
uniqueness on every common interval and strict continuation through
regular endpoints. -/
theorem local_theory (hα : 0 < α) (h1 : α < 1) : LocalTheory α :=
  LocalExistence.local_theory_of_flow h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (fun _ => FlowSmooth.smooth_backwards)

theorem closed_iff (hα : 0 < α) (h1 : α < 1) (hf : SmoothPeriodic f) (hp : 0 < S) :
    ExistsThrough α f S ↔ ENNReal.ofReal S < lifetime α f := by
  obtain ⟨_,_,hm,_⟩ := local_theory hα h1 f hf
  exact Lifetime.closed_iff hm hp

/-- The continuation integral diverges for every representative of the
maximal solution on its half-open interval. -/
theorem diverges (hα : 0 < α) (h1 : α < 1) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) : Diverges θ T :=
  Lifetime.maximal_divergence (EnergyUnique.unique_closed h1.le) (uniform_duration hα h1)
    (GradientControl.integral_control (HeatBound.operatorConstant_nonneg h1)
      (HeatBound.difference hα h1)) h hT

theorem gradient_to_top (hα : 0 < α) (h1 : α < 1) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) :
    Tendsto (fun t => gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤) :=
  LocalExistence.gradSup_to_top h1.le (uniform_duration hα h1) h hT

theorem gradient_lower (hα : 0 < α) (h1 : α < 1) (h : Maximal α f θ u)
    (hT : lifetime α f = ENNReal.ofReal T) (ht : t ∈ Ico 0 T) :
    1 / (T - t) - 1 <
      32 * HeatBound.operatorConstant α * Real.sqrt (2 * Real.exp 1) * (gradSup (θ t)).toReal :=
  LocalExistence.gradient_lower h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (fun _ => FlowSmooth.smooth_backwards) h hT ht

/-- A finite upper bound on the smooth lifespan yields the whole blow-up
conclusion for this one datum. -/
theorem blowup_at_of_le (hα : 0 < α) (h1 : α < 1) (hf : Datum f)
    (hT : lifetime α f ≤ ENNReal.ofReal T) :
    ∃ t : ℝ, t ≤ T ∧ BlowupAt α t f :=
  Lifetime.blowup_at_of_le (local_theory hα h1) hf hT

end Gsqg.LocalTheory
