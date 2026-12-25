module

public import Gsqg.GeneralMass
public import Gsqg.GeneralReplacement

@[expose] public section

/-!
# Joint majorants for Step 3(b) on the full parameter space

There is no assumption here on convergence of the corrections.
The three smallness and domination statements already hold for
arbitrary choices of points in the moving closed balls.
-/

noncomputable section
namespace Gsqg.GeneralMassLimit
open Set Filter MeasureTheory
open scoped Topology
open EarlySpectral (Scale)
open Mixed (mixed)
open LateQuadraticLimit (Input frozen)
open LateRadiusLimit (Analytic)
open LateQuadraticMass (size size_ae size_eq)
open LateSymbolLimit (clock)
open ComparisonForcingMass.Calculation (Tight)
open GeneralReplacement (major replacement)

set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {Q e ρ C T f Λ : ℝ}
  {u : Input (Scale Q) e} {z : ℕ → Input (Scale Q) e}

/-- The majorant is independent of the varying index and controls only
the limiting input evaluated at the new clock. -/
def Dominated (L : ℕ → C(Scale Q,ℝ)) (u : Input (Scale Q) e) (z : ℕ → Input (Scale Q) e) :=
  ∃ G : ℝ → ℝ, Integrable G mixed ∧ (∫ k, G k ∂mixed) ≤ 1/64 ∧
    ∀ᶠ n in atTop,
      (∀ k t, (1 + L n t * |k|) * ‖u k t‖ ≤ G k) ∧
      (∫ k, G k ∂mixed) + (∫ k, ⨆ t : Scale Q, (1 + L n t * |k|) * ‖z n k t‖ ∂mixed) ≤
      3/128 ∧ (3:ℝ)/128 < 1/32

theorem varying {w : WaveTrace.Strip T Q Λ f} {v : ℕ → WaveTrace.Strip T Q Λ f}
    (hw : WaveTrace.Converges v w) (hρ : 0 < ρ) (ha : Analytic ρ C u)
    (hu : Tight (clock w).val u) (hz : ∀ n, Tight (clock (v n)).val (z n)) :
    Dominated (fun n => (clock (v n)).val) u z :=
  ⟨major w u,replacement hw hρ ha hu hz⟩

theorem fixed (hf : 0 ≤ f) (hρ : 0 < ρ) (ha : Analytic ρ C u)
    (hu : Tight (frozen Q f) u) (hz : ∀ n, Tight (frozen Q f) (z n)) :
    Dominated (fun _ => frozen Q f) u z := by
  let A := frozen Q f
  let G := size A u
  have hi : Integrable G mixed := by
    apply (ha.integrable hρ (norm_nonneg A)).mono' (size_ae _ (L1.integrable_coeFn u))
    refine ae_of_all _ fun k => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ G k from norm_nonneg _)]
    exact LateRadiusLimit.raw_bound _ _ _
  have hg : (∫ k, G k ∂mixed) ≤ 1/128 := by
    have hA : ∀ t, 0 ≤ A t := fun _ => hf
    simp_rw [G,size_eq hA]
    exact hu
  refine ⟨G,hi,hg.trans (by norm_num),Eventually.of_forall fun n =>
    ⟨?_,(add_le_add hg (hz n)).trans (by norm_num),by norm_num⟩⟩
  intro k t
  have ht := (LateRadiusLimit.raw A k (u k)).norm_coe_le_norm t
  change ‖(1 + f * |k|) • u k t‖ ≤ G k at ht
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at ht
  exact ht

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralSlowPath (Family)
open GeneralForcingFamily (family Paths)
open LateSpectralLimit (Disc)
open LateSourceLimit (input graph frozenGraph input_analytic)

variable {s : Params} {lo U D V N R Z C' K : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
  {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ
    U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ k)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (V₀ V₁ : Paths s)

theorem substituted {x : GeneralInputs.Datum s} {r : ℕ → GeneralInputs.Datum s} (hx : Tendsto r atTop (𝓝 x))
    (z : Disc F (params A.scale.prepared w x))
    (v : ∀ n, Disc F (params A.scale.prepared w (r n))) :
    let H := family w y V₀ V₁
    let L := fun n => (clock (w.trace (r n))).val
    Dominated L (H x).slow (fun n => (H (r n)).slow) ∧
      Dominated L (graph (H x) (input z.val)) (fun n => graph (H (r n)) (input (v n).val)) ∧
      Dominated (fun _ => frozen s.Q f) (frozenGraph (H x))
        (fun n => frozenGraph (H (r n))) := by
  obtain ⟨ρ,hρ,hr,B,hB⟩ := GeneralForcingFamily.analytic w y V₀ V₁
  have hz := GeneralMass.tight A w y V₀ V₁ x z
  have hv (n : ℕ) := GeneralMass.tight A w y V₀ V₁ (r n) (v n)
  have hw := w.trace_limit hx
  have ht : LateSynthesis.radiusOK (params A.scale.prepared w x) ρ :=
    ⟨hρ,fun t => hr.trans ((A.scale.prepared.radius_lower (w.trace x)).2 t)⟩
  have h := hB x
  exact ⟨varying hw hρ h.slow hz.1 (fun n => (hv n).1),
    varying hw hρ (((h.slow.add h.ell).add h.tail).add (input_analytic z ht))
      hz.2.1 (fun n => (hv n).2.1),
    fixed w.positive.le hρ (h.first.add h.tail) hz.2.2 (fun n => (hv n).2.2)⟩
end Gsqg.GeneralMassLimit
