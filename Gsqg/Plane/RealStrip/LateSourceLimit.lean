module

public import Gsqg.Plane.RealStrip.LateSourceLimit.Input
public import Gsqg.Plane.RealStrip.LateSpectralInput

@[expose] public section

/-!
# Continuous dependence of the real source on moving slabs

The full mixed residue converges in the common path norm. After
precomposition at the moving join it combines with the regular part
of the cutoff discrepancy. The rank term retains its low-frequency
weight, including the zero atom.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateSourceLimit
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront
open Weighted (Front)
open Correction (Space)
open Gsqg.EarlySpectral (Scale)
open Gsqg.Plane.RealStrip.LateSpectralLimit
  (Disc Ambient Data Sources Frame starts datum Local tag embed)
open Gsqg.Plane.RealStrip.LateSpectralInput (reg scalar tag_scalar)
open Gsqg.LateParameters (Prepared)
open Gsqg.LateSynthesis (radiusOK)
open StripTimes (q)

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {Λ l d α ρ C D : ℝ}
    (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    {R x Z A b c₀ B : ℝ} {n₆ n₇ : ℕ}
    {ha h1} {hf : CriticalBand.Thin α F}
    {P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇}
    {X : Type*} {W : X → Frame x l c₀ Λ} {H : X → Background (q x) F}
    {i : X} {u : ℕ → X}

def term (W : Frame x l c₀ Λ) (H : Background (q x) F) (z : Space F (P.params W)) :
    Ambient F (P.params W) := residue he ha h1 hd W H (input z)

/-- §5.11 Step 3(b): the full physical residual, excluding only the
cutoff discrepancy. Only the limit graph needs the small weighted mass. -/
theorem term_limit (hw : WaveTrace.Converges (fun n => W (u n)) (W i))
    (hh : Converges (fun n => H (u n)) (H i))
    (hρ : 0 < ρ) (hr : ρ ≤ l/16/2) (ah : ∀ j, AnalyticAt ρ D (H j))
    (z : Disc F (P.params (W i))) (zn : ∀ n, Disc F (P.params (W (u n))))
    (hs : SmallAt (W i) (H i) (input z.val))
    (hz : Tendsto (fun n => (show Row (q x) F from embed (zn n).val))
      atTop (𝓝 (embed z.val))) :
    Tendsto (fun n => (show Row (q x) F from term (P := P) he hd (W (u n)) (H (u n)) (zn n).val))
      atTop (𝓝 (term (P := P) he hd (W i) (H i) z.val)) := by
  have hr' (j : X) : radiusOK (P.params (W j)) ρ :=
    ⟨hρ,fun t => hr.trans ((P.radius_lower _).2 t)⟩
  have hz' := input_limit (p := P.params (W i)) (a := fun n => starts (P := P) W i (u n))
    (b := starts (P := P) W i i) (fun n => (zn n).val) z.val hz
  exact residue_limit he ha h1 hd hw hh hz' hρ (ah i) (fun n => ah (u n))
    (input_analytic z (hr' i)) (fun n => input_analytic (zn n) (hr' (u n))) hs

/-- Feed the fully assembled integrable source and the weighted rank
term directly into the moving-slab limit theorem. -/
theorem common (data : ∀ j, Data P (W j))
    (hreg : ∀ j z, (data j).reg z =
      reg P (W j) hd (term (P := P) he hd (W j) (H j) z.val) z.val)
    (hscalar : ∀ j z, (data j).scalar z = scalar P (W j) hd z.val)
    (hw : WaveTrace.Converges (fun n => W (u n)) (W i))
    (hh : Converges (fun n => H (u n)) (H i))
    (hρ : 0 < ρ) (hr : ρ ≤ l/16/2) (ah : ∀ j, AnalyticAt ρ D (H j))
    (hs : ∀ z : Disc F (P.params (W i)), SmallAt (W i) (H i) (input z.val)) :
    Sources (p := P.params (W i)) (a := starts (P := P) W i) (datum data i) i u := by
  intro zn z hz
  change Local ((data i).reg z) (fun n => (data (u n)).reg (zn n)) ∧
    Local (tag ((data i).scalar z)) (fun n => tag ((data (u n)).scalar (zn n)))
  have hx : Tendsto (fun n => (show Row (q x) F from embed (zn n).val))
      atTop (𝓝 (embed z.val)) := hz
  have h₀ := (LateSymbolLimit.clocks hw).1.prodMk_nhds hx
  have h₁ := term_limit (P := P) he hd hw hh hρ hr ah z zn (hs z) hx
  have h₂ := comp_limit h₁ (join_limit P hw)
  have h₃ := (((LateSymbolLimit.regular ha h1 hd F (W i).data.frequency).joint
    (I := Scale (q x))).tendsto _).comp h₀
  have h₄ := (((LateSymbolLimit.scalar ha h1 hd F (W i).data.frequency).joint
    (I := Scale (q x))).tendsto _).comp h₀
  have heq (j : X) (v : Disc F (P.params (W j))) :=
    (congrArg tag (hscalar j v)).trans (tag_scalar P (W j) hd v.val)
  exact ⟨((Local.of_L1 h₃).add h₂).congr (EventuallyEq.of_eq (hreg i z).symm)
      (fun n => EventuallyEq.of_eq (hreg (u n) (zn n)).symm),
    (Local.of_L1 h₄).congr (EventuallyEq.of_eq (heq i z).symm)
      (fun n => EventuallyEq.of_eq (heq (u n) (zn n)).symm)⟩

end Gsqg.Plane.RealStrip.LateSourceLimit
