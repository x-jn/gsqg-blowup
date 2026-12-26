module

public import Gsqg.SourceCouplingSlow
public import Gsqg.Plane.RealStrip.SlowResult

@[expose] public section

/-!
# The actual slow solution in the real coupling packet

The mixed lift still vanishes at every integer. Its mass estimate
uses only the late analytic norm of the real slow solution.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingSlow

open Weighted (Front both)
open VerticalJet (Jet domain)
open Gsqg.SourceCouplingInputs (FieldPath Slice Stage Regular)
open Gsqg.SourceShearWindows (slowMap inverseClock parameters Numbers)
open StripTimes (epsilon q nextScale)
open StripWaveAssembly (mass SourceReady)
open LateSpace (Params)
open SlowStrip (Scales)
open SlowStrip.Scales (Symbol)
open Mixed (mixed)

export Gsqg.SourceCouplingSlow (path path_eq path_int regular loss transfer)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {p₀ : Scales} {F : Front} {m : ℕ} {p : Params}
    {α d l K C₀ M₀ D R S f H lo Λ U V N C C₅ : ℝ}
    {ν χ β lam : ℝ → ℝ}
    {V₀ : p₀.I → Class α D C₀ (D/(100*M₀)) R}
    {u : p₀.Fourier (domain F.ε) m}
    {τ : ℝ → p₀.I} {v : Slice F} {z : ℝ → Slice F}
    {Z : ℕ → ℤ → Jet (both F) 2}

theorem cost (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f) (hf' : p₀.scale p₀.T = f)
    (hk : ∀ t ∈ Icc p.a 0, lam t = p₀.scale (τ t))
    (hs : ∀ t ∈ Icc p.a 0, f ≤ lam t) (hr : p.R ≤ f/16) :
    mass (Icc p.a 0) lam p.ρ (fun _ => 1) (path F hm u τ) ≤
      ENNReal.ofReal (loss lo * epsilon l ^ 3) := by
  have hM : 0 ≤ loss lo := by unfold loss; positivity
  have hmap (a) : ‖slowMap F hm a‖ ≤ ‖a‖ := by
    change ‖GraphFront.lower F hm ((Gsqg.SlowProjection.front F m).symm a)‖ ≤ _
    rw [GraphInitial.lower_norm]
    exact (GraphInitial.size_le hm _).trans_eq ((Gsqg.SlowProjection.front F m).symm.norm_map a)
  rw [mass,Mixed.lintegral_mixed]
  have hz : (⨆ _ ∈ Icc p.a 0, (0:ℝ≥0∞)) = 0 :=
    le_antisymm (iSup_le fun _ => iSup_le fun _ => le_rfl) bot_le
  simp only [path_int,norm_zero,mul_zero,ENNReal.ofReal_zero,hz,tsum_zero,add_zero,div_one]
  rw [ENNReal.ofReal_mul hM]
  refine le_trans ?_ (mul_le_mul_right (hu.late univ) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have he : ∀ᵐ k : ℝ, k ∉ range Mixed.integers :=
    (countable_range Mixed.integers).ae_notMem volume
  filter_upwards [he] with k hmem
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun t => iSup_le fun ht =>
    le_iSup_of_le (τ t) (le_iSup_of_le (mem_univ _) ?_)
  have hr' := (p.radius _ ⟨p.ha.1.trans ht.1,ht.2⟩).2.trans hr
  simp only [path,Mixed.ofDensity,Mixed.assemble,dite_eq_right hmem,hf',
    ← hk t ht,← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal
    (transfer hl hf hr' (hs t ht) (abs_nonneg _) (norm_nonneg _) (hmap _))

theorem stage (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f) (hf' : p₀.scale p₀.T = f)
    (ht : ContinuousOn τ (Icc p.a 0))
    (hk : ∀ t ∈ Icc p.a 0, lam t = p₀.scale (τ t))
    (hs : ∀ t ∈ Icc p.a 0, f ≤ lam t) (hr : p.R ≤ f/16)
    (hz : ContinuousOn z (Icc p.a 0))
    (hZ : StripWaveTail.Estimate p.L f N Z)
    (hw : SourceReady p.a p.T p.Q p.L f Λ U C₅ V N (epsilon l) lam z v Z)
    (hn : C₅ + Λ + 2 ≤ (p.n₆:ℝ)) (hg : p.h = FirstScale.growth f p.L)
    (ha : p.ρ = StripLinearHigh.analytic p.Q p.T f) :
    Stage p lam (path F hm u τ) z Z v f (loss lo) U V C₅ N Λ l :=
  ⟨regular hm u ht,cost hm hu hl hf hf' hk hs hr,hz,hZ,hw,hn,hg,ha⟩

open TimeChange (Late clock physical freq)
open FirstScale (growth)
open StripWave (terminal)
open StripLinearLow (tiny)

variable {g b : ℝ → ℝ} {d₀ K₀ ω : ℝ} {n₆ n₇ : ℕ}

/-- The slow solution is read at the very same inverse clock that
defines the two varying coefficients of the wave. -/
theorem physical_stage
    (hc : Late d₀ p₀.T α C l (q l) S f g b β ν)
    (hw : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ S (growth f (nextScale l))
      (terminal (nextScale l)) ω (tiny (nextScale l)) n₆ n₇)
    (h : Numbers α C l f S K₀ ω n₇)
    (hd : 0 ≤ d₀) (heq : ∀ t : p₀.I, p₀.scale t = freq f p₀.T g t)
    (hm : 1 ≤ m) (hu : SlowResult.Result F d l K ν χ β V₀ u)
    (hl : 0 < lo) (hf : lo ≤ f)
    (hz : ContinuousOn z (Icc (clock p₀.T ν d₀) 0))
    (hZ : StripWaveTail.Estimate (nextScale l) f N Z)
    (ha : SourceReady (clock p₀.T ν d₀) S (q l) (nextScale l)
      f Λ U C₅ V N (epsilon l) (freq f p₀.T g ∘ physical d₀ p₀.T ν) z v Z)
    (hn : C₅ + Λ + 2 ≤ (n₆:ℝ)) :
    Stage (parameters hc hw h) (freq f p₀.T g ∘ physical d₀ p₀.T ν)
      (path F hm u (inverseClock p₀ d₀ ν)) z Z v f (loss lo) U V C₅ N Λ l := by
  obtain ⟨ht,hs⟩ := Gsqg.SourceShearWindows.physical_frequency hc hd h.time.le heq
  have hfinal : p₀.scale p₀.T = f := by
    have h₀ := hc.coefficients.final
    rw [Function.comp_apply,hc.rescale.final] at h₀
    exact (heq ⟨_,p₀.time_pos.le,le_rfl⟩).trans h₀
  have hk (s : ℝ) (hx : s ∈ TimeChange.span d₀ p₀.T ν) :
      (freq f p₀.T g ∘ physical d₀ p₀.T ν) s = p₀.scale (inverseClock p₀ d₀ ν s) := by
    have hy := hc.rescale.back hx
    rw [heq,inverseClock,Scales.clamp,projIcc_of_mem _ (show
      physical d₀ p₀.T ν s ∈ p₀.I from ⟨hd.trans hy.1,hy.2⟩)]
    rfl
  exact stage hm hu hl hf hfinal ht hk
    (fun s hx => (hs s hx).trans_eq (hk s hx).symm) le_rfl hz hZ ha hn rfl rfl

end Gsqg.Plane.RealStrip.SourceCouplingSlow
