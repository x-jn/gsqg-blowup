module

public import Gsqg.EarlyModes
public import Gsqg.SlowSpectral

@[expose] public section

/-!
# One wave tower for the physical outer family (§5.6 and §5.11)

At each scale the frequency, normalizing seed and infinite tower are fixed
before choosing any outer input. The crossing given by the varying-wave
construction is the crossing in the assigned clock by uniqueness. Both
its two-mode term and its nonlinear tail are evaluated on this same clock.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.ComparisonWaves

open Weighted (Front)
open StripTimes (nextScale exponent epsilon)
open StripWave (mu)
open EarlyModes (Positive strip Regular)
open StripWaveAssembly (AtScale Frozen SourceReady)
open StripWaveTail (coeff zeta)
open WaveAssembly (seed)
open WaveVarying (ell)
open GraphContinuity (Space)
open StripSpace StripSpace.Parameters StripSource StripMap FirstStretch MovingFrame
  Outer EarlyUniform Scales
open ComparisonClock (Clock reference)
open EarlySpectral (Scale ordinate)

set_option maxRecDepth 16000
variable {α c C τ c₀ U D V N lo hi f : ℝ} {F : Front} {he : F.ε ≤ 1/10}

/-- Uniform threshold for the estimates and continuous dependence of
both parts. In particular no spectral input depends on the choice of
physical trajectory or exterior field. -/
theorem uniform {k r b a A ψ t : ℝ} {hα : 0 < α} {h₁ : α < 1}
    (S : UniformSelection.Selection hα h₁ k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
    ∃ he : F.ε ≤ 1/10, ∃ V N : ℝ, 0 < V ∧ 0 ≤ N ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ c > (0:ℝ), ∀ C ≥ (1:ℝ), ∀ τ > (0:ℝ), ∃ D ≥ (0:ℝ),
        ∀ᶠ l : ℝ in atTop,
          let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
          Regular hα h₁ F (nextScale l) f ∧
            AtScale hα h₁ F he l c₀ f c C τ U D V N := by
  obtain ⟨δ,hδ,hδ',hreg⟩ := EarlyModes.regular_eventually S
  obtain ⟨η,hη,hη',hw⟩ := StripWaveAssembly.st_wave S
  refine ⟨min δ η,lt_min hδ hη,(min_le_left _ _).trans hδ',?_⟩
  intro F hF hf
  obtain ⟨hF₁,hF₂⟩ := le_min_iff.mp hF
  obtain ⟨he,V,N,hV,hN,h⟩ := hw F hF₂ hf
  refine ⟨he,V,N,hV,hN,?_⟩
  intro c₀ hc₀ c hc C hC τ hτ
  obtain ⟨D,hD,hd⟩ := h c₀ hc₀ c hc C hC τ hτ
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  refine ⟨D,hD,?_⟩
  filter_upwards [ht.eventually hreg,hd] with l h₁ h₂
  exact ⟨h₁ F hF₁ hf,h₂⟩

variable {d : Parameters} {γ CV Cw : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n m : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {k : ComparisonGeneral.Constants}
  {b : Clock s c₀ lo hi f}

/-- The joint selection. The high-order tower and normalized fundamental
direction are independent of the parameter x in the outer space. -/
structure Waves (F : Front) (he : F.ε ≤ 1/10)
    (b : Clock s c₀ lo hi f) (U D V N : ℝ) where
  large : 0 < L (d.L 0) (n+1)
  coeff_pos : 0 < c₀
  lower : 0 < lo
  positive : 0 < f
  regular : Regular hα h₁ F (L (d.L 0) (n+1)) f
  K : ℝ
  G : ℝ
  g : WaveCone.Frozen F hα h₁ f (mu (L (d.L 0) (n+1))) K G (WaveAssembly.pair F hα h₁ f)
  tower : WaveHigh.Series F he hα h₁ f (mu (L (d.L 0) (n+1))) positive.le (seed g 0)
  frozen : Frozen tower N
  z : d.enlarge.space → ℝ → Space F 1
  mode : ∀ x, Positive g D (strip b large coeff_pos lower x) (z x)
  bound : ∀ _x : d.enlarge.space, ‖seed g 1‖ ≤ V
  ready : ∀ x, let w := strip b large coeff_pos lower x
    SourceReady w.start (FirstScale.duration c₀ f (L (d.L 0) (n+1)))
      (Q (d.L 0) (n+1)) (L (d.L 0) (n+1)) f (2*exponent d.α+3) U D V N
      (epsilon (L (d.L 0) n)) w.κ (z x) (seed g 1) (coeff tower)

set_option maxHeartbeats 900000 in
theorem realize (b : Clock s c₀ lo hi f)
    (hb : 2 ≤ d.L 0) (hlog : 8 ≤ Real.log (d.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hc₀ : 0 < c₀) (hlo : 0 < lo)
    (hr : Regular hα h₁ F (L (d.L 0) (n+1)) f)
    (hw : AtScale hα h₁ F he (L (d.L 0) n) c₀ f c C τ U D V N) :
    Nonempty (Waves F he b U D V N) := by
  obtain ⟨hp,K,G,g,p,hfrozen,h⟩ := hw
  have hL := L_pos (show 0 < d.L 0 by linarith) (n+1)
  have hh (x : d.enlarge.space) :
      ∃ z, Positive g D (strip b hL hc₀ hlo x) z ∧ ‖seed g 1‖ ≤ V ∧
        let w := strip b hL hc₀ hlo x
        SourceReady w.start (FirstScale.duration c₀ f (L (d.L 0) (n+1)))
          (Q (d.L 0) (n+1)) (L (d.L 0) (n+1)) f (2*exponent d.α+3) U D V N
          (epsilon (L (d.L 0) n)) w.κ z (seed g 1) (coeff p) := by
    have hd' := ComparisonClock.data s hb hlog hτ hτ' x
    obtain ⟨t,ht,heq,_,Hq,Y,X,hx,hv,y,z,hz,hm⟩ :=
      h (time (d.L 0)) (H (d.L 0) n) (s.frame x) (reference s x) hd'
    have ha := b.unique x t (Ioo_subset_Icc_self ht) heq
    subst t
    exact ⟨z,⟨Hq,Y,X,hx,y,hz⟩,hv,hm⟩
  choose z hz using hh
  exact ⟨hL,hc₀,hlo,hp,hr,K,G,g,p,hfrozen,z,fun x => (hz x).1,
    fun x => (hz x).2.1,fun x => (hz x).2.2⟩


namespace Waves

variable {p : Profiles I F k m c₀ lo hi}
    (w : Waves F he p.clock U D V N)

def leading : Spectrum p :=
  EarlyModes.assigned p (z := w.z) (fun x => (w.mode x).continuous)

def tail : Spectrum p := EarlyWave.assigned p w.frozen.tail.major

theorem leading_part : Part p w.leading :=
  EarlyModes.part w.large w.coeff_pos w.lower p w.frozen.normal_pos w.regular w.mode

theorem tail_part : Part p w.tail :=
  EarlyWave.part p w.frozen.tail.major w.large w.lower

theorem leading_value (x : d.enlarge.space) {r : ℝ}
    (hr : r ∈ Icc (p.clock.joining x) (time (d.L 0)))
    {t : Scale (Q (d.L 0) (n+1))} (ht : t.val = TimeChange.clock (time (d.L 0)) (rate s x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.leading x) t a y = (ell (w.z x) t a y).re :=
  EarlyModes.assigned_value p (z := w.z) (fun x => (w.mode x).continuous) x hr ht a y hy

theorem tail_value (x : d.enlarge.space) {r : ℝ}
    (hr : r ∈ Icc (p.clock.joining x) (time (d.L 0)))
    {t : Scale (Q (d.L 0) (n+1))} (ht : t.val = TimeChange.clock (time (d.L 0)) (rate s x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.tail x) t a y = (zeta w.tower (L (d.L 0) (n+1)) t a y).re :=
  EarlyWave.assigned_value p w.frozen.tail w.large w.lower x hr ht a y hy

/-- Assemble the full graph in the topology needed for the early and
late traces when the remaining Fourier correction has been identified. -/
theorem spectral {fb corr : Spectrum p} (hfb : SlowSpectral.Result p p.Y fb)
    (hc : Part p corr)
    (hz : ∀ x, ∀ r ∈ Icc (p.clock.joining x) (time (d.L 0)),
      ∀ t : Scale (Q (d.L 0) (n+1)), t.val = TimeChange.clock (time (d.L 0)) (rate s x) r →
      ∀ a, ∀ y ∈ LevelGraph.bands F.ε, p.Z x ((r,a),y) =
        p.Y x ((r,a),y) + (ell (w.z x) t a y).re +
          (zeta w.tower (L (d.L 0) (n+1)) t a y).re + ordinate (corr x) t a y) :
    Spectral p (fb + w.leading + w.tail + corr) := by
  apply hfb.spectral w.leading_part w.tail_part hc
  intro x r hr t ht a y hy
  rw [w.leading_value x hr ht a y hy,w.tail_value x hr ht a y hy]
  exact hz x r hr t ht a y hy

end Waves

end Gsqg.ComparisonWaves
