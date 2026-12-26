module

public import Gsqg.Plane.Seed.GraphPotential
public import Gsqg.WavePhysical
public import Gsqg.StripWave
public import Gsqg.FirstStretch

/-!
# The physical equation of the infinite horizontal first wave

On the level labels, identify the time derivative of the convergent
wave with the limit of the derivatives of the finite brackets.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront

namespace Gsqg.Plane.Seed.Reference

open VerticalJet (domain)
open FirstStretch (time full)
open GevreyBump (ρ)
open LevelVelocity (Gd)
open WavePhysical (wave grid)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Coeff)
open WaveSummation (series)
open WaveAtomGraph (atom)
open StripWave (amplitude mu terminal)
open WaveRadius (radius)

variable {F : Weighted.Front} {he : F.ε ≤ 1/10} {α L l H C D : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hl : 0 ≤ l} {M : ℕ → ℝ}
    {v : Space F 1} {A : Coeff (Space F 1)}
    {Z : LevelGraph.Point → ℝ}

theorem radial_eq (L l s : ℝ) :
    amplitude L l s = terminal L * Real.exp (l * mu L * s) := by
  simp only [amplitude,FirstScale.growth,mu,div_eq_mul_inv]

set_option maxRecDepth 4096 in
theorem level_evolution (h : WaveTame.Solution F he ha h1 l (mu L) hl v A)
    (hb : Bounds F ha h1 l (mu L) C M) (hh : l ≤ H)
    (hd : WaveTame.threshold F ha h1 H M ≤ D) (hL : 1 ≤ L)
    (hp : 0 < l) (hR : terminal L ≤ radius D * mu L)
    (hZ : ∀ t ∈ full L, ∀ x : ℝ, ∀ y : domain F.ε,
      Z ((t,x),y) = (wave A (amplitude L l (t - time L)) x y).re) :
    ∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
      ∃ dZ : ℝ, HasDerivWithinAt (fun s => Z ((s,x),y)) dZ (full L) t ∧
        Tendsto (fun d => l * deriv (LevelGraph.bracket (Gd ρ α d) (Weighted.p F)
          (fun _ => l) Z 1 0 0 t y) x) atTop (𝓝 dZ) := by
  intro t ht x y hy
  let Y : domain F.ε := ⟨y,(LevelVelocity.domain_eq F.ε).ge hy⟩
  let r := amplitude L l (t - time L)
  let g := atom F (series A r)
  let U := KernelAssembly.operatorDx grid α (GraphFront.signed F) l x y g
  have hpos := zero_lt_one.trans_le hL
  have hu : mu L ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold mu; positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hL)⟩
  have h0 : 0 < terminal L := by unfold terminal; positivity
  have hT : terminal L ∈ Ioc (0 : ℝ) (radius D * mu L) := ⟨h0,hR⟩
  have hrad (u : ℝ) (hv : u ∈ full L) :
      terminal L * Real.exp (l * mu L * (u - time L)) ≤ terminal L := by
    rw [← radial_eq]
    exact StripWave.amplitude_le hpos hp (sub_nonpos.mpr hv.2)
  have hr : r ∈ Icc 0 (terminal L) :=
    ⟨(StripWave.amplitude_pos hpos _ _).le,StripWave.amplitude_le hpos hp (sub_nonpos.mpr ht.2)⟩
  refine ⟨U.re,?_,?_⟩
  · have hc := WavePhysical.evolution h hb hh hd hu hT hp (terminal L)
      (t - time L) h0.le (hrad t ht) x Y
    have hs := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt _ hc).scomp
      t (h := fun u => u - time L) (s := full L)
      ((hasDerivAt_id' t).sub_const (time L)).hasDerivWithinAt
      (fun u hu => hrad u hu)
    have hi : HasDerivWithinAt (fun u => (wave A (amplitude L l (u-time L)) x Y).re)
        U.re (full L) t := by
      simpa only [Function.comp_def,one_smul,← radial_eq] using! hs
    exact hi.congr (fun u hu => hZ u hu x Y) (hZ t ht x Y)
  obtain ⟨hg,hsmall,hreal,_⟩ := WaveAtomGraph.graph h hb hh hd hu hT hp r hr
  have hs (w : ℝ) (p : ℝ) (hp' : p ∈ domain F.ε) :
      Z ((t,w),p) = (GraphIncrement.profile (StarProduct.synth grid g w) p).re :=
    (hZ t ht w ⟨p,hp'⟩).trans
      (congrArg Complex.re (WavePhysical.wave_profile h hb hh hd hu hT r hr w ⟨p,hp'⟩))
  exact bracket_limit he ha h1 WaveAtomGraph.strip hp hg hsmall hreal hs x Y

end Gsqg.Plane.Seed.Reference
