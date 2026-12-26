module

public import Gsqg.Plane.Core.General.Assembly
public import Gsqg.Plane.Core.General.Initial
public import Gsqg.Plane.Core.Matrix
public import Gsqg.Plane.RealStrip.Statement

/-!
# Ordinary planar selection from the general strip proposition

The order schedule and the reference derivative bounds are fixed
before the base scale. All four physical inputs subsequently vary in
the same full datum space.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core.General

open Scales (L)
open StripWave (mu)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 150000

theorem ordinary {α k r j a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}
    {S : UniformSelection.Selection ha hu k r j a₀ C₂ ψ t U}
    {P : Weighted.Front} {hP : P.ε ≤ ψ} {hf : CriticalBand.Thin α P}
    (hst : RealStrip.GeneralStrip.Statement S P hP hf) : OrdinaryStatement α := by
  obtain ⟨he,hβ,_,cₐ,Cₐ,E,hcₐ,hCₐ,_,hs⟩ := hst
  have hl : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlu : 3/4*t ≤ U := le_trans (by linarith [S.lower] : 3/4*t ≤ t)
    ((S.span P hf).1.trans (S.span P hf).2)
  refine ⟨GeneralMatrix.shear P α,cₐ,Cₐ,3/4*t,U,hβ.le,hcₐ,hCₐ,hl,hlu,?_⟩
  intro cA CA lo hi c C τ γ CV Cw hca hCa hlo hhi hcA hCA hlo' hlh hc hc' hC ht hg hv hw
  let c₁ := (α*c/2)/2
  let c₀ := c₁/16
  have h₁ : 0 < c₁ := by unfold c₁; positivity
  have h₁' : c₁ ≤ 1 := by
    have h := (mul_le_of_le_one_left hc.le hu.le).trans hc'
    unfold c₁
    linarith
  have h₀ : 0 < c₀ := div_pos h₁ (by norm_num)
  obtain ⟨Cn,_,hsupply⟩ := hs c C c₀ c₁ (Cw+6) hc hC h₀ h₁ h₁' le_rfl (by linarith)
  obtain ⟨s,_,hsolve⟩ := hsupply τ CV γ ht hv hg
  let D := EarlyFinal.referenceBound P he
  refine ⟨s,D,?_⟩
  have hscale := Offset.eventually_scale ha hu ht h₀ hβ.le hcA hCA hlo' hlh hc hC
  have hforce := eventually_force_small ha hu h₁ CV E 100
  filter_upwards [Scales.all_strips hsolve, Matrix.threshold h₀ ht hi Cn,
    Scales.all_strips hscale, Scales.all_strips hforce] with b hsol hth hsc hfo
  intro p a hr n
  obtain ⟨clock,W,q,H⟩ := hsol n (hr.valid n) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let f := (S.data P hP hf).frequency (mu (L b (n+1)))
  have hfr : f ∈ Icc p.lo p.hi :=
    ⟨hlo.trans clock.frequency.1,clock.frequency.2.trans hhi⟩
  let Q (u : RealStrip.Datum (p.params a n)) (h : RealStrip.Offset p.T (L b n)) :=
    store_profile (p := p) (α := α) (s := s) (D := D) (n := n) hr (H.initial u h)
  have hQ (u h) : StripSpace.value (Q u h).val = RealStrip.GeneralStrip.moved q u h :=
    store_profile_value (p := p) (α := α) (s := s) (D := D) (n := n) hr (H.initial u h)
  refine ⟨⟨f,hfr,hsc n,W,E,H.readout,hfo n (hr.valid n) rfl rfl rfl rfl,Q,?_,?_,?_⟩⟩
  · intro z
    exact (H.outputs.value z).congr fun x => (congrFun (hQ x.1 x.2) z).symm
  · intro u
    refine ⟨_,_,_,_,_,H.scalar u,fun h => ?_⟩
    rw [hQ u h]
    exact H.initial u h
  · intro u h
    have hS := (hth n).2 f clock.pos hfr.2
    have e := H.matrix u h
    have m : Matrix.Strip p.T (Scales.Q b (n+1)) (L b (n+1))
        (FirstScale.duration p.c₀ f (L b (n+1))) p.β cₐ Cₐ f p.τ
        (RealStrip.GeneralClock.rate u) (RealStrip.sampleMatrix α (p.params a n).d (W u) h) :=
      ⟨H.outputs.time (u,h),e.trace,e.assigned (hcₐ.le.trans hCₐ) (hth n).1 hS⟩
    exact m.weaken hca hCa

end Gsqg.Plane.Core.General
