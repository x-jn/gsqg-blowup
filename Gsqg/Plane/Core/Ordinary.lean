module

public import Gsqg.Plane.Core.Conjoin
public import Gsqg.Plane.Core.Matrix
public import Gsqg.MainStrip

/-!
# Ordinary planar selection from the general strip proposition

The order schedule and the reference derivative bounds are fixed
before the base scale. All four physical inputs subsequently vary in
the same full datum space.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core

open Scales (L)
open StripWave (mu)

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 150000

theorem ordinary {α : ℝ} (ha : 0 < α) (hu : α < 1) : OrdinaryStatement α := by
  obtain ⟨k,r,j,a₀,C₂,ψ,t,U,S,P,_,hP,hf,hst⟩ :=
    GeneralStrip.proposition ha hu zero_lt_one
  obtain ⟨he,hβ,_,cₐ,Cₐ,hcₐ,hCₐ,hs⟩ := hst
  have hl : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlu : 3/4*t ≤ U := le_trans (by linarith [S.lower] : 3/4*t ≤ t)
    ((S.span P hf).1.trans (S.span P hf).2)
  refine ⟨GeneralMatrix.shear P α,cₐ,Cₐ,3/4*t,U,hβ.le,hcₐ,hCₐ,hl,hlu,?_⟩
  intro cA CA lo hi c C τ γ CV Cw hca hCa hlo hhi hc hc' hC ht hg hv hw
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
  filter_upwards [Scales.all_strips hsolve, Matrix.threshold h₀ ht hi Cn] with b hsol hth
  intro p a hr n
  obtain ⟨clock,W,q,H⟩ := hsol n (hr.valid n) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let f := (S.data P hP hf).frequency (mu (L b (n+1)))
  have hfr : f ∈ Icc p.lo p.hi :=
    ⟨hlo.trans clock.frequency.1,clock.frequency.2.trans hhi⟩
  refine ⟨⟨f,hfr,W,q,?_,?_,?_,H.outputs⟩⟩
  · intro u
    exact Plan.store_shape (p := p) (s := s) (D := D) (α := α) (n := n) (H.scalar u).initial
  · intro u
    exact ⟨_,_,_,_,H.scalar u⟩
  · intro u
    have hS := (hth n).2 f clock.pos hfr.2
    exact (Matrix.of_result (H.matrix u) (hcₐ.le.trans hCₐ) (hth n).1 hS).weaken hca hCa

end Gsqg.Plane.Core
