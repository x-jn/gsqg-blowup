module

public import Gsqg.Plane.Core.Choose
public import Gsqg.Plane.Core.General.Space
public import Gsqg.Plane.RealStrip.StripMollify

/-!
# Storing a translated initial slice

The strip is mollified after translating the time-zero scalar. Its
all-order bounds give the fixed constants of the product space. Up to
the order cap, the same function also satisfies the common constants.
The jets are stored on the whole plane.
-/

@[expose] public section
noncomputable section

open Set Real
open scoped ContDiff

namespace Gsqg.Plane.Core.General

open Scales (L)
open StripSpace (ofSmooth value)
open OuterProfile (Schedule)

set_option maxHeartbeats 600000
set_option maxRecDepth 12000

variable {p : Plan} {α : ℝ} {s : Schedule} {D : ℕ → ℝ} {n : ℕ} {q W : Field}
  (hr : p.Ready (p.store α s D))
  (h : RealStrip.StripMollify.S3 (p.params (p.store α s D) n).R ((p.store α s D).width n)
    (p.params (p.store α s D) n).M (s.order (L p.b (n+1))) D W q)

include hr h in
theorem store_profile_bound (k : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ k q z‖ ≤ (p.store α s D).enlarge.laterBound n k := by
  let a := p.store α s D
  have hw : 0 < a.enlarge.width n := exp_pos _
  have hf : a.width n ^ k * ‖iteratedFDeriv ℝ k q z‖ ≤ a.fixedBound (n+1) k :=
    (h.all_orders k z).trans_eq (OuterProfile.fixed_later p.b p.Cw (fun _ => 0) n k).symm
  have hcap : a.enlarge.cap n ≤ s.order (L p.b (n+1)) :=
    s.covered (FlatSum.orderCap_spec (n+2) (hr.storage.threshold n)).2
  change ‖iteratedFDeriv ℝ k q z‖ ≤ a.enlarge.laterBound n k
  rw [StripSpace.Parameters.laterBound,le_div_iff₀ (pow_pos hw k),mul_comm]
  split
  · next hk =>
      have hc : a.width n ^ k * ‖iteratedFDeriv ℝ k q z‖ ≤ a.commonBound k :=
        (h.finite_order k (hk.trans hcap) z).trans (le_max_right (1:ℝ) _)
      exact le_min (hf.trans (le_max_left _ _)) (hc.trans (le_max_left _ _))
  · exact hf.trans (le_max_left _ _)

private theorem smooth_value (g : Field) (hg : ContDiff ℝ ∞ g) :
    value (ofSmooth g hg) = g := by
  funext z
  change StripSpace.base (iteratedFDeriv ℝ 0 g z) = g z
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,StripSpace.base,
    LinearIsometryEquiv.apply_symm_apply]

include hr h in
theorem store_profile_mem : ofSmooth q h.smooth ∈ profiles (p.store α s D) n := by
  refine ⟨StripSpace.ofSmooth_mem q h.smooth _ (store_profile_bound hr h),?_⟩
  rw [smooth_value]
  refine ⟨h.range,?_,?_⟩
  · intro z hx hy
    apply h.plateau z _ hy
    change |z.1| ≤ 1/2 * Plateau.horizontal α (L p.b n) at hx
    rw [OuterProfile.horizontal,← mul_assoc] at hx
    exact hx
  · intro z hz
    have hs : ¬(Widths.Rb α (L p.b n) * Widths.w (L p.b n) ≤ |z.1| ∨
        5/4 * Widths.w (L p.b n) ≤ |z.2|) := fun hv => hz (h.vanish z hv)
    push Not at hs
    exact ⟨hs.1.le.trans_eq (OuterProfile.horizontal α (L p.b n)).symm,hs.2.le⟩

def store_profile : profiles (p.store α s D) n :=
  ⟨ofSmooth q h.smooth, store_profile_mem hr h⟩

@[simp] theorem store_profile_value : value (store_profile hr h).val = q :=
  smooth_value q h.smooth

end Gsqg.Plane.Core.General
