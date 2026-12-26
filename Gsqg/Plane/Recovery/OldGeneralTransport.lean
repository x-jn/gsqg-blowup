module

public import Gsqg.Plane.Recovery.OldCentered
public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Seed.MotionTransport
public import Gsqg.TrajectoryBox

/-!
# The centered older field under a general planar motion

The scalar partial sum is pulled back by the given motion. Each density
has a plateau in the current material coordinates. The measured gradient
is the one for the absolute velocity. Subtraction of the velocity at the
center leaves this gradient unchanged.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped ContDiff Topology
namespace Gsqg.Plane.Recovery.Offset
open MovingFrame StripTrace StripGevrey

variable {α γ K T t η : ℝ} {V : Velocity}

private theorem spatial (hV : Core.General.Background K η T V)
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (V t) :=
  hV.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht,trivial⟩)

private theorem analytic (hK : 1 ≤ K) (hη : η ≤ 1)
    (hV : Core.General.Background K η T V) (ht : t ∈ Icc 0 T)
    (z : Point) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) (V t) (z+0)‖ ≤ OldStrips.analytic K j := by
  rw [add_zero]
  have hk := zero_lt_one.trans_le hK
  exact (hV.analytic t ht (j+1) (by omega) z (hz.trans (by norm_num))).trans
    (mul_le_of_le_one_right (by positivity) hη)

private theorem centered_eq (α : ℝ) (f : Field)
    (hV : Core.General.Background K η T V) (ht : t ∈ Icc 0 T) :
    Old.Centered.increment 0 (Local.K α f + V t) = Core.relativeK α f + V t := by
  have hz : V t 0 = 0 := norm_le_zero_iff.mp (by simpa using hV.small t ht 0)
  funext z
  simp only [Old.Centered.increment, Core.relativeK,Pi.add_apply,add_zero,hz]
  abel

private theorem outer_eq (b : ℝ) (n : ℕ) :
    TrajectoryBox.outerRadius b n = OldStrips.outer (Scales.L b n) := by
  rw [TrajectoryBox.outerRadius_eq, OldStrips.outer]
  congr 1
  ring

theorem old_transport (ha : 0 < α) (hu : α < 1) (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {n : ℕ} {m R : ℕ → ℝ} {q : ℕ → Field} {f : Field}
        {T t w η : ℝ} {u Φ Ψ V : Velocity} {M : ℝ → Mat} {F : Frame T M},
      Core.Motion T u Φ Ψ → Core.General.Background K η T V → η ≤ 1 →
      (∀ z, f z = ∑ i ∈ Finset.range (n+1), m i * q i z) →
      (∀ i ≤ n, 0 < m i) → (∀ i ≤ n, 0 < R i) → (∀ i ≤ n, R n ≤ R i) →
      (∀ i ≤ n, m i * R i ^ (-α) ≤ 2 * γ ^ (-α) * Scales.H b i) →
      (∀ i ≤ n, ContDiff ℝ ∞ (q i)) → (∀ i ≤ n, HasCompactSupport (q i)) →
      (∀ i ≤ n, ∀ z, q i z ∈ Icc (0 : ℝ) 1) →
      (∀ i ≤ n, ∀ z, Kernel.radius z ≤ 2*R i → q i (Ψ t z) = 1) →
      0 < w → t ∈ Icc 0 T → F.δ w t / min 1 (R n) ≤ exp (-(9/10)*√(Scales.L b n)) →
      M t = Core.observe α f Ψ V t →
      let U := Core.relativeK α (f ∘ Ψ t) + V t
      let G := fun z => F.B w t (U (F.A w t z) - M t (F.A w t z))
      ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ (∀ z, Free G z) ∧
      (∀ z, ‖z‖ ≤ Scales.Q b (n+1)^5 * TrajectoryBox.outerRadius b n →
        ‖G z‖ ≤ exp (-√(Scales.L b n)/2)) ∧
      (∀ a z : Point, Free (fun y => G (y-a)) z) ∧
      (∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
        ∀ a : Point, ‖a‖ ≤ Widths.Rb α (Scales.L b n) →
          Third α (Scales.D α b n) B d (Widths.Rb α (Scales.L b n))
            (fun z => G (z-a))) := by
  obtain ⟨A,_,hres⟩ := Old.Centered.results ha hu (zero_lt_one.trans_le hK) hγ
  refine ⟨OldGevrey.base A,OldGevrey.base_ge A,?_⟩
  filter_upwards [hres] with b h
  intro n m R q f T t w η u Φ Ψ V M F hf hV hη he hm hr ho hcost hs hc hq hp
    hw ht hgap hM U G
  let Q (i : ℕ) := q i ∘ Ψ t
  let W := Old.Centered.velocity α n m Q (V t)
  have hQ (i : ℕ) (hi : i ≤ n) : ContDiff ℝ ∞ (Q i) ∧ HasCompactSupport (Q i) :=
    hf.transported ht (hs i hi) (hc i hi)
  have hW : W = Local.K α (f ∘ Ψ t) + V t := by
    have hsum : (∑ i ∈ Finset.range (n+1), m i • Q i) = f ∘ Ψ t := by
      funext z
      rw [Function.comp_apply,he,Finset.sum_apply]
      rfl
    dsimp only [W,Old.Centered.velocity]
    rw [hsum]
  have he' : M t = fderiv ℝ W 0 := by
    rw [hW]
    exact hM
  have hP : Old.Centered.increment 0 W = U := by
    rw [hW]
    exact centered_eq _ _ hV ht
  have hV' (z : Point) : Free (V t) z :=
    ⟨(spatial hV ht).differentiable (by simp) _,hV.free _ ht z⟩
  have hfree : ∀ z, Free W z := Old.Centered.velocity_free ha hu m
    (fun i hi => (hQ i hi).1) (fun i hi => (hQ i hi).2) hV'
  have hf' (a z : Point) : Free (fun y => G (y-a)) z := by
    have hv := Old.Centered.frame_free F hw ht hfree 0 a z
    rw [hP] at hv
    exact hv
  have ht' := h (q := Q) (V := V t) (c := 0) hm hr ho hcost
    (fun i hi => (hQ i hi).1) (fun i hi => (hQ i hi).2)
    (fun i hi z => hq i hi (Ψ t z))
    (fun i hi z hz => by rw [add_zero]; exact hp i hi z hz.le)
    (spatial hV ht) (analytic hK hη hV ht)
  have hb := ht'.2 (F := F) hw ht hgap he'
  rw [hP] at hb
  refine ⟨hb.1,?_,?_,?_,hf',hb.2.2⟩
  · have hu' : U 0 = 0 := hP ▸ Old.Centered.zero 0 W
    simp [G,hu']
  · intro z
    simpa only [sub_zero] using hf' 0 z
  · intro z hz
    rw [outer_eq] at hz
    exact hb.2.1 z hz

end Gsqg.Plane.Recovery.Offset
