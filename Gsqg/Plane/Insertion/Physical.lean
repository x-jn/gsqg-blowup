module

public import Gsqg.Plane.Insertion.Prescription
public import Gsqg.Plane.Strong
public import Gsqg.Plane.Local.PhysicalLocality

/-!
# Physical insertion at a prescribed point

Choose the speed using the separated dynamics and the regular interval
of the unperturbed background. The length can then be arbitrarily small.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane

open Spatial MomentCorrection

def AtCenter (p : Bool) (a : E) (f : Data) : Prop :=
  p = true → Translation.EvenAt a f

def Placed (p : Bool) (α s β ε τ : ℝ) (a : E) (Ω : Set E) (f b : Data) : Prop :=
  b ≠ 0 ∧ lifetime α (f+b) < lifetime α f ∧ AtCenter p a b ∧
    JointSmall s β ε b ∧ Early α τ (f+b) ∧ Local.Localized α a Ω (f+b)

namespace Insertion

variable {α N δ c s β ε τ r K : ℝ} {p : Bool} {f q : Data} {a : E} {Ω : Set E}

def Restore (α : ℝ) (a : E) (Q : ℝ → ℝ → Data → Prop) (P : Data → Prop) : Prop :=
  ∀ c N : ℝ, 0 < c → 0 < N → ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ hd : 0 < δ, ∀ q : Data, Q c δ q → P (shift a (perturb α N hd q))

/-- Every sufficiently large speed and then every sufficiently small
length work. The bounded family does not depend on either of them. -/
theorem place_uniform (ha : 0 < α) (hu : α < 1)
    (site : Nonempty (Site p α)) (hf : AtCenter p a f)
    (hs : s < 1+α) (hb : 0 < β) (hl : β < α) (he : 0 < ε) (ht : 0 < τ)
    (hΩ : IsOpen Ω) (hx : a ∈ Ω) {Q : ℝ → ℝ → Data → Prop} {P : Data → Prop}
    (correct : Prescription Q) (restoreP : Restore α a Q P) :
    ∃ T : ℝ, 0 < T ∧ ∃ Z : Set Data, Bornology.IsVonNBounded ℝ Z ∧
    ∀ᶠ N : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ hd : 0 < δ, ∃ q ∈ Z, ∃ b : Data, b = shift a (perturb α N hd q) ∧
        Placed p α s β ε τ a Ω f b ∧ P b ∧ lifetime α (f+b) ≤ ENNReal.ofReal (T/N) := by
  have hf' : Parity p (shift (-a) f) := fun h => (Translation.central_iff a f).mpr (hf h)
  obtain ⟨T,R,c,N₀,δ₀,hT,hR,hc,hN₀,hδ₀,Z,hZ,hchoose⟩ := batch hu site hf' correct
  obtain ⟨D,hD,hprof⟩ := mass_size hZ
  obtain ⟨N₁,δ₁,_,hδ₁,hlocal⟩ := Local.locality_threshold ha hu hT hD hR f a hΩ hx
  obtain ⟨S,hS⟩ := Local.positive_iff.mp (Local.lifetime_pos ha hu f)
  have hmin := lt_min ht (Local.closed_positive hS)
  have hε : 0 < ε / 4 := by positivity
  refine ⟨T,hT,Z,hZ,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,
    eventually_gt_atTop (T / min τ S)] with N hn hn' htN
  have hN := one_pos.trans_le (hN₀.trans hn)
  have htime : T/N < min τ S := (div_lt_iff₀ hN).mpr
    (((div_lt_iff₀ hmin).mp htN).trans_eq (mul_comm _ _))
  filter_upwards [Ioc_mem_nhdsGT hδ₀,Ioc_mem_nhdsGT hδ₁,
    uniform_trials ha hu hs hN hε hc D 1,
    uniform_holder ha hu hb hl hN hD hε,restoreP c N hc hN] with δ hd₀ hd₁ htr hhol hp
  have hd : 0 < δ := hd₀.1
  obtain ⟨q,hq,hp',hQ,F,G,hbg,hfail,hsep⟩ := hchoose N hn δ hd₀ hd
  obtain ⟨h2,hjet,hmass⟩ := hprof q hq
  let b := shift a (perturb α N hd q)
  have hloc := hlocal N hn' δ hd₁ hd hjet hmass hbg hfail hsep
  obtain ⟨θ,u,hm⟩ := Local.exists_maximal ha hu (f + b)
  obtain ⟨W,_,hle,heq⟩ := Local.restore_lifespan hT hN hd hbg hfail hm
  have hlife : lifetime α (f+b) ≤ ENNReal.ofReal (T/N) :=
    heq.trans_le (ENNReal.ofReal_le_ofReal hle)
  have hshort : Short α (min τ S) (f+b) :=
    ⟨hlife.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hmin).mpr htime),θ,u,hm⟩
  obtain ⟨hne,hlt,hear⟩ := strictly_earlier ha hu hS hshort
  obtain ⟨hsm,_,_,_,hpar⟩ := htr hd q h2
  exact ⟨hd,q,hq,b,rfl,⟨hne,hlt,fun h => Translation.even_shift a (hpar p hp' h),
    ⟨_,hε,by linarith,Translation.small a hsm,Local.shift_holder_small a (hhol hd q hjet)⟩,
    hear,hloc⟩,hp hd q hQ,hlife⟩

theorem place (ha : 0 < α) (hu : α < 1)
    (site : Nonempty (Site p α)) (hf : AtCenter p a f)
    (hs : s < 1+α) (hb : 0 < β) (hl : β < α) (he : 0 < ε) (ht : 0 < τ)
    (hΩ : IsOpen Ω) (hx : a ∈ Ω) {Q : ℝ → ℝ → Data → Prop} {P : Data → Prop}
    (correct : Prescription Q) (restoreP : Restore α a Q P) :
    ∃ b, Placed p α s β ε τ a Ω f b ∧ P b := by
  obtain ⟨_,_,_,_,h⟩ := place_uniform ha hu site hf hs hb hl he ht hΩ hx correct restoreP
  obtain ⟨_,hδ⟩ := h.exists
  obtain ⟨_,_,_,_,b,_,hb,hP,_⟩ := hδ.exists
  exact ⟨b,hb,hP⟩

theorem physical_support (α N : ℝ) (a : E) (hd : 0 < δ)
    (hq : tsupport (q : E → ℝ) ⊆ Metric.ball 0 c) (hr : c*δ < r) :
    tsupport (shift a (perturb α N hd q) : E → ℝ) ⊆ Metric.ball a r := by
  have hs : Function.support (shift a (perturb α N hd q) : E → ℝ) ⊆
      Metric.closedBall a (c*δ) := by
    intro x hx
    have hne : q (δ⁻¹ • (x-a)) ≠ 0 := by
      intro he
      exact hx (by rw [Translation.shift_apply,perturb_apply,he,mul_zero])
    have ht := hq (subset_tsupport _ hne)
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
      ← div_eq_inv_mul] at ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact ((div_lt_iff₀ hd).mp ht).le
  exact (closure_minimal hs Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hr)

theorem gap_restore (α : ℝ) (a : E) (K : ℝ) :
    Restore α a (fun c _ => Gap c) (Gap K) := by
  intro c N hc _
  filter_upwards [shrink_eventually hc K] with δ h
  intro hd q hq
  apply Translation.gap
  exact fun ξ hξ => (hq.rescale hd (perturb_apply α N hd q)) ξ
    (hξ.trans ((le_div_iff₀ hd).mpr h.le))

theorem moment_restore (α : ℝ) (a : E) (m : ℕ) (hr : 0 < r) :
    Restore α a (Confined (Moments m)) (fun b =>
      Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b) := by
  intro c N _ _
  filter_upwards [shrink_eventually hr c] with δ h
  rintro hd q ⟨hc,hs,hm⟩
  exact ⟨Translation.compact _ (Spatial.compact hc hd (perturb_apply α N hd q)),
    physical_support α N a hd hs h,Translation.moments _ (Spatial.moments hm hd
      (perturb_apply α N hd q))⟩

end Insertion
end Gsqg.Plane
