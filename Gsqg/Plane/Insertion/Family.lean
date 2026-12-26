module

public import Gsqg.Plane.Insertion.Uniform
public import Gsqg.Plane.Insertion.Assemble
public import Gsqg.Plane.Core
public import Gsqg.Plane.Exterior.Localized

/-!
# A uniform two-parameter family of short-lived trials

The profiles have uniform Schwartz bounds. We retain a decomposition into
transported components for the spatial conclusion.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology Pointwise ENNReal

namespace Gsqg.Plane.Insertion
open Spatial
variable {p : Bool} {α R ε B T : ℝ} {f : Data}

def Obstruction (α T R : ℝ) (F G : Data) : Prop :=
  (¬ ExistsThrough α (F+G) T) ∧
    ∃ B : ℝ, 0 < B ∧ ∀ S θ u, S ≤ T → Solves α (F+G) S θ u →
      Local.Separated S F G (R/2) (R/2) B 0 u

/-- The data from the compact core and exterior estimate. -/
structure Site (p : Bool) (α : ℝ) where
  T : ℝ
  R : ℝ
  ε : ℝ
  time : 0 < T
  radius : 0 < R
  tolerance : 0 < ε
  X : Type
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  F : X → Data
  continuous : Continuous F
  sym : ∀ x, Parity p (F x)
  support : ∀ x z, 10 * R < ‖z‖ → F x z = 0
  apply : ∀ G H : X → Data, Continuous G → Continuous H →
    (∀ x, Admissible p α R ε (G x)) → (∀ x, Admissible p α R ε (H x)) →
    ∃ x, Obstruction α T R (F x) (G x + H x)

attribute [instance] Site.topology Site.compact

theorem even_site (ha : 0 < α) (hu : α < 1) : Nonempty (Site true α) := by
  obtain ⟨C,hC,ht⟩ := Exterior.exists_localized_transfer ha hu
  obtain ⟨A⟩ := Core.even α ha hu C hC
  obtain ⟨R,ε,hR,he,hx⟩ := ht A
  let r := max R A.R
  have hr : 0 < r := hR.trans_le (le_max_left ..)
  refine ⟨⟨A.T,r,ε,A.positive,hr,he,A.X,A.f,A.continuous,fun x _ => (A.peak x).even,?_,?_⟩⟩
  · exact fun x z hz => A.support x z (by linarith [show A.R ≤ r from le_max_right ..])
  intro G H hg hh hG hH
  obtain ⟨x,hfail,hsep⟩ := hx r (le_max_left ..) G H hg hh
    (fun x => (hG x).central) (fun x => (hH x).central)
  exact ⟨x,by simpa only [Obstruction,add_assoc] using And.intro hfail hsep⟩

theorem moving_site (core : Core.General.Statement) (ha : 0 < α) (hu : α < 1) :
    Nonempty (Site false α) := by
  obtain ⟨C,hC,ht⟩ := Exterior.General.exists_localized_transfer ha hu
  obtain ⟨A⟩ := core α ha hu C hC
  obtain ⟨R,ε,hR,he,hx⟩ := ht A
  let r := max R A.R
  have hr : 0 < r := hR.trans_le (le_max_left ..)
  refine ⟨⟨A.T,r,ε,A.positive,hr,he,A.X,A.f,A.continuous,(fun _ h => by cases h),?_,?_⟩⟩
  · exact fun x z hz => A.support x z (by linarith [show A.R ≤ r from le_max_right ..])
  intro G H hg hh hG hH
  obtain ⟨x,hfail,hsep⟩ := hx r (le_max_left ..) G H hg hh
    (fun x => (hG x).2) (fun x => (hH x).2)
  exact ⟨x,by simpa only [Obstruction,add_assoc] using And.intro hfail hsep⟩

/-- The raw perturbations have small support and a uniform H² and C¹ bound. -/
def Eligible (R B : ℝ) (u : Data) : Prop :=
  (∀ x : E, 10*R < ‖x‖ → u x = 0) ∧ Small 2 B u ∧
    ∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B

/-- A continuous correction may depend on δ. It must be fixed before
choosing the trial, uniformly over all eligible data in the specified
bounded set. The parameter c is a normalized frequency or support radius. -/
def Prescription (Q : ℝ → ℝ → Data → Prop) : Prop :=
  ∀ R ε B : ℝ, 0 < R → 0 < ε → 0 < B → ∀ W : Set Data,
    Bornology.IsVonNBounded ℝ W →
    ∃ c : ℝ, 0 < c ∧ ∃ Z : Set Data, Bornology.IsVonNBounded ℝ Z ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ L : Data →L[ℝ] Data, ∀ u ∈ W, Eligible R B u →
      (Central u → Central (L u)) ∧ Q c δ (L u) ∧ L u ∈ Z ∧
        (∀ z : E, ‖z‖ ≤ 5*R → L u z = u z) ∧ TwoJets ε (L u - u)

/-- The profile set, horizon, radius and both thresholds are fixed
before N or δ is chosen. -/
def Batch (p : Bool) (α : ℝ) (f : Data) (Q : ℝ → ℝ → Data → Prop) : Prop :=
  ∃ T R c N₀ δ₀ : ℝ, 0 < T ∧ 0 < R ∧ 0 < c ∧ 1 ≤ N₀ ∧ 0 < δ₀ ∧
    ∃ Z : Set Data, Bornology.IsVonNBounded ℝ Z ∧
    ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀, ∀ hd : 0 < δ, ∃ q ∈ Z, Parity p q ∧ Q c δ q ∧
      ∃ F G : Data, background α N hd f + q = F+G ∧ Obstruction α T R F G

theorem batch (hu : α < 1) (site : Nonempty (Site p α)) (hf : Parity p f)
    {Q : ℝ → ℝ → Data → Prop} (correct : Prescription Q) : Batch p α f Q := by
  obtain ⟨A⟩ := site
  have hK := isCompact_range A.continuous
  have hR := A.radius
  obtain ⟨W,hW,hraw⟩ := raw_bounded hu hR f hK
  obtain ⟨B,hB,hb⟩ := Local.uniform_corrected_trials hu hR f hK
    (ContinuousLinearMap.id ℝ Data)
  obtain ⟨c,hc,Z,hZ,hL⟩ := correct A.R A.ε B hR A.tolerance hB W hW
  obtain ⟨N₀,hn⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and (admissible_background α hR A.tolerance hf))
  obtain ⟨δ₀,hδ₀,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hb.and hL).and
      ((eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds))
  refine ⟨A.T,A.R,c,N₀,δ₀,A.time,hR,hc,(hn N₀ le_rfl).1,hδ₀,Z,hZ,?_⟩
  intro N hN δ hδ hd
  obtain ⟨h1,hbg⟩ := hn N hN
  obtain ⟨⟨hsize,L,hcorr⟩,hle⟩ := hsmall hδ
  let U := fun x => raw α N hR f δ (A.F x)
  have hU : Continuous U := A.continuous.sub continuous_const
  have hp (x : A.X) : Parity p (U x) := by
    intro h
    unfold U raw
    rw [flatten_pos hd]
    exact central_sub (A.sym x h) (window_central (cutoff_central hR)
      (bg_central α (one_pos.trans_le h1) hd (hf h)))
  have adm (x : A.X) : Eligible A.R B (U x) := by
    have hsz : size (U x) < B := (hsize N h1 _ (mem_range_self x)).1
    exact ⟨raw_support α N hR f hd (A.support x),small_of_size hsz,jets_of_size hsz⟩
  have ok := fun x => hcorr (U x) (hraw N h1 δ ⟨hd,hle⟩ _ (mem_range_self x)) (adm x)
  have hp' (x : A.X) : Parity p (L (U x)) := fun h => (ok x).1 (hp x h)
  obtain ⟨x,hx⟩ := A.apply (fun _ => flatPart α N hd (cutoff hR) f) (fun x => L (U x) - U x)
    continuous_const ((L.continuous.comp hU).sub hU) (fun _ => hbg δ hd hle)
    (fun x => admissible_correction α hR A.tolerance (hp x) (hp' x)
      (ok x).2.2.2.1 (ok x).2.2.2.2)
  refine ⟨L (U x),(ok x).2.2.1,hp' x,(ok x).2.1,_,_,?_,hx⟩
  simpa only [U,add_assoc] using trial_identity α N hR hd f (A.F x) L

end Gsqg.Plane.Insertion
