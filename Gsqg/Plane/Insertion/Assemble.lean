module

public import Gsqg.Plane.Insertion.Trials
public import Gsqg.Plane.Insertion.Holder
public import Gsqg.Plane.Exterior.Interface
public import Gsqg.Plane.Local

/-!
# Assembly of the even insertion statements

Here the two remaining analytic inputs are explicit. One is the obstruction
to a common flow for the even core, and the other transports the small
exterior components. Maximal existence and the initial data estimates are
proved for the actual planar law. No scaled solution is added to another.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Insertion

open Spatial Exterior Core

variable {α R R₁ ε δ N C : ℝ} {f : Data}

/-- At every fixed α a common choice is needed for the kernel constant. -/
def Inputs : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 1 ≤ C ∧ Nonempty (EvenCore α C) ∧ Transfer α C

theorem inputs_of_core_transfer (h : EvenStatement)
    (e : ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 1 ≤ C ∧ Transfer α C) : Inputs := by
  intro α ha hu
  obtain ⟨C, hc, ht⟩ := e α ha hu
  exact ⟨C,hc,h α ha hu C hc,ht⟩

theorem zero_ready (α R : ℝ) (hε : 0 < ε) : Ready α R ε 0 := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ε, ε, hε, hε, ?_, ?_, ?_⟩
  · intro z
    simpa using hε.le
  · intro z
    change ‖fderiv ℝ (0 : E → ℝ) z‖ ≤ ε
    simpa using hε.le
  · rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_one]

theorem A_of_inputs (h : Inputs) : AStatement := by
  apply Amplitude.prescribed_iff_no_through.mpr
  intro α ha hu
  obtain ⟨C, _, ⟨A⟩, htr⟩ := h α ha hu
  obtain ⟨R, ε, _, hε, ht⟩ := htr A
  obtain ⟨x, hx⟩ := ht R le_rfl (fun _ => 0) (fun _ => 0)
    continuous_const continuous_const (fun _ => zero_ready α R hε) (fun _ => zero_ready α R hε)
  exact ⟨A.f x, A.T, A.peak x, A.positive, by simpa using hx,
    Local.exists_maximal ha hu (A.f x)⟩

theorem trial_identity (α N : ℝ) (hR : 0 < R) (hd : 0 < δ) (f u : Data)
    (L : Data →L[ℝ] Data) :
    background α N hd f + L (raw α N hR f δ u) =
      u + flatPart α N hd (cutoff hR) f + (L (raw α N hR f δ u) - raw α N hR f δ u) := by
  unfold raw flatPart
  rw [flatten_pos hd]
  abel

/-- A data prescription may depend on the normalized spectral radius c. -/
theorem inner_controlled (ha : 0 < α) (hu : α < 1) (A : EvenCore α C) (htr : Transfer α C)
    (hf : Central f) (Q : ℝ → Data → Prop)
    (correct : ∀ R ε B : ℝ, 0 < R → 0 < ε → 0 < B →
      ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∃ L : Data →L[ℝ] Data, ∀ u : Data, Raw R B u →
        Central (L u) ∧ Q c (L u) ∧ Small 2 D (L u) ∧ Ready α R ε (L u - u)) :
    ∃ᶠ N : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧ ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ hd : 0 < δ, ∃ X : Set Data,
        (∀ q ∈ X, Parity true q ∧ Q c q ∧ TwoJets D q ∧ Small 2 D q ∧
          ∃ θ u, Maximal α (background α N hd f + q) θ u) ∧
        ¬ ∀ q ∈ X, ExistsThrough α (background α N hd f + q) A.T := by
  obtain ⟨R₁, ε, hR₁, hε, ht⟩ := htr A
  let R := max R₁ A.R
  have hR : 0 < R := hR₁.trans_le (le_max_left ..)
  have hS := isCompact_range A.continuous
  have he : ∀ u ∈ range A.f, Central u := by
    rintro _ ⟨x,rfl⟩
    exact (A.peak x).even
  have hs : ∀ u ∈ range A.f, ∀ z : E, 10 * R < ‖z‖ → u z = 0 := by
    rintro _ ⟨x,rfl⟩ z hz
    exact A.support x z (by linarith [show A.R ≤ R from le_max_right ..])
  apply Eventually.frequently
  filter_upwards [background_ready α hR hε hf, eventually_ge_atTop (1 : ℝ)] with N hbg hN
  obtain ⟨B,hB,hr⟩ := raw_uniform hu hN hR hf hS he hs
  obtain ⟨c,D,hc,_,L,hL⟩ := correct R ε B hR hε hB
  obtain ⟨E₀, hE⟩ := hS.exists_bound_of_continuousOn
    (size_continuous.comp L.continuous).continuousOn
  have hw := (size_continuous.comp L.continuous).tendsto 0
  simp only [Function.comp_apply, map_zero, size_zero] at hw
  have hlim := hw.comp (flatten_zero hu hN (cutoff hR) f)
  refine ⟨c,hc,max E₀ 0 + 1,by positivity,Eventually.frequently ?_⟩
  filter_upwards [hlim.eventually_lt_const zero_lt_one, hr, self_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with δ hlimδ hraw hδ hd1
  have hd : 0 < δ := hδ
  let U := fun x => raw α N hR f δ (A.f x)
  have hU : Continuous U := A.continuous.sub continuous_const
  have ok := fun x => hL (U x) (hraw _ (mem_range_self x))
  refine ⟨hd,range (fun x => L (U x)),?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨hc',hq,_,_⟩ := ok x
    have hsize : size (L (U x)) < max E₀ 0 + 1 := by
      unfold U raw
      rw [map_sub]
      refine (size_sub _ _).trans_lt (add_lt_add_of_le_of_lt ?_ hlimδ)
      exact ((le_abs_self _).trans (hE _ (mem_range_self x))).trans (le_max_left _ _)
    refine ⟨fun _ => hc',hq,?_,small_of_size hsize,Local.exists_maximal ha hu _⟩
    intro i hi z
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ i z).trans
      (jets_of_size hsize i hi).le
  · intro h
    obtain ⟨x,hx⟩ := ht R (le_max_left ..)
      (fun _ => flatPart α N hd (cutoff hR) f) (fun x => L (U x) - U x)
      continuous_const ((L.continuous.comp hU).sub hU)
      (fun _ => hbg δ hd hd1) (fun x => (ok x).2.2.2)
    apply hx
    have hx' := h _ (mem_range_self x)
    change ExistsThrough α (background α N hd f + L (raw α N hR f δ (A.f x))) A.T at hx'
    rwa [trial_identity] at hx'

theorem inner (ha : 0 < α) (hu : α < 1) (A : EvenCore α C) (htr : Transfer α C)
    (hf : Central f) (Q : ℝ → Data → Prop)
    (correct : ∀ R ε B : ℝ, 0 < R → 0 < ε → 0 < B →
      ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∃ L : Data →L[ℝ] Data, ∀ u : Data, Raw R B u →
        Central (L u) ∧ Q c (L u) ∧ Small 2 D (L u) ∧ Ready α R ε (L u - u)) :
    ∃ᶠ N : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ hd : 0 < δ, ∃ X : Set Data,
        (∀ q ∈ X, Parity true q ∧ Q c q ∧ Small 2 D q ∧
          ∃ θ u, Maximal α (background α N hd f + q) θ u) ∧
        ¬ ∀ q ∈ X, ExistsThrough α (background α N hd f + q) A.T := by
  apply (inner_controlled ha hu A htr hf Q correct).mono
  rintro N ⟨c,hc,D,_,ht⟩
  refine ⟨c,hc,D,ht.mono ?_⟩
  rintro δ ⟨hd,X,hX,hn⟩
  refine ⟨hd,X,fun q hq => ?_,hn⟩
  obtain ⟨hp,hQ,_,hm⟩ := hX q hq
  exact ⟨hp,hQ,hm⟩

theorem B_of_inputs (h : Inputs) : BStatement true := by
  apply moments_of_inner
  intro α ha hu f hf m
  obtain ⟨C,_,⟨A⟩,htr⟩ := h α ha hu
  have hi := inner ha hu A htr (hf rfl) (fun _ q => Compact q ∧ Moments m q)
    (fun _ _ _ hR hε hB => by
      obtain ⟨D,hD,t⟩ := moment_trials α hR hε hB m
      exact ⟨1,D,one_pos,hD,t⟩)
  refine ⟨A.T,A.positive,hi.mono ?_⟩
  rintro N ⟨_,_,D,hD⟩
  exact ⟨D,hD⟩

theorem C_of_inputs (h : Inputs) : CStatement true := by
  apply frequency_of_inner
  intro α ha hu f hf
  obtain ⟨C,_,⟨A⟩,htr⟩ := h α ha hu
  exact ⟨A.T,A.positive,inner ha hu A htr (hf rfl) Gap
    (fun _ _ _ hR hε hB => gap_trials α hR hε hB)⟩

theorem all_of_inputs (h : Inputs) :
    AStatement ∧ BStatement true ∧ CStatement true ∧ DensityStatement true :=
  ⟨A_of_inputs h, B_of_inputs h, C_of_inputs h, density_of_frequency true (C_of_inputs h)⟩

end Gsqg.Plane.Insertion
