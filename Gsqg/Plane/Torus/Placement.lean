module

public import Gsqg.Plane.Torus.Spatial
public import Gsqg.Plane.Torus.Singular
public import Gsqg.Plane.Torus.LocalMeasure
public import Gsqg.Plane.Torus.Strong
public import Gsqg.Plane.Torus.TranslateLines

/-!
# Placement of a periodic singularity

Given any positive radius, the perturbation and every limiting gradient
singularity can be confined to the requested periodic ball. Localization
holds on the original maximal solution. It does not assert that a chosen
material trajectory ends at a singular point.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Real ENNReal Topology

namespace Gsqg.Plane.Torus

open Local

def Located (α τ : ℝ) (c : Point) (r : ℝ) (F : Field) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T < τ ∧ Gsqg.lifetime α F = ENNReal.ofReal T ∧
    ∃ θ u, Gsqg.Maximal α F θ u ∧ Gsqg.Diverges θ T ∧
      Tendsto (fun t => Gsqg.gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
      (∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M) ∧
      (∫⁻ t in Ico 0 T, localGradient c r (θ t)) = ⊤ ∧
      Tendsto (fun t => localGradient c r (θ t)) (𝓝[<] T) (𝓝 ⊤) ∧
      IsCompact (cell ∩ singularSet T θ) ∧ (cell ∩ singularSet T θ).Nonempty ∧
      ∀ x ∈ singularSet T θ, InBall c r x

def PlacedStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → ∀ c : Point,
    (e = true → ∀ z, f (c-z) = f (c+z)) →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r →
    ∀ F : Finset Mode, ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧
      (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, InBall c r x) ∧ LineGap F b ∧
      (∀ k ∈ lineModes F, Gsqg.fourier (f+b) k = Gsqg.fourier f k) ∧
      SmallBoth s β ε b ∧ Gsqg.lifetime α (f+b) < Gsqg.lifetime α f ∧
      Located α τ c r (f+b)

variable {α τ r : ℝ} {e : Bool} {f : Field} {c : Point}

theorem located_of_early (hr : 0 < r) (hb : ExteriorBound α f c (r/2))
    (h : EarlyBlowup α τ f) : Located α τ c r f := by
  obtain ⟨T,hT,hτ,he,θ,u,hm,hd,hg⟩ := h
  obtain ⟨B,hB⟩ := hb.on_maximal hm he
  have hB' (t) (ht : t ∈ Ico 0 T) (x) (hx : ¬ InBall c r x) : Gsqg.gradSize (θ t) x ≤ B := by
    apply hB t ht x
    rintro ⟨k,hk⟩
    exact hx ⟨k,hk.trans (half_lt_self hr)⟩
  have hreg (t) (ht : t ∈ Ico 0 T) : SmoothPeriodic (θ t) := by
    obtain ⟨S,htS,hST⟩ := exists_between ht.2
    have hs := hm.solves S (ht.1.trans_lt htS)
      (((ENNReal.ofReal_lt_ofReal_iff hT).mpr hST).trans_eq he.symm)
    exact Gsqg.Lifetime.slice hs ⟨ht.1,htS.le⟩
  have heq (t) (ht : t ∈ Ico 0 T) : gradInside c r (θ t) = localGradient c r (θ t) :=
    gradInside_eq_localGradient (hreg t ht) c r
  refine ⟨T,hT,hτ,he,θ,u,hm,hd,hg,⟨B,hB'⟩,?_,?_,compact_singular T θ,
    nonempty_singular hT hg,singular_confined hr hB⟩
  · exact (setLIntegral_congr_fun measurableSet_Ico heq).symm.trans (localized_divergence hd hB')
  · refine (localized_tendsto hT hg hB').congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact heq t ⟨ht.1.le,ht.2⟩


theorem placed_of_sites (h : ∀ α : ℝ, 0 < α → α < 1 → Nonempty (Site e α)) :
    PlacedStatement e := by
  intro α ha hu f hf c hsym s β hs hβ hl ε τ r he ht hr F
  obtain ⟨a⟩ := h α ha hu
  obtain ⟨S,hS⟩ := Gsqg.Lifetime.initial_existence (Gsqg.LocalTheory.uniform_duration ha hu) hf
  have htime := lt_min ht (Gsqg.Lifetime.closed_positive hS)
  let f₀ : Field := fun x => f (c+x)
  have hsym' : Symmetry e f₀ := fun hp z => hsym hp z
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨g,hg,haway,hlo,hhi⟩ := a.placed_short ha hu (Translation.regular hf c)
    hsym' hs hβ hl hd htime (half_pos hr) F
  let b : Field := fun x => g (-c+x)
  obtain ⟨hb,hp,hball,hgap,hamp,hsm,hsmall,_,hlt⟩ :=
    translate_lines (f := f) c (half_pos (half_pos hr)) hg.smooth hg.symmetry hg.support
      hg.lines hg.amplitude hg.summable hg.small hlo hhi
  have hbefore : Gsqg.lifetime α (f+b) < Gsqg.lifetime α f :=
    (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_right τ S))).trans_le
      (Gsqg.Lifetime.closed_le_lifetime hS)
  have hbound : ExteriorBound α (f+b) c (r/2) := by
    have heq : f+b = fun x => (f₀+g) (-c+x) := by
      funext x
      simp only [Pi.add_apply,f₀,b,add_neg_cancel_left]
    rw [heq]
    exact haway.translate c
  refine ⟨b,?_,hb,hp,?_,hgap,?_,⟨ε/4,hd,by linarith,hamp,hg.oscillation.translate (-c),
    hsm,hsmall⟩,hbefore,located_of_early hr hbound (early_blowup ha hu (smooth_add hf hb)
      (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left τ S))))⟩
  · intro hzero
    rw [hzero,add_zero] at hbefore
    exact lt_irrefl _ hbefore
  · intro x hx
    obtain ⟨k,hk⟩ := hball x hx
    exact ⟨k,(Exterior.norm_L_upper _).trans_lt (by linarith only [hk,hr])⟩
  · intro k hk
    exact (FourierDeriv.fourier_add hf.1.continuous hb.1.continuous k).trans
      (by rw [hgap.zero k hk,add_zero])

theorem even_placed : PlacedStatement true := placed_of_sites (fun _ ha hu => even_site ha hu)

theorem placed_of_general (h : Core.General.Statement) : PlacedStatement false :=
  placed_of_sites (fun _ ha hu => moving_site h ha hu)

end Gsqg.Plane.Torus
