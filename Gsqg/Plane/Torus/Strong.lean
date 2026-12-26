module

public import Gsqg.Plane.Torus.Insertion
public import Gsqg.Plane.Torus.CenteredLines

/-!
# Periodic insertion in a prescribed ball with joint norm control

The two norms, the constraints on entire frequency lines and failure of
continuation all refer to a single datum. The lifespan is shorter than
that of the background, whether the latter is finite or infinite.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Real ENNReal Topology

namespace Gsqg.Plane.Torus

open Local

def EarlyBlowup (α τ : ℝ) (f : Field) : Prop :=
  ∃ T : ℝ, 0 < T ∧ T < τ ∧ Gsqg.lifetime α f = ENNReal.ofReal T ∧
    ∃ θ u, Gsqg.Maximal α f θ u ∧ Gsqg.Diverges θ T ∧
      Tendsto (fun t => Gsqg.gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤)

/-- Support and Hölder distance both use the Euclidean metric. -/
def StrongStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → ∀ c : Point,
    (e = true → ∀ z, f (c-z) = f (c+z)) →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r →
    ∀ F : Finset Mode, ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧
      (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, ∃ k : Mode, ‖L (x - c - lattice k)‖ < r) ∧
      LineGap F b ∧ (∀ k ∈ F, Gsqg.fourier (f+b) k = Gsqg.fourier f k) ∧
      SmallBoth s β ε b ∧ Gsqg.lifetime α (f+b) < Gsqg.lifetime α f ∧
      EarlyBlowup α τ (f+b)

variable {α β τ ε : ℝ} {f g : Field} {e : Bool}

theorem early_blowup (ha : 0 < α) (hu : α < 1) (hf : SmoothPeriodic f)
    (hlt : Gsqg.lifetime α f < ENNReal.ofReal τ) : EarlyBlowup α τ f := by
  obtain ⟨θ,u,hm,hd⟩ := Gsqg.LocalTheory.local_theory ha hu f hf
  have hn := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hτ := ENNReal.ofReal_pos.mp (hm.positive.trans hlt)
  have hT := (ENNReal.ofReal_toReal hn).symm
  exact ⟨_, ENNReal.toReal_pos hm.positive.ne' hn,
    (ENNReal.ofReal_lt_ofReal_iff hτ).mp (hT.symm.trans_lt hlt), hT, θ,u,hm, hd _ hT,
    Gsqg.LocalTheory.gradient_to_top ha hu hm hT⟩

theorem Oscillation.translate (h : Oscillation β ε g) (c : Point) :
    Oscillation β ε (fun x => g (c+x)) := by
  intro x y
  simpa only [add_sub_add_left_eq_sub] using h (c+x) (c+y)

theorem strong_of_sites (h : ∀ α : ℝ, 0 < α → α < 1 → Nonempty (Site e α)) :
    StrongStatement e := by
  intro α ha hu f hf c hsym s β hs hβ hl ε τ r he ht hr F
  obtain ⟨a⟩ := h α ha hu
  obtain ⟨S,hS⟩ := Gsqg.Lifetime.initial_existence (Gsqg.LocalTheory.uniform_duration ha hu) hf
  have htime := lt_min ht (Gsqg.Lifetime.closed_positive hS)
  have hsym' : Symmetry e (fun x => f (c+x)) := fun hp z => hsym hp z
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨g,hg,hlo,hhi⟩ := a.short ha hu (Translation.regular hf c) hsym' hs hβ hl hd htime
    (half_pos (half_pos hr)) F
  let b : Field := fun x => g (-c+x)
  obtain ⟨hb,hp,hball,hgap,hamp,hsm,hsmall,_,hlt⟩ :=
    translate_lines (f := f) c (half_pos hr) hg.smooth hg.symmetry hg.support hg.lines
      hg.amplitude hg.summable hg.small hlo hhi
  have hbefore : Gsqg.lifetime α (f+b) < Gsqg.lifetime α f :=
    (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_right τ S))).trans_le
      (Gsqg.Lifetime.closed_le_lifetime hS)
  refine ⟨b,?_,hb,hp,?_,hgap,?_,⟨ε/4,hd,by linarith,hamp,hg.oscillation.translate (-c),
    hsm,hsmall⟩,hbefore,early_blowup ha hu (smooth_add hf hb)
      (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left τ S)))⟩
  · intro hzero
    rw [hzero,add_zero] at hbefore
    exact lt_irrefl _ hbefore
  · intro x hx
    obtain ⟨k,hk⟩ := hball x hx
    exact ⟨k,(Exterior.norm_L_upper _).trans_lt (by linarith only [hk])⟩
  · intro k hk
    exact (FourierDeriv.fourier_add hf.1.continuous hb.1.continuous k).trans
      (by rw [hgap.gap k hk,add_zero])

theorem even_strong : StrongStatement true := strong_of_sites (fun _ ha hu => even_site ha hu)

theorem strong_of_general (h : Core.General.Statement) : StrongStatement false :=
  strong_of_sites (fun _ ha hu => moving_site h ha hu)

end Gsqg.Plane.Torus
