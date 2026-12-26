module

import Solution

/-! Applications and axiom reports in the proof environment alone. -/
open Gsqg.Plane
open scoped ENNReal

#print axioms Gsqg.Plane.Core.even
#print axioms Gsqg.Plane.Exterior.exists_transfer
#print axioms Gsqg.Plane.Insertion.inputs
#print axioms Gsqg.Plane.compact_peak
#print axioms Gsqg.Plane.local_moments
#print axioms Gsqg.Plane.joint_gap
#print axioms Gsqg.Plane.moments
#print axioms Gsqg.Plane.frequency_gap
#print axioms Gsqg.Plane.dense
#print axioms Gsqg.Plane.even
#print axioms Gsqg.Replica.small

example : ∃ g : Data, Peak g ∧ lifetime (1/2) g = ENNReal.ofReal 3 ∧
    ∃ θ u, Maximal (1/2) g θ u :=
  compact_peak (1/2) (by norm_num) (by norm_num) 3 (by norm_num)

example (f : Data) (hf : Central f) :
    ∃ b : Data, Parity true b ∧ Compact b ∧ Moments 13 b ∧
      Small (-2) (1/100) b ∧ Short (1/2) (1/1000) (f+b) :=
  moments (1/2) (by norm_num) (by norm_num) f (fun _ => hf) (-2) (by norm_num)
    _ _ (by norm_num) (by norm_num) 13

example (f : Data) (hf : Central f) :
    ∃ b : Data, Parity true b ∧ Gap 1000 b ∧ Small (7/5) (1/100) b ∧
      Short (1/2) (1/1000) (f+b) :=
  frequency_gap (1/2) (by norm_num) (by norm_num) f (fun _ => hf) (7/5)
    (by norm_num) _ _ (by norm_num) (by norm_num) _ (by norm_num)

#print axioms Gsqg.main
#print axioms Gsqg.prescribed
#print axioms Gsqg.Plane.regularity
#print axioms Gsqg.Plane.theoremA
#print axioms Gsqg.Plane.theoremB
#print axioms Gsqg.Plane.theoremC
#print axioms Gsqg.Plane.prescribed_even
#print axioms Gsqg.Plane.density_even
#print axioms Gsqg.Plane.Local.local_theory
#print axioms Gsqg.Plane.Frequency.compact_gap_zero

open Set MeasureTheory

example : ∃ g : Data, Peak g ∧
    tsupport (g : E → ℝ) ⊆ Metric.ball 0 (1/5) ∧
    JointSmall (5/4) (1/4) (1/100) g ∧ Breakdown (1/2) 3 g :=
  theoremA (1/2) (by norm_num) (by norm_num) 3 (by norm_num) (5/4) (1/4)
    (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)

example (f : Data) (hf : Central f) :
    ∃ b : Data, b ≠ 0 ∧ lifetime (1/2) (f+b) < lifetime (1/2) f ∧
      Parity true b ∧ Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball 0 (1/7) ∧
      Moments 13 b ∧ JointSmall (-2) (1/3) (1/100) b ∧ Early (1/2) (1/1000) (f+b) :=
  theoremB (1/2) (by norm_num) (by norm_num) f (fun _ => hf) (-2) (1/3)
    (by norm_num) (by norm_num) (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num) 13

example (f : Data) (hf : Central f) :
    ∃ b : Data, b ≠ 0 ∧ lifetime (1/2) (f+b) < lifetime (1/2) f ∧
      Parity true b ∧ Gap 1000 b ∧ (∀ m, Moments m b) ∧
      EqOn (fourier (f + b)) (fourier f) (Metric.closedBall 0 1000) ∧
      JointSmall (7/5) (1/4) (1/100) b ∧ Early (1/2) (1/1000) (f+b) :=
  theoremC (1/2) (by norm_num) (by norm_num) f (fun _ => hf) (7/5) (1/4)
    (by norm_num) (by norm_num) (by norm_num) _ _ _ (by norm_num) (by norm_num) (by norm_num)

#print axioms Gsqg.Plane.theoremD
#print axioms Gsqg.Plane.unrestricted_moments
#print axioms Gsqg.Plane.unrestricted_gap
#print axioms Gsqg.Plane.prescribed_all
#print axioms Gsqg.Plane.density_all
#print axioms Gsqg.Plane.law_iff_fourierLaw
#print axioms Gsqg.Plane.placed_peak
#print axioms Gsqg.Plane.placed_even
#print axioms Gsqg.Plane.placed
#print axioms Gsqg.Plane.singular_point
#print axioms Gsqg.Plane.Torus.even_placed
#print axioms Gsqg.Plane.Torus.placed
#print axioms Gsqg.Plane.Torus.even_placed_density
#print axioms Gsqg.Plane.Torus.density_all
#print axioms Gsqg.Plane.RealStrip.GeneralStrip.proposition
#print axioms Gsqg.Plane.Core.General.statement
#print axioms Gsqg.Plane.Local.gradient_tail
#print axioms Gsqg.Plane.Local.compact_singularSet
#print axioms Gsqg.Plane.Local.gradient_lower_rate
#print axioms Gsqg.Plane.Solves.fourierLaw
#print axioms Gsqg.Plane.Insertion.place_uniform
#print axioms Gsqg.Plane.Torus.centered_lines

#print axioms Gsqg.Plane.prescribed_placed_even
#print axioms Gsqg.Plane.prescribed_placed
#print axioms Gsqg.Plane.Torus.prescribed_placed_even
#print axioms Gsqg.Plane.Torus.prescribed_placed

/- Applications with no hypothesis on the background's symmetry. -/
example (f : Data) (a : E) (D : Finset E) :
    ∃ b : Data, b ≠ 0 ∧ Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball a (1/37) ∧
      Moments 19 b ∧ LineGaps D b ∧ JointSmall (-5) (1/3) (1/1000) b ∧
      lifetime (1/2) (f+b) < lifetime (1/2) f ∧ Early (1/2) (1/10000) (f+b) ∧
      Local.Localized (1/2) a (Metric.ball a (1/100)) (f+b) := by
  obtain ⟨b,⟨hne,ht,_,hsize,he,hl⟩,hc,hb,hm,hlines⟩ :=
    (placed (1/2) (by norm_num) (by norm_num) f a (by simp [AtCenter])
      _ Metric.isOpen_ball (Metric.mem_ball_self (show (0 : ℝ) < 1/100 by norm_num))
      (-5) (1/3) (by norm_num) (by norm_num) (by norm_num)
      (1/1000) (1/10000) (by norm_num) (by norm_num)).2.1 (1/37) (by norm_num) 19 D
  exact ⟨b,hne,hc,hb,hm,hlines,hsize,ht,he,hl⟩

example (f : Data) (a : E) :
    ∃ b : Data, Placed false (1/2) (7/5) (1/4) (1/100) (1/1000) a
      (Metric.ball a 1) f b ∧ Gap 1000 b ∧ (∀ m, Moments m b) ∧
      EqOn (fourier (f+b)) (fourier f) (Metric.closedBall 0 1000) :=
  (placed (1/2) (by norm_num) (by norm_num) f a (by simp [AtCenter])
    _ Metric.isOpen_ball (Metric.mem_ball_self one_pos)
    (7/5) (1/4) (by norm_num) (by norm_num) (by norm_num)
    _ _ (by norm_num) (by norm_num)).2.2 1000 (by norm_num)

example (F : Spectrum) (hF : F ∈ Hs false (-7)) (f₀ : Data)
    (h : angularRepresentative (-7) F =ᵐ[volume.restrict (Metric.closedBall (0 : E) 3)]
      fourier f₀) :
    ∃ g : Data, Parity false g ∧ Early (3/4) (1/32) g ∧
      EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 3) ∧
      ∃ G : Spectrum, Represents (-7) g G ∧ dist G F < 1/100 :=
  (density_all (3/4) (by norm_num) (by norm_num) (-7) (by norm_num) (1/32) (by norm_num)
    F hF (1/100) (by norm_num)).2 3 (by norm_num) f₀ (by simp [Parity]) h

section
open Gsqg Gsqg.Plane.Torus

/- A nonprimitive direction must also preserve the missing lattice points. -/
example (f : Field) (hf : SmoothPeriodic f) (c : Point) :
    ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧ (∀ x ∈ tsupport b, InBall c (1/100) x) ∧
      (∀ n : ℤ, Gsqg.fourier (f+b) (n,-2*n) = Gsqg.fourier f (n,-2*n)) ∧
      Gsqg.fourier b 0 = 0 ∧
      SmallBoth (7/5) (2/5) (1/1000) b ∧ Gsqg.lifetime (1/2) (f+b) < Gsqg.lifetime (1/2) f ∧
      ∃ T : ℝ, 0 < T ∧ T < 1/1000 ∧ Gsqg.lifetime (1/2) (f+b) = ENNReal.ofReal T ∧
        ∃ θ u, Gsqg.Maximal (1/2) (f+b) θ u ∧
          (∃ M : ℝ, ∀ t ∈ Ico 0 T, ∀ x, ¬ InBall c (1/100) x → Gsqg.gradSize (θ t) x ≤ M) ∧
          (∫⁻ t in Ico 0 T, localGradient c (1/100) (θ t)) = ⊤ ∧
          (cell ∩ singularSet T θ).Nonempty ∧
          ∀ x ∈ singularSet T θ, InBall c (1/100) x := by
  let F : Finset Mode := {(2,-4), (1,0), (0,0)}
  obtain ⟨b,hne,hb,_,hs,hgap,hline,hsmall,hl,T,hT,ht,he,θ,u,hm,_,_,hout,hdiv,_,_,h₁,h₂⟩ :=
    Gsqg.Plane.Torus.placed (1/2) (by norm_num) (by norm_num) f hf c (by simp)
      (7/5) (2/5) (by norm_num) (by norm_num) (by norm_num)
      (1/1000) (1/1000) (1/100) (by norm_num) (by norm_num) (by norm_num) F
  refine ⟨b,hne,hb,hs,?_,hgap.gap (0,0) (by simp [F]),hsmall,hl,T,hT,ht,he,θ,u,hm,hout,hdiv,h₁,h₂⟩
  intro n
  exact hline (n,-2*n) ⟨(2,-4),by simp [F],n/2,by ext <;> simp; ring⟩

end


/- A specified time, a freely chosen center and a closed gap in one datum. -/
example (a : E) :
    ∃ b : Data, b ≠ 0 ∧ Spatial.Translation.EvenAt a b ∧ Gap 1000 b ∧
      (∀ m, Moments m b) ∧ JointSmall (7/5) (1/4) (1/100) b ∧
      lifetime (1/2) b = ENNReal.ofReal 3 ∧
      Local.Localized (1/2) a (Metric.ball a (1/13)) b := by
  obtain ⟨b,⟨hne,he,hs,hd,hl⟩,hg,hm⟩ :=
    (prescribed_placed_even (1/2) (by norm_num) (by norm_num) 3 (by norm_num) a
      _ Metric.isOpen_ball (Metric.mem_ball_self (show (0 : ℝ) < 1/13 by norm_num))
      (7/5) (1/4) (by norm_num) (by norm_num) (by norm_num) (1/100)
      (by norm_num)).2.2 1000 (by norm_num)
  exact ⟨b,hne,he rfl,hg,hm,hs,hd.2.1,hl⟩

section
open Gsqg Gsqg.Plane.Torus

example (c : Point) (F : Finset Mode) :
    ∃ b : Field, b ≠ 0 ∧ SmoothPeriodic b ∧ (∀ x ∈ tsupport b, InBall c (1/11) x) ∧
      LineGap F b ∧ SmallBoth (-3) (1/3) (1/100) b ∧
      Gsqg.lifetime (1/2) b = ENNReal.ofReal 3 ∧ Located (1/2) (3+1) c (1/11) b := by
  obtain ⟨b,hne,hb,_,hxs,hg,hs,ht,hl⟩ :=
    Gsqg.Plane.Torus.prescribed_placed (1/2) (by norm_num) (by norm_num) c (-3) (1/3)
      (by norm_num) (by norm_num) (by norm_num) (1/100) (1/11) 3
      (by norm_num) (by norm_num) (by norm_num) F
  exact ⟨b,hne,hb,hxs,hg,hs,ht,hl⟩

end
