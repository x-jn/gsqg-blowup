module

public import Gsqg.WaveSymmetry
public import Gsqg.WaveAssembly

@[expose] public section

/-!
# A common phase for the nonlinear and transported waves (nl:Se, ev:wave)

The complementary forward estimate in the frozen block excludes any
second growing eigenvector. This allows us to keep the canonical phase
of the real pair when forming the formal series.
-/

noncomputable section
open scoped Gsqg.GraphFront ComplexConjugate InnerProductSpace
namespace Gsqg.WaveOrientation

open Weighted (Front both Pair H)
open WeightedBlock (RealPair)
open WeightedConjugacy (block)
open WeightedGroup (Growth S)
open WeightedProjection (proj coeff)
open WaveCone (Frozen)
open ModeScale (eigenmode)
open WaveResolvent (shift Space)
open GraphEnergy (iota)
open Dispersion (input)

variable {F : Front} {α f τ K G : ℝ} {ha : 0 < α} {h1 : α < 1}
  {z : H F × H F} {P : WeightedBlock.Data}

/-- The bound on the forward group on the complement precludes an
additional growing mode even without a spectral simplicity hypothesis. -/
theorem range (hp : RealPair F P τ z) (ht : 0 < τ) (hg : Growth F P z τ G)
    {v : Pair F} (hv : block F P v = ((P.κ*τ : ℝ) : ℂ) • v) :
    v = proj F z τ v := by
  let x := v - proj F z τ v
  have hx : block F P x = ((P.κ*τ : ℝ) : ℂ) • x := by
    unfold x
    rw [map_sub,hv,WeightedGroup.proj_eigen F P hp,smul_sub]
  let R := (G + ‖proj F z (-τ)‖) * ‖v‖
  have h (t : ℝ) (ht' : 0 ≤ t) : Real.exp (P.κ*τ*t) * ‖x‖ ≤ R := by
    have hb : ‖S F P t x‖ ≤ R := by
      have he : S F P t x = (S F P t ∘L (1 - proj F z τ)) v := rfl
      rw [he]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hg.forward t).trans ?_) (norm_nonneg v))
      have he' : Real.exp (-(P.κ*τ*t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_pos P.hk ht).le ht'))
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) he')
    rw [WeightedGroup.mode_evolve F P hx,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    exact hb
  by_contra hne
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let a := P.κ*τ
  have ha : 0 < a := mul_pos P.hk ht
  let t := max 0 (R / ‖x‖ / a)
  have hlo : R ≤ a*t*‖x‖ := by
    rw [← div_le_iff₀ hx',mul_comm a,← div_le_iff₀ ha]
    exact le_max_right ..
  have hhi := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*t)) hx'.le).trans
    (h t (le_max_left ..))
  rw [add_mul,one_mul] at hhi
  exact (lt_add_of_pos_right _ hx').not_ge (hhi.trans hlo)

theorem mode_nonzero (hp : RealPair F P τ z) :
    eigenmode F z τ Complex.I ≠ 0 := by
  intro h
  have hx : z.1 = 0 := congrArg (fun w : Pair F => w.fst) h
  have hnorm := hp.1.2.2.1
  rw [hx,inner_zero_left] at hnorm
  exact zero_ne_one hnorm

/-- A frozen real pair at a positive rate has exactly the rate and
sign of the analytic branch. In particular choosing the seed at the
end of a variable-coefficient path cannot replace τ by another root. -/
theorem same_branch {u d c D : ℝ} {p : H F × H F}
    (h : WeightedBlock.Unstable F P d c D u)
    (hp : RealPair F P u p) (ht : 0 < τ) (hz : RealPair F P τ z) :
    τ = u ∧ z = p := by
  have hx : ((P.κ*τ : ℝ) : ℂ) ∈ spectrum ℂ (WeightedBlock.Ablock F P) := by
    rw [← WeightedConjugacy.spectrum_block]
    by_contra hn
    have hi := WeightedResolvent.undo hn (eigenmode F z τ Complex.I)
    rw [WeightedGroup.mode_eigen F P hz,sub_self,map_zero] at hi
    exact mode_nonzero hz hi.symm
  have he : τ = u := by
    rcases (h.real _).mp hx with h'|h'
    · exact mul_left_cancel₀ P.hk.ne' h'
    exact False.elim ((mul_pos P.hk ht).not_ge
      (h'.le.trans (neg_nonpos.mpr (mul_pos P.hk h.positive).le)))
  subst τ
  exact ⟨rfl,h.mode.unique hz hp⟩

variable (g : Frozen F ha h1 f τ K G z) (hf : 0 < f)

include g hf in
/-- H1 is obtained with the preassigned real phase. The sole growth
input is the complementary estimate for the same pair. -/
theorem from_image (hε : F.ε ≤ 1/10) {a : ℝ} {e : Space F 0}
    (hn : ‖e‖ = 1) (ha' : 0 < a)
    (hi : iota F 0 e = a⁻¹ • eigenmode F z τ Complex.I) :
    WaveSpectrum.Leading F ha h1 f τ e ∧ WavePhase.Symmetric F e := by
  have hk : (input ha h1 (le_refl 0) f).κ = f := ite_eq_left hf
  have hv := WeightedGroup.mode_eigen F (input ha h1 le_rfl f) g.eigen
  rw [hk] at hv
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] at hi
  have he : shift F ha h1 0 f (f*τ) e = 0 := by
    apply GraphEnergy.iota_injective F 0
    rw [WaveResolvent.shift_apply,map_sub,map_smul,map_zero,
      GraphEnergy.iota_generator F 0 ⟨α,f,0,ha,h1,hf,le_rfl⟩,
      ← WaveContinuous.physical_input ha h1 hf,hi,map_smul,hv,smul_comm,sub_self]
  refine ⟨WavePhase.from_continuous F ha h1 hε hf hn he ?_,?_⟩
  · intro u hu
    have hu' := WavePhase.to_block F ha h1 hf hu
    rw [← WaveContinuous.physical_input ha h1 hf] at hu'
    have hb := range g.eigen g.pos g.group (v := iota F 0 u) (by rw [hk]; exact hu')
    refine ⟨coeff F z τ (iota F 0 u) * (a:ℂ),GraphEnergy.iota_injective F 0 ?_⟩
    rw [map_smul,hi,smul_smul,Complex.ofReal_inv, mul_inv_cancel_right₀
      (Complex.ofReal_ne_zero.mpr ha'.ne'),← WeightedProjection.proj_apply]
    exact hb
  apply (GraphSymmetry.graph_iff F 0 e).mp
  apply (GraphSymmetry.fixed_iff F _).mp
  rw [hi,GraphSymmetry.reflect_smul,Complex.conj_ofReal,
    GraphSymmetry.mode_fixed (r := Dispersion.regime ha h1 (le_refl 0) f) g.eigen τ]

open scoped Topology
open Set Filter

/-- Near the upper band edge, all frozen data at a given positive
frequency give identical real pairs and the uniform signed resolvent
bounds from Lemma 3.17. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let edge := CriticalWindow.critical ha h1 h 0
      ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ᶠ f in 𝓝[<] edge,
        f ∈ Ioo 0 edge ∧ ∀ τ K G z, Frozen F ha h1 f τ K G z →
          τ = WaveSpectrum.rate F ha h1 f ∧ z = Dispersion.modes F (input ha h1 le_rfl f) ∧
          τ ∈ Ioc (0:ℝ) 1 ∧ WaveResolvent.Bounds F ha h1 f τ C M := by
  obtain ⟨ε,hε,hP⟩ := WaveSpectrum.physical ha h1
  obtain ⟨δ,c,D,k,L,hδ,_,_,_,_,hI⟩ := WeightedResolvent.uniform_input ha h1
  refine ⟨min ε δ,by positivity,?_⟩
  intro F hF h edge
  obtain ⟨C,M,hU⟩ := hP F (le_min_iff.mp hF).1 h
  refine ⟨C,M,?_⟩
  have hp : 0 < edge := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  filter_upwards [hU] with f hf
  have hf' : f ∈ Ioo 0 edge := ⟨(show 0 < 3/4*edge by positivity).trans_le hf.1.1,hf.1.2⟩
  obtain ⟨_,_,hu,hp',_⟩ := hI F (le_min_iff.mp hF).2 h 0 le_rfl f hf'
  refine ⟨hf',?_⟩
  intro τ K G z g
  obtain ⟨he,hz⟩ := same_branch hu hp' g.pos g.eigen
  subst τ
  exact ⟨rfl,hz,hf.2.1,hf.2.2.2⟩

section Phase

variable {m : ℕ}

/-- The convention in Lemma 2.5(iii), expressed on a continuous graph. -/
def Directed (v : Space F m) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ⟪Weighted.profile F,(iota F m v).fst⟫_ℂ = (a:ℂ)

include g in
theorem directed_image {a : ℝ} {v : Space F m} (ha : 0 < a)
    (hi : iota F m v = a⁻¹ • eigenmode F z τ Complex.I) : Directed v := by
  obtain ⟨b,hb,hp⟩ := g.eigen.1.2.2.2
  refine ⟨a⁻¹*b,by positivity,?_⟩
  rw [hi,RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]
  change ⟪Weighted.profile F,((a⁻¹:ℝ):ℂ) • z.1⟫_ℂ = _
  rw [inner_smul_right,hp,Complex.ofReal_mul]

theorem unique {u v : Space F 0}
    (h : WaveSpectrum.Leading F ha h1 f τ u)
    (h' : WaveSpectrum.Leading F ha h1 f τ v)
    (hu : Directed u) (hv : Directed v) : v = u := by
  obtain ⟨c,rfl⟩ := h.unique v h'.equation
  have hn := h'.norm
  rw [norm_smul,h.norm,mul_one] at hn
  obtain ⟨a,ha,he⟩ := hu
  obtain ⟨b,hb,hv⟩ := hv
  rw [map_smul] at hv
  change ⟪Weighted.profile F,c • (iota F 0 u).fst⟫_ℂ = _ at hv
  rw [inner_smul_right,he] at hv
  have hab := congrArg norm hv
  rw [norm_mul,hn,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le] at hab
  subst b
  have hc := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') (hv.trans (one_mul _).symm)
  rw [hc,one_smul]

end Phase

section Canonical

open WaveAssembly (Wave seed normal seed_image seed_lower seed_norm)
open VerticalJet (coord)
open WaveCoefficients (Formal Coeff)
open GraphNegative (jet)

theorem normal_pos : 0 < normal g :=
  (norm_pos_iff.mpr (mode_nonzero g.eigen)).trans_le (WaveAssembly.normal_lower g)

theorem seed_coord (m : ℕ) :
    coord (both F) m 0 (seed g m) = coord (both F) 0 0 (seed g 0) := by
  rw [← GraphFront.lower_zero F (Nat.zero_le m),seed_lower]

theorem directed (m : ℕ) : Directed (seed g m) :=
  directed_image g (normal_pos g) (seed_image g m)

include hf in
theorem leading (hε : F.ε ≤ 1/10) :
    WaveSpectrum.Leading F ha h1 f τ (seed g 0) ∧ WavePhase.Symmetric F (seed g 0) :=
  from_image g hf hε (seed_norm g (normal_pos g)) (normal_pos g) (seed_image g 0)

include hf in
theorem unique_seed (hε : F.ε ≤ 1/10) {u : Space F 0}
    (hu : WaveSpectrum.Leading F ha h1 f τ u) (hs : Directed u) : u = seed g 0 :=
  unique (leading g hf hε).1 hu (directed g 0) hs

theorem seed_eq {m : ℕ} {v : Space F m}
    (hv : coord (both F) m 0 v = coord (both F) 0 0 (seed g 0)) :
    v = seed g m :=
  VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    (hv.trans (seed_coord g m).symm)

variable {C : ℝ} {M : ℕ → ℝ} (b : WaveResolvent.Bounds F ha h1 f τ C M)
  (hε : F.ε ≤ 1/10)

include b in
/-- No choice of representative or of phase remains in the datum of
the nonlinear formal problem at positive jet order. -/
theorem formal {m : ℕ} (hm : 1 ≤ m) :
    ∃! Z, Formal f (WaveSpectrum.family F ha h1 m f τ)
      (WaveKernel.forms F hε ha h1 f hf.le m hm)
      (WaveCoefficients.seed (seed g m) (jet (both F) m (seed g m))) Z := by
  obtain ⟨he,hs⟩ := leading g hf hε
  obtain ⟨u,hu,_,_,hw⟩ := WaveKernel.physical F hε ha h1 f hf.le hm b hf he hs
  rw [seed_eq g hu] at hw
  exact hw

variable {δ L s T Q d ρ : ℝ} {c : GraphContinuity.Coeff δ L s 0} {Y X : ℝ → Pair F}
  {m : ℕ} {hm : 1 ≤ m} {Z : Coeff (Space F m)}
  (hw : Wave g c T Q d ρ Y X)
  (hz : Formal f (WaveSpectrum.family F ha h1 m f τ)
    (WaveKernel.forms F hε ha h1 f hf.le m hm)
    (WaveCoefficients.seed (seed g m) (jet (both F) m (seed g m))) Z)

include hz in
theorem first_image :
    iota F m (Z 1 1) = -((normal g)⁻¹ • eigenmode F z τ Complex.I) := by
  rw [hz.first]
  simp only [WaveCoefficients.seed,ite_true,map_neg,seed_image]

include hz in
/-- Physical first row, with the identical sign and the normalization at
the terminal time. -/
theorem first_row (x y : ℝ) :
    WaveSymmetry.row F m Z 1 x y = (WavePhase.first F (seed g m) x y : ℂ) := by
  unfold WaveSymmetry.row
  rw [hz.first,tsum_eq_sum (s := ({1,-1} : Finset ℤ))]
  · rw [Finset.sum_insert (by simp),Finset.sum_singleton]
    simpa only [Multilinear.phase,Int.cast_one,Int.cast_neg,neg_mul,one_mul,
      Complex.ofReal_neg,mul_neg] using! WavePhase.row_one F m (seed g m) x y
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simp [WaveCoefficients.seed,hk.1,hk.2,WaveKernel.value,VerticalJet.rep_zero]

include hz hw in
/-- Exactly the same growing amplitude at the terminal time, after
projection, including the minus sign in (nl:Se). -/
theorem projected : proj F z τ (X 0) = ρ • iota F m (Z 1 1) := by
  rw [WeightedProjection.proj_apply,hw.prescribed.2,first_image g hf hε hz,
    smul_neg,smul_smul,← neg_smul,div_eq_mul_inv,neg_mul]
  exact IsScalarTower.algebraMap_smul ℂ (-(ρ * (normal g)⁻¹) : ℝ) (eigenmode F z τ Complex.I)

include hz hw in
/-- Identify the late-time comparison in (ev:wave) with the actual
first harmonic of the nonlinear series, in every vertical order. -/
theorem late (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    ‖X t - (ρ * Real.exp (f * τ * t)) • iota F m (Z 1 1)‖ ≤
      Q^(-(1/4) : ℝ) * (ρ * Real.exp (f * τ * t)) := by
  rw [first_image g hf hε hz,← seed_image g 1]
  exact hw.late t ht

end Canonical

end Gsqg.WaveOrientation
