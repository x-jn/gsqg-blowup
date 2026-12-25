module

public import Gsqg.WeightedProjection
public import Gsqg.FrozenParam

@[expose] public section

/-!
# Joint smoothness of the three projections of Lemma 2.8(i)

At the zero-shear face use an analytic continuation of the normalized
pair and squared growth from the admissible side. The operators themselves
are complex linear, but all parameter derivatives are real derivatives.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped InnerProductSpace Topology ContDiff

namespace Gsqg.WeightedProjection

open Weighted WeightedBlock ModeScale

/-- Rank one is real bilinear since the inner product conjugates
the first argument. The target retains the complex operator norm. -/
def rankReal (F : Front) :
    Pair F →L[ℝ] Pair F →L[ℝ] (Pair F →L[ℂ] Pair F) := by
  let B := LinearMap.mk₂ ℝ (fun x y : Pair F => rankOne ℂ x y)
    (fun x y z => by rw [map_add]; rfl)
    (fun c x y => by
      apply ContinuousLinearMap.ext
      intro z
      change ⟪y,z⟫_ℂ • c • x = c • ⟪y,z⟫_ℂ • x
      exact smul_comm ..)
    (fun x y z => by rw [map_add])
    (fun c x y => by
      apply ContinuousLinearMap.ext
      intro z
      change ⟪c • y,z⟫_ℂ • x = c • ⟪y,z⟫_ℂ • x
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c y, inner_smul_left,
        RCLike.conj_ofReal, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)])
  exact LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := Pair F) (F := Pair F) (G := Pair F →L[ℂ] Pair F) B 1
    (fun x y => by change ‖rankOne ℂ x y‖ ≤ _; rw [norm_rankOne,one_mul])

theorem rankReal_apply (F : Front) (x y : Pair F) :
    rankReal F x y = rankOne ℂ x y := rfl

variable {F : Front} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem analytic_proj {p : X → H F × H F} {t : X → ℝ} {a : X}
    (hp : AnalyticAt ℝ p a) (ht : AnalyticAt ℝ t a) (hn : t a ≠ 0) :
    AnalyticAt ℝ (fun z => proj F (p z) (t z)) a := by
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)).symm.toContinuousLinearMap
  have hx : AnalyticAt ℝ (fun z => (p z).1) a := analyticAt_fst.comp hp
  have hy : AnalyticAt ℝ (fun z => (p z).2) a := analyticAt_snd.comp hp
  have hu : AnalyticAt ℝ (fun z => (t z : ℂ)) a := (Complex.ofRealCLM.analyticAt _).comp ht
  have hi : AnalyticAt ℝ (fun _ : X => Complex.I) a := analyticAt_const
  have he : AnalyticAt ℝ (fun z => eigenmode F (p z) (t z) Complex.I) a :=
    (W.analyticAt _).comp (hx.prod ((hi.mul hu).smul hy))
  have hb : AnalyticAt ℝ (fun z => probe F (p z) (t z)) a :=
    (W.analyticAt _).comp ((hu.smul hy).prod (hi.smul hx))
  have hm : AnalyticAt ℝ (fun z => 2 * (t z : ℂ)) a := analyticAt_const.mul hu
  simp only [proj, ← rankReal_apply]
  exact (hm.inv (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hn))).smul
    (((rankReal F).analyticAt_bilinear _).comp₂ he hb)


section Physical

variable {α : ℝ} (F : Front) (ha : 0 < α) (h1 : α < 1)

/-- Total functions on the ambient parameter plane. The extension outside
the physical half-plane is irrelevant for all within-set derivatives. -/
def parameters (a : ℝ × ℝ) : Regime :=
  ⟨α, if 0 < a.1 then a.1 else 1, max 0 a.2, ha, h1,
    by split <;> first | assumption | exact zero_lt_one, le_max_left ..⟩

theorem parameters_eq (r : Regime) :
    parameters r.hα r.h1 (r.κ,r.B) = r := by
  simp only [parameters, ite_eq_left r.hk, max_eq_right r.hB]

def datum (a : ℝ × ℝ) := physical (parameters ha h1 a)

def band : Set (ℝ × ℝ) :=
  {a | 0 < a.1 ∧ 0 ≤ a.2 ∧ m F (datum ha h1 a) < 0}

def height (a : ℝ × ℝ) := √(Dispersion.square F (datum ha h1 a))

def pairAt (a : ℝ × ℝ) := Dispersion.modes F (datum ha h1 a)

theorem family_eq (s : ℝ) {a : ℝ × ℝ} (hx : a ∈ band F ha h1) :
    FrozenParam.family F ha h1 s a =
      difference F (U F (datum ha h1 a)) (kernel F (datum ha h1 a).G s) := by
  have he := FrozenParam.family_physical F (parameters ha h1 a) s
  have h₁ : (parameters ha h1 a).κ = a.1 := ite_eq_left hx.1
  have h₂ : (parameters ha h1 a).B = a.2 := max_eq_right hx.2.1
  rw [h₁,h₂] at he
  exact he

/-- Analytic extensions of τ and the phase-fixed pair at every unstable
point, including B = 0. Only the values on the physical band are matched. -/
theorem local_modes (hε : error α F.ε ≤ d₀ α) {a : ℝ × ℝ} (hx : a ∈ band F ha h1) :
    ∃ (t : ℝ × ℝ → ℝ) (p : ℝ × ℝ → H F × H F),
      AnalyticAt ℝ t a ∧ AnalyticAt ℝ p a ∧ 0 < t a ∧
      t =ᶠ[𝓝[band F ha h1] a] height F ha h1 ∧
      p =ᶠ[𝓝[band F ha h1] a] pairAt F ha h1 := by
  obtain ⟨c,C,_,_,h⟩ := uniform_bounds ha h1
  let k := FrozenParam.family F ha h1 (-1)
  let d := FrozenParam.family F ha h1 1
  let q := fun z => Dispersion.square F (datum ha h1 z)
  have hk : AnalyticAt ℝ k a := FrozenParam.family_analytic F ha h1 (-1) hx.1
  have hd : AnalyticAt ℝ d a := FrozenParam.family_analytic F ha h1 1 hx.1
  have hroot {z : ℝ × ℝ} (hz : z ∈ band F ha h1) :
      Dispersion.Root (k z) (d z) (profile F) (q z) ∧ 0 < q z := by
    obtain ⟨hr,hq,_⟩ := Dispersion.front_root (h F hε (parameters ha h1 z) rfl) hz.2.2
    unfold k d
    rw [family_eq F ha h1 (-1) hz, family_eq F ha h1 1 hz]
    exact ⟨hr,hq⟩
  have he : ∀ᶠ z in 𝓝[band F ha h1] a, Dispersion.Root (k z) (d z) (profile F) (q z) :=
    eventually_mem_nhdsWithin.mono fun _ hz => (hroot hz).1
  obtain ⟨f,hf,hfa,hf',hp,_⟩ :=
    (hroot hx).1.extension_pair hk hd nhdsWithin_le_nhds he
  have hpos : 0 < f a := hfa.symm ▸ (hroot hx).2
  refine ⟨fun z => √(f z), _, Dispersion.analytic_sqrt hf hpos, hp, Real.sqrt_pos.mpr hpos, ?_, ?_⟩
  · filter_upwards [hf'] with z hz using congrArg Real.sqrt hz
  · filter_upwards [hf',eventually_mem_nhdsWithin] with z hz hmem
    unfold k d
    rw [hz, family_eq F ha h1 (-1) hmem, family_eq F ha h1 1 hmem]
    rfl


def positive (a : ℝ × ℝ) := proj F (pairAt F ha h1 a) (height F ha h1 a)
def negative (a : ℝ × ℝ) := proj F (pairAt F ha h1 a) (-height F ha h1 a)
def central (a : ℝ × ℝ) := projZero F (pairAt F ha h1 a) (height F ha h1 a)

/-- There is a single analytic continuation of all three projections
at each point of the band. -/
theorem projections_analytic (hε : error α F.ε ≤ d₀ α) :
    AnalyticOn ℝ (positive F ha h1) (band F ha h1) ∧
    AnalyticOn ℝ (negative F ha h1) (band F ha h1) ∧
    AnalyticOn ℝ (central F ha h1) (band F ha h1) := by
  have both (a) (hx : a ∈ band F ha h1) :
      AnalyticWithinAt ℝ (positive F ha h1) (band F ha h1) a ∧
      AnalyticWithinAt ℝ (negative F ha h1) (band F ha h1) a := by
    obtain ⟨t,p,ht,hp,hn,het,hep⟩ := local_modes F ha h1 hε hx
    have he₁ : positive F ha h1 =ᶠ[𝓝[band F ha h1] a]
        fun z => proj F (p z) (t z) := by
      filter_upwards [het,hep] with z hz hw
      rw [positive,hw,hz]
    have he₂ : negative F ha h1 =ᶠ[𝓝[band F ha h1] a]
        fun z => proj F (p z) (-t z) := by
      filter_upwards [het,hep] with z hz hw
      rw [negative,hw,hz]
    exact ⟨(analytic_proj hp ht hn.ne').analyticWithinAt.congr_of_eventuallyEq he₁
      (mem_of_mem_nhdsWithin hx he₁),
      (analytic_proj hp ht.neg (neg_ne_zero.mpr hn.ne')).analyticWithinAt.congr_of_eventuallyEq
        he₂ (mem_of_mem_nhdsWithin hx he₂)⟩
  have hp : AnalyticOn ℝ (positive F ha h1) (band F ha h1) := fun a ha => (both a ha).1
  have hn : AnalyticOn ℝ (negative F ha h1) (band F ha h1) := fun a ha => (both a ha).2
  exact ⟨hp,hn,(analyticOn_const.sub hp).sub hn⟩

/-- Lemma 2.8(i), joint smoothness in the operator norm. -/
theorem projections_smooth (hε : error α F.ε ≤ d₀ α) :
    ContDiffOn ℝ ∞ (positive F ha h1) (band F ha h1) ∧
    ContDiffOn ℝ ∞ (negative F ha h1) (band F ha h1) ∧
    ContDiffOn ℝ ∞ (central F ha h1) (band F ha h1) := by
  obtain ⟨hp,hn,hz⟩ := projections_analytic F ha h1 hε
  exact ⟨hp.contDiffOn_of_completeSpace,hn.contDiffOn_of_completeSpace,
    hz.contDiffOn_of_completeSpace⟩

/-- Identify the parameter-plane functions with the original formulas
at each physical unstable frequency. -/
theorem physical_projections (r : Regime) (hm : m F (physical r) < 0) :
    let a := (r.κ,r.B)
    let p := Dispersion.modes F (physical r)
    let τ := √(Dispersion.square F (physical r))
    a ∈ band F r.hα r.h1 ∧
      positive F r.hα r.h1 a = proj F p τ ∧
      negative F r.hα r.h1 a = proj F p (-τ) ∧
      central F r.hα r.h1 a = projZero F p τ := by
  intro a p τ
  have he : datum r.hα r.h1 a = physical r := congrArg physical (parameters_eq r)
  change (0 < a.1 ∧ 0 ≤ a.2 ∧ m F (datum r.hα r.h1 a) < 0) ∧ _
  unfold positive negative central pairAt height
  rw [he]
  exact ⟨⟨r.hk,r.hB,hm⟩,rfl,rfl,rfl⟩

end Physical

end Gsqg.WeightedProjection
