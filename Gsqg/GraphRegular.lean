module

public import Gsqg.GraphEndpoint
public import Gsqg.GraphMeasurable
public import Gsqg.UniformSelection
public import Gsqg.WeightedProjectionSmooth

@[expose] public section

/-!
# Continuity of the physical terminal data in Lemma 4.8

The terminal vector is chosen by the actual three-way test of Definition
4.3. For the early branch we fix its phase by nonnegativity and use the
spectral gap on the orthogonal complement of a normalized ground state.
For the final branch we use the local analytic extension of the normalized
mode pair. The graph bound one order higher than requested is supplied by
Lemma 4.7(ii), uniformly in the terminal frequency and shear.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open Gsqg.Weighted (Front Pair H Nonnegative)
open Gsqg.WeightedBlock (Regime physical D m)
open Gsqg.ModeGroundDerivative (Ground)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.GraphContinuity Gsqg.GraphEndpoint
open Gsqg.Exceptional (Parameters Branch)

namespace Gsqg.GraphRegular

section GroundGap

open Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {g u w : ℝ} {v z : E} {L T : E →L[ℂ] E}

/-- The upper mode has negative eigenvalue. The entire perpendicular
part is therefore bounded by the difference of the operators divided
by the spectral gap at the limit. -/
theorem gap_estimate (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (hw : w ≤ 0)
    (he : L v = (u : ℂ) • v) (he' : T z = (w : ℂ) • z)
    (hg : Gap L (innerSL ℂ v) g) :
    g * ‖cut v z‖ ≤ ‖L - T‖ := by
  let y := cut v z
  have hy := cut_perp hv z
  have hperp : ⟪y,v⟫_ℂ = 0 := inner_eq_zero_symm.mp hy
  have h₁ : ⟪y,L y⟫_ℂ = ⟪y,L z⟫_ℂ := by
    conv_lhs => arg 3; rw [show y = z - ⟪v,z⟫_ℂ • v from rfl]
    rw [map_sub, map_smul, he, inner_sub_right, inner_smul_right, inner_smul_right, hperp]
    simp
  have h₂ : ⟪y,z⟫_ℂ = ⟪y,y⟫_ℂ := (inner_cut hy z).symm
  have h₃ : (⟪y,T z⟫_ℂ).re ≤ 0 := by
    rw [he', inner_smul_right, h₂, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hw (by
      rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
      positivity)
  have h₄ : g * ‖y‖^2 ≤ ‖y‖ * ‖L-T‖ := by
    have hb := hg y hy
    rw [Coercivity.form, h₁] at hb
    have hj := (re_inner_le_norm (𝕜 := ℂ) y ((L-T) z)).trans
      (mul_le_mul_of_nonneg_left ((L-T).le_opNorm z) (norm_nonneg _))
    rw [hz, mul_one, show (L-T) z = L z - T z from rfl, inner_sub_right,
      RCLike.re_eq_complex_re, Complex.sub_re] at hj
    linarith
  by_cases h : y = 0
  · change g * ‖y‖ ≤ _
    rw [h,norm_zero,mul_zero]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
    rw [← mul_assoc, mul_comm ‖y‖, mul_assoc]
    exact (sq ‖y‖ ▸ h₄ : g * (‖y‖ * ‖y‖) ≤ ‖y‖ * ‖L-T‖)

/-- Positivity removes the scalar phase from the projection estimate. -/
theorem phase_bound (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (ho : ⟪v,z⟫_ℂ = (‖⟪v,z⟫_ℂ‖ : ℂ)) :
    ‖z-v‖ ≤ 2 * ‖cut v z‖ := by
  let c := ⟪v,z⟫_ℂ
  have he : c = (‖c‖ : ℂ) := ho
  have h : ‖c • v - v‖ ≤ ‖z - c • v‖ := by
    have hh := abs_norm_sub_norm_le z (c • v)
    rw [hz, norm_smul, hv, mul_one, abs_sub_comm] at hh
    rw [show c • v - v = (c-1) • v by rw [sub_smul,one_smul],norm_smul,hv,mul_one]
    conv_lhs => rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hh
  exact (norm_sub_le_norm_sub_add_norm_sub z (c • v) v).trans
    ((add_le_add le_rfl h).trans_eq (two_mul _).symm)

end GroundGap

section Ground

variable {F : Front} {v z : H F} {r p : Regime}

theorem overlap (hv : Nonnegative F v) (hz : Nonnegative F z) :
    ⟪v,z⟫_ℂ = (‖⟪v,z⟫_ℂ‖ : ℂ) := by
  let f t := (v t).re * (z t).re
  have he : ⟪v,z⟫_ℂ = ((∫ t, f t ∂Weighted.μ F : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hv,hz] with t ht hu
    rw [RCLike.inner_apply]
    apply Complex.ext <;> simp [f,ht.2,hu.2,mul_comm]
  have hn : 0 ≤ ∫ t, f t ∂Weighted.μ F := by
    apply integral_nonneg_of_ae
    filter_upwards [hv,hz] with t ht hu
    exact mul_nonneg ht.1 hu.1
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

theorem ground_bound (h : CriticalBand.Thin r.α F)
    (hr : m F (physical r) < 0) (hp : m F (physical p) < 0)
    (hv : Ground F r v) (hz : Ground F p z) :
    ‖z-v‖ ≤ 2 * (‖D F (physical r) - D F (physical p)‖ /
      (3 * WeightedBlock.d₀ r.α * (1+r.B))) := by
  obtain ⟨_,_,_,_,hb⟩ := WeightedBlock.uniform_bounds r.hα r.h1
  have hb' := hb F (h.small r.hα r.h1) r rfl
  have hg : 0 < 3 * WeightedBlock.d₀ r.α * (1+r.B) :=
    mul_pos (mul_pos (by norm_num) (WeightedBlock.d₀_pos r.hα r.h1))
      (add_pos_of_pos_of_nonneg one_pos r.hB)
  have hi := FrozenGround.ground_gap F r hb' (hr.trans hg) v hv.unit hv.eigen
  have hu := gap_estimate hv.unit hz.unit hp.le hv.eigen hz.eigen hi
  refine (phase_bound hv.unit hz.unit (overlap hv.nonnegative hz.nonnegative)).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hg).mpr ?_) (by norm_num))
  exact (mul_comm _ _).le.trans hu

end Ground

section Convergence

open WeightedProjection (pairAt height band)

variable {F : Front} {r : Regime} {rn : ℕ → Regime}

private theorem op_eq {α : ℝ} (ha : 0 < α) (h1 : α < 1) (r : Regime) (hr : r.α = α) :
    D F (physical r) = FrozenParam.family F ha h1 1 (r.κ,r.B) := by
  subst α
  exact (FrozenParam.family_physical F r 1).symm

theorem ground_tendsto {v : H F} {vn : ℕ → H F}
    (h : CriticalBand.Thin r.α F) (hα : ∀ n, (rn n).α = r.α)
    (hk : Tendsto (fun n => (rn n).κ) atTop (𝓝 r.κ))
    (hb : Tendsto (fun n => (rn n).B) atTop (𝓝 r.B))
    (hm : m F (physical r) < 0) (hv : Ground F r v)
    (hn : ∀ᶠ n in atTop, m F (physical (rn n)) < 0 ∧ Ground F (rn n) (vn n)) :
    Tendsto vn atTop (𝓝 v) := by
  have ho : Tendsto (fun n => D F (physical (rn n))) atTop (𝓝 (D F (physical r))) := by
    rw [op_eq r.hα r.h1 r rfl]
    exact ((FrozenParam.family_analytic F r.hα r.h1 1
      (p := (r.κ,r.B)) r.hk).continuousAt.tendsto.comp (hk.prodMk_nhds hb)).congr'
        (Eventually.of_forall fun n => (op_eq r.hα r.h1 (rn n) (hα n)).symm)
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp ho
  have ht := (hnorm.div_const (3 * WeightedBlock.d₀ r.α * (1+r.B))).const_mul 2
  rw [zero_div, mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [hn] with n hi
  rw [norm_sub_rev (D F (physical (rn n)))]
  exact ground_bound h hm hi.1 hv hi.2

private theorem in_band {α : ℝ} (ha : 0 < α) (h1 : α < 1) (r : Regime) (hr : r.α = α)
    (hm : m F (physical r) < 0) : (r.κ,r.B) ∈ band F ha h1 := by
  subst α
  refine ⟨r.hk,r.hB,?_⟩
  simpa only [WeightedProjection.datum,WeightedProjection.parameters_eq] using hm

private theorem decay_eq {α : ℝ} (ha : 0 < α) (h1 : α < 1) (r : Regime) (hr : r.α = α)
    {l : ℝ} (hl : r.κ < l) :
    decay F r l = ModeScale.eigenmode F (pairAt F ha h1 (r.κ,r.B))
      (-height F ha h1 (r.κ,r.B)) Complex.I := by
  subst α
  simp only [decay, Band.rate, ite_eq_left (show r.κ ∈ Ioo 0 l from ⟨r.hk,hl⟩),
    Dispersion.physicalSquare, HyperplaneGrowth.input_eq, pairAt, height,
    WeightedProjection.datum, WeightedProjection.parameters_eq]

/-- The local extension controls even two simultaneous parameter changes,
with no regularity claim across the critical branch. -/
theorem decay_tendsto {l : ℝ} {ln : ℕ → ℝ}
    (h : CriticalBand.Thin r.α F) (hα : ∀ n, (rn n).α = r.α)
    (hk : Tendsto (fun n => (rn n).κ) atTop (𝓝 r.κ))
    (hb : Tendsto (fun n => (rn n).B) atTop (𝓝 r.B))
    (hm : m F (physical r) < 0) (hl : r.κ < l)
    (hn : ∀ᶠ n in atTop, m F (physical (rn n)) < 0 ∧ (rn n).κ < ln n) :
    Tendsto (fun n => decay F (rn n) (ln n)) atTop (𝓝 (decay F r l)) := by
  let q n := ((rn n).κ,(rn n).B)
  let a := (r.κ,r.B)
  have hq : Tendsto q atTop (𝓝[band F r.hα r.h1] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk.prodMk_nhds hb,
      hn.mono (fun n h' => in_band _ _ (rn n) (hα n) h'.1)⟩
  have ha : a ∈ band F r.hα r.h1 := in_band _ _ r rfl hm
  obtain ⟨t,p,ht,hp,_,het,hep⟩ :=
    WeightedProjection.local_modes F r.hα r.h1 (h.small r.hα r.h1) ha
  have ht' : Tendsto (fun n => height F r.hα r.h1 (q n)) atTop
      (𝓝 (height F r.hα r.h1 a)) := by
    rw [← het.eq_of_nhdsWithin ha]
    exact (ht.continuousAt.tendsto.comp (hk.prodMk_nhds hb)).congr' (het.comp_tendsto hq)
  have hp' : Tendsto (fun n => pairAt F r.hα r.h1 (q n)) atTop
      (𝓝 (pairAt F r.hα r.h1 a)) := by
    rw [← hep.eq_of_nhdsWithin ha]
    exact (hp.continuousAt.tendsto.comp (hk.prodMk_nhds hb)).congr' (hep.comp_tendsto hq)
  have hcoef := (tendsto_const_nhds (x := Complex.I)).mul
    ((Complex.continuous_ofReal.tendsto _).comp ht'.neg)
  have hc := ((continuous_fst.tendsto _).comp hp').prodMk_nhds
    (hcoef.smul ((continuous_snd.tendsto _).comp hp'))
  rw [decay_eq r.hα r.h1 r rfl hl]
  exact (((WeightedConjugacy.coords F).symm.continuous.tendsto _).comp hc).congr'
    (hn.mono fun n h' => (decay_eq r.hα r.h1 (rn n) (hα n) h'.2).symm)

end Convergence

section Recovery

variable {F : Front} {n : ℕ} {α δ M a b s Q l k : ℝ} {ha : 0 < α} {h1 : α < 1}
    {c : Coeff δ M a b} {P : Parameters}

/-- A terminal vector at one mode. These fields are obtained from
the actual endpoint tests below. -/
structure Endpoint (F : Front) (n : ℕ) (Q : ℝ) where
  early : Regime
  last : Regime
  threshold : ℝ
  tag : Branch
  high : Space F (n+1)
  data : Data F early last threshold (iota F (n+1) high) tag
  cost : Cost Q early last high tag
  early_mode : tag = .terminalEarly → m F (physical early) < 0
  last_mode : tag = .terminalZero → m F (physical last) < 0 ∧ last.κ < threshold

def recover (hc : Control ha h1 F (n+1) Q) (hs : s ∈ Icc a b)
    (ht : Tests F ha h1 c hs P k l) : Endpoint F n Q where
  early := freeze ha h1 c hs
  last := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
  threshold := l
  tag := P.branch k
  high := Classical.choose (endpoint hc hs ht)
  data := (Classical.choose_spec (endpoint hc hs ht)).1
  cost := (Classical.choose_spec (endpoint hc hs ht)).2.2
  early_mode := by
    intro he
    have hk : P.stretchE * k < P.κe := by
      by_contra! h
      simp [Parameters.branch,h] at he
    rw [ht.scale] at hk
    let r := freeze ha h1 c hs
    have hneg : m F (Dispersion.input r.hα r.h1 r.hB r.κ) < 0 :=
      ht.early.left _ ⟨r.hk,hk⟩
    rw [HyperplaneGrowth.input_eq] at hneg
    exact hneg
  last_mode := by
    intro he
    have hg : P.h < P.σ k := by
      by_contra h
      unfold Parameters.branch at he
      rw [ite_eq_right h] at he
      split at he <;> cases he
    rw [ht.growth] at hg
    have hk : c.κ b < l := lt_of_not_ge fun h => by
      rw [Band.growth_right h] at hg
      exact hg.not_ge ht.nonneg
    let r := freeze ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2))
    have hneg : m F (Dispersion.input r.hα r.h1 r.hB r.κ) < 0 :=
      ht.final.left _ ⟨r.hk,hk⟩
    rw [HyperplaneGrowth.input_eq] at hneg
    exact ⟨hneg,hk⟩

def Endpoint.low (e : Endpoint F n Q) : Space F n :=
  lower F (Nat.le_succ n) e.high

def Endpoint.energy (e : Endpoint F n Q) := iota F (n+1) e.high

theorem Endpoint.image (e : Endpoint F n Q) : iota F n e.low = e.energy :=
  JetCompact.iota_lower F n (Nat.le_succ n) e.high

theorem Endpoint.bound (e : Endpoint F n Q) : ‖e.high‖ ≤ Q * ‖e.energy‖ := by
  have h := e.cost
  cases he : e.tag with
  | zeroInitial =>
    rw [he] at h
    change e.high = 0 at h
    simp [Endpoint.energy,h]
  | terminalZero =>
    rw [he] at h
    exact h.2
  | terminalEarly =>
    rw [he] at h
    exact h.2

theorem Endpoint.nonzero (e : Endpoint F n Q) (hne : e.tag ≠ .zeroInitial) :
    e.energy ≠ 0 := by
  have h := e.cost
  cases he : e.tag with
  | zeroInitial => exact (hne he).elim
  | terminalZero =>
    rw [he] at h
    exact h.1.ne
  | terminalEarly =>
    rw [he] at h
    exact h.1.ne

def groundVector (x : Pair F) : H F := (-Complex.I) • x.snd

theorem Endpoint.early_data (e : Endpoint F n Q) (he : e.tag = .terminalEarly) :
    Ground F e.early (groundVector e.energy) ∧
    e.energy = WithLp.toLp 2 (0,Complex.I • groundVector e.energy) := by
  have h := e.data
  rw [he] at h
  obtain ⟨v,hv,hv'⟩ := h
  have he' : groundVector e.energy = v := by
    rw [Endpoint.energy,hv']
    change (-Complex.I) • (Complex.I • v) = v
    rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rw [he']
  exact ⟨hv,hv'⟩

theorem Endpoint.last_data (e : Endpoint F n Q) (he : e.tag = .terminalZero) :
    e.energy = decay F e.last e.threshold := by
  have h := e.data
  rw [he] at h
  exact h

/-- Ultimate branch constancy follows separately from the four strict
tests at a nonexceptional frequency. -/
structure Converges (en : ℕ → Endpoint F n Q) (e : Endpoint F n Q) : Prop where
  αEarly : ∀ j, (en j).early.α = e.early.α
  αLast : ∀ j, (en j).last.α = e.last.α
  kEarly : Tendsto (fun j => (en j).early.κ) atTop (𝓝 e.early.κ)
  kLast : Tendsto (fun j => (en j).last.κ) atTop (𝓝 e.last.κ)
  bEarly : Tendsto (fun j => (en j).early.B) atTop (𝓝 e.early.B)
  bLast : Tendsto (fun j => (en j).last.B) atTop (𝓝 e.last.B)
  tag : ∀ᶠ j in atTop, (en j).tag = e.tag

variable {en : ℕ → Endpoint F n Q} {e : Endpoint F n Q}

theorem Converges.energy (v : Converges en e)
    (he : CriticalBand.Thin e.early.α F) (hl : CriticalBand.Thin e.last.α F)
    (hne : e.tag ≠ .zeroInitial) :
    Tendsto (fun j => (en j).energy) atTop (𝓝 e.energy) := by
  cases h : e.tag with
  | zeroInitial => exact (hne h).elim
  | terminalZero =>
    have hv := decay_tendsto (rn := fun j => (en j).last) (ln := fun j => (en j).threshold)
      hl v.αLast v.kLast v.bLast (e.last_mode h).1 (e.last_mode h).2
      (v.tag.mono fun j hj => (en j).last_mode (hj.trans h))
    rw [e.last_data h]
    exact hv.congr' (v.tag.mono fun j hj => ((en j).last_data (hj.trans h)).symm)
  | terminalEarly =>
    have hv := ground_tendsto (rn := fun j => (en j).early)
      (vn := fun j => groundVector (en j).energy)
      he v.αEarly v.kEarly v.bEarly (e.early_mode h) (e.early_data h).1
      (v.tag.mono fun j hj =>
        ⟨(en j).early_mode (hj.trans h),((en j).early_data (hj.trans h)).1⟩)
    have hc := (tendsto_const_nhds (x := (0 : H F))).prodMk_nhds
      ((tendsto_const_nhds (x := Complex.I)).smul hv)
    rw [(e.early_data h).2]
    exact (((WeightedConjugacy.coords F).symm.continuous.tendsto _).comp hc).congr'
      (v.tag.mono fun j hj => ((en j).early_data (hj.trans h)).2.symm)

theorem Converges.terminal (v : Converges en e)
    (he : CriticalBand.Thin e.early.α F) (hl : CriticalBand.Thin e.last.α F)
    (hq : 0 ≤ Q) (hne : e.tag ≠ .zeroInitial) :
    TerminalLimit (fun j => (en j).low) e.low := by
  have h := v.energy he hl hne
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
  refine ⟨⟨Q*C,fun j => ⟨(en j).high,?_,rfl⟩⟩,?_,?_⟩
  · exact (en j).bound.trans (mul_le_mul_of_nonneg_left (hC _ (mem_range_self j)) hq)
  · simpa only [Endpoint.image] using h
  · rw [Endpoint.image]
    exact e.nonzero hne

end Recovery

set_option maxHeartbeats 600000

section Growth

open Weighted (profile)
open WeightedProjection (datum)
open CriticalWindow (critical critical_spec)

abbrev Plane := Ioi (0 : ℝ) × Ici (0 : ℝ)

variable {F : Front} {α : ℝ} (ha : 0 < α) (h1 : α < 1) (h : CriticalBand.Thin α F)

def point (p : Plane) : ℝ × ℝ := (p.1.val,p.2.val)

theorem point_cont : Continuous point :=
  (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)

def threshold (p : Plane) := critical ha h1 h p.2.val

theorem threshold_cont : Continuous (threshold ha h1 h) :=
  (CriticalWindow.critical_continuous ha h1 h).comp_continuous
    (continuous_subtypeVal.comp continuous_snd) (fun p => p.2.property)

def square (F : Front) (p : Plane) := Dispersion.square F (datum ha h1 (point p))

def sigma (p : Plane) := Band.growth (threshold ha h1 h p)
  (Dispersion.physicalSquare ha h1 p.2.property F) p.1.val

theorem datum_eq (p : Plane) :
    datum ha h1 (point p) = Dispersion.input ha h1 p.2.property p.1.val := by
  simp only [datum,WeightedProjection.parameters,point,Dispersion.input,Dispersion.regime,
    max_eq_right (show 0 ≤ p.2.val from p.2.property)]
  rfl

theorem family_eq (F : Front) (p : Plane) (s : ℝ) :
    FrozenParam.family F ha h1 s (point p) =
      Weighted.difference F (WeightedBlock.U F (datum ha h1 (point p)))
        (WeightedBlock.kernel F (datum ha h1 (point p)).G s) := by
  have he := FrozenParam.family_physical F (WeightedProjection.parameters ha h1 (point p)) s
  have hκ : (WeightedProjection.parameters ha h1 (point p)).κ = p.1.val := ite_eq_left p.1.property
  have hB : (WeightedProjection.parameters ha h1 (point p)).B = p.2.val := max_eq_right p.2.property
  rw [hκ,hB] at he
  exact he

/-- The endpoint root is included. No unstable eigenvector needs to
be selected at the crossing. -/
theorem closed_root (p : Plane) (hp : p.1.val ≤ threshold ha h1 h p) :
    Dispersion.Root (FrozenParam.family F ha h1 (-1) (point p))
      (FrozenParam.family F ha h1 1 (point p)) (Weighted.profile F) (square ha h1 F p) ∧
    (p.1.val = threshold ha h1 h p → square ha h1 F p = 0) := by
  rw [family_eq, family_eq]
  obtain ⟨_,_,_,_,hb⟩ := WeightedBlock.uniform_bounds ha h1
  have hu := hb F (h.small ha h1) (Dispersion.regime ha h1 p.2.property p.1.val) rfl
  have hc := critical_spec ha h1 h p.2.property
  unfold square
  rw [datum_eq]
  rcases hp.eq_or_lt with he | hl
  · have hz := hc.zero
    have he' : p.1.val = critical ha h1 h p.2.val := he
    rw [← he'] at hz
    obtain ⟨hr,hq⟩ := Dispersion.front_threshold hu hz
    exact ⟨hq.symm ▸ hr, fun _ => hq⟩
  · exact ⟨(Dispersion.front_root hu (hc.left _ ⟨p.1.property,hl⟩)).1,
      fun e => (hl.ne e).elim⟩

/-- Joint continuity of the square of the unstable rate up to the
crossing. The operators vary analytically also at the zero-shear face. -/
theorem square_continuous :
    ContinuousOn (square ha h1 F) {p : Plane | p.1.val ≤ threshold ha h1 h p} := by
  intro p hp
  have hc (s : ℝ) : ContinuousAt (fun z => FrozenParam.family F ha h1 s (point z)) p :=
    (FrozenParam.family_analytic F ha h1 s (p := point p) p.1.property).continuousAt.comp
      point_cont.continuousAt
  exact Dispersion.Root.tendsto (a := p) (q := square ha h1 F)
    (k := fun z => FrozenParam.family F ha h1 (-1) (point z))
    (d := fun z => FrozenParam.family F ha h1 1 (point z)) (closed_root ha h1 h p hp).1
    (hc (-1)).continuousWithinAt (hc 1).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun _ hp' => (closed_root ha h1 h _ hp').1)

theorem sigma_continuous : Continuous (sigma ha h1 h) := by
  let S := {p : Plane | p.1.val ≤ threshold ha h1 h p}
  let T := {p : Plane | threshold ha h1 h p ≤ p.1.val}
  have hx : Continuous (fun p : Plane => p.1.val) := continuous_subtypeVal.comp continuous_fst
  have hs : ContinuousOn (sigma ha h1 h) S := by
    refine (hx.continuousOn.mul (square_continuous ha h1 h).sqrt).congr ?_
    intro p hp
    change p.1.val ≤ threshold ha h1 h p at hp
    change sigma ha h1 h p = p.1.val * Real.sqrt (square ha h1 F p)
    rcases hp.eq_or_lt with he | hl
    · rw [sigma, Band.growth_right he.ge, (closed_root ha h1 h p hp).2 he,Real.sqrt_zero,mul_zero]
    · rw [sigma, Band.growth, Band.rate, ite_eq_left (show p.1.val ∈ Ioo 0
        (threshold ha h1 h p) from ⟨p.1.property,hl⟩), square, datum_eq]
      rfl
  have ht : ContinuousOn (sigma ha h1 h) T :=
    continuousOn_const.congr (fun _ hp => Band.growth_right hp)
  have he : S ∪ T = univ := eq_univ_of_forall fun p => le_total p.1.val (threshold ha h1 h p)
  have hu := hs.union_of_isClosed ht (isClosed_le hx (threshold_cont ha h1 h))
    (isClosed_le (threshold_cont ha h1 h) hx)
  rwa [he,continuousOn_univ] at hu

end Growth

section Scene

open GraphMeasurable (Frequencies)
open CriticalWindow (critical critical_spec)

/-- Common time points and scales, with the left endpoint allowed to vary. -/
structure Scene (l U s b : ℝ) where
  start : ℝ
  strip : Slab l U start b
  join : s ∈ Icc start b

variable {α Q l U s b : ℝ} {F : Front} {n : ℕ}
    {ha : 0 < α} {h1 : α < 1} (hc : Control ha h1 F (n+1) Q)
    (w : Scene l U s b) (k₁ : ℝ) {μ : ℝ} (hm : 0 < μ)

theorem Scene.finish : b ∈ Icc w.start b := right_mem_Icc.mpr (w.join.1.trans w.join.2)

theorem Scene.stretch_pos (t : ℝ) (ht : t ∈ Icc w.start b) : 0 < w.strip.stretch t :=
  w.strip.positive.trans_le (w.strip.stretch_bounds ht).1

def Scene.plane (t : ℝ) (ht : t ∈ Icc w.start b) (k : Frequencies) : Plane :=
  (⟨w.strip.stretch t * k.val,mul_pos (w.stretch_pos t ht) k.property⟩,
   ⟨w.strip.shear t,(w.strip.shear_bounds ht).1⟩)

def Scene.coeff (k : Frequencies) : Coeff (l*k.val) (max U (U*k.val)) w.start b :=
  w.strip.atMode k.property (show k.val ∈ Icc k.val k.val from ⟨le_rfl,le_rfl⟩)

/-- The actual branch tests, with λ_f = λ(b) and λ_e = λ(s). -/
def tests (μ : ℝ) : Parameters :=
  Exceptional.frozen
    (Band.growth (critical ha h1 hc.thin (w.strip.shear b))
      (Dispersion.physicalSquare ha h1 (w.strip.shear_bounds w.finish).1 F))
    k₁ μ (w.strip.stretch b) (w.strip.stretch s) (critical ha h1 hc.thin (w.strip.shear s))

include hm in
theorem test_spec (k : Frequencies) :
    Tests F ha h1 (w.coeff k) w.join (tests hc w k₁ μ) k.val
      (critical ha h1 hc.thin (w.strip.shear b)) :=
  physical_tests hc.thin ha h1 w.join k₁ hm.le (w.stretch_pos _ w.finish).le rfl rfl

def canonical (k : Frequencies) : Endpoint F n Q :=
  recover hc w.join (test_spec hc w k₁ hm k)

theorem canonical_data (k : Frequencies) :
    let e := canonical hc w k₁ hm k
    Data F e.early e.last e.threshold (iota F n e.low) ((tests hc w k₁ μ).branch k.val) := by
  intro e
  rw [e.image]
  exact e.data

theorem nonnegative (μ k : ℝ) (hk : 0 < k) : 0 ≤ (tests hc w k₁ μ).σ k := by
  have hf := mul_pos (w.stretch_pos _ w.finish) hk
  change 0 ≤ w.strip.stretch b * k * Band.rate _ _ (w.strip.stretch b * k)
  exact mul_nonneg hf.le (by unfold Band.rate; split <;> positivity)

/-- The two strict inequalities are the geometric and rate conclusions
at frequency one from Proposition 4.6. Analyticity, endpoint control and
the higher integer tests are derived here from the physical branch. -/
structure Fundamental (hc : Control ha h1 F (n+1) Q) (w : Scene l U s b)
    (k₁ μ : ℝ) : Prop where
  low : k₁ < 1
  scale : 3 / 4 * critical ha h1 hc.thin 0 ≤ w.strip.stretch b
  order : w.strip.stretch b ≤ w.strip.stretch s
  split : (tests hc w k₁ μ).σ 1 < (tests hc w k₁ μ).h
  gap : w.strip.stretch s < critical ha h1 hc.thin (w.strip.shear s)

include hm in
theorem spectral (h : Fundamental hc w k₁ μ) :
    Exceptional.Spectral (tests hc w k₁ μ)
      (critical ha h1 hc.thin (w.strip.shear b) / w.strip.stretch b) := by
  have hb := (w.strip.shear_bounds w.finish).1
  have he := (w.strip.shear_bounds w.join).1
  have hf := critical_spec ha h1 hc.thin hb
  obtain ⟨_,_,_,_,_,hcont,han⟩ :=
    (hf.bottom le_rfl).branch (hc.thin.small ha h1)
  have hu := (CriticalWindow.critical_decreases ha h1 hc.thin).antitoneOn
  have hs := h.split
  simp only [tests,Exceptional.frozen,mul_one] at hs
  exact Exceptional.spectral_of_frozen h.low hm hf.pos
    (hu (show (0 : ℝ) ∈ Ici 0 from (le_refl (0 : ℝ))) hb hb) (hu (show (0 : ℝ) ∈ Ici 0 from (le_refl (0 : ℝ))) he he)
    h.scale h.order hs h.gap Band.growth_left (fun _ hx => Band.growth_right hx) hcont han

end Scene

section Continuity

open GraphMeasurable (Frequencies)
open CriticalWindow (critical critical_spec)
open EvolutionContinuity (StableFamily)

variable {α Q l U s b : ℝ} {F : Front} {n : ℕ}
    {ha : 0 < α} {h1 : α < 1} (hc : Control ha h1 F (n+1) Q)
    {w : Scene l U s b} {wn : ℕ → Scene l U s b} (k₁ : ℝ) {μ : ℝ} (hm : 0 < μ)
    {kn : ℕ → Frequencies} {k : Frequencies}

/-- Convergence of the two measured parameters after left extension.
Pointwise convergence suffices here. -/
structure Movement (wn : ℕ → Scene l U s b) (w : Scene l U s b) : Prop where
  start : Tendsto (fun j => (wn j).start) atTop (𝓝 w.start)
  stretch : ∀ t ∈ Icc w.start b,
    Tendsto (fun j => (wn j).strip.stretch (max (wn j).start t)) atTop (𝓝 (w.strip.stretch t))
  shear : ∀ t ∈ Icc w.start b,
    Tendsto (fun j => (wn j).strip.shear (max (wn j).start t)) atTop (𝓝 (w.strip.shear t))

theorem Movement.const (w : Scene l U s b) : Movement (fun _ => w) w :=
  ⟨tendsto_const_nhds,fun t ht => by rw [max_eq_right ht.1]; exact tendsto_const_nhds,
    fun t ht => by rw [max_eq_right ht.1]; exact tendsto_const_nhds⟩

theorem Movement.eval (v : Movement wn w) (t : ℝ) (ht : t ∈ Icc w.start b)
    (htn : ∀ᶠ j in atTop, (wn j).start ≤ t) :
    Tendsto (fun j => (wn j).strip.stretch t) atTop (𝓝 (w.strip.stretch t)) ∧
    Tendsto (fun j => (wn j).strip.shear t) atTop (𝓝 (w.strip.shear t)) :=
  ⟨(v.stretch t ht).congr' (htn.mono fun j hj => congrArg (wn j).strip.stretch
      (max_eq_right hj)),
    (v.shear t ht).congr' (htn.mono fun j hj => congrArg (wn j).strip.shear
      (max_eq_right hj))⟩

theorem Movement.coeff (v : Movement wn w) (k : Frequencies) :
    Varies (fun j => (wn j).coeff k) (w.coeff k) := by
  refine ⟨v.start,?_,?_⟩
  · intro t ht
    exact (v.eval t (Ioc_subset_Icc_self ht)
      ((v.start.eventually (gt_mem_nhds ht.1)).mono fun _ he => he.le)).1.mul_const k.val
  · intro t ht
    exact (v.eval t (Ioc_subset_Icc_self ht)
      ((v.start.eventually (gt_mem_nhds ht.1)).mono fun _ he => he.le)).2

theorem Movement.plane (v : Movement wn w) (hk : Tendsto kn atTop (𝓝 k))
    {t : ℝ} (ht : t ∈ Icc w.start b) (htn : ∀ j, t ∈ Icc (wn j).start b) :
    Tendsto (fun j => (wn j).plane t (htn j) (kn j)) atTop (𝓝 (w.plane t ht k)) := by
  have he := v.eval t ht (Eventually.of_forall fun j => (htn j).1)
  exact (tendsto_subtype_rng.mpr (he.1.mul ((continuous_subtypeVal.tendsto _).comp hk))).prodMk_nhds
    (tendsto_subtype_rng.mpr he.2)

structure TestsConverge (pn : ℕ → Parameters) (p : Parameters) (kn : ℕ → Frequencies)
    (k : Frequencies) : Prop where
  rate : Tendsto (fun j => (pn j).σ (kn j).val) atTop (𝓝 (p.σ k.val))
  growth : Tendsto (fun j => (pn j).h) atTop (𝓝 p.h)
  earlier : Tendsto (fun j => (pn j).stretchE) atTop (𝓝 p.stretchE)
  critical : Tendsto (fun j => (pn j).κe) atTop (𝓝 p.κe)

theorem tests_converge (μ : ℝ) (v : Movement wn w) (hk : Tendsto kn atTop (𝓝 k)) :
    TestsConverge (fun j => tests hc (wn j) k₁ μ) (tests hc w k₁ μ) kn k where
  rate := ((sigma_continuous ha h1 hc.thin).tendsto (w.plane b w.finish k)).comp
    (v.plane hk w.finish (fun j => (wn j).finish))
  growth := (v.eval b w.finish (Eventually.of_forall fun j => (wn j).finish.1)).1.mul_const μ
  earlier := (v.eval s w.join (Eventually.of_forall fun j => (wn j).join.1)).1
  critical := ((threshold_cont ha h1 hc.thin).tendsto (w.plane s w.join k)).comp
    (v.plane hk w.join (fun j => (wn j).join))

theorem canonical_converges (v : Movement wn w) (hk : Tendsto kn atTop (𝓝 k))
    (hr : k.val ∉ (tests hc w k₁ μ).exceptional) :
    Converges (fun j => canonical hc (wn j) k₁ hm (kn j)) (canonical hc w k₁ hm k) := by
  have he := v.eval s w.join (Eventually.of_forall fun j => (wn j).join.1)
  have hf := v.eval b w.finish (Eventually.of_forall fun j => (wn j).finish.1)
  have hq : Tendsto (fun j => (kn j).val) atTop (𝓝 k.val) :=
    (continuous_subtypeVal.tendsto _).comp hk
  have ht := tests_converge hc k₁ μ v hk
  exact ⟨fun _ => rfl,fun _ => rfl,he.1.mul hq,hf.1.mul hq,he.2,hf.2,
    Exceptional.branch_eventually (F := fun j => tests hc (wn j) k₁ μ)
      k.property hr hq tendsto_const_nhds ht.rate ht.growth ht.earlier ht.critical⟩

/-- No assumption on the convergence, nonvanishing or regularity of
terminal graphs occurs in this statement. -/
theorem terminal_converges (hQ : 0 ≤ Q) (v : Movement wn w) (hk : Tendsto kn atTop (𝓝 k))
    (hr : k.val ∉ (tests hc w k₁ μ).exceptional)
    (hne : (tests hc w k₁ μ).branch k.val ≠ .zeroInitial) :
    TerminalLimit (fun j => (canonical hc (wn j) k₁ hm (kn j)).low)
      (canonical hc w k₁ hm k).low :=
  (canonical_converges hc k₁ hm v hk hr).terminal hc.thin hc.thin hQ hne

/-- Lemma 4.8(ii) for the physical selector, including time Lipschitz
control on the left extension and across both moving endpoints. -/
theorem ev_cont_ii (hQ : 0 ≤ Q) (v : Movement wn w)
    (hr : k.val ∉ (tests hc w k₁ μ).exceptional)
    {a R : ℝ} (ha₀ : a ≤ w.start) (hm₀ : ∀ j, a ≤ (wn j).start)
    {Nn : ∀ j, Forcing F n R (wn j).start b} {N : Forcing F n R w.start b}
    (hN : ∀ᵐ t ∂volume.restrict (Ioc w.start b),
      Tendsto (fun j => (Nn j).N t) atTop (𝓝 (N.N t))) :
    StableFamily a b
      (fun j => EvolutionContinuity.extend (wn j).start
        (selector ha h1 ((wn j).coeff k) ((Nn j).integrable (wn j).finish.1)
          (wn j).join (canonical hc (wn j) k₁ hm k).low (tests hc (wn j) k₁ μ) k.val))
      (EvolutionContinuity.extend w.start (selector ha h1 (w.coeff k)
        (N.integrable w.finish.1) w.join (canonical hc w k₁ hm k).low (tests hc w k₁ μ) k.val)) := by
  have ht := tests_converge hc k₁ μ v (tendsto_const_nhds (x := k))
  exact stable_selector ha h1 (Dn := fun j => tests hc (wn j) k₁ μ)
    (v.coeff k) w.join.2 (fun j => ⟨hm₀ j,(wn j).join.1⟩) ⟨ha₀,w.join.1⟩ hN
    k.property hr tendsto_const_nhds ht.rate ht.growth ht.earlier ht.critical
    (terminal_converges hc k₁ hm hQ v tendsto_const_nhds hr)

/-- For fixed physical data, the two canonical terminal vectors define
regular terminal input on the nonzero branches. -/
theorem regular (hQ : 0 ≤ Q) :
    GraphMeasurable.RegularData (tests hc w k₁ μ)
      (fun k => (canonical hc w k₁ hm k).low) :=
  GraphMeasurable.regular_of_energy (fun _ hr hne _ hk =>
    terminal_converges hc k₁ hm hQ (Movement.const w) hk hr hne)

/-- Lemma 4.8(iii) with the actual two terminal vector families and the
frozen dispersion law. -/
theorem ev_cont_iii (hQ : 0 ≤ Q) (hf : Fundamental hc w k₁ μ)
    {N : Frequencies → GraphMeasurable.TimeL1 w.start b (Space F n)}
    (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.strip w.join (tests hc w k₁ μ)
      (fun p => (canonical hc w k₁ hm p).low) k (N k) :=
  GraphMeasurable.stronglyMeasurable_graph ha h1 w.strip w.join (spectral hc w k₁ hm hf)
    (nonnegative hc w k₁ μ) (regular hc k₁ hm hQ) hN

end Continuity

section Assembly

open GraphMeasurable (Frequencies)
open EvolutionContinuity (StableFamily)

variable {α Q l U s b c : ℝ} {F : Front} {n : ℕ}
    {ha : 0 < α} {h1 : α < 1} (hc : Control ha h1 F (n+1) Q)
    {w : Scene l U s b} {wn : ℕ → Scene l U s b} (k₁ : ℝ) {μ : ℝ} (hm : 0 < μ)

include hm in
/-- Lemma 4.8(i) and the two-sided negligible set used by §5.11. -/
theorem ev_cont_i (hf : Fundamental hc w k₁ μ) :
    (tests hc w k₁ μ).exceptional.Finite ∧
    (∀ z : ℤ, (z : ℝ) ∉ (tests hc w k₁ μ).exceptional) ∧
    ∀ᵐ k ∂Mixed.mixed, k ∉ (tests hc w k₁ μ).exceptional ∧ -k ∉ (tests hc w k₁ μ).exceptional :=
  let h := spectral hc w k₁ hm hf
  ⟨h.finite,h.integer,h.ae_regular⟩

/-- Form suitable for the uniform strip selection theorem. -/
theorem measurable_of_spectral (hQ : 0 ≤ Q)
    (hs : Exceptional.Spectral (tests hc w k₁ μ) c)
    {N : Frequencies → GraphMeasurable.TimeL1 w.start b (Space F n)}
    (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => GraphMeasurable.graph ha h1 w.strip w.join (tests hc w k₁ μ)
      (fun p => (canonical hc w k₁ hm p).low) k (N k) :=
  GraphMeasurable.stronglyMeasurable_graph ha h1 w.strip w.join hs
    (nonnegative hc w k₁ μ) (regular hc k₁ hm hQ) hN

/-- The real part of the physical c₊ coefficient at zero shear. -/
def plusFunctional (F : Front) (n : ℕ) (ha : 0 < α) (h1 : α < 1) (lf μ : ℝ) :
    Space F n →L[ℝ] ℝ :=
  Complex.reCLM.comp (((WeightedProjection.coeff F
    (Dispersion.modes F (Dispersion.input ha h1 (le_refl 0) lf)) μ).restrictScalars ℝ).comp
      (GraphContinuity.lift F n))

def first : Frequencies := ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩

def raw (w : Scene l U s b) : ℝ → Space F n :=
  rawWave ha h1 (w.coeff first) w.join (canonical hc w k₁ hm first).low

/-- The nonvanishing needed from Proposition 4.6 follows already from
the existence of a nonzero prescribed coefficient in the real line of
multiples. -/
theorem normalizer_ne (q : Space F n →L[ℝ] ℝ) {z : Space F n}
    (hc : c ≠ 0) (h : ∃ r : ℝ, q (r • z) = c) : q z ≠ 0 := by
  rintro hz
  obtain ⟨r,hr⟩ := h
  rw [map_smul,hz,smul_zero] at hr
  exact hc hr.symm

/-- The frequency-one statement in Lemma 4.8(ii), using the actual
canonical early vector. The nonzero normalizations are the separate
conclusion of Proposition 4.6. -/
theorem ev_cont_ii_wave (hQ : 0 ≤ Q) (v : Movement wn w)
    (hs : Exceptional.Spectral (tests hc w k₁ μ) c)
    {a : ℝ} (ha₀ : a ≤ w.start) (hm₀ : ∀ j, a ≤ (wn j).start)
    (target : ℝ)
    (hd : plusFunctional F n ha h1 (w.strip.stretch b) μ (raw hc k₁ hm w b) ≠ 0)
    (hdn : ∀ j, plusFunctional F n ha h1 (w.strip.stretch b) μ (raw hc k₁ hm (wn j) b) ≠ 0) :
    let q := plusFunctional F n ha h1 (w.strip.stretch b) μ
    let wave := fun (z : Scene l U s b) (t : ℝ) =>
      (target / q (raw hc k₁ hm z b)) • raw hc k₁ hm z t
    StableFamily a b
      (fun j => EvolutionContinuity.extend (wn j).start (wave (wn j)))
      (EvolutionContinuity.extend w.start (wave w)) ∧
      (∀ j, q (wave (wn j) b) = target) ∧ q (wave w b) = target := by
  have hr : first.val ∉ (tests hc w k₁ μ).exceptional := by
    change (1 : ℝ) ∉ (tests hc w k₁ μ).exceptional
    simpa using hs.integer 1
  have he : (tests hc w k₁ μ).branch first.val ≠ .zeroInitial := by
    change (tests hc w k₁ μ).branch 1 ≠ .zeroInitial
    rw [hs.first_branch]
    intro e
    cases e
  have hx := (terminal_converges hc k₁ hm hQ v tendsto_const_nhds hr he).graph
  exact stable_wave ha h1 (v.coeff first) w.join.2 (fun j => ⟨hm₀ j,(wn j).join.1⟩)
    ⟨ha₀,w.join.1⟩ hx (plusFunctional F n ha h1 (w.strip.stretch b) μ) target hd hdn

end Assembly

section Energy

open Indefinite (flat bracket correction target)
open GraphInitial (diagonal)

variable {α a b s δ M : ℝ} {F : Front} {n : ℕ} {ha : 0 < α} {h1 : α < 1}
    {c : Coeff δ M a b} {g X V : ℝ → Pair F} {y : Pair F}

private theorem homogeneous_iff (hb : a ≤ b) :
    GraphExistence.Solves (fun t => generator F ha h1 (c.κ t) (c.B t))
      (fun _ => 0) a b b y X ↔
    Indefinite.Solves (flat (H F)) c.κ (fun t => diagonal F ha h1 (c.κ t) (c.B t)) X a b ∧
      X b = y := by
  let A t := generator F ha h1 (c.κ t) (c.B t)
  have hA : ContinuousOn A (Icc a b) :=
    generator_continuousOn F ha h1 c.positiveκ c.contκ c.nonnegativeB c.contB
  have hs := right_mem_Icc.mpr hb
  have hg : IntervalIntegrable (fun _ => (0 : Pair F)) volume a b := intervalIntegrable_const
  constructor
  · intro hX
    have hm := (GraphExistence.solves_iff_mild hA hg hs).mp hX
    refine ⟨?_,hX.2.1⟩
    intro t ht
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    have hc := hA.clm_apply hm.1
    have hi := (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
    have hd : HasDerivWithinAt (fun z => y + ∫ r in b..z, A r (X r)) (A t (X t)) (Icc a b) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right hi
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)).const_add y
    rw [GraphInitial.diagonal_velocity F ha h1 (c.positiveκ t ht) (c.nonnegativeB t ht)]
    apply hd.congr_of_mem _ ht
    intro z hz
    simpa only [add_zero] using hm.2 z hz
  · rintro ⟨hX,hb'⟩
    have hv (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt X (A t (X t)) (Icc a b) t := by
      have h := hX t ht
      rw [GraphInitial.diagonal_velocity F ha h1 (c.positiveκ t ht) (c.nonnegativeB t ht)] at h
      exact h
    have hc : ContinuousOn X (Icc a b) := fun t ht => (hv t ht).continuousWithinAt
    refine (GraphExistence.solves_iff_mild hA hg hs).mpr ⟨hc,?_⟩
    intro t ht
    have hi := ((hA.clm_apply hc).mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
    have hid : (∫ r in b..t, A r (X r)) = X t - X b := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (hc.mono (uIcc_subset_Icc hs ht)) _ hi
      intro r hr
      have hr' : r ∈ uIcc b t := Ioo_subset_Icc_self hr
      exact ((hv r (uIcc_subset_Icc hs ht hr')).mono
        (uIcc_subset_Icc hs ht)).hasDerivAt (Icc_mem_nhds hr.1 hr.2) |>.hasDerivWithinAt
    simp only [add_zero,hid,hb',add_sub_cancel]

/-- Selection agrees with the energy definition without any quantitative
upper or lower frequency restriction on the individual mode. -/
theorem projected (c : Coeff δ M a b) (ha : 0 < α) (h1 : α < 1) (hs : s ∈ Icc a b)
    {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b) (x : Space F n) :
    Projected F ha h1 c s (iota F n x) (source F n c.κ N)
      (fun t => iota F n (selected ha h1 c hN hs x t)) := by
  let Y t := iota F n (auxiliary ha h1 c hs x t)
  have hy := solve_energy ha h1 (c.until hs.2) (N := fun _ => 0)
    intervalIntegrable_const (right_mem_Icc.mpr hs.1) x
  have hz : source F n (c.until hs.2).κ (fun _ => 0) = (fun _ => 0) := by
    funext t
    simp [source]
  rw [hz] at hy
  have h := (homogeneous_iff (c := c.until hs.2) (ha := ha) (h1 := h1) hs.1).mp hy
  refine ⟨Y,h.1,h.2,?_⟩
  have hX := selected_energy ha h1 c hN hs x
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_inv, Complex.ofReal_pow] at hX
  rw [correction,target,zero_sub,div_eq_mul_inv,mul_smul]
  exact hX

theorem selected_energy_unique (hs : s ∈ Icc a b) (hg : IntervalIntegrable g volume a b)
    {r : Branch} (hX : Selected F ha h1 c s y r g X)
    (hV : Selected F ha h1 c s y r g V) : EqOn X V (Icc a b) := by
  have hA := generator_continuousOn F ha h1 c.positiveκ c.contκ c.nonnegativeB c.contB
  have hab := hs.1.trans hs.2
  have projected_unique {t : ℝ} (ht : t ∈ Icc a b)
      (h₁ : Projected F ha h1 c t y g X) (h₂ : Projected F ha h1 c t y g V) :
      EqOn X V (Icc a b) := by
    obtain ⟨Y,hY,hy,h₁⟩ := h₁
    obtain ⟨W,hW,hw,h₂⟩ := h₂
    obtain ⟨Z,_,hu⟩ := GraphExistence.strong_exists_unique
      (hA.mono (Icc_subset_Icc le_rfl ht.2)) (g := fun _ => 0) intervalIntegrable_const
      (right_mem_Icc.mpr ht.1) y
    have he := (homogeneous_iff (c := c.until ht.2) (ha := ha) (h1 := h1)
      (y := y) (X := Y) ht.1).mpr ⟨hY,hy⟩
    have he' := (homogeneous_iff (c := c.until ht.2) (ha := ha) (h1 := h1)
      (y := y) (X := W) ht.1).mpr ⟨hW,hw⟩
    have eq := (hu Y he).symm.trans (hu W he')
    have eq' : target (flat (H F)) Y g t 0 a = target (flat (H F)) W g t 0 a := by
      unfold target
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro r hr
      exact congrArg (fun y => bracket (flat (H F)) y (g r)) (eq hr)
    rw [eq (left_mem_Icc.mpr ht.1),eq'] at h₁
    obtain ⟨_,_,hu'⟩ := GraphExistence.strong_exists_unique hA hg (left_mem_Icc.mpr hab)
      (correction (flat (H F)) (W a) (target (flat (H F)) W g t 0 a))
    exact (hu' X h₁).symm.trans (hu' V h₂)
  cases r with
  | zeroInitial =>
    obtain ⟨_,_,hu⟩ := GraphExistence.strong_exists_unique hA hg (left_mem_Icc.mpr hab) 0
    exact (hu X hX).symm.trans (hu V hV)
  | terminalZero => exact projected_unique (right_mem_Icc.mpr hab) hX hV
  | terminalEarly => exact projected_unique hs hX hV

/-- The actual graph is the unique energy selection for every positive
frequency, including the exceptional ones. -/
theorem selector_unique (ha : 0 < α) (h1 : α < 1) (c : Coeff δ M a b)
    (hs : s ∈ Icc a b) {N : ℝ → Space F n} (hN : IntervalIntegrable N volume a b)
    (x : Space F n) (P : Parameters) (k : ℝ) :
    let X t := iota F n (selector ha h1 c hN hs x P k t)
    let Sol := Selected F ha h1 c s (iota F n x) (P.branch k) (source F n c.κ N)
    Sol X ∧ ∀ V, Sol V → EqOn X V (Icc a b) := by
  intro X Sol
  have hX : Sol X := by
    unfold Sol X selector
    cases P.branch k
    · have h := solve_energy ha h1 c hN (left_mem_Icc.mpr (hs.1.trans hs.2)) 0
      rw [map_zero] at h
      exact h
    · exact projected c ha h1 (right_mem_Icc.mpr (hs.1.trans hs.2)) hN x
    · exact projected c ha h1 hs hN x
  exact ⟨hX,fun _ hV => selected_energy_unique hs
    (GraphEnergy.source_integrable (hs.1.trans hs.2) c.contκ hN) hX hV⟩

end Energy

section Scale

open GraphMeasurable (Frequencies)
open CriticalWindow (critical)

variable {α r u c C ε t R κ : ℝ} {ha : 0 < α} {h1 : α < 1}

/-- The graph bound needed for compactness is an auxiliary constant.
It may be selected after the derivative order independently of the
time scale and the physical mode. -/
theorem uniform_controls (ha : 0 < α) (h1 : α < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ F : Front, F.ε ≤ η → ∀ n : ℕ,
      ∃ Q : ℝ, 0 < Q ∧ Control ha h1 F (n+1) Q := by
  obtain ⟨η,hη,h⟩ := GraphEndpoint.uniform ha h1
  refine ⟨η,hη,?_⟩
  intro F hF n
  obtain ⟨Q,hQ,hh⟩ := h F hF (n+1)
  exact ⟨Q,hQ,hh Q le_rfl⟩

/-- The strict mode-one tests and the scalar spectral assumptions
follow from the strip hypotheses at large scale. This statement is
uniform in the choice of front and of physical path. -/
theorem strip_eventually (S : UniformSelection.Selection ha h1 κ r u c C ε t R) :
    ∀ᶠ L : ℝ in atTop, 0 < (L^40)⁻¹ ∧
      ∀ (F : Front) (hf : F.ε ≤ ε) (n : ℕ) (Q : ℝ) (hc : Control ha h1 F (n+1) Q)
        (l U s b : ℝ) (w : Scene l U s b) (k₁ : ℝ),
      w.strip.stretch b = (S.data F hf hc.thin).frequency ((L^40)⁻¹) →
      0 < w.strip.shear b → w.strip.shear b ≤ w.strip.shear s → k₁ < 1 →
      w.strip.stretch b ≤ w.strip.stretch s →
      |w.strip.stretch s - w.strip.stretch b| + w.strip.shear s ≤
        Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ) →
      Exceptional.Spectral (tests hc w k₁ ((L^40)⁻¹))
        (critical ha h1 hc.thin (w.strip.shear b) / w.strip.stretch b) := by
  filter_upwards [S.exceptional_eventually,eventually_gt_atTop 0] with L h hL
  refine ⟨by positivity,?_⟩
  intro F hf n Q hc l U s b w k₁ he hb he' hk ho hnear
  unfold tests
  rw [he] at ho hnear ⊢
  exact h F hf hc.thin _ _ _ k₁ hb he' hk ho hnear

/-- The convergence of the original constant extensions implies
the hypotheses of the moving-interval comparison. -/
theorem Movement.of_uniform {l U s b a : ℝ} {w : Scene l U s b}
    {wn : ℕ → Scene l U s b} (ha : a ≤ w.start)
    (hs : Tendsto (fun j => (wn j).start) atTop (𝓝 w.start))
    (hL : TendstoUniformlyOn (fun j => EvolutionContinuity.extend (wn j).start
      (wn j).strip.stretch) (EvolutionContinuity.extend w.start w.strip.stretch) atTop (Icc a b))
    (hB : TendstoUniformlyOn (fun j => EvolutionContinuity.extend (wn j).start
      (wn j).strip.shear) (EvolutionContinuity.extend w.start w.strip.shear) atTop (Icc a b)) :
    Movement wn w := by
  refine ⟨hs,?_,?_⟩
  · intro t ht
    simpa only [EvolutionContinuity.extend,max_eq_right ht.1] using
      hL.tendsto_at (show t ∈ Icc a b from ⟨ha.trans ht.1,ht.2⟩)
  · intro t ht
    simpa only [EvolutionContinuity.extend,max_eq_right ht.1] using
      hB.tendsto_at (show t ∈ Icc a b from ⟨ha.trans ht.1,ht.2⟩)

end Scale

section Representatives

open GraphMeasurable (Frequencies source_time graph timeSlice timeSlice_ae)

variable {α a b s δ M : ℝ} {F : Front} {n : ℕ} (ha : 0 < α) (h1 : α < 1)
    (c : Coeff δ M a b) {N Z : ℝ → Space F n}

theorem initial_ae (hs : s ∈ Icc a b) (x : Space F n)
    (he : N =ᵐ[volume.restrict (Ioc a b)] Z) :
    initial ha h1 c N hs x = initial ha h1 c Z hs x := by
  let Y := auxiliary ha h1 c hs x
  have he' := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl) he
  have h : (∫ r in a..s, form F n (Y r) (force c N r)) =
      ∫ r in a..s, form F n (Y r) (force c Z r) := by
    rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
    apply integral_congr_ae
    filter_upwards [he'] with r hr
    rw [force,force,hr]
  unfold initial EvolutionContinuity.selectedInitial
  rw [h]

theorem forward_ae (hab : a ≤ b) (x : Space F n)
    (hN : IntervalIntegrable N volume a b) (hZ : IntervalIntegrable Z volume a b)
    (he : N =ᵐ[volume.restrict (Ioc a b)] Z) :
    EqOn (forward ha h1 c hN hab x) (forward ha h1 c hZ hab x) (Icc a b) := by
  have hs := left_mem_Icc.mpr hab
  obtain ⟨f,_,_,hu⟩ := GraphFront.exists_unique F n ha h1 c.positiveκ c.contκ c.contB hZ hs x
  have hz := solve_graph ha h1 c hZ hs x
  have hn := solve_graph ha h1 c hN hs x
  have he' : N =ᵐ[volume.restrict (Icc a b)] Z := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine EqOn.trans (EqOn.symm (hu _ ?_)) (hu _ hz)
  refine ⟨hn.1,hn.2.1,?_⟩
  filter_upwards [hn.2.2,(ae_restrict_iff' measurableSet_Icc).mp he'] with t ht he''
  intro hr
  rw [← he'' hr]
  exact ht hr

/-- A change of the source on a null set of times changes neither the
selected trace nor any point of the observed graph. -/
theorem selector_ae (hs : s ∈ Icc a b) (x : Space F n) (P : Parameters) (k : ℝ)
    (hN : IntervalIntegrable N volume a b) (hZ : IntervalIntegrable Z volume a b)
    (he : N =ᵐ[volume.restrict (Ioc a b)] Z) :
    EqOn (selector ha h1 c hN hs x P k) (selector ha h1 c hZ hs x P k) (Icc a b) := by
  have ht : branchTrace ha h1 c N hs x (P.branch k) =
      branchTrace ha h1 c Z hs x (P.branch k) := by
    cases P.branch k with
    | zeroInitial => rfl
    | terminalZero => exact initial_ae ha h1 c (right_mem_Icc.mpr (hs.1.trans hs.2)) x he
    | terminalEarly => exact initial_ae ha h1 c hs x he
  unfold selector
  rw [ht]
  exact forward_ae ha h1 c _ _ hN hZ he

variable {Q l U μ : ℝ} {ha h1} (hc : Control ha h1 F (n+1) Q)
    (w : Scene l U s b) (k₁ : ℝ) (hm : 0 < μ)

/-- Identification of the measurable graph constructed using the L¹
class with the graph driven by the given representative. -/
theorem graph_representative (k : Frequencies)
    {g : ℝ → Space F n} (hg : IntervalIntegrable g volume w.start b)
    (t : Icc w.start b) :
    graph ha h1 w.strip w.join (tests hc w k₁ μ)
        (fun p => (canonical hc w k₁ hm p).low) k (timeSlice w.start b g) t =
      selector ha h1 (w.coeff k) hg w.join (canonical hc w k₁ hm k).low
        (tests hc w k₁ μ) k.val t.val := by
  exact selector_ae ha h1 (w.coeff k) w.join (canonical hc w k₁ hm k).low (tests hc w k₁ μ)
    k.val (source_time _ w.finish.1) hg (timeSlice_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le w.finish.1).mp hg)) t.property

end Representatives

end Gsqg.GraphRegular
