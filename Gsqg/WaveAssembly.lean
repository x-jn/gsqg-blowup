module

public import Gsqg.WaveControl
public import Gsqg.WaveCone
public import Gsqg.WaveDrift
public import Gsqg.GraphRegular
public import Gsqg.StripWave

@[expose] public section

/-!
# Assembly of the fundamental wave (Proposition 4.6)

The coefficient in the terminal normalization is the *zero shear* one.
The same energy solution gives the early and late estimates and the
initial trace bound used in §5. The ground state is selected at s = -T.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology
open Gsqg.Weighted (Front H Pair both)
open Gsqg.WeightedBlock (Regime physical RealPair)
open Gsqg.WeightedProjection (coeff)
open Gsqg.ModeScale (eigenmode)
open Gsqg.GraphTerminal (modeJet modeJet_energy modeJet_eigen)
open Gsqg.GraphEnergy (generator iota iota_injective)
open Gsqg.GraphFront
open Gsqg.GraphSymmetry (reflect)
open Gsqg.GraphContinuity (Coeff Space)
open Gsqg.GraphEndpoint (Control)
open Gsqg.Dispersion (input)
open Gsqg.CriticalWindow (critical)
open Gsqg.CriticalBand (Thin)

namespace Gsqg.WaveAssembly

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {F : Front} {α s T Q m V d τ K G l U ρ N ε M f R : ℝ} {z : H F × H F}
    {ha : 0 < α} {h1 : α < 1} {C : Coeff ε M s 0} {Y X : ℝ → Pair F}
    {n : ℕ} {κ B : ℝ → ℝ}

section Eigenvector

variable {c D : ℝ} {P : WeightedBlock.Data}

/-- A lower bound on the first component from the phase normalization and
coercivity alone. This prevents loss in the C⁰ normalization at the edge
of the unstable band. -/
theorem first_lower (hb : WeightedBlock.Bounds F P d c D ε)
    (hz : RealPair F P τ z) : c * WeightedBlock.θ P ≤ ‖z.1‖^2 := by
  have hc := hb.hc
  have ht := WeightedBlock.θ_pos P
  have hk := WeightedBlock.K_lower F P hb z.2
  rw [Coercivity.form,hz.1.1,← inner_conj_symm,hz.1.2.2.1,map_one,Complex.one_re] at hk
  have hi := norm_inner_le_norm (𝕜 := ℂ) z.1 z.2
  rw [hz.1.2.2.1,norm_one] at hi
  calc
    _ ≤ c * WeightedBlock.θ P * (‖z.1‖ * ‖z.2‖)^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hi)
    _ = ‖z.1‖^2 * (c * WeightedBlock.θ P * ‖z.2‖^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hk

lemma iota_le (x : Space F n) : ‖iota F n x‖ ≤ ‖x‖ := by
  apply (mul_le_mul_iff_right₀ (show 0 < Real.sqrt 2 by positivity)).mp
  rw [← GraphEnergy.iota_norm,GraphEnergy.norm_embed]
  exact GraphEnergy.norm_le F n x

/-- The denominator in X₁ and c₊, with the C⁰ norm on the closed faces. -/
def normal (g : WaveCone.Frozen F ha h1 f τ K G z) :=
  ‖modeJet F 0 (Dispersion.regime ha h1 le_rfl f) g.pos g.eigen τ‖

theorem normal_eq (g : WaveCone.Frozen F ha h1 f τ K G z) :
    normal g = ‖VerticalJet.coord (both F) 0 0
      (modeJet F 0 (Dispersion.regime ha h1 le_rfl f) g.pos g.eigen τ)‖ := by
  rw [normal,VerticalJet.norm_eq_sum]
  simp

lemma normal_lower (g : WaveCone.Frozen F ha h1 f τ K G z) :
    ‖eigenmode F z τ Complex.I‖ ≤ normal g := by
  unfold normal
  rw [← modeJet_energy F 0 (Dispersion.regime ha h1 le_rfl f) g.pos g.eigen τ]
  exact iota_le _

theorem uniform_lower (ha : 0 < α) (h1 : α < 1) (hl : 0 < l) :
    ∃ m > 0, ∀ F, Thin α F → ∀ f ≥ l, ∀ τ K G z,
      ∀ g : WaveCone.Frozen F ha h1 f τ K G z, m ≤ normal g := by
  obtain ⟨c,D,hc,_,hu⟩ := WeightedBlock.uniform_bounds ha h1
  let k := min 1 (l^(1+α))
  have hk : 0 < k := lt_min zero_lt_one (Real.rpow_pos_of_pos hl _)
  refine ⟨Real.sqrt (c*k),by positivity,?_⟩
  intro F h f hf τ K G z g
  let r := Dispersion.regime ha h1 (le_refl 0) f
  have hθ : k ≤ WeightedBlock.θ (physical r) := by
    simp only [WeightedBlock.θ, WeightedBlock.low,physical,r,Dispersion.regime,
      ite_eq_left (hl.trans_le hf),zero_add]
    exact min_le_min le_rfl (Real.rpow_le_rpow hl.le hf (by positivity))
  have hv := first_lower (hu F (h.small ha h1) r rfl) g.eigen
  apply le_trans _ (normal_lower g)
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  rw [ModeScale.eigenmode_sq Complex.norm_I]
  exact ((mul_le_mul_of_nonneg_left hθ hc.le).trans hv).trans
    (le_add_of_nonneg_right (by positivity))

/-- The profile e₊ is oriented by the canonical physical real pair. -/
def seed (g : WaveCone.Frozen F ha h1 f τ K G z) (n : ℕ) : Space F n :=
  (normal g)⁻¹ • modeJet F n (Dispersion.regime ha h1 le_rfl f) g.pos g.eigen τ

lemma seed_image (g : WaveCone.Frozen F ha h1 f τ K G z) (n : ℕ) :
    iota F n (seed g n) = (normal g)⁻¹ • eigenmode F z τ Complex.I := by
  unfold seed
  exact (((iota F n).restrictScalars ℝ).map_smul _ _).trans
    (congrArg (fun x : Pair F => (normal g)⁻¹ • x)
      (modeJet_energy F n (Dispersion.regime ha h1 le_rfl f) g.pos g.eigen τ))

theorem seed_norm (g : WaveCone.Frozen F ha h1 f τ K G z) (hn : 0 < normal g) :
    ‖seed g 0‖ = 1 := by
  rw [seed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  exact inv_mul_cancel₀ hn.ne'

theorem seed_lower (g : WaveCone.Frozen F ha h1 f τ K G z) (n : ℕ) :
    lower F (Nat.zero_le n) (seed g n) = seed g 0 := by
  apply iota_injective F 0
  rw [JetCompact.iota_lower,seed_image,seed_image]

theorem seed_energy (g : WaveCone.Frozen F ha h1 f τ K G z) (hf : 0 < f) (n : ℕ) :
    generator F ha h1 f 0 (iota F n (seed g n)) = (f * τ) • iota F n (seed g n) := by
  have he := WeightedGroup.mode_eigen F (input ha h1 le_rfl f) g.eigen
  have hk : (input ha h1 le_rfl f).κ = f := ite_eq_left hf
  rw [hk] at he
  have hc : generator F ha h1 f 0 (eigenmode F z τ Complex.I) =
      (f * τ) • eigenmode F z τ Complex.I := by
    rw [EvolutionDifference.generator_input F ha h1 hf (le_refl 0),
      RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]
    exact he
  rw [seed_image,map_smul,hc,smul_comm]

lemma direction_bound (g : WaveCone.Frozen F ha h1 f τ K G z) (hn : 0 < normal g) :
    ‖WaveCone.direction (normal g) (eigenmode F z τ Complex.I)‖ ≤ 1 := by
  rw [WaveCone.direction,norm_neg,← seed_image g 0]
  exact (iota_le _).trans_eq (seed_norm g hn)

theorem seed_bound (g : WaveCone.Frozen F ha h1 f τ K G z) (hn : 0 < normal g)
    (hc : Control ha h1 F n Q) (hQ : 0 ≤ Q)
    (hneg : WeightedBlock.m F (input ha h1 le_rfl f) < 0) :
    ‖seed g n‖ ≤ Q := by
  let r := Dispersion.regime ha h1 (le_refl 0) f
  obtain ⟨x,hx,hl⟩ := hc.mode r rfl hneg τ g.pos z g.eigen τ
  have hx' := iota_injective F n (hx.trans (modeJet_energy F n r g.pos g.eigen τ).symm)
  rw [hx'] at hl
  rw [seed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  apply (inv_mul_le_iff₀ hn).mpr
  rw [mul_comm]
  exact hl.trans (mul_le_mul_of_nonneg_left (normal_lower g) hQ)

end Eigenvector

section FirstMode

/-- The two frequency sets of (ev:U). -/
def unstable (P : Exceptional.Parameters) := {k : ℝ | 0 < k ∧ P.h < P.σ k}
def positive (P : Exceptional.Parameters) := {k : ℝ | 0 < k ∧ P.κe ≤ P.stretchE * k}

/-- Step 1 with closures taken in ℝ, including a possible endpoint
of the final unstable band. -/
theorem away {P : Exceptional.Parameters} (h : Exceptional.Spectral P l) (hσ : 0 ≤ P.σ 1) :
    1 ∉ closure (unstable P) ∪ closure (positive P) := by
  have hu : ContinuousOn (fun k => P.σ k ^ 2) (Ici l) :=
    (continuousOn_const (c := (0:ℝ))).congr (fun x hx => by rw [h.above _ hx]; norm_num)
  have hc := h.continuous.union_of_isClosed hu isClosed_Icc isClosed_Ici
  have hs : Icc 0 l ∪ Ici l = Ici 0 := by
    ext x
    simp only [mem_union,mem_Icc,mem_Ici]
    exact ⟨fun h' => h'.elim And.left (fun q => h.band.le.trans q),
      fun q => (le_total x l).imp (And.intro q) id⟩
  rw [hs] at hc
  have hf := hc.continuousAt (Ici_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))
  have hlow : P.σ 1 ^ 2 < P.h ^ 2 := pow_lt_pow_left₀ h.at_one hσ (by norm_num)
  have high : ContinuousAt (fun k => P.stretchE * k) 1 :=
    continuousAt_const.mul continuousAt_id
  have hnear := high.eventually (gt_mem_nhds (show P.stretchE * 1 < P.κe by
    rw [mul_one]; exact h.before_crossing))
  rintro (h'|h')
  · obtain ⟨k,hk,hk'⟩ := ((mem_closure_iff_frequently.mp h').and_eventually
      (hf.eventually (gt_mem_nhds hlow))).exists
    exact (not_lt_of_ge (pow_le_pow_left₀ h.growth.le hk.2.le 2)) hk'
  · obtain ⟨k,hk,hk'⟩ := ((mem_closure_iff_frequently.mp h').and_eventually hnear).exists
    exact (not_lt_of_ge hk.2) hk'

end FirstMode

section Wave

open WaveCone (Frozen Prescribed)
open WaveDrift (initial cost)
open ModeGroundDerivative (Ground)

variable {D : ℕ}

/-- The solution space is the physical energy pair, with an early
ground-state normal and the zero-shear eigendirection. -/
structure Wave (g : Frozen F ha h1 f τ K G z) (C : Coeff ε M s 0)
    (T Q d ρ : ℝ) (Y X : ℝ → Pair F) : Prop where
  join : -T ∈ Icc s 0
  final : C.κ 0 = f
  negative : WeightedBlock.m F (physical (GraphEndpoint.freeze ha h1 C join)) < 0
  normalAt : ∃ v : H F, Ground F (GraphEndpoint.freeze ha h1 C join) v ∧
    GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t))
      0 s 0 (-T) (WithLp.toLp 2 (0,Complex.I • v)) Y
  prescribed : Prescribed (fun t => generator F ha h1 (C.κ t) (C.B t))
    s (initial (Y s)) z τ ρ (normal g) X
  unique : ∀ W, Prescribed (fun t => generator F ha h1 (C.κ t) (C.B t))
    s (initial (Y s)) z τ ρ (normal g) W → EqOn X W (Icc s 0)
  real : ∀ t ∈ Icc s 0, GraphSymmetry.RealForm F (X t)
  early : ∀ t ∈ Icc s (-T), ‖X t‖ ≤ Q^d * (ρ * Real.exp (f * τ * -T))
  late : ∀ t ∈ Icc (-T) 0, ‖X t - (ρ * Real.exp (f * τ * t)) • (-iota F 1 (seed g 1))‖ ≤
    Q^(-(1/4) : ℝ) * (ρ * Real.exp (f * τ * t))

variable {g : Frozen F ha h1 f τ K G z}

theorem Wave.strong (w : Wave g C T Q d ρ Y X) :
    GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0 s 0 s (X s) X := by
  obtain ⟨_,hx⟩ := w.prescribed.1
  exact ⟨hx.1,rfl,hx.2.2⟩

theorem Wave.trace (w : Wave g C T Q d ρ Y X)
    (h : EvolutionGrowth.Regime α Q s 0 D C.κ C.B)
    (hc : Control ha h1 F n Q) :
    ∃ x : Space F n, iota F n x = X s ∧ ‖x‖ ≤ GraphEndpoint.factor Q D n * ‖X s‖ := by
  obtain ⟨v,hv,hY⟩ := w.normalAt
  let r := GraphEndpoint.freeze ha h1 C w.join
  have ht := HyperplaneGrowth.ground_terminal F r hc.thin w.negative v hv.unit hv.eigen
  obtain ⟨x,hx,hb⟩ := (hc.ground r rfl w.negative).2 v hv
  have hy := h.solves_iff (hα := ha) (h1 := h1) (X := Y) |>.mp
    (show GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0
      s 0 0 (Y 0) Y from ⟨hY.1,rfl,hY.2.2⟩)
  have hr := Indefinite.restrict_solution _ le_rfl w.join.2 hy
  have hz : Y (-T) = WithLp.toLp 2 (0,Complex.I • v) := hY.2.1
  have hterm : HyperplaneGrowth.Terminal F ha h1 (C.κ (-T)) (C.B (-T)) (Y (-T)) :=
    hz.symm ▸ ht
  apply GraphTerminal.selected_graph h w.join hr hterm
    ⟨x, hx.trans hz.symm, hb.trans_eq (by rw [hz])⟩ hc.threshold
  obtain ⟨a,ha'⟩ := w.prescribed.1
  intro _
  refine ⟨(a:ℂ) * Complex.I,?_⟩
  rw [ha'.2.1,initial,RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal,smul_smul]

theorem Wave.auxiliary_unique (w : Wave g C T Q d ρ Y X)
    {Q' : ℝ} (hc : Control ha h1 F n Q') {V : ℝ → Pair F} {v : H F}
    (hv : Ground F (GraphEndpoint.freeze ha h1 C w.join) v)
    (hV : GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0
      s (-T) (-T) (WithLp.toLp 2 (0,Complex.I • v)) V) :
    EqOn Y V (Icc s (-T)) := by
  obtain ⟨u,hu,hY⟩ := w.normalAt
  have he := (hc.ground _ rfl w.negative).1.unique hu hv
  subst u
  have hsr : Icc s (-T) ⊆ Icc s 0 := Icc_subset_Icc le_rfl w.join.2
  have hY' : GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0
      s (-T) (-T) (WithLp.toLp 2 (0,Complex.I • v)) Y := by
    refine ⟨hY.1.mono ?_,hY.2.1,?_⟩
    · rw [uIcc_of_le w.join.1,uIcc_of_le (w.join.1.trans w.join.2)]
      exact hsr
    · filter_upwards [hY.2.2] with t ht hr using ht (hsr hr)
  have hA := GraphEnergy.generator_continuousOn F ha h1 C.positiveκ C.contκ C.nonnegativeB C.contB
  obtain ⟨_,_,hu⟩ := GraphExistence.strong_exists_unique (hA.mono hsr)
    (g := 0) intervalIntegrable_const (right_mem_Icc.mpr w.join.1)
    (WithLp.toLp 2 (0,Complex.I • v))
  exact (hu Y hY').symm.trans (hu V hV)

/-- Identify the continuous-dependence representative of Lemma 4.8
with the wave of Proposition 4.6. This proves its denominator is nonzero. -/
theorem Wave.raw (w : Wave g C T Q d ρ Y X)
    {Q' : ℝ} (hc : Control ha h1 F n Q') (hr : 0 < ρ) (hn : 0 < normal g)
    {x : Space F n} {v : H F}
    (hv : Ground F (GraphEndpoint.freeze ha h1 C w.join) v)
    (hx : iota F n x = WithLp.toLp 2 (0,Complex.I • v)) :
    let U := GraphContinuity.rawWave ha h1 C w.join x
    let q := WaveCone.cPlus F z τ
    let a := q (iota F n (U 0))
    a ≠ 0 ∧ EqOn X (fun t => ((-ρ / normal g) / a) • iota F n (U t)) (Icc s 0) := by
  intro U q a
  let V := GraphContinuity.auxiliary ha h1 C w.join x
  let A := fun t => generator F ha h1 (C.κ t) (C.B t)
  have hV : GraphExistence.Solves A 0 s (-T) (-T) (WithLp.toLp 2 (0,Complex.I • v))
      (fun t => iota F n (V t)) := by
    have he := GraphContinuity.solve_energy ha h1 (C.until w.join.2) (N := fun _ => 0)
      intervalIntegrable_const (right_mem_Icc.mpr w.join.1) x
    have hz : GraphEnergy.source F n (C.until w.join.2).κ (fun _ => 0) = 0 := by
      funext t
      simp [GraphEnergy.source]
    rw [hz,hx] at he
    exact he
  have heq : Y s = iota F n (V s) := w.auxiliary_unique hc hv hV (left_mem_Icc.mpr w.join.1)
  have hs := left_mem_Icc.mpr (w.join.1.trans w.join.2)
  have hU : GraphExistence.Solves A 0 s 0 s (initial (Y s)) (fun t => iota F n (U t)) := by
    have h := GraphContinuity.solve_energy ha h1 C (N := fun _ => 0) intervalIntegrable_const
      hs (GraphContinuity.waveMap F n (V s))
    have hz : GraphEnergy.source F n C.κ (fun _ => 0) = 0 := by
      funext t
      simp [GraphEnergy.source]
    rw [hz,GraphContinuity.waveMap_apply,← heq] at h
    exact h
  obtain ⟨c,hc'⟩ := w.prescribed.1
  have hA := GraphEnergy.generator_continuousOn F ha h1 C.positiveκ C.contκ C.nonnegativeB C.contB
  obtain ⟨_,_,hu⟩ := GraphExistence.strong_exists_unique hA (g := 0) intervalIntegrable_const
    hs (c • initial (Y s))
  have he := (hu X hc').symm.trans (hu _ (WaveCone.rescale hU c))
  have ha' : c * a = -ρ / normal g := by
    apply Eq.trans _ (show q (X 0) = -ρ / normal g from congrArg Complex.re w.prescribed.2)
    rw [he (right_mem_Icc.mpr hs.2),map_smul]
    rfl
  have hn' : a ≠ 0 := right_ne_zero_of_mul
    (ha'.trans_ne (div_ne_zero (neg_ne_zero.mpr hr.ne') hn.ne'))
  exact ⟨hn',by rw [← (eq_div_iff hn').mpr ha']; exact he⟩

end Wave

section Strip

open EvolutionPhysical (Slab)
open WaveCone (Frozen)
open StripWave (mu terminal amplitude)
variable {D : ℕ} {L Λ : ℝ}

theorem direction_lower (g : Frozen F ha h1 f τ K G z) (hn : 0 < normal g)
    (hc : Control ha h1 F 0 V) (hV : 0 < V)
    (hneg : WeightedBlock.m F (input ha h1 le_rfl f) < 0) :
    V⁻¹ ≤ ‖WaveCone.direction (normal g) (eigenmode F z τ Complex.I)‖ := by
  let r := Dispersion.regime ha h1 (le_refl 0) f
  obtain ⟨x,hx,hl⟩ := hc.mode r rfl hneg τ g.pos z g.eigen τ
  have hx' := iota_injective F 0 (hx.trans (modeJet_energy F 0 r g.pos g.eigen τ).symm)
  rw [hx'] at hl
  rw [WaveCone.direction,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    le_inv_mul_iff₀ hn,← div_eq_mul_inv,div_le_iff₀ hV,mul_comm]
  exact hl

def traceCost (D : ℕ) : ℝ := ↑((EvolutionGrowth.exponent D + 3) * (12*(1+1)) : ℕ)

theorem path (w : Slab s T Q Λ f κ B)
    (h : EvolutionGrowth.Regime α Q s 0 D κ B) (hl : 0 < l) (hf : f ∈ Icc l U) :
    WaveCone.Path (GraphEndpoint.coefficients h) l U T Q := by
  refine ⟨w.start.le,w.time,one_le_two.trans h.q,hl,?_,?_,?_⟩
  · change κ 0 ∈ Icc l U
    rwa [w.final]
  · exact fun _ ht => w.anti (Icc_subset_Icc_left w.start.le ht)
      (right_mem_Icc.mpr w.start_neg.le) ht.2
  · intro t ht
    change |κ t - κ 0| + B t ≤ _
    rw [w.final]
    exact w.late t ht

/-- The same solution and the same frozen eigenmode supply every
wave hypothesis of the varying strip estimate. -/
theorem Wave.strip {g : Frozen F ha h1 f (mu L) K G z}
    (w : Slab s T Q Λ f κ B) (h : EvolutionGrowth.Regime α Q s 0 D κ B)
    (wv : Wave g (GraphEndpoint.coefficients h) T Q d (terminal L) Y X)
    (hg : Control ha h1 F 1 Q) (hv : Control ha h1 F 1 V) (hV : 0 ≤ V)
    (hf : f ∈ Icc l U) (hn : 0 < normal g)
    (hneg : WeightedBlock.m F (input ha h1 le_rfl f) < 0) :
    ∃ x, StripWave.Evolution F ha h1 Λ d (traceCost D) V l U Q L T s f κ B x (seed g 1) X := by
  obtain ⟨x,hx,hb⟩ := wv.trace h hg
  have hupper := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
    w.lipB.choose_spec.continuousOn w.derivative
  have he : FirstScale.growth f L = f * mu L := div_eq_mul_inv _ _
  refine ⟨x,w.join.1,(neg_le_abs s).trans w.duration,hf,?_,w.nonnegative,
    w.lip.choose_spec.continuousOn,w.lipB.choose_spec.continuousOn,?_,?_,?_,
    seed_bound g hn hv hV hneg,?_,?_,?_,?_⟩
  · exact fun _ ht => w.final.symm.trans_le (w.anti ht (right_mem_Icc.mpr h.ab) ht.2)
  · exact fun _ ht => hupper _ (Icc_subset_Icc_right w.join.2 ht)
  · exact fun _ ht => w.late _ (w.join_late ht)
  · rw [he]
    exact seed_energy g w.frequency 1
  · rw [traceCost,Real.rpow_natCast]
    exact hb
  · rw [hx]
    exact wv.strong
  · simp only [amplitude,he]
    exact wv.early
  · simp only [amplitude,he]
    exact wv.late

end Strip

section Assembly

open EvolutionPhysical (Slab)
open WaveCone (Frozen)
open WaveDrift (cost)

/-- Feed exactly the same group, vector and projection estimates to both
halves of the proof. -/
theorem freeze (c : WaveControl.Control F (input ha h1 le_rfl f) z τ K) :
    ∃ G : ℝ, Frozen F ha h1 f τ K G z := by
  obtain ⟨G,_,hg,hp⟩ := c.group
  exact ⟨G,c.positive,c.mode,hg,hp,c.functional,c.vector⟩

set_option maxHeartbeats 1300000 in
/-- Finite-scale assembly. The error over [−2T,0] comes directly from
the shearing path and the two frozen estimates use the same mode. -/
theorem finite {D : ℕ} {Λ : ℝ}
    (w : Slab s T Q Λ f κ B) (h : EvolutionGrowth.Regime α Q s 0 D κ B)
    (hf : Thin α F) (hl : 0 < l) (hfreq : f ∈ Icc l U)
    (hcross : κ (-T) < critical ha h1 hf (B (-T)))
    (c : WaveControl.Control F (input ha h1 le_rfl f) z τ K)
    (g : Frozen F ha h1 f τ K G z)
    (hK : K ≤ R) (hR : 1 ≤ R) (hp : K * WaveCone.perturb α l U ≤ R)
    (small : 4*K^3 * (WaveCone.perturb α l U * Q^(-(1/2) : ℝ)) * T ≤ 1)
    (hsmall : 2*K ≤ Q)
    (hth : WaveCone.Threshold T (f*τ) Q R (cost D 1) m 1)
    (hm : 0 < m) (hn : m ≤ normal g) (hρ : 0 < ρ) :
    ∃ Y X, Wave g (GraphEndpoint.coefficients h) T Q (cost D 1 + 1) ρ Y X := by
  have heq := w.final
  subst f
  let C := GraphEndpoint.coefficients h
  have hw := path w h hl hfreq
  let A := fun t => generator F ha h1 (κ t) (B t)
  let r := GraphEndpoint.freeze ha h1 C w.join
  have hA : ContinuousOn A (Icc s 0) := GraphEnergy.generator_continuousOn F ha h1 h.pos
    C.contκ h.B_nonneg C.contB
  obtain ⟨hneg,v,hv,Y,X,hY,_,hX,_,hc,hy,_⟩ := WaveDrift.ground ha h1 hf h w.join hcross
  have hδ : 0 ≤ WaveCone.perturb α l U * Q^(-(1/2) : ℝ) := by
    have hd := EvolutionDifference.interval_cost_pos h1 hl
      (hl.le.trans (hfreq.1.trans hfreq.2))
    exact mul_nonneg hd.le (Real.rpow_nonneg (zero_le_two.trans h.q) _)
  have htwo := c.step_two (r := r) (A := A) (Q := Q) hA hY hf hneg hv
    w.start.le w.time hδ (hw.error F ha h1) small hsmall
  have hk : (input ha h1 le_rfl (κ 0)).κ = κ 0 := ite_eq_left w.final_pos
  rw [hk] at htwo
  obtain ⟨hD,hy₀,hu,hb,he⟩ := hc.step_three hw.large w.start.le w.time htwo
  have hi := GraphSymmetry.wave_fixed F (hy s (left_mem_Icc.mpr h.ab))
  obtain ⟨_,hsol,huniq,hreal,hearly,hlate⟩ :=
    hw.wave g hK hR hp hi hX ⟨hD,hy₀,hu,hb⟩ he hth hρ hm hn
      (direction_bound g (hm.trans_le hn))
  let θ := WaveCone.normalizer ρ (normal g) (WaveCone.cPlus F z τ (X 0))
  refine ⟨Y,fun t => θ • X t,w.join,rfl,hneg,⟨v,hv,hY⟩,hsol,huniq,
    fun t ht => (GraphSymmetry.fixed_iff F _).mp (hreal t ht),hearly,?_⟩
  rw [seed_image]
  exact hlate

end Assembly

section Scales

open EvolutionPhysical (Slab threshold)
open WaveCone (Frozen)
open WaveDrift (cost)
open StripWave (mu terminal)
open EvolutionFrozen (scaleQ shearCap)
open EvolutionSelected (degree)
open Dispersion (modes physicalSquare)

variable {L Λ c₀ W : ℝ}

/-- Physical selection tests at the two endpoints. -/
def tests (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (L Λ f T : ℝ)
    (κ B : ℝ → ℝ) (hb : 0 < B 0) :=
  Exceptional.frozen (Band.growth (critical ha h1 hf (B 0))
    (physicalSquare ha h1 hb.le F)) (scaleQ L ^ (-EvolutionSelected.cutoff α Λ))
      (mu L) f (κ (-T)) (critical ha h1 hf (B (-T)))

def pair (F : Front) (ha : 0 < α) (h1 : α < 1) (f : ℝ) :=
  modes F (input ha h1 le_rfl f)

/-- The early exponent depends only on α and CΛ. -/
def earlyCost (α Λ : ℝ) := cost (degree α Λ) 1 + 1

/-- Prop. 4.6 together with precisely the energy assumptions of Lemma 5.6.
The spectral data and normalized direction are shared by all paths. -/
def AtScale (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (L c₀ Λ f l U m V W : ℝ) : Prop :=
  let T := c₀ * L / (f * mu L)
  let Q := scaleQ L
  let D := degree α Λ
  ∃ K G, ∃ g : Frozen F ha h1 f (mu L) K G (pair F ha h1 f),
    m ≤ normal g ∧ ‖seed g 0‖ = 1 ∧
    ‖WaveCone.direction (normal g) (eigenmode F (pair F ha h1 f) (mu L) Complex.I)‖
      ∈ Icc W⁻¹ 1 ∧
    ∀ s κ B, Slab s T Q Λ f κ B → ∀ hb : 0 < B 0,
      let P := tests ha h1 hf L Λ f T κ B hb
      Exceptional.Spectral P (critical ha h1 hf (B 0) / f) ∧
      1 ∉ closure (unstable P) ∪ closure (positive P) ∧
      P.branch 1 = .terminalEarly ∧
      ∃ h : EvolutionGrowth.Regime α Q s 0 D κ B,
      ∃ Y X, Wave g (GraphEndpoint.coefficients h) T Q (earlyCost α Λ) (terminal L) Y X ∧
        ∃ x, StripWave.Evolution F ha h1 Λ (earlyCost α Λ) (traceCost D) V l U Q L T s f
          κ B x (seed g 1) X

theorem tests_nonneg (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (hf' : 0 < f)
    (L Λ T : ℝ) (κ B : ℝ → ℝ) (hb : 0 < B 0) :
    0 ≤ (tests ha h1 hf L Λ f T κ B hb).σ 1 := by
  simp only [tests,Exceptional.frozen,Band.growth,mul_one]
  exact mul_nonneg hf'.le (by unfold Band.rate; split <;> positivity)

set_option maxHeartbeats 1200000 in
theorem sufficient (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (hl : 0 < l)
    (hfreq : f ∈ Ico l (critical ha h1 hf 0)) (hU : f ≤ U)
    (hL : 0 < L) (hQ : threshold α l ≤ scaleQ L)
    (hg : Control ha h1 F 1 (scaleQ L)) (hv : Control ha h1 F 1 V) (hV : 0 < V)
    (hw : Control ha h1 F 0 W) (hW : 0 < W)
    (c : WaveControl.Control F (input ha h1 le_rfl f) (pair F ha h1 f) (mu L) K)
    (hm : 0 < m) (hn : ∀ G, ∀ g : Frozen F ha h1 f (mu L) K G (pair F ha h1 f), m ≤ normal g)
    (hK : K ≤ R) (hR : 1 ≤ R) (hp : K * WaveCone.perturb α l U ≤ R)
    (hsmall : 2*K ≤ scaleQ L)
    (small : 4*K^3 * (WaveCone.perturb α l U * shearCap L) * (c₀ * L / (f * mu L)) ≤ 1)
    (hth : WaveCone.Threshold (c₀ * L / (f * mu L)) (f*mu L) (scaleQ L) R
      (cost (degree α Λ) 1) m 1)
    (hspec : ∀ le Be B k₁ : ℝ, ∀ hB : 0 < B, B ≤ Be → k₁ < 1 → f ≤ le →
      |le-f| + Be ≤ shearCap L →
      Exceptional.Spectral (Exceptional.frozen (Band.growth (critical ha h1 hf B)
        (physicalSquare ha h1 hB.le F)) k₁ (mu L) f le (critical ha h1 hf Be))
        (critical ha h1 hf B / f)) :
    AtScale ha h1 hf L c₀ Λ f l U m V W := by
  unfold AtScale
  intro T Q D
  have hf' := hl.trans_le hfreq.1
  have hneg : WeightedBlock.m F (input ha h1 le_rfl f) < 0 :=
    (CriticalWindow.critical_spec ha h1 hf le_rfl).left _ ⟨hf',hfreq.2⟩
  obtain ⟨G,g⟩ := freeze c
  have hn' := hm.trans_le (hn G g)
  refine ⟨K,G,g,hn G g, seed_norm g hn', ⟨direction_lower g hn' hw hW hneg,
    direction_bound g hn'⟩,?_⟩
  intro s κ B w hb P
  have h := WaveDrift.slab w hl hfreq.1 hQ
  have hk : Q ^ (-EvolutionSelected.cutoff α Λ) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two.trans_le h.q)
    apply neg_neg_of_pos
    unfold EvolutionSelected.cutoff
    linarith only [w.large,le_max_left (2*Λ+3) (Λ+3/α)]
  have hfinal := right_mem_Icc.mpr h.ab
  have hs : Exceptional.Spectral P (critical ha h1 hf (B 0) / f) :=
    hspec _ _ _ _ hb (w.antiB w.join hfinal w.join.2) hk
      (w.final.symm.trans_le (w.anti w.join hfinal w.join.2))
      (w.late _ (w.join_late (left_mem_Icc.mpr w.join.2)))
  have hρ : 0 < terminal L := by unfold terminal; positivity
  obtain ⟨Y,X,hwv⟩ := finite (ρ := terminal L) (Q := Q) (T := T) w h hf hl ⟨hfreq.1,hU⟩ hs.before_crossing
    c g hK hR hp small hsmall hth hm (hn G g) hρ
  exact ⟨hs,away hs (tests_nonneg ha h1 hf hf' _ _ _ _ _ hb),hs.first_branch,h,Y,X,hwv,
    hwv.strip w h hg hv hV.le ⟨hfreq.1,hU⟩ hn' hneg⟩

end Scales

section Uniform

open UniformSelection (Selection)
open EvolutionFrozen (scaleQ)
open EvolutionSelected (degree)
open WaveDrift (cost)

variable {k r b a A ψ t : ℝ}

set_option maxHeartbeats 1700000 in
/-- Proposition 4.6 for the actual upper root of Lemma 2.11. In particular
all sufficiently large scales work simultaneously for every strip path.
The thickness bound and the exponent in the early estimate precede the
choice of scale. The input B(0) > 0 records the positive codomain of the
paths in §4, which is essential in the strict comparison at mode one. -/
theorem wave (S : Selection ha h1 k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∃ m > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
      ∃ V W : ℝ, 0 < V ∧ 0 < W ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ : ℝ, ∀ᶠ L : ℝ in atTop,
        AtScale ha h1 hf L c₀ Λ ((S.data F (hF.trans hη) hf).frequency (StripWave.mu L))
          (3/4*t) U m V W := by
  let l := 3/4*t
  have hl : 0 < l := mul_pos (by norm_num) S.lower
  obtain ⟨δ,C₀,hδ,hC₀,hc'⟩ := WaveControl.uniform ha h1 hl
  obtain ⟨δ',hδ',hgraph⟩ := GraphEndpoint.uniform ha h1
  obtain ⟨m,hm,hn⟩ := uniform_lower ha h1 hl
  let η := min ψ (min δ δ')
  have hη : η ≤ ψ := min_le_left _ _
  refine ⟨η,lt_min S.slopes.thickness.1 (lt_min hδ hδ'),hη,m,hm,?_⟩
  intro F hF hf
  obtain ⟨hfc,hfg⟩ := le_min_iff.mp (hF.trans (min_le_right _ _))
  obtain ⟨V,hV,hv⟩ := hgraph F hfg 1
  obtain ⟨W,hW,hw⟩ := hgraph F hfg 0
  refine ⟨V,W,hV,hW,?_⟩
  intro c₀ hc₀ Λ
  have hd : 0 < WaveCone.perturb α l U :=
    EvolutionDifference.interval_cost_pos h1 hl S.upper.le
  have hμ : Tendsto (fun L : ℝ => (L^40)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40:ℕ) ≠ 0)).inv_tendsto_atTop
  have he := EvolutionPhysical.tendsto_scale
  have hg := WaveCone.uniform hc₀.1 hl hm (le_max_left 1 C₀) α U
    (cost (degree α Λ) 1) 1
  filter_upwards [eventually_gt_atTop 0, hμ.eventually (gt_mem_nhds S.cutoff_mem.1),
    S.exceptional_eventually, he.eventually_ge_atTop (EvolutionPhysical.threshold α l),
    he.eventually_ge_atTop V, WaveControl.eventual_small hC₀ hl hd.le, hg]
    with L hL hLμ hs hQ hV' hsmall hth
  let τ := StripWave.mu L
  have hτ : τ ∈ Ioc 0 (UniformSelection.cutoff r a) := ⟨by unfold τ StripWave.mu; positivity,hLμ.le⟩
  have hτ' : τ ∈ Ioc 0 1 := ⟨hτ.1,hτ.2.trans S.cutoff_mem.2⟩
  let f := (S.data F (hF.trans hη) hf).frequency τ
  obtain ⟨_,hfl,hfU,_,hi,hr,_⟩ := S.selected (hF.trans hη) hf τ hτ
  have hfreq : f ∈ Ico l (critical ha h1 hf 0) := ⟨hfl,hi.2⟩
  have hcontrol := hc' F hfc hf f hfreq τ hτ' hr
  have heq : C₀ / τ = C₀ * L^40 := by rw [div_eq_mul_inv,show τ = (L^40)⁻¹ from rfl,inv_inv]
  rw [heq] at hcontrol
  obtain ⟨hsmall',hsmall''⟩ := hsmall f hfl c₀ hc₀
  obtain ⟨hK,hR,hp,hth'⟩ := hth f hfl
  have hK' : C₀ * L^40 ≤ max 1 C₀ * L^40 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hp' := (mul_le_mul_of_nonneg_right hK' hd.le).trans hp
  exact sufficient ha h1 hf hl hfreq hfU hL hQ (hv _ hV') (hv _ le_rfl) hV
    (hw _ le_rfl) hW hcontrol hm (fun G g => hn F hf f hfl τ _ G _ g)
    (hK'.trans hK) hR hp' hsmall'' hsmall' hth' (hs F (hF.trans hη) hf)


/-- Non-vacuity. A single front can be made thinner than any extra
positive tolerance. At every sufficiently large scale a positive-shear
path satisfies the hypotheses and the conclusion applies to every such path. -/
theorem realized (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k r b a A ψ t U, ∃ S : Selection ha h1 k r b a A ψ t U,
      ∃ F : Front, F.ε ≤ δ ∧ ∃ hf : Thin α F, ∃ he : F.ε ≤ ψ,
      ∃ m V W : ℝ, 0 < m ∧ 0 < V ∧ 0 < W ∧
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ), ∀ᶠ L : ℝ in atTop,
        let Q := scaleQ L
        let f := (S.data F he hf).frequency (StripWave.mu L)
        let T := c₀ * L / (f * StripWave.mu L)
        AtScale ha h1 hf L c₀ Λ f (3/4*t) U m V W ∧
        EvolutionPhysical.Slab (-Q) T Q Λ f (fun _ => f) (fun s => (1-s)/Q^3) ∧
          ∀ s ∈ Icc (-Q) (0:ℝ), 0 < (1-s)/Q^3 := by
  obtain ⟨k,r,b,a,A,ψ,t,U,S⟩ := UniformSelection.selection ha h1
  obtain ⟨η,hη,_,m,hm,h⟩ := wave S
  obtain ⟨F,hF,hψ,hf⟩ := S.compatible_front (lt_min hδ hη)
  obtain ⟨V,W,hV,hW,hh⟩ := h F (hF.trans (min_le_right _ _)) hf
  refine ⟨k,r,b,a,A,ψ,t,U,S,F,hF.trans (min_le_left _ _),hf,hψ,m,V,W,hm,hV,hW,?_⟩
  intro c₀ hc₀ Λ hΛ
  have hw := EvolutionPhysical.eventually_slabs (ha := ha) (h1 := h1) (hf := hf) (S.data F hψ hf)
  filter_upwards [hh c₀ hc₀ Λ,hw] with L hwv hs
  exact ⟨hwv,hs c₀ hc₀ Λ hΛ⟩

end Uniform

end Gsqg.WaveAssembly
