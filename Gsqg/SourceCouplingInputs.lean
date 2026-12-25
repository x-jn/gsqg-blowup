module

public import Gsqg.SourceCouplingPrice
public import Gsqg.LateSourceParts
public import Gsqg.StripWaveAssembly

@[expose] public section

/-!
# Using the evolving two modes, full tail and slow graph in the sources

The time supremum in the wave estimates is taken at each mixed
frequency. It gives an envelope with the exact moving horizontal
derivative and radius, without interchanging the integral and supremum.
The resulting single graph supplies the base point in both the
linearized term and the quadratic remainder.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.SourceCouplingInputs

open Weighted (Front both)
open VerticalJet (Jet)
open GraphLinear (Data)
open Mixed (mixed)
open LateSpace (Params Space)
open SourceMajorant
open SourceCoupling
open SourceCouplingWindows (eps eps_pos lateTail W weight_pos Background direction)
open SourceCouplingPrice (Profiles Masses)
open SourceQuadraticWindows (Interval Physical)
open StripWaveAssembly (mass mode SourceReady)
open WaveVarying (modes base lateWeight loss)
open StripTimes (nextScale epsilon)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

abbrev Slice (F : Front) := Jet (both F) 1
abbrev FieldPath (F : Front) := ℝ → ℝ → Slice F

variable {F : Front} {p : Params} {P : Data (both F)} {I : Set ℝ}
  {lam shear a w : ℝ → ℝ} {u : FieldPath F} {z : ℝ → Slice F}
  {Z : ℕ → ℤ → Jet (both F) 2} {v : Slice F}
  {f N m M U V C Λ c₀ l : ℝ} {n₆ n₇ : ℕ}

structure Regular (p : Params) (u : FieldPath F) : Prop where
  meas : ∀ t ∈ Icc p.a 0, StronglyMeasurable (u t)
  cont : ∀ k, ContinuousOn (fun t => u t k) (Icc p.a 0)

theorem regular_modes (hz : ContinuousOn z (Icc p.a 0)) :
    Regular p (modes z) := by
  refine ⟨fun t _ => ?_,SourceCutoff.modes_continuous hz⟩
  apply ContinuousOn.stronglyMeasurable_of_countable_compl (s := ({1,-1} : Set ℝ)ᶜ)
  · refine (continuousOn_const (c := (0 : Slice F))).congr ?_
    intro k hk
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hk
    simp [modes,hk.1,hk.2]
  simp

theorem regular_mode (ht : StripWaveTail.Estimate p.L f N Z) :
    Regular p (mode p.L f Z) := by
  refine ⟨fun t _ => ?_,fun k => ?_⟩
  · apply ContinuousOn.stronglyMeasurable_of_countable_compl (s := (range Mixed.integers)ᶜ)
    · refine (continuousOn_const (c := (0 : Slice F))).congr ?_
      intro k hk
      have hn : k ∉ range Mixed.integers := hk
      simp only [mode,StripWave.waveMode,Mixed.assemble,dite_eq_right hn,Pi.zero_apply,map_zero]
    rw [compl_compl]
    exact countable_range _
  · exact (GraphFront.lower F (Nat.le_succ 1)).continuous.comp_continuousOn
      ((ht.continuous k).mono (fun _ h => h.2))

/-- Constants here divide the actual time-dependent weight, e.g. L²
times the *square* of the wave weight on the late window. -/
theorem normalize {c : ℝ} (hc : 0 < c)
    (h : mass I lam p.ρ a u ≤ ENNReal.ofReal (m*c)) :
    mass I lam p.ρ (fun t => c*a t) u ≤ ENNReal.ofReal m := by
  refine le_trans (b := ENNReal.ofReal c⁻¹ * mass I lam p.ρ a u) ?_
    ((mul_le_mul_right h _).trans_eq ?_)
  · rw [mass,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    simp only [ENNReal.mul_iSup]
    refine iSup_mono fun t => iSup_mono fun _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹)]
    exact le_of_eq (congrArg ENNReal.ofReal (by simp only [div_eq_mul_inv,mul_inv]; ring))
  · rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹),mul_left_comm,
      inv_mul_cancel₀ hc.ne',mul_one]

theorem restrict_mass (hi : I ⊆ Icc p.a 0) :
    mass I lam p.ρ a u ≤ mass (Icc p.a 0) lam p.ρ a u := by
  refine lintegral_mono fun k => iSup_mono fun t => iSup_le fun ht =>
    le_iSup_of_le (hi ht) le_rfl

structure Envelope (p : Params) (I : Set ℝ) (lam a : ℝ → ℝ) (u : FieldPath F)
    (m : ℝ) where
  profile : Profile
  bound : moment mixed profile ≤ ENNReal.ofReal m
  scaled : ∀ t ∈ I, Scaled mixed (p.ρ t) (KernelSeries.density (lam t) (u t))
    (ENNReal.ofReal (a t)) profile

def envelope (hi : I ⊆ Icc p.a 0) (hl : ContinuousOn lam (Icc p.a 0))
    (hp : ∀ t ∈ Icc p.a 0, 0 ≤ lam t)
    (hu : Regular p u) (ha : ∀ t ∈ I, 0 < a t)
    (h : mass I lam p.ρ a u ≤ ENNReal.ofReal m) : Envelope p I lam a u m := by
  let path : ℝ → C(I,Slice F) := fun k =>
    ⟨fun t => u t k,((hu.cont k).mono hi).domRestrict⟩
  have hc : Continuous (fun t : I => lam t) := (hl.mono hi).domRestrict
  let A := fun t : I => a t
  let R := fun t : I => p.ρ t
  refine ⟨supWeight A R (densityPath hc path),le_trans ?_ h,fun t ht => ?_⟩
  · refine lintegral_mono fun k => ?_
    simp only [supWeight,ENNReal.mul_iSup]
    refine iSup_le fun t => le_iSup_of_le (t:ℝ) (le_iSup_of_le t.property ?_)
    have hq := hp t (hi t.property)
    have hone : 1 + ‖k‖ₑ = ENNReal.ofReal (1 + |k|) := by
      rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one,← ofReal_norm,
        Real.norm_eq_abs]
    change (1 + ‖k‖ₑ) * (ENNReal.ofReal (‖u t k‖ * (1 + lam t * |k|)) *
      ENNReal.ofReal ((a t)⁻¹ * Real.exp (p.ρ t * |k|))) ≤ _
    rw [hone,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖u t k‖ * (1 + lam t * |k|)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + |k|)]
    exact le_of_eq (congrArg ENNReal.ofReal (by rw [div_eq_mul_inv]; ring))
  · exact density_scale (W := path) (R := R) (a := A) hc ⟨t,ht⟩
      (hp t (hi ht)) (fun s => hu.meas s (hi s.property)) (ha t ht)

theorem Envelope.mem (h : Envelope p I lam a u m) (hu : Regular p u)
    (s : Interval p) (hs : (s:ℝ) ∈ I) (hl : 0 ≤ lam s) :
    u s ∈ GraphLinearJet.space mixed (lam s) (both F) := by
  have hm := hu.meas s s.property
  have hg : AnalyticGraph.IsGraph mixed 1 (p.ρ s) (lam s) (u s) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [← KernelSeries.bracket_density hm.aestronglyMeasurable]
    exact (h.scaled s hs).mass.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.bound.trans_lt ENNReal.ofReal_lt_top))
  exact (GraphLinearJet.ofGraph (Background.Both.radius_nonneg p s) hl hg hm).property

/-- One scale of the wave theorem and the slow moment bound. The
constant M is independent of the strip width. -/
structure Stage (p : Params) (lam : ℝ → ℝ) (u : FieldPath F) (z : ℝ → Slice F)
    (Z : ℕ → ℤ → Jet (both F) 2) (v : Slice F) (f M U V C N Λ l : ℝ) : Prop where
  slow : Regular p u
  cost : mass (Icc p.a 0) lam p.ρ (fun _ => 1) u ≤ ENNReal.ofReal (M * epsilon l ^ 3)
  cont : ContinuousOn z (Icc p.a 0)
  tail : StripWaveTail.Estimate p.L f N Z
  wave : SourceReady p.a p.T p.Q p.L f Λ U C V N (epsilon l) lam z v Z
  six : C + Λ + 2 ≤ (p.n₆:ℝ)
  growth : p.h = FirstScale.growth f p.L
  radius : p.ρ = StripLinearHigh.analytic p.Q p.T f

def mainSize (U V : ℝ) := max 1 (loss U*(1+V))
def tailSize (U N : ℝ) := max 1 ((1+U)*N)
def size (M U V N : ℝ) := max M 0 + mainSize U V + tailSize U N

structure Packet (p : Params) (lam : ℝ → ℝ) (u : FieldPath F) (z : ℝ → Slice F)
    (Z : ℕ → ℤ → Jet (both F) 2) (f M U V N : ℝ) where
  pos : ∀ t ∈ Icc p.a 0, 0 ≤ lam t
  cont : ContinuousOn lam (Icc p.a 0)
  slow : Regular p u
  main : Regular p (modes z)
  tail : Regular p (mode p.L f Z)
  slow₀ : Envelope p (Icc p.a 0) lam (fun _ => (eps p)^3) u (max M 0)
  main₀ : Envelope p (Icc p.a (-p.T)) lam (fun _ => p.ω) (modes z) (mainSize U V)
  main₁ : Envelope p (Icc (-p.T) 0) lam (W p) (modes z) (mainSize U V)
  tail₀ : Envelope p (Icc p.a (-p.T)) lam (fun _ => eps p*p.ω) (mode p.L f Z) (tailSize U N)
  tail₁ : Envelope p (Icc (-p.T) 0) lam (lateTail p) (mode p.L f Z) (tailSize U N)

def packet (hL : p.L = nextScale l) (y : Physical p c₀ f Λ n₆ n₇ lam shear)
    (x : Stage p lam u z Z v f M U V C N Λ l) : Packet p lam u z Z f M U V N := by
  have hx := x.wave p.n₆ x.six
  have hm₀ := hx.1
  have hm₁ := hx.2.1
  have ht₀ := hx.2.2.1
  have ht₁ := hx.2.2.2.1
  have hω : base p.Q p.n₆ p.L f p.T = p.ω := by
    rw [p.w.endpoint,base,Real.rpow_natCast,x.growth,y.amplitude]
    rfl
  have hw : lateWeight p.Q p.n₆ p.L f p.T = W p := by
    funext s
    rw [lateWeight,hω,W,x.growth,y.amplitude]
    rfl
  rw [← x.radius,hω] at hm₀ ht₀
  rw [← x.radius,hw] at hm₁ ht₁
  have he : eps p = epsilon l := by rw [eps,hL,SourceCutoff.tiny_sq]
  have h₀ : Icc p.a (-p.T) ⊆ Icc p.a 0 := Icc_subset_Icc le_rfl y.slab.join.2
  have h₁ : Icc (-p.T) 0 ⊆ Icc p.a 0 := Icc_subset_Icc y.slab.join.1 le_rfl
  have hp : ∀ t ∈ Icc p.a 0, 0 ≤ lam t :=
    fun t ht => (SourceQuadraticWindows.positive y.slab ⟨t,ht⟩).le
  have hl := y.slab.lip.choose_spec.continuousOn
  have hm := regular_modes x.cont
  have ht := regular_mode x.tail
  have H := eps_pos p
  have L := zero_lt_one.trans_le p.hL
  refine ⟨hp,hl,x.slow,hm,ht,
    envelope Subset.rfl hl hp x.slow (fun _ _ => by positivity) ?_,
    envelope h₀ hl hp hm (fun _ _ => p.w.omega) ?_,
    envelope h₁ hl hp hm (fun t _ => weight_pos p t) ?_,
    envelope h₀ hl hp ht (fun _ _ => mul_pos H p.w.omega) ?_,
    envelope h₁ hl hp ht (fun t _ => mul_pos (pow_pos L _) (pow_pos (weight_pos p t) _)) ?_⟩
  · have hh : mass (Icc p.a 0) lam p.ρ (fun _ => 1) u ≤
        ENNReal.ofReal (max M 0 * (eps p)^3) := by
      refine x.cost.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    simpa only [mul_one] using normalize (by positivity : 0 < (eps p)^3) hh
  · exact hm₀.trans (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
  · exact hm₁.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · refine normalize (a := fun _ => p.ω) H (ht₀.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← he]
    exact le_mul_of_one_le_left H.le (le_max_left _ _)
  · exact normalize (a := fun t => W p t ^ 2) (pow_pos L 2)
      (ht₁.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))))

namespace Packet
variable (x : Packet p lam u z Z f M U V N)

def background (P : Data (both F)) : Background p P where
  l := fun s => lam s
  main := fun s => modes z s
  tail := fun s => mode p.L f Z s
  pair := {
    nonneg := fun s => x.pos s s.property
    scale := x.cont.domRestrict
    x := fun s => ⟨u s, x.slow₀.mem x.slow s s.property (x.pos s s.property)⟩
    z := fun s => ⟨modes z s + mode p.L f Z s, by
      have hp := x.pos s s.property
      rcases le_total (s:ℝ) (-p.T) with h|h
      · have hs : (s:ℝ) ∈ Icc p.a (-p.T) := ⟨s.property.1,h⟩
        exact Submodule.add_mem _ (x.main₀.mem x.main s hs hp) (x.tail₀.mem x.tail s hs hp)
      · have hs : (s:ℝ) ∈ Icc (-p.T) 0 := ⟨h,s.property.2⟩
        exact Submodule.add_mem _ (x.main₁.mem x.main s hs hp) (x.tail₁.mem x.tail s hs hp)⟩
    hx := fun k => (x.slow.cont k).domRestrict
    hz := fun k => (x.main.cont k).domRestrict.add (x.tail.cont k).domRestrict
  }
  wave _ := rfl

def profiles (P : Data (both F)) {w t : ℝ → ℝ} (hi : I ⊆ Icc p.a 0)
    (hI : I.Nonempty)
    (a : Envelope p I lam w (modes z) (mainSize U V))
    (b : Envelope p I lam t (mode p.L f Z) (tailSize U N)) :
    Profiles (x.background P) (size M U V N) I w t where
  slow := x.slow₀.profile
  main := a.profile
  tail := b.profile
  inputs := fun s hs =>
    ⟨x.slow.meas s s.property,x.main.meas s s.property,x.tail.meas s s.property,
      x.slow₀.scaled s s.property,a.scaled s hs,b.scaled s hs,
      fun k h₁ h₂ => by simp [background,modes,h₁,h₂]⟩
  mass := by
    obtain ⟨s,hs⟩ := hI
    have h₀ := (x.slow₀.scaled s (hi hs)).right
    have h₁ := (a.scaled s hs).right
    have hM := le_max_right M 0
    have hA : 0 ≤ mainSize U V := zero_le_one.trans (le_max_left _ _)
    have hB : 0 ≤ tailSize U N := zero_le_one.trans (le_max_left _ _)
    rw [moment_add (h₀.add h₁),moment_add h₀,size,ENNReal.ofReal_add (add_nonneg hM hA) hB,
      ENNReal.ofReal_add hM hA]
    exact add_le_add (add_le_add x.slow₀.bound a.bound) b.bound

def masses (P : Data (both F)) (hj : -p.T ∈ Icc p.a 0) :
    Masses (x.background P) (size M U V N) where
  early := x.profiles P (Icc_subset_Icc le_rfl hj.2) ⟨_,hj.1,le_rfl⟩ x.main₀ x.tail₀
  late := x.profiles P (Icc_subset_Icc hj.1 le_rfl) ⟨_,le_rfl,hj.2⟩ x.main₁ x.tail₁

end Packet

open LateSourceAggregate (Leading Remainder Residual)
open SourceCouplingWindows.Background.Both (MixedPath rhs)
open SourceCouplingPrice (Rates bound)
open SourceQuadraticWindows (Coeff source residual)
open LateContraction (ball)

def Packet.quadratic (x : Packet p lam u z Z f M U V N)
    (P : Data (both F)) (hj : -p.T ∈ Icc p.a 0) (r : Rates p Λ (size M U V N) 0) :
    SourceQuadraticWindows.Background F p lam where
  x := ((x.background P).tangent 0).x
  cont := ((x.background P).tangent 0).hx
  small := by
    let d := x.masses P hj
    let b := d.windows r hj
    refine ⟨b.background,(moment_zero_bound b.measurable).trans
      (b.moment_eq.le.trans (d.small r hj)),fun s => ?_⟩
    exact b.sum 0 s

/-- The quadratic remainder and the derivative are evaluated at
exactly the same point, before the direction is added. -/
theorem Packet.quadratic_eq (x : Packet p lam u z Z f M U V N)
    (P : Data (both F)) (hj : -p.T ∈ Icc p.a 0) (r : Rates p Λ (size M U V N) 0)
    (s : Interval p) :
    ((x.quadratic P hj r).x s).val = u s + modes z s + mode p.L f Z s :=
  (x.background P).tangent_sum 0 s

/-- All three source terms on the same physical slab. The slowly
varying and wave coefficients in the packet are the original inputs. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {u : FieldPath F} {z : ℝ → Slice F} {Z : ℕ → ℤ → Jet (both F) 2}
        {v : Slice F} {C : ℝ} (h : Stage p lam u z Z v f M U V C N Λ l),
        let e := packet hL y h
        let d := e.background P
        (∃ b, MixedPath d b ∧ Residual p lam (rhs b)) ∧
        (∀ g j : Space F p, ‖g‖ ≤ ball p.Q → ‖j‖ ≤ ball p.Q →
          ∃ b, Represents mixed (d.tangent (g-j)).diff b ∧
            Leading p lam (rhs b) (2*bound P₀ (size M U V N)) ‖g-j‖ (direction (g-j))) ∧
        (∃ r : Rates p Λ (size M U V N) 0,
          ∀ g j : Space F p, ‖g‖ ≤ ball p.Q → ‖j‖ ≤ ball p.Q →
          ∃ b : Coeff F p, Represents mixed
            (residual y.slab P (e.quadratic P y.slab.join r) g j) b ∧
            Remainder p lam (source b) ‖g-j‖) := by
  let m := size M U V N
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (SourceCouplingPrice.rates hc n₆ n₇ Λ m 0),
    SourceCouplingPrice.actual hc n₆ n₇ Λ B P₀ hp m,
    LateSourceParts.uniform_quadratic hc n₆ n₇ Λ P₀ hlo B] with l hr hb hq
  intro p hL f hf lam shear y P hα hc' hε hP u z Z v C h e d
  have hj := y.slab.join
  have r := hr hL y
  obtain ⟨h₄,h₁⟩ := hb hL hf.2 y P hα hc' hε hP d (fun _ => rfl) (e.masses P hj)
  exact ⟨h₄,h₁,r,hq hL hf y P hα hc' hP (e.quadratic P hj r)⟩

end Gsqg.SourceCouplingInputs
