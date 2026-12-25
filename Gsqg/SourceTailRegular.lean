module

public import Gsqg.SourceTailWindows
public import Gsqg.SourceLinearReflection
public import Gsqg.LateSelection
public import Gsqg.LateMirror
public import Gsqg.LateSpace
public import Gsqg.GraphMeasurable

@[expose] public section

/-!
# Signed sources for the two wave residuals

Conjugation and central reflection are separate operations. Before the
horizontal derivative, negative reflection across the faces reverses
the sign of the potential. Reflection of all entries of an arity tuple
preserves the cutoff and reverses its total frequency.
-/
noncomputable section
namespace Gsqg.SourceTailRegular

open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
open Weighted (Front both)
open GraphNegative (jet)
open WaveSymmetry (sigma)
open WaveKernel (value integrand)
open SourceTail (J Operators low)
open SourceTailWindows (mixed)
open Multilinear (strip)

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {F : Front} {α f d L a Q T C N K G : ℝ} {n : ℕ}

def mirror (F : Front) : J F 1 →L[ℝ] J F 1 :=
  ⟨(sigma F 1).restrictScalars ℝ,LateSpace.sigma_cont F⟩

lemma mirror_apply (u : J F 1) : mirror F u = sigma F 1 u := rfl

structure Odd (x : ℤ → J F 1) : Prop where
  real : ∀ k, jet (both F) 1 (x (-k)) = x k
  central : ∀ k, mirror F (x (-k)) = x k

structure Even (x : ℤ → J F 1) : Prop where
  real : ∀ k, jet (both F) 1 (x (-k)) = x k
  central : ∀ k, mirror F (x (-k)) = -x k

variable {x y : ℤ → J F 1}

theorem Odd.add (hx : Odd x) (hy : Odd y) : Odd (x+y) := by
  constructor <;> intro k <;> simp only [Pi.add_apply,map_add,hx.real,hy.real,hx.central,hy.central]

theorem Even.sub (hx : Even x) (hy : Even y) : Even (x-y) := by
  constructor
  · intro k
    rw [Pi.sub_apply,map_sub,hx.real,hy.real,Pi.sub_apply]
  intro k
  rw [Pi.sub_apply,map_sub,hx.central,hy.central,Pi.sub_apply]
  abel

theorem Even.smul (hx : Even x) (r : ℝ) : Even (r • x) := by
  constructor
  · intro k
    rw [Pi.smul_apply,map_smul,hx.real,Pi.smul_apply]
  intro k
  rw [Pi.smul_apply,map_smul,hx.central,Pi.smul_apply,smul_neg]

theorem Even.project (hx : Even x) : Even (fun k => if k = 0 then 0 else x k) := by
  constructor
  · intro k
    by_cases h : k = 0
    · simp [h]
    simp [h,hx.real]
  intro k
  by_cases h : k = 0
  · simp [h]
  simp [h,hx.central]

structure Law (M : Operators (J F 1)) : Prop where
  real : ∀ n, 2 ≤ n → ∀ t u,
    jet (both F) 1 (M n (-t) u) = M n t (fun j => jet (both F) 1 (u j))
  central : ∀ n, 2 ≤ n → ∀ t u,
    mirror F (M n (-t) u) = -M n t (fun j => mirror F (u j))

section Atom

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
  (f : ℝ) (hf : 0 ≤ f)
  (χ : ℝ → ℝ) (hχ : Measurable χ) (hb : ∀ r, |χ r| ≤ 1)

theorem atom_value (hn : 2 ≤ n) (t : Fin n → ℤ) (u : Fin n → J F 1) {y : ℝ}
    (hy : y ∈ both F) :
    value F 1 (SourceTuple.atom F he ha h1 f hf χ hχ hb n t u) y =
      ∫ z : ℝ × ℝ, (χ z.1 : ℂ) * integrand F f 1 α t u y z ∂strip := by
  rw [value,Compactness.rep_of_mem _ hy]
  exact SourceTuple.atom_apply F he ha h1 f hf χ hχ hb hn t u ⟨y,hy⟩

theorem atom_law (hc : ∀ r, χ (-r) = χ r) :
    Law (SourceTuple.atom F he ha h1 f hf χ hχ hb) := by
  constructor
  · intro n hn t u
    apply WaveSymmetry.ext
    intro y hy
    rw [WaveSymmetry.jet_apply,atom_value ha h1 F he f hf χ hχ hb hn _ _ hy,
      atom_value ha h1 F he f hf χ hχ hb hn _ _ hy,← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [integrand,map_mul,Complex.conj_ofReal,WaveSymmetry.kernel_real,
        map_prod,Pi.neg_apply,WaveSymmetry.jet_diff]
  intro n hn t u
  simp only [mirror_apply]
  apply WaveSymmetry.ext
  intro y hy
  rw [WaveSymmetry.sigma_apply,WaveSymmetry.value_neg,
    atom_value ha h1 F he f hf χ hχ hb hn _ _ ((WaveSymmetry.face F).mpr hy),
    atom_value ha h1 F he f hf χ hχ hb hn _ _ hy,neg_inj,← WaveSymmetry.strip_reflected]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [Prod.fst_neg,hc,integrand,WaveSymmetry.kernel_flip F α hn,Pi.neg_apply,
    WaveSymmetry.mirror_diff,Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
  rw [mul_mul_mul_comm ((-1:ℂ)^n),← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

include hf

theorem finite_law (d : ℝ) : Law (SourceTail.finite ha h1 F he d f) := by
  rw [SourceTail.finite,dite_eq_left hf]
  unfold SourceTuple.atScale
  apply atom_law
  intro r
  rw [neg_div,GevreyBump.even]

theorem uncut_law : Law (SourceTail.uncut ha h1 F he f) := by
  rw [SourceTail.uncut,dite_eq_left hf]
  exact atom_law ha h1 F he f hf (fun _ => 1) measurable_const (fun _ => by simp) (fun _ => rfl)

end Atom

section Reverse
open SourceTail (Index total push)

def reverse (i : Index) : Index := ⟨i.1,-i.2⟩

lemma reverse_total (i : Index) : total (reverse i) = -total i := by
  obtain ⟨n,t⟩ := i
  change (∑ j, -(t j)) = -(∑ j, t j)
  rw [Finset.sum_neg_distrib]

lemma reverse_twice (i : Index) : reverse (reverse i) = i := by
  obtain ⟨n,t⟩ := i
  exact congrArg (fun u => (⟨n,u⟩ : Index)) (neg_neg t)

def reverseEquiv (k : ℤ) : (total ⁻¹' {k}) ≃ (total ⁻¹' {-k}) where
  toFun i := ⟨reverse i,show total (reverse i) = -k by rw [reverse_total,show total i = k from i.property]⟩
  invFun i := ⟨reverse i,show total (reverse i) = k by rw [reverse_total,show total i = -k from i.property,neg_neg]⟩
  left_inv i := Subtype.ext (reverse_twice _)
  right_inv i := Subtype.ext (reverse_twice _)

theorem reverse_map (L : J F 1 →L[ℝ] J F 1) {u : Index → J F 1}
    (h : Summable (fun i => ‖u i‖)) (k : ℤ) :
    L (push u (-k)) = push (fun i => L (u (reverse i))) k := by
  have hs : Summable (fun i : total ⁻¹' {-k} => u i) :=
    h.of_norm.subtype (fun i => i ∈ total ⁻¹' {-k})
  rw [push,L.map_tsum hs]
  exact ((reverseEquiv k).tsum_eq (fun i => L (u i))).symm

theorem Law.sum {M : Operators (J F 1)} (h : Law M) (hx : Odd x)
    (hs : Summable (fun i => ‖SourceTail.symbol M x i‖)) : Even (SourceTail.nonlinear M x) := by
  constructor
  · intro k
    rw [SourceTail.nonlinear,reverse_map _ hs]
    apply tsum_congr
    intro i
    have he := h.real _ (Nat.le_add_left 2 i.val.1) i.val.2 (fun j => x (-(i.val.2 j)))
    simp only [hx.real] at he
    exact he
  intro k
  rw [SourceTail.nonlinear,reverse_map _ hs,push,push,← tsum_neg]
  apply tsum_congr
  intro i
  have he := h.central _ (Nat.le_add_left 2 i.val.1) i.val.2 (fun j => x (-(i.val.2 j)))
  simp only [hx.central] at he
  exact he

end Reverse

section Inputs
open SourceTail (line)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (amplitude mu)
open SourceTailWindows (unscaled)
variable {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {M : ℕ → ℝ} {z : ℝ → J F 1}

lemma lower_sigma (u : J F 2) :
    mirror F (low F u) = low F (sigma F 2 u) := by
  apply WaveSymmetry.ext
  intro y _
  rfl

lemma lower_jet (u : J F 2) : jet (both F) 1 (low F u) = low F (jet (both F) 2 u) :=
  (GraphNegative.lower_jet F 2 (show 1 ≤ 2 by norm_num) u).symm

theorem odd_line {u : J F 1} (h : mirror F (jet (both F) 1 u) = u) :
    Odd (line u) := by
  have h' : mirror F u = jet (both F) 1 u := by
    have H := congrArg (jet (both F) 1) h
    rw [mirror_apply,LateMirror.commute,GraphNegative.jet_involutive] at H
    exact H
  constructor
  · intro k
    by_cases hk : k = 1
    · simp [hk,line,GraphNegative.jet_involutive (both F) 1 u]
    by_cases hk' : k = -1
    · simp [hk',line]
    simp [line,hk,hk',neg_eq_iff_eq_neg]
  intro k
  by_cases hk : k = 1
  · simp [hk,line,h]
  by_cases hk' : k = -1
  · simp [hk',line,h']
  simp [line,hk,hk',neg_eq_iff_eq_neg]

theorem seed_line (h : StripWaveAssembly.Frozen p N) (r : ℝ) :
    Odd (line (-(r • seed g 1))) := by
  have hv : WavePhase.Symmetric F (seed g 1) := by
    have H := WavePhase.lift_symmetry F (p.lift 0) h.symmetry
    rw [h.lifts] at H
    exact H
  have he' : mirror F (jet (both F) 1 (seed g 1)) = seed g 1 := by
    apply WaveSymmetry.ext
    intro y hy
    change GraphEnergy.toFun F 1 (sigma F 1 (jet (both F) 1 (seed g 1))) y = _
    rw [LateMirror.sigma_jet,hv y hy,map_neg,starRingEnd_self_apply,neg_neg]
    rfl
  apply odd_line
  rw [map_neg,map_smul,map_neg,map_smul,he']

def rest (L f : ℝ) (Z : ℕ → ℤ → J F 2) (s : ℝ) (k : ℤ) :=
  low F (SourceTail.residual L f Z s k)

theorem odd_rest (h : StripWaveAssembly.Frozen p N)
    (hb : WaveResolvent.Bounds F ha h1 f (mu L) C M)
    (hf : 0 < f) {s : ℝ} (hs : s ≤ 0) :
    Odd (rest L f (coeff p) s) := by
  let u := fun k (n : ℕ) => amplitude L f s ^ (n+2) • coeff p n k
  have hu (k : ℤ) : Summable (u k) := (h.tail.major.absolute _ hs k).of_norm
  let P := (low F).restrictScalars ℝ
  constructor
  · intro k
    let A := (jet (both F) 1).comp P
    change A (∑' n, u (-k) n) = P (∑' n, u k n)
    rw [A.map_tsum (hu _),P.map_tsum (hu _)]
    refine tsum_congr fun n => ?_
    have hr := WaveSymmetry.reality F 2 ha h1 he f hl (by norm_num)
      hb (p.formal 1) hf (n+2) k
    unfold u
    rw [map_smul,map_smul]
    exact congrArg (fun z => amplitude L f s ^ (n+2) • z)
      ((lower_jet _).trans (congrArg (low F) hr))
  intro k
  let A := (mirror F).comp P
  change A (∑' n, u (-k) n) = P (∑' n, u k n)
  rw [A.map_tsum (hu _),P.map_tsum (hu _)]
  refine tsum_congr fun n => ?_
  have hr := WaveSymmetry.central F 2 ha h1 he f hl (by norm_num)
    hb (p.formal 1) hf (WavePhase.lift_symmetry F (p.lift 1) h.symmetry) (n+2) k
  unfold u
  rw [map_smul,map_smul]
  exact congrArg (fun z => amplitude L f s ^ (n+2) • z)
    ((lower_sigma _).trans (congrArg (low F) hr))


theorem odd_unscaled (h : StripWaveAssembly.Frozen p N)
    (hb : WaveResolvent.Bounds F ha h1 f (mu L) C M)
    (hf : 0 < f) {s : ℝ} (hs : s ≤ 0) :
    Odd (unscaled F (seed g 2) L f (coeff p) s) := by
  have e : unscaled F (seed g 2) L f (coeff p) s =
      line (-(amplitude L f s • seed g 1)) + rest L f (coeff p) s := by
    funext k
    have he' : low F (amplitude L f s • seed g 2) = amplitude L f s • low F (seed g 2) :=
      map_smul ((low F).restrictScalars ℝ) _ _
    rw [unscaled,Function.comp_apply,SourceTail.frozen,map_add,SourceTail.line_lower,
      map_neg,he',SourceTailWindows.low_seed]
    rfl
  rw [e]
  exact (seed_line h _).add (odd_rest h hb hf hs)

theorem odd_travel (h : StripWaveAssembly.Frozen p N)
    (hb : WaveResolvent.Bounds F ha h1 f (mu L) C M)
    (hf : 0 < f) {s : ℝ} (hs : s ≤ 0)
    (hz : GraphSymmetry.RealForm F (GraphEnergy.iota F 1 (z s))) :
    Odd (SourceTail.travel z L f (coeff p) s) :=
  (odd_line ((LateMirror.output_iff 1 (z s)).mpr hz)).add (odd_rest h hb hf hs)

theorem even_fifth (h : StripWaveAssembly.Frozen p N)
    (hb : WaveResolvent.Bounds F ha h1 f (mu L) C M)
    (hf : 0 < f) {κ : ℝ → ℝ}
    (hr : SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc a 0))
    {s : ℝ} (hs : s ∈ Icc a 0) (hk : 0 ≤ κ s)
    (hz : GraphSymmetry.RealForm F (GraphEnergy.iota F 1 (z s))) :
    Even (SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z s) := by
  have h₁ := (finite_law ha h1 F he (κ s) hk d).sum (odd_travel h hb hf hs.2 hz) (hr.fin s hs)
  have h₂ := (uncut_law ha h1 F he f hf.le).sum (odd_unscaled h hb hf hs.2) (hr.inf s hs)
  exact (h₁.sub (h₂.smul (f/κ s))).project

end Inputs
section Mixed
variable {u : ℝ → ℤ → J F 1}

lemma off_integer {k : ℝ} (hk : k ∉ range Mixed.integers) : mixed u k = 0 := by
  funext t
  simp [mixed,Mixed.assemble,hk]

lemma signs {s : ℝ} (h : Even (u s)) (k : ℝ) :
    mixed u (-k) s = jet (both F) 1 (mixed u k s) ∧
      sigma F 1 (jet (both F) 1 (mixed u k s)) = -mixed u k s := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    have e : u s (-j) = jet (both F) 1 (u s j) := by
      rw [← h.real j,GraphNegative.jet_involutive]
    simp only [mixed,Mixed.integers_apply,← Int.cast_neg,Mixed.assemble_int]
    rw [← e]
    exact ⟨rfl,h.central j⟩
  have hn : -k ∉ range Mixed.integers := by
    rintro ⟨j,hj⟩
    apply hk
    exact ⟨-j,by simpa using congrArg Neg.neg hj⟩
  rw [off_integer hk,off_integer hn]
  simp


theorem slice_strong (a : ℝ) (u : ℝ → ℤ → J F 1) :
    StronglyMeasurable (fun k => GraphMeasurable.timeSlice a 0 (mixed u k)) := by
  apply ContinuousOn.stronglyMeasurable_of_countable_compl (s := (range Mixed.integers)ᶜ)
  · refine (continuousOn_const (c := GraphMeasurable.timeSlice a 0 (0 : ℝ → J F 1))).congr ?_
    exact fun _ hk => congrArg _ (off_integer hk)
  rw [compl_compl]
  exact countable_range _

end Mixed

section Identity
open SourceTail (third ratioError)
open StripWaveAssembly (mode)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (mu)

variable {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {κ : ℝ → ℝ} {z : ℝ → J F 1}

/-- The linear error is taken on the actual mixed coefficient of the
tail. The formula includes the output projection. -/
theorem mixed_third (ha : 0 < α) (h1 : α < 1) (F : Front) (hd : 8 ≤ d)
    (κ : ℝ → ℝ) (L f : ℝ) (Z : ℕ → ℤ → J F 2) (k s : ℝ) :
    mixed (third ha h1 F hd κ L f Z) k s =
      if k = 0 then 0 else ratioError ha h1 F hd (κ s) f k (mode L f Z s k) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,mixed,third,SourceTail.project,Mixed.assemble_int,
      mode,StripWave.waveMode,Int.cast_eq_zero]
    rfl
  rw [off_integer hk]
  simp [mode,StripWave.waveMode,Mixed.assemble,hk,ratioError]

/-- The two nonlinear potentials in r₅. In the cutoff term the atoms
are those of the moving pair plus the tail. The frozen term uses the
nonlinear potential occurring in the tail equation itself. -/
theorem mixed_fifth (h : StripWaveAssembly.Frozen p N)
    (hr : SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc a 0))
    {s : ℝ} (hs : s ∈ Icc a 0) (k : ℝ) :
    let u := fun j : ℤ => WaveVarying.modes z s j + mode L f (coeff p) s j
    mixed (SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z) k s =
      if k = 0 then 0 else
        Mixed.assemble 0 (SourceTail.nonlinear (SourceTail.finite ha h1 F he d (κ s)) u) k -
          (f/κ s) • Mixed.assemble 0 (StripWaveEquation.nonlinear p s) k := by
  intro u
  have heq : SourceTail.travel z L f (coeff p) s = u := by
    funext j
    simpa only [Mixed.assemble_int] using SourceTailWindows.actual_input p z s j
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,mixed,SourceTail.fifth,SourceTail.project,
      Mixed.assemble_int,Int.cast_eq_zero,heq,SourceTailWindows.frozen_nonlinear h s j
        (hr.inf _ hs)]
  rw [off_integer hk]
  simp [Mixed.assemble,hk]

end Identity

section Linear
variable {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (StripWave.mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (StripWave.mu L) hl (WaveAssembly.seed g 0)}
  {M : ℕ → ℝ}

theorem Odd.linear (h : Odd x) {A : ℝ → J F 1 →L[ℂ] J F 1}
    (hA : ∀ k u, jet (both F) 1 (A (-k) u) = A k (jet (both F) 1 u) ∧
      sigma F 1 (A (-k) u) = -A k (sigma F 1 u)) (r : ℝ) :
    Even (fun j => A (r*j) (x j)) := by
  constructor
  · intro j
    rw [Int.cast_neg,mul_neg,(hA _ _).1,h.real]
  intro j
  rw [Int.cast_neg,mul_neg,mirror_apply,(hA _ _).2,← mirror_apply,h.central]

theorem even_third (h : StripWaveAssembly.Frozen p N)
    (hb : WaveResolvent.Bounds F ha h1 f (StripWave.mu L) C M)
    (hf : 0 < f) (hd : 8 ≤ d) (κ : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    Even (SourceTail.third ha h1 F hd κ L f (StripWaveTail.coeff p) s) := by
  have hr := odd_rest h hb hf hs
  have h₁ := hr.linear (A := SlowSymbol.symbol ha h1 hd F 1)
    (SourceLinearReflection.finite ha h1 hd F) (κ s)
  have h₂ := hr.linear (A := SourceCutoff.full ha h1 F)
    (SourceLinearReflection.full ha h1 F) f
  exact (h₁.sub (h₂.smul (f/κ s))).project

end Linear

section Selection

variable {u : ℝ → ℤ → J F 1} {ω : ℝ} {n₇ : ℕ} {κ : ℝ → ℝ} {l : ℝ}

theorem regular (p : LateSpace.Params) (h : SourceTailWindows.Ready l T ω p.a f n₇ κ u)
    (he : ∀ s ∈ Icc p.a 0, Even (u s)) : LateSelection.Regular p (mixed u) := by
  obtain ⟨_,_,_,hc⟩ := h
  refine ⟨(slice_strong p.a u).aestronglyMeasurable,?_,?_,?_⟩
  · exact Eventually.of_forall fun k _ => ((hc k).1.mono
      (uIcc_subset_Icc (left_mem_Icc.mpr p.ha.2) (right_mem_Icc.mpr p.ha.2))).intervalIntegrable
  · refine Eventually.of_forall fun k _ => ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact (signs (he t ht) k).1
  refine Eventually.of_forall fun k _ => ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  exact (signs (he t ht) k).2

end Selection

section Integration
open StripTimes (q nextScale epsilon)
open StripWave (mu terminal)
open FirstScale (duration growth)
open WaveAssembly (seed)
open StripWaveTail (coeff Selected)
open SourceTailWindows (Ready)

variable (ha : 0 < α) (h1 : α < 1) (F : Front) (he : F.ε ≤ 1/10)
  {Λ c₀ lo V : ℝ}

/-- Simultaneous signed selector and mass estimates at the physical
scale. The selected band supplies the recurrence bounds at exactly
the frequency of the frozen tower. The energy identity transports
the prescribed real phase to the moving coefficient. -/
theorem signed (hc₀ : 0 < c₀) (M : ℝ) (hlo : 0 < lo) (U : ℝ)
    (hN : 0 ≤ N) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
    ∀ {f : ℝ}, f ∈ Icc lo U →
    let L := nextScale l
    let Q := q l
    let T := duration c₀ f L
    let d := SourceCutoff.length α M l
    ∀ {H R : ℝ} {D : ℕ → ℝ}, ∀ b : Selected F he ha h1 L f H R D,
    ∀ {C a : ℝ} {κ B : ℝ → ℝ}, ∀ w : EvolutionPhysical.Slab a T Q Λ f κ B,
    C + Λ + 2 ≤ n₆ →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
      {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)},
    StripWaveAssembly.Frozen p N →
    ∀ {z : ℝ → J F 1} {x : J F 1} {X : ℝ → Weighted.Pair F},
    WaveVarying.Graph F ha h1 C Q L T a f κ B x (seed g 1) X z →
    StripWaveAssembly.SourceReady a T Q L f Λ U C V N (epsilon l) κ z (seed g 1) (coeff p) →
    ∀ {ω : ℝ} {n₇ : ℕ},
    ∀ prices : SourceCutoff.Prices l (mu L) T (growth f L) (terminal L) ω n₆ n₇,
    ∃ hT : 0 < T,
      let P := LateSpace.Params.physical w prices.weights b.1 hT
      let x₃ := SourceTail.third ha h1 F hd κ L f (coeff p)
      let x₅ := SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z
      Ready l T ω a f n₇ κ x₃ ∧ LateSelection.Regular P (mixed x₃) ∧
      Ready l T ω a f n₇ κ x₅ ∧ LateSelection.Regular P (mixed x₅) := by
  filter_upwards [SourceTailWindows.r₃_r₅ ha h1 F he hc₀ M hlo U hN hV hΛ n₆] with l hh
  obtain ⟨hd,h⟩ := hh
  refine ⟨hd,?_⟩
  intro f hf L Q T d H R D b C a κ B w hD K G hl g p hp z x X hz source ω n₇ prices
  have hL : 0 < L := zero_lt_one.trans_le b.1
  have hT : 0 < T := by
    have hf' := w.frequency
    unfold T duration growth
    positivity
  let P := LateSpace.Params.physical w prices.weights b.1 hT
  obtain ⟨_,_,_,_,_,hb,_⟩ := b.2
  obtain ⟨h₃,h₅,hr,_⟩ := h hf w hD hp hz.continuous source prices
  refine ⟨hT,h₃,regular P h₃ (fun t ht => even_third hp hb w.frequency hd κ ht.2),
    h₅,regular P h₅ ?_⟩
  intro t ht
  have hk : f ≤ κ t := w.final ▸ w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2
  have hu := SourceLinearReflection.harmonic (F := F) (z := z) (s := t)
    (fun x y hy => (hz.symmetry t ht x y hy).2) 1
  have he' : sigma F 1 (jet (both F) 1 (z t)) = z t := by
    simpa [WaveVarying.modes,show (-1:ℝ) ≠ 1 by norm_num] using hu.2
  exact even_fifth hp hb w.frequency hr ht (w.frequency.le.trans hk)
    ((LateMirror.output_iff 1 (z t)).mp he')

end Integration

end Gsqg.SourceTailRegular

namespace Gsqg.LateSelection
open scoped Gsqg.GraphFront
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
open Filter Set MeasureTheory
open GraphMeasurable (timeSlice_ae)
open Weighted (Front)
open Mixed (mixed)
variable {F : Front} {p : LateSpace.Params} {X Y : Source F}

/-- A null-set argument cannot discard the zero atom. Patch this
single slice directly, as regularity does not request integrability
of the supplied representative at frequency zero. -/
theorem slices_at_zero {g : Slices F p} (hg : AEStronglyMeasurable g mixed)
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → g k = slices p X k) :
    AEStronglyMeasurable (slices p X) mixed := by
  have h : StronglyMeasurable (fun k : ℝ => if k = 0 then slices p X 0 else hg.mk g k) :=
    StronglyMeasurable.ite (measurableSet_singleton (0:ℝ))
      (stronglyMeasurable_const (b := slices p X 0)) hg.stronglyMeasurable_mk
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [he,hg.ae_eq_mk] with k hk hkg
  split
  · subst k; rfl
  exact hkg.symm.trans (hk ‹_›)

theorem Regular.add (h : Regular p X) (g : Regular p Y) : Regular p (X+Y) := by
  constructor
  · apply slices_at_zero (h.slices.add g.slices)
    filter_upwards [h.integrable,g.integrable] with k hx hy
    intro hk
    have hx' := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2).mp (hx hk)
    have hy' := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2).mp (hy hk)
    apply Lp.ext
    rw [Pi.add_apply]
    refine (Lp.coeFn_add _ _).trans ?_
    exact ((timeSlice_ae hx').add (timeSlice_ae hy')).trans
      (timeSlice_ae (hx'.add hy')).symm
  · filter_upwards [h.integrable,g.integrable] with k hx hy
    exact fun hk => (hx hk).add (hy hk)
  · filter_upwards [h.real,g.real] with k hx hy
    intro hk
    filter_upwards [hx hk,hy hk] with t hx' hy'
    rw [Pi.add_apply,Pi.add_apply,hx',hy',Pi.add_apply,Pi.add_apply,map_add]
  filter_upwards [h.even,g.even] with k hx hy
  intro hk
  filter_upwards [hx hk,hy hk] with t hx' hy'
  rw [Pi.add_apply,Pi.add_apply,map_add,map_add,hx',hy',neg_add]

theorem Regular.neg (h : Regular p X) : Regular p (-X) := by
  constructor
  · apply slices_at_zero h.slices.neg
    filter_upwards [h.integrable] with k hx
    intro hk
    have hx' := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2).mp (hx hk)
    apply Lp.ext
    rw [Pi.neg_apply]
    refine (Lp.coeFn_neg _).trans ?_
    exact (timeSlice_ae hx').neg.trans (timeSlice_ae hx'.neg).symm
  · filter_upwards [h.integrable] with k hx
    exact fun hk => (hx hk).neg
  · filter_upwards [h.real] with k hx
    intro hk
    filter_upwards [hx hk] with t hx'
    rw [Pi.neg_apply,Pi.neg_apply,hx',Pi.neg_apply,Pi.neg_apply,map_neg]
  filter_upwards [h.even] with k hx
  intro hk
  filter_upwards [hx hk] with t hx'
  rw [Pi.neg_apply,Pi.neg_apply,map_neg,map_neg,hx']

theorem Regular.sub (h : Regular p X) (g : Regular p Y) : Regular p (X-Y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg


end Gsqg.LateSelection
