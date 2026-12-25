module

public import Gsqg.EarlyNumerics
public import Gsqg.EarlySuffix
public import Gsqg.TimeChange
public import Gsqg.FirstStretch
public import Gsqg.LevelComparison
public import Gsqg.StripMollify

@[expose] public section

/-!
# The early strip solution (Lemma 5.10)

Here T denotes the physical joining time t₀. The two exterior velocities
are given arbitrary values off their natural domains. Their products
with the fixed cutoff have bounded jets on the plane. We only use the
unmodified velocities on the support of the scalar gradient.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.EarlyFinal
open EarlyKernel (Domain)
open EarlyTensor EarlyHigher EarlyNumerics EarlyVertical EarlyVelocity
open EarlyChain (Original)
open EarlyCoordinates (drift)
open EarlyContinuation (rhs Tail)
open EarlySuffix (EndError EndProfile)
open Partials (mixed)
open StripTimes

variable {m n : ℕ} {α d κ l B C E J c c₁ T K M : ℝ}
    {ρ ν χ r lam : ℝ → ℝ} {η f : Point → ℝ} {g : Point → Point}
    {V F : Domain T → Point} {w b : Domain T → ℝ}

def cut (η : Point → ℝ) (V : Domain T → Point) : Domain T → Point :=
  fun p => η p.2 • V p

/-- Both boundary regions are open, so the gradient vanishes there even
without assuming spatial differentiability at every point. -/
theorem gradient_support {x : Point} {t : Time T}
    (h : Profile w t (85/100) (115/100)) (hx : Dx w (t,x) ≠ 0) :
    |x.2| ∈ Icc (85/100:ℝ) (115/100) := by
  constructor
  · by_contra! hlt
    have he : (fun y => w (t,y)) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hlt)] with z hz
      exact (h z).2.1 (le_of_lt hz)
    apply hx
    unfold Dx
    rw [he.fderiv_eq]
    simp
  · by_contra! hgt
    have he : (fun y => w (t,y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hgt)] with z hz
      exact (h z).2.2 (le_of_lt hz)
    apply hx
    unfold Dx
    rw [he.fderiv_eq]
    simp

theorem cut_iff (hη : ∀ x : Point, |x.2| ∈ Icc (7/10:ℝ) (13/10) → η x = 1)
    (hw : ∀ t, Profile w t (85/100) (115/100)) :
    Original g ν χ r (cut η V) w ↔ Original g ν χ r V w := by
  have he (t : Time T) (x : Point) :
      Dx w (t,x) (cut η V (t,x)) = Dx w (t,x) (V (t,x)) := by
    by_cases hz : Dx w (t,x) = 0
    · simp [hz]
    have hx := gradient_support (hw t) hz
    have hm : |x.2| ∈ Icc (7/10:ℝ) (13/10) :=
      Icc_subset_Icc (by norm_num : (7/10:ℝ) ≤ 85/100) (by norm_num : (115/100:ℝ) ≤ 13/10) hx
    simp only [cut,hη x hm,one_smul]
  simp only [Original,map_add,he]

/-- Jointly continuous time derivative, including one-sided endpoint
derivatives. The affine drift is unbounded in the horizontal coordinate. -/
def TimeRegular (w : Domain T → ℝ) : Prop :=
  ∃ D : Domain T → ℝ, Continuous D ∧ ∀ t : Time T, ∀ x,
    HasDerivWithinAt (fun s => EarlyTransport.read w s x) (D (t,x)) (Icc 0 T) t

theorem time_regular (hg : Integrable g) (hν : ContinuousOn ν (Icc 0 T))
    (hχ : ContinuousOn χ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hw : BddJet 1 K w) (hv : BddJet 1 M V)
    (he : Original g ν χ r V w) : TimeRegular w := by
  have hn : Continuous (fun t : Time T => ν t) :=
    continuousOn_iff_continuous_domRestrict.mp hν
  have hc : Continuous (fun p : Domain T => χ p.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hχ).comp continuous_fst
  have hb : Continuous (fun p : Domain T => r p.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hr).comp continuous_fst
  have hd : Continuous (fun p : Domain T => drift χ r p.1 p.2) := by
    exact (((continuous_const.mul hc).mul continuous_snd.fst).add
      (hb.mul continuous_snd.snd)).prodMk continuous_const
  obtain ⟨_,hk⟩ := scaled_good hg hn
  have hu := (velocity_bdd hk hw hv).cont
  rw [scaled_velocity] at hu
  exact ⟨_,(hw.deriv.cont.clm_apply (hu.add hd)).neg,he⟩

/-- Reflect a solution in both spatial coordinates without changing time. -/
def mirror (w : Domain T → ℝ) : Domain T → ℝ := fun p => w (p.1,-p.2)

theorem mirror_bdd (hw : BddJet m K w) : BddJet m K (mirror w) := by
  let P := -ContinuousLinearMap.id ℝ Point
  have hP : ‖P‖ ≤ 1 := by simp [P]
  have h := EarlyCoordinates.pre (Q := fun _ => P) continuous_const le_rfl (fun _ => hP) hw
  rw [one_pow,one_mul] at h
  exact h

theorem mirror_conv (hg : ∀ y, g (-y) = -g y) (u : Point → ℝ) (x : Point) :
    Kernel.convolve g (fun y => u (-y)) x = -Kernel.convolve g u (-x) := by
  have hm : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  unfold Kernel.convolve
  rw [← hm.integral_comp measurableEmbedding_neg (fun y => u (-(x-y)) • g y),← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  simp [hg,sub_eq_add_neg,add_comm]

theorem mirror_equation (hg : ∀ y, g (-y) = -g y)
    (hv : ∀ (t : Time T) x, V (t,-x) = -V (t,x))
    (hw : BddJet 1 K w) (he : Original g ν χ r V w) :
    Original g ν χ r V (mirror w) := by
  intro t x
  have hD : Dx (mirror w) (t,x) = (Dx w (t,-x)).comp (-ContinuousLinearMap.id ℝ Point) :=
    ((hw.has t (-x)).comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg).fderiv
  have hr : (fun s => EarlyTransport.read (mirror w) s x) =
      (fun s => EarlyTransport.read w s (-x)) := by
    funext s
    by_cases hs : s ∈ Icc 0 T <;> simp [EarlyTransport.read,hs,mirror]
  have hd : drift χ r t (-x) = -drift χ r t x := by
    ext <;> simp [drift]
    ring
  rw [hr,hD,ContinuousLinearMap.comp_apply]
  apply (he t (-x)).congr_deriv
  change _ = -(Dx w (t,-x)
    (-(ν t • Kernel.convolve g (fun y => w (t,-y)) x + V (t,x) + drift χ r t x)))
  rw [mirror_conv hg (fun y => w (t,y)),smul_neg,hv,hd]
  simp only [map_add,map_neg]
  abel

/-- The frame estimates on the early interval from Lemma 5.2. -/
structure Frame (l C T : ℝ) (ν χ r lam : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  duration : T ≤ nextScale l^40
  stretch : ∀ t : Time T, 0 < lam t
  derivative : ∀ t : Time T, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 T) t
  chi : ContinuousOn χ (Icc 0 T)
  shear : ContinuousOn r (Icc 0 T)
  size : ∀ t ∈ Icc 0 T, |r t| ≤ q l^3
  nu : ContinuousOn ν (Icc 0 T)
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ ν t
  integral : (∫ t in (0:ℝ)..T, ν t) ≤ mass (q l)
  comparison : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc t T, lam z ≤ l^2*lam t
  upper : ∀ t ∈ Icc 0 T, lam t ≤ peak l C
  endpoint : 1 ≤ lam T

/-- Fixed order m. The terminal norm is finite at this particular scale
and need not be bounded uniformly as l increases. The background has
one extra derivative, whereas the two cut fields only require m. -/
structure Inputs (m : ℕ) (α l B E J c c₁ : ℝ) (g : Point → Point)
    (ν χ r : ℝ → ℝ) (η : Point → ℝ) (V F : Domain T → Point)
    (b : Domain T → ℝ) (f : Point → ℝ) : Prop where
  cutoff : ∀ x : Point, |x.2| ∈ Icc (7/10:ℝ) (13/10) → η x = 1
  exterior : BddJet m (epsilon l) (cut η V + cut η F)
  perturbation : BddJet m
    (E * (Real.exp (α/100*Real.sqrt l)*q l^1000) * Real.exp (-(c₁*nextScale l))) (cut η F)
  background : BddJet (m+1) B b
  bg_equation : Original g ν χ r V b
  bg_profile : ∀ t, Profile b t (85/100) (115/100)
  datum : ∃ K, BddJet m K (fun p : Domain T => f p.2)
  profile : EndProfile f
  discrepancy : EndError m (terminal l c J) f b

/-- The solution of the truncated equation also solves the original
equation. Uniqueness concerns every bounded spatial C¹ solution of
the truncated equation with the prescribed terminal value. -/
structure Solution (m : ℕ) (l c : ℝ) (g : Point → Point)
    (ν χ r : ℝ → ℝ) (η : Point → ℝ) (V F : Domain T → Point)
    (b : Domain T → ℝ) (f : Point → ℝ) (w : Domain T → ℝ) : Prop where
  bounded : ∃ K, BddJet m K w
  time : TimeRegular w
  final : ∀ t : Time T, t.val = T → ∀ x, w (t,x) = f x
  equation : Original g ν χ r (cut η V + cut η F) w
  original : Original g ν χ r (V+F) w
  profile : ∀ t, Profile w t (85/100) (115/100)
  estimate : ∀ (t : Time T) (i j : ℕ), i+j ≤ m → ∀ x,
    |mixed i j (fun y => w (t,y) - b (t,y)) x| ≤ target l c
  unique : ∀ {z : Domain T → ℝ} {P : ℝ}, BddJet 1 P z →
    (∀ t : Time T, t.val = T → ∀ x, z (t,x) = f x) →
    Original g ν χ r (cut η V + cut η F) z → z = w

/-- Lemma 5.10 with the preceding strip estimates as input. The threshold
is independent of the terminal norm, joining time, kernel scale d,
velocity data, background and terminal function. -/
theorem st_early (n : ℕ) (hα : 0 < α) (h1 : α < 1) (κ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (E J : ℝ) (hc : 0 < c) (hcc : c ≤ c₁/16) :
    ∀ᶠ l : ℝ in atTop, ∀ (T d : ℝ), 0 < d →
      ∀ (ν χ r lam : ℝ → ℝ), Frame l C T ν χ r lam →
      ∀ (η : Point → ℝ) (V F : Domain T → Point) (b : Domain T → ℝ) (f : Point → ℝ),
      let g := Kernel.velocity (Kernel.potential α κ ρ d⁻¹)
      Inputs (n+2) α l B E J c c₁ g ν χ r η V F b f →
      ∃ w, Solution (n+2) l c g ν χ r η V F b f w := by
  obtain ⟨D,hD,hstrip⟩ := strip_gsqg hα h1 (by norm_num : (0:ℝ) < 5/4) κ hρ hs
  filter_upwards [eventual_budget (n+2) hB hD.le hc (by linarith : c < c₁/2) J hC,
    exterior_loss α (by linarith : 0 < c₁) E] with l hbud hloss
  intro T d hd ν χ r lam h η V F b f g hi
  obtain ⟨hl,hcost⟩ := hbud
  obtain ⟨hsmall,hnum⟩ := hcost T h.time h.duration
  have hlam : ContinuousOn lam (Icc 0 T) := fun t ht => (h.derivative ⟨t,ht⟩).continuousWithinAt
  have hmax (t) (ht : t ∈ Icc 0 T) : lam t / lam T ≤ peak l C :=
    (div_le_self (h.stretch ⟨t,ht⟩).le h.endpoint).trans (h.upper t ht)
  have hh := hnum ν r lam h.nu h.nonneg h.integral h.size hlam
    (fun t ht => h.stretch ⟨t,ht⟩) h.comparison hmax
  have hb : Original g ν χ r (cut η V) b :=
    (cut_iff hi.cutoff hi.bg_profile).mpr hi.bg_equation
  have hbs (t : Time T) (y : Point) (hy : (5/4:ℝ) < |y.2|) : b (t,y) = 0 :=
    (hi.bg_profile t y).2.2 ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hy.le)
  have hn : 1 ≤ n+2 := by omega
  obtain ⟨hu,hp⟩ := EarlySuffix.uniform (d := data (n+2) l B D C c₁ hl hB hD.le hC)
    (V := cut η V) (F := cut η F) (f := f) (b := b) hn hh h.stretch h.derivative h.chi h.shear
    hα h1 hd κ hρ hs (hstrip d⁻¹ (inv_pos.mpr hd).le) hi.exterior
    (EarlyBounds.jet_mono hi.perturbation hloss) hi.background hb hbs
    hi.discrepancy hi.profile hsmall
  obtain ⟨_,hf⟩ := hi.datum
  have he : 0 ≤ epsilon l := (Real.exp_pos _).le
  obtain ⟨w,hw,ht,heq,hest,huniq⟩ := EarlyRestart.from_estimates (n := n)
    (V := cut η V + cut η F) (b := b) (f := f) h.time
    (target_pos l c).le he hB hi.exterior hf
    (EarlySmooth.restrict_order (Nat.le_succ _) hi.background)
    h.derivative h.stretch h.shear h.nu hα h1 hd κ hρ hs hu
  let t₀ : Time T := ⟨0,left_mem_Icc.mpr h.time⟩
  have hp' (t : Time T) : Profile w t (85/100) (115/100) :=
    hp t₀ w ⟨hw,ht,fun t _ => heq t⟩ t t.property.1
  have ho : Original g ν χ r (V+F) w := by
    apply (cut_iff hi.cutoff hp').mp
    rw [show cut η (V+F) = cut η V + cut η F by
      funext p; simp only [cut,Pi.add_apply,smul_add]]
    exact heq
  have hg := Kernel.velocity_integrable α κ hα h1 hρ hs (inv_pos.mpr hd)
  obtain ⟨K,hw'⟩ := hw
  refine ⟨w,⟨K,hw'⟩,time_regular hg h.nu h.chi h.shear
    (EarlySmooth.restrict_order hn hw') (EarlySmooth.restrict_order hn hi.exterior) heq,
    ?_,heq,ho,hp',hest,?_⟩
  · intro t ht'
    rw [show t = ⟨T,right_mem_Icc.mpr h.time⟩ from Subtype.ext ht']
    exact ht
  · intro z P hz hzT hzeq
    exact huniq hz (hzT ⟨T,right_mem_Icc.mpr h.time⟩ rfl) hzeq

namespace Solution

variable (h : Solution m l c g ν χ r η V F b f w)
include h

/-- For fixed data the scalar obtained by solving at a higher order
is the one already constructed at order two. -/
theorem consistent {z b' : Domain T → ℝ} {c' : ℝ} (hn : 1 ≤ n)
    (h' : Solution n l c' g ν χ r η V F b' f z) : z = w := by
  obtain ⟨_,hz⟩ := h'.bounded
  exact h.unique (EarlySmooth.restrict_order hn hz) h'.final h'.equation

/-- Central symmetry is inherited from the terminal datum. Oddness is
needed only for the exterior field after application of the cutoff. -/
theorem even (hm : 1 ≤ m) (hg : ∀ y, g (-y) = -g y)
    (hv : ∀ (t : Time T) x, (cut η V + cut η F) (t,-x) = -(cut η V + cut η F) (t,x))
    (hf : ∀ x, f (-x) = f x) (t : Time T) (x : Point) : w (t,-x) = w (t,x) := by
  obtain ⟨_,hw⟩ := h.bounded
  have hw' := EarlySmooth.restrict_order hm hw
  have he : mirror w = w := h.unique (mirror_bdd hw')
    (fun s hs y => (h.final s hs (-y)).trans (hf y))
    (mirror_equation hg hv hw' h.equation)
  exact congrFun he (t,x)

/-- A common C² bound, independent of the fixed-scale spatial norm
returned by the short-time solver. -/
theorem two (hm : 2 ≤ m) (hb : BddJet m B b) :
    BddJet 2 (4*target l c+B) w := by
  obtain ⟨_,hw⟩ := h.bounded
  have hu := EarlySmooth.restrict_order hm (EarlyRestart.subtract hw hb)
  have hj := EarlyRestart.jet_two hu (target_pos l c).le
    (fun t x i j hij => h.estimate t i j (hij.trans hm) x)
  simpa only [sub_add_cancel] using hj.add (EarlySmooth.restrict_order hm hb)

end Solution

section Clock
open TimeChange

/-- Restrict the physical clock from Lemma 5.2 to the actual joining
time. The same joining time is returned with the late coefficients.
The estimate for b_* follows from (H1) on the entire early interval. -/
theorem frame_from_clock {P a τ S lo hi f₀ : ℝ} {A : ℝ → MovingFrame.Mat}
    {Y : MovingFrame.Frame T A} {r₀ : ℝ → ℝ}
    (hα : 0 < α) (hq : 4*C ≤ q l) (hc : ContinuousOn A (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, FirstStretch.Box (A t) (C*P))
    (h : TimeChange.Data T P a C τ l (nextScale l) (q l) Y r₀)
    (ht : Estimates T P α a C τ l (q l) S lo hi f₀ Y r₀) :
    ∃ t₀ ∈ Ioo (T-τ*l^40/P) T, freq f₀ T Y.g t₀ = q l ^ exponent α ∧
      Frame l (2+2*C+hi+lo⁻¹) t₀ (speed α (q l*P) T Y.g)
        (longitudinal Y) (transverse Y) (freq f₀ T Y.g) ∧
      Late t₀ T α C l (q l) S f₀ Y.g r₀ (transverse Y) (speed α (q l*P) T Y.g) := by
  obtain ⟨t₀,ht₀,hj,_,_,_,hm,hl⟩ := ht.joining
  have h₀ := (sub_nonneg.mpr h.window).trans ht₀.1.le
  have hsub : Icc (0:ℝ) t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀.2.le
  have hT := h₀.trans ht₀.2.le
  have hR := Y.positive _ (right_mem_Icc.mpr hT)
  have hP := zero_lt_one.trans_le h.scale
  have hQ := q_pos l
  have he : ContinuousOn Y.e (Icc 0 T) := fun t ht => (Y.de t ht).continuousWithinAt
  have hJ : ContinuousOn (fun t => MovingFrame.J (Y.e t)) (Icc 0 T) :=
    MovingFrame.J.continuous.comp_continuousOn he
  have hdot {u v : ℝ → Point} (hu : ContinuousOn u (Icc 0 T))
      (hv : ContinuousOn v (Icc 0 T)) :
      ContinuousOn (fun t => MovingFrame.dot (u t) (A t (v t))) (Icc 0 T) :=
    (hu.fst.mul (hc.clm_apply hv).fst).add (hu.snd.mul (hc.clm_apply hv).snd)
  have hχ : ContinuousOn (longitudinal Y) (Icc 0 T) := hdot he he
  have hr : ContinuousOn (transverse Y) (Icc 0 T) := (hdot he hJ).add (hdot hJ he)
  have hν : ContinuousOn (speed α (q l*P) T Y.g) (Icc 0 T) := fun t h₁ =>
    (speed_derivative (χ := longitudinal Y) α _ hR (Y.positive t h₁) (Y.dg _ h₁)).continuousWithinAt
  have hi : (∫ t in (0:ℝ)..t₀, speed α (q l*P) T Y.g t) ≤ mass (q l) := by
    simpa only [mass,Real.rpow_neg hQ.le,← Real.rpow_natCast,Nat.cast_ofNat] using hm
  refine ⟨t₀,ht₀,hj,⟨h₀,ht₀.2.le.trans h.time,?_,?_,hχ.mono hsub,hr.mono hsub,?_,
    hν.mono hsub,?_,hi,?_,?_,?_⟩,hl⟩
  · intro t
    exact (Real.exp_pos _).trans_le (ht.range _ (hsub t.property)).1
  · intro t
    exact (ht.derivative _ (hsub t.property)).mono hsub
  · intro t ht'
    have hA := hM _ (hsub ht')
    have hsh := Stretch.shear_bound (A t) (Y.unit t (hsub ht')) hA.a hA.b hA.c hA.d
    rw [← mul_assoc] at hsh
    exact hsh.trans ((mul_le_mul_of_nonneg_right hq hP.le).trans h.height)
  · intro t ht'
    exact (speed_pos α (mul_pos hQ hP) hR (Y.positive t (hsub ht'))).le
  · intro t ht' z hz
    exact ht.compare t (hsub ht') z ⟨hz.1,hz.2.trans ht₀.2.le⟩
  · intro t ht'
    exact (ht.range t (hsub ht')).2
  · rw [hj]
    exact Real.one_le_rpow (q_ge_one _) (by unfold exponent; positivity)

end Clock

variable {A D R : ℝ}

theorem target_le_one (hl : 0 ≤ l) (hc : 0 < c) : target l c ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hc.le (Real.rpow_nonneg hl _))) (by norm_num)

theorem drift_bound {t : ℝ} {x : Point}
    (hχ : |χ t| ≤ A) (hr : |r t| ≤ A) (hx : ‖x‖ ≤ R) :
    ‖drift χ r t x‖ ≤ 3*A*R := by
  have hA := (abs_nonneg _).trans hχ
  have hR := (norm_nonneg _).trans hx
  have hX : |x.1| ≤ R := (norm_fst_le _).trans hx
  have hY : |x.2| ≤ R := (norm_snd_le _).trans hx
  change max |2*χ t*x.1 + r t*x.2| |(0:ℝ)| ≤ _
  apply max_le _ (by rw [abs_zero]; positivity)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2*A*R + A*R := by gcongr
    _ = _ := by ring

namespace Solution
variable (h : Solution m l c g ν χ r η V F b f w)
include h

theorem mixed_bound (hb : BddJet m B b) (t : Time T) {i j : ℕ} (hij : i+j ≤ m) (x : Point) :
    |mixed i j (fun y => w (t,y)) x| ≤ target l c+B := by
  obtain ⟨_,hw⟩ := h.bounded
  have hh := mixed_add (EarlyRestart.subtract hw hb) hb t x hij
  rw [show (fun p => w p - b p) + b = w from funext fun p => sub_add_cancel _ _] at hh
  have hj := (EarlyRestart.mixed_bdd hb (by omega : 0+i+j ≤ m)).bound (t,x)
  rw [Real.norm_eq_abs] at hj
  change |EarlyCommutator.values w t x i j| ≤ _
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add (h.estimate t i j hij x) hj)

/-- Uniform early time derivative on every fixed spatial ball. This is
used when moving the physical joining time in the proof of (S5). -/
theorem local_time_bound (hl : 0 ≤ l) (hc : 0 < c) (hm : 2 ≤ m) (hb : BddJet m B b)
    (hv : BddJet m (epsilon l) (cut η V + cut η F))
    (hg : Strip (5/4) D g) (t : Time T) (hν : |ν t| ≤ A) (hχ : |χ t| ≤ A)
    (hr : |r t| ≤ A) (x : Point) (hx : ‖x‖ ≤ R) :
    ∃ a, HasDerivWithinAt (fun s => EarlyTransport.read w s x) a (Icc 0 T) t ∧
      ‖a‖ ≤ (4+B)*(A*D + 1 + 3*A*R) := by
  have hK := (h.two hm hb).deriv.bound (t,x)
  have hK' : ‖Dx w (t,x)‖ ≤ 4+B := hK.trans (by linarith only [target_le_one hl hc])
  have hB := (norm_nonneg _).trans (hb.bound (t,x))
  have he : epsilon l ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (Real.rpow_nonneg hl _) _))
  have hg' := hg (fun y => w (t,y)) 1 zero_le_one
    (fun y => by rw [abs_of_nonneg (h.profile t y).1.1]; exact (h.profile t y).1.2)
    (fun y hy => (h.profile t y).2.2 ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hy.le)) x
  rw [mul_one] at hg'
  refine ⟨_,h.equation t x,?_⟩
  rw [norm_neg]
  apply ((Dx w (t,x)).le_opNorm _).trans
  refine mul_le_mul hK' ?_ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ (drift_bound hχ hr hx))
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hv.bound _).trans he))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hν hg' (norm_nonneg _) ((abs_nonneg _).trans hν)

end Solution

section Initial

/-- Order-by-order constants for the reference profile. They are
independent of the clock and even of the truncation of the kernel. -/
theorem reference (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ LevelComparison.Bounded univ (k+1) R
      (LevelComparison.scalar (Weighted.p P) 0) := by
  obtain ⟨R,hR,h⟩ := LevelComparison.terminal P he k
  have hz (n : ℕ) :
      LevelComparison.Bounded (LevelComparison.domain P.ε) n (1/4) (fun _ => (0:ℝ)) := by
    refine ⟨contDiffOn_const,?_⟩
    intro i hi z hs
    cases i with
    | zero => rw [norm_iteratedFDerivWithin_zero]; norm_num
    | succ i => rw [iteratedFDerivWithin_const_of_ne (by omega : i+1 ≠ 0)]; simp
  have h₀ : LevelComparison.Bounded (LevelComparison.domain P.ε) (k+1) (1/4) (0 : Field) := hz _
  exact ⟨R,hR,(h (1/4) le_rfl 0 0 (hz _) (by simpa using h₀)).1⟩

def referenceBound (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : ℕ) :=
  2^k * (1+(reference P he k).choose)

variable {P : Weighted.Front}

namespace Solution
variable (h : Solution m l c g ν χ r η V F b f w)
include h

/-- Convert the mixed derivative bounds at time zero to the actual
operator norms used to estimate derivatives after mollification. -/
theorem initial_bound (hl : 0 ≤ l) (hc : 0 < c)
    (hb : BddJet m B b) (he : P.ε ≤ 1/10) (t : Time T)
    (h0 : ∀ x, b (t,x) = LevelComparison.scalar (Weighted.p P) 0 x) :
    ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fun y => w (t,y)) x‖ ≤ referenceBound P he k := by
  intro k hk x
  obtain ⟨_,hw⟩ := h.bounded
  have hp := (reference P he k).choose_spec
  have hs : ContDiff ℝ k (fun y => w (t,y)) := (EarlySmooth.restrict_order hk hw).slice t
  refine LevelComparison.tensor_order isOpen_univ hs.contDiffOn
    (add_nonneg zero_le_one hp.1) ?_ x (mem_univ _)
  intro i j hij y _
  have hh := mixed_add (EarlyRestart.subtract hw hb) hb t y (hij.le.trans hk)
  rw [show (fun p => w p - b p) + b = w from funext fun p => sub_add_cancel _ _] at hh
  change |EarlyCommutator.values w t y i j| ≤ _
  rw [hh]
  refine (abs_add_le _ _).trans (add_le_add
    ((h.estimate t i j (hij.le.trans hk) y).trans (target_le_one hl hc)) ?_)
  change |mixed i j (fun z => b (t,z)) y| ≤ _
  rw [funext h0]
  exact hp.2.mixed i j (by omega) y

/-- Euclidean gradient bound from the bounded curried jet. -/
theorem gradient (hl : 0 ≤ l) (hc : 0 < c) (hm : 2 ≤ m) (hb : BddJet m B b)
    (t : Time T) (x : Point) : gradSize (fun y => w (t,y)) x ≤ 2*(4+B) := by
  have hK := (h.two hm hb).deriv.bound (t,x)
  have hK' : ‖Dx w (t,x)‖ ≤ 4+B := hK.trans (by linarith only [target_le_one hl hc])
  have hB := (norm_nonneg _).trans (hb.bound (t,x))
  have ha (e : Point) (he : ‖e‖ = 1) : (Dx w (t,x) e)^2 ≤ (4+B)^2 := by
    have hu := (Dx w (t,x)).le_opNorm e
    rw [he,mul_one,Real.norm_eq_abs] at hu
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu.trans hK') 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change (Dx w (t,x) (1,0))^2 + (Dx w (t,x) (0,1))^2 ≤ _
  nlinarith only [ha (1,0) (by simp [Prod.norm_def]),
    ha (0,1) (by simp [Prod.norm_def]),sq_nonneg (4+B)]

/-- (S3) for the explicit initial datum in st:q0. The all-orders
bound uses the mollifier, and each fixed-order bound uses only that
order of the reference scalar and lower orders. -/
theorem initial_s3 {R w₀ Cₘ : ℝ} (hl : 0 ≤ l) (hc : 0 < c) (hm : 2 ≤ m)
    (hb : BddJet m B b) (he : P.ε ≤ 1/10) (t : Time T)
    (h0 : ∀ x, b (t,x) = LevelComparison.scalar (Weighted.p P) 0 x)
    (heven : ∀ x, w (t,-x) = w (t,x))
    (hR : 1 ≤ R) (hw₀ : 0 < w₀) (hCM : 1 ≤ Cₘ) (hQ : 2*(4+B) ≤ q l) :
    let W := fun x => w (t,x)
    StripMollify.S3 R w₀ (q l^Cₘ) m (referenceBound P he) W
      (StripMollify.initial R (Real.exp (-4*q l^Cₘ)) w₀ W) := by
  obtain ⟨_,hw⟩ := h.bounded
  have hh : StripMollify.Slice (fun x => w (t,x)) := by
    refine ⟨?_,heven,fun x => (h.profile t x).1,?_,?_⟩
    · exact (hw.slice t).of_le (by exact_mod_cast (show 1 ≤ m by omega))
    · intro x hx
      exact (h.profile t x).2.1 (by linarith)
    · intro x hx
      exact (h.profile t x).2.2 (by linarith)
  exact StripMollify.initial_s3 hR hw₀ (q_ge_one _) hCM hh
    (fun x => (h.gradient hl hc hm hb t x).trans hQ) (hw.slice t)
    (h.initial_bound hl hc hb he t h0)

end Solution
end Initial

section Joint
open scoped ContDiff
open EarlyTransport (read read_at)

/-- Separate derivatives with joint continuity give the full spatial
and temporal differential on the closed cylinder. As in
SlowSynthesis.joint, we freeze the time in the spatial remainder.
No mixed space-time derivative is needed. -/
theorem joint (hT : 0 < T) (hw : BddJet 1 K w) (ht : TimeRegular w) :
    ContDiffOn ℝ 1 (fun z : ℝ × Point => read w z.1 z.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨U,hU,hder⟩ := ht
  let proj := fun z : ℝ × Point => (projIcc 0 T hT.le z.1,z.2)
  have hp : Continuous proj := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  let A := fun z => U (proj z)
  let B := fun z => Dx w (proj z)
  have hA : Continuous A := hU.comp hp
  have hB : Continuous B := hw.deriv.cont.comp hp
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
      HasDerivWithinAt (fun u => read w u x) (A (t,x)) (Icc 0 T) t := by
    simp only [A,proj,projIcc_of_mem _ ht]
    exact hder ⟨t,ht⟩ x
  have hb (z : ℝ × Point) (hz : z ∈ Icc 0 T ×ˢ univ) :
      HasFDerivAt (read w z.1) (B z) z.2 := by
    rw [show read w z.1 = fun y => w (⟨z.1,hz.1⟩,y) from funext (read_at w ⟨z.1,hz.1⟩)]
    simp only [B,proj,projIcc_of_mem _ hz.1]
    exact hw.has ⟨z.1,hz.1⟩ z.2
  let L := StrongDual.smulRightL ℝ (ℝ × Point) ℝ (ContinuousLinearMap.fst ℝ ℝ Point)
  let D := fun z => L (A z) + (B z).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have hD : Continuous D :=
    (L.continuous.comp hA).add (hB.clm_comp continuous_const)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
  refine ⟨by simp,D,contDiffOn_zero.mpr hD.continuousOn,?_⟩
  intro z hz
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hh := half_pos hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := z)) (ε/2) hh
  have h₁ := (hb z hz).isLittleO.bound hh
  have h₂ : Tendsto Prod.snd (𝓝[Icc 0 T ×ˢ univ] z) (𝓝 z.2) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, h₂.eventually h₁,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with y hy hhx hyz
  have hy' : dist y.1 z.1 < δ ∧ dist y.2 z.2 < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using hyz
  let S := Icc 0 T ∩ Metric.ball z.1 δ
  let G := fun u => read w u y.2 - u • A z
  have hd (u : ℝ) (hu : u ∈ S) :
      HasDerivWithinAt G (A (u,y.2) - A z) S u := by
    simpa only [G,one_smul] using! ((ha u hu.1 y.2).mono inter_subset_left).sub
      ((hasDerivAt_id' u).smul_const (A z)).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ S) : ‖A (u,y.2) - A z‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hc (x := (u,y.2)) (by rw [Prod.dist_eq]; exact max_lt hu.2 hy'.2)).le
  have hht := ((convex_Icc (0:ℝ) T).inter (convex_ball z.1 δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb ⟨hz.1,Metric.mem_ball_self hδ⟩ ⟨hy.1,hy'.1⟩
  change ‖read w z.1 y.2 - read w z.1 z.2 - B z (y.2-z.2)‖ ≤ ε/2 * ‖y.2-z.2‖ at hhx
  change ‖read w y.1 y.2 - read w z.1 z.2 -
    ((y.1-z.1) • A z + B z (y.2-z.2))‖ ≤ ε * ‖y-z‖
  rw [show read w y.1 y.2 - read w z.1 z.2 -
    ((y.1-z.1) • A z + B z (y.2-z.2)) =
    G y.1 - G z.1 + (read w z.1 y.2 - read w z.1 z.2 - B z (y.2-z.2)) by
      unfold G; rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add hht hhx).trans ?_)
  have hfst : ‖y.1-z.1‖ ≤ ‖y-z‖ := norm_fst_le (y-z)
  have hsnd : ‖y.2-z.2‖ ≤ ‖y-z‖ := norm_snd_le (y-z)
  exact (add_le_add (mul_le_mul_of_nonneg_left hfst hh.le)
    (mul_le_mul_of_nonneg_left hsnd hh.le)).trans_eq (by ring)

theorem Solution.smooth (h : Solution m l c g ν χ r η V F b f w)
    (hT : 0 < T) (hm : 1 ≤ m) :
    ContDiffOn ℝ 1 (fun z : ℝ × Point => read w z.1 z.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨_,hw⟩ := h.bounded
  exact joint hT (EarlySmooth.restrict_order hm hw) h.time

end Joint
end Gsqg.EarlyFinal
