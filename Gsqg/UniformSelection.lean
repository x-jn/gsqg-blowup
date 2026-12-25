module

public import Gsqg.GrowthSlope

@[expose] public section

/-!
# Uniform choice of the upper frequency on the physical branch

The constants in Lemma 2.7(i) may be chosen before the front and the
shear. This gives the same choice of κ₂ as in 2.7(iii) and a front-independent
cutoff μ₀ in Lemma 2.11. Only the remainder in the quartic expansion uses
a local continuation depending on the individual front.
-/

noncomputable section
open scoped Topology
open Set Filter Asymptotics
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.Dispersion Gsqg.CriticalBand
open Gsqg.CriticalWindow Gsqg.GrowthShift Gsqg.GrowthSlope Gsqg.SpectralBounds

namespace Gsqg.UniformSelection

variable {α B x L r k b t a A c C ε R : ℝ} {F : Front}
variable {ha : 0 < α} {h1 : α < 1} {h : Thin α F} {hb : 0 ≤ B}

/-- The squared growth rate envelope in the frequency κ. -/
def sigmaShape (α B x L : ℝ) :=
  (1 - x/L) * (x ^ (2+2*α) + B * x ^ (1+α))

theorem sigma_shape (hx : 0 < x) (α B L : ℝ) :
    x^2 * shape α B x L = sigmaShape α B x L := by
  rw [shape,sigmaShape,Real.rpow_add hx,Real.rpow_two,Control.power_identity hx,
    show -(1-α) = α-1 by ring]
  ring

/-- An estimate with all constants fixed before the physical data. -/
structure Scale {α : ℝ} (ha : 0 < α) (h1 : α < 1) (a A R : ℝ) : Prop where
  lo : 0 < a
  hi : 0 < A
  radius : 0 < R
  bound : ∀ F, ∀ h : Thin α F, ∀ B, 0 ≤ B → critical ha h1 h B ≤ R
  comparison : ∀ F, ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B,
    ∀ x ∈ Ioo 0 (critical ha h1 h B),
    a * shape α B x (critical ha h1 h B) ≤ q ha h1 h hb x ∧
    q ha h1 h hb x ≤ A * shape α B x (critical ha h1 h B)

/-- The cap in the lower estimate can be taken at a common frequency
bound R, using positivity on the unstable band. -/
theorem scale (ha : 0 < α) (h1 : α < 1) : ∃ a A R, Scale ha h1 a A R := by
  obtain ⟨c,C,R,U⟩ := control ha h1
  let d := lower α R * (1-α)
  have hd : 0 < d := mul_pos (lower_pos h1 R) (sub_pos.mpr h1)
  have hc := U.small
  have hC := U.large
  have hR (F) (h : Thin α F) (B) (hb : 0 ≤ B) : critical ha h1 h B ≤ R :=
    ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr le_rfl) hb hb).trans (U.band F h)
  refine ⟨c*d/cap α R,2*C*upper α,R,div_pos (mul_pos hc hd) (cap_pos α R),
    mul_pos (by positivity) (upper_pos h1),U.radius,hR,?_⟩
  intro F h B hb x hx
  let L := critical ha h1 h B
  have hl : 0 < L := hx.1.trans hx.2
  have hm := ((critical_spec ha h1 h hb).bottom (hR F h B hb)).scale x hx
  have ht := (U.strength h hb hx.1 hx.2).2
  have hw : θ (input ha h1 hb x) = B + min 1 (x ^ (1+α)) := by
    simp [input,physical,regime,θ,low,hx.1]
  rw [hw] at ht
  have hs := shear_estimates ha hb hx hc hC hm ht
  have hp : 0 ≤ shape α B x L :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hl).mpr hx.2.le))
      (add_nonneg (Real.rpow_nonneg hx.1.le _) (mul_nonneg hb (Real.rpow_nonneg hx.1.le _)))
  have hcap : cap α L ≤ cap α R :=
    max_le_max le_rfl (Real.rpow_le_rpow hl.le (hR F h B hb) (by positivity))
  exact ⟨(mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (mul_pos hc hd).le (cap_pos α L) hcap) hp).trans hs.1,hs.2⟩

namespace Scale
variable (S : Scale ha h1 a A R)
include S

theorem growth_comparison (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    a * sigmaShape α B x (critical ha h1 h B) ≤ growth ha h1 h hb x ^ 2 ∧
      growth ha h1 h hb x ^ 2 ≤ A * sigmaShape α B x (critical ha h1 h B) := by
  rw [← sigma_shape hx.1,growth_sq, mul_left_comm a,mul_left_comm A]
  have hs := S.comparison F h B hb x hx
  exact ⟨mul_le_mul_of_nonneg_left hs.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩

theorem physical_scale (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    a * shape α B x (critical ha h1 h B) ≤ physicalSquare ha h1 hb F x ∧
    physicalSquare ha h1 hb F x ≤ A * shape α B x (critical ha h1 h B) := by
  have hs := S.comparison F h B hb x hx
  rw [← (energy_rate h hb hx).1] at hs
  have he : energy F ha h1 (x,B) = physicalSquare ha h1 hb F x := by
    rw [physicalSquare,input_eq ha h1 hb hx.1]
    exact energy_physical F ⟨α,x,B,ha,h1,hx.1,hb⟩
  rwa [he] at hs

theorem zero_scale (h : Thin α F) (ht : 0 < t) (ht' : t ≤ critical ha h1 h 0)
    (hx : x ∈ Ioo 0 (critical ha h1 h 0)) :
    (a/R) * x ^ (2*α) * (critical ha h1 h 0 - x) ≤ physicalSquare ha h1 le_rfl F x ∧
    physicalSquare ha h1 le_rfl F x ≤ (A/t) * x ^ (2*α) * (critical ha h1 h 0 - x) := by
  let L := critical ha h1 h 0
  have hL : 0 < L := ht.trans_le ht'
  have he (z : ℝ) : z * shape α 0 x L = z/L * x ^ (2*α) * (L-x) := by
    simp only [shape,zero_mul,add_zero]
    field_simp
  have hs := S.physical_scale h (le_refl 0) hx
  rw [he,he] at hs
  have hs' (p q : ℝ) (hp : p ≤ q) :
      p * x ^ (2*α) * (L-x) ≤ q * x ^ (2*α) * (L-x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.1.le _))
      (sub_nonneg.mpr hx.2.le)
  exact ⟨(hs' _ _ (div_le_div_of_nonneg_left S.lo.le hL (S.bound F h 0 le_rfl))).trans hs.1,
    hs.2.trans (hs' _ _ (div_le_div_of_nonneg_left S.hi.le ht ht'))⟩

/-- Uniform small-frequency estimates for τ² and σ², valid for every
nonnegative shear satisfying the two-thirds condition. -/
theorem low (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hxx : x ≤ 2/3 * critical ha h1 h B) :
    let M := x ^ (2*α) + B * x ^ (-(1-α))
    let N := x ^ (2+2*α) + B * x ^ (1+α)
    a/3 * M ≤ q ha h1 h hb x ∧ q ha h1 h hb x ≤ A * M ∧
    a/3 * N ≤ growth ha h1 h hb x ^ 2 ∧ growth ha h1 h hb x ^ 2 ≤ A * N := by
  let L := critical ha h1 h B
  have hL := (critical_spec ha h1 h hb).pos
  have hw : x ∈ Ioo 0 L := ⟨hx,by unfold L; linarith only [hxx,hL]⟩
  have hlo : 1/3 ≤ 1 - x/L := by linarith only [(div_le_iff₀ hL).mpr hxx]
  have hhi : 1 - x/L ≤ 1 := sub_le_self _ (div_nonneg hx.le hL.le)
  have hh (z y : ℝ) (hz : 0 ≤ z)
      (he : a * ((1-x/L) * z) ≤ y ∧ y ≤ A * ((1-x/L) * z)) :
      a/3 * z ≤ y ∧ y ≤ A*z := by
    constructor
    · apply le_trans _ he.1
      linarith only [mul_le_mul_of_nonneg_left hlo (mul_nonneg S.lo.le hz)]
    · exact he.2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz hhi) S.hi.le)
  intro M N
  have hm := hh M _ (by unfold M; positivity) (S.comparison F h B hb x hw)
  have hn := hh N _ (by unfold N; positivity) (S.growth_comparison h hb hw)
  exact ⟨hm.1,hm.2,hn⟩

theorem regimes (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hxx : x ≤ 2/3 * critical ha h1 h B) :
    (B ≤ x ^ (1+α) →
      Real.sqrt (a/3) * x ^ (1+α) ≤ growth ha h1 h hb x ∧
      growth ha h1 h hb x ≤ Real.sqrt (2*A) * x ^ (1+α)) ∧
    (x ^ (1+α) ≤ B →
      Real.sqrt (a/3) * Real.sqrt (B * x ^ (1+α)) ≤ growth ha h1 h hb x ∧
      growth ha h1 h hb x ≤ Real.sqrt (2*A) * Real.sqrt (B * x ^ (1+α))) := by
  let u := x ^ (1+α)
  let v := growth ha h1 h hb x
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hv : 0 ≤ v := growth_nonneg ha h1 h hb hx
  have ha' := S.lo
  have hA := S.hi
  have hs : a/3 * (u^2+B*u) ≤ v^2 ∧ v^2 ≤ A * (u^2+B*u) := by
    have he : x ^ (2+2*α) = u^2 := by
      rw [show 2+2*α = (1+α)+(1+α) by ring,Real.rpow_add hx,sq]
    rw [← he]
    exact (S.low h hb hx hxx).2.2
  have haux (w : ℝ) (hw : 0 ≤ w) (hw' : w^2 ≤ u^2+B*u) (hw'' : u^2+B*u ≤ 2*w^2) :
      Real.sqrt (a/3) * w ≤ v ∧ v ≤ Real.sqrt (2*A) * w := by
    constructor
    · apply le_of_sq_le_sq _ hv
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans hs.1
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith only [hs.2,mul_le_mul_of_nonneg_left hw'' hA.le]
  constructor
  · intro hB
    apply haux u hu.le (le_add_of_nonneg_right (mul_nonneg hb hu.le))
    linarith only [mul_le_mul_of_nonneg_right hB hu.le]
  · intro hB
    refine haux (Real.sqrt (B*u)) (Real.sqrt_nonneg _) ?_ ?_
    · rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg u)
    · rw [Real.sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hB hu.le]

/-- Choose the interval from the derivative lemma without shrinking it
according to the front-dependent analytic continuation. -/
theorem data (W : Windows ha h1 k r b c C ε) (hf : F.ε ≤ ε) (h : Thin α F)
    (ht : 0 < t) (ht' : t ≤ critical ha h1 h 0) :
    let L := critical ha h1 h 0
    RateData α (L-r) L (min (a/R) c) (max (A/t) C)
      (Band.rate L (physicalSquare ha h1 le_rfl F)) := by
  intro L
  have h₀ := critical_spec ha h1 h (le_refl 0)
  have hR := S.bound F h 0 le_rfl
  have hbr := (h₀.bottom hR).branch (h.small ha h1)
  refine Band.data_of_estimates ha h₀.pos (div_pos S.lo S.radius) (div_pos S.hi ht)
    W.lower_pos (W.placement F h).2.1 (sub_lt_self _ W.width.1)
      (fun _ hx => S.zero_scale h ht ht' hx) hbr.2.2.1 ?_
  intro x hx
  have hp := ((W.frequency.1.trans (W.placement F h).1).trans hx.1)
  have hh := (W.right F hf h 0 ⟨le_rfl,W.shear.1.le⟩ x ⟨hx.1.le,hx.2⟩).2
  have he : physicalSquare ha h1 (le_refl 0) F =ᶠ[𝓝 x] fun y => energy F ha h1 (y,0) := by
    filter_upwards [lt_mem_nhds hp] with y hy
    rw [physicalSquare,input_eq ha h1 (le_refl 0) hy]
    exact (energy_physical F ⟨α,y,0,ha,h1,hy,le_rfl⟩).symm
  rw [he.deriv_eq]
  exact hh

end Scale

/-- Reducing the lower constant and enlarging the upper constant keeps
the frequency and shear windows unchanged. -/
theorem weaken (W : Windows ha h1 k r b c C ε) (ha' : 0 < a)
    (hac : a ≤ c) (hAC : C ≤ A) : Windows ha h1 k r b a A ε := by
  refine ⟨W.frequency,W.width,W.shear,ha',W.upper_pos.trans_le hAC,W.thickness,W.thin,
    W.placement,?_,?_⟩
  · intro F hf B hB x hx
    exact (mul_le_mul_of_nonneg_right hac (Real.rpow_nonneg hx.1.le _)).trans (W.left F hf B hB x hx)
  · intro F hf h B hB x hx
    have hs := W.right F hf h B hB x hx
    have hh := Icc_subset_Icc (neg_le_neg hAC) (neg_le_neg hac)
    exact ⟨hh hs.1,hh hs.2⟩

/-- The full set of choices common to all sufficiently thin profiles.
Only the central frequency L depends on the particular profile. -/
structure Selection {α : ℝ} (ha : 0 < α) (h1 : α < 1) (k r b c C ε t R : ℝ) : Prop where
  slopes : Windows ha h1 k r b c C ε
  lower : 0 < t
  upper : 0 < R
  span : ∀ F, ∀ h : Thin α F, critical ha h1 h 0 ∈ Icc t R
  data : ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F,
    let L := critical ha h1 h 0
    RateData α (L-r) L c C (Band.rate L (physicalSquare ha h1 le_rfl F))

theorem selection (ha : 0 < α) (h1 : α < 1) :
    ∃ k r b c C ε t R, Selection ha h1 k r b c C ε t R := by
  obtain ⟨a,A,R,S⟩ := scale ha h1
  obtain ⟨k,r,b,c,C,ε,W⟩ := windows ha h1
  obtain ⟨t,ht,ht'⟩ := Control.critical_lower ha h1
  have hc := lt_min (div_pos S.lo S.radius) W.lower_pos
  refine ⟨k,r,b,min (a/R) c,max (A/t) C,ε,t,R,weaken W hc (min_le_right ..)
    (le_max_right ..),ht,S.radius,fun F h => ⟨(ht' F h).le,S.bound F h 0 le_rfl⟩,?_⟩
  exact fun F hf h => S.data W hf h ht (ht' F h).le

/-- The μ cutoff, expressed without using the central frequency L. -/
def cutoff (r c : ℝ) := min 1 (Real.sqrt (c*r/2))

theorem cutoff_eq (r c L : ℝ) : muBound (L-r) L c = cutoff r c := by
  simp [muBound,cutoff]

namespace Selection
variable (S : Selection ha h1 k r b c C ε t R)
include S

/-- Nonemptiness with an arbitrarily small extra thickness restriction,
so that one front can later be used for the independent strip estimates. -/
theorem compatible_front {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Front, F.ε ≤ δ ∧ F.ε ≤ ε ∧ Thin α F := by
  obtain ⟨F,hF⟩ := front_exists (min δ ε) (lt_min hδ S.slopes.thickness.1)
    ((min_le_right ..).trans S.slopes.thickness.2)
  have he := hF.trans_le (min_le_right ..)
  exact ⟨F,hF.trans_le (min_le_left ..),he,S.slopes.thin F he⟩

theorem cutoff_mem : cutoff r c ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (Real.sqrt_pos.mpr (half_pos (mul_pos S.slopes.lower_pos S.slopes.width.1))),
    min_le_left ..⟩

theorem cutoff_sq : cutoff r c ^ 2 = min 1 (c*r/2) := by
  have hd := half_pos (mul_pos S.slopes.lower_pos S.slopes.width.1)
  rcases le_total (1:ℝ) (Real.sqrt (c*r/2)) with h | h
  · have hh := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow,Real.sq_sqrt hd.le] at hh
    rw [cutoff,min_eq_left h,min_eq_left hh,one_pow]
  · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [one_pow,Real.sq_sqrt hd.le] at hh
    rw [cutoff,min_eq_right h,min_eq_right hh,Real.sq_sqrt hd.le]

/-- The scale in the right-hand side of the other-root bound uses the
fixed width r. Both frequency bounds and both gap bounds are uniform. -/
theorem selected (hf : F.ε ≤ ε) (h : Thin α F) :
    let L := critical ha h1 h 0
    let τ := Band.rate L (physicalSquare ha h1 le_rfl F)
    let D := S.data F hf h
    ∀ μ ∈ Ioc (0:ℝ) (cutoff r c),
      let f := D.frequency μ
      0 < 3/4*t ∧ 3/4*t ≤ f ∧ f ≤ R ∧
      (∃! x, x ∈ Ico (L-r) L ∧ τ x = μ) ∧
      f ∈ Ico (L-r) L ∧ τ f = μ ∧ growth ha h1 h le_rfl f = f * μ ∧
      μ^2 / C ≤ L-f ∧ L-f ≤ μ^2 / c ∧
      (∃ x ∈ Ioo 0 (L-r), τ x = μ) ∧
      ∀ x ∈ Ioo 0 L, τ x = μ → x ≠ f →
        μ ^ (1/α) / (C*R) ^ (2*α)⁻¹ ≤ x ∧
        x ≤ μ ^ (1/α) / (c*r) ^ (2*α)⁻¹ := by
  obtain ⟨hl,hu⟩ := S.span F h
  have hs := ((S.data F hf h).select_band S.lower hl hu).2
  rw [cutoff_eq,sub_sub_cancel] at hs
  exact hs

/-- The coefficient of the quadratic term remains uniformly bounded.
The quartic remainder estimate is local to F. -/
theorem expansion (hf : F.ε ≤ ε) (h : Thin α F) :
    let L := critical ha h1 h 0
    let τ := Band.rate L (physicalSquare ha h1 le_rfl F)
    let D := S.data F hf h
    ∃ d ∈ Icc c C, Tendsto (fun x => -deriv (theta τ) x) (𝓝[<] L) (𝓝 d) ∧
      (fun μ => D.frequency μ - (L - μ^2/d)) =O[𝓝[>] (0:ℝ)] (fun μ => μ^4) := by
  intro L τ D
  have hL := critical_spec ha h1 h (le_refl 0)
  have hbr := (hL.bottom (S.span F h).2).branch (h.small ha h1)
  obtain ⟨f,hf',_,he⟩ := hbr.2.2.2.2.1
  apply D.expansion hf'.contDiffAt
  filter_upwards [Ioo_mem_nhdsLT hL.pos,he] with x hx hxe
  exact hxe.trans (Band.rate_sq (q := physicalSquare ha h1 le_rfl F) hx (hbr.1 x hx).1.le).symm


/-- Proposition 4.6, Step 1. In the upper window any strictly positive
final shear strictly lowers the fundamental mode, even if it turns stable. -/
theorem fundamental (hf : F.ε ≤ ε) (h : Thin α F) {μ : ℝ}
    (hμ : μ ∈ Ioc (0:ℝ) (cutoff r c)) (hB : B ∈ Ioc (0:ℝ) b) :
    let f := (S.data F hf h).frequency μ
    growth ha h1 h hB.1.le f < f*μ := by
  intro f
  obtain ⟨_,_,_,_,hin,_,he,_⟩ := S.selected hf h μ hμ
  exact (S.slopes.falls hf h (le_refl 0) hB.1 hB.2 hin).trans_eq he

/-- The hypotheses for the analytic exceptional-set argument, obtained
from the actual frozen rate and the two endpoint values at s_e and 0. -/
theorem exceptional (hf : F.ε ≤ ε) (h : Thin α F) {μ Be le k₁ : ℝ}
    (hμ : μ ∈ Ioc (0:ℝ) (cutoff r c)) (hB : B ∈ Ioc (0:ℝ) b) (hBe : 0 ≤ Be)
    (hk : k₁ < 1) (hle : (S.data F hf h).frequency μ ≤ le)
    (hcross : le < critical ha h1 h Be) :
    let f := (S.data F hf h).frequency μ
    Exceptional.Spectral
      (Exceptional.frozen (growth ha h1 h hB.1.le) k₁ μ f le (critical ha h1 h Be))
      (critical ha h1 h B / f) := by
  intro f
  have hd := critical_spec ha h1 h hB.1.le
  have hmono := (critical_decreases ha h1 h).antitoneOn
  have hu := hmono (mem_Ici.mpr (le_refl 0)) hB.1.le hB.1.le
  have he := hmono (mem_Ici.mpr (le_refl 0)) hBe hBe
  have hn : μ ≤ muBound (critical ha h1 h 0 - r) (critical ha h1 h 0) c := by
    rw [cutoff_eq]
    exact hμ.2
  have hq := (hd.bottom (hu.trans (S.span F h).2)).branch (h.small ha h1)
  exact Exceptional.spectral_of_frozen hk hμ.1 hd.pos hu he
    ((S.data F hf h).frequency_bounds hμ.1 hn).2.1 hle (S.fundamental hf h hμ hB) hcross
    Band.growth_left (fun _ h => Band.growth_right h) hq.2.2.2.2.2.1 hq.2.2.2.2.2.2

/-- In the strip parameters μ = L⁻⁴⁰ and Q = exp(log² L), both strict
comparisons are uniform. The near-terminal displacement is precisely
the hypothesis (Λ2), evaluated at s_e. -/
theorem exceptional_eventually :
    ∀ᶠ L : ℝ in atTop, ∀ F : Front, ∀ hf : F.ε ≤ ε, ∀ h : Thin α F,
    let μ := (L^40)⁻¹
    let f := (S.data F hf h).frequency μ
    ∀ le Be B k₁ : ℝ, ∀ hB : 0 < B, B ≤ Be → k₁ < 1 → f ≤ le →
    |le-f| + Be ≤ Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ) →
    Exceptional.Spectral
      (Exceptional.frozen (growth ha h1 h hB.le) k₁ μ f le (critical ha h1 h Be))
      (critical ha h1 h B / f) := by
  obtain ⟨M,hM⟩ := critical_lipschitz ha h1
  have ht : Tendsto (fun L : ℝ => (L^40)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40:ℕ) ≠ 0)).inv_tendsto_atTop
  have hz : Tendsto (fun L : ℝ => ((L^40)⁻¹)^2 / C) atTop (𝓝 0) := by
    simpa using (ht.pow 2).div_const C
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds S.cutoff_mem.1),
    hz.eventually (gt_mem_nhds S.slopes.shear.1),Band.shift_scale S.slopes.upper_pos M.coe_nonneg]
    with L hL hsmall hsmall' hshift
  intro F hf h μ f le Be B k₁ hB hBe hk hle hnear
  have hμ : μ ∈ Ioc (0:ℝ) (cutoff r c) := ⟨by unfold μ; positivity,hsmall.le⟩
  have he := (hB.trans_le hBe).le
  have he' := hBe.trans ((le_add_of_nonneg_left (abs_nonneg (le-f))).trans hnear)
  have hb' : B ≤ b := (he'.trans (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 1+(M:ℝ) by simp))).trans (hshift.le.trans hsmall'.le)
  have hdist := (hM F h).dist_le_mul 0 (mem_Ici.mpr le_rfl) Be (mem_Ici.mpr he)
  rw [Real.dist_eq, Real.dist_eq,abs_sub_comm (0:ℝ),sub_zero,abs_of_nonneg he] at hdist
  have hd := Band.large_scale_shift (S.data F hf h) M.coe_nonneg he hnear
    ((le_abs_self _).trans hdist) hshift
  have hn : μ ≤ muBound (critical ha h1 h 0 - r) (critical ha h1 h 0) c := by
    rw [cutoff_eq]
    exact hμ.2
  exact S.exceptional hf h hμ ⟨hB,hb'⟩ he hk hle
    (Band.below_early_threshold (S.data F hf h) hμ.1 hn hd)


/-- The low-window increment in the unnumbered remark following
Lemma 2.7. The lower bound uses the same uniform constant as 2.11. -/
theorem low_shift (hf : F.ε ≤ ε) (h : Thin α F) (hB : B ∈ Icc (0:ℝ) b)
    (hx : x ∈ Ioc (0:ℝ) k) :
    growth ha h1 h le_rfl x ^ 2 + c*B*x ^ (1+α) ≤ growth ha h1 h hB.1 x ^ 2 := by
  have hin (y : ℝ) (hy : y ∈ Icc (0:ℝ) B) : x ∈ Ioo 0 (critical ha h1 h y) := by
    obtain ⟨hk,_,hl⟩ := S.slopes.placement F h
    exact ⟨hx.1,(((hx.2.trans_lt hk).trans hl).trans_le
      ((critical_decreases ha h1 h).antitoneOn hy.1 S.slopes.shear.1.le (hy.2.trans hB.2)))⟩
  rcases hB.1.eq_or_lt with he | hp
  · subst B
    simp
  have hdiff : DifferentiableOn ℝ (fun y => energy F ha h1 (x,y)) (Icc 0 B) := by
    intro y hy
    have hc := (energy_rate h hy.1 (hin y hy)).2.2
    have hv : AnalyticAt ℝ (fun y => (x,y)) y := analyticAt_const.prod analyticAt_id
    exact (hc.comp (f := fun y => (x,y)) hv).differentiableAt.differentiableWithinAt
  obtain ⟨y,hy,hd⟩ := exists_deriv_eq_slope _ hp hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  have hh := S.slopes.left F hf y ⟨hy.1.le,hy.2.le.trans hB.2⟩ x hx
  change shearSlope F ha h1 x y =
    (energy F ha h1 (x,B) - energy F ha h1 (x,0))/(B-0) at hd
  rw [hd,sub_zero,le_div_iff₀ hp] at hh
  rw [growth_sq,growth_sq,← (energy_rate h (le_refl 0) (hin 0 ⟨le_rfl,hB.1⟩)).1,
    ← (energy_rate h hB.1 (hin B ⟨hB.1,le_rfl⟩)).1,Control.power_identity hx.1]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg x)]

/-- Sharpness of the strict-decrease condition. At a crossing the
clipped rates already agree with every larger shear. -/
theorem clipped_equal (h : Thin α F) {B' : ℝ} (hp : 0 < B) (hbb : B < B') (hb' : B' ≤ b) :
    let x := critical ha h1 h B
    x ∈ Ioo (critical ha h1 h 0 - r) (critical ha h1 h 0) ∧
    growth ha h1 h hp.le x = 0 ∧ growth ha h1 h (hp.trans hbb).le x = 0 := by
  intro x
  have hs := critical_decreases ha h1 h
  have hb₁ := (S.slopes.placement F h).2.2
  have hhigh := hs (mem_Ici.mpr (le_refl 0)) hp.le hp
  have hlow := hs.antitoneOn hp.le S.slopes.shear.1.le (hbb.le.trans hb')
  exact ⟨⟨hb₁.trans_le hlow,hhigh⟩,Band.growth_right le_rfl,
    Band.growth_right (hs.antitoneOn hp.le (hp.trans hbb).le hbb.le)⟩

end Selection

/-- Every fixed positive shear, not only one in the small-shear window,
dominates the unperturbed rate by an unbounded factor as κ ↓ 0. -/
theorem Scale.ratio (S : Scale ha h1 a A R) (h : Thin α F) (hp : 0 < B) :
    Tendsto (fun x => growth ha h1 h hp.le x / growth ha h1 h le_rfl x)
      (𝓝[>] 0) atTop := by
  have hb := (critical_spec ha h1 h hp.le).pos
  have h₀ := (critical_spec ha h1 h (le_refl 0)).pos
  have ha' := S.lo
  have hA := S.hi
  have hx : Tendsto (fun x : ℝ => x ^ (1+α)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuous_rpow_const (show 0 ≤ 1+α by positivity)
    simpa [Real.zero_rpow (show 1+α ≠ 0 by positivity)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  refine tendsto_atTop.2 ?_
  intro M
  have ht : Tendsto (fun x : ℝ => M^2 * A * x ^ (1+α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hx.const_mul (M^2*A)
  filter_upwards [Ioo_mem_nhdsGT (mul_pos (show (0:ℝ)<2/3 by norm_num) hb),
    Ioo_mem_nhdsGT (mul_pos (show (0:ℝ)<2/3 by norm_num) h₀),
    ht.eventually (gt_mem_nhds (show 0 < a/3*B by positivity))] with x hxb hx₀ hh
  have hxx : x ∈ Ioo 0 (critical ha h1 h 0) := ⟨hx₀.1,by linarith only [hx₀.2,h₀]⟩
  have hg : 0 < growth ha h1 h le_rfl x := by
    rw [growth_identity h (le_refl 0) hxx]
    exact mul_pos hx₀.1 (Real.sqrt_pos.mpr (energy_rate h le_rfl hxx).2.1)
  have h1' := (S.low h hp.le hxb.1 hxb.2.le).2.2.1
  have h2' := (S.low h (le_refl 0) hx₀.1 hx₀.2.le).2.2.2
  rw [zero_mul,add_zero,show 2+2*α = (1+α)+(1+α) by ring,Real.rpow_add hxx.1] at h2'
  apply (le_div_iff₀ hg).mpr
  apply le_of_sq_le_sq _ (growth_nonneg ha h1 h hp.le hx₀.1)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2' (sq_nonneg M),
    mul_le_mul_of_nonneg_right hh.le (Real.rpow_nonneg hxx.1.le (1+α)),h1',
    mul_nonneg ha'.le (Real.rpow_nonneg hxx.1.le (2+2*α))]

end Gsqg.UniformSelection
