module

public import Gsqg.LevelGraph
public import Gsqg.EarlyExistence

@[expose] public section

/-!
# Vertical displacement in Lemma 5.10

The initial velocity bound for cutoff d may be arbitrarily large. A
finite induction with a step depending on that coarse bound extends the
support control a little at a time. The improved displacement uses the
kernel mass on an infinite strip and is independent of d.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.EarlyVertical
open EarlyKernel EarlyTensor EarlyCoordinates ScaledKernel EarlyUnique Transport
open EarlyTransport (read_at)
open EarlyChain (Original)

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α d c₀ S : ℝ} {ρ : ℝ → ℝ}

/-- The gSQG bound on the full, horizontally unbounded strip. -/
theorem strip_velocity (hα : 0 < α) (h1 : α < 1) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ → ∀ f : Point → ℝ,
      (∀ x, ‖f x‖ ≤ 1) → (∀ x, f x ≠ 0 → |x.2| ≤ 5/4) →
      ∀ x, ‖Kernel.convolve (Kernel.velocity (Kernel.potential α c₀ ρ σ)) f x‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := Kernel.velocity_bounds α c₀ hρ hs
  have hα' : 0 < 1-α := sub_pos.mpr h1
  refine ⟨B*((8/(1-α) + 4*(1+1/α)) * (5/4:ℝ)^(1-α)),by positivity,?_⟩
  intro σ hσ f hf hsup x
  let D := {z : Point | |z.2 - x.2| ≤ 5/4}
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hi,hm⟩ := Kernel.strip_mass hα h1 (by norm_num : (0:ℝ) < 5/4) x.2
  have hI : Integrable (D.indicator (Kernel.singular α)) := (integrable_indicator_iff hD).mpr hi
  rw [← integral_indicator hD] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hB.le)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hI.const_mul B)
  have hne : ∀ᵐ z : Point, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with z hz
  by_cases hfz : f (x-z) = 0
  · rw [hfz,zero_smul,norm_zero]
    exact mul_nonneg hB.le (indicator_nonneg (fun y _ => Kernel.singular_nonneg α y) _)
  · have hzD : z ∈ D := by
      change |z.2-x.2| ≤ _
      rw [abs_sub_comm]
      exact hsup _ hfz
    rw [indicator_of_mem hzD,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hb σ hσ z hz).1

variable {H : ℝ → ℝ} {X : ℝ → Point} {u : Domain S → Point} {K : ℝ}

/-- A vertical speed bound along just the relevant suffix of a trajectory
implies the integrated displacement estimate. -/
theorem displacement (hX : Trajectory S (EarlyTransport.read u) X)
    (t : Time S) (hH : ContinuousOn H (Icc 0 S))
    (hb : ∀ r : Time S, t.val ≤ r.val → ‖(u (r,X r)).2‖ ≤ H r) :
    ‖(X t).2 - (X S).2‖ ≤ ∫ r in t.val..S, H r := by
  let F := fun r => (X r).2 - (X S).2
  let G := fun r => ∫ y in r..S, H y
  have hd (r : Time S) : HasDerivWithinAt G (-H r) (Icc 0 S) r := by
    have := Fact.mk r.property
    exact intervalIntegral.integral_hasDerivWithinAt_left
      ((hH.mono (Icc_subset_Icc r.property.1 le_rfl)).intervalIntegrable_of_Icc r.property.2)
      (hH.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
      (hH.continuousWithinAt r.property)
  have hmono {f : ℝ → ℝ} (hf : ∀ r : Time S, t.val ≤ r.val →
      ∃ d, HasDerivWithinAt f d (Icc 0 S) r ∧ 0 ≤ d) : f t ≤ f S := by
    have hh : ∀ r ∈ Icc t.val S, ∃ d, HasDerivWithinAt f d (Icc t.val S) r ∧ 0 ≤ d := by
      intro r hr
      have hsub := Icc_subset_Icc t.property.1 (le_refl S)
      obtain ⟨d,h,hh⟩ := hf ⟨r,hsub hr⟩ hr.1
      exact ⟨d,h.mono hsub,hh⟩
    choose! d h he using hh
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (HasDerivWithinAt.continuousOn h)
      (fun r hr => (h r (interior_subset hr)).mono interior_subset)
      (fun r hr => he r (interior_subset hr))
      (left_mem_Icc.mpr t.property.2) (right_mem_Icc.mpr t.property.2) t.property.2
  have hf (r : Time S) : HasDerivWithinAt F (u (r,X r)).2 (Icc 0 S) r := by
    have hr := hX r r.property
    rw [read_at _ r] at hr
    exact hr.snd.sub_const _
  have h₁ : F t - G t ≤ F S - G S := by
    apply hmono (f := fun r => F r - G r)
    intro r hr
    have h := hb r hr
    rw [Real.norm_eq_abs,abs_le] at h
    exact ⟨_,(hf r).sub (hd r),sub_nonneg.mpr h.1⟩
  have h₂ : -F t - G t ≤ -F S - G S := by
    apply hmono (f := fun r => -F r - G r)
    intro r hr
    have h := hb r hr
    rw [Real.norm_eq_abs,abs_le] at h
    exact ⟨_,(hf r).neg.sub (hd r),sub_nonneg.mpr (neg_le_neg h.2)⟩
  have hgs : G S = 0 := by simp [G]
  have hfs : F S = 0 := by simp [F]
  change ‖F t‖ ≤ G t
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem coarse (hu : BddJet 1 K u) (hX : Trajectory S (EarlyTransport.read u) X)
    (t s : Time S) :
    ‖(X t).2 - (X s).2‖ ≤ K * ‖t.val - s.val‖ := by
  apply (norm_snd_le (X t - X s)).trans
  exact (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    hX (fun r hr => by rw [read_at _ ⟨r,hr⟩]; exact hu.bound _) s.property t.property

variable {w : Domain S → ℝ} {L : ℝ}

def Supported (w : Domain S → ℝ) (t : Time S) (b : ℝ) : Prop :=
  ∀ x, w (t,x) ≠ 0 → |x.2| ≤ b

def Carried (w : Domain S → ℝ) (u : Domain S → Point) : Prop :=
  ∀ X, Trajectory S (EarlyTransport.read u) X → ∀ t s : Time S,
    w (t,X t) = w (s,X s)

theorem carried (hw : BddJet 1 L w)
    (he : ∀ t : Time S, ∀ x, HasDerivWithinAt (fun r => EarlyTransport.read w r x)
      (-(Dx w (t,x) (u (t,x)))) (Icc 0 S) t) : Carried w u := by
  intro X hX t s
  have h := (EarlyChain.trace w u hw he hX t).trans (EarlyChain.trace w u hw he hX s).symm
  rwa [read_at _ t,read_at _ s] at h

/-- No compactness of the support in the horizontal direction is needed.
Enlarge a controlled suffix by a fixed positive step on the basis of
the coarse bound and then improve the margin with the integrated speed. -/
theorem support (hS : 0 ≤ S) (hu : BddJet 1 K u) (hw : Carried w u)
    (ht : Supported w ⟨S,right_mem_Icc.mpr hS⟩ (114/100))
    (hc : ContinuousOn H (Icc 0 S))
    (hi : ∀ t : Time S, (∫ r in t.val..S, H r) ≤ 1/100)
    (hv : ∀ t, Supported w t (5/4) → ∀ x, ‖(u (t,x)).2‖ ≤ H t) :
    ∀ t, Supported w t (115/100) := by
  let T : Time S := ⟨S,right_mem_Icc.mpr hS⟩
  have hK := (norm_nonneg _).trans (hu.bound (T,0))
  let δ := (1/20)/(K+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : K*δ ≤ 1/20 := by
    have he : δ*(K+1) = 1/20 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hstep (n : ℕ) : ∀ t : Time S, S-t.val ≤ n*δ → Supported w t (115/100) := by
    induction n with
    | zero =>
      intro t ht' x hx
      simp only [Nat.cast_zero,zero_mul] at ht'
      have he : t = T := Subtype.ext (le_antisymm t.property.2 (by
        change S ≤ t.val
        linarith))
      rw [he] at hx
      exact (ht x hx).trans (by norm_num)
    | succ n ih =>
      have hpre (r : Time S) (hr : S-r.val ≤ (n+1:ℕ)*δ) : Supported w r (5/4) := by
        intro x hx
        let s : Time S := ⟨max r.val (S-n*δ),
          r.property.1.trans (le_max_left _ _),
          max_le r.property.2 (sub_le_self _ (by positivity))⟩
        have hrs : S-s.val ≤ n*δ := by
          have : S-n*δ ≤ s.val := le_max_right _ _
          linarith
        have hs : ‖r.val - s.val‖ ≤ δ := by
          have h₁ : r.val ≤ s.val := le_max_left _ _
          have h₂ : s.val ≤ r.val + δ := by
            apply max_le (le_add_of_nonneg_right hδ.le)
            rw [Nat.cast_add,Nat.cast_one] at hr
            linarith
          rw [Real.norm_eq_abs,abs_le]
          constructor <;> linarith
        obtain ⟨X,hX,rfl⟩ := characteristic hu r x
        rw [hw X hX r s] at hx
        have h₁ := ih s hrs _ hx
        have h₂ := (coarse hu hX r s).trans
          ((mul_le_mul_of_nonneg_left hs hK).trans hsmall)
        rw [Real.norm_eq_abs] at h₂
        linarith [abs_sub_abs_le_abs_sub (X r).2 (X s).2]
      intro t hnt x hx
      obtain ⟨X,hX,rfl⟩ := characteristic hu t x
      rw [hw X hX t T] at hx
      have h₁ := ht (X S) hx
      have h₂ := (displacement hX t hc
        (fun r hr => hv r (hpre r ((sub_le_sub_left hr S).trans hnt)) _)).trans (hi t)
      rw [Real.norm_eq_abs] at h₂
      linarith [abs_sub_abs_le_abs_sub (X t).2 (X S).2]
  obtain ⟨n,hn⟩ := exists_nat_ge (S/δ)
  exact fun t => hstep n t ((sub_le_self _ t.property.1).trans ((div_le_iff₀ hδ).mp hn))

/-- The values include both the two-sided range and the exact plateaux. -/
def Profile (w : Domain S → ℝ) (t : Time S) (a b : ℝ) : Prop :=
  ∀ x, w (t,x) ∈ Icc (0:ℝ) 1 ∧ (|x.2| ≤ a → w (t,x) = 1) ∧
    (b ≤ |x.2| → w (t,x) = 0)

theorem profile (hS : 0 ≤ S) (hu : BddJet 1 K u) (hw : Carried w u)
    (ht : Profile w ⟨S,right_mem_Icc.mpr hS⟩ (86/100) (114/100))
    (hc : ContinuousOn H (Icc 0 S))
    (hi : ∀ t : Time S, (∫ r in t.val..S, H r) ≤ 1/100)
    (hv : ∀ t, (∀ x, ‖w (t,x)‖ ≤ 1) → Supported w t (5/4) →
      ∀ x, ‖(u (t,x)).2‖ ≤ H t) :
    ∀ t, Profile w t (85/100) (115/100) := by
  let T : Time S := ⟨S,right_mem_Icc.mpr hS⟩
  have h₀ (t : Time S) (x : Point) : w (t,x) ∈ Icc (0:ℝ) 1 := by
    obtain ⟨X,hX,rfl⟩ := characteristic hu t x
    rw [hw X hX t T]
    exact (ht (X S)).1
  have h₁ (t : Time S) (x : Point) : ‖w (t,x)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (h₀ t x).1]
    exact (h₀ t x).2
  have hs : Supported w T (114/100) :=
    fun x hx => le_of_not_ge (mt (ht x).2.2 hx)
  have h₂ := support hS hu hw hs hc hi (fun t => hv t (h₁ t))
  intro t x
  refine ⟨h₀ t x,?_,?_⟩
  · intro hx
    obtain ⟨X,hX,rfl⟩ := characteristic hu t x
    rw [hw X hX t T]
    apply (ht (X S)).2.1
    have h₃ := (displacement hX t hc
      (fun s _ => hv s (h₁ s) (fun y hy => (h₂ s y hy).trans (by norm_num)) _)).trans (hi t)
    rw [Real.norm_eq_abs,abs_sub_comm] at h₃
    linarith [abs_sub_abs_le_abs_sub (X S).2 (X t).2]
  · intro hx
    obtain ⟨X,hX,rfl⟩ := characteristic hu t x
    rw [hw X hX t T]
    apply (ht (X S)).2.2
    have h₃ := (displacement hX t hc
      (fun s _ => hv s (h₁ s) (fun y hy => (h₂ s y hy).trans (by norm_num)) _)).trans (hi t)
    rw [Real.norm_eq_abs] at h₃
    linarith [abs_sub_abs_le_abs_sub (X t).2 (X S).2]

variable {a c ν χ r : ℝ → ℝ} {g : Point → Point}
    {V : Domain S → Point} {C M A ε : ℝ}

def StripBound (g : Point → Point) (C : ℝ) : Prop :=
  ∀ f : Point → ℝ, (∀ x, ‖f x‖ ≤ 1) → (∀ x, f x ≠ 0 → |x.2| ≤ 5/4) →
    ∀ x, ‖Kernel.convolve g f x‖ ≤ C

theorem profile_lift (hp : ∀ t : Time S, 0 < a t) (t : Time S) (b B : ℝ) :
    Profile (EarlyChain.liftScalar a c w) t b B ↔ Profile w t b B := by
  constructor
  · intro h x
    have h₀ := h (frame (a t) (c t) x)
    simp only [EarlyChain.liftScalar, reverse_frame (hp t)] at h₀
    simpa only [frame_apply] using h₀
  · intro h x
    simpa only [EarlyChain.liftScalar, reverseFrame, frame_apply] using
      h (reverseFrame (a t) (c t) x)

theorem speed (hp : ∀ t : Time S, 0 < a t)
    (hg : StripBound g C) (hν : ∀ t : Time S, 0 ≤ ν t)
    (hV : ∀ p, ‖(V p).2‖ ≤ ε)
    (t : Time S) (hw : ∀ x, ‖w (t,x)‖ ≤ 1) (hs : Supported w t (5/4))
    (x : Point) :
    ‖(velocity (kernel g a c ν) (EarlyChain.liftField a c V) w (t,x)).2‖ ≤
      ν t * C + ε := by
  let y := reverseFrame (a t) (c t) x
  have hv := EarlyChain.lift_velocity (ν := ν) (g := g) (w := w) (c := c) (V := V) hp t y
  have he : P a c t y = x := frame_reverse (hp t) (c t) x
  rw [he] at hv
  change ‖(Kernel.convolve (kernel g a c ν t) (fun z => w (t,z)) x +
    EarlyChain.liftField a c V (t,x)).2‖ ≤ _
  rw [hv,P,frame_apply]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (hV (t,y))
  have hb := hg (fun z => EarlyChain.pull a c w (t,z))
    (fun z => hw (P a c t z))
    (fun z hz => by simpa only [P,frame_apply] using hs (P a c t z) hz) y
  apply (norm_snd_le _).trans
  rw [norm_smul,Real.norm_of_nonneg (hν t)]
  exact mul_le_mul_of_nonneg_left hb (hν t)

theorem integrated_speed (hC : 0 ≤ C) (hν : ∀ t : Time S, 0 ≤ ν t)
    (hc : ContinuousOn ν (Icc 0 S)) (hε : 0 ≤ ε)
    (hsmall : (∫ r in (0:ℝ)..S, ν r) * C + S*ε ≤ 1/100)
    (t : Time S) : (∫ r in t.val..S, ν r * C + ε) ≤ 1/100 := by
  have hS := t.property.1.trans t.property.2
  have hi : IntervalIntegrable (fun y => ν y * C) volume 0 S :=
    (hc.mul (g := fun _ => C) continuousOn_const).intervalIntegrable_of_Icc hS
  have hεi : IntervalIntegrable (fun _ => ε) volume 0 S := intervalIntegrable_const
  apply le_trans (intervalIntegral.integral_mono_interval
    t.property.1 t.property.2 le_rfl _ (hi.add hεi))
  · rw [intervalIntegral.integral_add hi hεi,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact hsmall
  · apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall fun x hx =>
      add_nonneg (mul_nonneg (hν ⟨x,hx.1.le,hx.2⟩) hC) hε

/-- The support bootstrap applies to every solution on the closed
physical time interval, not only to the Picard iterates. -/
theorem physical_profile (hS : 0 ≤ S) (hp : ∀ t : Time S, 0 < a t)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (hk : GoodKernel (S := S) M (kernel g a c ν))
    (hV : BddJet 1 A V) (hw : BddJet 1 K w)
    (he : Original g ν χ r V w)
    (ht : Profile w ⟨S,right_mem_Icc.mpr hS⟩ (86/100) (114/100))
    (hg : StripBound g C) (hC : 0 ≤ C) (hν : ∀ t : Time S, 0 ≤ ν t)
    (hνc : ContinuousOn ν (Icc 0 S)) (hε : 0 ≤ ε)
    (hext : ∀ p, ‖(V p).2‖ ≤ ε)
    (hsmall : (∫ y in (0:ℝ)..S, ν y) * C + S*ε ≤ 1/100) :
    ∀ t, Profile w t (85/100) (115/100) := by
  have ha' : ContinuousOn a (Icc 0 S) := fun u hu => (ha ⟨u,hu⟩).continuousWithinAt
  have hc' : ContinuousOn c (Icc 0 S) := fun u hu => (hc ⟨u,hu⟩).continuousWithinAt
  obtain ⟨_,hx⟩ := exterior_bound ha' hp hc' (V := EarlySmooth.jet V) hV
  obtain ⟨_,hw'⟩ := EarlyChain.lift_bdd ha' hp hc' hw
  have hu := velocity_bounded (ext := EarlyChain.liftField a c V) hk hx hw'
  have hcar := carried (u := velocity (kernel g a c ν) (EarlyChain.liftField a c V)
      (EarlyChain.liftScalar a c w)) hw'
    ((EarlyChain.equation_iff (V := V) (g := g) (ν := ν) hw' hp ha hc).mpr
      (by rwa [EarlyChain.pull_lift hp]))
  have h := profile hS hu hcar ((profile_lift (c := c) hp _ _ _).mpr ht)
    ((hνc.mul continuousOn_const).add continuousOn_const)
    (integrated_speed hC hν hνc hε hsmall) (speed hp hg hν hext)
  exact fun t => (profile_lift (c := c) hp t _ _).mp (h t)

/-- The exact margins of Lemma 5.10 with the original gSQG velocity.
The constant is chosen before the cutoff scale and time interval. -/
theorem gsqg_profile (hα : 0 < α) (h1 : α < 1) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S d A K ε : ℝ} {a χ r ν : ℝ → ℝ}
      {V : Domain S → Point} {w : Domain S → ℝ} (hS : 0 ≤ S),
      0 < d → (∀ t : Time S, 0 < a t) →
      (∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t) →
      ContinuousOn r (Icc 0 S) → ContinuousOn ν (Icc 0 S) →
      (∀ t : Time S, 0 ≤ ν t) → 0 ≤ ε → (∀ p, ‖(V p).2‖ ≤ ε) →
      (∫ y in (0:ℝ)..S, ν y) * C + S*ε ≤ 1/100 →
      BddJet 1 A V → BddJet 1 K w →
      Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹)) ν χ r V w →
      Profile w ⟨S,right_mem_Icc.mpr hS⟩ (86/100) (114/100) →
      ∀ t, Profile w t (85/100) (115/100) := by
  obtain ⟨C,hC,hg⟩ := strip_velocity hα h1 c₀ hρ hs
  refine ⟨C,hC,?_⟩
  intro S d A K ε a χ r ν V w hS hd hp ha hr hνc hν hε hext hsmall hV hw he ht
  have hca : ContinuousOn a (Icc 0 S) := fun t h => (ha ⟨t,h⟩).continuousWithinAt
  obtain ⟨_,_,hk⟩ := early_kernel (continuousOn_iff_continuous_domRestrict.mp hca) hp
    (continuousOn_iff_continuous_domRestrict.mp (shear_cont hca hr))
    (continuousOn_iff_continuous_domRestrict.mp hνc) hα h1 hd c₀ hρ hs
  exact physical_profile hS hp ha (shear_deriv hca hr) hk hV hw he ht
    (hg d⁻¹ (inv_nonneg.mpr hd.le)) hC.le hν hνc hε hext hsmall

/-- The margins already proved for the late level graph suffice, even
without the extra 0.005 of slack at either edge used in the manuscript. -/
theorem profile_of_level {e t : ℝ} {I : Set ℝ} {p lam : ℝ → ℝ}
    {Z : LevelGraph.Point → ℝ} (hS : 0 ≤ S)
    (A : LevelGraph.Admissible e I p Z) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hz : ∀ x, ∀ y ∈ LevelGraph.bands e, Z ((t,-x),-y) = -Z ((t,x),y))
    (hpos : ∀ y ∈ LevelGraph.plus e, 0 ≤ p y)
    (hmass : (∫ y in LevelGraph.plus e, p y) = 1)
    (hw : ∀ x, w (⟨S,right_mem_Icc.mpr hS⟩,x) =
      LevelGraph.W p lam Z ((t,x.1),x.2)) :
    Profile w ⟨S,right_mem_Icc.mpr hS⟩ (86/100) (114/100) := by
  intro x
  rw [hw]
  exact A.W_bounds hi ht x.1 x.2 hz hpos hmass

end Gsqg.EarlyVertical
