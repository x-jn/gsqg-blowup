module

public import Gsqg.ComparisonForcingFamily
public import Gsqg.ComparisonForcingStage
public import Gsqg.LateQuadraticMass
public import Gsqg.LateQuadraticLimit
public import Gsqg.LateShearFamily

@[expose] public section

/-!
# The three smallness hypotheses in the physical family

We check them for every correction in the closed contraction ball.
The varying and the terminal pair use the same seed as the original
tower. Constant extension before the start preserves the joint bounds.
-/
noncomputable section
namespace Gsqg.ComparisonForcingMass
namespace Calculation
/-! Both windows are used for the varying waves and the frozen tail. -/
open Set MeasureTheory
open LateQuadraticMass
open SourceCouplingInputs (FieldPath Slice Packet mainSize tailSize)
open SourceCouplingPrice (radiusBound Rates radius_pos)
open SourceQuadraticWindows (Physical Budget cap cap_large)
open LateSpace (Params Space)
open LateContraction (ball)
open LateQuadraticLimit (Small Input)
open LateSymbolLimit (clock)
open EarlySpectral (Scale)
open Weighted (Front both)
open VerticalJet (Jet)
open WaveTrace (Strip)
open Mixed (mixed)
open scoped GraphFront
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000
variable {I : Set ℝ} [CompactSpace I] {B : Front} {p : Params}
  {Λ c₀ f M Y V N : ℝ} {n₆ n₇ : ℕ}

/-- The stronger joint bound in Step 3(b) permits replacing the input
by the limiting graph at up to twice the limiting frequency scale. -/
def Tight {e : ℝ} (A : C(I,ℝ)) (u : Input I e) :=
  (∫ k, ⨆ t : I, (1 + A t * |k|) * ‖u k t‖ ∂mixed) ≤ 1/128

theorem Tight.small {A : C(I,ℝ)} {e : ℝ} {u : Input I e} (h : Tight A u) :
    Small A u :=
  le_trans h (by norm_num : (1:ℝ)/128 ≤ 1/64)

theorem tight {A : C(I,ℝ)} {e a : ℝ} {u : Input I e}
    (hA : ∀ t, 0 ≤ A t) (ha : 0 ≤ a) (hu : Cost A u a) (he : a ≤ 1/128) :
    Tight A u :=
  (hu.integral (L1.integrable_coeFn u) hA ha).trans he

theorem combine {A : C(p.I,ℝ)} {e : ℝ} {b ℓ t z g : Input p.I e}
    (r : Rates p Λ (SourceCouplingInputs.size M Y V N) 0)
    (hA : ∀ t, 0 ≤ A t) (hf : 0 ≤ f)
    (hb : Cost A b (radiusBound p * max M 0))
    (hℓ : Cost A ℓ ((radiusBound p + 2*radiusBound p) * mainSize Y V))
    (ht : Cost A t ((radiusBound p + 2*radiusBound p) * tailSize Y N))
    (hz : Cost A z (1/512))
    (hg : Cost (ContinuousMap.const _ f) g (radiusBound p * mainSize Y V))
    (ht' : Cost (ContinuousMap.const _ f) t
      ((radiusBound p + 2*radiusBound p) * tailSize Y N)) :
    Tight A b ∧ Tight A (b+ℓ+t+z) ∧ Tight (ContinuousMap.const _ f) (g+t) := by
  have hm : 0 ≤ max M 0 := le_max_right _ _
  have hl : 0 ≤ mainSize Y V := zero_le_one.trans (le_max_left _ _)
  have hu : 0 ≤ tailSize Y N := zero_le_one.trans (le_max_left _ _)
  have hp := radius_pos p
  have hs := r.size
  unfold SourceCouplingInputs.size at hs
  have hp₀ := mul_nonneg hp.le hm
  have hp₁ := mul_nonneg hp.le hl
  have hp₂ := mul_nonneg hp.le hu
  have hc := Cost.plus (u := b) (v := ℓ) hp₀ (by positivity) hb hℓ
  have hd := Cost.plus (u := b+ℓ) (v := t) (by positivity) (by positivity) hc ht
  have he := Cost.plus (u := b+ℓ+t) (v := z) (by positivity) (by norm_num) hd hz
  have hj := Cost.plus (u := g) (v := t) hp₁ (by positivity) hg ht'
  refine ⟨tight (u := b) hA hp₀ hb ?_,tight (u := b+ℓ+t+z) hA (by positivity) he ?_,
    tight (u := g+t) (fun _ => hf) (by positivity) hj ?_⟩ <;> linarith only [hp₀,hp₁,hp₂,hs]

open StripWaveAssembly (mode)
open WaveVarying (modes)
open LateQuadraticLimit (frozen)

theorem assembled {u : FieldPath B} {v : ℝ → Slice B} {Z : ℕ → ℤ → Jet (both B) 2}
    {b ℓ t g a : Input p.I B.ε}
    (w : Strip p.T p.Q Λ f) (hs : w.start = p.a)
    (h : Packet p w.κ u v Z f M Y V N)
    (hp : Physical p c₀ f Λ n₆ n₇ w.κ w.B)
    (r : Rates p Λ (SourceCouplingInputs.size M Y V N) 0)
    (d : Budget Y p.L 8 (2 * ball p.Q))
    (hY : f ≤ Y) (hV : 0 ≤ V)
    (hb : Tracks p u b) (hℓ : Tracks p (modes v) ℓ)
    (ht : Tracks p (mode p.L f Z) t)
    {G : C(Scale p.Q,Jet (both B) 1)} (hG : ‖G‖ ≤ radiusBound p * V)
    (hg : g =ᵐ[mixed] EarlyModes.pair G)
    (z : Space B p) (hz : ‖z‖ ≤ ball p.Q)
    (ha : a =ᵐ[mixed] LateSynthesis.U z) :
    Tight (clock w).val b ∧ Tight (clock w).val (b+ℓ+t+a) ∧
    Tight (frozen p.Q f) (g+t) := by
  have hA := under (p := p) w hs
  have hC := under_const (p := p) w hs
  have hf := w.data.frequency.le
  have hj := hp.slab.join
  have hc : 0 ≤ cap Y p.L := (by norm_num : (0:ℝ) ≤ 4).trans (cap_large _ p.hL)
  have hcap : cap Y p.L * ‖z‖ ≤ 1/512 := by
    have hr : (p.L ^ 70)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
    linarith only [hr,d.jets,mul_le_mul_of_nonneg_left hz hc]
  have hcost := correction _ hA z (r.good.bounded hp.slab hY)
  have hsmall : Cost (clock w).val a (1/512) :=
    le_trans (hcost.congr ha) (ENNReal.ofReal_le_ofReal hcap)
  exact combine (b := b) (ℓ := ℓ) (t := t) (z := a) (g := g) r (fun t => (hA t).1) hf
    (slow h r hA hb) (LateQuadraticMass.main h r hj hA hℓ) (LateQuadraticMass.tail h r hj hA ht)
    hsmall ((LateQuadraticMass.first (p := p) G hf hY hV hG).congr hg)
    (LateQuadraticMass.tail h r hj hC ht)

end Calculation

open ComparisonForcingParts (Selected Slow weighted leading_output tail_output nonpos)
open ComparisonForcingFamily (Paths family)
open ComparisonForcingRadius (firstPath firstPath_continuous first_output)
open LateQuadraticMass (Tracks join_mem Prices)
open LateShearProfiles (row row_ae)
open LateExteriorBounds (sample)
open LateSourceLimit (SmallAt input)
open LateSpectralLimit (Disc)
open LateSpace (Params)
open EarlySpectral (Scale Fourier)
open SourceCouplingInputs (FieldPath)
open SourceCouplingPrice (radiusBound radius_pos)
open Mixed (mixed)
open scoped GraphFront
open ComparisonSpectral (Clock WeightedSpace)
open Set Filter MeasureTheory
open Weighted (Front)
open ComparisonWaves (Waves)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (freq clock physical)
open EarlyUniform (rate)
open ComparisonLateOn (Λ strip params time_eq)
open SlowFixedContinuous (retime)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open SourceShearWindows (inverseClock)
open SourceCouplingSlow (path loss)

set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {Z : a.enlarge.space → Clock (time (a.L 0))}
  {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
  {R Z₀ C' B M : ℝ} {k : ℕ}

theorem tracks {p : Params} {V : FieldPath P} {F : Fourier p.Q P.ε}
    (h : Integrable F mixed)
    (he : ∀ᵐ k ∂mixed, ∀ r t : Scale p.Q, r.val ≤ t.val → t.val = p.a → F k r = F k t)
    (hc : ∀ t : Icc p.a 0, (fun k => sample p (row P F h) k t) =ᵐ[mixed] V t) :
    Tracks p V (h.toL1 F) := by
  intro t
  filter_upwards [h.coeFn_toL1,row_ae P F h,he,hc ⟨p.join t,join_mem p t⟩] with k hk hr ht hv
  change row P F h k (p.clamp (max p.a (t:ℝ))) = V (p.join t) k at hv
  rw [p.clamp_max,hr] at hv
  have hx : F k t = F k (p.join t) := by
    rcases le_total (t:ℝ) p.a with ht'|ht'
    · exact ht t (p.join t) (le_max_right _ _) (max_eq_left ht')
    · exact congrArg (F k) (Subtype.ext (max_eq_right ht').symm)
  rw [hk,hx,← hv,LinearIsometryEquiv.norm_map]

variable (A : ComparisonSourceScale.Data ha hu hf he (L (a.L 0) n)
    f c₀ c C τ U D V N R Z₀ C' lo B M n₆ n₇ k)
    (w : Waves P he b U D V N)

open StripWave (amplitude_pos amplitude_le)

theorem first (x : a.enlarge.space) :
    ‖EarlyModes.path (Q (a.L 0) (n+1)) (nonpos b) (z := fun _ => firstPath w)
      (fun _ => (firstPath_continuous w).continuousOn) x‖ ≤
      radiusBound (params A.prepared w x) * V := by
  have hp := radius_pos (params A.prepared w x)
  refine (ContinuousMap.norm_le _ (mul_nonneg hp.le A.pos.le)).mpr ?_
  intro t
  let r := max (ComparisonTerminalAssembly.start b x) (t:ℝ)
  have hr : r ≤ 0 := max_le (nonpos b x) t.property.2
  change ‖firstPath w r‖ ≤ _
  rw [firstPath,norm_smul,Real.norm_of_nonneg (amplitude_pos w.large _ _).le,norm_neg]
  exact mul_le_mul (amplitude_le w.large w.positive hr) (w.bound x) (norm_nonneg _) hp.le

theorem tight (pay : Prices lo U V N (Λ a.α) c₀ n₆ n₇ (L (a.L 0) n))
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b)) (V₀ V₁ : Paths a n)
    (x : a.enlarge.space) (z : Disc P (params A.prepared w x)) :
    let W := strip w x
    let H := family w hs V₀ V₁ x
    Calculation.Tight (LateSymbolLimit.clock W).val H.slow ∧
    Calculation.Tight (LateSymbolLimit.clock W).val (LateSourceLimit.graph H (input z.val)) ∧
    Calculation.Tight (LateQuadraticLimit.frozen (Q (a.L 0) (n+1)) f)
      (LateSourceLimit.frozenGraph H) := by
  let p := params A.prepared w x
  have hp := LateClock.physical A.prepared (strip w x)
  have hw := ComparisonForcingStage.stage A w hy x
  have h := SourceCouplingInputs.packet (p := p) (l := L (a.L 0) n) rfl hp hw
  obtain ⟨r,d⟩ := pay (p := p) rfl hp
  have ht : Tracks p (path P (show 1 ≤ m+2 by omega) (u x)
      (inverseClock (retime (Z x)) (b.joining x) (rate s x))) (family w hs V₀ V₁ x).slow :=
    tracks (p := p) (hs.integrable x) (hs.extension x)
      (LateShearFamily.slow_coeff A.prepared w x hs)
  have hℓ : Tracks p (WaveVarying.modes (w.z x)) (family w hs V₀ V₁ x).ell :=
    tracks (p := p) ((leading_output w).integrable x) ((leading_output w).extension x)
      (LateShearFamily.leading_coeff A.prepared w x)
  have hZ : Tracks p (StripWaveAssembly.mode p.L f (coeff w.tower)) (family w hs V₀ V₁ x).tail :=
    tracks (p := p) ((tail_output w).integrable x) ((tail_output w).extension x)
      (LateShearFamily.tail_coeff A.prepared w x)
  obtain ⟨hb,hg,hf'⟩ := Calculation.assembled (p := p)
    (b := (family w hs V₀ V₁ x).slow) (ℓ := (family w hs V₀ V₁ x).ell)
    (t := (family w hs V₀ V₁ x).tail) (g := (family w hs V₀ V₁ x).first) (a := input z.val)
    (strip w x) rfl h hp r d A.frequency.2 A.pos.le ht hℓ hZ (first A w x)
    ((first_output w).integrable x).coeFn_toL1 z.val (mem_closedBall_zero_iff.mp z.property)
    (LateSynthesis.integrable z.val).coeFn_toL1
  exact ⟨hb,hg,hf'⟩

theorem small (pay : Prices lo U V N (Λ a.α) c₀ n₆ n₇ (L (a.L 0) n))
    (hy : Selected P m K I b Y Z u)
    (hs : Slow (P := P) b Y (weighted Z u b)) (V₀ V₁ : Paths a n)
    (x : a.enlarge.space) (z : Disc P (params A.prepared w x)) :
    SmallAt (strip w x) (family w hs V₀ V₁ x) (input z.val) := by
  obtain ⟨hb,hg,hf'⟩ := tight A w pay hy hs V₀ V₁ x z
  exact ⟨hb.small,hg.small,hf'.small⟩
end Gsqg.ComparisonForcingMass
