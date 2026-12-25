module

public import Gsqg.LateParameters
public import Gsqg.ComparisonProfiles
public import Gsqg.SourceQuadraticWindows

@[expose] public section

/-!
# Physical clock and admissibility for the late correction (§5.9)

Use the same speed both to pull back the Fourier equation and to
differentiate the real level graph. The admissibility estimate is in
the physical first-order Wiener norm, including the dilation. Keeping
the common mixed measure allows addition before projecting to the
band profile, including every integer atom.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Gsqg.GraphFront ENNReal Topology
namespace Gsqg.LateClock
open Weighted (Front)
open Mixed (mixed)
open LevelGraph (bands shape)
open TimeChange (Change clock)
open LateSpace (Params Space J)
open VerticalJet (Jet domain)
open LateTime (ordinate Data dGraph spectralCost)
open LateSynthesis (radiusOK row)
open EvolutionPhysical (Slab)
open StarProduct (synth)
open GraphIncrement (profile)
open AnalyticGraph (mass IsGraph)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {F : Front} {p : Params} {τ T δ α Λ f : ℝ} {ν phys lam B : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {sl : Slab p.a p.T p.Q Λ f lam B}
    {z : Space F p} {N : ℝ → ℝ → J F}

/-- A time-dependent summand with its spectrum and time derivative. -/
structure Piece (F : Front) (τ T : ℝ) (phys : ℝ → ℝ)
    (Z V : LevelGraph.Point → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands F.ε))
  odd : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε, Z ((t,-x),-y) = -Z ((t,x),y)
  spectrum : ∃ u : ℝ → ℝ → Jet (domain F.ε) 1,
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) mixed) ∧
    (∀ t ∈ Icc τ T, mass mixed 1 0 (phys t) (u t) ≤ ENNReal.ofReal K) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      profile (synth mixed (u t) x) y = (Z ((t,x),y) : ℂ)
  derivative : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
    HasDerivWithinAt (fun s => Z ((s,x),y)) (V ((t,x),y)) (Icc τ T) t

section Sum

variable {Z V Z' V' : LevelGraph.Point → ℝ} {K K' : ℝ}

theorem mass_add {E : Type*} [NormedAddCommGroup E] {u v : ℝ → E}
    (h : AEStronglyMeasurable u mixed) (l : ℝ) :
    mass mixed 1 0 l (u+v) ≤ mass mixed 1 0 l u + mass mixed 1 0 l v := by
  unfold mass
  have hm : AEMeasurable (fun k => ‖u k‖ₑ * Wiener.joint 1 0 l k) mixed :=
    h.eNorm.mul (Wiener.measurable_joint 1 0 l).aemeasurable
  rw [← lintegral_add_left' hm]
  refine lintegral_mono fun k => ?_
  rw [Pi.add_apply,← add_mul]
  exact mul_le_mul_left (eNorm_add_le (u k) (v k)) _

theorem profile_add {u v : ℝ → Jet (domain F.ε) 1}
    (hu : Integrable u mixed) (hv : Integrable v mixed) (x : ℝ)
    {y : ℝ} (hy : y ∈ bands F.ε) :
    profile (synth mixed (u+v) x) y =
      profile (synth mixed u x) y + profile (synth mixed v x) y := by
  rw [← LevelVelocity.domain_eq] at hy
  have he : synth mixed (u+v) x = synth mixed u x + synth mixed v x := by
    simp only [synth, Pi.add_apply, smul_add]
    exact integral_add (Push.integrable_phase hu measurable_id x)
      (Push.integrable_phase hv measurable_id x)
  rw [he,profile,profile,profile,Compactness.rep_of_mem _ hy,
    Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy,map_add]
  rfl

theorem Piece.add (g : Piece F τ T phys Z V K) (j : Piece F τ T phys Z' V' K') :
    Piece F τ T phys (Z+Z') (V+V') (K+K') := by
  refine ⟨add_nonneg g.pos j.pos,g.smooth.add j.smooth,?_,?_,
    fun t ht x y hy => (g.derivative t ht x y hy).add (j.derivative t ht x y hy)⟩
  · intro t ht x y hy
    rw [Pi.add_apply,Pi.add_apply,g.odd t ht x y hy,j.odd t ht x y hy,neg_add]
  obtain ⟨u,hm,hu,he⟩ := g.spectrum
  obtain ⟨v,hn,hv,hf'⟩ := j.spectrum
  refine ⟨fun t => u t + v t,fun t ht => (hm t ht).add (hn t ht),?_,?_⟩
  · intro t ht
    rw [ENNReal.ofReal_add g.pos j.pos]
    exact (mass_add (hm _ ht) _).trans (add_le_add (hu _ ht) (hv _ ht))
  intro t ht x y hy
  have h₀ : IsGraph mixed 1 0 (phys t) (u t) :=
    ⟨hm t ht,(hu t ht).trans_lt ENNReal.ofReal_lt_top⟩
  have h₁ : IsGraph mixed 1 0 (phys t) (v t) :=
    ⟨hn t ht,(hv t ht).trans_lt ENNReal.ofReal_lt_top⟩
  rw [profile_add (h₀.integrable le_rfl) (h₁.integrable le_rfl) x hy,
    he t ht x y hy,hf' t ht x y hy,Pi.add_apply,Complex.ofReal_add]

/-- Once the differentiated potential identity is established for the
full sum, no further regularity or admissibility hypotheses are needed. -/
theorem Piece.late (g : Piece F τ T phys Z V K) (hK : K ≤ 1/32)
    {d : ℝ} {β : ℝ → ℝ} {Ψ : ℝ → Gsqg.Point → ℝ}
    (he : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      V ((t,x),y) = phys t * deriv (LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d)
        (Weighted.p F) phys Z (ν t) (β t) (Ψ t) t y) x) :
    ComparisonProfiles.Late F T τ α d phys ν β Ψ Z := by
  obtain ⟨u,hm,hu,hv⟩ := g.spectrum
  exact ⟨g.smooth,g.odd,⟨mixed,u,hm,
    fun t ht => (hu _ ht).trans (ENNReal.ofReal_le_ofReal hK),
    fun t ht x y hy => by rw [hv t ht x y hy,Complex.ofReal_re]⟩,
    fun t ht x y hy => (g.derivative t ht x y hy).congr_deriv (he t ht x y hy)⟩

end Sum

section Clock

def curve (z : Space F p) (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  ordinate z (clock T ν u.1.1) u.1.2 u.2

def velocity (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  ν u.1.1 * SlowProfile.get (domain F.ε) 1 0 u.2
    (dGraph ha h1 lam B z N (clock T ν u.1.1) u.1.2)

theorem maps (c : Change τ T ν) (he : p.a = clock T ν τ) :
    MapsTo (clock T ν) (Icc τ T) (Icc p.a 0) := by
  rw [he,← TimeChange.span,← c.onto]
  exact mapsTo_image _ _

theorem smooth_clock (c : Change τ T ν) (h : τ < T) (hc : ContinuousOn ν (Icc τ T)) :
    ContDiffOn ℝ 1 (clock T ν) (Icc τ T) := by
  have hi := uniqueDiffOn_Icc h
  exact (contDiffOn_one_iff_derivWithin hi).mpr
    ⟨fun t ht => (c.derivative t ht).differentiableWithinAt,
      hc.congr fun t ht => (c.derivative t ht).derivWithin (hi _ ht)⟩

theorem pull {e a : ℝ} {Z : LevelGraph.Point → ℝ}
    (c : Change τ T ν) (h : τ < T) (hc : ContinuousOn ν (Icc τ T))
    (he : a = clock T ν τ)
    (hz : ContDiffOn ℝ 1 Z (shape (Icc a 0) (bands e))) :
    ContDiffOn ℝ 1 (fun u : LevelGraph.Point => Z ((clock T ν u.1.1,u.1.2),u.2))
      (shape (Icc τ T) (bands e)) := by
  have ht := (smooth_clock c h hc).comp (f := fun u : LevelGraph.Point => u.1.1)
    (s := shape (Icc τ T) (bands e)) (by fun_prop) (fun _ hu => hu.1.1)
  have hm : MapsTo (clock T ν) (Icc τ T) (Icc a 0) := by
    rw [he,← TimeChange.span,← c.onto]
    exact mapsTo_image _ _
  exact hz.comp ((ht.prodMk (contDiffOn_fst.snd)).prodMk contDiffOn_snd)
    (fun _ hu => ⟨⟨hm hu.1.1,trivial⟩,hu.2⟩)

theorem correction (g : Data ha h1 hf sl δ z N)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (he : p.a = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = lam (clock T ν t))
    {r : ℝ} (hr : radiusOK p r) {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ s ∈ Icc p.a 0, spectralCost p s (lam s) * ‖z‖ ≤ K) :
    Piece F τ T phys (curve z T ν) (velocity ha h1 lam B z N T ν) K := by
  have ht : τ < T := c.start.lt_of_ne fun e => by
    have h := sl.start_neg
    rw [he,e,TimeChange.clock_final] at h
    exact lt_irrefl _ h
  refine ⟨hK,pull c ht hc he (g.smooth hr),?_,?_,?_⟩
  · intro t _ x y hy
    rw [← LevelVelocity.domain_eq] at hy
    simp only [curve,ordinate,LateSynthesis.odd_graph z _ x hy,Complex.neg_re]
  · refine ⟨fun t => row z (clock T ν t),fun _ _ => (LateSynthesis.row_integrable ..).1,?_,?_⟩
    · intro t hu
      have hs := maps c he hu
      have hp : 0 ≤ lam (clock T ν t) := sl.final_pos.le.trans
        (sl.anti hs (right_mem_Icc.mpr sl.start_neg.le) hs.2)
      rw [hl t hu]
      exact (LateTime.spectral z hs hp).trans (ENNReal.ofReal_le_ofReal (hk _ hs))
    intro t _ x y hy
    rw [← LevelVelocity.domain_eq] at hy
    exact Complex.ext rfl ((LateSynthesis.real_graph z _ x y hy).trans (Complex.ofReal_im _).symm)
  intro t ht' x y _
  have hd := (g.point_deriv (maps c he ht') x y).scomp t (c.derivative t ht') (maps c he)
  exact hd

end Clock

section Bounds
open SourceQuadraticWindows (Physical Valid cap width scale)
open StripTimes (q nextScale)
open LateContraction (ball)
open LateParameters (Prepared)
open WaveTrace (Strip)

variable {x c₀ hi R Z C A b M : ℝ} {n₆ n₇ : ℕ}

theorem spectral_scale (p : Params) (s : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    spectralCost p s l ≤ 2 * scale p l s := by
  rw [spectralCost,scale,← mul_assoc,mul_comm (1+l)]
  have hh : (p.deriv 0).d s + (p.deriv 1).d s ≤ 2 * width p s := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right hh (by positivity)

/-- Uniform admissibility of the entire closed contraction ball.
The enlarged early clock weight is included through the two-window
estimate of the maximal jet width. -/
def Small (x c₀ hi Λ : ℝ) (n₆ n₇ : ℕ) : Prop :=
  ∀ {p : Params}, p.L = nextScale x → ∀ {f lam B}, f ≤ hi →
    Physical p c₀ f Λ n₆ n₇ lam B →
    ∀ s ∈ Icc p.a 0, spectralCost p s (lam s) * ball (q x) ≤ 1/128

theorem uniform (hc : 0 < c₀) (hi Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ x : ℝ in atTop, Small x c₀ hi Λ n₆ n₇ := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually (SourceQuadraticWindows.valid hc n₆ n₇ Λ),
    SourceQuadraticWindows.budget hi (by norm_num : (0:ℝ) ≤ 8)] with x hv hb
  intro p hp f lam B hf h s hs
  have hu := hv hp h
  have hpos : 0 ≤ lam s := (SourceQuadraticWindows.positive h.slab ⟨s,hs⟩).le
  have hn : 0 ≤ ball (q x) := (Real.rpow_pos_of_pos (StripTimes.q_pos x) _).le
  have hmax : spectralCost p s (lam s) ≤ 2 * cap hi p.L :=
    (spectral_scale p s hpos).trans (mul_le_mul_of_nonneg_left
      (hu.bounded h.slab hf ⟨s,hs⟩) (by norm_num))
  refine (mul_le_mul_of_nonneg_right hmax hn).trans ?_
  have hj := (hb hn (by linarith)).jets
  rw [← hp] at hj
  have hL : (p.L ^ 70)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  linarith only [hj,hL]

variable (P : Prepared ha h1 hf R x f Z C A b c₀ Λ M n₆ n₇)
    (w : Strip (LateParameters.T x f c₀) (q x) Λ f)

theorem physical :
    Physical (P.params w) c₀ f Λ n₆ n₇ w.κ w.B := by
  have hh : 0 < LateParameters.h x f :=
    mul_pos w.data.frequency (inv_pos.mpr (pow_pos P.ready.scale _))
  exact ⟨w.data,rfl,rfl,rfl,rfl,rfl,hh,rfl,rfl⟩

theorem admissible (h : Small x c₀ hi Λ n₆ n₇) (hu : f ≤ hi)
    {u : Space F (P.params w)} (hz : ‖u‖ ≤ ball (q x)) :
    ∀ s ∈ Icc w.start 0, spectralCost (P.params w) s (w.κ s) * ‖u‖ ≤ 1/128 := by
  intro s hs
  have hpos : 0 ≤ w.κ s := w.data.final_pos.le.trans
    (w.data.anti hs (right_mem_Icc.mpr w.data.start_neg.le) hs.2)
  exact (mul_le_mul_of_nonneg_left hz (LateTime.spectralCost_nonneg _ _ hpos)).trans
    (h rfl hu (physical P w) s hs)

theorem piece (h : Small x c₀ hi Λ n₆ n₇) (hu : f ≤ hi)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (he : w.start = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = w.κ (clock T ν t))
    {u : Space F (P.params w)} (hz : ‖u‖ ≤ ball (q x))
    (g : Data ha h1 hf w.data δ u N) :
    Piece F τ T phys (curve u T ν) (velocity ha h1 w.κ w.B u N T ν) (1/128) :=
  correction g c hc he hl (P.radius_lower w) (by norm_num) (admissible P w h hu hz)

end Bounds

section Assembly

/-- The four terms of the physical trace. The remaining identity is
purely spatial, between a Fourier integral and a horizontal derivative
of the physical bracket. The equality includes the entire inverse
clock factor in the correction. -/
theorem assemble {Y L H U V W : LevelGraph.Point → ℝ}
    (hY : Piece F τ T phys Y U (1/128))
    (hL : Piece F τ T phys L V (1/128))
    (hH : Piece F τ T phys H W (1/128))
    (hZ : Piece F τ T phys (curve z T ν) (velocity ha h1 lam B z N T ν) (1/128))
    {d : ℝ} {β : ℝ → ℝ} {Ψ : ℝ → Gsqg.Point → ℝ}
    (he : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      U ((t,x),y) + V ((t,x),y) + W ((t,x),y) +
        ν t * SlowProfile.get (domain F.ε) 1 0 y
          (dGraph ha h1 lam B z N (clock T ν t) x) =
        phys t * deriv (LevelGraph.bracket (LevelVelocity.Gd GevreyBump.ρ α d)
          (Weighted.p F) phys (Y+L+H+curve z T ν) (ν t) (β t) (Ψ t) t y) x) :
    ComparisonProfiles.Late F T τ α d phys ν β Ψ (Y+L+H+curve z T ν) :=
  (((hY.add hL).add hH).add hZ).late (by norm_num) he

end Assembly

end Gsqg.LateClock
