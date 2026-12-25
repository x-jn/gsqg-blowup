module

public import Gsqg.FirstGraphPhysical
public import Gsqg.FirstGraphResult
public import Gsqg.FirstSourceParameters
public import Gsqg.FirstSlice
public import Gsqg.FirstGraphClose

@[expose] public section

/-!
# The first-strip solver at a fixed scale

The selected wave, the kernel, the image terms and all linear estimates
are fixed before the exterior data are supplied. The same selected
remainder is used for the initial graph, the level equation and the
comparison of solutions belonging to different exterior data.
-/

noncomputable section
open Set Filter
open scoped Gsqg.GraphFront ENNReal Topology

namespace Gsqg.FirstSolved

open Weighted (Front both)
open FirstRemainder (Scale Linear)
open FirstMass (Family Admissible Source)
open FirstNonlinear (atPeriod)
open FirstNonlinear.Parameters (Prepared Allowed prototype period tiny)
open FirstNonlinear.System (FieldData)
open FirstGraphSolve (wave CSource Solution)
open FirstAdmissible (actual)
open WaveResolvent (Space Bounds)
open WaveBootstrap (shift)
open ExteriorRescaling (CellSource)
open CriticalBand (Thin)
open CriticalWindow (critical)
open FirstGraphTime (Fixed Exterior physical)
open LevelComparison (domain rescale)
open GevreyBump (ρ)

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {F : Front} {s : Scale} {α C Z₀ U D γ c₁ : ℝ}
    {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
    {E : Space F 0} {V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E}

abbrev Kernel (s : Scale) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) :=
  atPeriod (prototype F he ha h1) s.l s.weight.le (period s.l s.m)

structure Problem (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (he : F.ε ≤ 1/10) (C Z₀ U D γ c₁ : ℝ)
    (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E) where
  large : 2 ≤ s.L
  w : Linear s ha h1 hf C Z₀ U D
  r : Prepared s.grid (Kernel s he ha h1) s.L s.l (period s.l s.m) γ c₁
    (FirstLinear.coeff (critical ha h1 hf 0) C) Z₀ D (FirstGraphSpace.full V)
  symm : WavePhase.Symmetric F E
  K : ℝ
  M : ℕ → ℝ
  hb : Bounds F ha h1 s.l s.μ K M
  R : ℝ
  hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0)
  hR : 2*s.r ≤ R

variable (p : Problem s ha h1 hf he C Z₀ U D γ c₁ V)

abbrev Problem.scalar := p.r.system.scalarPart (period s.l s.m)
  (FirstKernelTrace.slice α (period s.l s.m))

abbrev Problem.vector (G : FirstNonlinear.System.Field F s.grid s.L s.l) :=
  p.r.internal.vector p.r.hp G

def Problem.W (_ : Problem s ha h1 hf he C Z₀ U D γ c₁ V) (t : s.I) :=
  FirstWaveInitial.profile (V.Z 0) (StripWave.amplitude s.L s.l t) s.l

theorem Problem.grid (t : s.I) (j : ℤ) :
    (p.r.system.w t).val (FirstLinear.freq s.m j) = wave s (V.Z 0) j t := by
  change FirstNonlinear.values p.r.system.w t _ = _
  rw [p.r.wave]
  rfl

include p in
theorem Problem.delta : s.l/s.m ≤ 1 := by
  have h₀ : 0 < (s.m:ℝ) := by exact_mod_cast s.grid
  have h := (le_div_iff₀ (div_pos s.weight h₀)).mp p.r.hp
  linarith [Real.pi_lt_four]

/-- The two exterior maps are chosen once. The graph, the linear selection
and the comparison estimate all refer to this same first map. -/
structure Output (p : Problem s ha h1 hf he C Z₀ U D γ c₁ V) (q : C(s.I,CellSource)) where
  G : FirstNonlinear.System.Field F s.grid s.L s.l
  H : FirstNonlinear.System.Field F s.grid s.L s.l
  field : FieldData p.r.external.scale q (tiny s.L c₁) G H
  source : Source s.L s.l s.m (FirstLinear.coeff (critical ha h1 hf 0) C) Z₀ D
    (p.vector G) p.scalar
  continuous : ∀ x, Admissible s.L s.l s.m x → CSource s (p.vector G x) (p.scalar x)
  exterior : Exterior s p.r.external.scale q (wave s (V.Z 0))
    (p.r.internal.common p.r.hp) (p.vector G)
  u : Family F
  sol : Solution s he ha h1 hf (V.Z 0) (p.vector G) p.scalar u

theorem Problem.exists_output (q : C(s.I,CellSource)) (hq : Allowed s.L s.l γ c₁ s.m q) :
    Nonempty (Output p q) := by
  obtain ⟨G,H,hd,hs,hc,hx⟩ := p.r.realize (V := wave s (V.Z 0)) (fun _ _ => rfl) q hq
  obtain ⟨u,hu,_⟩ := FirstGraphSolve.solver V p.hb p.hv p.hR p.w hs hc p.symm p.large
  exact ⟨G,H,hd,hs,hc,hx,u,hu⟩

def Problem.solve (q : C(s.I,CellSource)) (hq : Allowed s.L s.l γ c₁ s.m q) : Output p q :=
  Classical.choice (p.exists_output q hq)

variable {p} {q : C(s.I,CellSource)} (o : Output p q)

abbrev Output.coeffs := wave s (V.Z 0) + o.u

abbrev Output.Z := actual s o.coeffs

theorem Output.fixed : Fixed s ha h1 hf C Z₀ D (p.vector o.G) p.scalar o.u :=
  ⟨o.source,o.sol.adm,o.sol.sel⟩

theorem Output.physical (t : FirstStretch.full s.L) :
    EqOn (FirstGraphTime.physical s p.W o.u ⟨t-s.T,FirstAdmissible.shift t.property⟩)
      (rescale o.Z t s.l) (domain F.ε) :=
  FirstAdmissible.physical V p.hb p.hv p.hR o.sol.adm t.property

theorem Output.stability {I : Type*} {l : Filter I} {qᵢ : I → C(s.I,CellSource)}
    (oi : ∀ i, Output p (qᵢ i)) (ht : Tendsto qᵢ l (𝓝 q)) :
    TendstoUniformly (fun i => (FirstGraphTime.physical s p.W (oi i).u).uncurry)
        (FirstGraphTime.physical s p.W o.u).uncurry l ∧
      ∀ n K, GraphEndpoint.Control ha h1 F (n+1) K → 0 ≤ K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, LevelComparison.Bounded (domain F.ε) n ε
        (FirstGraphTime.physical s p.W (oi i).u (FirstGraphTime.start s) -
          FirstGraphTime.physical s p.W o.u (FirstGraphTime.start s)) :=
  FirstGraphTime.stability p.w o.fixed he o.exterior
    (fun i => (oi i).fixed) (fun i => (oi i).exterior) ht p.W

/-- Different witnesses for the two exterior maps cannot change the
selected remainder, even at a single time or frequency. -/
theorem Output.unique (o' : Output p q) : o.u = o'.u := by
  have hh := FirstGraphTime.lipschitz p.w o.fixed o'.fixed he o.exterior o'.exterior
  rw [dist_self,mul_zero,ENNReal.ofReal_zero] at hh
  obtain ⟨v,_,hv⟩ := FirstRemainder.data_surj (s := s) o.sol.adm
  obtain ⟨w,_,hw⟩ := FirstRemainder.data_surj (s := s) o'.sol.adm
  rw [← hv,← hw,← map_sub,FirstRemainder.data_nm] at hh
  have heq := norm_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp
    (le_antisymm hh bot_le)) (norm_nonneg _))
  exact hv.symm.trans ((congrArg (FirstRemainder.data F s) (sub_eq_zero.mp heq)).trans hw)

open LevelVelocity (Gd)
open LevelGraph (bracket)
open FirstGraphPotential (stream)

theorem Output.equation {Ξ : ℝ → Point → ℝ}
    (hΞ : ∀ t : s.I, Ξ t = FirstExteriorSystem.stream p.r.external.scale (q t)) :
    ∀ t ∈ s.I, ∀ ξ, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => FirstGraphEquation.Z s o.coeffs ((r,ξ),y))
        (s.l * deriv (bracket (Gd ρ α (period s.l s.m/8)) (Weighted.p F) (fun _ => s.l)
          (FirstGraphEquation.Z s o.coeffs) 1 0
          (stream s o.coeffs (period s.l s.m) (FirstKernel.E ρ α (period s.l s.m)) Ξ t)
          t y) ξ) s.I t :=
  FirstSlice.fixed_grid (s := s) (h := p.r.image.kernel) p.r.internal p.r.hp rfl rfl
    p.r.compatible o.field hΞ p.r.image.regime
    (FirstGraphSolve.prescribed V p.hb p.hv p.hR) p.grid o.sol

/-- One choice of initial fixed-scale bounds works for every exterior
datum and every realization of the solver, in every derivative order. -/
theorem Problem.initial (p : Problem s ha h1 hf he C Z₀ U D γ c₁ V)
    (tower : FirstGraphResult.Tower ha h1 F) {K : ℕ → ℝ}
    (hB : ∀ m, WaveRadius.Bound (shift (V.A m)) (shift (V.B m)) s.μ p.R (K m)) :
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧
      ∀ {a : StripSpace.Parameters}, s.l/s.m = a.δ → (∀ n, L n ≤ a.fixedBound 0 n) →
      ∀ {q : C(s.I,CellSource)} (o : Output p q),
        StripMap.FirstResult a (FirstTransport.first F s.l a.δ o.Z 0) := by
  obtain ⟨L,hL,h⟩ := FirstGraphResult.initial he p.delta p.w tower V p.hb hB p.hv p.hR
  refine ⟨L,hL,?_⟩
  intro a hδ hfix q o
  have ht : (0:ℝ) ∈ Icc 0 s.T := left_mem_Icc.mpr s.time.le
  have hi := h hδ hfix o.sol.adm o.sol.sel (uniqueDiffOn_Icc s.time) ht
    o.sol.levels (o.sol.odd 0 ht) o.sol.initial
  rw [← hδ]
  exact hi

/-- All constants in this record precede the choice of the exterior
datum. In particular a single sequence bounds all the initial jets. -/
structure Bundle (s : Scale) (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (he : F.ε ≤ 1/10) (C Z₀ U D γ c₁ : ℝ)
    (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E) where
  p : Problem s ha h1 hf he C Z₀ U D γ c₁ V
  graph : ∀ {q : C(s.I,CellSource)} (o : Output p q), FirstMatrix.Graph F E s.L s.l o.Z
  cost : ℕ → ℝ
  pos : ∀ n, 0 < cost n
  initial : ∀ {a : StripSpace.Parameters}, s.l/s.m = a.δ → (∀ n, cost n ≤ a.fixedBound 0 n) →
    ∀ {q : C(s.I,CellSource)} (o : Output p q),
      StripMap.FirstResult a (FirstTransport.first F s.l a.δ o.Z 0)

open FirstScale (waveCount)

theorem uniform {lo hi K : ℝ} {M : ℕ → ℝ}
    (he : F.ε ≤ 1/10) (tower : FirstGraphResult.Tower ha h1 F) (hf : Thin α F)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hK : 0 ≤ K) (hM : ∀ m, 0 ≤ M m)
    (hc₁ : 0 < c₁) (C Z₀ U D : ℝ) :
    ∀ᶠ L in atTop, ∀ s : Scale, s.L = L → s.m = waveCount α L → s.l ∈ Icc lo hi →
      ∀ γ ≤ (1:ℝ)/16, ∀ {E : Space F 0}
      (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E),
      WavePhase.Symmetric F E → Bounds F ha h1 s.l s.μ K M → Linear s ha h1 hf C Z₀ U D →
      Nonempty (Bundle s ha h1 hf he C Z₀ U D γ c₁ V) := by
  let c := WaveRadius.radius (WaveHigh.scale F ha h1 hi K M hhi hK hM)
  obtain ⟨hr,hu⟩ := WaveHigh.common F ha h1 hhi hK hM
  choose B hB h using hu
  filter_upwards [FirstNonlinear.Parameters.prepare_scale he ha h1 hlo hhi hr.1 hc₁ (hB 1)
      (FirstLinear.coeff (critical ha h1 hf 0) C) Z₀ D,
    FirstGraphClose.uniform (F := F) ha h1 hlo hhi hK hM,
    StripWave.wave_radius hr.1 hi,eventually_ge_atTop (2:ℝ)] with L hp hg hrad hL
  intro s hls hm hl γ hγ E V hs hb w
  subst L
  have hμ : s.μ ∈ Ioc (0:ℝ) 1 :=
    ⟨s.small,inv_le_one_of_one_le₀ (one_le_pow₀ s.level)⟩
  have hbound (m : ℕ) (r : ℝ) (hr' : r ∈ Icc 0 (c*s.μ)) :
      WaveRadius.Bound (shift (V.A m)) (shift (V.B m)) s.μ r (B m) :=
    h m (he := he) (hl := s.weight.le) hb s.weight hl.2 V.leading hs
      (V.lift m) (V.formal m) hμ hr'
  obtain ⟨r⟩ := hp s rfl hm hl γ hγ V hs hb (hbound 1)
  have hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le (c*s.μ) (V.Z 0) :=
    WavePhysical.solves (V.first hs) hb hl.2 (WaveHigh.threshold F ha h1 hhi hK hM) hμ s.weight
  have hR : 2*s.r ≤ c*s.μ := by
    have hb' : 1 ≤ Real.exp (s.l/16) :=
      Real.one_le_exp (div_nonneg s.weight.le (by norm_num))
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) hb') s.radius.le).trans
      (hrad s.l s.weight hl.2).1
  let p : Problem s ha h1 hf he C Z₀ U D γ c₁ V :=
    ⟨hL,w,r,hs,K,M,hb,c*s.μ,hv,hR⟩
  have hc : 0 < c := hr.1
  obtain ⟨cost,hpos,hinit⟩ := p.initial tower (K := B)
    (fun m => hbound m _ ⟨(mul_pos hc s.small).le,le_rfl⟩)
  exact ⟨p,fun {_} o => hg V rfl hl hs hb hv hR o.sol,cost,hpos,hinit⟩

end Gsqg.FirstSolved
