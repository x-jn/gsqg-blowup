module

public import Gsqg.WavePhysical
public import Gsqg.SlowProfile
public import Gsqg.StripWave

@[expose] public section

/-!
# Initial trace of the prescribed wave in Proposition 5.13

At a fixed first scale all orders of the same compatible tower are
available. A radial margin absorbs every horizontal derivative because
the frequency of a term of degree n has absolute value at most n.
The first derivative only needs the original small mass estimate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Topology

namespace Gsqg.FirstWaveInitial

open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Coeff window)
open WaveBootstrap (weight shift)
open WaveSummation (series joint)
open VerticalJet (Jet coord)
open Multilinear (phase)
open SlowProfile (Chain sheet)
open LevelComparison (Bounded domain)

variable {F : Front} {l R r α μ C : ℝ} {M : ℕ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10}
    {hl : 0 ≤ l} {e : Space F 0}

open scoped Classical in
def profile (Z : Coeff (Space F 1)) (q l : ℝ) (z : ℝ × ℝ) : ℝ :=
  if hy : z.2 ∈ VerticalJet.domain F.ε then
    (WavePhysical.wave Z q (l*z.1) ⟨z.2,hy⟩).re else 0

theorem profile_mem (Z : Coeff (Space F 1)) (q l x y : ℝ)
    (hy : y ∈ VerticalJet.domain F.ε) :
    profile Z q l (x,y) = (WavePhysical.wave Z q (l*x) ⟨y,hy⟩).re := by
  simp [profile,hy]

theorem periodic (Z : Coeff (Space F 1)) (q : ℝ) (hl : 0 < l)
    {N : ℕ} (_hN : 0 < N) (X Y : ℝ) :
    profile Z q l (X+2*Real.pi/(l/N),Y) = profile Z q l (X,Y) := by
  by_cases hy : Y ∈ VerticalJet.domain F.ε
  · rw [profile_mem _ _ _ _ _ hy,profile_mem _ _ _ _ _ hy]
    apply congrArg Complex.re
    unfold WavePhysical.wave WavePhysical.synth
    apply tsum_congr
    intro k
    have ha : (k:ℝ)*(l*(X+2*Real.pi/(l/N))) =
        k*(l*X) + ((k*(N:ℤ):ℤ):ℝ)*(2*Real.pi) := by
      push_cast
      field_simp
    rw [ha,Multilinear.phase_add]
    have hb : phase (((k*(N:ℤ):ℤ):ℝ)*(2*Real.pi)) = 1 := by
      unfold phase
      rw [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_ofNat]
      convert Complex.exp_int_mul_two_pi_mul_I (k*(N:ℤ)) using 2
      ring
    rw [hb,mul_one]
  · simp [profile,hy]

section Coefficients
variable {E : Type*} [NormedAddCommGroup E]
    {Z : Coeff E} {K : ℝ}

/-- A joint ℓ¹ estimate for all degrees and frequencies of one jet. -/
theorem absolute (hl : 0 ≤ l) (hR : 0 ≤ R)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hb : WaveRadius.Bound (shift (WaveCoefficients.A (weight l) Z))
      (shift (WaveCoefficients.B (weight l) Z)) μ R K) :
    Summable (joint (weight l) Z R) := by
  apply (summable_prod_of_nonneg (WaveSummation.joint_nonneg Z
    (WaveSummation.weight_one hl) hR)).mpr
  have h (n : ℕ) (k : ℤ) (hk : k ∉ window n) : joint (weight l) Z R (n,k) = 0 := by
    have hh : Z n k = 0 := by by_contra h'; exact hk (hs n h')
    simp [joint,hh]
  constructor
  · intro n
    exact summable_of_ne_finset_zero (s := window n) (h n)
  · apply (summable_nat_add_iff 2).mp
    refine (hb.resonant.1.add hb.outer.1).congr fun n => ?_
    rw [tsum_eq_sum (h (n+2))]
    simp only [joint,shift,← Finset.mul_sum,← mul_add]
    exact congrArg (R^(n+2) * ·) (WaveCoefficients.split_mass _ _ _).symm


def price (l : ℝ) (i : ℕ) :=
  l^i * ∑' n : ℕ, (n:ℝ)^i * (1/2:ℝ)^n

theorem price_nonneg (hl : 0 ≤ l) (i : ℕ) : 0 ≤ price l i :=
  mul_nonneg (pow_nonneg hl _) (tsum_nonneg fun n => by positivity)

theorem margin (hl : 0 ≤ l) (hr : 0 ≤ r) (hr' : 2*r ≤ R) (i n : ℕ)
    {k : ℤ} (hk : k ∈ window n) :
    |l*k|^i * r^n ≤ price l i * R^n := by
  have hR : 0 ≤ R := by linarith
  have hk' : |(k:ℝ)| ≤ n := by exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hk)
  have hs : Summable (fun j : ℕ => (j:ℝ)^i * (1/2:ℝ)^j) :=
    summable_pow_mul_geometric_of_norm_lt_one i (by norm_num)
  have hm := hs.le_tsum n (fun j _ => by positivity)
  rw [abs_mul,abs_of_nonneg hl,mul_pow]
  calc
    _ ≤ l^i * (n:ℝ)^i * ((1/2)*R)^n := by
      have : r ≤ (1/2)*R := by linarith
      gcongr
    _ = l^i * ((n:ℝ)^i * (1/2:ℝ)^n) * R^n := by rw [mul_pow]; ring
    _ ≤ price l i * R^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)

variable [NormedSpace ℝ E]

theorem radial (hl : 0 ≤ l) (hr : 0 ≤ r) (hr' : r ≤ R)
    (h : Summable (joint (weight l) Z R)) (k : ℤ) :
    Summable (fun n : ℕ => ‖r^n • Z n k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (h.prod_symm.prod_factor k)
  intro n
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul (pow_le_pow_left₀ hr hr' n)
    (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl k))
    (norm_nonneg _) (pow_nonneg (hr.trans hr') _)

def charge (l : ℝ) (v : ℤ → E) (i : ℕ) (k : ℤ) := |l*k|^i * ‖v k‖

theorem charge_summable (hl : 0 ≤ l) (hr : 0 ≤ r) (hr' : 2*r ≤ R)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (h : Summable (joint (weight l) Z R)) (i : ℕ) :
    Summable (charge l (series Z r) i) := by
  have hR : 0 ≤ R := by linarith
  refine Summable.of_nonneg_of_le (fun _ => by unfold charge; positivity) ?_
    (h.prod_symm.prod.mul_left (price l i))
  intro k
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (radial hl hr (by linarith) h k))
    (by positivity : 0 ≤ |l*k|^i)).trans ?_
  rw [← tsum_mul_left,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((radial hl hr (by linarith) h k).mul_left _)
    ((h.prod_symm.prod_factor k).mul_left _)
  intro n
  change |l*k|^i * ‖r^n • Z n k‖ ≤ price l i * (R^n * (weight l k * ‖Z n k‖))
  by_cases hn : Z n k = 0
  · simp [hn]
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr _),← mul_assoc,← mul_assoc]
  exact mul_le_mul (margin hl hr hr' i n (hs n hn))
    (le_mul_of_one_le_left (norm_nonneg _) (WaveSummation.weight_one hl k))
    (norm_nonneg _) (mul_nonneg (price_nonneg hl i) (pow_nonneg hR _))


theorem charge_low (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hs : Summable (joint (weight l) Z r)) (i : ℕ) (hi : i ≤ 1) :
    (∑' k, charge l (series Z r) i k) ≤ ∑' p, joint (weight l) Z r p := by
  have hp (k : ℤ) : charge l (series Z r) i k ≤ ∑' n, joint (weight l) Z r (n,k) := by
    have hw : |l*k|^i ≤ weight l k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
      · rw [pow_zero]
        exact WaveSummation.weight_one hl k
      · rw [pow_one,abs_mul,abs_of_nonneg hl]
        exact le_add_of_nonneg_left zero_le_one
    refine (mul_le_mul hw (norm_tsum_le_tsum_norm (radial hl hr le_rfl hs k))
      (norm_nonneg _) (WaveBootstrap.weight_nonneg hl k)).trans_eq ?_
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hr _),mul_left_comm]
    rfl
  have hu : Summable (charge l (series Z r) i) :=
    Summable.of_nonneg_of_le (fun _ => by unfold charge; positivity) hp hs.prod_symm.prod
  exact (hu.tsum_le_tsum hp hs.prod_symm.prod).trans_eq
    (hs.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm ℤ ℕ).tsum_eq _))

end Coefficients

section Horizontal
variable {m : ℕ} {u : ℤ → Space F m}

def term (l : ℝ) (u : ℤ → Space F m) (i : ℕ) (k : ℤ) (x : ℝ) :=
  (phase (k*(l*x)) * (Complex.I * (l:ℂ) * k)^i) • u k

def jet (l : ℝ) (u : ℤ → Space F m) (i : ℕ) (x : ℝ) :=
  ∑' k, term l u i k x

theorem term_norm (i : ℕ) (k : ℤ) (x : ℝ) :
    ‖term l u i k x‖ = charge l u i k := by
  rw [term,norm_smul,norm_mul,Multilinear.norm_phase,one_mul,norm_pow,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,← Complex.ofReal_intCast,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,charge,abs_mul]

theorem term_deriv (i : ℕ) (k : ℤ) (x : ℝ) :
    HasDerivAt (term l u i k) (term l u (i+1) k x) x := by
  have hr := (((hasDerivAt_id' x).const_mul l).const_mul (k:ℝ)).ofReal_comp
  convert (((hr.const_mul Complex.I).cexp.mul_const
    ((Complex.I * (l:ℂ) * k)^i)).smul_const (u k)) using 1
  · rfl
  · unfold term phase
    congr 1
    push_cast
    rw [pow_succ]
    ring

theorem term_sum (hc : ∀ i, Summable (charge l u i)) (i : ℕ) (x : ℝ) :
    Summable (fun k => term l u i k x) :=
  Summable.of_norm_bounded (hc i) (fun _ => (term_norm ..).le)

theorem chain (hc : ∀ i, Summable (charge l u i)) : Chain (jet l u) :=
  fun i x => hasDerivAt_tsum (g := term l u i) (g' := term l u (i+1))
    (hc _) (term_deriv i) (fun _ _ => (term_norm ..).le) (y₀ := 0) (term_sum hc i 0) x

theorem jet_norm (hc : ∀ i, Summable (charge l u i)) (i : ℕ) (x : ℝ) :
    ‖jet l u i x‖ ≤ ∑' k, charge l u i k := by
  have hh : Summable (fun k => ‖term l u i k x‖) :=
    (hc i).congr (fun _ => (term_norm ..).symm)
  exact (norm_tsum_le_tsum_norm hh).trans_eq (tsum_congr fun _ => term_norm ..)


variable {Z : Coeff (Space F 1)}

theorem sheet_eq (hm : 1 ≤ m) (hc : ∀ i, Summable (charge l u i))
    (heq : ∀ k, GraphFront.lower F hm (u k) = series Z r k) :
    sheet 0 (jet l u 0) = profile Z r l := by
  funext z
  rcases z with ⟨x,y⟩
  have hd := WavePhysical.faces (F := F)
  by_cases hy : y ∈ both F
  · rw [profile_mem _ _ _ _ _ (hd.le hy)]
    change SlowProfile.get (both F) m 0 y (jet l u 0 x) = _
    rw [SlowProfile.get_mem hy,VerticalJet.component_eq _ _ (Nat.zero_le m)]
    change (VerticalJet.coordCLM (both F) m 0 ⟨y,hy⟩ (jet l u 0 x)).re = _
    rw [jet,(VerticalJet.coordCLM (both F) m 0 ⟨y,hy⟩).map_tsum (term_sum hc 0 x)]
    apply congrArg Complex.re
    unfold WavePhysical.wave WavePhysical.synth
    apply tsum_congr
    intro k
    rw [term,pow_zero,mul_one,map_smul,smul_eq_mul,←heq k]
    rfl
  · have hy' : y ∉ VerticalJet.domain F.ε := by rwa [← hd]
    simp [sheet,SlowProfile.get,profile,hy,hy']

theorem bounded_of_charge {n : ℕ} {K : ℝ} (hm : 1 ≤ m) (hn : n ≤ m)
    (hc : ∀ i, Summable (charge l u i))
    (heq : ∀ k, GraphFront.lower F hm (u k) = series Z r k)
    (hK : 0 ≤ K) (h : ∀ i ≤ n, (∑' k, charge l u i k) ≤ K) :
    Bounded (domain F.ε) n (2^n*K) (profile Z r l) := by
  have hd : domain F.ε = univ ×ˢ both F := by
    rw [domain,WavePhysical.faces (F := F),LevelVelocity.domain_eq]
  rw [← sheet_eq hm hc heq]
  refine Bounded.of_mixed (uniqueDiffOn_univ.prod (LevelGraph.unique_bands F.small.1))
    (LevelComparison.dense_domain F.small.1) ?_ hK ?_
  · rw [hd]
    exact (chain hc).smooth (GraphFront.both_local F) (GraphFront.unique_diff F) 0 0 (by omega)
  · rw [hd]
    intro i j hij z hz
    rw [(chain hc).identity (GraphFront.both_local F) (hij.trans hn) hz]
    exact (SlowProfile.get_bound _ j (interior_subset hz).2).trans
      ((jet_norm hc i z.1).trans (h i (by omega)))

end Horizontal


section Tower

variable (s : WaveHigh.Series F he ha h1 l μ hl e)
    (hb : Bounds F ha h1 l μ C M)
include hb

/-- Restriction of the synthesized high jet is the original physical row. -/
theorem compatibility (m : ℕ) (h : Summable (joint (weight l) (s.Z m) R))
    (hr : 0 ≤ r) (hr' : r ≤ R) (k : ℤ) :
    GraphFront.lower F (show 1 ≤ m+1 by omega) (series (s.Z m) r k) = series (s.Z 0) r k := by
  let v := (GraphFront.lower F (show 1 ≤ m+1 by omega)).restrictScalars ℝ
  change v (∑' n, r^n • s.Z m n k) = ∑' n, r^n • s.Z 0 n k
  rw [v.map_tsum (radial hl hr hr' h k).of_norm]
  apply tsum_congr
  intro n
  rw [map_smul]
  exact congrArg (fun x => r^n • x) (WaveKernel.lower_solution F he ha h1 l hl _ _
    (Nat.succ_le_succ (Nat.zero_le m)) hb (s.lift m) (s.lift 0) (s.formal m) (s.formal 0) n k)

theorem high {K : ℕ → ℝ}
    (hB : ∀ m, WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) μ R (K m))
    (hr : 0 ≤ r) (hr' : 2*r ≤ R) :
    ∃ A : ℕ → ℝ, ∀ n, Bounded (domain F.ε) n (A n) (profile (s.Z 0) r l) := by
  refine ⟨fun n => 2^n * ∑ i ∈ Finset.range (n+1),
    ∑' k, charge l (series (s.Z n) r) i k, ?_⟩
  intro n
  have h := absolute hl (by linarith : 0 ≤ R) (s.support hb n) (hB n)
  have hc := charge_summable hl hr hr' (s.support hb n) h
  have h0 (i : ℕ) : 0 ≤ ∑' k, charge l (series (s.Z n) r) i k :=
    tsum_nonneg fun k => by unfold charge; positivity
  refine bounded_of_charge (by omega) (by omega) hc
    (compatibility s hb n h hr (by linarith)) (Finset.sum_nonneg (fun i _ => h0 i)) ?_
  intro i hi
  exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_range.mpr (by omega))

theorem small (h : WavePhysical.Solves F he ha h1 l μ hl R (s.Z 0))
    (hr : 0 ≤ r) (hr' : 2*r ≤ R) :
    Bounded (domain F.ε) 1 (1/8) (profile (s.Z 0) r l) := by
  have hR := h.coefficients.weight_sum R ⟨by linarith,le_rfl⟩
  have hc := charge_summable hl hr hr' (s.support hb 0) hR.1
  have hs := h.coefficients.weight_sum r ⟨hr,by linarith⟩
  rw [show (1/8:ℝ) = 2^(1:ℕ)*(1/16) by norm_num]
  refine bounded_of_charge (by omega) (by omega) hc
    (compatibility s hb 0 hR.1 hr (by linarith)) (by norm_num) ?_
  intro i hi
  exact (charge_low hl hr hs.1 i hi).trans (hs.2.trans (by norm_num))


set_option maxRecDepth 4096 in
/-- The three wave inputs to the initial level comparison, with the same
real graph throughout and the full physical first-strip period. -/
theorem initial {K : ℕ → ℝ} {L T : ℝ} {N : ℕ}
    (hB : ∀ m, WaveRadius.Bound (shift (s.A m)) (shift (s.B m)) μ R (K m))
    (h : WavePhysical.Solves F he ha h1 l μ hl R (s.Z 0))
    (hL : 0 < L) (hT : 0 ≤ T) (hl' : 0 < l) (hN : 0 < N)
    (hR : 2 * StripWave.terminal L ≤ R) :
    let z := profile (s.Z 0) (StripWave.amplitude L l (-T)) l
    (∃ A : ℕ → ℝ, ∀ n, Bounded (domain F.ε) n (A n) z) ∧
      Bounded (domain F.ε) 1 (1/8) z ∧
      ∀ X Y, z (X+2*Real.pi/(l/N),Y) = z (X,Y) := by
  have hr := (StripWave.amplitude_pos hL l (-T)).le
  have hr' := (mul_le_mul_of_nonneg_left
    (StripWave.amplitude_le hL hl' (neg_nonpos.mpr hT)) zero_le_two).trans hR
  exact ⟨high s hb hB hr hr',small s hb h hr hr',periodic _ _ hl' hN⟩

end Tower

set_option maxRecDepth 4096 in
/-- The spare radius in the preceding statement holds for all large
first scales, uniformly in the chosen frequency. -/
theorem eventual_margin {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, 2 * StripWave.terminal L ≤ c * StripWave.mu L := by
  filter_upwards [StripWave.wave_radius hc 1,eventually_gt_atTop (0:ℝ)] with L h hL
  refine le_trans ?_ (h 1 zero_lt_one le_rfl).1
  have h0 : 0 < StripWave.terminal L := by unfold StripWave.terminal; positivity
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two
    (Real.one_le_exp_iff.mpr (by norm_num))) h0.le

end Gsqg.FirstWaveInitial
