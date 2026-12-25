module

public import Gsqg.FirstKernelTrace
public import Mathlib.Analysis.Calculus.Deriv.CompMul

@[expose] public section

/-!
# Mixed derivatives of the first-strip periodic correction

For (st:Eper) the horizontal cutoff only needs finitely many derivatives
at each fixed horizontal order.  The common exponential rate in the vertical
order follows by separating (i+q)! into i!, q! and a binomial coefficient.
-/

noncomputable section
open Set Real Filter Metric
open scoped Real Topology ContDiff

namespace Gsqg.FirstKernelMixed

open HeatAnalytic HeatRegularity HeatCutoff FirstKernel

set_option maxHeartbeats 600000

variable {α P K : ℝ} {ρ : ℝ → ℝ} {f : Field} {U : Set Point} {x y : ℝ} {z : Point}

/-- The order of differentiation in (st:Eper). -/
def mixed (i q : ℕ) (F : ℝ → ℝ → ℝ) (x y : ℝ) :=
  iteratedDeriv i (fun r => iteratedDeriv q (F r) y) x

private def entry (f : Field) {q : ℕ} (w : Fin q → Point) : Field :=
  fun z => iteratedFDeriv ℝ q f z w

private theorem entry_smooth (hf : ContDiffAt ℝ ∞ f z) {q : ℕ} (w : Fin q → Point) :
    ContDiffAt ℝ ∞ (entry f w) z :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => Point) ℝ w).contDiff.contDiffAt.comp z
    (hf.iteratedFDeriv_right (by simp))

private theorem along (φ : ℝ → Point) (u : Point) (hd : HasDerivAt φ u x)
    (hf : ContDiffAt ℝ ∞ f (φ x)) {q : ℕ} (w : Fin q → Point) :
    deriv (entry f w ∘ φ) x = entry f (Fin.cons u w) (φ x) := by
  have he := (entry_smooth hf w).differentiableAt (by simp)
  have ht := (hf.iteratedFDeriv_right (i := q) (m := ∞) (by simp)).differentiableAt (by simp)
  rw [(he.hasFDerivAt.comp_hasDerivAt x hd).deriv]
  unfold entry
  rw [ht.iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero,Fin.tail_cons]

private theorem vertical (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (q : ℕ)
    (hz : (x,y) ∈ U) :
    iteratedDeriv q (fun t => f (x,t)) y = entry f (fun _ : Fin q => (0,1)) (x,y) := by
  induction q generalizing y with
  | zero => simp [entry]
  | succ q ih =>
    let w := fun _ : Fin q => ((0,1):Point)
    let φ := fun t : ℝ => (x,t)
    have hφ : Continuous φ := continuous_const.prodMk continuous_id
    have he : iteratedDeriv q (fun t => f (x,t)) =ᶠ[𝓝 y] entry f w ∘ φ := by
      filter_upwards [(hφ.continuousAt (x := y)).eventually (ho.mem_nhds hz)] with t ht
      exact ih ht
    have hφ' : HasDerivAt φ (0,1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    have hw : Fin.cons ((0,1):Point) w = fun _ => (0,1) := by
      ext i <;> cases i using Fin.cases <;> simp [w]
    rw [iteratedDeriv_succ,he.deriv_eq,along φ _ hφ' (hf.contDiffAt (ho.mem_nhds hz)),hw]

private theorem vertical_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : (x,y) ∈ U) (q : ℕ) :
    ContDiffAt ℝ ∞ (fun r => iteratedDeriv q (fun t => f (r,t)) y) x := by
  let φ := fun r : ℝ => (r,y)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.prodMk contDiff_const
  have hs := entry_smooth (hf.contDiffAt (ho.mem_nhds hz)) (fun _ : Fin q => ((0,1):Point))
  refine (hs.comp x hφ.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hφ.continuous.continuousAt (x := x)).eventually (ho.mem_nhds hz)] with r hr
  exact vertical ho hf q hr

private theorem entry_bound (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : (x,y) ∈ U) (i : ℕ) {q : ℕ} (w : Fin q → Point) (hw : ∀ j, ‖w j‖ = 1) :
    |iteratedDeriv i (fun r => entry f w (r,y)) x| ≤ ‖iteratedFDeriv ℝ (q+i) f (x,y)‖ := by
  induction i generalizing q with
  | zero => simpa [entry,hw] using (iteratedFDeriv ℝ q f (x,y)).le_opNorm w
  | succ i ih =>
    let φ := fun r : ℝ => (r,y)
    let w' : Fin (q+1) → Point := Fin.cons ((1,0):Point) w
    have hφ : Continuous φ := continuous_id.prodMk continuous_const
    have he : deriv (fun r => entry f w (r,y)) =ᶠ[𝓝 x] fun r => entry f w' (r,y) := by
      filter_upwards [(hφ.continuousAt (x := x)).eventually (ho.mem_nhds hz)] with r hr
      exact along φ (1,0) ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y))
        (hf.contDiffAt (ho.mem_nhds hr)) w
    have hw' : ∀ j, ‖w' j‖ = 1 := by
      intro j
      cases j using Fin.cases with
      | zero => simp [w',Prod.norm_def]
      | succ j => simpa [w'] using hw j
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq i,show q+(i+1)=q+1+i by omega]
    exact ih w' hw'

theorem mixed_le_tensor (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hz : (x,y) ∈ U) (i q : ℕ) :
    |mixed i q (Function.curry f) x y| ≤ ‖iteratedFDeriv ℝ (q+i) f (x,y)‖ := by
  have hφ : Continuous (fun r : ℝ => (r,y)) := continuous_id.prodMk continuous_const
  have he : (fun r => iteratedDeriv q (Function.curry f r) y) =ᶠ[𝓝 x]
      fun r => entry f (fun _ : Fin q => (0,1)) (r,y) := by
    filter_upwards [(hφ.continuousAt (x := x)).eventually (ho.mem_nhds hz)] with r hr
    exact vertical ho hf q hr
  rw [mixed,he.iteratedDeriv_eq i]
  exact entry_bound ho hf hz i _ (by simp [Prod.norm_def])

private theorem scale (q : ℕ) (f : ℝ → ℝ) (c t : ℝ) :
    iteratedDeriv q (fun s => f (c*s)) t = c^q * iteratedDeriv q f (c*t) := by
  induction q generalizing f with
  | zero => simp
  | succ q ih =>
    have he : deriv (fun s => f (c*s)) = fun s => c * deriv f (c*s) :=
      funext fun s => deriv_comp_mul_left c f s
    rw [iteratedDeriv_succ',iteratedDeriv_succ' (f := f),he,iteratedDeriv_const_mul_field,
      ih,pow_succ',mul_assoc]

theorem mixed_scale (i q : ℕ) (F : ℝ → ℝ → ℝ) (a c x y : ℝ) :
    mixed i q (fun r v => a * F (c*r) (c*v)) x y =
      a * c^q * c^i * mixed i q F (c*x) (c*y) := by
  have he : (fun r => iteratedDeriv q (fun v => a * F (c*r) (c*v)) y) =
      fun r => (a*c^q) * iteratedDeriv q (F (c*r)) (c*y) := by
    ext r
    rw [iteratedDeriv_const_mul_field,scale,mul_assoc]
  rw [mixed,he,iteratedDeriv_const_mul_field,scale i (fun r => iteratedDeriv q (F r) (c*y)),
    mixed,mul_assoc (a*c^q)]

private theorem factorial_split (q i : ℕ) :
    ((q+i).factorial : ℝ) ≤ (2:ℝ)^(q+i) * q.factorial * i.factorial := by
  have hb : (q+i).factorial ≤ 2^(q+i) * q.factorial * i.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial q i]
    gcongr
    exact Nat.choose_le_two_pow _ _
  exact_mod_cast hb

private theorem package (A D : ℝ) (ha : 0 < A) (hd : 0 < D) (q i : ℕ) :
    A * D^(q+i) * (q+i).factorial ≤
      (A * (2*D)^i * i.factorial) * (2*D)^q * q.factorial := by
  refine (mul_le_mul_of_nonneg_left (factorial_split q i)
    (by positivity : 0 ≤ A * D^(q+i))).trans_eq ?_
  rw [pow_add,pow_add,mul_pow,mul_pow]
  ring

private theorem plane_region (α : ℝ) :
    ContDiffOn ℝ ∞ (planePotential α) ({0}ᶜ : Set Point) :=
  fun _ hz => (plane_smooth α hz).contDiffWithinAt

private theorem not_origin (h : 1/4 ≤ ‖z‖) : z ≠ 0 := by
  rintro rfl
  norm_num at h

/-- Common analytic constants on the central ball for the smooth part
and on a fixed annulus for the planar part. -/
private theorem tensor_bounds (ha : 0 < α) (h1 : α < 1) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ z : Point, ‖z‖ ≤ 3*π/2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (core α) z‖ ≤ A * D^n * n.factorial ∧
      (1/4 ≤ ‖z‖ → ‖iteratedFDeriv ℝ n (planePotential α) z‖ ≤ A * D^n * n.factorial) := by
  have hk := isCompact_closedBall (0:Point) (3*π/2)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ((core_smooth ha h1).continuousOn.mono
    (fun _ hz => box_mem (mem_closedBall_zero_iff.mp hz)))
  have hj := hk.inter_right (show IsClosed {z : Point | 1/4 ≤ ‖z‖} from
    isClosed_le continuous_const continuous_norm)
  obtain ⟨N,hN⟩ := hj.exists_bound_of_continuousOn
    ((plane_region α).continuousOn.mono (fun _ hz => not_origin hz.2))
  obtain ⟨D,hD,hb⟩ := kernel_bounds ha h1
  let A := max 8 (max M N)
  have hA : 8 ≤ A := le_max_left _ _
  refine ⟨A,4*D,by linarith,by positivity,?_⟩
  intro z hz n
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
    have hz' := mem_closedBall_zero_iff.mpr hz
    exact ⟨(hM _ hz').trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun hl => (hN _ ⟨hz',hl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  | succ n =>
    have hf : (n.factorial : ℝ) ≤ ((n+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    constructor
    · refine (core_bound ha h1 (box_mem hz) n).trans
        ((mul_le_mul_of_nonneg_left (hb _ hz n).1 (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
      rw [← mul_assoc]
      gcongr <;> linarith
    intro hl
    have hn := not_origin hl
    have hr := FirstKernel.radius_bound ha h1 (hl.trans (Kernel.norm_le_radius z)) n
    have hv := (le_add_of_nonneg_right (norm_nonneg _)).trans ((hb z hz n).2 hn)
    refine (plane_bound α hn n).trans ((mul_le_mul_of_nonneg_left hv
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    calc
      _ ≤ 2 * (D^(n+1) * n.factorial * (4 * 4^(n+1))) := by gcongr
      _ = 8 * (4*D)^(n+1) * n.factorial := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr

private def cut (ρ : ℝ → ℝ) (x : ℝ) := 1 - ρ (x/(π/4))

private theorem cut_smooth (hc : Cutoff ρ K) : ContDiff ℝ ∞ (cut ρ) :=
  contDiff_const.sub (hc.smooth.comp (contDiff_id.div_const _))

private theorem near (hc : Cutoff ρ K) (hx : |x| < 1/4) (y : ℝ) (i q : ℕ) :
    mixed i q (Function.curry (base ρ α)) x y =
      mixed i q (Function.curry (core α)) x y := by
  unfold mixed
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with r hr
  have hcut : ρ (r/(π/4)) = 1 := by
    apply hc.plateau
    rw [abs_div,abs_of_pos (show 0 < π/4 by positivity),div_le_iff₀ (by positivity)]
    change |r| < 1/4 at hr
    linarith [Real.pi_gt_three]
  change iteratedDeriv q (fun t => base ρ α (r,t)) y = iteratedDeriv q (fun t => core α (r,t)) y
  simp only [base,hcut,sub_self,zero_mul,add_zero]

private theorem far (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K)
    (hz : (x,y) ∈ box) (hn : (x,y) ≠ (0:Point)) (i q : ℕ) :
    mixed i q (Function.curry (base ρ α)) x y =
      mixed i q (Function.curry (core α)) x y +
        ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * iteratedDeriv j (cut ρ) x *
          mixed (i-j) q (Function.curry (planePotential α)) x y := by
  let φ := fun r : ℝ => (r,y)
  have hφ : Continuous φ := continuous_id.prodMk continuous_const
  let g := fun r => iteratedDeriv q (fun t => core α (r,t)) y
  let h := fun r => iteratedDeriv q (fun t => planePotential α (r,t)) y
  have hs : ContDiffAt ℝ ∞ g x := vertical_smooth isOpen_ball (core_smooth ha h1) hz _
  have ht : ContDiffAt ℝ ∞ h x := vertical_smooth isClosed_singleton.isOpen_compl
    (plane_region α) hn _
  have he : (fun r => iteratedDeriv q (Function.curry (base ρ α) r) y) =ᶠ[𝓝 x]
      g + cut ρ * h := by
    filter_upwards [(hφ.continuousAt (x := x)).eventually (isOpen_ball.mem_nhds hz),
      (hφ.continuousAt (x := x)).eventually (eventually_ne_nhds hn)] with r hr hr'
    have hg : ContDiffAt ℝ (↑q) (fun t => core α (r,t)) y :=
      (((core_smooth ha h1).contDiffAt (isOpen_ball.mem_nhds hr)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    have hh : ContDiffAt ℝ (↑q) (fun t => cut ρ r * planePotential α (r,t)) y :=
      contDiffAt_const.mul (((plane_smooth α hr').comp y
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp))
    change iteratedDeriv q ((fun t => core α (r,t)) + fun t =>
      cut ρ r * planePotential α (r,t)) y = _
    rw [iteratedDeriv_add hg hh,iteratedDeriv_const_mul_field]
    rfl
  have hsc := (cut_smooth hc).contDiffAt (x := x)
  have hmul : ContDiffAt ℝ ∞ (cut ρ * h) x := hsc.mul ht
  rw [mixed,he.iteratedDeriv_eq i,iteratedDeriv_add (hs.of_le (by simp))
    (hmul.of_le (by simp)),iteratedDeriv_mul (hsc.of_le (by simp)) (ht.of_le (by simp))]
  rfl

/-- All horizontal orders share the vertical rate. -/
theorem base_mixed (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) :
    ∃ (C : ℝ) (B : ℕ → ℝ), 0 < C ∧ (∀ i, 0 < B i) ∧
      ∀ x y : ℝ, ‖(x,y)‖ ≤ 3*π/2 → ∀ i q : ℕ,
        |mixed i q (Function.curry (base ρ α)) x y| ≤ B i * C^q * q.factorial := by
  obtain ⟨A,D,hA,hD,hb⟩ := tensor_bounds ha h1
  choose M hM using fun j : ℕ =>
    (isCompact_Icc (a := -(3*π/2)) (b := 3*π/2)).exists_bound_of_continuousOn
      (((cut_smooth hc).continuous_iteratedDeriv j (by simp)).continuousOn)
  let H (i : ℕ) := A * (2*D)^i * i.factorial
  let W (i j : ℕ) := (i.choose j : ℝ) * |M j| * H (i-j)
  have hH (i : ℕ) : 0 < H i := by unfold H; positivity
  have hW (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range (i+1), W i j := by
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (by positivity) (hH _).le
  refine ⟨2*D,fun i => H i + ∑ j ∈ Finset.range (i+1), W i j,by positivity,
    fun i => add_pos_of_pos_of_nonneg (hH i) (hW i),?_⟩
  intro x y hz i q
  have hr : |x| ≤ 3*π/2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
    exact (max_le_iff.mp hz).1
  have ht := box_mem hz
  have hcore : |mixed i q (Function.curry (core α)) x y| ≤ H i * (2*D)^q * q.factorial :=
    (mixed_le_tensor isOpen_ball (core_smooth ha h1) ht i q).trans
      (((hb _ hz _).1).trans (package A D hA hD q i))
  rw [add_mul,add_mul]
  by_cases hx : |x| < 1/4
  · rw [near hc hx]
    exact hcore.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (hW i) (by positivity)) (by positivity)))
  have hl : 1/4 ≤ ‖(x,y)‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact le_max_of_le_left (le_of_not_gt hx)
  have hn := not_origin hl
  rw [far ha h1 hc ht hn]
  refine (abs_add_le _ _).trans (add_le_add hcore ?_)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have hp := (mixed_le_tensor isClosed_singleton.isOpen_compl
    (plane_region α) hn (i-j) q).trans (((hb _ hz _).2 hl).trans (package A D hA hD q (i-j)))
  have hm : |iteratedDeriv j (cut ρ) x| ≤ |M j| := by
    rw [← Real.norm_eq_abs]
    exact (hM _ x (abs_le.mp hr)).trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hp
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold W H
  ring

/-- Equation (st:Eper) on the full closed central horizontal period, including
the two seams and the smooth value at the cancelled pole. -/
theorem bounds (ha : 0 < α) (h1 : α < 1) (hc : Cutoff ρ K) :
    ∃ (C : ℝ) (B : ℕ → ℝ), 0 < C ∧ (∀ i, 0 < B i) ∧
      ∀ P : ℝ, 64 ≤ P → ∀ i q : ℕ, ∀ v : ℝ, |v| ≤ 4 → ∀ r ∈ FirstIntegral.R P,
        |iteratedDeriv i (fun t => iteratedDeriv q (E ρ α P t) v) r| ≤
          B i * C^q * q.factorial * P^(-α-(i:ℝ)-(q:ℝ)) := by
  obtain ⟨C,B,hC,hB,hb⟩ := base_mixed ha h1 hc
  refine ⟨2*π*C,fun i => (2*π)^α * (2*π)^i * B i,by positivity,
    fun i => mul_pos (by positivity) (hB i),?_⟩
  intro P hp i q v hv r hr
  have hp' : 0 < P := by linarith
  have hd : 0 < 2*π/P := by positivity
  have hs := mixed_scale i q (Function.curry (base ρ α)) ((2*π/P)^α) (2*π/P) r v
  change |mixed i q (fun x y => (2*π/P)^α * Function.curry (base ρ α)
    (2*π/P*x) (2*π/P*y)) r v| ≤ _
  rw [hs,abs_mul,abs_of_pos (by positivity : 0 < (2*π/P)^α * (2*π/P)^q * (2*π/P)^i)]
  refine (mul_le_mul_of_nonneg_left (hb _ _ (scaled_bound hp hr hv) i q)
    (by positivity : 0 ≤ (2*π/P)^α * (2*π/P)^q * (2*π/P)^i)).trans_eq ?_
  rw [Real.div_rpow (by positivity) hp'.le,div_pow,div_pow,Real.rpow_sub hp',
    Real.rpow_sub hp',Real.rpow_natCast,Real.rpow_natCast,Real.rpow_neg hp'.le,mul_pow]
  ring

/-- The periodic representative inherits the same constants at every real
horizontal coordinate, including all translates of the seams. -/
theorem global_bounds (ha : 0 < α) (h1 : α < 1) :
    ∃ (C : ℝ) (B : ℕ → ℝ), 0 < C ∧ (∀ i, 0 < B i) ∧
      ∀ P : ℝ, 64 < P → ∀ i q : ℕ, ∀ v : ℝ, |v| ≤ 4 → ∀ r : ℝ,
        |iteratedDeriv i (fun t => iteratedDeriv q (FirstKernelTrace.extension α P t) v) r| ≤
          B i * C^q * q.factorial * P^(-α-(i:ℝ)-(q:ℝ)) := by
  obtain ⟨C,B,hC,hB,hb⟩ := bounds ha h1 GevreyBump.cutoff
  exact ⟨C,B,hC,hB,fun P hp i q v hv =>
    FirstKernelTrace.mixed_transfer ha h1 hp hv i q (hb P hp.le i q v hv)⟩

/-- The two small factors and the derivative bound in (st:Eper), for the
same period and constants uniform in the admissible final wavelength. -/
theorem st_Eper (ha : 0 < α) (h1 : α < 1) (A : ℝ) :
    ∃ (C : ℝ) (B : ℕ → ℝ), 0 < C ∧ (∀ i, 0 < B i) ∧
      ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 A,
        let P := 2*π / (l/(FirstScale.waveCount α L:ℝ))
        64 < P ∧ P^(-α) ≤ A^α / L^200 ∧ P^(-1-α) ≤ (A^α)^2 / L^400 ∧
        ∀ i q : ℕ, ∀ v : ℝ, |v| ≤ 4 → ∀ r : ℝ,
          |iteratedDeriv i (fun t => iteratedDeriv q (FirstKernelTrace.extension α P t) v) r| ≤
            B i * C^q * q.factorial * P^(-α-(i:ℝ)-(q:ℝ)) := by
  obtain ⟨C,B,hC,hB,hb⟩ := global_bounds ha h1
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),FirstMultiplier.period_large ha h1 (1/4) A]
    with L hL hP
  intro l hl P
  have hp : 64 < P := lt_of_lt_of_le (by norm_num) (hP l hl).2
  have hp' : 0 < P := by linarith
  have ht : P^(-α) ≤ A^α / L^200 := FirstNonlinearCut.power hL ha hl
  refine ⟨hp,ht,?_,hb _ hp⟩
  calc
    P^(-1-α) ≤ P^(-α + -α) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (P^(-α))^2 := by rw [Real.rpow_add hp',sq]
    _ ≤ (A^α / L^200)^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = _ := by rw [div_pow,← pow_mul]

end Gsqg.FirstKernelMixed
