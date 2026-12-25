module

public import Gsqg.OldGevrey
public import Gsqg.SpreadPhysical
public import Gsqg.ProjectedFrame
public import Gsqg.FirstStretch

@[expose] public section

/-!
# From the assigned frames to the induction inputs of §6

The comparisons in Lemma 6.9 use (M1) and the separate comparison across
successive frames in Lemma 6.8(a). We keep the latter explicit. At a fixed
point the inherited matrix tests identify both the true matrix and a
central plateau. For auxiliary estimates on the older strips only, using
half the cutoff radius allows the tests themselves to supply this plateau.
-/

noncomputable section
open Filter Real Set
namespace Gsqg.OldWidths
open StripSpace StripSpace.Parameters StripSource StripMap MovingFrame Outer

variable {α b c C τ γ d : ℝ} {a : Parameters}

/-- Exactly the part of the matrix class used for width comparisons. -/
structure M1 (c C b : ℝ) (n : ℕ) {M : ℝ → Mat} (F : Frame (b^40) M) : Prop where
  cont : ContinuousOn M (Icc 0 (b^40))
  size : ∀ t ∈ Icc 0 (b^40), ‖M t‖ ≤ C * Scales.H b n
  grow : exp (c*Scales.L b n) ≤ F.g (b^40) ∧ F.g (b^40) ≤ exp (C*Scales.L b n)
  ratio : ∀ r t, 0 ≤ r → r ≤ t → t ≤ b^40 → F.g r ≤ Scales.p b n * F.g t

theorem M1.first {M : ℝ → Mat} {F : Frame (b^40) M} {s : ℝ → ℝ}
    (h : FirstStretch.Member c C τ b F s) : M1 c C b 0 F := by
  refine ⟨h.cont,?_,h.grow,?_⟩
  · simpa only [Scales.H, mul_one, FirstStretch.full, FirstStretch.time] using h.size
  · simpa [Scales.p,Scales.loss,Scales.L,FirstStretch.time] using h.ratio

theorem M1.bounds {M : ℝ → Mat} {F : Frame (b^40) M} {n : ℕ}
    (h : M1 c C b n F) (hlog : 8 ≤ log b) (hb : 0 < b) (t : ℝ) (ht : t ∈ Icc 0 (b^40)) :
    F.g 0 ≤ 2 * F.g t ∧ F.g t ≤ 2 * F.g (b^40) := by
  have hp := Scales.p_bound hlog hb n
  exact ⟨(h.ratio 0 t le_rfl ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_right hp (F.positive _ ht).le),
    (h.ratio t (b^40) ht.1 ht.2 le_rfl).trans (mul_le_mul_of_nonneg_right hp
      (F.positive _ ⟨ht.1.trans ht.2,le_rfl⟩).le)⟩

/-- The relative first-column comparison from `EarlyStretch.global_ratio`
implies both the inductive ratio and the comparison between consecutive
frames. Only positivity of the old multiplier and `L ≥ 1` are needed. -/
theorem M1.step {M N : ℝ → Mat} {F : Frame (b^40) M} {G : Frame (b^40) N} {n : ℕ}
    (h : M1 c C b n F) (hb : 1 ≤ b) (hc : ContinuousOn N (Icc 0 (b^40)))
    (hs : ∀ t ∈ Icc 0 (b^40), ‖N t‖ ≤ C * Scales.H b (n+1))
    (hg : exp (c*Scales.L b (n+1)) ≤ G.g (b^40) ∧
      G.g (b^40) ≤ exp (C*Scales.L b (n+1)))
    (hr : ∀ r t, 0 ≤ r → r ≤ t → t ≤ b^40 →
      Stretch.length (Stretch.relative F G r).1 (Stretch.relative F G r).2 ≤
        (1 + (Scales.L b (n+1))⁻¹ ^ 10) *
          Stretch.length (Stretch.relative F G t).1 (Stretch.relative F G t).2) :
    M1 c C b (n+1) G ∧ ∀ t ∈ Icc 0 (b^40), F.g t / 2 ≤ G.g t := by
  have hl := hb.trans (Scales.initial_le_L hb (n+1))
  have hp : 0 ≤ Scales.p b n := by
    unfold Scales.p
    exact Finset.prod_nonneg fun i _ => add_nonneg zero_le_one
      (Scales.loss_pos (zero_lt_one.trans_le hb) i).le
  refine ⟨⟨hc,hs,hg,?_⟩,?_⟩
  · intro r t h0 hrt ht
    rw [Scales.p_succ, Scales.loss, one_div,← inv_pow]
    exact Stretch.transfer_ratio F G ⟨h0,hrt.trans ht⟩ ⟨h0.trans hrt,ht⟩ hp
      (h.ratio r t h0 hrt ht) (hr r t h0 hrt ht)
  · intro t ht
    have hℓ := zero_lt_one.trans_le hl
    exact Stretch.length_floor F G ht
      (pow_le_one₀ (inv_nonneg.mpr hℓ.le) (inv_le_one_of_one_le₀ hl))
      (hr 0 t le_rfl ht.1 ht.2)


/-- Successive lengths are the lengths of the actual matrix flows. -/
def physicalWidth {M : ℕ → ℝ → Mat} (F : ∀ n, Frame (b^40) (M n))
    (δ₁ t : ℝ) : ℕ → ℝ := Widths.delta b δ₁ fun j => (F j).g t

theorem physicalWidth_succ {M : ℕ → ℝ → Mat} (F : ∀ n, Frame (b^40) (M n))
    (δ₁ t : ℝ) (n : ℕ) :
    physicalWidth F δ₁ t (n+1) = (F n).δ (Widths.w (Scales.L b n)) t := rfl

/-- All of (ou:w) with the actual frame lengths. -/
theorem widths (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hd : 0 < d) (hC : 1 ≤ C) (CN : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam →
    ∀ {M : ℕ → ℝ → Mat} {F : ∀ n, Frame (b^40) (M n)} {c : ℝ},
      (∀ n, M1 c C b n (F n)) →
      (∀ n t, t ∈ Icc 0 (b^40) → (F n).g t / 2 ≤ (F (n+1)).g t) →
    ∀ n t, t ∈ Icc 0 (b^40) →
    let δ := physicalWidth F (lam/N) t
    let ν := Scales.H b (n+1) * ((F n).g t / (F n).g (b^40)) ^ α
    exp (-2*C*Scales.L b n) ≤ δ (n+1) ∧ δ (n+1) ≤ 2 * Widths.w (Scales.L b n) ∧
      δ (n+1) ≤ exp (-(9/10)*√(Scales.L b n)) * (γ * δ n) ∧
      exp (-(9/10)*√(Scales.L b n)) * (γ * δ n) ≤ δ n ∧ 0 < ν ∧
      ν ≤ 2 * Scales.H b (n+1) := by
  filter_upwards [Widths.widths hα h1 hγ hγ' hd hC CN,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,eventually_gt_atTop 0] with b hw hlog hb
  intro N lam hN hN' hlam M F c h hstep
  exact hw N lam hN hN' hlam (fun j => (F j).g) (fun j => (F j).g_zero)
    (fun j => (h j).grow.2) (fun j => (h j).bounds hlog hb) hstep

/-- Inverting the implication in `Outputs.fixed_data` uses periodicity of
the lifted profile. The plane output need only agree on the central cell. -/
theorem fixed_of_matches {o : Outputs a c C} (hr : Ready a c C) {x : a.enlarge.space}
    (hx : Matches o x) : Function.IsFixedPt (o.selfmap hr) x := by
  refine (fixed_iff _ _).mpr ⟨hx.2.2,?_⟩
  rintro (_|n)
  · exact hx.1
  funext z
  let k := StripMap.shift z
  have hper := ((a.enlarge.stripBounds x.property).regular (n+1)).2 (z - lattice k) k
  rw [sub_add_cancel] at hper
  exact hper.trans (hx.2.1 n _ (StripMap.shift_mem z))

theorem cell_of_small {z : Point} (hz : Kernel.radius z ≤ 1) : z ∈ cell := by
  have h := ((Kernel.norm_le_radius z).trans hz).trans
    (show (1:ℝ) ≤ π by linarith [Real.two_le_pi])
  have h₁ : |z.1| ≤ π := (Real.norm_eq_abs _ ▸ norm_fst_le z : |z.1| ≤ ‖z‖).trans h
  have h₂ : |z.2| ≤ π := (Real.norm_eq_abs _ ▸ norm_snd_le z : |z.2| ≤ ‖z‖).trans h
  exact ⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₂).1⟩,⟨(abs_le.mp h₁).2,(abs_le.mp h₂).2⟩⟩

/-- The single-radius test at index i suffices for the older-strip
estimates with auxiliary parameter γ/2. No new support hypothesis on the
transported strip is introduced. -/
theorem test_plateau {T : ℝ} {v : Family a T} {x : a.space} {i : ℕ}
    {p : Prediction a T} {ha : 0 < a.α} {h1 : a.α < 1} {hd : StripData.Conclusions a}
    (ht : p.Tests v i ha h1 hd x) (t : Icc 0 T) {δ : ℝ}
    (hr : p.radius.val (x,t) = γ * δ) {z : Point}
    (hz : Kernel.radius z < 2 * (γ/2 * δ)) : v.strip i (x,t) z = 1 := by
  rw [show 2*(γ/2*δ) = γ*δ by ring, ← hr] at hz
  refine ht.plateau t z (cell_of_small (hz.le.trans (p.radius.upper _))) ?_ i le_rfl
  rw [show Transport.square z = Kernel.radius z ^ 2 from (HeatKernel.radius_sq z).symm]
  exact pow_lt_pow_left₀ hz ((norm_nonneg _).trans (Kernel.norm_le_radius _)) (by norm_num)


/-- Feed the induction in `Outer.witness_of_matrix_tests` directly to
Lemmas 6.16–6.20. The tests are required only through strip n. The
stretch and the cutoff radii are those of the same retracted paths. -/
theorem projected (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hd : 0 < d) (hC : 1 ≤ C) (CN : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ {o : Outputs a c C} (_ : Ready a c C) {x : a.enlarge.space}, Matches o x →
    ∀ {v : Family a.enlarge (b^40)} (P : ℕ → Prediction a.enlarge (b^40))
      (ha : 0 < a.α) (h₁ : a.α < 1) (hdata : StripData.Conclusions a.enlarge) (hT : 0 ≤ b^40),
    let F := fun n => (P n).frame v n ha h₁ hdata hT x
    (∀ i, M1 c C b i (F i)) →
    (∀ i t, t ∈ Icc 0 (b^40) → (F i).g t / 2 ≤ (F (i+1)).g t) →
    (∀ i, o.stretch x i = (F i).g (b^40)) →
    ∀ n : ℕ, (∀ i ≤ n, ∀ t : Icc (0:ℝ) (b^40),
      (P i).radius.val (x,t) = γ * physicalWidth F a.δ t i) →
    (∀ i ≤ n, (P i).Tests v i ha h₁ hdata x) →
    SpreadPhysical.Hypotheses v x (F n) n b C (2 * (γ/2)^(-α)) := by
  filter_upwards [SpreadPhysical.hypotheses_of_fixed_point (c := c) hα h1
    (show 0 < γ/2 by positivity) (by linarith) hd hC CN,
    Real.tendsto_log_atTop.eventually_ge_atTop 8, eventually_gt_atTop 0] with b hs hlog hb
  intro a he hL N lam hN hN' hlam hδ o hr x hx v P ha h₁ hdata hT F
    hM hstep hstretch n hR htests
  have hπ : γ/2 * a.δ < π/2 := by
    let t : Icc (0:ℝ) (b^40) := ⟨0,le_rfl,hT⟩
    have h₀ := (P 0).radius.upper (x,t)
    rw [hR 0 (Nat.zero_le n)] at h₀
    change γ * a.δ ≤ 1 at h₀
    linarith [Real.two_le_pi]
  refine hs he hL hN hN' hlam hδ hπ o hr (fixed_of_matches hr hx)
    (fun i => (F i).g) hstretch (fun i => (F i).g_zero)
    (fun i => (hM i).bounds hlog hb) hstep (fun _ _ => rfl)
    (hM n).cont (hM n).size (fun r hr s hsr => (hM n).ratio _ _ hr.1 hsr.1 hsr.2) ?_ ?_
  · intro t
    exact ((P n).coefficient_on v n ha h₁ hdata x t).trans
      ((P n).actual v n ha h₁ hdata x (htests n le_rfl) t)
  · intro t i hi z hz
    refine test_plateau (htests i hi) t (hR i hi t) ?_
    rw [hδ]
    exact hz

/-- Evaluation of the older-strip estimate on the induction hypotheses.
The normalized coordinates and the true matrix are identified only at
the fixed datum x. The family elsewhere may still be projected. -/
theorem old_third {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α →
    a.L = Scales.L b → StripData.Conclusions a →
    ∀ {T CH : ℝ} {v : Family a T} {x : a.space} {M : ℝ → Mat} {F : Frame T M} {n : ℕ},
    SpreadPhysical.Hypotheses v x F n b CH A →
    ∀ (t : Icc (0:ℝ) T) (N : StripRegions.Rect (a.space × Icc 0 T)),
    N.δ (x,t) = F.δ (a.width n) t →
    ∀ U : a.space × Icc 0 T → Mat, U (x,t) = M t →
    ∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
    StripGevrey.Third α (Scales.D α b n) B d (Widths.Rb α (Scales.L b n))
      (StripGevrey.oldTerm v n U N (x,t)) := by
  obtain ⟨B,hB,ht⟩ := OldGevrey.old_third hα h1 hA
  refine ⟨B,hB,?_⟩
  filter_upwards [ht] with b hh
  intro a ha hL hd T CH v x M F n hs t N hN U hU
  obtain ⟨R,hprefix,hhw⟩ := hs.older t
  have hb : a.L 0 = b := by rw [hL]; rfl
  exact hh ha hb hd hprefix N (hN.trans_le hhw) U (hU.trans (hs.identified t))

section Inherited

variable {T CH A : ℝ} {v : Family a T} {x : a.space}
  {M : ℝ → Mat} {F : Frame T M} {n : ℕ}

/-- The previous tests automatically cover the older part of the cutoff
test for the next matrix in (ou:end). The new strip itself still requires
the comparison argument. -/
theorem inherited (hs : SpreadPhysical.Hypotheses v x F n b CH A) (t : Icc 0 T)
    (r : StripMatrix.Radius a T) (hr : r.val (x,t) = γ * F.δ (a.width n) t)
    (hγ : γ ≤ 1) (z : Point) (_hz : z ∈ cell) (hz : Transport.square z < r.val (x,t)^2) :
    ∀ i ≤ n, v.strip i (x,t) z = 1 := by
  obtain ⟨R,hp,hw⟩ := hs.older t
  have h₁ : Kernel.radius z ≤ r.val (x,t) := by
    change √(Transport.square z) ≤ _
    exact (Real.sqrt_le_sqrt hz.le).trans_eq (Real.sqrt_sq (r.pos _).le)
  have h₂ : r.val (x,t) ≤ F.δ (a.width n) t := by
    rw [hr]
    exact mul_le_of_le_one_left (F.δ_pos (exp_pos _) t.property).le hγ
  have h₃ := hw.trans (mul_le_of_le_one_left (hp.positive n le_rfl).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _))))
  intro i hi
  apply hp.plateau i hi
  exact ((h₁.trans h₂).trans (h₃.trans (hp.nested i hi))).trans_lt
    (by linarith [hp.positive i hi])

/-- The full old rectangle is in the plateau. This yields the exact
vanishing used in `StripGevrey.raw_terms` and `ComparisonSplit.Joined`. -/
theorem zero_region :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T CH A : ℝ}
      {v : Family a T} {x : a.space} {M : ℝ → Mat} {F : Frame T M} {n : ℕ},
    SpreadPhysical.Hypotheses v x F n b CH A →
    ∀ (t : Icc 0 T) (O : StripRegions.Rect (a.space × Icc 0 T)),
    O.δ (x,t) = F.δ (a.width n) t →
    O.r (x,t) ≤ 2 * OldStrips.outer (Scales.L b n) * Scales.Q b (n+1)^4 →
    O.s (x,t) ≤ 2 * OldStrips.outer (Scales.L b n) →
    ∀ z ∈ O.region (x,t), v.centeredSum n (x,t) z = 0 := by
  filter_upwards [OldStrips.zero_box] with b hh
  intro a T CH A v x M F n hs t O hO
  obtain ⟨R,hprefix,hw⟩ := hs.older t
  exact hh hprefix O (hO.trans_le hw)

end Inherited

end Gsqg.OldWidths
