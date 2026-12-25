module

public import Gsqg.OuterSelection
public import Gsqg.ComparisonGeneral

@[expose] public section

/-!
# A single choice of later profiles for the outer map

The threshold in (S3) is chosen before the local scale and the input
datum. At each L choose a maximum over all eligible orders, with two
extra derivatives for the early construction. This maximum dominates
the smaller order cap used in Lemma 6.10. A single mollified profile
therefore satisfies all the common bounds requested by PlaneResult.
-/

noncomputable section
namespace Gsqg.OuterProfile
open Set Filter Real StripSpace StripMap Scales ComparisonScales

set_option maxRecDepth 10000

/-- Requiring the threshold at m to be at least m makes the set of
eligible orders finite, without imposing any growth assumption on the
original thresholds. -/
structure Schedule where
  threshold : ℕ → ℝ
  zero : threshold 0 = 0
  mono : Monotone threshold
  lower : ∀ m : ℕ, (m:ℝ) ≤ threshold m

namespace Schedule
variable (s : Schedule)

def maximum (L : ℝ) := FlatSum.orderCap s.threshold ⌊L⌋₊ L

/-- EarlyGraph.of_graphs is indexed by r and constructs order r+2. -/
def order (L : ℝ) := s.maximum L + 2

theorem eligible {L : ℝ} (hL : 0 ≤ L) : s.threshold (s.maximum L) ≤ L :=
  (FlatSum.orderCap_spec ⌊L⌋₊ (s.zero.trans_le hL)).2

theorem largest {L : ℝ} {m : ℕ} (hm : s.threshold m ≤ L) : m ≤ s.maximum L :=
  FlatSum.le_orderCap (Nat.le_floor ((s.lower m).trans hm)) hm

theorem covered {L : ℝ} {m : ℕ} (hm : s.threshold m ≤ L) : m ≤ s.order L :=
  (s.largest hm).trans (Nat.le_add_right _ _)

theorem order_ge_two (L : ℝ) : 2 ≤ s.order L := Nat.le_add_left _ _

theorem cap_le {L : ℝ} (hL : 0 ≤ L) (j : ℕ) :
    FlatSum.orderCap s.threshold j L ≤ s.maximum L :=
  s.largest (FlatSum.orderCap_spec j (s.zero.trans_le hL)).2

theorem order_tendsto : Tendsto s.order atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (s.threshold i)] with L hL
  exact s.covered hL

end Schedule

/-- Transfer any finite-order estimates at the previous scale l to a
single choice of order at the current scale L=l^(5/4). Only the estimate
at base order two enters the residual lower threshold on l. -/
theorem schedule {Good : ℕ → ℝ → Prop}
    (h : ∀ r : ℕ, ∀ᶠ l in atTop, Good (r+2) l) :
    ∃ s : Schedule, ∀ᶠ l in atTop, Good (s.order (StripTimes.nextScale l)) l := by
  choose cut hcut using fun r => eventually_atTop.mp (h r)
  obtain ⟨θ,hm,hz,ht⟩ := FirstScale.threshold_transfer cut
  let s : Schedule := {
    threshold := fun m => max (m:ℝ) (θ m)
    zero := by simp [hz]
    mono := fun _ _ h => max_le_max (by exact_mod_cast h) (hm h)
    lower := fun _ => le_max_left _ _
  }
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (cut 0)] with l hl h₀
  apply hcut
  let m := s.maximum (StripTimes.nextScale l)
  have he : s.threshold m ≤ StripTimes.nextScale l := s.eligible (Real.rpow_nonneg hl _)
  rcases Nat.eq_zero_or_pos m with h|h
  · change cut m ≤ l
    rwa [h]
  · exact ht m l hl ((le_max_right _ _).trans he) m le_rfl h

/-- Choose one sequence before b. No dependence on the strip index
or a quantification over infinitely many orders at the first scale. -/
theorem schedule_all {Good : ℕ → ℝ → Prop}
    (h : ∀ r : ℕ, ∀ᶠ l in atTop, Good (r+2) l) :
    ∃ s : Schedule, ∀ᶠ b : ℝ in atTop, ∀ n, Good (s.order (L b (n+1))) (L b n) := by
  obtain ⟨s,hs⟩ := schedule h
  obtain ⟨l₀,hl⟩ := eventually_atTop.mp hs
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop l₀] with b hb hb' n
  exact hl _ (hb'.trans (initial_le_L hb n))

section Bounds

/-- The fixed-scale cost of smoothing at precision exp(-4 M), with
M depending on the current level only. -/
def fixedAt (Cw L : ℝ) (k : ℕ) :=
  StripMollify.fixedBound k (exp (-4 * exp (log L ^ 2) ^ (Cw+6)))

def fixed (b Cw : ℝ) (first : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => first
  | n+1 => fixedAt Cw (L b (n+1))

def common (D : ℕ → ℝ) (k : ℕ) := max 1 (StripMollify.uniformBound D k)

theorem fixed_first (b Cw : ℝ) (first : ℕ → ℝ) : fixed b Cw first 0 = first := rfl

theorem fixed_later (b Cw : ℝ) (first : ℕ → ℝ) (n k : ℕ) :
    fixed b Cw first (n+1) k =
      (∫ y, ‖iteratedFDeriv ℝ k StripMollify.omega y‖) * exp (4 * k * depth b Cw n) :=
  StripMollify.fixedBound_exp k (depth b Cw n)

theorem horizontal (α l : ℝ) :
    Plateau.horizontal α l = Widths.Rb α l * Widths.w l := Plateau.horizontal_eq α l

variable {α b c C lam Cw : ℝ} {N n m : ℕ} {q w : Field}
    {D first : ℕ → ℝ} {R : ℕ → ℕ → ℝ} {B : ℕ → ℝ}

/-- Conversion for any larger choice of constants. The order hypothesis
covers every threshold admitted at the level, even orders above n+2. -/
theorem plane {threshold : ℕ → ℝ}
    (hm : ∀ i, threshold i ≤ L b (n+1) → i ≤ m)
    (hR : ∀ k, fixedAt Cw (L b (n+1)) k ≤ R (n+1) k)
    (hB : ∀ k, StripMollify.uniformBound D k ≤ B k)
    (h : StripMollify.S3 (Widths.Rb α (L b n)) (Widths.w (L b n))
      (depth b Cw n) m D w q) :
    PlaneResult (Outer.selected α c C b lam N threshold R B) n q := by
  refine ⟨h.smooth,h.even,h.range,?_,?_,?_,?_⟩
  · intro z hx hy
    apply h.plateau z _ hy
    change |z.1| ≤ 1/2 * Plateau.horizontal α (L b n) at hx
    rwa [horizontal,← mul_assoc] at hx
  · intro z hz
    have hs : ¬(Widths.Rb α (L b n)*Widths.w (L b n) ≤ |z.1| ∨
        5/4 * Widths.w (L b n) ≤ |z.2|) := fun hv => hz (h.vanish z hv)
    push Not at hs
    exact ⟨hs.1.le.trans_eq (horizontal α (L b n)).symm,hs.2.le⟩
  · intro k z
    exact (h.all_orders k z).trans
      ((StripMollify.fixedBound_exp k (depth b Cw n)).symm.trans_le (hR k))
  · intro i hi k hk z
    exact (h.finite_order k (hk.trans (hm i hi)) z).trans (hB k)

/-- Choose the derivative constants in the box before the later data.
The sequence for the first strip is left untouched. -/
def parameters (s : Schedule) (α c C b lam : ℝ) (N : ℕ) (Cw : ℝ)
    (first D : ℕ → ℝ) : Parameters :=
  Outer.selected α c C b lam N s.threshold (fixed b Cw first) (common D)

theorem of_s3 (s : Schedule)
    (h : StripMollify.S3 (Widths.Rb α (L b n)) (Widths.w (L b n)) (depth b Cw n)
      (s.order (L b (n+1))) D w q) :
    PlaneResult (parameters s α c C b lam N Cw first D) n q :=
  plane (fun _ hi => s.covered hi) (fun _ => le_rfl) (fun _ => le_max_right _ _) h

end Bounds

section Result

open MovingFrame TimeChange ComparisonAssembly
variable {a : Parameters} {b C CV Cw γ : ℝ} {n : ℕ} {ρ : ℝ → ℝ}
  {M : a.space → ℝ → Mat} {Y : ∀ x, Frame (b^40) (M x)}
  {G : AssignedExterior.Geometry Y n C γ} {v : StripSource.Family a (b^40)}
  {x : a.space} {E : Exterior G v ρ CV Cw} {W : Path} {q : Field}

/-- The actual initial datum in the comparison result. In the outer
iteration a is the enlarged parameter space. Only its exponent is
needed here, while the output belongs to the original box. -/
theorem of_result (s : Schedule) {α c C' lam : ℝ} {N : ℕ} {D first : ℕ → ℝ}
    (he : a.α = α)
    (h : ComparisonResidual.Result E x W q (s.order (L b (n+1))) D) :
    PlaneResult (parameters s α c C' b lam N Cw first D) n q := by
  subst α
  exact of_s3 s h.initial

end Result

section General
open MovingFrame ComparisonAssembly

variable {α γ Cw : ℝ} {P : Weighted.Front} {he : P.ε ≤ 1/10}

/-- Precisely the local statement of ComparisonGeneral.uniform at
derivative order m. The threshold precedes all the parameters of the
outer box, including the first scale and the frame family. -/
def Local (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : ComparisonGeneral.Constants) (α γ Cw : ℝ) (m : ℕ) (l : ℝ) : Prop :=
  ∀ {a : Parameters} {b C CV : ℝ} {j : ℕ} {M : a.space → ℝ → Mat}
    {F : ∀ x, Frame (b^40) (M x)} {G : AssignedExterior.Geometry F j C γ}
    {v : StripSource.Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw} {x : a.space}
    {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
    a.α = α → L b j = l → ComparisonGeneral.Data P k m E x τ S f b₀ Z Y V₀ V₁ →
      ∃ w, ComparisonGeneral.Output P he k m E x τ f Z Y V₀ V₁ w

/-- One order works for the graph construction and for any further
finite-order estimates proved at the same previous scale. Constants
for the graph estimates may themselves depend on the chosen order. -/
theorem choose_with (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : ℕ → ComparisonGeneral.Constants)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hw : 2 ≤ Cw)
    {Extra : ℕ → ℝ → Prop} (extra : ∀ r : ℕ, ∀ᶠ l in atTop, Extra (r+2) l) :
    ∃ s : Schedule, ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let m := s.order (L b (j+1))
      Extra m (L b j) ∧ Local P he (k m) α γ Cw m (L b j) ∧ 2 ≤ Q b (j+1) := by
  apply schedule_all (Good := fun m l => Extra m l ∧ Local P he (k m) α γ Cw m l ∧
    2 ≤ StripTimes.q l)
  intro r
  have h : ∀ᶠ l in atTop, Local P he (k (r+2)) α γ Cw (r+2) l :=
    ComparisonGeneral.uniform P he (k (r+2)) r hα h1 hγ hw
  exact (extra r).and (h.and (StripTimes.tendsto_q.eventually_ge_atTop 2))

theorem uniform (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (k : ℕ → ComparisonGeneral.Constants)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hw : 2 ≤ Cw) :
    ∃ s : Schedule, ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let m := s.order (L b (j+1))
      Local P he (k m) α γ Cw m (L b j) ∧ 2 ≤ Q b (j+1) := by
  obtain ⟨s,h⟩ := choose_with P he k hα h1 hγ hw (Extra := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨s,h.mono fun b hb j => (hb j).2⟩

variable {a : Parameters} {b C CV : ℝ} {j : ℕ} {M : a.space → ℝ → Mat}
  {F : ∀ x, Frame (b^40) (M x)} {G : AssignedExterior.Geometry F j C γ}
  {v : StripSource.Family a (b^40)} {E : Exterior G v GevreyBump.ρ CV Cw}
  {x : a.space} {τ S f : ℝ} {b₀ : ℝ → ℝ} {Z Y : LevelGraph.Point → ℝ}
  {V₀ V₁ : Velocity} {k : ComparisonGeneral.Constants}

/-- Use the same early solution both for the profile in the box and
for the physical comparison. No choice is made separately for each
derivative of the profile. -/
theorem realize (s : Schedule)
    (hl : Local P he k α γ Cw (s.order (L b (j+1))) (L b j) ∧ 2 ≤ Q b (j+1))
    (hα : 0 < α) (h1 : α < 1) (hw : 2 ≤ Cw) (ha : a.α = α)
    (h : ComparisonGeneral.Data P k (s.order (L b (j+1))) E x τ S f b₀ Z Y V₀ V₁)
    (c C' lam : ℝ) (N : ℕ) (first : ℕ → ℝ) :
    ∃ w, ComparisonGeneral.Output P he k (s.order (L b (j+1))) E x τ f Z Y V₀ V₁ w ∧
      PlaneResult (parameters s α c C' b lam N Cw first (EarlyFinal.referenceBound P he)) j
        (ComparisonGeneral.initial a.α b Cw j τ w) ∧
      Nonempty (Strip E x (ComparisonGeneral.initial a.α b Cw j τ w)
        (ComparisonResidual.joined w (ComparisonGeneral.scalar P (F x) f Z))) := by
  obtain ⟨w,hw'⟩ := hl.1 ha rfl h
  exact ⟨w,hw',of_result s ha hw'.comparison,
    ⟨hw'.comparison.strip (ha.symm ▸ hα) (ha.symm ▸ h1) GevreyBump.cutoff hl.2 hw⟩⟩

end General
end Gsqg.OuterProfile
