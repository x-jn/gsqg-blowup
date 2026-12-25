module

public import Gsqg.SlowFamily
public import Gsqg.SlowLinear

@[expose] public section

/-!
# Strong continuity on the common slow space, §5.11 Step 2

The coordinate in the common space is the density multiplied by the
parameter's own weight. Thus contraction gives convergence as soon as
one Picard step is continuous on a fixed weighted vector. At the end
we remove the weights by another dominated convergence argument.
-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace Gsqg.SlowFixedContinuous
open SlowStrip
open SlowStrip.Scales (Symbol Flux)
open SlowLinear (Coefficient)

variable {T L c R : ℝ} {E : Type*} [NormedAddCommGroup E]
    {X : Type*} [TopologicalSpace X]

abbrev Time (T : ℝ) := Icc (0:ℝ) T
abbrev Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] := ℝ →₁[volume] C(Time T,E)

theorem dominated [FirstCountableTopology X] {F : X → ℝ →₁[volume] E} {g : X → ℝ → E} {b : ℝ → ℝ}
    (hg : ∀ x, F x =ᵐ[volume] g x)
    (hc : ∀ k, Continuous (fun x => g x k)) (hb : Integrable b)
    (hd : ∀ x k, ‖g x k‖ ≤ b k) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  have hm (y : X) : AEStronglyMeasurable (g y) volume :=
    (Lp.aestronglyMeasurable (F y)).congr (hg y)
  have h : Continuous (fun y => ∫ k, ‖g y k - g x k‖) := by
    apply continuous_of_dominated (fun y => ((hm y).sub (hm x)).norm) _ (hb.add hb)
    · exact ae_of_all _ fun k => ((hc k).sub continuous_const).norm
    · intro y
      refine ae_of_all _ fun k => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (hd y k) (hd x k))
  have he (y : X) : ‖F y - F x‖ = ∫ k, ‖g y k - g x k‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F y) (F x),hg x,hg y] with k h₁ h₂ h₃
    simp only [h₁,Pi.sub_apply,h₂,h₃]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [he]
  simpa [ContinuousAt] using h.continuousAt (x := x)

theorem varying {Y : Type*} [PseudoMetricSpace Y] {F : Type*} [PseudoMetricSpace F]
    {A : X → Y → F} {u : X → Y} {K : ℝ}
    (ha : ∀ v, Continuous (fun x => A x v))
    (hK : ∀ x v w, dist (A x v) (A x w) ≤ K * dist v w)
    (hu : Continuous u) : Continuous (fun x => A x (u x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Continuous (fun y => K * dist (u y) (u x) + dist (A y (u x)) (A x (u x))) :=
    (continuous_const.mul (hu.dist continuous_const)).add ((ha _).dist continuous_const)
  refine squeeze_zero (fun _ => dist_nonneg) (fun y =>
    (dist_triangle _ (A y (u x)) _).trans (add_le_add (hK y _ _) le_rfl)) ?_
  simpa [ContinuousAt] using h.continuousAt (x := x)

variable {Z : X → {p : Scales // p.T = T}}

theorem weight (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (k : ℝ) :
    Continuous (fun x : X × Time T => (retime (Z x.1)).weight k x.2) := by
  simp only [Scales.weight,Scales.exponent,Scales.radius,hc]
  change Continuous (fun x : X × Time T =>
    (1 + (retime (Z x.1)).bar x.2 * |k|) *
      Real.exp ((2 - (x.2 : ℝ)/T) * (c * (retime (Z x.1)).bar x.2) * |k|))
  fun_prop

variable [NormedSpace ℂ E]

theorem path (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    {a : ∀ x, (retime (Z x)).Symbol}
    (hm : ∀ k : ℝ, Continuous (fun x : X × Time T => (a x.1).m (k,x.2)))
    (k : ℝ) (f : C(Time T,E)) :
    Continuous (Y := C(Time T,E)) (fun x => ((a x).path k f : C(Time T,E))) := by
  let g : X → C(Time T,E) := fun x => (a x).integrand k f
  have hi : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((hm k).div (Complex.continuous_ofReal.comp (weight hbar hc k))
      (fun x => Complex.ofReal_ne_zero.mpr ((retime (Z x.1)).weight_pos _ _).ne')).smul
      (f.continuous.comp continuous_snd)
  let j : X → C(Time T,E) := fun x => (retime (Z x)).primitive (g x)
  have hp : Continuous j := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (((retime (Z x)).primitive_cont (E := E)).comp hi).continuousAt
  let w : X → C(Time T,E) := fun x => (a x).path k f
  change Continuous w
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (weight hbar hc k).smul ((hp.comp continuous_fst).eval continuous_snd)

variable [FirstCountableTopology X]

theorem apply_continuous (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    {a : ∀ x, (retime (Z x)).Symbol} {K : ℝ} {u : X → Space T E}
    (hm : ∀ k : ℝ, Continuous (fun x : X × Time T => (a x.1).m (k,x.2)))
    (hk : ∀ x, (a x).gain = K) (hu : Continuous u) :
    Continuous (Y := Space T E) (fun x => ((a x).apply (u x) : Space T E)) := by
  apply varying (Y := Space T E) (F := Space T E) (A := fun x => (a x).apply) (K := K) _ _ hu
  · intro f
    refine dominated (E := C(Time T,E)) (F := fun x => (a x).apply f)
      (g := fun x k => (a x).path k (f k)) (fun x => (a x).apply_ae f)
      (fun k => path hbar hc hm k (f k)) ((L1.integrable_coeFn f).norm.const_mul K) ?_
    intro x k
    rw [← hk x]
    exact (a x).path_bound _ _
  · intro x f g
    rw [← hk x]
    exact (a x).dist_apply _ _

theorem regular (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    {u : X → Space T E} (hu : Continuous u) :
    Continuous (Y := Space T E) (fun x => ((retime (Z x)).regular.apply (u x) : Space T E)) := by
  apply apply_continuous hbar hc (a := fun x => (retime (Z x)).regular) (K := T) _ _ hu
  · exact fun _ => continuous_const
  · intro x
    simp only [Symbol.gain,Scales.regular,add_zero,mul_one]
    rfl

theorem horizontal
    (hs : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (hl : ∀ x, (retime (Z x)).L = L)
    {u : X → Space T E} (hu : Continuous u) :
    Continuous (Y := Space T E) (fun x => ((retime (Z x)).horizontal.apply (u x) : Space T E)) := by
  apply apply_continuous hbar hc (a := fun x => (retime (Z x)).horizontal) (K := T*(L/c)) _ _ hu
  · intro k
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hs)).mul
      (continuous_const (y := (k:ℂ)))
  · intro x
    simp only [Symbol.gain,Scales.horizontal,zero_add,hc,hl]
    rfl

theorem coefficient {a : ∀ x, Coefficient (retime (Z x)) E} {K : ℝ}
    (hm : ∀ k : ℝ, Continuous (fun x : X × Time T => (a x.1).value (k,x.2)))
    (hk : ∀ x, (a x).size = K) (f : Space T E) :
    Continuous (Y := Space T E) (fun x => ((a x).op f : Space T E)) := by
  refine dominated (E := C(Time T,E)) (F := fun x => (a x).op f)
    (g := fun x k => (a x).path k (f k)) (fun x => (a x).act_ae f)
    ?_ ((L1.integrable_coeFn f).norm.const_mul K) ?_
  · intro k
    let w : X → C(Time T,E) := fun x => (a x).path k (f k)
    change Continuous w
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (hm k).clm_apply ((f k).continuous.comp continuous_snd)
  · intro x k
    rw [← hk x]
    exact (a x).path_bound _ _

section Forget

variable (p : Scales)

set_option maxHeartbeats 600000 in
def remove (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Coefficient p E where
  value := ⟨fun z => (p.weight z.1 z.2)⁻¹ • ContinuousLinearMap.id ℂ E,by
    have h : Continuous (fun z : ℝ × p.I => p.weight z.1 z.2) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    exact (h.inv₀ (fun z => (p.weight_pos _ _).ne')).smul continuous_const⟩
  size := 1
  nonneg := zero_le_one
  bound z := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    change ‖(p.weight z.1 z.2)⁻¹ • v‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos _ _).le)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀
      (p.weight_ge_one _ z.2.property)) (norm_nonneg _)

variable {p}

def forget (u : p.Space E) : p.Space E := (remove p E).op u

theorem forget_eq (u : p.Space E) :
    ∀ᵐ k : ℝ, ∀ t : p.I, forget u k t = Symbol.raw u k t := by
  filter_upwards [(remove p E).act_ae u] with k hk
  intro t
  exact congrArg (fun f : C(p.I,E) => f t) hk

theorem forget_dist (f g : p.Space E) : dist (forget f) (forget g) ≤ 1 * dist f g := by
  rw [dist_eq_norm,dist_eq_norm,forget,forget,← map_sub]
  exact (remove p E).act_bound _

theorem forget_continuous
    (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c)
    {u : X → Space T E} (hu : Continuous u) :
    Continuous (Y := Space T E) (fun x => forget (p := retime (Z x)) (u x)) := by
  apply varying (Y := Space T E) (F := Space T E)
    (A := fun x => forget (p := retime (Z x))) (K := 1) _ _ hu
  · apply coefficient (a := fun x => remove (retime (Z x)) E) (K := 1) _ (fun _ => rfl)
    intro k
    exact ((weight hbar hc k).inv₀ (fun x =>
      ((retime (Z x.1)).weight_pos _ _).ne')).smul continuous_const
  · intro x f g
    exact forget_dist (p := retime (Z x)) f g

end Forget


end Gsqg.SlowFixedContinuous
