module

public import Gsqg.LateOfRaw
public import Gsqg.SourceTailWindows
public import Gsqg.SourceCutoffPrice
public import Gsqg.SourceMeasurable

@[expose] public section

/-!
# Summing the sources in Lemma 5.8

The scalar term is kept separate until solving the linear equation.
Only the output frequency zero is discarded. All summands use
the same windows, stretch and analytic weight.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateSourceAggregate

open Weighted (Front both)
open GraphDuhamel (constant)
open GraphFront (phi)
open GraphBounds (weightedNorm)
open Mixed (mixed)
open StripLinearLow (Raw tiny)
open StripLinearSplit (SourceJets val)
open SourceCutoff (Mass massCost)
open LateSpace (Params J Space raw)
open LateContraction (Base Difference ball energy)

set_option maxHeartbeats 650000
set_option maxRecDepth 4500

abbrev Source (F : Front) := ℝ → ℝ → J F
abbrev Scalar := ℝ → ℝ → ℂ
abbrev Cost := ℝ → ℝ

variable {F : Front} {p : Params} {lam : ℝ → ℝ}
    {f g N M : Source F} {z y : Scalar} {v v₀ v₁ w u u₀ u₁ b : Cost}
    {R S D E A d : ℝ}

def Agrees (p : Params) (f g : Source F) : Prop :=
  ∀ᵐ k ∂mixed, k ≠ 0 → f k =ᵐ[volume.restrict (Icc p.a 0)] g k

def Bounds (p : Params) (lam : ℝ → ℝ) (N : Source F) (z : Scalar)
    (v v₀ v₁ w : Cost) : Prop :=
  ∀ᵐ k ∂mixed, k ≠ 0 →
    Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| (v k) (w k) lam p.ρ (N k) (z k) ∧
    SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ (N k) (z k)

structure Split (p : Params) (lam : ℝ → ℝ) (f N : Source F) (z : Scalar)
    (v v₀ v₁ w : Cost) : Prop where
  eq : ∀ᵐ k ∂mixed, k ≠ 0 → f k =ᵐ[volume.restrict (Icc p.a 0)]
    fun t => N k t + constant F (z k t)
  zero : v 0 = 0 ∧ v₀ 0 = 0 ∧ v₁ 0 = 0 ∧ w 0 = 0
  bounds : Bounds p lam N z v v₀ v₁ w

structure Estimates (p : Params) (lam : ℝ → ℝ) (A : ℝ) (f : Space F p → Source F) : Prop where
  zero : ∃ N z v v₀ v₁ w, Split p lam (f 0) N z v v₀ v₁ w ∧ Base p.Q p.L v v₀ v₁ w
  sub : ∀ u y, ‖u‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ N z v v₀ v₁ w,
    Split p lam (f u - f y) N z v v₀ v₁ w ∧
      Difference p.L A ‖u-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-y))) v v₀ v₁ w

theorem Agrees.refl (p : Params) (f : Source F) : Agrees p f f :=
  Eventually.of_forall fun _ _ => EventuallyEq.rfl

theorem Split.congr (h : Split p lam f N z v v₀ v₁ w) (he : Agrees p g f) :
    Split p lam g N z v v₀ v₁ w := by
  refine ⟨?_,h.zero,h.bounds⟩
  filter_upwards [he,h.eq] with k hk hk'
  exact fun hne => (hk hne).trans (hk' hne)

private theorem join {X : Type*} [NormedAddCommGroup X] {x y : X}
    {u v : ℂ} {c m a r s : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hx : c * (‖x‖ + m*‖u‖) ≤ a*r) (hy : c * (‖y‖ + m*‖v‖) ≤ a*s) :
    c * (‖x+y‖ + m*‖u+v‖) ≤ a*(r+s) := by
  refine (mul_le_mul_of_nonneg_left (add_le_add (norm_add_le _ _)
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) hm)) hc).trans ?_
  rw [mul_add m,add_add_add_comm, mul_add c, mul_add a]
  exact add_le_add hx hy

theorem Bounds.add (h : Bounds p lam N z v v₀ v₁ w) (h' : Bounds p lam M y u u₀ u₁ b)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) :
    Bounds p lam (N+M) (z+y) (v+u) (v₀+u₀) (v₁+u₁) (w+b) := by
  filter_upwards [h,h'] with k hk hk'
  intro hne
  obtain ⟨r,j⟩ := hk hne
  obtain ⟨s,i⟩ := hk' hne
  have hm : 0 ≤ min 1 |k| := le_min zero_le_one (abs_nonneg _)
  have hj : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k|
      (v₀ k+u₀ k) (v₁ k+u₁ k) p.n₇ p.ρ ((N+M) k) ((z+y) k) := by
    refine ⟨add_nonneg j.zero i.zero,add_nonneg j.first i.first,?_,?_⟩
    · intro t ht
      simp only [Pi.add_apply,val,map_add]
      exact join (Real.exp_pos _).le hm (j.bound₀ t ht) (i.bound₀ t ht)
    · intro t ht
      simp only [Pi.add_apply,val,map_add]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
      rw [mul_add,mul_add]
      exact add_le_add (j.bound₁ t ht) (i.bound₁ t ht)
  refine ⟨hj.toRaw (add_nonneg r.late s.late) (add_nonneg r.early s.early)
    (r.measurable.add s.measurable) (r.scalar.add s.scalar) ?_ ?_,hj⟩
  · intro t ht
    exact join (Real.exp_pos _).le (mul_nonneg (hl t ht) (abs_nonneg _))
      (r.first t ht) (s.first t ht)
  · intro t ht
    have hr := r.last t ht
    have hs := s.last t ht
    simp only [GraphEnergy.norm_embed,Pi.add_apply,map_add] at hr hs ⊢
    exact join (Real.exp_pos _).le hm hr hs

theorem Split.add (h : Split p lam f N z v v₀ v₁ w) (h' : Split p lam g M y u u₀ u₁ b)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) :
    Split p lam (f+g) (N+M) (z+y) (v+u) (v₀+u₀) (v₁+u₁) (w+b) := by
  refine ⟨?_,?_,h.bounds.add h'.bounds hl⟩
  · filter_upwards [h.eq,h'.eq] with k hk hk'
    intro he
    filter_upwards [hk he,hk' he] with t ht ht'
    simp only [Pi.add_apply,ht,ht',map_add]
    exact add_add_add_comm _ _ _ _
  · simp only [Pi.add_apply,h.zero.1,h.zero.2.1,h.zero.2.2.1,h.zero.2.2.2,
      h'.zero.1,h'.zero.2.1,h'.zero.2.2.1,h'.zero.2.2.2,add_zero,and_self]

theorem split_zero (F : Front) (p : Params) (lam : ℝ → ℝ) :
    Split p lam (0 : Source F) 0 0 0 0 0 0 := by
  refine ⟨Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => by simp,
    by simp,Eventually.of_forall fun k _ => ?_⟩
  have hj : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| 0 0 p.n₇ p.ρ
      (0 : ℝ → J F) 0 := by
    exact ⟨le_rfl,le_rfl,fun _ _ => by simp [val],fun _ _ => by simp [val]⟩
  refine ⟨hj.toRaw le_rfl le_rfl aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ => by simp) ?_,hj⟩
  intro t _
  simp [GraphEnergy.norm_embed]

theorem mass_add (h : Mass v R) (h' : Mass u S) : Mass (v+u) (R+S) := by
  have he : massCost (v+u) = massCost v + massCost u := by
    funext k
    simp only [massCost,Pi.add_apply,mul_add]
  refine ⟨fun k => add_nonneg (h.pos k) (h'.pos k),by simp [h.zero,h'.zero],?_,?_⟩
  · rw [he]
    exact h.summable.add h'.summable
  simp only [he,Pi.add_apply,integral_add h.summable h'.summable]
  exact add_le_add h.price h'.price

theorem mass_zero : Mass 0 0 := by
  have he : massCost 0 = 0 := by funext k; simp [massCost]
  exact ⟨fun _ => le_rfl,rfl,by rw [he]; simp,by simp [massCost]⟩

theorem raise (h : Mass v R) (hr : R ≤ S) : Mass v S :=
  ⟨h.pos,h.zero,h.summable,h.price.trans hr⟩

/-- One budget per late component and a separate early budget. -/
def Price (p : Params) (lam : ℝ → ℝ) (f : Source F) (R S : ℝ) : Prop :=
  ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧
    Mass v R ∧ Mass v₀ R ∧ Mass v₁ R ∧ Mass w S

theorem price (h : Bounds p lam N z v v₀ v₁ w)
    (hv : Mass v R) (h₀ : Mass v₀ R) (h₁ : Mass v₁ R) (hw : Mass w S) :
    Price p lam (fun k t => N k t + constant F (z k t)) R S :=
  ⟨N,z,v,v₀,v₁,w,⟨Eventually.of_forall fun _ _ => EventuallyEq.rfl,
    ⟨hv.zero,h₀.zero,h₁.zero,hw.zero⟩,h⟩,hv,h₀,h₁,hw⟩

theorem price_regular (h : Bounds p lam N 0 v v₀ v₁ w)
    (hv : Mass v R) (h₀ : Mass v₀ R) (h₁ : Mass v₁ R) (hw : Mass w S) :
    Price p lam N R S := by
  simpa only [Pi.zero_apply,map_zero,add_zero] using price h hv h₀ h₁ hw

theorem price_common (h : Bounds p lam N z v v v v) (hv : Mass v D)
    (hR : D ≤ R) (hS : D ≤ S) :
    Price p lam (fun k t => N k t + constant F (z k t)) R S :=
  price h (raise hv hR) (raise hv hR) (raise hv hR) (raise hv hS)

theorem Price.congr (h : Price p lam f R S) (he : Agrees p g f) : Price p lam g R S := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ := h
  exact ⟨N,z,v,v₀,v₁,w,hs.congr he,hv,h₀,h₁,hw⟩

theorem Price.add (h : Price p lam f R S) (k : Price p lam g D E)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) : Price p lam (f+g) (R+D) (S+E) := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ := h
  obtain ⟨M,y,u,u₀,u₁,b,ht,hu,hu₀,hu₁,hb⟩ := k
  exact ⟨_,_,_,_,_,_,hs.add ht hl,mass_add hv hu,mass_add h₀ hu₀,
    mass_add h₁ hu₁,mass_add hw hb⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Source F) (r e : ι → ℝ)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t)
    (h : ∀ i ∈ s, Price p lam (f i) (r i) (e i)) :
    Price p lam (∑ i ∈ s, f i) (∑ i ∈ s, r i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨_,_,_,_,_,_,split_zero F p lam,mass_zero,mass_zero,mass_zero,mass_zero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hl

theorem Price.raise (h : Price p lam f R S) (hR : R ≤ D) (hS : S ≤ E) :
    Price p lam f D E := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ := h
  exact ⟨_,_,_,_,_,_,hs,LateSourceAggregate.raise hv hR,LateSourceAggregate.raise h₀ hR,
    LateSourceAggregate.raise h₁ hR,LateSourceAggregate.raise hw hS⟩

theorem uniform_sum {m : ℕ} (f : Fin m → Source F)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) (h : ∀ i, Price p lam (f i) R S) :
    Price p lam (∑ i, f i) (m*R) (m*S) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum Finset.univ f (fun _ => R) (fun _ => S) hl (fun i _ => h i)

/-- The seven residuals are each allocated one thirty-second of the
late budget per component and one eighth of the early budget. -/
def baseJ (p : Params) := p.Q^(-(1/6):ℝ)/32
def early (p : Params) := Real.exp (-(p.L^(1/15:ℝ))) ^ (2/3:ℝ)
def baseI (p : Params) := early p / 8

def Residual (p : Params) (lam : ℝ → ℝ) (f : Source F) :=
  Price p lam f (baseJ p) (baseI p)

/-- The shift term in T₁ is charged separately from the small remainders. -/
def subJ (p : Params) (d : ℝ) := (p.L^70)⁻¹/8*d
def subI (p : Params) (d : ℝ) := tiny p.L/8*d

def Remainder (p : Params) (lam : ℝ → ℝ) (f : Source F) (d : ℝ) :=
  Price p lam f (subJ p d) (subI p d)

def Leading (p : Params) (lam : ℝ → ℝ) (f : Source F) (A d : ℝ) (x : Cost) :=
  ∃ N z v v₀ v₁ w g, Split p lam f N z v v₀ v₁ w ∧
    Mass g (subJ p d) ∧
    (∀ᵐ k ∂mixed, k ≠ 0 → v k ≤ A*(x (k-1)+x (k+1)) + g k) ∧
    Mass (v₀+v₁) (A*d) ∧ Mass w (subI p d)

/-- Both estimates in Lemma 5.8(i), retaining the original stronger
early exponent instead of the relaxed one in the contraction. -/
theorem base_strong (r : Fin 7 → Source F) (he : Agrees p f (∑ i, r i))
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) (h : ∀ i, Residual p lam (r i)) :
    ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧
      Mass (v+v₀+v₁) (p.Q^(-(1/6):ℝ)) ∧ Mass w (early p) := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,h₀,h₁,hw⟩ :=
    uniform_sum r hl (R := baseJ p) (S := baseI p) h
  refine ⟨_,_,_,_,_,_,hs.congr he,raise (mass_add (mass_add hv h₀) h₁) ?_,raise hw ?_⟩
  · unfold baseJ
    have hq := Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) (-(1/6):ℝ)
    norm_num
    linarith
  · have hpos : 0 < early p := by unfold early; positivity
    unfold baseI
    norm_num
    linarith

theorem base (r : Fin 7 → Source F) (he : Agrees p f (∑ i, r i))
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) (h : ∀ i, Residual p lam (r i)) :
    ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧ Base p.Q p.L v v₀ v₁ w := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,hw⟩ := base_strong r he hl h
  exact ⟨_,_,_,_,_,_,hs,LateContraction.Cap.of_mass hv,
    LateContraction.Cap.early (zero_le_one.trans p.hL) (LateContraction.Cap.of_mass hw)⟩

/-- Sum T₂ through T₆. The formulation also accepts the joint estimate for
T₄ and T₅. The shift by one is kept explicit until the contraction step. -/
theorem difference {m : ℕ} (hm : m ≤ 5) {x : Cost} (hx : ∀ k, 0 ≤ x k)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (t : Fin m → Source F)
    (he : Agrees p f (g + ∑ i, t i)) (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (h : Leading p lam g A d x) (ht : ∀ i, Remainder p lam (t i) d) :
    ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧
      Difference p.L (A+2) d x v v₀ v₁ w := by
  obtain ⟨N,z,v,v₀,v₁,w,G,hs,hg,hpair,hj,hw⟩ := h
  obtain ⟨M,y,u,u₀,u₁,b,hr,hu,hu₀,hu₁,hb⟩ :=
    uniform_sum t hl (R := subJ p d) (S := subI p d) ht
  have hL := zero_lt_one.trans_le p.hL
  have hJ : 0 ≤ subJ p d := by unfold subJ; positivity
  have hI : 0 ≤ subI p d := by unfold subI tiny; positivity
  have hu' := raise hu (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 5 by exact_mod_cast hm) hJ)
  have hb' := raise hb (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 5 by exact_mod_cast hm) hI)
  have hgg : Mass (G+u) ((p.L^70)⁻¹*d) := by
    apply raise (mass_add hg hu')
    unfold subJ
    linarith only [show 0 ≤ (p.L^70)⁻¹*d by positivity]
  have hww : Mass (w+b) (tiny p.L*d) := by
    apply raise (mass_add hw hb')
    unfold subI
    linarith only [show 0 ≤ tiny p.L*d by unfold tiny; positivity]
  have hs' : (m:ℝ)*subJ p d ≤ d := by
    refine (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 5 by exact_mod_cast hm) hJ).trans ?_
    have h₁ := mul_le_of_le_one_left hd (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL (n := 70)))
    unfold subJ
    linarith only [h₁,hd]
  have hjj : Mass ((v₀+u₀)+(v₁+u₁)) ((A+2)*d) := by
    rw [add_add_add_comm]
    apply raise (mass_add hj (mass_add hu₀ hu₁))
    linarith only [hs']
  refine ⟨_,_,_,_,_,_,(hs.add hr hl).congr he,
    LateContraction.Difference.of_mass hgg ?_ hjj hww⟩
  filter_upwards [hpair] with k hk
  simp only [Pi.add_apply]
  have hx' := add_nonneg (hx (k-1)) (hx (k+1))
  by_cases hne : k = 0
  · subst k
    rw [hs.zero.1,hg.zero]
    linarith only [mul_nonneg (show 0 ≤ A+2 by linarith) hx']
  linarith only [hk hne,hx']

/-- A decomposition of the physical source at the origin and between
arbitrary points of the ball. The number of difference terms permits a
single estimate of the two shear terms. -/
theorem aggregate {f : Space F p → Source F} (hA : 0 ≤ A)
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (h₀ : ∃ r : Fin 7 → Source F, Agrees p (f 0) (∑ i, r i) ∧ ∀ i, Residual p lam (r i))
    (hD : ∀ u y, ‖u‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
      ∃ (g : Source F) (m : ℕ) (t : Fin m → Source F), m ≤ 5 ∧
      Agrees p (f u-f y) (g + ∑ i, t i) ∧
      Leading p lam g A ‖u-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-y))) ∧
      ∀ i, Remainder p lam (t i) ‖u-y‖) :
    Estimates p lam (A+2) f := by
  constructor
  · obtain ⟨r,he,h⟩ := h₀
    exact base r he hl h
  intro u y hu hy
  obtain ⟨g,m,t,hm,he,hg,ht⟩ := hD u y hu hy
  exact difference hm (LateContraction.energy_nonneg (u-y)) hA (norm_nonneg _) t he hl hg ht

end Gsqg.LateSourceAggregate
