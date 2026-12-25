module

public import Gsqg.EarlyCommutator
public import Gsqg.EarlyCommutation

@[expose] public section

/-!
# The product and commutator sums in (st:comm)

For a source we differentiate the complete product sum. For a velocity
commutator the undifferentiated-velocity term is absent. It is essential
to keep that exclusion inside the sum before differentiating: at the last
step the gradient in that omitted term would need an unavailable order.
-/

noncomputable section
open Set Finset Module
namespace Gsqg.EarlyLeibniz
open EarlyKernel EarlyHigher EarlyTensor EarlyBounds EarlyCommutator
open EarlyCommutation (direction)
variable {S K : ℝ} {m n i j : ℕ}

abbrev e (q : Fin 2) := Basis.finTwoProd ℝ q
def ix (q : Fin 2) : ℕ := if q = 0 then 1 else 0
def iy (q : Fin 2) : ℕ := if q = 0 then 0 else 1

theorem step_size (q : Fin 2) : ix q + iy q = 1 := by
  fin_cases q <;> simp [ix,iy]

section Calculus
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : Fin 2} {f f' g g' : Domain S → E} {v v' : Domain S → F}

/-- Joint control of a spatial C¹ function and identification of
a particular coordinate derivative. -/
structure Step (q : Fin 2) (f f' : Domain S → E) : Prop where
  reg : Controlled Large 1 1 f
  eqn : ∀ p, Dx f p (e q) = f' p

theorem Step.congr (hf : Step q f f') (hg : ∀ p, f' p = g p) : Step q f g :=
  ⟨hf.reg,fun p => (hf.eqn p).trans (hg p)⟩

theorem Step.parameter {A : Time S → E} (hA : Continuous A) :
    Step q (fun p : Domain S => A p.1) (fun _ => 0) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨Controlled.parameter hA ⟨|B|,abs_nonneg _,
    fun t => (hB t (mem_univ _)).trans (le_abs_self _)⟩ 1,?_⟩
  intro p
  simp [Dx]

theorem Step.const (q : Fin 2) (a : E) :
    Step q (fun _ : Domain S => a) (fun _ => 0) :=
  Step.parameter (A := fun _ => a) continuous_const

theorem Step.add (hf : Step q f f') (hg : Step q g g') :
    Step q (fun p => f p + g p) (fun p => f' p + g' p) := by
  refine ⟨hf.reg.add hg.reg,fun p => ?_⟩
  rw [← hf.eqn,← hg.eqn]
  exact DFunLike.congr_fun ((hf.reg.reg.has p.1 p.2).add (hg.reg.reg.has p.1 p.2)).fderiv _

theorem Step.sub (hf : Step q f f') (hg : Step q g g') :
    Step q (fun p => f p - g p) (fun p => f' p - g' p) := by
  refine ⟨hf.reg.sub hg.reg,fun p => ?_⟩
  rw [← hf.eqn,← hg.eqn]
  exact DFunLike.congr_fun ((hf.reg.reg.has p.1 p.2).sub (hg.reg.reg.has p.1 p.2)).fderiv _

theorem Step.pair (hf : Step q f f') (hv : Step q v v') :
    Step q (fun p => (f p,v p)) (fun p => (f' p,v' p)) := by
  refine ⟨hf.reg.pair hv.reg,fun p => ?_⟩
  rw [← hf.eqn,← hv.eqn]
  exact DFunLike.congr_fun ((hf.reg.reg.has p.1 p.2).prodMk (hv.reg.reg.has p.1 p.2)).fderiv _

theorem Step.bilinear (hf : Step q f f') (hv : Step q v v') (L : E →L[ℝ] F →L[ℝ] G) :
    Step q (fun p => L (f p) (v p))
      (fun p => L (f p) (v' p) + L (f' p) (v p)) := by
  refine ⟨hf.reg.bilinear hv.reg L,fun p => ?_⟩
  rw [← hf.eqn,← hv.eqn]
  exact DFunLike.congr_fun (L.hasFDerivAt_of_bilinear
    (hf.reg.reg.has p.1 p.2) (hv.reg.reg.has p.1 p.2)).fderiv _

theorem Step.sum {ι : Type} (s : Finset ι) {a b : ι → Domain S → E}
    (h : ∀ i ∈ s, Step q (a i) (b i)) :
    Step q (fun p => ∑ i ∈ s, a i p) (fun p => ∑ i ∈ s, b i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Step.const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Step.scale {u d : Domain S → ℝ} {A : Time S → ℝ}
    (h : Step q u d) (hA : Continuous A) :
    Step q (fun p => A p.1 * u p) (fun p => A p.1 * d p) := by
  exact ((Step.parameter hA).bilinear h (ContinuousLinearMap.mul ℝ ℝ)).congr
    (fun p => by simp)

end Calculus

variable {u : Domain S → ℝ} {V : Domain S → Point}

def part (u : Domain S → ℝ) (i j : ℕ) (p : Domain S) := values u p.1 p.2 i j
def grad (u : Domain S → ℝ) (i j : ℕ) (p : Domain S) := gradients u p.1 p.2 i j
def vec (V : Domain S → Point) (i j : ℕ) (p : Domain S) := vvalues V p.1 p.2 i j

theorem part_step (hu : BddJet m K u) (h : i+j < m) (q : Fin 2) :
    Step q (part u i j) (part u (i+ix q) (j+iy q)) := by
  refine ⟨of_bounded (EarlyRestart.mixed_bdd (i := i) (j := j) hu (by omega)),?_⟩
  intro p
  change Partials.coord q (Partials.mixed i j (fun y => u (p.1,y))) p.2 = _
  fin_cases q
  · exact congrFun (Partials.coord_first_mixed i j (fun y => u (p.1,y))) p.2
  · exact congrFun (second_mixed hu p.1 h) p.2

theorem grad_step (hu : BddJet m K u) (h : i+j+1 < m) (q : Fin 2) :
    Step q (grad u i j) (grad u (i+ix q) (j+iy q)) := by
  have h₂ : BddJet 2 K (part u i j) := EarlyRestart.mixed_bdd hu (by omega)
  have h₀ : (fun p => Dx (part u i j) p (e q)) = part u (i+ix q) (j+iy q) :=
    funext (part_step hu (by omega) q).eqn
  change Step q (Dx (part u i j)) (Dx (part u (i+ix q) (j+iy q)))
  rw [← h₀]
  refine ⟨of_bounded h₂.deriv,fun p => ?_⟩
  have hc : ContDiff ℝ 2 (fun x => part u i j (p.1,x)) := by simpa using h₂.slice p.1
  have hd := h₂.deriv.has p.1 p.2
  have hh := (ContinuousLinearMap.apply ℝ ℝ (e q)).hasFDerivAt.comp p.2 hd
  apply ContinuousLinearMap.ext
  intro z
  change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (e q)) ∘
    (fun y => Dx (part u i j) (p.1,y))) p.2 z
  rw [hh.fderiv]
  exact hc.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

theorem vec_step (hV : BddJet m K V) (h : i+j < m) (q : Fin 2) :
    Step q (vec V i j) (vec V (i+ix q) (j+iy q)) := by
  have h₁ := (of_bounded (r := 1) hV).linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₂ := (of_bounded (r := 1) hV).linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨_,_,hu⟩ := h₁.bounded
  obtain ⟨_,_,hv⟩ := h₂.bounded
  exact (part_step hu h q).pair (part_step hv h q)

/-- Binomial convolution with a distinguished successor coordinate. -/
theorem choose_next (n : ℕ) (H : ℕ → ℝ) :
    (∑ a ∈ range (n+2), (Nat.choose (n+1) a : ℝ) * H a) =
      (∑ a ∈ range (n+1), (Nat.choose n a : ℝ) * H a) +
      ∑ a ∈ range (n+1), (Nat.choose n a : ℝ) * H (a+1) := by
  have hz : (∑ a ∈ range (n+1), (Nat.choose n (a+1) : ℝ) * H (a+1)) =
      ∑ a ∈ range n, (Nat.choose n (a+1) : ℝ) * H (a+1) := by
    rw [sum_range_succ]
    simp
  rw [sum_range_succ',sum_range_succ' (fun a => (Nat.choose n a : ℝ) * H a)]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul]
  rw [sum_add_distrib,hz]
  simp only [Nat.choose_zero_right]
  ring

def mask (b : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  ∑ a ∈ range (i+1), ∑ c ∈ range (j+1),
    if b = true ∧ a+c=0 then 0 else
      (Nat.choose i a : ℝ) * Nat.choose j c * f a c (i-a) (j-c)

private theorem masked_next (b : Bool) (i c : ℕ) (B : ℝ) (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ range (i+2), if b = true ∧ a+c=0 then (0:ℝ) else
      (Nat.choose (i+1) a : ℝ) * B * F a (i+1-a)) =
      (∑ a ∈ range (i+1), if b = true ∧ a+c=0 then (0:ℝ) else
        (Nat.choose i a : ℝ) * B * F a (i-a+1)) +
      ∑ a ∈ range (i+1), (Nat.choose i a : ℝ) * B * F (a+1) (i-a) := by
  let H := fun a => if b = true ∧ a+c=0 then (0:ℝ) else B * F a (i+1-a)
  have he := choose_next i H
  simp only [H,mul_ite,mul_zero,← mul_assoc] at he
  rw [he]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro a ha
    rw [show i+1-a = i-a+1 by have := mem_range.mp ha; omega]
  · apply sum_congr rfl
    intro a _
    simp

theorem mask_x (b : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    mask b (i+1) j f =
      mask b i j (fun a c x y => f a c (x+1) y) +
      mask false i j (fun a c x y => f (a+1) c x y) := by
  unfold mask
  rw [sum_comm,sum_comm (f := fun a c => if b = true ∧ a+c=0 then (0:ℝ)
      else (Nat.choose i a : ℝ) * Nat.choose j c * f a c (i-a+1) (j-c))]
  simp only [Bool.false_eq_true,false_and,ite_false]
  rw [sum_comm (f := fun a c => (Nat.choose i a : ℝ) * Nat.choose j c * f (a+1) c (i-a) (j-c)),
    ← sum_add_distrib]
  exact sum_congr rfl (fun c _ => masked_next b i c _ (fun a x => f a c x (j-c)))

theorem mask_y (b : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    mask b i (j+1) f =
      mask b i j (fun a c x y => f a c x (y+1)) +
      mask false i j (fun a c x y => f a (c+1) x y) := by
  unfold mask
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have h := masked_next b j a (Nat.choose i a) (fun c y => f a c (i-a) y)
  simp only [Bool.false_eq_true,false_and,ite_false]
  simpa only [Nat.add_comm _ a,mul_comm _ (Nat.choose i a : ℝ)] using h

theorem mask_next (b : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) (q : Fin 2) :
    mask b (i+ix q) (j+iy q) f =
      mask b i j (fun a c x y => f a c (x+ix q) (y+iy q)) +
      mask false i j (fun a c x y => f (a+ix q) (c+iy q) x y) := by
  fin_cases q
  · exact mask_x b i j f
  · exact mask_y b i j f

theorem mask_split (b : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    mask false i j f = mask b i j f + (if b then f 0 0 i j else 0) := by
  cases b with
  | false => simp
  | true =>
    simp only [mask,sum_range_succ']
    simp
    ring

def terms (skip : Bool) (u : Domain S → ℝ) (V : Domain S → Point)
    (i j : ℕ) (p : Domain S) : ℝ :=
  sumTerms skip i j (vvalues V p.1 p.2) (gradients u p.1 p.2)

public def product (u : Domain S → ℝ) (V : Domain S → Point)
    (p : Domain S) (a c i j : ℕ) :=
  grad u i j p (vec V a c p)

theorem terms_mask (skip : Bool) (u : Domain S → ℝ) (V : Domain S → Point)
    (i j : ℕ) (p : Domain S) :
    terms skip u V i j p = mask skip i j (product u V p) := rfl

theorem vec_first (q : Fin 2) (V : Domain S → Point) (p : Domain S) (hv : BddJet m K V)
    (hm : 0 < m) :
    vec V (ix q) (iy q) p = Dx V p (e q) := by
  have h := (vec_step (i := 0) (j := 0) hv hm q).eqn p
  rw [Nat.zero_add,Nat.zero_add] at h
  exact h.symm

/-- Differentiate either commutator or source, keeping only derivatives
within the available budget. The correction for a commutator is exactly
the term one obtains by placing one derivative on the velocity. -/
theorem terms_step {skip : Bool} {L : ℝ} (hu : BddJet n K u) (hv : BddJet m L V)
    (hm : i+j < m) (hn : i+j < n) (hmore : skip = false → i+j+1 < n)
    (q : Fin 2) :
    Step q (terms skip u V i j)
      (fun p => terms skip u V (i+ix q) (j+iy q) p -
        if skip then grad u i j p (Dx V p (e q)) else 0) := by
  let M := fun p => mask skip i j
    (fun a c x y => product u V p a c (x+ix q) (y+iy q))
  let N := fun p => mask skip i j
    (fun a c x y => product u V p (a+ix q) (c+iy q) x y)
  have hstep : Step q (terms skip u V i j) (fun p => M p + N p) := by
    change Step q (fun p => mask skip i j (product u V p)) _
    simp only [M,N,mask,← sum_add_distrib]
    apply Step.sum
    intro a ha
    apply Step.sum
    intro c hc
    have h₁ := mem_range.mp ha
    have h₂ := mem_range.mp hc
    by_cases hz : skip = true ∧ a+c=0
    · simp only [ite_eq_left hz,add_zero]
      exact Step.const q (0:ℝ)
    · simp only [hz,ite_false,← mul_add]
      have h₃ : (i-a)+(j-c)+1 < n := by
        by_cases hskip : skip = true
        · have hne : a+c ≠ 0 := fun he => hz ⟨hskip,he⟩
          omega
        · have := hmore (Bool.eq_false_iff.mpr hskip)
          omega
      have v := vec_step hv (i := a) (j := c) (by omega) q
      have w := grad_step hu h₃ q
      let A : Point →L[ℝ] Matrix →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
      exact (v.bilinear w A).scale (A := fun _ => (Nat.choose i a : ℝ) * Nat.choose j c)
        continuous_const
  refine hstep.congr (fun p => ?_)
  rw [terms_mask,mask_next,mask_split skip]
  simp only [Nat.zero_add,product,vec_first q V p hv (by omega)]
  unfold M N product
  abel

end Gsqg.EarlyLeibniz
