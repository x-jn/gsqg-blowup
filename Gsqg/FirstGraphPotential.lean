module

public import Gsqg.FirstGraphEquation
public import Gsqg.FirstPhysical
public import Gsqg.FirstWaveGrid
public import Gsqg.SlowPotential

@[expose] public section

/-!
# Finite graph potential on the first lattice (st:levper)

The finite symbol has no singularity on this grid. Only its comparison
with the uncut operator is projected to nonzero output. A scalar term
independent of x accounts for the omitted mode in the primitive.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstGraphPotential
open Weighted (Front both)
open FirstRemainder (Scale J)
open FirstMass (Family)
open FirstLinear (freq)
open FirstGraphEquation (graph du Z potential eval_smul)
open StripWave (linearSymbol evalJet evalJet_apply)
open VerticalJet (Jet coord coordCLM domain coord_zero_prod rep_mul)
open GraphFront (signed both_small both_compact kernel_apply base_eq profile_eq)
open SlowProjection (front)
open Multilinear (phase norm_phase)
open Mixed (first firstGrid)
open StarProduct (synth)
open GevreyBump (ρ)
open LevelGraph (graphOp)
open LevelVelocity (Gd)
open KernelAssembly (physical finitePrimitive finiteSymbol)
open KernelInfinity (coeff)
open KernelExpansion (slab)
open AnalyticGraph (IsGraph mass)
open FirstNonlinearCut (eighth regular rank)

variable {F : Front} {α d P : ℝ} {s : Scale} {t : ℝ}
  {u G : Family F} {X H : ℝ → J F} {ha : 0 < α} {h1 : α < 1}

abbrev grid (s : Scale) := first s.m s.grid

def raw (F : Front) (X : ℝ → J F) (k : ℝ) := front F 1 (X k)

theorem integral_sum {f : ℝ → ℂ} (hf : Integrable f (grid s)) :
    Summable (fun j => f (freq s.m j)) ∧
      (∫ k, f k ∂grid s) = ∑' j, f (freq s.m j) :=
  ⟨((Mixed.integrable_atoms_iff (firstGrid s.m s.grid)).mp hf).of_norm,
    Mixed.integral_atoms (g := firstGrid s.m s.grid) hf⟩

theorem synth_sum (hX : Integrable X (grid s)) (x : ℝ) :
    synth (grid s) X x = ∑' j, phase (freq s.m j*x) • X (freq s.m j) := by
  have hi := Push.integrable_phase (S := fun k => k) hX measurable_id x
  refine (Mixed.integral_atoms (g := firstGrid s.m s.grid) hi).trans ?_
  apply tsum_congr
  intro j
  unfold phase
  rw [mul_comm Complex.I]
  rfl

theorem graph_synth (hX : Integrable X (grid s)) (hu : ∀ j, X (freq s.m j) = u j t)
    (x : ℝ) : synth (grid s) X x = graph s 0 u t x := by
  simp only [synth_sum hX,hu,graph,pow_zero,mul_one]

theorem raw_synth (hX : Integrable X (grid s)) (hu : ∀ j, X (freq s.m j) = u j t)
    (x y : ℝ) :
    GraphIncrement.profile (synth (grid s) (raw F X) x) y = evalJet F 1 y (graph s 0 u t x) := by
  have he : synth (grid s) (raw F X) x = front F 1 (synth (grid s) X x) :=
    StarProduct.synth_map (front F 1).toContinuousLinearEquiv.toContinuousLinearMap hX x
  rw [he, graph_synth hX hu, evalJet_apply]
  exact congrFun (SlowProjection.reindex_rep (SlowProjection.both_eq F) (graph s 0 u t x) 0) y

theorem full_eval (ha : 0 < α) (h1 : α < 1) (k : ℝ) (v : J F) (y : both F) :
    evalJet F 1 y (SourceCutoff.full ha h1 F k v) = linearSymbol F α |k| 0 v y := by
  rw [evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property]
  simp only [SourceCutoff.full,SlowSymbol.convolution,
    map_sub,sub_apply,GraphExistence.coord_convolveJetCLM,coord_zero_prod,
    rep_mul,profile_eq,Pi.mul_apply,mul_apply,base_eq,
    linearSymbol,zero_mul,add_zero]
  apply congrArg₂ (· - ·)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (both_compact F).measurableSet] with w hw
    rw [GraphExistence.extend_diff (both_small F) _ y.property hw,
      kernel_apply ha h1 (abs_nonneg _)]
    rfl
  · rw [GraphEnergy.toFun,Compactness.rep_of_mem _ y.property]

theorem finite_eval (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (k : ℝ) (v : J F) (y : both F) :
    evalJet F 1 y (SlowSymbol.symbol ha h1 hd F 1 k v) =
      finiteSymbol ρ d α (coeff α) (signed F) (domain F.ε) k y
        (GraphIncrement.profile (front F 1 v)) := by
  rw [evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property]
  exact SlowProjection.symbol_formula F 1 he ha h1 hd k v y

theorem mass_eq (s : Scale) (X : ℝ → J F) :
    mass (grid s) 1 0 s.l (raw F X) = mass (grid s) 1 0 s.l X := by
  unfold mass
  refine lintegral_congr (fun k => ?_)
  rw [← ofReal_norm,raw,LinearIsometryEquiv.norm_map,ofReal_norm]

theorem graph_raw (hs : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32)) :
    IsGraph (grid s) 1 0 s.l (raw F X) :=
  ⟨FirstWaveGrid.measurable s.grid _,(mass_eq s X).trans_lt (hs.trans_lt ENNReal.ofReal_lt_top)⟩

theorem zero_real (hX : Integrable X (grid s)) (hu : ∀ j, X (freq s.m j) = u j t)
    (hr : ∀ x (y : both F), (coordCLM (both F) 1 0 y (graph s 0 u t x)).im = 0) :
    GraphIncrement.RealGraph (grid s) (raw F X) := by
  intro x y hy
  have hy' : y ∈ both F := (SlowProjection.both_eq F).ge hy
  rw [raw_synth hX hu,evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ hy']
  exact hr x ⟨y,hy'⟩

theorem perturbed (hX : Integrable X (grid s)) (hu : ∀ j, X (freq s.m j) = u j t)
    (x y : ℝ) (hi : Integrable (physical (grid s) (finitePrimitive ρ d α (coeff α))
        (signed F) s.l x y (raw F X)) (slab (domain F.ε))) :
    (∫ z, physical (grid s) (finitePrimitive ρ d α (coeff α)) (signed F) s.l x y
      (raw F X) z ∂slab (domain F.ε)) =
      (graphOp (Gd ρ α d) (Weighted.p F) (fun _ => s.l) (Z s u) t x y : ℂ) := by
  have hp : physical (grid s) (finitePrimitive ρ d α (coeff α)) (signed F) s.l x y (raw F X) =
      SlowPotential.data F ρ α d (fun _ => s.l) (Z s u) t x y := by
    funext z
    simp only [physical,GraphIncrement.delta,SlowPotential.data,Complex.sub_re,raw_synth hX hu,
      Z,← add_sub_assoc]
  rw [hp] at hi ⊢
  exact SlowPotential.integrate hi


/-- A correction is represented by the full nonlinear Taylor series,
including its constant horizontal mode. -/
structure Output (s : Scale) (α d : ℝ) (X W : ℝ → J F) : Prop where
  integrable : Integrable W (grid s)
  modes : ∃ Q : ℕ → ℝ → Jet (domain F.ε) 1,
    KernelSeries.Series (grid s) 0 s.l α (coeff α) (fun r => ρ (r/d))
      (signed F) (raw F X) Q ∧ ∀ k, raw F W k = ∑' j, Q j k

variable {W : ℝ → J F}

theorem output (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hs : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32)) :
    ∃ W, Output s α d X W := by
  have hC := (HeatKernel.coefficient_pos ha h1).le
  have hρ := TruncatedDrift.gevrey_window
  have hcut := KernelExpansion.finite_controlled ha h1 hC hρ.measurable hρ.bound hρ.support hd
  have hK := KernelSeries.of_signed (KernelProfile.Signed.front F he)
    ha h1 hC s.weight.le hcut.measurable hcut.bounded
  have hm : GraphFrequency.StripMeasure (grid s) := Or.inr ⟨s.m,s.grid,rfl⟩
  obtain ⟨Q,hQ⟩ := KernelSeries.nl_N0_absolute hK hm le_rfl (graph_raw hs)
    ((mass_eq s X).trans_le hs)
  let W := fun k => (front F 1).symm (∑' j, Q j k)
  have hw : Integrable W (grid s) :=
    (front F 1).symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      ((hQ.graph le_rfl).integrable le_rfl)
  exact ⟨W,hw,Q,hQ,fun _ => (front F 1).apply_symm_apply _⟩

theorem eval_coord (y : both F) (v : J F) :
    evalJet F 1 y v = coordCLM (both F) 1 0 y v := by
  rw [evalJet_apply,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property]
  rfl

theorem sum_eval (hX : Integrable X (grid s)) (x : ℝ) (y : both F) :
    HasSum (fun j => phase (freq s.m j*x) * evalJet F 1 y (X (freq s.m j)))
      (evalJet F 1 y (synth (grid s) X x)) := by
  have hs : Summable (fun j => phase (freq s.m j*x) • X (freq s.m j)) := by
    apply Summable.of_norm
    simp only [norm_smul,norm_phase,one_mul]
    exact (Mixed.integrable_atoms_iff (firstGrid s.m s.grid)).mp hX
  rw [synth_sum hX]
  simpa only [Function.comp_def,eval_smul y.property] using
    hs.hasSum.map (evalJet F 1 y) (evalJet F 1 y).continuous

theorem output_eval (hw : Output s α d X W) (x : ℝ) (y : both F)
    (Q : ℕ → ℝ → Jet (domain F.ε) 1)
    (hq : KernelSeries.Series (grid s) 0 s.l α (coeff α) (fun r => ρ (r/d))
      (signed F) (raw F X) Q) :
    coord (domain F.ε) 1 0 (synth (grid s) (fun k => ∑' j, Q j k) x)
        ⟨y,(SlowProjection.both_eq F).le y.property⟩ =
      evalJet F 1 y (synth (grid s) W x) := by
  obtain ⟨Q',hq',heq⟩ := hw.modes
  have he := (hq.mode_sum le_rfl x ⟨y,(SlowProjection.both_eq F).le y.property⟩).unique
    (hq'.mode_sum le_rfl x ⟨y,(SlowProjection.both_eq F).le y.property⟩)
  have hsyn : synth (grid s) (raw F W) x = front F 1 (synth (grid s) W x) :=
    StarProduct.synth_map (front F 1).toContinuousLinearEquiv.toContinuousLinearMap hw.integrable x
  rw [he,← funext heq,hsyn,eval_coord]
  exact SlowProjection.front_eq F _ _ y.property


def finite (s : Scale) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (X : ℝ → J F) (k : ℝ) :=
  SlowSymbol.symbol ha h1 hd F 1 (s.l*k) (X k)

theorem graph_sum (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hs : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32))
    (hu : ∀ j, X (freq s.m j) = u j t)
    (hr : ∀ x (y : both F), (coordCLM (both F) 1 0 y (graph s 0 u t x)).im = 0)
    (hw : Output s α d X W) (x : ℝ) (y : both F) :
    HasSum (fun j => phase (freq s.m j*x) *
      evalJet F 1 y (finite s ha h1 hd X (freq s.m j) + W (freq s.m j)))
      ((graphOp (Gd ρ α d) (Weighted.p F) (fun _ => s.l) (Z s u) t x y : ℂ) -
        graphOp (Gd ρ α d) (Weighted.p F) (fun _ => s.l) 0 t 0 y) := by
  have hX : Integrable X (grid s) :=
    (show IsGraph (grid s) 1 0 s.l X from
      ⟨FirstWaveGrid.measurable s.grid _,hs.trans_lt ENNReal.ofReal_lt_top⟩).integrable le_rfl
  have hC := (HeatKernel.coefficient_pos ha h1).le
  have hρ := TruncatedDrift.gevrey_window
  have hm : GraphFrequency.StripMeasure (grid s) := Or.inr ⟨s.m,s.grid,rfl⟩
  obtain ⟨Q,hQ,_,h⟩ := KernelAssembly.proposition_finite (KernelProfile.Signed.front F he)
    ha h1 hC hρ.plateau hρ.measurable hρ.bound hρ.support hd hm (graph_raw hs) s.weight
    ((mass_eq s X).trans_le hs) (zero_real hX hu hr)
  have hy := (SlowProjection.both_eq F).le y.property
  obtain ⟨_,hi,ha',eq⟩ := h x ⟨y,hy⟩
  have hi' := integral_sum ha'
  have hv := hi'.1.hasSum
  rw [← hi'.2] at hv
  change HasSum (fun j => phase (freq s.m j*x) * finiteSymbol ρ d α (coeff α)
    (signed F) (domain F.ε) (s.l * freq s.m j) y
    (GraphIncrement.profile (front F 1 (X (freq s.m j))))) _ at hv
  simp_rw [← finite_eval he ha h1 hd _ _ y] at hv
  dsimp only at eq
  erw [perturbed hX hu x y hi,SlowPotential.zero he ha h1 hρ hd hy (fun _ => s.l) t 0,
    output_eval hw x y Q hQ] at eq
  rw [eq,add_assoc,add_sub_cancel_left]
  simpa only [finite,map_add,mul_add] using hv.add (sum_eval hw.integrable x y)


/-- A scalar Fourier series is determined by its nonzero coefficients
up to an additive constant. Only the output mode j = 0 is omitted. -/
theorem restore {a b : ℤ → ℂ} {z : ℂ} (s : Scale) (x : ℝ)
    (hs : HasSum (fun j => phase (freq s.m j*x) * a j) z)
    (he : ∀ j, j ≠ 0 → b j = a j) :
    (∑' j, phase (freq s.m j*x) * b j) = z + (b 0 - a 0) := by
  have hc : HasSum (fun j : ℤ => if j = 0 then b 0 - a 0 else 0) (b 0 - a 0) :=
    hasSum_ite_eq _ _
  rw [← (hs.add hc).tsum_eq]
  apply tsum_congr
  intro j
  by_cases h : j = 0
  · subst j
    simp [freq,phase]
  · rw [he j h,ite_eq_right h,add_zero]

theorem restore_mode (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hu : ∀ j, X (freq s.m j) = u j t)
    (hg : ∀ j, j ≠ 0 → G j t =
      SourceCutoff.discrepancy ha h1 hd F (s.l * freq s.m j) (X (freq s.m j)) +
        W (freq s.m j) + H (freq s.m j)) (y : both F) (j : ℤ) (hj : j ≠ 0) :
    FirstGraphEquation.symbol s α u G t y j =
      evalJet F 1 y (finite s ha h1 hd X (freq s.m j) + W (freq s.m j)) +
      evalJet F 1 y (H (freq s.m j)) := by
  rw [FirstGraphEquation.symbol,← hu j,hg j hj,SourceCutoff.discrepancy,sub_apply,finite,← full_eval ha h1]
  simp only [map_add,map_sub]
  abel

/-- The physical correction includes the periodic image and the external
stream evaluated on the displaced graph. Its input is not projected. -/
def Correction (s : Scale) (u : Family F) (t : ℝ) (H : ℝ → J F) (Ψ : Point → ℝ) : Prop :=
  ∀ y : both F, ∃ c : ℝ, ∀ x : ℝ,
    Ψ (x/s.l, y + Z s u ((t,x),y)) = (coordCLM (both F) 1 0 y (synth (grid s) H x)).re + c

theorem identify (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hs : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32))
    (hu : ∀ j, X (freq s.m j) = u j t)
    (hr : ∀ x (y : both F), (coordCLM (both F) 1 0 y (graph s 0 u t x)).im = 0)
    (hw : Output s α d X W) (hh : Integrable H (grid s))
    (hg : ∀ j, j ≠ 0 → G j t =
      SourceCutoff.discrepancy ha h1 hd F (s.l * freq s.m j) (X (freq s.m j)) +
        W (freq s.m j) + H (freq s.m j))
    {Ψ : Point → ℝ} (hp : Correction s u t H Ψ) (y : both F) :
    ∃ c : ℝ, ∀ x,
      LevelGraph.bracket (Gd ρ α d) (Weighted.p F) (fun _ => s.l) (Z s u) 1 0 Ψ t y x =
        (potential s α u G t y x).re + c := by
  let a := fun j => evalJet F 1 y (finite s ha h1 hd X (freq s.m j) + W (freq s.m j)) +
    evalJet F 1 y (H (freq s.m j))
  obtain ⟨c,hc⟩ := hp y
  refine ⟨graphOp (Gd ρ α d) (Weighted.p F) (fun _ => s.l) 0 t 0 y + c -
    (FirstGraphEquation.symbol s α u G t y 0 - a 0).re,fun x => ?_⟩
  have hsum := (graph_sum he ha h1 hd hs hu hr hw x y).add (sum_eval hh x y)
  simp_rw [← mul_add] at hsum
  have h := restore (a := a) s x hsum (restore_mode ha h1 hd hu hg y)
  rw [potential,h,LevelGraph.bracket,hc,eval_coord]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,one_mul,zero_div,zero_mul]
  ring


/-- The regular and rank-one parts of the cutoff and image multiplier. -/
def split (s : Scale) (ha : 0 < α) (h1 : α < 1) (hP : 64 ≤ P)
    (e : ℝ → ℝ) (X : ℝ → J F) (k : ℝ) : J F :=
  regular ha h1 hP s.l (fun _ : Unit => X) () k +
    GraphDuhamel.constant F (rank α P s.l e (fun _ : Unit => X) () k)

def image (s : Scale) (P : ℝ) (e : ℝ → ℝ) (X : ℝ → J F) (k : ℝ) : J F :=
  GraphDuhamel.constant F (FirstMultiplier.coeff P (s.l*k) e * SourceCutoff.mean F (X k))

theorem assembled (ha : 0 < α) (h1 : α < 1) (hP : 64 ≤ P) (e : ℝ → ℝ)
    (hg : ∀ j, j ≠ 0 → G j t =
      split s ha h1 hP e X (freq s.m j) + W (freq s.m j) + H (freq s.m j))
    (j : ℤ) (hj : j ≠ 0) : G j t =
      SourceCutoff.discrepancy ha h1 (eighth hP) F (s.l * freq s.m j) (X (freq s.m j)) +
        W (freq s.m j) + (image s P e X + H) (freq s.m j) := by
  rw [hg j hj,split,← FirstNonlinearCut.reconstitute ha h1 hP s.l e
    (fun _ : Unit => X) () (FirstLinear.freq_ne s.grid hj), Pi.add_apply, image]
  abel

open FirstPrimitive (Admissible level Data Regime)
open FirstNonlinearImage (Image weights)

theorem admissible (hs : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32))
    (hu : ∀ j, X (freq s.m j) = u j t)
    (hr : ∀ x (y : both F), (coordCLM (both F) 1 0 y (graph s 0 u t x)).im = 0) :
    Admissible s.grid X := by
  have h : IsGraph (grid s) 1 0 s.l X :=
    ⟨FirstWaveGrid.measurable s.grid _,hs.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h.integrable le_rfl,fun x y => ?_,fun x y => ?_⟩
  · change (coordCLM (both F) 1 0 y (synth (grid s) X x)).im = 0
    rw [graph_synth (h.integrable le_rfl) hu]
    exact hr x y
  · refine (VerticalJet.norm_coordCLM_le _ _ _ y _).trans ((h.synth_bound le_rfl x).trans ?_)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans ?_
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num

def slice (s : Scale) (u : Family F) (t x y : ℝ) := Z s u ((t,x),y)

def stream (s : Scale) (u : Family F) (P : ℝ) (E : ℝ → ℝ → ℝ) (Ψ : ℝ → Point → ℝ)
    (t : ℝ) := FirstPhysical.potential F P s.l E (slice s u t) + Ψ t

variable {E : ℝ → ℝ → ℝ} {A C : ℝ} {Ψ : ℝ → Point → ℝ} {V : ℝ → J F}

theorem slice_level (hX : Integrable X (grid s)) (hu : ∀ j, X (freq s.m j) = u j t)
    (x : ℝ) (y : both F) : slice s u t x y = (level s.grid X x y).re := by
  rw [slice,Z,eval_coord]
  exact congrArg (fun v => (coordCLM (both F) 1 0 y v).re) (graph_synth hX hu x).symm

/-- Inputs at one time are a small, real graph, the unprojected Fourier
coefficients of the cutoff nonlinearity, the periodic residual, and the
composed exterior function. The source identity only concerns j ≠ 0. -/
structure Slice (s : Scale) (ha : 0 < α) (h1 : α < 1) (hP : 64 ≤ P)
    (h : Data P α A C E) (u G : Family F) (Ψ : ℝ → Point → ℝ) (t : ℝ)
    (X W H V : ℝ → J F) : Prop where
  small : mass (grid s) 1 0 s.l X ≤ ENNReal.ofReal (1/32)
  modes : ∀ j, X (freq s.m j) = u j t
  real : ∀ x (y : both F), (coordCLM (both F) 1 0 y (graph s 0 u t x)).im = 0
  internal : Output s α (P/8) X W
  periodic : Image s.grid s.l X 0 (weights h.trace) H
  integrable : Integrable V (grid s)
  exterior : Correction s u t V (Ψ t)
  source : ∀ j, j ≠ 0 → G j t =
    split s ha h1 hP (fun r => E r 0) X (freq s.m j) + W (freq s.m j) +
      (H + V) (freq s.m j)

variable {hP : 64 ≤ P} {h : Data P α A C E}

theorem Slice.identify (he : F.ε ≤ 1/10) (b : Regime P A C)
    (a : Slice s ha h1 hP h u G Ψ t X W H V) (y : both F) :
    ∃ c : ℝ, ∀ x,
      LevelGraph.bracket (Gd ρ α (P/8)) (Weighted.p F) (fun _ => s.l) (Z s u) 1 0
        (stream s u P E Ψ t) t y x = (potential s α u G t y x).re + c := by
  have hu := admissible a.small a.modes a.real
  obtain ⟨hi,hc⟩ := FirstPhysical.with_exterior h b hu a.periodic s.weight.ne'
    (slice_level hu.integrable a.modes) (Ψ := Ψ t) a.integrable a.exterior
  simp only [add_assoc] at hi hc
  exact FirstGraphPotential.identify he ha h1 (eighth hP) a.small a.modes a.real a.internal
    hi (assembled ha h1 hP _ a.source) hc y

theorem equation (he : F.ε ≤ 1/10) (b : Regime P A C)
    (hd : ∀ t ∈ s.I, Summable fun j => ‖du s ha h1 u G j t‖)
    (htime : ∀ t ∈ s.I, ∀ x, HasDerivWithinAt (fun r => graph s 0 u r x)
      (graph s 0 (du s ha h1 u G) t x) s.I t)
    (hs : ∀ t ∈ s.I, ∃ X W H V, Slice s ha h1 hP h u G Ψ t X W H V) :
    ∀ t ∈ s.I, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
      HasDerivWithinAt (fun r => Z s u ((r,x),y))
        (s.l * deriv (LevelGraph.bracket (Gd ρ α (P/8))
          (Weighted.p F) (fun _ => s.l) (Z s u) 1 0 (stream s u P E Ψ t) t y) x) s.I t := by
  apply FirstGraphEquation.equation hd htime
  intro t ht y hy
  obtain ⟨X,W,H,V,a⟩ := hs t ht
  exact a.identify he b ⟨y,hy⟩

end Gsqg.FirstGraphPotential
