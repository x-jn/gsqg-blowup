module

public import Gsqg.LateEvolution
public import Gsqg.LateRadiusLimit
public import Gsqg.SlowPotential

@[expose] public section

/-!
# Reconstructing the finite physical potential (§5.9)

Expand the total graph and the slow graph separately at the same
physical time. In their difference the undeformed term cancels. Keep
the full frequency measure, including zero, throughout the expansion.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.LateExpansion

open Weighted (Front both)
open VerticalJet (Jet domain)
open SlowProjection (front)
open GraphFront (signed)
open AnalyticGraph (mass IsGraph)
open GraphIncrement (profile RealGraph)
open LevelGraph (graphOp)
open LevelVelocity (Gd)
open KernelInfinity (coeff domain_compact)
open KernelAssembly (physical finitePrimitive finiteSymbol)
open KernelExpansion (slab row form)
open GevreyBump (ρ)
open StarProduct (synth)
open Mixed (mixed)
open LateRadiusLimit (Analytic)
open LateSpace (Params Space)
open LateEvolution (field)
open TimeChange (clock)

set_option maxRecDepth 9000
set_option maxHeartbeats 700000

section Slice

variable {I : Set ℝ} [CompactSpace I] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r C : ℝ} {L : C(I,ℝ)} {u : LateRadiusLimit.Path I E}

/-- Recover the mass at a fixed time from the common integrable
majorant of the time-dependent dilation. -/
theorem small (hr : 0 < r) (hu : Analytic r C u) (hl : ∀ s, 0 ≤ L s)
    (hm : (∫ k, ⨆ s : I, (1 + L s*|k|) * ‖u k s‖ ∂mixed) ≤ 1/64)
    (s : I) : mass mixed 1 0 (L s) (fun k => u k s) ≤ ENNReal.ofReal (1/32) := by
  obtain ⟨v,hv⟩ := hu.exists_weighted hr L
  have hb : ‖v‖ ≤ 1/32 := (hv.norm_eq hl).trans_le (hm.trans (by norm_num))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  rw [L1.norm_eq_integral_norm,ofReal_integral_norm_eq_lintegral_eNorm (L1.integrable_coeFn v)]
  apply lintegral_mono_ae
  filter_upwards [hv] with k hk
  refine le_trans ?_ (show ‖v k s‖ₑ ≤ ‖v k‖ₑ by
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((v k).norm_coe_le_norm _))
  have hk' := mul_nonneg (hl s) (abs_nonneg k)
  rw [hk,← ofReal_norm,← ofReal_norm,norm_smul,Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) hk',
    Wiener.joint,Wiener.analytic,Wiener.horizontal,zero_mul,Real.exp_zero,
    ENNReal.ofReal_one,one_mul,pow_one,mul_comm]

end Slice

section Mixed

variable {F : Front} {α d t : ℝ} {phys : ℝ → ℝ} {G : LevelGraph.Point → ℝ}
    {u v h l z : ℝ → Jet (domain F.ε) 1}

def Inverse (F : Front) (t : ℝ) (G : LevelGraph.Point → ℝ)
    (u : ℝ → Jet (domain F.ε) 1) :=
  ∀ x, ∀ y ∈ domain F.ε, profile (synth mixed u x) y = (G ((t,x),y) : ℂ)

def first (F : Front) (α d a x : ℝ) (y : both F)
    (u : ℝ → Jet (domain F.ε) 1) (k : ℝ) :=
  Multilinear.phase (k*x) * finiteSymbol ρ d α (coeff α) (signed F)
    (domain F.ε) (a*k) y (profile (u k))

def higher (F : Front) (α d a x : ℝ) (y : both F)
    (u : ℝ → Jet (domain F.ε) 1) :=
  ∑' j, form mixed α (coeff α) (fun r => ρ (r/d)) (signed F) a x y u j

theorem expand (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hp : 0 ≤ phys t) (hm : AEStronglyMeasurable u mixed)
    (hb : mass mixed 1 0 (phys t) u ≤ ENNReal.ofReal (1/32))
    (hi : Inverse F t G u) (x : ℝ) (y : both F) :
    Integrable (first F α d (phys t) x y u) mixed ∧
      (graphOp (Gd ρ α d) (Weighted.p F) phys G t x y : ℂ) =
        (graphOp (Gd ρ α d) (Weighted.p F) phys 0 t x y : ℂ) +
        (∫ k, first F α d (phys t) x y u k ∂mixed) + higher F α d (phys t) x y u := by
  have hy : (y:ℝ) ∈ domain F.ε := (SlowProjection.both_eq F).le y.property
  have hr : RealGraph mixed u := fun X Y hY => by rw [hi _ _ hY,Complex.ofReal_im]
  have h : IsGraph mixed 1 0 (phys t) u := ⟨hm,hb.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨_,hq⟩ := SlowDiagonal.signed_bound F
  obtain ⟨hI,hL,_,hE⟩ := KernelAssembly.nl_N0_finite ha h1
    (HeatKernel.coefficient_pos ha h1).le GevreyBump.cutoff.plateau
    GevreyBump.measurable GevreyBump.abs_le GevreyBump.cutoff.support hd
    (GraphFront.smooth_signed F).continuous hq (SlowInternal.signed_support F)
    he h hp hb hr hy x
  have hv : physical mixed (finitePrimitive ρ d α (coeff α)) (signed F) (phys t) x y u
      =ᵐ[slab (domain F.ε)] SlowPotential.data F ρ α d phys G t x y := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (domain_compact F.ε).measurableSet)] with q hq'
    simp only [physical,GraphIncrement.delta,SlowPotential.data,hi _ _ hy,hi _ _ hq',
      Complex.sub_re,Complex.ofReal_re,← add_sub_assoc]
  refine ⟨hL,?_⟩
  rw [← SlowPotential.integrate (hI.congr hv),← integral_congr_ae hv,
    ← SlowPotential.zero he ha h1 TruncatedDrift.gevrey_window hd hy phys t x]
  exact hE

theorem first_add (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (a x : ℝ) (y : both F) (u v : ℝ → Jet (domain F.ε) 1) (k : ℝ) :
    first F α d a x y (u+v) k = first F α d a x y u k + first F α d a x y v k := by
  have e (w : Jet (domain F.ε) 1) :
      finiteSymbol ρ d α (coeff α) (signed F) (domain F.ε) (a*k) y (profile w) =
        VerticalJet.coordCLM (both F) 1 0 y
          (SlowSymbol.symbol ha h1 hd F 1 (a*k) ((front F 1).symm w)) := by
    rw [VerticalJet.coordCLM_apply,SlowProjection.symbol_formula F 1 he ha h1 hd,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [first,e,Pi.add_apply,map_add,mul_add]

theorem difference (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    {Y : LevelGraph.Point → ℝ}
    (hp : 0 ≤ phys t) (hm : AEStronglyMeasurable u mixed) (hn : AEStronglyMeasurable v mixed)
    (hb : mass mixed 1 0 (phys t) u ≤ ENNReal.ofReal (1/32))
    (hc : mass mixed 1 0 (phys t) v ≤ ENNReal.ofReal (1/32))
    (hi : Inverse F t G u) (hj : Inverse F t Y v)
    (hrow : u =ᵐ[mixed] v+l+h+z) (x : ℝ) (y : both F)
    (hl : Integrable (first F α d (phys t) x y l) mixed)
    (hw : Integrable (first F α d (phys t) x y h) mixed) :
    higher F α d (phys t) x y u - higher F α d (phys t) x y v =
      (graphOp (Gd ρ α d) (Weighted.p F) phys G t x y : ℂ) -
      (graphOp (Gd ρ α d) (Weighted.p F) phys Y t x y : ℂ) -
      (∫ k, first F α d (phys t) x y l k ∂mixed) -
      (∫ k, first F α d (phys t) x y h k ∂mixed) -
      (∫ k, first F α d (phys t) x y z k ∂mixed) := by
  obtain ⟨hi₁,eq₁⟩ := expand he ha h1 hd hp hm hb hi x y
  obtain ⟨hi₂,eq₂⟩ := expand he ha h1 hd hp hn hc hj x y
  let R := first F α d (phys t) x y
  have eq : (∫ k, R z k ∂mixed) = (∫ k, R u k ∂mixed) - (∫ k, R v k ∂mixed) -
      (∫ k, R l k ∂mixed) - (∫ k, R h k ∂mixed) := by
    have hd₂ : Integrable (fun k => R u k - R v k) mixed := hi₁.sub hi₂
    have hd₃ : Integrable (fun k => R u k - R v k - R l k) mixed := hd₂.sub hl
    rw [← integral_sub hi₁ hi₂,← integral_sub hd₂ hl,← integral_sub hd₃ hw]
    apply integral_congr_ae
    filter_upwards [hrow] with k hk
    have hk' : R u k = R (v+l+h+z) k := by simp only [R,first,hk]
    dsimp only [R] at hk' ⊢
    rw [hk',first_add he ha h1 hd,first_add he ha h1 hd,first_add he ha h1 hd]
    ring
  rw [eq₁,eq₂,eq]
  dsimp only [R]
  ring

end Mixed

section Physical
variable {F : Front} {p : Params} {α d a T : ℝ} {lam B ν phys β : ℝ → ℝ}
    {Ψ Ψ₀ : ℝ → Point → ℝ} {G Y V H : LevelGraph.Point → ℝ} {z : Space F p}

/-- Pointwise addition after taking the real part. The leading
symbol carries the shear, whereas the tail symbol is frozen. -/
theorem combine {s : Icc p.a 0} {x t e : ℝ} {y : both F}
    {D₁ D₂ F₁ F₂ : ℂ} {lin quad shear ext : ℂ}
    (ht : TimeChange.physical a T ν s = t) (hv : ν t ≠ 0)
    (hl : lin.re = (D₁.re - V ((t,x),y) - B s * y * e) + D₂.re - F₁.re)
    (hh : H ((t,x),y) = F₁.re + F₂.re)
    (hq : quad.re = graphOp (Gd ρ α d) (Weighted.p F) phys G t x y -
      graphOp (Gd ρ α d) (Weighted.p F) phys Y t x y - D₁.re - D₂.re -
      (LateCorrectionDerivative.linear α d lam z s x y).re - F₂.re)
    (hb : shear.re = B s * y * (e + LateTime.ordinate z s x y) -
      (β t / ν t)/2 * ((y + G ((t,x),y))^2 - (y + Y ((t,x),y))^2))
    (hp : ext.re = (Ψ t (x / phys t, y + G ((t,x),y)) -
      Ψ₀ t (x / phys t, y + Y ((t,x),y))) / ν t) :
    (lin + quad + shear + ext).re = field α d a T lam B ν phys β Ψ Ψ₀ G Y V H z s x y := by
  simp only [Complex.add_re,hl,hq,hb,hp,field,ht,LevelGraph.bracket,hh]
  field_simp
  ring

end Physical
end Gsqg.LateExpansion
