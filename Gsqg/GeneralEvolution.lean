module

public import Gsqg.LateEvolution
public import Gsqg.GeneralWaves
public import Gsqg.GeneralSlowPath
public import Gsqg.GeneralExterior
public import Gsqg.GeneralScale

@[expose] public section

/-!
# Physical late evolution for an arbitrary admissible ordinary strip

All contributions use the joining time and the frame supplied by the
given datum. Neither an outer index nor a choice of outer amplitudes
is needed to recover the equation in physical time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.GeneralEvolution

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves strip params decomposition)
open GeneralExterior (Fields potential)
open GeneralSlowPath (Family)
open TimeChange (Change clock freq transverse)
open LateSlowPiece (stream)
open LateSourceScale (Realizes)
open LateSourceAggregate (Source)
open LateSourceParts (discrepancy)
open LateContraction (ball)
open LateSpace (Space)
open ComparisonLateOn (Λ)

set_option maxRecDepth 15000
set_option maxHeartbeats 900000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

theorem projected (d : Fields s) (i : GeneralInputs.Datum s) {t : ℝ} (ht : t ∈ s.I) :
    LateSlowPiece.Regular (stream s.M i.p t) := by
  let v : s.I := ⟨t,ht⟩
  have h : stream s.M i.p t = ExteriorPotential.projectedReal (i.p v) s.M :=
    funext (LateSlowPiece.stream_at _ v)
  rw [h]
  exact ⟨fun X Y => by
    simp only [ExteriorPotential.projectedReal, Complex.ofReal_neg]
    exact congrArg Complex.re (ExteriorPotential.real_and_even (i.p v) d.radius d.valid.hV d.scale d.order X Y).2,
    fun X Y _ _ => (d.smooth (i.p v)).smooth.differentiable (by simp) (X,Y)⟩

def actual {p : LateSpace.Params} (w : Waves F he b U D V N)
    (i : GeneralInputs.Datum s) (Y : LevelGraph.Point → ℝ) (z : Space F p) :=
  let ν := rate i
  let phys := freq f s.T i.frame.g
  let j := w.trace i
  LateEvolution.field s.α s.d (b.joining i) s.T j.κ j.B ν phys (transverse i.frame)
    (potential i) (stream s.M i.p) (fun p => decomposition w i Y z p.1.1 p.1.2 p.2) Y
    (LateLeadingPiece.potential (w.z i) s.α j.κ j.B s.T ν)
    (LateTailPiece.potential w.tower s.T ν phys) z

theorem leading (w : Waves F he b U D V N) (i : GeneralInputs.Datum s)
    (h : LateLeadingPiece.Small s.l s.c₀ (Λ s.α) D U V) :
    let j := strip b i
    LateClock.Piece F (b.joining i) s.T (freq f s.T i.frame.g)
      (LateLeadingPiece.curve (w.z i) s.T (rate i))
      (LateLeadingPiece.velocity (w.z i) s.α j.κ j.B s.T (rate i)) (1/128) := by
  intro j
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode i
  have c : Change (b.joining i) s.T (rate i) := (b.join i).late.rescale
  refine LateLeadingPiece.piece j.data hz c (b.join i).continuous rfl ?_ ?_
  · exact fun _ ht => congrArg (freq f s.T i.frame.g) (c.left ht).symm
  exact fun _ ht => LateLeadingPiece.spectral (l := s.l) (c₀ := s.c₀)
    j.data w.large w.coeff_pos (w.ready i) h ht

variable (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)
    (i : GeneralInputs.Datum s)

include A y d in
theorem assigned (hd : 8 ≤ s.d)
    {z : Space F (params A.scale.prepared w i)} {g source : Source F}
    {E : LateSourceScale.Field F (params A.scale.prepared w i)}
    (hz : ‖z‖ ≤ ball s.Q)
    (h : LateTime.Data b.valid.alpha b.valid.upper hf (w.trace i).data
      (StripLinearLow.tiny s.L) z source)
    (hg : Realizes (params A.scale.prepared w i) g E)
    (eq : source = discrepancy b.valid.alpha b.valid.upper hd (w.trace i).κ z + g)
    (e : ∀ σ x u, (E σ x u).re = actual w i (Y i) z σ x u) :
    ComparisonProfiles.Late F s.T (b.joining i) s.α s.d (freq f s.T i.frame.g)
      (rate i) (transverse i.frame) (potential i)
      (fun p => decomposition w i (Y i) z p.1.1 p.1.2 p.2) := by
  let ν := rate i
  let phys := freq f s.T i.frame.g
  let j := w.trace i
  have c : Change (b.joining i) s.T ν := (b.join i).late.rescale
  have hp : ∀ t ∈ Icc (b.joining i) s.T, phys t = j.κ (clock s.T ν t) :=
    fun _ hm => congrArg phys (c.left hm).symm
  have hZ := LateClock.piece A.scale.prepared j A.scale.correction A.scale.frequency.2
    c (b.join i).continuous rfl hp hz h
  have hW := LateTailPiece.piece w.frozen A.scale.tower A.scale.tail_bound b.frequency.2
    (strip b i).data c (b.join i).continuous (b.join i).stop hp
  refine LateEvolution.assemble
    (V := LateLeadingPiece.potential (w.z i) s.α j.κ j.B s.T ν)
    (H := LateTailPiece.potential w.tower s.T ν phys)
    (Ψ₀ := stream s.M i.p) he hd (b.join i).stop c rfl hp
    ((y.selection i).piece A.scale.slow) (leading w i A.scale.leading) hW hZ
    ?_ ?_ ?_ h hg eq e
  · exact fun _ hm => projected d i ⟨(b.join i).start.le.trans hm.1,hm.2⟩
  · exact fun t _ x u _ => LateLeadingPiece.potential_diff (w.z i) s.α j.κ j.B s.T ν t x u
  · exact fun _ hm x _ hy => LateTailPiece.potential_diff w.frozen c phys hm x hy

end Gsqg.GeneralEvolution
