module

public import Gsqg.Rescale
public import Gsqg.DatumScale

@[expose] public section

/-! The time-rescaling assertion of §1, with all shape conditions preserved. -/

namespace Gsqg

/-- Scale the given blowup witness to a prescribed lifespan. The same scalar
transformation gives the datum and its unique maximal solution. -/
theorem BlowupAt.rescale {α T P : ℝ} {f : Field} (h : BlowupAt α T f) (hp : 0 < P) :
    BlowupAt α P ((T / P) • f) := by
  obtain ⟨hf, ht, hl, θ, u, hm, hd⟩ := h
  have ha := div_pos ht hp
  refine ⟨DatumScale.datum ha hf, hp, Rescale.lifetime_prescribed ht hp hl,
    _, _, Rescale.maximal ha hm, ?_⟩
  have he := (DatumScale.diverges_iff ha θ T).mpr hd
  rwa [div_div_cancel₀ ht.ne'] at he

/-- The extra assertion follows without a second invocation of local theory. -/
theorem prescribed_of_main (h : MainStatement) : PrescribedStatement := by
  intro α hα hα' P hp
  obtain ⟨f, T, hw⟩ := h α hα hα'
  exact ⟨_, hw.rescale hp⟩

theorem prescribed_iff_main : PrescribedStatement ↔ MainStatement := by
  refine ⟨?_, prescribed_of_main⟩
  intro h α ha hb
  obtain ⟨f, hf⟩ := h α ha hb 1 zero_lt_one
  exact ⟨f, 1, hf⟩

end Gsqg
