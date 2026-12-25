module

public import Gsqg.EarlyVelocity

@[expose] public section

/-!
# Integrating the commutator coefficients

For the bootstrap near (5.24), all constants below are uniform in the
left endpoint. The shear is paid from elapsed time, both kernel costs
from the mass of ν and the external source from elapsed time again.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.EarlyMass
open EarlyHigher EarlyTensor EarlyCommutator EarlyVelocity EarlyRestart
open EarlyKernel (Domain)
open EarlyBootstrap (Jet jetNorm TransportedJet)

structure Data where
  /-- Order of differentiability. -/
  m : ℕ
  /-- Horizontal and vertical weight parameters. -/
  N : ℝ
  H : ℝ
  /-- Upper bound on the running maximum π. -/
  peak : ℝ
  /-- Upper bounds for |b_*| and the spatial jets of W_b. -/
  shear : ℝ
  bg : ℝ
  /-- Operator norm on strip-supported inputs. -/
  strip : ℝ
  /-- Bounds on the two exterior fields. -/
  ext : ℝ
  source : ℝ
  hn : 1 ≤ N
  hh : 1 ≤ H
  hp : 1 ≤ peak
  hr : 0 ≤ shear
  hb : 0 ≤ bg
  hc : 0 ≤ strip
  he : 0 ≤ ext
  hs : 0 ≤ source

namespace Data

variable (d : Data)

def constant := d.m*d.shear*d.N⁻¹ + 2^d.m*2*d.N*d.H^d.m*d.ext

def slope := 2^d.m*2*d.N*d.H^d.m*(d.strip*d.bg) +
  2^d.m*d.bg*d.H^d.m*d.strip

def qrate := quadraticCoeff d.m d.N d.peak d.strip

def error := forcing d.m d.H d.source d.bg

def linear (ν : ℝ → ℝ) (t : ℝ) := d.constant + d.slope * ν t

def quadratic (ν : ℝ → ℝ) (t : ℝ) := d.qrate * ν t

theorem constant_nonneg : 0 ≤ d.constant := by
  have := d.hn
  have := d.hh
  have := d.hr
  have := d.he
  unfold constant
  positivity

theorem slope_nonneg : 0 ≤ d.slope := by
  have := d.hn
  have := d.hh
  have := d.hc
  have := d.hb
  unfold slope
  positivity

theorem qrate_nonneg : 0 ≤ d.qrate := by
  have := d.hn
  have := d.hp
  have := d.hc
  unfold qrate quadraticCoeff
  positivity

theorem error_nonneg : 0 ≤ d.error := by
  have := d.hh
  have := d.hs
  have := d.hb
  unfold error forcing
  positivity

theorem linear_nonneg {ν : ℝ → ℝ} {t : ℝ} (h : 0 ≤ ν t) : 0 ≤ d.linear ν t :=
  add_nonneg d.constant_nonneg (mul_nonneg d.slope_nonneg h)

theorem quadratic_nonneg {ν : ℝ → ℝ} {t : ℝ} (h : 0 ≤ ν t) : 0 ≤ d.quadratic ν t :=
  mul_nonneg d.qrate_nonneg h

theorem linear_le {r t : ℝ} {ν : ℝ → ℝ} (hr : |r| ≤ d.shear) :
    linearCoeff d.m d.N d.H r (ν t*d.strip*d.bg + d.ext) (ν t*d.strip) d.bg ≤
      d.linear ν t := by
  unfold linearCoeff linear constant slope
  have hN := zero_lt_one.trans_le d.hn
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg d.m : (0:ℝ) ≤ _)) (inv_nonneg.mpr hN.le)
  linarith

theorem quadratic_le {P t : ℝ} {ν : ℝ → ℝ} (hv : 0 ≤ ν t) (hP : P ≤ d.peak) :
    quadraticCoeff d.m d.N P (ν t*d.strip) ≤ d.quadratic ν t := by
  unfold quadraticCoeff quadratic qrate
  have hN := zero_lt_one.trans_le d.hn
  have hc := d.hc
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by positivity :
    0 ≤ (2:ℝ)^d.m*2*d.N)) (by positivity : 0 ≤ ν t*d.strip)).trans_eq (by
      unfold quadraticCoeff
      ring)


variable {T Z : ℝ} {ν : ℝ → ℝ}

theorem mass_tail (s : Time T)
    (hν : ContinuousOn ν (Icc 0 T)) (hv : ∀ t ∈ Icc 0 T, 0 ≤ ν t)
    (hm : (∫ t in (0:ℝ)..T, ν t) ≤ Z) : (∫ t in s.val..T, ν t) ≤ Z := by
  have hT : 0 ≤ T := s.property.1.trans s.property.2
  have hi : IntervalIntegrable ν volume 0 T := hν.intervalIntegrable_of_Icc hT
  have hp : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), 0 ≤ ν t :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <|
      Filter.Eventually.of_forall fun t ht => hv t ⟨ht.1.le,ht.2⟩
  exact (intervalIntegral.integral_mono_interval (f := ν) s.property.1 s.property.2
    (le_refl T) hp hi).trans hm

theorem elapsed (s : Time T) {c : ℝ} (hc : 0 ≤ c) :
    (∫ _ in s.val..T, c) ≤ T*c := by
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ s.property.1) hc

theorem integrate_affine (s : Time T) {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hs : IntervalIntegrable ν volume s.val T)
    (hh : (∫ t in s.val..T, ν t) ≤ Z) :
    (∫ t in s.val..T, c + b*ν t) ≤ T*c + b*Z := by
  have hi : IntervalIntegrable (fun _ => c) volume s.val T := intervalIntegrable_const
  rw [intervalIntegral.integral_add hi (hs.const_mul b),intervalIntegral.integral_const_mul]
  exact add_le_add (elapsed s hc) (mul_le_mul_of_nonneg_left hh hb)

theorem integrate_linear (s : Time T) {b : ℝ} (hb : 0 ≤ b)
    (hh : (∫ t in s.val..T, ν t) ≤ Z) :
    (∫ t in s.val..T, b*ν t) ≤ b*Z := by
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh hb

/-- Integrated coefficient bounds over the whole interval are inherited
by every later starting time. -/
theorem integral_rates (s : Time T)
    (hν : ContinuousOn ν (Icc 0 T)) (hv : ∀ t ∈ Icc 0 T, 0 ≤ ν t)
    (hm : (∫ t in (0:ℝ)..T, ν t) ≤ Z) :
    IntervalIntegrable (d.linear ν) volume s.val T ∧
    IntervalIntegrable (d.quadratic ν) volume s.val T ∧
    (∫ t in s.val..T, d.linear ν t) ≤ T*d.constant + d.slope*Z ∧
    (∫ t in s.val..T, d.quadratic ν t) ≤ d.qrate*Z ∧
    (∫ _ in s.val..T, d.error) ≤ T*d.error := by
  have hs : IntervalIntegrable ν volume s.val T :=
    (hν.mono (Icc_subset_Icc s.property.1 (le_refl T))).intervalIntegrable_of_Icc s.property.2
  have hh := mass_tail s hν hv hm
  have hi : IntervalIntegrable (fun _ => d.constant) volume s.val T := intervalIntegrable_const
  exact ⟨hi.add (hs.const_mul d.slope),hs.const_mul d.qrate,
    integrate_affine s d.constant_nonneg d.slope_nonneg hs hh,
    integrate_linear s d.qrate_nonneg hh,elapsed s d.error_nonneg⟩

end Data

/-- The numerical inequalities used on [0,T]. Here Z bounds the integral
of ν, J bounds the mixed derivatives of the terminal error and A is the
error target after removing the weights. -/
structure Budget (d : Data) (T Q E a Z J A : ℝ) (ν r p P : ℝ → ℝ) : Prop where
  large : 4 ≤ Q
  pos : 0 < a
  small : a*E ≤ 1/16
  nu : ContinuousOn ν (Icc 0 T)
  nu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ ν t
  nu_mass : (∫ t in (0:ℝ)..T, ν t) ≤ Z
  shear : ∀ t ∈ Icc 0 T, |r t| ≤ d.shear
  pcont : ContinuousOn p (Icc 0 T)
  pend : p T = 1
  scale : ∀ t ∈ Icc 0 T, Scale d.N (p t) (P t) d.H
  peak : ∀ t ∈ Icc 0 T, P t ≤ d.peak
  anti : AntitoneOn P (Icc 0 T)
  mass₁ : T*d.constant + d.slope*Z ≤ Q⁻¹
  mass₂ : d.qrate*Z ≤ E
  terminal : J + T*d.error ≤ a
  goal : 2*a*(d.N*d.peak)^d.m ≤ A

namespace Budget

variable {d : Data} {T Q E a Z J A K L M R : ℝ} {ν r p P : ℝ → ℝ}
    (h : Budget d T Q E a Z J A ν r p P) {u b : Domain T → ℝ}
    {V F : Domain T → Point}

include h in
theorem unweight (t : ℝ) (ht : t ∈ Icc 0 T) :
    2*a*(d.N*P t)^d.m ≤ A := by
  have hn := zero_lt_one.trans_le d.hn
  have hp := (h.scale t ht).peak_pos
  have ha := h.pos
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (h.peak t ht) hn.le) d.m) (by positivity)).trans h.goal

include h in
theorem terminal_le (hT : 0 ≤ T)
    (ht : ∀ k x, |D d.m u k T x| ≤ J) :
    jetNorm d.N p P (D d.m u) T ≤ J := by
  let k₀ : Jet d.m := ⟨(0,0),by simp⟩
  have hJ := (abs_nonneg _).trans (ht k₀ 0)
  have hp := (h.scale T (right_mem_Icc.mpr hT)).Pbig
  unfold jetNorm
  refine Real.iSup_le (fun k => ?_) hJ
  have hw : EarlyBootstrap.weight d.N (p T) (P T) k ≤ 1 := by
    unfold EarlyBootstrap.weight
    rw [h.pend,one_pow,mul_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le d.hn hp))
  exact (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => abs_nonneg _) hw).trans
    (ciSup_le (ht k))

include h in
theorem residual_le (hu : BddJet d.m K u) (hb : BddJet (d.m+1) d.bg b)
    (t : Time T) (x : Point) (β : Jet d.m)
    (hv : VelocityBound d.m d.N (p t) (P t) (ν t*d.strip*d.bg + d.ext)
      (ν t*d.strip) (jetNorm d.N p P (D d.m u) t) (vvalues V t x))
    (hf : VelocityBound d.m d.N (p t) (P t) d.source
      (ν t*d.strip) (jetNorm d.N p P (D d.m u) t) (vvalues F t x)) :
    ((d.N*P t)^β.val.2.val)⁻¹ * |term (p t) (r t) u b V F t x β| ≤ d.error +
      (d.linear ν t + d.quadratic ν t * jetNorm d.N p P (D d.m u) t) *
        jetNorm d.N p P (D d.m u) t := by
  have s := h.scale t t.property
  have hn := h.nu_nonneg t t.property
  have hD := mul_nonneg hn d.hc
  have hU := EarlyBootstrap.jetNorm_nonneg (D d.m u) s.npos s.ppos s.peak_pos
  refine (term_bound t x β s d.hs d.hb (add_nonneg (mul_nonneg hD d.hb) d.he)
    hD hu hb hv hf (r t)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (d.linear_le (h.shear t t.property))
      (mul_le_mul_of_nonneg_right (d.quadratic_le hn (h.peak t t.property)) hU)) hU)

def field (ν : ℝ → ℝ) (g : Point → Point) (V : Domain T → Point)
    (u : Domain T → ℝ) :=
  EarlyUnique.velocity (scaled (fun t : Time T => ν t) g) V u

theorem field_eq (ν : ℝ → ℝ) (g : Point → Point) (V : Domain T → Point)
    (u : Domain T → ℝ) :
    field ν g V u =
      fun p => ν p.1 • Kernel.convolve g (fun y => u (p.1,y)) p.2 + V p :=
  scaled_velocity _ _ _ _

include h in
/-- The bootstrap from the transport identity and the actual convolution
fields. No unknown velocity derivative appears in the input estimates. -/
theorem estimates {s : Time T} {g : Point → Point} {L' : ℝ}
    {G : Jet d.m → ℝ → Point → ℝ}
    (hg : Integrable g) (hstrip : Strip R d.strip g)
    (hu : BddJet d.m K u) (hb : BddJet (d.m+1) d.bg b)
    (hv : BddJet d.m L V) (hf : BddJet d.m L' F)
    (hus : ∀ t : Time T, s.val ≤ t.val → ∀ y : Point, R < |y.2| → u (t,y) = 0)
    (hbs : ∀ t : Time T, s.val ≤ t.val → ∀ y : Point, R < |y.2| → b (t,y) = 0)
    (hev : ∀ t : Time T, s.val ≤ t.val → ∀ x i j, i+j ≤ d.m → ‖vvalues V t x i j‖ ≤ d.ext)
    (hef : ∀ t : Time T, s.val ≤ t.val → ∀ x i j, i+j ≤ d.m → ‖vvalues F t x i j‖ ≤ d.source)
    (ht : ∀ β x, |D d.m u β T x| ≤ J)
    (htr : TransportedJet p (D d.m u) G s.val T)
    (heq : ∀ t : Time T, s.val ≤ t.val → ∀ x β, G β t x =
      term (p t) (r t) u b (field ν g V (u+b)) (field ν g F u) t x β) :
    Estimates d.m T d.N Q E a p P (d.linear ν) (d.quadratic ν) (fun _ => d.error) s u := by
  have hT := s.property.1.trans s.property.2
  have hi : Icc s.val T ⊆ Icc 0 T := Icc_subset_Icc s.property.1 le_rfl
  obtain ⟨h₁,h₂,hl,hq,hδ⟩ := d.integral_rates s h.nu h.nu_nonneg h.nu_mass
  refine ⟨d.hn,h.pcont.mono hi,fun t ht => (h.scale t (hi ht)).ppos,
    fun t ht => (h.scale t (hi ht)).Pbig,fun t ht => (h.scale t (hi ht)).inv,
    h.anti.mono hi,h.large,h.pos,h.small,h₁,h₂,
    fun t ht => d.linear_nonneg (h.nu_nonneg t (hi ht)),
    fun t ht => d.quadratic_nonneg (h.nu_nonneg t (hi ht)),
    hl.trans h.mass₁,hq.trans h.mass₂,intervalIntegrable_const,fun _ _ => d.error_nonneg,
    (add_le_add (h.terminal_le hT ht) hδ).trans h.terminal,G,htr,?_⟩
  intro β t hts x
  let q : Time T := ⟨t,hi hts⟩
  rw [heq q hts.1 x β]
  have hν : Continuous (fun t : Time T => ν t) :=
    continuousOn_iff_continuous_domRestrict.mp h.nu
  obtain ⟨_,hk⟩ := scaled_good hg hν
  have hh := scaled_strip (fun t : Time T => ν t) q hstrip
  rw [abs_of_nonneg (h.nu_nonneg t (hi hts))] at hh
  have hbg := EarlySmooth.restrict_order (Nat.le_succ _) hb
  exact h.residual_le hu hb q x β
    (combined_bound hk hu hbg hv q x (h.scale _ q.property) hh
      (hus q hts.1) (hbs q hts.1) (hev q hts.1 x))
    (velocity_bound hk hu hf q x (h.scale _ q.property) hh (hus q hts.1) (hef q hts.1 x))

end Budget

section Weights
variable {T N H : ℝ} {lam : ℝ → ℝ}

def ratio (lam : ℝ → ℝ) (T t : ℝ) := lam T / lam t
def running (lam : ℝ → ℝ) (T : ℝ) := EarlyBootstrap.peak (fun t => lam t / lam T) T

/-- The forward comparison of λ at two physical times gives the product
bound p₁π, even though the maximum in π need not occur at the endpoint. -/
theorem scale_from_lam (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hc : ContinuousOn lam (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < lam t)
    (h : ∀ t ∈ Icc 0 T, ∀ z ∈ Icc t T, lam z ≤ H*lam t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Scale N (ratio lam T t) (running lam T t) H := by
  obtain ⟨_,hP,hi⟩ := EarlyBootstrap.normalized_peak hc hp ht
  have hT := hp T (right_mem_Icc.mpr (ht.1.trans ht.2))
  have ht' := hp t ht
  have hq := div_pos hT ht'
  refine ⟨hN,hP,hq,hi,hH,?_⟩
  apply (le_div_iff₀' hq).mp
  refine csSup_le ((nonempty_Icc.mpr ht.2).image _) ?_
  rintro _ ⟨z,hz,rfl⟩
  rw [le_div_iff₀ hq,div_mul_div_cancel₀ hT.ne']
  exact (div_le_iff₀ ht').mpr (h t ht z hz)

/-- A fixed multiplicative upper bound for λ/λ(T) controls every
running maximum on every subinterval. -/
theorem running_le {B : ℝ} (h : ∀ s ∈ Icc 0 T, lam s / lam T ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) : running lam T t ≤ B := by
  refine csSup_le ((nonempty_Icc.mpr ht.2).image _) ?_
  rintro _ ⟨s,hs,rfl⟩
  exact h s ⟨ht.1.trans hs.1,hs.2⟩

end Weights
end Gsqg.EarlyMass
