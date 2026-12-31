import Kawasaki.Sampled

/-! §2, l:kac, Step 1. Normalization, largest entry, square sum and
second moment. We also instantiate the low-frequency drift estimate. -/
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace Kawasaki
variable {N : ℕ} {F : Plane → ℝ} {γ R C : ℝ}

theorem sampled_bound (x : Grid N) (hC : ∀ y, |F y| ≤ C)
    (hm : 1/2 ≤ puncturedMass N γ F) : sampled F γ x ≤ 2*C*γ^2 := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hp : 0 < puncturedMass N γ F := by linarith
  rw [sampled, div_le_iff₀ hp, sampledWeight]
  split
  · positivity
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) (sq_nonneg γ)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*C*γ^2 by positivity))
  exact le_of_eq (by ring)

theorem Kac.square_sum {K : Kac (Grid N)} (hb : ∀ x y, K.K x y ≤ C) (x : Grid N) :
    ∑ y, K.K x y ^ 2 ≤ C := by
  calc
    _ ≤ ∑ y, C * K.K x y := sum_le_sum fun y _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hb _ _) (K.nonneg _ _)
    _ = C := by rw [← mul_sum, K.mass, mul_one]

variable {size : ℕ → ℕ} {s : ℕ → ℝ} {K : ∀ n, Kac (Grid (size n))}
  (hs : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
  (hbox : Tendsto (fun n => s n * size n) atTop atTop)

include hs h0 hbox in
theorem puncturedMass_limit (hc : Continuous F) (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) :
    Tendsto (fun n => puncturedMass (size n) (s n) F) atTop (𝓝 (∫ x, F x)) := by
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using
    (gridMass_limit hs h0 hbox hc hr).sub ((h0.pow 2).mul_const (F 0))

namespace RadialProfile
variable (h : RadialProfile F R)
include h hs h0 hbox

theorem mass_limit : Tendsto (fun n => puncturedMass (size n) (s n) F) atTop (𝓝 1) :=
  h.mass ▸ puncturedMass_limit hs h0 hbox h.continuous h.box

theorem normalization :
    Tendsto (fun n => (puncturedMass (size n) (s n) F)⁻¹) atTop (𝓝 1) := by
  simpa using (h.mass_limit hs h0 hbox).inv₀ one_ne_zero

theorem mass_half : ∀ᶠ n in atTop, 1/2 ≤ puncturedMass (size n) (s n) F :=
  (h.mass_limit hs h0 hbox).eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))

variable (hk : ∀ᶠ n in atTop, (K n).Sampled F (s n))
include hk

theorem entry_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (∀ x y, (K n).K x y ≤ c * s n ^ 2) ∧
      (∀ x, ∑ y, (K n).K x y ^ 2 ≤ c * s n ^ 2) := by
  obtain ⟨D,hD,hb⟩ := sup_bound h.continuous h.box
  refine ⟨2*D, by positivity, ?_⟩
  filter_upwards [h.mass_half hs h0 hbox, hk] with n hn hkn
  have he : ∀ x y, (K n).K x y ≤ 2*D*s n^2 := fun x y =>
    le_trans (hkn x y).le (sampled_bound _ hb hn)
  exact ⟨he, Kac.square_sum he⟩

theorem second_limit :
    Tendsto (fun n => (K n).secondMoment (s n)) atTop (𝓝 (moment2 F)) := by
  have ht := gridMass_limit hs h0 hbox (h.continuous.mul (continuous_fst.pow 2))
    (R := |R|) (fun x hx => h.box x (left_ne_zero_of_mul hx))
  have hl := ht.div (h.mass_limit hs h0 hbox) one_ne_zero
  rw [div_one] at hl
  exact hl.congr' (hk.mono fun _ hn => hn.second.symm)

omit hs h0 hbox hk in
theorem low {a g b : ℝ} (hn : Tendsto size atTop atTop) (ha : 0 < a) (hg : 0 < g)
    (hb : 0 < b) (hb' : b < 1)
    (hks : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (f : Finset Frequency) : LowFrequency size K a b (moment2 F / (4*a*g^2)) f := by
  refine low_frequency (R := R) hn ha hg hb' ?_ ?_ f
  · exact hks.mono fun _ hx => ⟨hx.isotropic h, hx.supported h⟩
  · refine h.second_limit ?_ (rangeParam_limit hn g hb) (size_range hn hg hb hb') hks
    intro n
    have := mesh_pos (size n)
    unfold rangeParam
    positivity

end RadialProfile
end Kawasaki
