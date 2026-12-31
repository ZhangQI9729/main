import Kawasaki.SymbolGap

/-! §2, l:kac (TeX 816–835). The size may be any sequence, with arbitrary
real range satisfying γ → 0 and γN → ∞, in particular e:scales. -/
open Filter Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
variable {F : Plane → ℝ} {R : ℝ} {size : ℕ → ℕ}
  (h : RadialProfile F R)
include h

theorem eventually_exists {g b : ℝ} (hn : Tendsto size atTop atTop)
    (hg : 0 < g) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ n in atTop, ∃ K : Kac (Grid (size n)), K.Sampled F
      (rangeParam g b (mesh (size n))) := by
  have hp : ∀ n, 0 < rangeParam g b (mesh (size n)) := by
    intro n; have := mesh_pos (size n); unfold rangeParam; positivity
  filter_upwards [h.mass_half hp (rangeParam_limit hn g hb) (size_range hn hg hb hb')]
    with n hn
  exact ⟨_, sampledKac_eq h (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hn)⟩

theorem kac (hf : ContDiff ℝ ∞ F) {s : ℕ → ℝ} {K : ∀ n, Kac (Grid (size n))}
    (hp : ∀ n, 0 < s n) (h0 : Tendsto s atTop (𝓝 0))
    (hs : Tendsto (fun n => s n * size n) atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (s n)) :
    Tendsto (fun n => (puncturedMass (size n) (s n) F)⁻¹) atTop (𝓝 1) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      (∀ x y, (K n).K x y ≤ A * s n ^ 2) ∧
      (∀ x, ∑ y, (K n).K x y ^ 2 ≤ A * s n ^ 2)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, UniformGap (K n) (s n) c C) ∧
    (∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ k : Frequency, InBox (size n) k →
      |(K n).symbol (index (size n) k)| ≤ C / (1 + mesh (size n) / s n * freqLen k)^m +
        2 * F 0 * s n^2) ∧
    Tendsto (fun n => (K n).secondMoment (s n)) atTop (𝓝 (moment2 F)) ∧
    (∀ᶠ n in atTop, ∀ k : Frequency,
      |1 - (K n).symbol (index (size n) k) -
        (K n).secondMoment (s n)/2 * (mesh (size n)/s n)^2 * omega k| ≤
        (mesh (size n)/s n)^4 * (omega k * R^2)^2 / 24) := by
  exact ⟨h.normalization hp h0 hs, h.entry_bound hp h0 hs hk, h.gap hf hp h0 hs hk,
    h.decay hf hp h0 hs hk, h.second_limit hp h0 hs hk,
    hk.mono fun n hn => (K n).symbol_expansion _ (hn.isotropic h) (hp n).ne' (hn.supported h)⟩

end Kawasaki.RadialProfile
