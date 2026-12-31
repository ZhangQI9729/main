import Kawasaki.EnergyNoiseDifference

/-! Preserving a time-interval inequality under pointwise convergence and vanishing integrated errors. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {F G f₀ g₀ : ℝ → ℝ} {V u₀ e₀ : ℕ → ℝ → ℝ}

def SubRate (T : ℝ) (F g : ℝ → ℝ) :=
  MonotoneOn (fun t => accum g t - F t) (Icc 0 T)

theorem Changes.sub_rate (h : Changes T F f₀) (hg : Integrable g₀ (timeLaw T))
    (hfg : ∀ᵐ t ∂timeLaw T, f₀ t ≤ g₀ t) : SubRate T F g₀ := by
  intro s hs t ht hst
  dsimp only
  rw [h.eq s hs,h.eq t ht]
  have hp := hg.sub h.int
  have hh := integral_mono_measure (time_le hst)
    (show 0 ≤ᵐ[timeLaw t] g₀-f₀ from
      (hfg.filter_mono (ae_mono (time_le ht.2))).mono fun _ h' => sub_nonneg.mpr h')
    (hp.mono_measure (time_le ht.2))
  rw [integral_sub' (hg.mono_measure (time_le hs.2)) (h.int.mono_measure (time_le hs.2)),
    integral_sub' (hg.mono_measure (time_le ht.2)) (h.int.mono_measure (time_le ht.2))] at hh
  unfold accum
  linarith

theorem sub_rate_limit (h : ∀ j, Changes T (V j) (u₀ j))
    (hv : ∀ t ∈ Icc 0 T, Tendsto (fun j => V j t) atTop (𝓝 (F t)))
    (hg : Integrable g₀ (timeLaw T)) (he : ∀ j, Integrable (e₀ j) (timeLaw T))
    (hp : ∀ j t, 0 ≤ e₀ j t)
    (he' : Tendsto (fun j => accum (e₀ j) T) atTop (𝓝 0))
    (hu : ∀ j, ∀ᵐ s ∂timeLaw T, u₀ j s ≤ g₀ s + e₀ j s) : SubRate T F g₀ := by
  have hl (t) (ht : t ∈ Icc 0 T) :
      Tendsto (fun j => accum (g₀ + e₀ j) t - V j t) atTop (𝓝 (accum g₀ t - F t)) := by
    have ha := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he'
      (fun j => accum_nonneg (hp j) t) (fun j => accum_le (he j) (hp j) ht.2)
    have hh := (ha.const_add (accum g₀ t)).sub (hv t ht)
    rw [add_zero] at hh
    exact hh.congr fun j => congrArg (· - V j t) (integral_add'
      (hg.mono_measure (time_le ht.2)) ((he j).mono_measure (time_le ht.2))).symm
  intro s hs t ht hst
  exact le_of_tendsto_of_tendsto' (hl s hs) (hl t ht) fun j =>
    (h j).sub_rate (hg.add (he j)) (hu j) hs ht hst

end Kawasaki.Energy

