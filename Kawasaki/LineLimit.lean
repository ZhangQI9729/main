import Kawasaki.QuarticLine

/-! Passing a quartic line identity to an almost sure limit uses
only finitely many translations at each fixed parameter. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {V : (J → ℝ) → ℝ} {A : ℕ → (J → ℝ) → ℝ}


def line (V : (J → ℝ) → ℝ) (i : J) (x : J → ℝ) (t : ℝ) := V (shift i t x)

theorem shifted_limit_aux (hu : 0 < u i)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x)))
    (t : ℝ) :
    ∀ᵐ x ∂product u, Tendsto (fun n => line (A n) i x t) atTop (𝓝 (line V i x t)) :=
  ae_of_ae_map (shift_meas i t).aemeasurable ((shift_ac hu t).ae_le h)

theorem first_lim (hu : 0 < u i)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x))) :
    ∀ᵐ x ∂product u, Tendsto (fun n => first (line (A n) i x)) atTop
      (𝓝 (first (line V i x))) := by
  have hh := shifted_limit_aux hu h
  filter_upwards [hh (-2),hh (-1),hh 1,hh 2] with x h₁ h₂ h₃ h₄
  exact (((h₁.sub (h₂.const_mul 8)).add (h₃.const_mul 8)).sub h₄).div_const _

theorem interp_lim (hu : 0 < u i)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x))) (t : ℝ) :
    ∀ᵐ x ∂product u, Tendsto (fun n => interpolate (line (A n) i x) t) atTop
      (𝓝 (interpolate (line V i x) t)) := by
  have hh := shifted_limit_aux hu h
  filter_upwards [hh (-2),hh (-1),hh 0,hh 1,hh 2,first_lim hu h] with x h₁ h₂ h₀ h₃ h₄ hb
  have hc := ((((h₄.neg.add (h₃.const_mul 16)).sub
    (h₀.const_mul 30)).add (h₂.const_mul 16)).sub h₁).div_const 24
  have hd := (((h₄.sub (h₃.const_mul 2)).add (h₂.const_mul 2)).sub h₁).div_const 12
  have he := ((((h₄.sub (h₃.const_mul 4)).add
    (h₀.const_mul 6)).sub (h₂.const_mul 4)).add h₁).div_const 24
  exact (((h₀.add (hb.mul_const t)).add (hc.mul_const (t^2))).add
    (hd.mul_const (t^3))).add (he.mul_const (t^4))

theorem line_exact (hu : 0 < u i)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x)))
    (hp : ∀ᶠ n in atTop, ∀ x, Quartic (line (A n) i x)) (t : ℝ) :
    ∀ᵐ x ∂product u, interpolate (line V i x) t = line V i x t := by
  filter_upwards [interp_lim hu h t,shifted_limit_aux hu h t] with x ha hb
  exact tendsto_nhds_unique ha (hb.congr' (hp.mono fun n hn => ((hn x).exact t).symm))

theorem line_slope (hu : 0 < u i)
    (h : ∀ᵐ x ∂product u, Tendsto (fun n => A n x) atTop (𝓝 (V x)))
    (hp : ∀ᶠ n in atTop, ∀ x, Quartic (line (A n) i x)) (t : ℝ) :
    ∀ᵐ x ∂product u, slope (line V i x) t = first (line V i (shift i t x)) := by
  have hh := line_exact hu h hp
  filter_upwards [hh (-2+t),hh (-1+t),hh (1+t),hh (2+t)] with x h₁ h₂ h₃ h₄
  rw [slope_shift]
  simp only [first,h₁,h₂,h₃,h₄]
  simp only [line,shifts]

end Kawasaki.Reversal

