import Kawasaki.EnergyIntegratedIneq
import Mathlib.Analysis.Calculus.Monotone

/-! Almost-everywhere differential inequality obtained from all time intervals, with no a priori differentiability assumption. -/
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

theorem SubRate.derivative (h : SubRate T (fun t => F t + G t) g₀)
    (ht : 0 ≤ T) (hg : Integrable g₀ (timeLaw T)) (hf : Changes T G f₀) :
    ∀ᵐ s ∂timeLaw T, DifferentiableAt ℝ F s ∧ deriv F s + f₀ s ≤ g₀ s := by
  obtain ⟨P,hp,ep⟩ := (Changes.primitive hg).lift ht
  obtain ⟨Q,hq,eq⟩ := hf.lift ht
  let H := fun s => accum g₀ (clipTime T s) - (F (clipTime T s) + G (clipTime T s))
  have hm : Monotone H := fun a b hab =>
    h (clipTime_mem ht a) (clipTime_mem ht b) (min_le_min (max_le_max le_rfl hab) le_rfl)
  unfold timeLaw
  rw [ae_restrict_iff' measurableSet_Ioc]
  have he : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff]
  filter_upwards [hm.ae_differentiableAt,hp.rate,hq.rate,he] with s hs hs' hs'' hn hsT
  have hi : s ∈ uIcc 0 T := by rw [uIcc_of_le ht]; exact Ioc_subset_Icc_self hsT
  have heq : F =ᶠ[𝓝 s] (fun u => P u - Q u - H u) := by
    filter_upwards [Ioo_mem_nhds hsT.1 (lt_of_le_of_ne hsT.2 hn)] with u hu
    have hu' := Ioo_subset_Icc_self hu
    simp only [H,clipTime_eq hu',← ep u hu',← eq u hu',accum]
    ring
  have hd : HasDerivAt F (g₀ s - f₀ s - deriv H s) s :=
    (((hs' hi).sub (hs'' hi)).sub hs.hasDerivAt).congr_of_eventuallyEq heq
  exact ⟨hd.differentiableAt,by rw [hd.deriv]; linarith [hm.deriv_nonneg (x := s)]⟩

end Kawasaki.Energy

