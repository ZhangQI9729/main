import Kawasaki.EnergyMildPowers

/-! Comparing the spatial Fourier coefficients of the two Wick constructions at any time of pointwise convergence. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}
variable {W : Fin 3 → Paths H T} {δ : ℝ} {ψ : ℕ → ℕ}
open Wick
variable {κ : ℝ} {R : Fin 3 → C(Window T,Little H (-κ))} {ξ : C(Window T,Spectrum)}
open Convolution

theorem identify_power {S : Type} [TopologicalSpace S] [CompactSpace S]
    {W : C(S,Little H (-κ))} {η : C(S,Spectrum)} {v : Rough H}
    (he : Tendsto (fun n => pathPower H (-κ) D m false (φ n) η) atTop (𝓝 W))
    {r : S} (hp : Tendsto (fun n => wickAt D m (φ n) (x t)) atTop (𝓝 v))
    (hr : η r = data (x t)) :
    coeff H (-κ) (W r) = data v := by
  have hi := ((continuous_pi (coeff_cont H (-κ))).tendsto _).comp
    (((continuous_eval_const r).tendsto _).comp he)
  refine tendsto_nhds_unique hi (((data_cont H).tendsto _).comp hp |>.congr ?_)
  intro n
  change data (wickAt D m (φ n) (x t)) =
    coeff H (-κ) (Chaos.power H (-κ) D m false (φ n) (η r))
  rw [hr,Chaos.power_coeff,Chaos.wickPoly,Chaos.smooth_truncation]
  unfold data wickAt
  rw [wickField_coeff,lower_coeff]
  rfl

theorem identify_cube {V : C(Icc s T,Little H (1/2))}
    (hs : 0 < s) (hk : 0 < κ) (hk' : κ < 1/2)
    (h : SmoothTriple D φ ξ R) (hφ : StrictMono φ)
    (hv : ∀ t : Icc s T, coeff H (1/2) (V t) = data (x t)-ξ (embedTime hs T t))
    (hx : FixedMass x T M) (hz : ∀ t, RealSpectrum (ξ t))
    (hp : Regular T D φ x u f) :
    ∀ᵐ r ∂timeLaw T, ∀ hr : r ∈ Icc s T, data (f r) =
      coeff H (-κ) (pathTranslate H (mixed_rule hk hk').choose_spec 3 V
        (fun i => (extendTriple H κ D R i).comp (embedTime hs T)) ⟨r,hr⟩) := by
  have hv' (t : Icc s T) : RealSpectrum (coeff H (1/2) (V t)) := by
    rw [hv]
    exact real_sub (hx _ (embedTime hs T t).property).2 (hz _)
  have he := h.translate hφ hs hk hk' V hv' hz 3 le_rfl
  filter_upwards [hp.point] with r hr hr'
  refine (identify_power (x := x) (t := r) (r := ⟨r,hr'⟩) he hr.2 ?_).symm
  change coeff H (1/2) (V ⟨r,hr'⟩) + ξ (embedTime hs T ⟨r,hr'⟩) = _
  rw [hv,sub_add_cancel]

end Kawasaki.Energy

