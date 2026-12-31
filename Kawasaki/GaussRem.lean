import Kawasaki.StablePrices
import Kawasaki.SampledScale

/-! §3 l:gaussrem on the original two-sided chain. The order of the
one-time spin moment may depend on the exponent requested for the rate. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β θ : ℕ → ℝ} {a b d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    {ρ : Plane → ℝ}
    (H : Cutoff ρ) (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2)))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd b (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd H hb hb' hk ht hA hm hx

theorem gaussrem {r q : ℝ} (h₁ : r < 4*b-2) (h₂ : r < b) (hq : 1 ≤ q) :
    ∀ᶠ n in atTop, ∀ u : ℝ,
      lpNorm (maxRemainder (K n) (β n) (fluctScale d b (mesh (size n)))
        (amplitude d b (mesh (size n))) (X n) u) (ENNReal.ofReal q) (μ n) ≤
        4 * mesh (size n)^r := by
  let ζ := min (4*b-2-r) (b-r)/12
  have hz : 0 < ζ := by unfold ζ; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have he₁ : r+6*ζ < 4*b-2 := by unfold ζ; linarith [min_le_left (4*b-2-r) (b-r)]
  have he₂ : r+6*ζ < b := by unfold ζ; linarith [min_le_right (4*b-2-r) (b-r)]
  obtain ⟨p,hu⟩ := exists_nat_gt (max q (2/ζ))
  obtain ⟨hqp,hu'⟩ := max_lt_iff.mp hu
  have hj : 6 < ζ*↑(3*p) := by push_cast; linarith [(div_lt_iff₀' hz).mp hu']
  have hβ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  obtain ⟨c,B,hc,hB,hs⟩ := h.auxiliary_scale hf hn ha hg hd (by linarith) hb' hk ht hA hm hβ
  have he := h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
    (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hv n) (hp n))
  obtain ⟨C,hC,hf'⟩ := he.maximum hd hd (3*p) ζ hz
  filter_upwards [hs,hf',tail_price hn (show r < 2 by linarith) c,
    drive_price hn he₁ he₂ B d,exit_price hn hj C] with n hn' hr ht' hu hx' u
  have := mesh_pos (size n)
  exact stable_maximum (hx n) hn' (by positivity : 0 < mesh (size n)^r)
    (by positivity : 0 < mesh (size n)^(2*ζ)) ht' hu (by positivity :
      0 ≤ C*(mesh (size n)^(-ζ))^(3*p)) hr hx' u (zero_lt_one.trans_le hq) hqp.le

end Kawasaki.RadialProfile
