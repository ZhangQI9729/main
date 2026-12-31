import Kawasaki.GaussBlock

/-! Transfer from a Gaussian point estimate to the actual auxiliary
jump field in the little Besov norm of its Fourier extension. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}

theorem Expansion.continuous {F : (Grid N → ℝ) → ℝ} (hf : Expansion F q T) : Continuous F := by
  obtain ⟨τ,t,b,g,_,_,he⟩ := hf
  rw [funext he]
  unfold Monomial.eval
  fun_prop

def gridLoss (H : Cutoff ρ) (B c D r δ : ℝ) (N q p : ℕ) :=
  blockPrice H B N q ^ (2*p) * (polyCost B c D r (q*(2*p)) * δ * width N^(q*(2*p)+1))

theorem gridLoss_nonneg (H : Cutoff ρ) (hB : 0 < B) (hc : 0 < c) (hD : 0 < D)
    (hd : 0 < δ) (r : ℝ) (N q p : ℕ) : 0 ≤ gridLoss H B c D r δ N q p := by
  have := polyCost_pos hB hc hD r (q*(2*p))
  have := width_one N
  unfold gridLoss
  rw [pow_mul]
  positivity

variable (a : Critical K β Q δ m c B D r C) (h : Rough K β Q δ m B D r P)
    (H : Cutoff ρ) (hL : SamplingAt L) (hp : 0 < p) (hs : 4 < s*(2*p:ℕ))
include a h H hL hp hs

theorem Rough.transfer {F : (Grid N → ℝ) → Grid N → ℝ}
    (he : ∀ x, Expansion (fun y => F y x) q (2*(fieldPrice H B*width N^2)^q))
    (hl : ∀ j v (z : ℂ), ‖z‖ ≤ 1 →
      (∫ w, evaluate (Chaos.row N ρ j z v) (F (gaussianGrid N 1 w)) ^ (2*p)
        ∂gaussianMeasure K Q) ≤ scalarTail B q p l * dyadicWeight 2 j) :
    (∫ w, ‖extendField H (-s) (F (noise K δ w))‖^(2*p) ∂P) ≤
      besovCost s p L * (scalarTail B q p l + gridLoss H B c D r δ N q p) := by
  have hg := gridLoss_nonneg H a.hB a.pos a.hD a.hd r N q p
  have ht := scalarTail_nonneg a.hB q hp l
  have hc : Continuous F := continuous_pi fun i => (he i).continuous
  suffices hh : PointBound P ρ (fun w => F (noise K δ w)) p
      (scalarTail B q p l + gridLoss H B c D r δ N q p) from
    (hh.besov H (hc.comp (noise_cont _ _)).measurable hL hp (add_nonneg ht hg) hs).2
  intro j v z hz
  have hx := a.block_price H hz v j he
  refine ⟨((hx.allLp h.sites).npow _).integrable,(Rough.poly_moment a h hx _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hl _ _ _ hz) (le_mul_of_one_le_right hg
    (one_le_pow₀ (one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num))))

theorem Rough.wick_bound (hq : q ≤ 3) (hq' : 0 < q) :
    (∫ w, ‖extendField H (-s) (wick C q (noise K δ w))‖^(2*p) ∂P) ≤
      besovCost s p L * (scalarTail B q p 0 + gridLoss H B c D r δ N q p) := by
  refine Rough.transfer a h H hL hp hs (fun i => (a.wick_price H hq i).mono le_rfl ?_)
    (fun j v z hz => ?_)
  · have he := (a.wick_price H hq i).nonneg
    linarith
  · simp_rw [a.sample_one]
    exact a.sample_block H hp hq hz hq' j v

theorem Rough.noise_approx (hq : q ≤ 3) (hJ : 1 < J) (hj : 2^l ≤ J) :
    (∫ w, ‖extendField H (-s) (noiseError K Q C ρ q J (noise K δ w))‖^(2*p) ∂P) ≤
      besovCost s p L * (scalarTail B q p l + gridLoss H B c D r δ N q p) := by
  refine Rough.transfer a h H hL hp hs ?_ (fun j v z hz => a.error_block H hp hq hz hJ hj j v)
  intro x
  rw [two_mul ((fieldPrice H B*width N^2)^q)]
  exact (a.wick_price H hq x).sub (a.cut_price H hq (by omega : 0 < J) x)

end Kawasaki.Auxiliary
