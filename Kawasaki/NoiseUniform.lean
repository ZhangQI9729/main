import Kawasaki.CriticalTime

/-! l:noise with finite moments proved for each positive-decay grid, at every time. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.RadialProfile
open Auxiliary Refresh JumpSystem
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a d g A R M : ℝ} {F : Plane → ℝ} {m : ℕ → ℤ}
  (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
  (ha : 0 < a) (hg : 0 < g) (hd : 0 < d)
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hx : ∀ n, Chain ((K n).auxStationary (β n) (fluct_pos hd (1/2) (size n)).le
      (m n) (hv n) (hp n)) (μ n) (X n))
include h hf hn ha hg hd hm hk hβ hx

theorem critical_noise_uniform {ρ : Plane → ℝ} (H : Cutoff ρ) {s p : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : q ≤ 3) (hp' : 1 ≤ p) :
    let G n t w := gn ρ (-s) (wick ((K n).counterterm d (1/2)) q
      (criticalZ (K n) (β n) d (X n) t w))
    let valid n := Stable (K n) (fluctScale d (1/2) (mesh (size n))) 1
    (∀ᶠ n in atTop, valid n) ∧
      ∃ C, 0 < C ∧ ∀ n, valid n → ∀ t, AllLp (μ n) (G n t) ∧
        lpNorm (G n t) (ENNReal.ofReal p) (μ n) ≤ C := by
  obtain ⟨_,_,_,_,hf'⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  obtain ⟨C,hC,he⟩ := (h.critical_noise hf hn ha hg hd hm hk hβ hx H hs hq hp').1
  let f (n) (w : State (size n)) := gn ρ (-s) (wick ((K n).counterterm d (1/2)) q
    (noise (K n) (amplitude d (1/2) (mesh (size n))) w))
  have hm' (n) : Continuous (f n) :=
    (gn_cont _ _ _).comp ((continuous_pi fun x =>
      (hermite_continuous _ q).comp (continuous_apply x)).comp (noise_cont _ _))
  exact ⟨hf'.mono fun _ h' => h'.stable,uniform_lp (hd := hd) hx hm' (θ := fun _ => 1)
    (ENNReal.ofReal p) hC (he.mono fun _ hi => hi 0)⟩

theorem critical_preliminary {p : ℝ} (hp' : 1 ≤ p) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop, ∀ t : ℝ,
      lpNorm (criticalY (K n) (β n) d (X n) t) (ENNReal.ofReal p) (μ n) +
        lpNorm (fun w => (K n).gridX d (1/2) (X n t w)) (ENNReal.ofReal p) (μ n) ≤
          C * width (size n) := by
  obtain ⟨c,B,_,hB,hf'⟩ := h.critical_scale hf hn ha hg hd hm hk hβ
  exact ⟨2*roughConstant (d^4) (2*a*d^2*A) B p,
    mul_pos (by norm_num) (roughConstant_pos (by positivity) (zero_lt_one.trans_le hB) _ _),
    hf'.mono fun n h' t => h'.criticalmom (hx n) t hp'⟩

end Kawasaki.RadialProfile

