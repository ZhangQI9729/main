import Kawasaki.UniformGibbs
import Kawasaki.CriticalNoise
import Kawasaki.DynamicalLimit

/-! The bounds and iterated approximations at fixed magnetization. -/
open MeasureTheory Filter Real Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {a d b s p D : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ} {j : ℕ}
    {M A : ℝ} {F : Plane → ℝ} {g R : ℝ}

theorem RadialProfile.mom
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
    (hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ))
    (hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2])
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A) :
    UniformGibbs H size K β m (fun n => (K n).gridX d b) ∧
    (b = 1/2 → ∀ j : ℕ, j ≤ 3 →
      UniformGibbs H size K β m (fun n => (K n).gridWick d b ((K n).counterterm d b) j) ∧
      WickNormLimit H size K β m (wickScale a d (moment2 F / (4*a*g^2))) d b
        (fun n => (K n).counterterm d b) j) := by
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',hA,hβ⟩
  · obtain ⟨hX,hW⟩ := h.critical_preparation hf H hn ha hd hg hm hk hβ hv hp
    exact ⟨hX.uniform,fun _ j hj => ⟨(hW j hj).1.uniform,(hW j hj).2.norm_limit⟩⟩
  have ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A) := by
    have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
    rw [zero_div,add_zero] at hl
    apply hl.congr'
    filter_upwards with n
    dsimp only [tempScale]
    have := accel_positive ha b (size n)
    have := mesh_pos (size n)
    field_simp
    ring
  exact ⟨(h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
    (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hv n) (hp n))).uniform,
    fun e => (hb.ne' e).elim⟩

end Kawasaki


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
theorem auxwick_limsup {ρ : Plane → ℝ} (H : Cutoff ρ) {s p : ℝ} {q : ℕ}
    (hs : 0 < s) (hq : q ≤ 3) (hp' : 1 ≤ p) (T : ℕ × ℕ → ℝ) :
    Tendsto (fun J => limsup (fun n => lpNorm (fun w =>
      let z := criticalZ (K n) (β n) d (X n) (T (J,n)) w
      gn ρ (-s) (wick ((K n).counterterm d (1/2)) q z -
        gridCutWick ρ q J (smoothVariance ρ (wickScale a d (moment2 F / (4*a*g^2))) J) z))
        (ENNReal.ofReal p) (μ n)) atTop) atTop (𝓝 0) := by
  have he := (h.critical_noise hf hn ha hg hd hm hk hβ hx H hs hq hp').2 T
  exact Kawasaki.iter_limsup (u := fun i => lpNorm (fun w =>
      let z := criticalZ (K i.2) (β i.2) d (X i.2) (T i) w
      gn ρ (-s) (wick ((K i.2).counterterm d (1/2)) q z -
        gridCutWick ρ q i.1 (smoothVariance ρ (wickScale a d (moment2 F / (4*a*g^2))) i.1) z))
        (ENNReal.ofReal p) (μ i.2)) (fun _ => lpNorm_nonneg)
    (fun _ hε => eventually_curry_iff.mp (he.eventually (ge_mem_nhds hε)))

end Kawasaki.RadialProfile
