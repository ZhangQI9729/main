import Kawasaki.OUTransform

/-! Passing to the limit in the exact finite-mesh transform. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open JumpSystem Finset ProbabilityTheory
namespace OU
variable {q v : ℝ}

theorem Transform.limit {G : ℕ → W → ℝ} {r : ℕ → ℝ}
    (h : ∀ n, Transform P (G n) (r n)) (hm : ∀ n, Measurable (G n))
    (he : ∀ᵐ w ∂P, Tendsto (fun n => G n w) atTop (𝓝 (F w)))
    (hr : Tendsto r atTop (𝓝 v)) : Transform P F v := by
  intro u
  have hl := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1:ℝ))
    (F := fun n w => charWave (u*G n w)) (f := fun w => charWave (u*F w))
    (fun n => (charWave_cont.measurable.comp (measurable_const.mul (hm n))).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => (norm_charWave _).le)
    (he.mono fun w hw => charWave_cont.continuousAt.tendsto.comp (hw.const_mul _))
  exact tendsto_nhds_unique hl (((cf_cont u).tendsto _ |>.comp hr).congr fun n => (h n u).symm)

theorem kernel_riemann (ht : 0 ≤ t) (c : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), (kernel c t (node 0 t n i))^2 * gap 0 t n)
      atTop (𝓝 (∫ r in (0:ℝ)..t, kernel c t r ^ 2)) := by
  have hl := weighted_limit ht ((kernel_cont c t).pow 2) (continuous_const (y := (1:ℝ)))
    (fun s _ => s) (fun _ _ he => ⟨le_rfl,he⟩)
  simpa only [timeSum,intervalIntegral.integral_const,smul_eq_mul,node_sub,mul_one] using hl

theorem convolution_law (h : LinearBracket P 𝓕 t M M q) (ht : 0 ≤ t) (c : ℝ)
    (he : ∀ᵐ w ∂P, Tendsto (convolution (fun s => M s w) c t) atTop (𝓝 (F w))) :
    Transform P F (q * ∫ r in (0:ℝ)..t, kernel c t r ^ 2) := by
  let y (n i : ℕ) := kernel c t (node 0 t n i)
  apply Transform.limit (fun n => partial_transform h ht (y n) n (n+1) le_rfl)
    _ he ((kernel_riemann ht c).const_mul q)
  intro n
  exact (partial_meas h ht (y n) n (n+1) le_rfl).mono (𝓕.le _) le_rfl

end OU
end Kawasaki
