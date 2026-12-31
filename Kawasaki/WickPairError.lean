import Kawasaki.DriftTests

/-! §4 p:wick from the static extension estimate e:prep1, and
the exact cutoff error in the drift at fixed J. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N J : ℕ}

def Kac.wickError (K : Kac (Grid N)) (ρ : Plane → ℝ) (D d b C : ℝ)
    (m J : ℕ) (σ : Config (Grid N)) :=
  K.gridWick d b C m σ - gridCutWick ρ m J (smoothVariance ρ D J) (K.gridX d b σ)

def Kac.cutTest (K : Kac (Grid N)) (ρ : Plane → ℝ) (D d b ν A χ : ℝ)
    (s : Finset Frequency) (z : Spectrum) (J : ℕ) (σ : Config (Grid N)) :=
  cutoffDrift ρ D ν A χ s z J (fourierT (extension (fun x => (K.gridX d b σ x : ℂ))))

theorem Kac.cutTest_eq (K : Kac (Grid N)) (h : Cutoff ρ) (a D d b ν A χ : ℝ)
    (s : Finset Frequency) (z : Spectrum) (J : ℕ) (σ : Config (Grid N)) :
    K.cutTest ρ D d b ν A χ s z J σ =
      cutoffDrift ρ D ν A χ s z J (coeff h a (extendField h a (K.gridX d b σ))) := by
  rw [extendField_fourier]; rfl

theorem Kac.drift_difference (K : Kac (Grid N)) (h : Cutoff ρ) (D d b ν A χ C : ℝ)
    {s : Finset Frequency} (hs : ∀ k ∈ s, -k ∈ freqBox N) (z : Spectrum)
    (hJ : 0 < J) (hN : 6*J ≤ N) (σ : Config (Grid N)) :
    K.limitingDrift (amplitude d b (mesh N)) C ν A χ s z σ -
      K.cutTest ρ D d b ν A χ s z J σ =
      χ * gridPair (mesh N) (K.wickError ρ D d b C 3 J σ) (gridPoly N s (lapCoeff z)) := by
  rw [cutTest,cutoffDrift,driftTest,wickApprox,← h.cutoff_ext hJ 3 hN,polyPair_grid _ hs,
    polyPair_grid _ hs,gridPoly_linear,gridPoly_lap,limitingDrift]
  simp only [wickError,gridWick,gridX,gridPair,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

theorem Kac.drift_stable (K : Kac (Grid N)) (ρ : Plane → ℝ) (D d b ν A C : ℝ)
    {s : Finset Frequency} (hs : ∀ k ∈ s, -k ∈ freqBox N) (z : Spectrum)
    (J : ℕ) (σ : Config (Grid N)) :
    K.limitingDrift (amplitude d b (mesh N)) C ν A 0 s z σ =
      K.cutTest ρ D d b ν A 0 s z J σ := by
  rw [cutTest,cutoffDrift,driftTest,polyPair_grid _ hs,gridPoly_linear,limitingDrift,
    zero_mul,zero_mul]; rfl

variable {h : Cutoff ρ} {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {m : ℕ → ℤ} {β C : ℕ → ℝ} {D d b : ℝ}

def WickApproximation (h : Cutoff ρ) (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β : ℕ → ℝ) (m : ℕ → ℤ) (D d b : ℝ) (C : ℕ → ℝ) (r : ℕ) :=
  extensionApproximation h size K β m (fun J n => (K n).wickError ρ D d b (C n) r J)

theorem WickApproximation.pair {r : ℕ} (hn : Tendsto size atTop atTop)
    (hw : WickApproximation h size K β m D d b C r)
    (s : Finset Frequency) (z : Spectrum) :
    Tendsto (fun p : ℕ × ℕ => ∑ σ, (K p.2).gibbs (β p.2) (m p.2) σ *
      |gridPair (mesh (size p.2)) ((K p.2).wickError ρ D d b (C p.2) r p.1 σ)
        (gridPoly (size p.2) s z)|) (atTop.curry atTop) (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun ε hε => Eventually.of_forall fun _ => ?_,fun ε hε => ?_⟩
  · exact hε.trans_le (sum_nonneg fun _ _ =>
      mul_nonneg ((K _).gibbs_nonneg _ _ _) (abs_nonneg _))
  exact eventually_curry_iff.mpr (extensionApproximation.pair hn hw s z ε hε)

end Kawasaki
