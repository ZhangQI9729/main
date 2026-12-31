import Kawasaki.FourierSymbols
import Kawasaki.TemperatureLimit
import Kawasaki.DriftEstimate

/-! §6. Diagonalization of both the microscopic expansion and the proposed
renormalized drift on arbitrary real trigonometric polynomials. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def spectralGap (ε α lam : ℝ) := ε^2 / (2*α) * (1-lam)

def driftLinear (ε α β q lam χ C w : ℝ) :=
  -w * ((1-β*q) * (spectralGap ε α lam - tempScale ε α β * lam) +
    3*χ*C*β^3*lam)

def driftCubic (β lam χ w : ℝ) := -w * β^3 * χ * lam

def gridPoly (N : ℕ) (s : Finset Frequency) (c : Frequency → ℂ) (x : Grid N) :=
  ∑ i ∈ s, wave (index N i) (c i) x

def testLap (N : ℕ) (s : Finset Frequency) (c : Frequency → ℂ) (x : Grid N) :=
  ∑ i ∈ s, -omega i * wave (index N i) (c i) x

def testBiLap (N : ℕ) (s : Finset Frequency) (c : Frequency → ℂ) (x : Grid N) :=
  ∑ i ∈ s, (omega i)^2 * wave (index N i) (c i) x

variable {G J : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem lap_sum (s : Finset J) (f : J → G → ℝ) (ε : ℝ) (v : Fin 2 → G) (x : G) :
    lap ε v (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, lap ε v (f i) x := by
  simp only [lap, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_comm, sum_div]

omit [Fintype G] in
theorem grad_sum (s : Finset J) (f : J → G → ℝ) (ε : ℝ) (a x : G) :
    grad ε a (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, grad ε a (f i) x := by
  simp only [grad, ← sum_sub_distrib, sum_div]

omit [AddCommGroup G] in
theorem apply_sum (K : Kac G) (s : Finset J) (f : J → G → ℝ) (x : G) :
    K.apply (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, K.apply (f i) x := by
  simp only [Kac.apply, mul_sum]
  rw [sum_comm]

omit [AddCommGroup G] in
theorem apply_scale (K : Kac G) (f : G → ℝ) (r : ℝ) (x : G) :
    K.apply (fun x => r * f x) x = r * K.apply f x := by
  simp only [Kac.apply, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [AddCommGroup G] in
theorem gridPair_sum (s : Finset J) (ε : ℝ) (u : G → ℝ) (f : J → G → ℝ) :
    gridPair ε u (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, gridPair ε u (f i) := by
  simp only [gridPair, mul_sum]
  rw [sum_comm]

namespace Kac
variable (K : Kac (Grid N)) (β q α δ C : ℝ)

def waveX (i : Frequency) (c : ℂ) (σ : Config (Grid N)) :=
  gridPair (mesh N) (K.rescaled δ σ) (wave (index N i) c)

def waveH (i : Frequency) (c : ℂ) (σ : Config (Grid N)) :=
  gridPair (mesh N) (fun x => H 3 (K.rescaled δ σ x) C) (wave (index N i) c)

def firstCoeff (i : Frequency) :=
  driftLinear (mesh N) α β q (K.symbol (index N i)) (cubicScale (mesh N) α δ) C
    (omegaGrid N i)

def thirdCoeff (i : Frequency) := driftCubic β (K.symbol (index N i))
  (cubicScale (mesh N) α δ) (omegaGrid N i)

theorem drift0_sum (s : Finset Frequency) (c : Frequency → ℂ) (σ : Config (Grid N)) :
    K.drift0 β q (axes N) (mesh N) α δ (gridPoly N s c) σ =
      ∑ i ∈ s, K.drift0 β q (axes N) (mesh N) α δ (wave (index N i) (c i)) σ := by
  unfold gridPoly drift0
  have hl := funext (lap_sum s (fun i => wave (index N i) (c i)) (mesh N) (axes N))
  have ha := funext (apply_sum K s (fun i => lap (mesh N) (axes N) (wave (index N i) (c i))))
  simp_rw [hl, ha, mul_sum _ _ β, ← sum_sub_distrib, gridPair_sum]
  rw [mul_sum, mul_sum, sum_add_distrib]

theorem drift0_wave (hk : K.TranslationInvariant)
    (i : Frequency) (c : ℂ) (σ : Config (Grid N)) :
    K.drift0 β q (axes N) (mesh N) α δ (wave (index N i) c) σ =
      K.firstCoeff β q α δ C i * K.waveX δ i c σ +
        K.thirdCoeff β α δ i * K.waveH δ C i c σ := by
  unfold drift0 firstCoeff thirdCoeff waveX waveH
  rw [funext (lap_wave (N := N) i c)]
  unfold gridPair
  simp_rw [apply_scale, K.apply_wave hk]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [H_three]
  unfold driftLinear driftCubic spectralGap tempScale
  ring

def limitingDrift (ν A χ : ℝ) (s : Finset Frequency) (c : Frequency → ℂ)
    (σ : Config (Grid N)) :=
  gridPair (mesh N) (K.rescaled δ σ)
    (fun x => -ν * testBiLap N s c x - A * testLap N s c x) +
  χ * gridPair (mesh N) (fun x => H 3 (K.rescaled δ σ x) C) (testLap N s c)

theorem limitingDrift_sum (ν A χ : ℝ) (s : Finset Frequency) (c : Frequency → ℂ)
    (σ : Config (Grid N)) :
    K.limitingDrift δ C ν A χ s c σ =
      ∑ i ∈ s, ((-ν*(omega i)^2+A*omega i) * K.waveX δ i (c i) σ +
        (-χ*omega i) * K.waveH δ C i (c i) σ) := by
  unfold limitingDrift testLap testBiLap
  simp only [mul_sum, ← sum_sub_distrib]
  rw [gridPair_sum, gridPair_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [waveX, waveH, gridPair, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Kac
end Kawasaki

