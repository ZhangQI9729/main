import Kawasaki.GradientPair
import Kawasaki.BracketEstimate
import Kawasaki.KipnisVaradhan

/-! §6. The bracket of the field martingales, computed in the
actual Markov realization, with the noise coefficient separated. -/
open MeasureTheory Finset Real
noncomputable section
namespace Kawasaki
open JumpSystem
variable {N : ℕ} {a : ℝ}

theorem accel_positive (ha : 0 < a) (b : ℝ) (N : ℕ) : 0 < accel a b (mesh N) := by
  have := mesh_pos N
  unfold accel
  positivity

namespace Kac
variable (K : Kac (Grid N)) (β : ℝ) (ha : 0 < a) (d b : ℝ)
    (s t : Finset Frequency) (z w : Spectrum)

def gridHeat : JumpSystem (Config (Grid N)) (Grid N × Fin 2) :=
  K.heatSystem β (bonds (axes N)) (accel_positive ha b N)

def observable :=
  K.fieldTest (mesh N) (amplitude d b (mesh N)) (gridPoly N s z)

def gradientWeight (i : Fin 2) (x : Grid N) :=
  grad (mesh N) (axes N i) (K.apply (gridPoly N s z)) x *
  grad (mesh N) (axes N i) (K.apply (gridPoly N t w)) x

def bracketDefect :=
  ∑ i, K.bracketAverage β (axes N i) (K.gradientWeight s t z w i)

theorem bracket_split_field (σ : Config (Grid N)) :
    (K.gridHeat β ha b).bracket (K.observable d b s z) (K.observable d b t w) σ =
      1/(a*d^2) * (K.bracketDefect β s t z w σ + K.smoothedPair s t z w) := by
  have he := mesh_pos N
  let ε := mesh N
  let α := accel a b ε
  let δ := amplitude d b ε
  have hc : ε^6 / (α*δ^2) = 1/(a*d^2)*ε^2 := by
    rw [← noise_balance he a d b]
    change ε^6 / (α*δ^2) = ε^6 * (ε^2)⁻¹ / (α*δ^2) * ε^2
    have he' : ε ≠ 0 := he.ne'
    simp only [div_eq_mul_inv]
    field_simp
  have hg := K.fieldTest_bracket (axes N) β α ε δ he.ne' (gridPoly N s z) (gridPoly N t w) σ
  dsimp only at hg
  rw [gridHeat,bracket_eq,heatSystem_L,heatSystem_L,heatSystem_L,Pi.sub_apply,Pi.sub_apply,
    Pi.mul_apply,Pi.mul_apply]
  refine hg.trans ?_
  rw [hc, mul_assoc,smoothedPair,grid_sbp,bracketDefect,Finset.sum_apply]
  congr 1
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [bracketAverage,bracketErr,mesh_card,div_inv_eq_mul,gridPair,gradientWeight,
    mul_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold ε; ring

theorem gradientWeight_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ (N : ℕ) (K : Kac (Grid N)), K.TranslationInvariant →
      ∀ i x, |K.gradientWeight s t z w i x| ≤ L := by
  obtain ⟨A,hA,hs⟩ := test_bounds s z
  obtain ⟨B,hB,ht⟩ := test_bounds t w
  refine ⟨A*B,by positivity,fun N K hk i x => ?_⟩
  rw [gradientWeight,← K.apply_grad hk,← K.apply_grad hk,abs_mul]
  exact mul_le_mul (K.apply_bounded ((hs N).1 i) x) (K.apply_bounded ((ht N).1 i) x)
    (abs_nonneg _) hA.le

end Kac
end Kawasaki
