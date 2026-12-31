import Kawasaki.RefreshRegion
import Kawasaki.AuxBracket

/-! Exact split of one uniformized auxiliary update. The fluctuation
uses the actual corrected rate, also when the selected move is null. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

def field (K : Kac (Grid N)) (σ : Config (Grid N)) (x : Grid N) :=
  K.field σ x - spinMean σ

def innovation (K : Kac (Grid N)) (β t : ℝ) (σ τ : Config (Grid N)) (x : Grid N) :=
  spin τ x - spin σ x - K.auxGenerator β t (fun ω => spin ω x) σ

def nextZ (K : Kac (Grid N)) (β t : ℝ) (σ τ : Config (Grid N)) (z : Grid N → ℝ)
    (x : Grid N) := lin K β t z x + K.apply (innovation K β t σ τ) x

def drive (M β : ℝ) (f : Grid N → ℝ) := centered M (fun i => β*f i)

def shift (K : Kac (Grid N)) (M β t : ℝ) (f e : Grid N → ℝ) (x : Grid N) :=
  (1-t)*f x+t*K.apply (drive M β f) x + t*K.apply e x

theorem field_center (K : Kac (Grid N)) (σ : Config (Grid N)) :
    ∑ x, field K σ x = 0 := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [show field K σ = fun x => K.field σ x - spinMean σ from rfl,sum_sub_distrib,
    K.field_sum,sum_const,card_univ,nsmul_eq_mul,spinMean,mul_div_cancel₀ _ hn.ne',sub_self]

theorem innovation_center (K : Kac (Grid N)) (β t : ℝ) (hσ : |spinMean σ| < 1)
    (hm : mag τ = mag σ) : ∑ x, innovation K β t σ τ x = 0 := by
  simp only [innovation,K.auxGenerator_spin β σ hσ,sum_sub_distrib,← mul_sum,sum_add_distrib,
    K.auxError_sum,K.auxTarget_sum β σ hσ,← mag_real,hm,sub_self,add_zero,mul_zero]

theorem nextZ_center (K : Kac (Grid N)) (β t : ℝ) (hσ : |spinMean σ| < 1)
    (hm : mag τ = mag σ) (hz : ∑ x, z x = 0) :
    ∑ x, nextZ K β t σ τ z x = 0 := by
  simp only [nextZ,sum_add_distrib,lin_center hz,apply_total,innovation_center K β t hσ hm,add_zero]

theorem innovation_apply (K : Kac (Grid N)) (β t : ℝ) (τ : Config (Grid N))
    (hσ : |spinMean σ| < 1) (x : Grid N) :
    K.apply (innovation K β t σ τ) x =
    K.field τ x - K.field σ x - t*(K.apply (K.auxTarget β σ) x -
      K.field σ x + K.apply (K.auxError β σ) x) := by
  unfold Kac.field Kac.apply innovation
  simp only [K.auxGenerator_spin β σ hσ,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_sum]
  simp only [mul_left_comm t (K.K x _)]

theorem field_update (K : Kac (Grid N)) (β t : ℝ) (hσ : |spinMean σ| < 1)
    (hm : mag τ = mag σ) (x : Grid N) :
    field K τ x = shift K (spinMean σ) β t (field K σ) (K.auxError β σ) x +
      K.apply (innovation K β t σ τ) x := by
  have he : drive (spinMean σ) β (field K σ) = fun i => K.auxTarget β σ i - spinMean σ :=
    funext fun i => centered_field K σ hσ β i
  have ht : spinMean τ = spinMean σ := by rw [spinMean,spinMean,hm]
  rw [shift,he,apply_shift,innovation_apply K β t τ hσ,field,field,ht]
  ring

def forcing (M β : ℝ) (f e : Grid N → ℝ) (x : Grid N) :=
  drive M β f x - β*f x + e x

theorem forcing_center (hM : |M| < 1) (β : ℝ) (hf : ∑ x, f x = 0)
    (hg : ∑ x, g x = 0) : ∑ x, forcing M β f g x = 0 := by
  simp only [forcing,drive,sum_add_distrib,sum_sub_distrib,centered_sum hM,
    ← mul_sum,hf,hg,mul_zero,sub_self,add_zero]

theorem split_shift (K : Kac (Grid N)) (M β t : ℝ) (z y e : Grid N → ℝ) (x : Grid N) :
    shift K M β t (z+y) e x = lin K β t z x +
      (lin K β t y x + t*K.apply (forcing M β (z+y) e) x) := by
  have he : K.apply (forcing M β (z+y) e) x =
      K.apply (drive M β (z+y)) x - β*(K.apply z x+K.apply y x)+K.apply e x := by
    simp only [forcing,Kac.apply,Pi.add_apply,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      mul_left_comm β (K.K x _),mul_sum]
  rw [he,shift,lin,lin,Pi.add_apply]
  ring

theorem Gap.shift_contract (h : Gap K β t l) (hM : |M| < 1)
    (f g e : Grid N → ℝ) :
    ∑ x, (shift K M β t f e x-shift K M β t g e x)^2 ≤
      (1-t*l)*∑ x, (f x-g x)^2 := by
  apply le_trans _ (h.update_sq hM f g)
  apply sum_le_sum
  intro i _
  apply le_of_eq
  unfold shift drive
  simp only [Kac.apply,mul_sub,sum_sub_distrib]
  ring

end Kawasaki.Refresh
