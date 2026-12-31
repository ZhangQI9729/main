import Kawasaki.TorusGradient
import Kawasaki.RenormalizedDrift

/-! Diagonalization of the macroscopic and smoothed lattice
gradient pairings, with no aliasing assumption on the lattice. -/
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki

def gradientPair (s t : Finset Frequency) (z w : Spectrum) :=
  ∑ i, ∫ v, testGradient s z i v * testGradient t w i v ∂haarTorus

theorem gradientPair_eq (s t : Finset Frequency) (z w : Spectrum) :
    gradientPair s t z w =
      ∑ k ∈ s, ∑ l ∈ t, omega l * wavePair k l (z k) (w l) := by
  have hi (k l : Frequency) (a b : ℂ) :
      Integrable (fun v => torusWave k a v * torusWave l b v) haarTorus :=
    ((torusWave_cont k a).mul (torusWave_cont l b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold gradientPair testGradient
  simp only [Finset.sum_mul_sum]
  have he (i : Fin 2) : (∫ v, ∑ k ∈ s, ∑ l ∈ t,
      torusWave k (gradSymbol k i*z k) v * torusWave l (gradSymbol l i*w l) v ∂haarTorus) =
      ∑ k ∈ s, ∑ l ∈ t, 4 * (angle l i)^2 * wavePair k l (z k) (w l) := by
    rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hi _ _ _ _))]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ (fun l _ => hi _ _ _ _)]
    simp only [torusWave_int,wavePair_deriv]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [sum_comm]; simp only [omega,sum_mul]

namespace Kac
variable {N : ℕ} (K : Kac (Grid N))

def smoothedPair (s t : Finset Frequency) (z w : Spectrum) :=
  -gridPair (mesh N) (K.apply (gridPoly N s z)) (lap (mesh N) (axes N) (K.apply (gridPoly N t w)))

theorem smoothedPair_eq (hk : K.TranslationInvariant) (s t : Finset Frequency) (z w : Spectrum) :
    K.smoothedPair s t z w = ∑ k ∈ s, ∑ l ∈ t,
      K.symbol (index N k)*K.symbol (index N l)*omegaGrid N l*
        gridPair (mesh N) (wave (index N k) (z k)) (wave (index N l) (w l)) := by
  have he (x : Grid N) : lap (mesh N) (axes N) (K.apply (gridPoly N t w)) x =
      ∑ l ∈ t, -omegaGrid N l * (K.symbol (index N l) * wave (index N l) (w l) x) := by
    rw [← K.apply_lap hk]
    unfold gridPoly
    rw [funext (lap_sum t (fun k => wave (index N k) (w k)) (mesh N) (axes N))]
    simp only [lap_wave,apply_sum,apply_scale,K.apply_wave hk]
  have hx (x : Grid N) : K.apply (gridPoly N s z) x =
      ∑ k ∈ s, K.symbol (index N k) * wave (index N k) (z k) x := by
    unfold gridPoly
    simp only [apply_sum,K.apply_wave hk]
  simp only [smoothedPair,gridPair,he,hx,Finset.sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact sum_congr rfl fun x _ => by ring

end Kac

theorem smoothedPair_tendsto {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    (hn : Tendsto size atTop atTop) (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (s t : Finset Frequency) (z w : Spectrum)
    (hs : ∀ k ∈ s ∪ t, Tendsto (fun n => (K n).symbol (index (size n) k)) atTop (𝓝 1)) :
    Tendsto (fun n => (K n).smoothedPair s t z w) atTop (𝓝 (gradientPair s t z w)) := by
  rw [gradientPair_eq]
  refine (tendsto_finset_sum s (fun k hk' => tendsto_finset_sum t (fun l hl => ?_))).congr'
    (hk.mono fun n h => ((K n).smoothedPair_eq h s t z w).symm)
  have he := (((hs k (mem_union_left t hk')).mul (hs l (mem_union_right s hl))).mul
    ((omegaGrid_tendsto l).comp hn)).mul_const (wavePair k l (z k) (w l))
  rw [one_mul,one_mul] at he
  refine he.congr' ?_
  have hb (i : Frequency) : ∀ᶠ n in atTop, InBox (size n) i := by
    filter_upwards [hn.eventually (eventually_ge_atTop i.1.natAbs),
      hn.eventually (eventually_ge_atTop i.2.natAbs)] with n h1 h2
    exact ⟨h1,h2⟩
  filter_upwards [hb (k-l),hb (k+l)] with n h1 h2
  simp only [Function.comp_apply,gridWave_pair h1 h2]

end Kawasaki
