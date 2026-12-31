import Kawasaki.TorusCharacters

/-! Summation by parts on ℤ². The Fourier multiplier is finitely supported
before it is restricted to a grid. -/
open Finset Function
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {f : Frequency → ℝ}

def seriesT (f : Frequency → ℝ) (v : Torus) := ∑ᶠ k, (f k:ℂ) * charT k v

theorem seriesT_eval {s : Finset Frequency} (hs : ∀ k, f k ≠ 0 → k ∈ s) (v : Torus) :
    seriesT f v = ∑ k ∈ s, (f k:ℂ) * charT k v := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro k hk
  apply hs
  intro hz; exact hk (by simp [hz])

theorem seriesT_norm {s : Finset Frequency} (hs : ∀ k, f k ≠ 0 → k ∈ s) (v : Torus) :
    ‖seriesT f v‖ ≤ ∑ k ∈ s, |f k| := by
  rw [seriesT_eval hs]
  apply (norm_sum_le _ _).trans
  simp

theorem seriesT_translate (f : Frequency → ℝ) (a : Frequency) (v : Torus) :
    seriesT (fun k => f (k+a)) v = charT (-a) v * seriesT f v := by
  rw [seriesT, seriesT, mul_finsum]
  refine finsum_eq_of_bijective (Equiv.addRight a) (Equiv.addRight a).bijective ?_
  intro k
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ← charT_add, show -a+(k+a)=k by abel]

theorem finite_series (hf : (support f).Finite) (v : Torus) :
    (support fun k => (f k:ℂ)*charT k v).Finite := by
  exact hf.subset fun k hk hz => hk (by simp [show f k = 0 from hz])

theorem seriesT_diff (hf : (support f).Finite) (a : Frequency) (v : Torus) :
    seriesT (fun k => f (k+a)-f k) v = (charT (-a) v-1)*seriesT f v := by
  have ha : (support fun k => f (k+a)).Finite :=
    hf.preimage (Equiv.addRight a).injective.injOn
  rw [sub_one_mul, ← seriesT_translate]
  simp only [seriesT, Complex.ofReal_sub, sub_mul]
  exact finsum_sub_distrib (finite_series ha _) (finite_series hf _)

theorem seriesT_forward (a : Frequency) (m : ℕ) (v : Torus)
    (hf : ∀ n, (support (forward a f n)).Finite) :
    seriesT (forward a f m) v = (charT (-a) v-1)^m * seriesT f v := by
  induction m with
  | zero => simp [forward]
  | succ m ih =>
    rw [forward, seriesT_diff (hf m), ih, pow_succ', mul_assoc]

theorem seriesT_decay (a : Frequency) (m : ℕ) (v : Torus)
    (hf : ∀ n, (support (forward a f n)).Finite)
    {s : Finset Frequency} (hs : ∀ k, forward a f m k ≠ 0 → k ∈ s) :
    ‖charT a v-1‖^m * ‖seriesT f v‖ ≤ ∑ k ∈ s, |forward a f m k| := by
  have ht := seriesT_norm hs v
  rwa [seriesT_forward a m v hf, norm_mul, norm_pow, charT_neg, ← map_one (starRingEnd ℂ),
    ← map_sub, Complex.norm_conj] at ht

end Kawasaki
