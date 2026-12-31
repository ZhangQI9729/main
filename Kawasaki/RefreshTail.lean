import Kawasaki.RefreshConvolution
import Kawasaki.RefreshFailure

/-! A one-time exponential tail for the spatial maximum, uniform over
the finite number of steps used in the stationary comparison. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}

def puncture (u : Spectrum) (i : Frequency) := if i = 0 then 0 else u i

theorem test_puncture (hz : ∑ x, z x = 0) (u : Spectrum) (δ : ℝ) :
    test δ (puncture u) z = test δ u z := by
  unfold test
  have he (i : Frequency) : puncture u i * hat z i = u i * hat z i := by
    by_cases hn : i = 0
    · simp [hn,hat_zero hz]
    simp [puncture,hn]
  simp only [he]

theorem test_of_site (x : Grid N) (z : Grid N → ℝ) (δ : ℝ) :
    test δ (fun i => mode (index N i) x) z = z x / δ := by
  rw [test]
  simp_rw [mul_comm (mode _ _) (hat z _)]
  rw [hat_inv,Complex.ofReal_re]

theorem Gap.two_sided (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hu : ∀ i ∈ freqBox N, ‖u i‖ ≤ 1) (n : ℕ) :
    avg K β t m n (fun _ z => exp |test δ u z|) ≤ 2*exp (mgfCost*variance K Q β u) := by
  have aux {v : Spectrum} (hv : ∀ i ∈ freqBox N, ‖v i‖ ≤ 1) :
      avg K β t m n (fun _ z => exp (test δ v z)) ≤ exp (mgfCost*variance K Q β v) := by
    have hw : unitTest N (puncture v) := by
      refine ⟨by simp [puncture],fun i hi => ?_⟩
      unfold puncture; split
      · simp
      exact hv i hi
    have he : variance K Q β (puncture v) = variance K Q β v := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · simp [hi,Kac.auxVariance]
      simp [puncture,hi]
    rw [← he]
    apply le_trans _ (h.exponential hs hd hQ hL hw n)
    apply hs.mono
    intro _ z _ hz
    rw [test_puncture hz]
  have hn : ∀ i ∈ freqBox N, ‖(-u) i‖ ≤ 1 := by simpa using hu
  have he : variance K Q β (-u) = variance K Q β u := by simp [variance]
  rw [two_mul,← he] -- use a common right side for the two tests
  have hx := aux hu
  rw [← he] at hx
  apply le_trans _ (add_le_add hx (aux hn))
  rw [← avg_add]
  apply hs.mono
  intro _ z _ _
  have ht : test δ (-u) z = -test δ u z := by
    simp only [test,Pi.neg_apply,neg_mul,sum_neg_distrib,Complex.neg_re,neg_div]
  rw [ht,abs_eq_max_neg,max_def]
  split
  · exact le_add_of_nonneg_left (exp_pos _).le
  exact le_add_of_nonneg_right (exp_pos _).le

theorem Gap.site_exp (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hV : ∑ i ∈ freqBox N, K.auxVariance Q β i ≤ A)
    (x : Grid N) (n : ℕ) :
    avg K β t m n (fun _ z => exp |z x/δ|) ≤ 2*exp (mgfCost*A) := by
  have he := h.two_sided hs hd hQ hL (u := fun i => mode (index N i) x)
    (fun _ _ => (mode_norm _ _).le) n
  simp only [test_of_site,variance,mode_norm,one_pow,_root_.one_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hV mgfCost_pos.le)) (by norm_num))

theorem Gap.tail (h : Gap K β t l) (hs : Scheme K β t m)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hV : ∑ i ∈ freqBox N, K.auxVariance Q β i ≤ A)
    (V : ℝ) (n : ℕ) :
    avg K β t m n (fun _ z => failure (∀ x, |z x| ≤ δ*V)) ≤
      2*Fintype.card (Grid N)*exp (mgfCost*A-V) := by
  apply le_trans (b := avg K β t m n (fun _ z => exp (-V) * ∑ x, exp |z x/δ|))
  · apply hs.mono
    intro _ z _ _
    unfold failure
    split
    · positivity
    next hu =>
      push Not at hu
      obtain ⟨x,hx⟩ := hu
      have hh : V ≤ |z x/δ| := by
        rw [abs_div,abs_of_pos hd,le_div_iff₀ hd,mul_comm]
        exact hx.le
      apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
        (f := fun i => exp |z i/δ|) (fun _ _ => (exp_pos _).le) (mem_univ x)) (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff]
      linarith
  rw [avg_mul,avg_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h.site_exp hs hd hQ hL hV x n)
    (exp_pos (-V)).le).trans
  rw [sum_const,card_univ,nsmul_eq_mul,sub_eq_add_neg,exp_add]
  exact le_of_eq (by ring)
end Kawasaki.Refresh
