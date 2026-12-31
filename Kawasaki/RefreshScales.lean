import Kawasaki.RefreshThreshold
import Kawasaki.FixedMass

/-! Scale limits and the absolute spectral gap needed for the
uniformized chain. The lower bound on 1+λ excludes negative outliers. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

open Filter
open scoped Topology
variable {a b d c B C T γ : ℝ} {size : ℕ → ℕ}

theorem card_top (hn : Tendsto size atTop atTop) :
    Tendsto (fun n => (Fintype.card (Grid (size n)):ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn)
  filter_upwards with n
  simp only [Function.comp_apply,mesh_card,mesh,inv_pow,inv_inv]
  nlinarith [Nat.cast_nonneg (α := ℝ) (size n)]

theorem width_top (hn : Tendsto size atTop atTop) :
    Tendsto (fun n => width (size n)) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (card_top hn)
  apply tendsto_atTop_mono' _ _ (hl.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards with n
  simp only [Function.comp_apply,width_log,width]
  linarith

theorem amplitude_zero (hn : Tendsto size atTop atTop) (hb : 0 < b) (d : ℝ) :
    Tendsto (fun n => amplitude d b (mesh (size n))) atTop (𝓝 0) := by
  simpa only [amplitude,Function.comp_apply,mul_zero] using ((mesh_pow hb).comp hn).const_mul d

theorem scaled_width (hn : Tendsto size atTop atTop) (hb : 0 < b) :
    Tendsto (fun n => mesh (size n)^b * width (size n)) atTop (𝓝 0) := by
  apply small_log_power (L := 1) (mesh_tendsto.comp hn) (fun _ => mesh_pos _) _ hb
  filter_upwards with n
  rw [abs_of_pos (zero_lt_one.trans_le (width_one _)),_root_.one_mul]
  exact le_rfl

theorem fourth_width (hn : Tendsto size atTop atTop) (hb : 1/2 < b) (d : ℝ) :
    Tendsto (fun n => fluctScale d b (mesh (size n))*amplitude d b (mesh (size n))^2 *
      width (size n)^4) atTop (𝓝 0) := by
  have he := ((scaled_width hn (show 0 < (4*b-2)/4 by linarith)).pow 4).const_mul (d^4)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
  apply he.congr'
  filter_upwards with n
  rw [fluct_amplitude (mesh_pos _),mul_pow,← rpow_mul_natCast (mesh_pos _).le,
    show (4*b-2)/4*(↑(4:ℕ):ℝ) = 4*b-2 by push_cast; ring,mul_assoc]

theorem gap_of_rates (hk : K.TranslationInvariant) (hr : RateBounds K Q β l L)
    (hg : UniformGap K γ c C) (hQ : 1 ≤ Q) (hl : 0 < l)
    (h1 : l/Q ≤ 1) (h2 : l/Q ≤ c/2) (hβ : |β| ≤ 2) (hβ' : |β-1| ≤ c/2) :
    Gap K β (stepSize N) (l/Q) := by
  have hp := zero_lt_one.trans_le hQ
  refine ⟨hk,hβ,(step_bounds N).1,(step_bounds N).2.1,by positivity,h1,
    fun i hi hne => abs_le.mpr ⟨?_,?_⟩⟩
  · have ht : |(β-1)*K.symbol (index N i)| ≤ c/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (K.symbol_le _)).trans hβ'
    linarith [(hg i (mem_freqBox.mp hi)).2.2,(abs_le.mp ht).1]
  have he := (le_mul_of_one_le_right hl.le (rateWeight_ge_one hQ hne)).trans
    (hr i (mem_freqBox.mp hi) hne).1
  rw [Kac.auxDecay,← div_le_iff₀' hp] at he
  linarith

end Kawasaki.Refresh
