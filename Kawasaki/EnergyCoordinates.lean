import Kawasaki.EnergySpace

/-! Passing from a Sobolev field to homogeneous coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}

def scaled (u : Spectrum) (i : RealMode) := read u i / √(rate i)

theorem scaled_sq (u : Spectrum) (i : RealMode) :
    scaled u i ^ 2 ≤ 4 * sobTerm (-1) u (-i.1.val) := by
  have he := Reversal.read_bound zero_lt_one u i
  rw [scaled,div_pow,sq_sqrt (rate_pos _).le,div_eq_inv_mul]
  simpa only [weight,one_mul,div_one] using he

theorem twice_sum {g : Frequency → ℝ} (h : Summable g) (hn : ∀ k, 0 ≤ g k) :
    Summable (fun i : RealMode => g (-i.1.val)) ∧
    (∑' i : RealMode, g (-i.1.val)) ≤ 2 * ∑' k, g k := by
  let f (k : HalfWave) := g (-k.val)
  have hi : Function.Injective (fun k : HalfWave => -k.val) :=
    fun _ _ e => Subtype.ext (neg_injective e)
  have hf : Summable f := h.comp_injective hi
  have hg : Summable (fun i : RealMode => f i.1) := by
    apply (summable_prod_of_nonneg (fun i => hn _)).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable,by simpa [tsum_fintype,two_mul] using hf.add hf⟩
  refine ⟨hg,?_⟩
  change (∑' i : RealMode, f i.1) ≤ _
  rw [hg.tsum_prod]
  simp only [tsum_fintype,Fintype.sum_bool,hf.tsum_add hf,two_mul]
  have hh : (∑' k, f k) ≤ ∑' k, g k :=
    hf.tsum_le_tsum_of_inj _ hi (fun _ _ => hn _) (fun _ => le_rfl) h
  exact add_le_add hh hh

theorem scaled_summable (hu : Summable (sobTerm (-1) u)) :
    Summable (fun i => scaled u i ^ 2) ∧
    (∑' i, scaled u i ^ 2) ≤ 8 * ∑' k, sobTerm (-1) u k := by
  obtain ⟨hg,hb⟩ := twice_sum hu (sobTerm_nonneg _ _)
  have hs := (hg.mul_left 4).of_nonneg_of_le (fun i => sq_nonneg (scaled u i)) (scaled_sq u)
  refine ⟨hs,(hs.tsum_le_tsum (scaled_sq u) (hg.mul_left 4)).trans ?_⟩
  rw [tsum_mul_left,show (8:ℝ) = 4*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem state_apply (hu : Summable (sobTerm (-1) u)) : (state u : RealMode → ℝ) = scaled u := by
  let x : Phase := ⟨scaled u,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_eq_abs,sq_abs] using
      (scaled_summable hu).1)⟩
  have he : amplitudes x = read u := funext fun i => mul_div_cancel₀ _
    (sqrt_pos.mpr (rate_pos i)).ne'
  rw [state,Function.comp_apply,← he,amplitudes_embed.leftInverse_invFun x]

theorem amplitudes_state (hu : Summable (sobTerm (-1) u)) : amplitudes (state u) = read u := by
  funext i
  rw [amplitudes,state_apply hu,scaled,mul_div_cancel₀ _ (sqrt_pos.mpr (rate_pos i)).ne']

theorem spectrum_state (hu : Summable (sobTerm (-1) u)) (hr : RealSpectrum u)
    (hM : u 0 = (M:ℂ)) : spectrum M (state u) = u := by
  rw [spectrum,amplitudes_state hu,← hM,assemble_read hr]

theorem state_sq (hu : Summable (sobTerm (-1) u)) :
    ‖state u‖^2 ≤ 8 * ∑' k, sobTerm (-1) u k := by
  rw [← (phase_square (state u)).tsum_eq,state_apply hu]
  exact (scaled_summable hu).2

def place (H : Cutoff ρ) (s : ℝ) (x : Little H s) := state (coeff H s x)

theorem place_sub (hs : -1 < s) (x y : Little H s) :
    place H s (x-y) = place H s x - place H s y := by
  have h u := state_apply ((little_bound H s u).sobolev H hs).1
  apply lp.ext
  funext i
  simp only [place,lp.coeFn_sub,Pi.sub_apply,h]
  simp only [scaled,coeff_sub,Pi.sub_apply,RealMode.read,mul_sub,Complex.sub_re,sub_div]

theorem place_lip (H : Cutoff ρ) (hs : -1 < s) (x y : Little H s) :
    ‖place H s x - place H s y‖ ≤ √(8*sobCost (-1) s) * ‖x-y‖ := by
  rw [← place_sub hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) (sobCost_nonneg _ _)),mul_assoc]
  obtain ⟨hi,he⟩ := (little_bound H s (x-y)).sobolev H hs
  exact (state_sq hi).trans (mul_le_mul_of_nonneg_left he (by norm_num))

theorem place_cont (H : Cutoff ρ) (hs : -1 < s) : Continuous (place H s) :=
  LipschitzWith.continuous (K := ⟨√(8*sobCost (-1) s),by positivity⟩)
    (lipschitzWith_iff_norm_sub_le.mpr (place_lip H hs))

theorem place_mode (hs : -1 < s) (x : Little H s) :
    amplitudes (place H s x) = read (coeff H s x) :=
  amplitudes_state ((little_bound H s x).sobolev H hs).1

end Kawasaki.Energy
