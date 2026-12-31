import Kawasaki.Chemical

/-! §3–4. On the hyperplane of given mass the mean-constrained
single-site response is nonexpansive in Euclidean norm. The new
chemical potential is a scalar and drops out of the pairing. -/
open Real Finset
noncomputable section
namespace Kawasaki
namespace Refresh
variable {I : Type} [Fintype I] [Nonempty I] {M β t r : ℝ} {f g : I → ℝ}

def response (f : I → ℝ) (θ : ℝ) := ∑ x, tanh (f x + θ)

theorem response_strict (f : I → ℝ) : StrictMono (response f) := by
  intro x y h
  exact sum_lt_sum_of_nonempty univ_nonempty (fun _ _ => tanh_strict (add_lt_add_right h _))

theorem potential_bound (hM : |M| < 1) (hf : ∀ x, |f x| ≤ r) :
    ∃ θ : ℝ, |θ| ≤ r + atanh |M| ∧ response f θ = Fintype.card I * M := by
  let A := atanh |M|
  let B := r + A
  have hr := (abs_nonneg _).trans (hf (Classical.arbitrary I))
  have hb : 0 ≤ B := add_nonneg hr (atanh_nonneg (abs_nonneg _) hM)
  have ht : tanh A = |M| := tanh_atanh (by rwa [abs_abs])
  have hl (x : I) : tanh (f x + -B) ≤ M := by
    apply (tanh_strict.monotone (show f x + -B ≤ -A by
      unfold B; linarith [(abs_le.mp (hf x)).2])).trans
    rw [tanh_neg,ht]; exact neg_abs_le _
  have hu (x : I) : M ≤ tanh (f x + B) := by
    apply (le_abs_self _).trans
    rw [← ht]
    apply tanh_strict.monotone
    unfold B; linarith [(abs_le.mp (hf x)).1]
  have he : (∑ _ : I, M) = Fintype.card I * M := by rw [sum_const,card_univ,nsmul_eq_mul]
  have hs : (Fintype.card I:ℝ)*M ∈ Set.Icc (response f (-B)) (response f B) :=
    ⟨(sum_le_sum (fun i _ => hl i)).trans_eq he,he.symm.trans_le (sum_le_sum fun i _ => hu i)⟩
  have hc : Continuous (response f) :=
    continuous_finset_sum _ fun _ _ => tanh_cont.comp (continuous_const.add continuous_id)
  obtain ⟨θ,hθ,heq⟩ := intermediate_value_Icc (neg_le_self hb) hc.continuousOn hs
  exact ⟨θ,abs_le.mpr hθ,heq⟩

open scoped Classical in
def potential (M : ℝ) (f : I → ℝ) :=
  if h : ∃ θ, response f θ = Fintype.card I * M then h.choose else 0

theorem potential_eq (hM : |M| < 1) (f : I → ℝ) :
    response f (potential M f) = Fintype.card I * M := by
  obtain ⟨θ,_,he⟩ := potential_bound hM (f := f) (r := ‖f‖)
    (fun i => by simpa using norm_le_pi_norm f i)
  have h : ∃ u, response f u = Fintype.card I * M := ⟨θ,he⟩
  rw [potential,dif_pos h]
  exact h.choose_spec

def centered (M : ℝ) (f : I → ℝ) (x : I) := tanh (f x + potential M f) - M

theorem centered_sum (hM : |M| < 1) (f : I → ℝ) :
    ∑ x, centered M f x = 0 := by
  unfold centered
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact sub_eq_zero.mpr (potential_eq hM f)

theorem tanh_firm (x y : ℝ) :
    (tanh x - tanh y)^2 ≤ (x-y)*(tanh x-tanh y) := by
  rcases le_total x y with h|h
  · have he := tanh_strict.monotone h
    have hl := tanh_lip x y
    rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonpos (sub_nonpos.mpr h)] at hl
    rw [sq]
    exact mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr he)
  · have he := tanh_strict.monotone h
    have hl := tanh_lip x y
    rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg (sub_nonneg.mpr h)] at hl
    rw [sq]
    exact mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he)

theorem centered_contract (hM : |M| < 1) (f g : I → ℝ) :
    ∑ x, (centered M f x - centered M g x)^2 ≤ ∑ x, (f x - g x)^2 := by
  let d x := centered M f x - centered M g x
  let u := potential M f - potential M g
  have he : ∑ x, d x = 0 := by
    simp only [d,sum_sub_distrib,centered_sum hM,sub_self]
  have hu (x : I) : d x ^ 2 ≤ (f x - g x)^2 + 2*u*d x := by
    have hl : d x ^ 2 ≤ (f x - g x + u)*d x := by
      unfold d centered u
      rw [sub_sub_sub_cancel_right,show f x - g x + (potential M f - potential M g) =
        f x + potential M f - (g x + potential M g) by ring]
      exact tanh_firm _ _
    nlinarith [sq_nonneg (d x - (f x - g x))]
  have hs := sum_le_sum (s := univ) fun x _ => hu x
  rw [sum_add_distrib,← mul_sum,he,mul_zero,add_zero] at hs
  exact hs


theorem centered_cubic (hM : |M| < 1) (hf : ∀ x, |f x| ≤ r)
    (hs : ∑ x, f x = 0) (x : I) :
    |centered M f x - f x| ≤ 2*(2*r + atanh |M|)^3 := by
  obtain ⟨θ,hθ,he⟩ := potential_bound hM hf
  have ht : θ = potential M f := (response_strict f).injective (he.trans (potential_eq hM f).symm)
  subst θ
  let c := potential M f - M
  let R := (2*r + atanh |M|)^3
  have hu (i : I) : |centered M f i - f i - c| ≤ R := by
    unfold centered c
    rw [show tanh (f i + potential M f) - M - f i - (potential M f - M) =
      tanh (f i + potential M f) - (f i + potential M f) by ring]
    apply (tanh_cubic _).trans
    apply pow_le_pow_left₀ (abs_nonneg _) _ 3
    exact (abs_add_le _ _).trans (by linarith [hf i])
  have hc : |c| ≤ R := by
    have hn : (0:ℝ) < Fintype.card I := by positivity
    have hh := (abs_sum_le_sum_abs (fun i => centered M f i - f i - c) univ).trans
      (sum_le_sum fun i _ => hu i)
    rw [sum_sub_distrib,sum_sub_distrib,centered_sum hM,hs,sub_zero,zero_sub,abs_neg,
      sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,abs_mul,abs_of_pos hn] at hh
    exact le_of_mul_le_mul_left hh hn
  have ha := abs_sub_le (centered M f x - f x) c 0
  rw [sub_zero,sub_zero] at ha
  exact ha.trans ((add_le_add (hu x) hc).trans_eq (two_mul _).symm)

theorem centered_field (K : Kac I) (σ : Config I) (hσ : |spinMean σ| < 1) (β : ℝ) (x : I) :
    centered (spinMean σ) (fun y => β*(K.field σ y - spinMean σ)) x =
    K.auxTarget β σ x - spinMean σ := by
  let f := fun y => β*(K.field σ y - spinMean σ)
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have he : potential (spinMean σ) f = β*spinMean σ + K.chemical β σ := by
    apply (response_strict f).injective
    rw [potential_eq hσ,show (Fintype.card I:ℝ) * spinMean σ = (mag σ:ℝ) by
      rw [spinMean,mul_div_cancel₀ _ hn.ne']]
    apply (K.chemical_eq β σ hσ).symm.trans
    unfold response Kac.spinResponse f
    exact sum_congr rfl fun i _ => congrArg tanh (by ring)
  change tanh (f x + potential (spinMean σ) f) - _ = _
  rw [he,Kac.auxTarget,Kac.auxArgument]
  unfold f
  ring_nf

end Refresh
end Kawasaki
