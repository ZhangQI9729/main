import Kawasaki.RowEvolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Time integral of a propagated weight. The variance is computed
exactly on the lattice before passage to the continuum. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}

theorem intensity_diff (i : Grid N) : Differentiable ℝ (fun u : Grid N → ℝ => intensity u i) := by
  intro u
  simp only [Chaos.intensity,Chaos.symbol,Complex.sq_norm,Complex.normSq_apply,
    Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  fun_prop

theorem covariance_diff (K : Kac (Grid N)) (Q θ : ℝ) : Differentiable ℝ (covariance K Q θ) :=
  fun _ => DifferentiableAt.fun_sum fun i _ => (intensity_diff (index N i) _).mul_const _

theorem potential_diff (K : Kac (Grid N)) (Q c : ℝ) : Differentiable ℝ (potential K Q c) := by
  intro u
  have he : DifferentiableAt ℝ energy u :=
    DifferentiableAt.fun_sum fun i _ => intensity_diff (index N i) u
  have hh : DifferentiableAt ℝ (fun v => log (1+energy v)) u :=
    (he.const_add 1).log (add_pos_of_pos_of_nonneg one_pos (energy_nonneg u)).ne'
  simpa only [potential,div_eq_mul_inv] using (covariance_diff K Q 1 u).add (hh.mul_const c⁻¹)

theorem transfer_slope {f : ℝ → Grid N → ℝ} {F : (Grid N → ℝ) → ℝ}
    (hf : HasDerivAt f v t) (hF : DifferentiableAt ℝ F (f t))
    (he : HasDerivAt (fun x => F (direction (f t) v x)) r 0) : HasDerivAt (F ∘ f) r t := by
  have hu := direction_deriv (f t) v
  have hd : HasFDerivAt F (fderiv ℝ F (f t)) (direction (f t) v 0) := by
    rw [direction_zero]; exact hF.hasFDerivAt
  rw [he.unique (hd.comp_hasDerivAt 0 hu)]
  exact hF.hasFDerivAt.comp_hasDerivAt t hf

theorem advance_variance (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hu : ∑ x, u x = 0) :
    IntegrableOn (fun t => 2*energy (K.apply (advance K Q θ u t))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), 2*energy (K.apply (advance K Q θ u t))) = covariance K Q θ u := by
  let f := advance K Q θ u
  let d (t : ℝ) := -2*energy (K.apply (f t))
  have he (t : ℝ) (_ : t ∈ Set.Ici (0:ℝ)) :
      HasDerivAt (covariance K Q θ ∘ f) (d t) t :=
    transfer_slope (advance_deriv hk Q θ u t) (covariance_diff _ _ _ _)
      (covariance_deriv hk ha (advance_center _ _ _ _ _))
  have hd t (_ : t ∈ Set.Ioi (0:ℝ)) : d t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (energy_nonneg _)
  have hz := ((covariance_cont K Q θ).tendsto 0).comp (advance_limit ha u)
  rw [zero_covariance] at hz
  have hi := (integrableOn_Ioi_deriv_of_nonpos' he hd hz).neg
  have hj := congrArg Neg.neg (integral_Ioi_of_hasDerivAt_of_nonpos' he hd hz)
  rw [← integral_neg] at hj
  change IntegrableOn (fun t => -d t) (Set.Ioi 0) at hi
  simpa only [d,f,Pi.neg_apply,neg_mul,neg_neg,Function.comp_apply,advance_zero K Q θ hu,
    zero_sub] using And.intro hi hj

theorem weight_cont (K : Kac (Grid N)) : Continuous (rowWeight K) := by
  have hk : Continuous (fun u => K.apply u) := by unfold Kac.apply; fun_prop
  exact ((energy_cont N).comp hk).add ((mass_cont N).pow _)

theorem Scale.advance_weight (a : Scale K β 1 Q δ m c B) (hu : u ∈ ball N) :
    IntegrableOn (fun t => rowWeight K (advance K Q 1 u t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), rowWeight K (advance K Q 1 u t)) ≤ potentialCost c B*width N := by
  let f := advance K Q 1 u
  let F := potential K Q c ∘ f
  let g := rowWeight K ∘ f
  have he (t : ℝ) (ht : t ∈ Set.Ici (0:ℝ)) :
      HasDerivAt F (deriv F t) t ∧ deriv F t ≤ -g t := by
    have hv : f t ∈ ball N := ⟨advance_center _ _ _ _ _,
      (advance_mass a.invariant a.hQ hu.1 ht).trans hu.2⟩
    obtain ⟨d,hd,hf⟩ := a.potential_deriv hv
    have hF : HasDerivAt F d t :=
      transfer_slope (advance_deriv a.invariant Q 1 u t) (potential_diff _ _ _ _) hf
    rw [hF.deriv]; exact ⟨hF,hd⟩
  have hd t (ht : t ∈ Set.Ioi (0:ℝ)) : deriv F t ≤ 0 :=
    (he t (Set.mem_Ioi.mp ht).le).2.trans (neg_nonpos.mpr (weight_nonneg _ _))
  have hz : Tendsto F atTop (𝓝 0) := by
    simpa only [potential_zero] using
      ((potential_cont K Q c).tendsto 0).comp (advance_limit a.stable u)
  have hi := (integrableOn_Ioi_deriv_of_nonpos' (fun t h => (he t h).1) hd hz).neg
  have hle : ∀ᵐ t ∂volume.restrict (Set.Ioi (0:ℝ)), g t ≤ -deriv F t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      le_neg.mpr (he t (Set.mem_Ioi.mp ht).le).2
  have hgi : IntegrableOn g (Set.Ioi 0) := hi.mono'
    ((weight_cont K).comp (advance_cont a.invariant Q 1 u)).aestronglyMeasurable
    (hle.mono fun t ht => by rw [Real.norm_of_nonneg (show 0 ≤ g t from weight_nonneg _ _)]; exact ht)
  refine ⟨hgi,(integral_mono_ae hgi hi hle).trans ?_⟩
  simp only [Pi.neg_apply]
  rw [integral_neg,integral_Ioi_of_hasDerivAt_of_nonpos' (fun t h => (he t h).1) hd hz,
    zero_sub,neg_neg]
  simp only [F,f,Function.comp_apply,advance_zero K Q 1 hu.1]
  exact a.potential_bound hu

end Kawasaki.Auxiliary
