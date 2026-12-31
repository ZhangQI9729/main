import Kawasaki.FiniteModulus

/-! The ordinary modulus criterion in the actual separable Besov
space. The estimate holds for càdlàg paths, before taking any limit. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {T s : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}

theorem UniformTails.modulus {Y : ∀ n, ℝ → Ω n → Little H (-s)} (hs : 0 < s)
    (ht : UniformTails μ ρ s (fun n t w => coeff H (-s) (Y n t w)) T)
    (hm : ∀ k, Modulus μ (fun n t w => coeff H (-s) (Y n t w) k) T) :
    Modulus μ Y T := by
  intro r hr η hη
  obtain ⟨J,hJ⟩ := (ht _ (half_pos hr) _ (half_pos hη)).exists
  let S := freqBox (2^J)
  let q := r/((S.card:ℝ)+1)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨u,hu,hU⟩ := joint_modulus hm S hq (half_pos hη)
  refine ⟨u,hu,?_⟩
  filter_upwards [hU] with n hn
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans ((add_le_add (hJ n) hn).trans_eq (add_halves η)))
  rintro w ⟨t,ht',v,hv,hd,he⟩
  by_contra h
  apply he.not_ge
  rw [dist_eq_norm]
  apply (little_norm_le H _ hr.le).mpr
  intro j
  rw [coeff_sub]
  rcases lt_or_ge j J with hj|hj
  · apply low_block H hs hr hj
    intro k hk
    rw [Pi.sub_apply,← dist_eq_norm]
    exact le_of_not_gt fun hh => h (.inr (Set.mem_iUnion₂.mpr ⟨k,hk,t,ht',v,hv,hd,hh⟩))
  have hh (z) (hz : z ∈ Set.Icc 0 T) :
      blockSize ρ (-s) (coeff H (-s) (Y n z w)) j ≤ r/2 :=
    le_of_not_gt fun hh => h (.inl ⟨j,hj,z,hz,hh⟩)
  exact (blockSize_sub _ _ _ _ _).trans ((add_le_add (hh t ht') (hh v hv)).trans_eq (add_halves r))

namespace Equilibrium
variable {F : Plane → ℝ} {g b a d R : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}

theorem field_modulus (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hT : 0 ≤ T) (hs : 0 < s) :
    Modulus μ (fun n t w => extendField H (-s) ((K n).gridX d b (X n t w))) T :=
  UniformTails.modulus hs (tails hx h hf hn hd hg hb hb' hk hX hT hs)
    (mode_modulus hx hn hd hb' (hk.mono fun _ hi => hi.invariant) hT H (-s))

end Equilibrium
end Kawasaki
