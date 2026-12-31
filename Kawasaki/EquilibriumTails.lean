import Kawasaki.BlockTail

/-! §6 (tails). Uniformity includes the finitely many indices before
the asymptotic assumptions become valid. -/
open MeasureTheory Finset Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki

def UniformTails {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (ρ : Plane → ℝ) (s : ℝ) (Y : ∀ n, ℝ → Ω n → Spectrum) (T : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ η : ℝ, 0 < η → ∀ᶠ J in atTop,
    ∀ n, (μ n).real (highEvent ρ s (Y n) T r J) ≤ η

variable {ρ : Plane → ℝ} {s T r : ℝ}

theorem finite_high {S Ω : Type} [Finite S] (H : Cutoff ρ)
    (f : S → Little H (-s)) (X : ℝ → Ω → S) (T : ℝ) (hr : 0 < r) :
    ∀ᶠ J in atTop, highEvent ρ s (fun t w => coeff H (-s) (f (X t w))) T r J = ∅ := by
  have hv : ∀ᶠ j in atTop, ∀ σ, blockSize ρ (-s) (coeff H (-s) (f σ)) j ≤ r :=
    Filter.eventually_all.mpr fun σ => vanishing_iff.mp (little_vanish H _ (f σ)) r hr
  obtain ⟨J,hj⟩ := eventually_atTop.1 hv
  filter_upwards [eventually_ge_atTop J] with j h
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨k,hk,t,_,ht⟩
  exact ht.not_ge (hj k (h.trans hk) _)

namespace Equilibrium
variable {F : Plane → ℝ} {H : Cutoff ρ} {g b a d R : ℝ} {ha : 0 < a}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}

theorem tails (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hT : 0 ≤ T) (hs : 0 < s) :
    UniformTails μ ρ s (fun n t w => coeff H (-s) (extendField H (-s)
      ((K n).gridX d b (X n t w)))) T := by
  intro r hr η hη
  obtain ⟨p,hp⟩ := exists_gt (max 14 (24/s))
  have hp' := (max_lt_iff.mp hp).1
  have hs' := (div_lt_iff₀' hs).mp (max_lt_iff.mp hp).2
  obtain ⟨C,hc,hm⟩ := hX.real_power (show 0 < s/4 by positivity) (by linarith : 0 ≤ p)
  obtain ⟨l,_,hl⟩ := H.sampling
  obtain ⟨A,hA,he⟩ := h.kacsums hf hn hg hd (by linarith) hb' hk
  let D := levelCost T p C s ((24*l+1)^2) (blockVariance a d) (8*A*d)
  let G (j : ℕ) := (dyadicWeight (-s) j)^p * D j / r^p
  have hg' : Summable G :=
    (levelCost_summable (blockVariance_pos ha hd).le (by positivity : 0 ≤ 8*A*d)
      hp' hs' T C ((24*l+1)^2)).div_const _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hk.and (he.and hm))
  have hfin := (eventually_all_finset (range N)).mpr fun n _ => finite_high H
    (fun σ => extendField H (-s) ((K n).gridX d b σ)) (X n) T hr
  filter_upwards [hfin,(tendsto_sum_nat_add G).eventually (ge_mem_nhds hη)] with J hJ hG n
  rcases lt_or_ge n N with hlt|hle
  · rw [hJ n (mem_range.mpr hlt)]
    simpa using hη.le
  obtain ⟨hk',⟨_,hU⟩,hC⟩ := hN n hle
  apply le_trans (highEvent_bound hg' ?_) hG
  intro j
  exact (hx n).block_event H hT hr (by linarith : 0 ≤ p) j
    ((hx n).block_peak hl hd hb hk'.invariant hA.le hU (by linarith : 2 ≤ p) hT hc.le hC j)

end Equilibrium
end Kawasaki
