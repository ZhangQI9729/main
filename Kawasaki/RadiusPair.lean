import Kawasaki.Manuscript

/-! The unrestricted-radius Wick error tested against trigonometric polynomials. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
open Finset
variable {D : ℝ} {j : ℕ}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}

theorem real_limsup {u : ℝ × ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (h : Tendsto u (atTop.curry atTop) (𝓝 0)) :
    Tendsto (fun J => limsup (fun n => u (J,n)) atTop) atTop (𝓝 0) := by
  apply Chaos.tendsto_of_unitRadii
  intro r hr
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => (hr i).1) tendsto_natCast_atTop_atTop
  exact Kawasaki.iter_limsup (u := fun i => u (r i.1,i.2))
    (fun _ => hu _) (fun _ hε => ht.eventually
      (eventually_curry_iff.mp (h.eventually (ge_mem_nhds hε))))

theorem RealLatticeWick.pair (hn : Tendsto size atTop atTop)
    (h : RealLatticeWick H K (fun n => (K n).canonical (β n) (m n) (hv n) (hp n)) D d b)
    (hj : j ≤ 3) (sharp : Bool) (S : Finset Frequency) (z : Spectrum) :
    Tendsto (fun i : ℝ × ℕ => ∑ σ, (K i.2).gibbs (β i.2) (m i.2) σ *
      |gridPair (mesh (size i.2)) ((K i.2).radiusError ρ D d b j sharp i.1 σ)
        (gridPoly (size i.2) S z)|) (atTop.curry atTop) (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun ε hε => Eventually.of_forall fun _ => ?_,fun ε hε => ?_⟩
  · exact hε.trans_le (sum_nonneg fun _ _ =>
      mul_nonneg ((K _).gibbs_nonneg _ _ _) (abs_nonneg _))
  let C := pairingCost (-1) S z
  have hc : 0 ≤ C := pairingCost_nonneg _ _ _
  have hη : 0 < ε/(C+1) := by positivity
  have hl := h 1 zero_lt_one 1 le_rfl j hj sharp
  apply eventually_curry_iff.mpr
  filter_upwards [hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with R hR
  filter_upwards [eventually_lt_of_limsup_lt hR,box_eventually hn S] with n hL hs
  rw [Kac.canonical_eLpNorm _ _ _ _ _ _ zero_lt_one,ENNReal.ofReal_lt_ofReal_iff hη] at hL
  simp only [inv_one,Real.rpow_one] at hL
  have ht := (lt_div_iff₀' (by positivity : 0 < C+1)).mp hL
  rw [mul_sum] at ht
  refine lt_of_le_of_lt (sum_le_sum fun σ _ => ?_) ht
  rw [mul_left_comm (C+1)]
  exact mul_le_mul_of_nonneg_left ((pair_poly_le H (-1) _ hs z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      ((K n).gibbs_nonneg _ _ _)

end Kawasaki

