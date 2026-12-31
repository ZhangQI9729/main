import Kawasaki.PhysicalReplacement

/-! §6. Equilibrium estimates in both regimes from the hypotheses of thm:main. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
namespace Equilibrium
variable (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (H : Cutoff ρ)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : TemperatureRegime size K β a d b (moment2 F / (4*a*g^2)) A)
include hc h hf H hn hd hg hm hk ht

theorem model_estimates :
    FieldEstimates hc H d M (moment2 F / (4*a*g^2)) A (coupling a d b) := by
  rcases ht with ⟨rfl,hβ⟩|⟨hb,hb',hA,hβ⟩
  · obtain ⟨hX,hw⟩ := h.critical_preparation hf H hn ha hd hg hm hk hβ
      (fun n => (hc n).valid) (fun n => (hc n).parity)
    simp only [coupling,if_true]
    apply FieldEstimates.critical h hf hn hd hg hc hm hk hβ hX (hw 3 le_rfl).1
    intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    exact (hw q (by omega)).2
  have ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A) := by
    have hl := (hβ.tendsto_div_nhds_zero.div_const 2).const_add A
    rw [zero_div,add_zero] at hl
    apply hl.congr'
    filter_upwards with n
    dsimp only [tempScale]
    have := accel_positive ha b (size n)
    have := mesh_pos (size n)
    field_simp
    ring
  simp only [coupling,if_neg hb.ne']
  exact FieldEstimates.stable h hf hn hd hg hc hm hb hb' hk ht
    (h.stable_moments hf H hn ha hg hd hb hb' hk ht hA hm
      (Eventually.of_forall fun n => (K n).gibbs_sum _ _ (hc n).valid (hc n).parity))

omit H in
theorem bracket_moment {T : ℝ} (hT : 0 ≤ T) (s t : Finset Frequency) (z w : Spectrum) :
    Tendsto (fun n => ∫ u, peak (fun r v =>
      ((K n).gridHeat (β n) ha b).compensator (X n) ((K n).observable d b s z)
        ((K n).observable d b t w) 0 r v - r*(1/(a*d^2)*gradientPair s t z w))
      0 T u ^ 2 ∂μ n) atTop (𝓝 0) := by
  obtain ⟨P,hP,hp⟩ := annulus_exists
  obtain ⟨ρ,H⟩ := smooth_cutoff_exists
  obtain ⟨hb,hb',hβ,_⟩ := h.local_inputs hf hn ha hd hg
    (fun n => (hc n).valid) (fun n => (hc n).parity) hm hk ht
  exact covariation hc h hf hP hp hn hd hg hb hb' hk hβ
    (model_estimates hc h hf H hn hd hg hm hk ht).moments hT s t z w

end Equilibrium

end Kawasaki

