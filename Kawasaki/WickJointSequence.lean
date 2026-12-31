import Kawasaki.WickShiftIdentity

/-! A common almost sure subsequence for finitely many degrees, with no independence hypothesis. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
theorem joint_sequence {E : Type*} [MetricSpace E] {f : ℕ → ℕ → Ω → E} {w : ℕ → Ω → E}
    (h : ∀ i, i ≤ m → TendstoInMeasure P (f i) atTop (w i))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂P, ∀ i, i ≤ m →
      Tendsto (fun n => f i (φ (ψ n)) x) atTop (𝓝 (w i x)) := by
  induction m with
  | zero =>
    obtain ⟨ψ,hψ,ht⟩ := ((h 0 le_rfl).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ψ,hψ,ht.mono fun x hx i hi => ?_⟩
    exact (Nat.eq_zero_of_le_zero hi).symm ▸ hx
  | succ m ih =>
    obtain ⟨ψ,hψ,hu⟩ := ih fun i hi => h i (Nat.le_succ_of_le hi)
    obtain ⟨θ,hθ,hv⟩ :=
      ((h (m+1) le_rfl).comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ψ ∘ θ,hψ.comp hθ,?_⟩
    filter_upwards [hu,hv] with x hx hy i hi
    rcases hi.eq_or_lt with rfl|hl
    · exact hy
    exact (hx i (Nat.le_of_lt_succ hl)).comp hθ.tendsto_atTop

theorem constant_power (H : Cutoff ρ) (s D : ℝ) (J : ℕ) (z : Spectrum) :
    Chaos.power H s D 0 false J z = Chaos.power H s D 0 false 0 0 := by
  apply coeff_injective H s
  rw [Chaos.power_coeff,Chaos.power_coeff,Chaos.wickPoly,Chaos.wickPoly,hermiteT,hermiteT]

theorem constant_coeff (H : Cutoff ρ) (s D : ℝ) :
    coeff H s (Chaos.power H s D 0 false 0 0) = fourierT 1 := by
  rw [Chaos.power_coeff,Chaos.wickPoly,hermiteT]

end Wick

end Kawasaki

