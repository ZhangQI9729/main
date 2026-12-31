import Kawasaki.StaticTight

/-! §6, Proposition p:ctight, first two conclusions on a fixed
interval and for a fixed index. The static input is the X part of e:prep0. -/
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {T : ℝ} {E : Type} [MetricSpace E]

structure CTight (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → DPath T E) : Prop where
  meas : ∀ n, Measurable (Z n)
  tight : TightFamily μ Z
  limits : ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop →
    ∀ {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
      {W : Ω' → DPath T E},
      WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => Z (φ n)) P W →
        ∀ᵐ w ∂P, Continuous (W w).val

theorem CTight.laws {Z : ∀ n, Ω n → DPath T E} (h : CTight μ Z) :
    IsTightMeasureSet (Set.range fun n => (μ n).map (Z n)) :=
  h.tight.laws h.meas

namespace Equilibrium
variable {ρ F : Plane → ℝ} {H : Cutoff ρ} {g s R b a d : ℝ} {ha : 0 < a}

def fieldPath {N : ℕ} {K : Kac (Grid N)} {β : ℝ} {m : ℤ}
    {W : Type} [MeasurableSpace W] {ν : Measure W} {U : ℝ → W → Config (Grid N)}
    (hx : Equilibrium K β m ha b ν U) (H : Cutoff ρ) (d s T : ℝ) : W → DPath T (Little H (-s)) :=
  hx.chain.window T (fun σ => extendField H (-s) (K.gridX d b σ))

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}

theorem ctight (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b))
    (hT : 0 ≤ T) (hs : 0 < s) :
    CTight μ (fun n => (hx n).fieldPath H d s T) := by
  have hm := field_modulus hx h hf hn hd hg hb hb' hk hX hT hs
  refine ⟨fun n => (hx n).chain.measurable_window hT _,?_,?_⟩
  · exact hm.tight (fun _ _ _ => rfl) hT (fun n => (hx n).chain.compact_window hT _)
      (fun t => static_tight hx hX hs t)
  intro φ hφ Ω' mΩ' P hP W hl
  exact (hm.subseq hφ).continuous_limit (fun _ _ _ => rfl) hl

end Equilibrium
end Kawasaki
