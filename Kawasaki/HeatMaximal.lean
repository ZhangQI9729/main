import Kawasaki.DynkinMark

/-! §5 e:martmax for an arbitrary initial law in the canonical
sector. Bounds need only hold on that sector. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.Kac
open JumpSystem
variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β α a b p V U : ℝ} {hα : 0 < α} {m : ℤ}
    {e : B → I × I} {ℓ : (k.heatSystem β e hα).Schedule}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}

def HeatBounds (k : Kac I) (β : ℝ) (e : B → I × I) (hα : 0 < α) (m : ℤ)
    (f : Config I → ℝ) (V U : ℝ) : Prop :=
  ∀ σ, mag σ = m → (k.heatSystem β e hα).bracket f f σ ≤ V ∧
    ∀ z, |f (exch (e z).1 (e z).2 σ) - f σ| ≤ U

variable (h : Chain ℓ μ X)
include h

theorem heat_conservation (hr : ℓ.Runs a) :
    ∀ᵐ w ∂μ, ∀ t, a ≤ t → mag (X t w) = mag (X a w) := by
  filter_upwards [h.allowed hr] with w hw t ht
  have he := (h.regular w).telescope ht (fun σ => (mag σ:ℝ))
  have hz : (mag (X t w):ℝ) - mag (X a w) = 0 := by
    rw [← he]
    apply sum_eq_zero
    intro r hh
    have hj := (h.regular w).mem_jumps.mp hh
    obtain ⟨z,_,he⟩ := hw r hj.1.1 hj.2
    change (mag (X r w):ℝ) - mag (h.leftState r w) = 0
    rw [← he]
    simp [heatSystem]
  exact_mod_cast sub_eq_zero.mp hz

theorem initial_sector (hπ : ∀ σ, mag σ ≠ m → ℓ.mass a σ = 0) :
    ∀ᵐ w ∂μ, mag (X a w) = m := by
  let f (σ : Config I) : ℝ := if mag σ = m then 0 else 1
  have he := h.marginal a f
  have hz : ∑ σ, ℓ.mass a σ * f σ = 0 := by
    apply sum_eq_zero
    intro σ _
    by_cases hm : mag σ = m
    · simp [f,hm]
    rw [hπ σ hm,zero_mul]
  rw [hz] at he
  have hn (w : Ω) : 0 ≤ f (X a w) := by unfold f; split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (h.integrable_eval _ _)).mp he] with w hw
  simpa [f] using hw

theorem heat_martmax {s : ℝ} (hr : ℓ.Runs s) (hπ : ∀ σ, mag σ ≠ m → ℓ.mass s σ = 0)
    (hsa : s ≤ a) (hab : a ≤ b) (hp : 2 ≤ p) (hv : 0 ≤ V) (hu : 0 ≤ U)
    {f : Config I → ℝ} (hf : k.HeatBounds β e hα m f V U) :
    (∫ w, peak ((k.heatSystem β e hα).dynkin X f a) a b w ^ p ∂μ) ≤
      maximalCost p * (((b-a)*V)^(p/2) + (b-a)*V*U^(p-2)) := by
  apply h.martmax f (hr.later hsa) hab hp hv hu
  filter_upwards [heat_conservation h hr,initial_sector h hπ] with w hw he t ht
  exact hf _ ((hw t (hsa.trans ht.1.le)).trans he)

omit h in
theorem initial_martmax {π : Config I → ℝ} {hπ : ∀ σ, 0 ≤ π σ} {h1 : ∑ σ, π σ = 1}
    (h : Chain ((k.heatSystem β e hα).fromMass π hπ h1) μ X)
    (hm : ∀ σ, mag σ ≠ m → π σ = 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hp : 2 ≤ p) (hv : 0 ≤ V) (hu : 0 ≤ U)
    {f : Config I → ℝ} (hf : k.HeatBounds β e hα m f V U) :
    (∫ w, peak ((k.heatSystem β e hα).dynkin X f a) a b w ^ p ∂μ) ≤
      maximalCost p * (((b-a)*V)^(p/2) + (b-a)*V*U^(p-2)) := by
  apply heat_martmax h (s := 0) (fun _ ht => max_eq_right ht) _ ha hab hp hv hu hf
  exact fun σ hs => (fromMass_initial _ _ _ _ _).trans (hm σ hs)

end Kawasaki.Kac

