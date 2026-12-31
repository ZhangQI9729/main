import Kawasaki.SimplexPaths

/-! The ordered integral of an arbitrary finite combination of the terminal row kernels on the two-sided chain. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
open Chaos
variable {B D r a b q : ℝ} {u v : Grid N → ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
open JumpSystem.Chain
variable (k : Scale K β θ Q δ m c B)
include h k
variable {ι : Type} [Fintype ι] {F : ι → JumpDomain N → ℝ}
    {U : ι → Grid N → ℝ}

def rowSimplex (θ δ : ℝ) (U : ι → Grid N → ℝ) (d : ι → ℝ) (T : ℝ) (j : ℕ) (a : ℝ) :=
  h.simplex exchangeMark (fun x => rowMark Ω K Q θ δ (U x) T) d a j

def pastSimplex (θ δ : ℝ) (U : ι → Grid N → ℝ) (d : ι → ℝ) (T : ℝ) (j : ℕ) :=
  pastLift T (rowSimplex h θ δ U d T j)

theorem simplex_uniform (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ) (d : ι → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    UniformPast μ T (rowSimplex h θ δ U d T j)
      (fun t w => ∑ i, (d i / j.factorial) *
        h.iterFromPast exchangeMark (rowMark Ω K Q θ δ (U i) T) j t w) := by
  have he := UniformPast.combine (fun i => iterated_uniform h k (hu i) T hj hj')
    (fun i => d i / j.factorial)
  refine he.congr (fun a _ t _ w => ?_)
  exact h.simplex_linear exchangeMark (by have := k.hB; have := k.hd; positivity)
    (fun i => k.row_amplitude Ω (hu i) T)
    (fun i => row_pred k.invariant h.past _ _ _ _ _ _) (Kac.aux_runs _ _ _ _ _ _ a) d j t w

theorem ordered (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ) (d : ι → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    ∀ᵐ w ∂μ, ∀ t ≤ T,
      ∑ i, d i * h.iterFromPast exchangeMark (rowMark Ω K Q θ δ (U i) T) j t w =
        (j.factorial:ℝ) * pastSimplex h θ δ U d T j t w := by
  filter_upwards [(simplex_uniform h k hu T d hj hj').lift_eq] with w hw t ht
  rw [pastSimplex,hw,min_eq_left ht,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : (j.factorial:ℝ) ≠ 0)]

theorem simplex_limit (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ) (d : ι → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) (hq : 0 < q) :
    let Y := pastSimplex h θ δ U d T j
    let X₀ := rowSimplex h θ δ U d T j
    Martingale Y h.past μ ∧
    (∀ᵐ w ∂μ, Tendsto (fun t => Y t w) atBot (𝓝 0) ∧
      (∀ t < T, ContinuousWithinAt (fun r => Y r w) (Set.Ici t) t) ∧
      (∀ t ≤ T, ∃ z, Tendsto (fun r => Y r w) (𝓝[<] t) (𝓝 z)) ∧
      TendstoUniformlyOn (fun a t => X₀ a t w) (fun t => Y t w) atBot (Set.Iic T)) ∧
    (∀ a ≤ T, AllLp μ (pastPeak (X₀ a - Y) T)) ∧
    Tendsto (fun a => eLpNorm (pastPeak (X₀ a - Y) T) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  intro Y X₀
  have he := simplex_uniform h k hu T d hj hj'
  have hf (a : ℝ) := h.simplex_paths exchangeMark (by have := k.hB; have := k.hd; positivity)
    (fun i => k.row_amplitude Ω (hu i) T)
    (fun i => row_pred k.invariant h.past _ _ _ _ _ a) (Kac.aux_runs _ _ _ _ _ _ a) d hj
  have hm (a) : Martingale (X₀ a) h.past μ := (hf a).1
  have hr a := (hf a).2.1
  have hl a := (hf a).2.2
  refine ⟨he.martingale hm,?_,
    he.lift.lp (fun a t => ((hm a).integrable t).aestronglyMeasurable) hr hq⟩
  have hy := he.lift
  obtain ⟨_,_,hb⟩ := he.lift
  filter_upwards [hy.uniform,hy.right hr,hy.left hl,hb] with w hw hr' hl' hb'
  exact ⟨hb'.1,hr',hl',hw⟩

theorem nested_past (hq : 2 ≤ q) (hu : ∀ i, centerVec (U i) ∈ bandBox N) (T : ℝ)
    (d : ι → ℝ) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    let Y := pastSimplex h θ δ U d T j
    (∀ᵐ w ∂μ, PastBounded Y T w) ∧ MemLp (pastPeak Y T) (ENNReal.ofReal q) μ ∧
      lpNorm (pastPeak Y T) (ENNReal.ofReal q) μ ≤
        simplexPrice q j * Nested.budget (upsilon N Q T) q (rowFamily K Q θ δ U T) j d := by
  intro Y
  have hb (i) := k.row_amplitude Ω (hu i) T
  have hr : 0 ≤ 4*(B*δ) := by have := k.hB; have := k.hd; positivity
  apply (simplex_uniform h k hu T d hj hj').lift.maximal
  · intro a ha
    exact h.simplex_regular exchangeMark hr hb
      (fun i => row_pred k.invariant h.past _ _ _ _ _ _) (Kac.aux_runs _ _ _ _ _ _ a) d ha j
  intro a ha
  exact nested h k hq ha hr (fun i => (k.bq hq (hu i) T).1) (k.factors hq hu T).1 j d

end Kawasaki.Auxiliary

