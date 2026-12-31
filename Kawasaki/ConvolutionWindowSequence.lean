import Kawasaki.ConvolutionGalerkinEvolution

/-! A diagonal extraction for countably many increasing windows. Each tail lies on the required earlier subsequence. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}

theorem window_sequence {S : ℕ → (ℕ → ℕ) → Prop}
    (h : ∀ m (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ S m (φ ∘ ψ))
    (hr : ∀ m φ, S m φ → ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∀ δ, φ ∘ ψ =ᶠ[atTop] δ → S m δ) :
    ∃ φ, StrictMono φ ∧ ∀ m, S m φ := by
  let F := {f : ℕ → ℕ // StrictMono f}
  have h' (m) (f : F) : ∃ g : F, S m (f.val ∘ g.val) := by
    obtain ⟨g,hg,he⟩ := h m f.val f.property
    exact ⟨⟨g,hg⟩,he⟩
  choose r he using h'
  let u : ℕ → F := Nat.rec ⟨id,strictMono_id⟩ (fun n f =>
    ⟨f.val ∘ (r n f).val,f.property.comp (r n f).property⟩)
  have step (n j) : (u (n+1)).val j = (u n).val ((r n (u n)).val j) := rfl
  let φ (n : ℕ) := (u n).val n
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    unfold φ
    rw [step]
    exact (u n).property ((Nat.lt_succ_self n).trans_le ((r n (u n)).property.id_le _))
  refine ⟨φ,hφ,fun m => ?_⟩
  have sub (n : ℕ) (hn : m+1 ≤ n) (i : ℕ) :
      ∃ j, i ≤ j ∧ (u (m+1)).val j = (u n).val i := by
    induction n, hn using Nat.le_induction generalizing i with
    | base => exact ⟨i,le_rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨j,hj,he'⟩ := ih ((r n (u n)).val i)
      exact ⟨j,((r n (u n)).property.id_le i).trans hj,he'⟩
  have hs (n : ℕ) : ∃ j, n ≤ j ∧ (m+1 ≤ n → (u (m+1)).val j = φ n) := by
    by_cases hn : m+1 ≤ n
    · obtain ⟨j,hj,hj'⟩ := sub n hn n
      exact ⟨j,hj,fun _ => hj'⟩
    exact ⟨n,le_rfl,fun e => (hn e).elim⟩
  choose ψ hψ he' using hs
  exact hr m (u (m+1)).val (he m (u m)) ψ (tendsto_atTop_mono hψ tendsto_id)
    φ ((eventually_ge_atTop (m+1)).mono he')

end Kawasaki.Convolution

