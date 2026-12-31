import Kawasaki.JumpChart
import Kawasaki.PathTrace
import Kawasaki.AllowedJumps

/-! Embed the actual locally finite jump paths in D and recover
their ordered jump parameters, including a possible jump at T. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {S E : Type} [NormedAddCommGroup E] {w : ℝ → S} {T : ℝ}

namespace JumpSystem.StepPath
variable (h : StepPath w)

def window [Finite S] (T : ℝ) (F : S → E) : DPath T E where
  val t := F (w t)
  right t := by
    obtain ⟨r,hr,he⟩ := h.1 t
    have ht : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[≥] t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousWithinAt
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hr)] with s hs hs'
    exact congrArg F (he s hs hs')
  left t := by
    obtain ⟨r,hr,x,he⟩ := h.2 t
    have ht : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[<] t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousWithinAt
    refine ⟨F x,tendsto_nhds_of_eventually_eq ?_⟩
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hr)] with s hs hs'
    exact congrArg F (he s hs' hs)
  bounded := (Set.finite_range F).isBounded.subset (by rintro _ ⟨t,rfl⟩; exact Set.mem_range_self _)

variable [Fintype S] [NormedSpace ℝ E]

theorem telescope_vector {a b : ℝ} (hab : a ≤ b) (F : S → E) :
    ∑ t ∈ h.jumps a b, (F (w t) - F (h.pre t)) = F (w b) - F (w a) := by
  classical
  let g (σ τ : S) : ℝ := if σ = τ then 1 else 0
  have hg (σ : S) : ∑ τ, g σ τ • F τ = F σ := by simp [g,ite_smul]
  have hu (σ τ : S) : F σ - F τ = ∑ ι, (g σ ι - g τ ι) • F ι := by
    simp only [sub_smul,sum_sub_distrib,hg]
  simp only [hu]
  rw [sum_comm]
  apply sum_congr rfl
  intro ι _
  rw [← sum_smul]
  exact congrArg (· • F ι) (h.telescope hab (fun σ => g σ ι))

def inside (T : ℝ) := (h.jumps 0 T).filter (· < T)

omit [Fintype S] in
theorem inside_mem {t : ℝ} (ht : t ∈ h.inside T) : 0 < t ∧ t < T :=
  ⟨((h.mem_jumps.mp (mem_filter.mp ht).1).1.1),(mem_filter.mp ht).2⟩

theorem partial_jumps (F : S → E) {t : ℝ} (h0 : 0 ≤ t) (ht : t < T) :
    (∑ r ∈ h.inside T, if r ≤ t then F (w r) - F (h.pre r) else 0) =
      F (w t) - F (w 0) := by
  have he : (h.inside T).filter (· ≤ t) = h.jumps 0 t := by
    ext r
    simp only [inside,mem_filter,mem_jumps]
    grind
  rw [← sum_filter,he,h.telescope_vector h0]

end JumpSystem.StepPath

theorem inside_separated {m : ℕ} {u : Fin m → ℝ} (hu : StrictMono u)
    (hi : ∀ i, 0 < u i ∧ u i < T) :
    ∃ n : ℕ, u ∈ knots T (1/(n+1)) m := by
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ᶠ n in atTop, ∀ i, u i ∈ Set.Icc (r n) (T-r n) := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [ht.eventually (ge_mem_nhds (hi i).1),
      ht.eventually (ge_mem_nhds (sub_pos.mpr (hi i).2))] with n hn hn'
    exact ⟨hn,by linarith⟩
  have h2 : ∀ᶠ n in atTop, ∀ i j, i < j → u i + r n ≤ u j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : i < j
    · filter_upwards [ht.eventually (ge_mem_nhds (sub_pos.mpr (hu he)))] with n hn _
      linarith
    exact Eventually.of_forall fun _ h => absurd h he
  exact (h1.and h2).exists

end Kawasaki
