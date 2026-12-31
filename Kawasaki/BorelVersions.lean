import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

/-! §2, lem:borel-versions. A diagonal subsequence for a countable family of laws. -/
open MeasureTheory Filter
open scoped Topology ENNReal
namespace Kawasaki

variable {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E]

/-- The two indices are independent. No candidate limit is in this definition. -/
def CauchyInProbability (μ : Measure Ω) (f : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    μ {x | ε ≤ dist (f m x) (f n x)} ≤ δ

theorem CauchyInProbability.of_subseq {μ : Measure Ω} {f : ℕ → Ω → E} {g : Ω → E}
    {u : ℕ → ℕ} (hc : CauchyInProbability μ f) (hu : StrictMono u)
    (hlt : TendstoInMeasure μ (fun n => f (u n)) atTop g) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist] at hlt ⊢
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hd : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by simp)
  have he : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := hc (ε / 2) he (δ / 2) hd
  obtain ⟨M, hM⟩ := (ENNReal.tendsto_atTop_zero.mp (hlt _ he)) _ hd
  let k := max N M
  refine ⟨N, fun n hn => ?_⟩
  have hk : N ≤ u k := (le_max_left N M).trans (hu.id_le k)
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (hN n hn _ hk) (hM k (le_max_right _ _))).trans (ENNReal.add_halves δ).le))
  intro x hx
  simp only [Set.mem_setOf, Set.mem_union] at hx ⊢
  by_contra! h
  linarith [dist_triangle (f n x) (f (u k) x) (g x), h.1, h.2]

variable {ι : Type*} [Countable ι]

private theorem common_subsequence (μ : ι → Measure Ω) (f : ℕ → Ω → E)
    (hc : ∀ i, CauchyInProbability (μ i) f) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, ∀ᵐ x ∂μ i, CauchySeq (fun n => f (u n) x) := by
  obtain ⟨code, hinj⟩ := exists_injective_nat ι
  let P (j k : ℕ) := ∀ i ∈ code ⁻¹' Set.Iic j, ∀ l ≥ k,
    μ i {x | (1/2 : ℝ)^j ≤ dist (f k x) (f l x)} ≤ (2 : ℝ≥0∞)⁻¹ ^ j
  have hP (j) : ∀ᶠ k in atTop, P j k := by
    have hf : (code ⁻¹' Set.Iic j).Finite := (Set.finite_Iic j).preimage hinj.injOn
    apply (eventually_all_finite hf).mpr
    intro i _
    obtain ⟨N, hN⟩ := hc i ((1/2 : ℝ)^j) (by positivity) ((2 : ℝ≥0∞)⁻¹ ^ j)
      (pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp)))
    filter_upwards [eventually_ge_atTop N] with k hk
    exact fun l hl => hN k hk l (hk.trans hl)
  obtain ⟨u, hu, hstep⟩ := extraction_forall_of_eventually hP
  refine ⟨u, hu, fun i => ?_⟩
  let S (j : ℕ) := {x | code i ≤ j ∧ (1/2 : ℝ)^j ≤ dist (f (u j) x) (f (u (j+1)) x)}
  have hb (j : ℕ) : μ i (S j) ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
    by_cases hij : code i ≤ j
    · exact (measure_mono (fun _ hx => hx.2)).trans (hstep j i hij _ (hu.monotone j.le_succ))
    · simp [S, hij]
  have hs : (∑' j, μ i (S j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  filter_upwards [ae_eventually_notMem hs] with x hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.and (eventually_ge_atTop (code i)))
  apply (cauchySeq_shift N).mp
  apply cauchySeq_of_le_geometric (1/2) ((1/2)^N) (by norm_num)
  intro n
  obtain ⟨hout,hj⟩ := hN (n+N) (Nat.le_add_left _ _)
  have hd : dist (f (u (n+N)) x) (f (u (n+N+1)) x) < (1/2 : ℝ)^(n+N) :=
    lt_of_not_ge fun h => hout ⟨hj, h⟩
  simpa only [Nat.add_right_comm n 1 N, pow_add, mul_comm] using hd.le

/-- The common version in the paper, valid even for a general measurable source and
any nonempty complete separable metric target. -/
theorem borel_versions [CompleteSpace E] [SecondCountableTopology E] [Nonempty E]
    [MeasurableSpace E] [BorelSpace E] (μ : ι → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    (f : ℕ → Ω → E) (hf : ∀ n, Measurable (f n)) (hc : ∀ i, CauchyInProbability (μ i) f) :
    ∃ g : Ω → E, Measurable g ∧ ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i,
      (∀ᵐ x ∂μ i, Tendsto (fun n => f (u n) x) atTop (𝓝 (g x))) ∧
      TendstoInMeasure (μ i) f atTop g := by
  obtain ⟨u, hu, has⟩ := common_subsequence μ f hc
  let g (x : Ω) := limUnder atTop (fun n => f (u n) x)
  have hg : Measurable g :=
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n => f (u n))
      (fun n => (hf (u n)).stronglyMeasurable)).measurable
  refine ⟨g, hg, u, hu, fun i => ?_⟩
  have h : ∀ᵐ x ∂μ i, Tendsto (fun n => f (u n) x) atTop (𝓝 (g x)) := by
    filter_upwards [has i] with x hx
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx
    unfold g
    rwa [hy.limUnder_eq]
  exact ⟨h, (hc i).of_subseq hu
    (tendstoInMeasure_of_tendsto_ae (fun n => (hf (u n)).aestronglyMeasurable) h)⟩

end Kawasaki
