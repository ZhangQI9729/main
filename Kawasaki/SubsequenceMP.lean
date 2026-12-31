import Kawasaki.LinearBracket

/-! §6 p:subseq-mp. Abstract finite-state criterion. Variables on
the left and right may be on different probability spaces. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T t : ℝ} {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : ∀ n, S n → E}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {hm : ∀ t, Measurable (Y t)}
    {hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)}
    {f g : ∀ n, S n → ℝ} {v u : E → ℝ} {b : ℕ → E → ℝ}
    {A D : ℝ → W → ℝ}

namespace ChainLimit
variable {c : ℝ} {b' : ℕ → E → ℝ} {A' D' : ℝ → W → ℝ}
    (hl : ChainLimit hx F P hm hc T)
    (hu : DriftTest μ X J F P Y T f v b A)
    (hd : AdaptedVersion P (naturalPast hm) T A D)
    (hu' : DriftTest μ X J F P Y T g u b' A')
    (hd' : AdaptedVersion P (naturalPast hm) T A' D')
    (hk : BracketTest μ X J T f g c)
include hl hu hd

theorem square_martingale :
    SquareMartingale P (naturalPast hm) T (fluctuation Y v D) := by
  have h0 : fluctuation Y v D 0 = 0 := by funext w; simp [fluctuation,hd.zero]
  refine ⟨h0,?_,hl.observes.martingale hl.nonneg
    (fun n => ((hx n).dynkin_martingale (f n) (hl.runs n)).1)
    (fun _ ht => hl.joint_martingale hu hd ht) h0 (fun _ ht => adapted_test hu hd ht),
    fun _ ht => (hl.joint_martingale hu hd ht).l2⟩
  filter_upwards [hd.cont] with w hw
  exact (((hu.cont.comp_continuousOn (hc w)).mono Icc_subset_Ici_self).sub
    continuousOn_const).sub hw

include hu' hd' hk in
theorem bracket :
    LinearBracket P (naturalPast hm) T (fluctuation Y v D) (fluctuation Y u D') c := by
  have hm₁ := hl.square_martingale hu hd
  have hm₂ := hl.square_martingale hu' hd'
  refine ⟨hm₁,hm₂,hl.observes.martingale hl.nonneg
    (fun n => (hx n).product_martingale (f n) (g n) (hl.runs n))
    (fun _ ht => hl.joint_corrected hu hd hu' hd' hk ht) ?_ ?_⟩
  · funext w
    simp only [corrected,hm₁.zero,Pi.zero_apply,zero_mul,sub_zero]
  intro t ht
  exact ((adapted_test hu hd ht).mul (adapted_test hu' hd' ht)).sub measurable_const

omit hd in
include hu' hk in
theorem subsequence_mp :
    ∃ D D' : ℝ → W → ℝ,
      AdaptedVersion P (naturalPast hm) T A D ∧ AdaptedVersion P (naturalPast hm) T A' D' ∧
      LinearBracket P (naturalPast hm) T (fluctuation Y v D) (fluctuation Y u D') c ∧
      LinearBracket P.completion (completedPast P (naturalPast hm)) T
        (fun t => fluctuation Y v D t ∘ project P) (fun t => fluctuation Y u D' t ∘ project P) c := by
  obtain ⟨D,hD⟩ := hl.cutoff_version hu.cuts hu.remove
  obtain ⟨D',hD'⟩ := hl.cutoff_version hu'.cuts hu'.remove
  have he := hl.bracket hu hD hu' hD' hk
  exact ⟨D,D',hD,hD',he,he.completed⟩

end ChainLimit
end Kawasaki
