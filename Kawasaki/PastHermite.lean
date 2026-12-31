import Kawasaki.JumpCompensationTail

/-! Kailath–Segall comparison for the full past, at any deterministic variance. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

def iterFromPast (F : Marked Ω I) (j : ℕ) (t : ℝ) (w : Ω) :=
  limUnder atBot fun a => h.iterated label F a j t w

omit [Fintype I] in
theorem square_mono (F : Marked Ω I) (a : ℝ) (w : Ω) :
    Monotone fun t => h.jumping label (jumpPower F 2) a t w :=
  fun _ _ ht => sum_le_sum_of_subset_of_nonneg ((h.regular w).jumps_subset le_rfl ht)
    (fun _ _ _ => sq_nonneg _)

omit [Fintype I] in
theorem past_powers (hc : 0 ≤ C) (hb : MarkBound F C)
    (hB : BddAbove (Set.range fun a => h.jumping label (jumpPower F 2) a T w)) (ht : t ≤ T) :
    h.sumsAt label (jumpPower F 2) t w ∧ h.sumsAt label (jumpPower F 3) t w ∧
      |h.sumFromPast label (jumpPower F 3) t w| ≤ C*h.sumFromPast label (jumpPower F 2) t w := by
  have he : BddAbove (Set.range fun a => h.jumping label (jumpPower F 2) a t w) := by
    obtain ⟨L,hL⟩ := hB
    refine ⟨L,?_⟩
    rintro _ ⟨a,rfl⟩
    exact (h.square_mono label F a w ht).trans (hL (Set.mem_range_self a))
  refine ⟨h.sums_of_bound label (fun _ _ => sq_nonneg _) he,
    h.signed_sums label he ?_ hc (fun _ _ => sq_nonneg _)⟩
  intro s i
  rw [jumpPower,jumpPower,abs_pow,pow_succ',sq_abs]
  exact mul_le_mul_of_nonneg_right (hb _ _ _) (sq_nonneg _)

variable [IsProbabilityMeasure μ] [Nonempty S]

theorem jump_hermite (hc : 0 ≤ C) (hb : MarkBound F C)
    (hf : ∀ a, PredictableMark h.past a F) (hr : ∀ a, ℓ.Runs a)
    (hB : BddAbove (Set.range fun a => h.jumping label (jumpPower F 2) a T w)) (ht : t ≤ T)
    {M : ℝ} (hM : Tendsto (fun a => h.compensated label F a t w) atBot (𝓝 M)) (V : ℝ) :
    let Q := h.sumFromPast label (jumpPower F 2) t w
    let R := h.sumFromPast label (jumpPower F 3) t w
    (∀ j : ℕ, j ≤ 3 → Tendsto (fun a => h.iterated label F a j t w)
      atBot (𝓝 (h.iterFromPast label F j t w))) ∧
    H 2 M V - h.iterFromPast label F 2 t w = Q - V ∧
    H 3 M V - h.iterFromPast label F 3 t w = 3*M*(Q - V) - 2*R ∧
    |R| ≤ C*Q := by
  intro Q R
  obtain ⟨hQ,hR,he⟩ := h.past_powers label hc hb hB ht
  have h₂ : Tendsto (fun a => h.iterated label F a 2 t w) atBot (𝓝 (M^2-Q)) := by
    apply ((hM.pow 2).sub hQ).congr'
    filter_upwards [eventually_le_atBot t] with a ha
    exact (H_two _ _).symm.trans (h.jump_square label (hf a) hb.envelope ha w)
  have h₃ : Tendsto (fun a => h.iterated label F a 3 t w) atBot (𝓝 (M^3-3*Q*M+2*R)) := by
    apply (((hM.pow 3).sub ((hQ.const_mul 3).mul hM)).add (hR.const_mul 2)).congr'
    filter_upwards [eventually_le_atBot t] with a ha
    simpa only [H_three] using h.jump_cube label hc hb (hf a) (hr a) ha w
  refine ⟨?_,?_,?_,he⟩
  · intro j hj
    unfold iterFromPast
    interval_cases j
    · simp [iterated]
      exact (tendsto_const_nhds.limUnder_eq).symm
    · simp only [iterated_one,hM.limUnder_eq]
      exact hM
    · rwa [h₂.limUnder_eq]
    · rwa [h₃.limUnder_eq]
  · rw [iterFromPast,h₂.limUnder_eq,H_two]
    ring
  rw [iterFromPast,h₃.limUnder_eq,H_three]
  ring

end Kawasaki.JumpSystem.Chain

