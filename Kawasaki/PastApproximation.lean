import Kawasaki.PastMass

/-! Uniform convergence of truncated ordered integrals in degrees one through three on the common two-sided chain. -/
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

theorem form_splits (hu : centerVec u ∈ bandBox N) (T : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    let M := terminalM K β Q θ δ X u T
    let F := rowMark Ω K Q θ δ u T
    let S := h.sumFromPast exchangeMark (jumpPower F 2)
    let U := h.sumFromPast exchangeMark (jumpPower F 3)
    ∀ᵐ w ∂μ, (∀ t ≤ T, h.iterFromPast exchangeMark F j t w = jumpForm j (M t w) (S t w) (U t w)) ∧
      (∀ a ≤ T, ∀ t ≤ T, h.iterated exchangeMark F a j t w =
        jumpForm j (M t w - M (min a t) w) (S t w - S (min a t) w) (U t w - U (min a t) w)) := by
  intro M F S U
  have hr : 0 ≤ 4*(B*δ) := by have := k.hB; have := k.hd; positivity
  have hb := k.row_amplitude Ω hu T
  have hs := Kac.aux_runs K β hQ m hm hp
  have hm := row_pred k.invariant h.past Q θ δ u T
  filter_upwards [(row_power_sum h k u T 2 (.inl rfl)).1,(row_power_sum h k u T 3 (.inr rfl)).1,
    terminal_integral h k u T,terminal_splits h k u T] with w hS hU hw hy
  refine ⟨fun t ht => h.past_form exchangeMark hr hb hm hs hj hj' hS hU ht (hw t ht),?_⟩
  intro a ha t ht
  rw [h.finite_form exchangeMark hr hb (hm a) (hs a) hj hj' t w]
  rcases le_total a t with hat|hat
  · rw [min_eq_left hat,hy a ha t ⟨hat,ht⟩]
    unfold S U
    rw [h.sum_increment exchangeMark hS hat ht,h.sum_increment exchangeMark hU hat ht,
      add_sub_cancel_left,add_sub_cancel_left]
  rw [min_eq_right hat,h.compensated_before exchangeMark _ hat,Pi.zero_apply,
    h.jumping_before exchangeMark _ hat,h.jumping_before exchangeMark _ hat,
    sub_self,sub_self,sub_self]

theorem iterated_uniform (hu : centerVec u ∈ bandBox N) (T : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    let F := rowMark Ω K Q θ δ u T
    UniformPast μ T (fun a => h.iterated exchangeMark F a j) (h.iterFromPast exchangeMark F j) := by
  intro F
  let M := terminalM K β Q θ δ X u T
  let S := h.sumFromPast exchangeMark (jumpPower F 2)
  let U := h.sumFromPast exchangeMark (jumpPower F 3)
  let A := pastMass h θ δ u T
  obtain ⟨hi,he⟩ := past_mass h k hu T
  have hB : AllLp μ (fun w => 2*(1+A T w)) :=
    (AllLp.const (2:ℝ)).mul ((AllLp.const (1:ℝ)).add hi)
  refine ⟨_,((AllLp.const (11:ℝ)).mul hi).mul (hB.npow 2),?_⟩
  filter_upwards [he,form_splits h k hu T hj hj',(row_power_sum h k u T 2 (.inl rfl)).1,
    (row_power_sum h k u T 3 (.inr rfl)).1] with w hw hF hS hU
  let L := 2*(1+A T w)
  have hl := (hw.2 T le_rfl).1
  have hL : 1 ≤ L := by unfold L; linarith
  constructor
  · have hv := (terminal_zero h k u T w).prodMk_nhds ((h.sum_vanish exchangeMark hS).prodMk_nhds
      (h.sum_vanish exchangeMark hU))
    have hh := ((form_cont hj').tendsto _).comp hv
    simp only [form_zero hj hj'] at hh
    apply hh.congr'
    filter_upwards [eventually_le_atBot T] with t ht
    exact (hF.1 t ht).symm
  refine ⟨fun a => 11*A a w*L^2,?_,fun a ha =>
    ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw.2 a ha).2.1
      (by norm_num : (0:ℝ) ≤ 11)) (sq_nonneg L),fun t ht => ?_⟩⟩
  · simpa only [mul_zero,zero_mul] using (hw.1.const_mul 11).mul_const (L^2)
  rw [hF.2 a ha t ht,hF.1 t ht]
  obtain ⟨hM,hS',_⟩ := (hw.2 T le_rfl).2.2 t ht
  obtain ⟨hd,hd',hd''⟩ := (hw.2 a ha).2.2 (min a t) (min_le_left _ _)
  have he' := (hw.2 a ha).2.1
  change |M t w| ≤ A T w at hM
  change |S t w| ≤ A T w at hS'
  change |M (min a t) w| ≤ A a w at hd
  refine form_gap hj hj' hL ?_ ?_ ?_ ?_ ?_ ?_
  · apply (abs_sub _ _).trans; unfold L; linarith
  · unfold L; linarith
  · unfold L; linarith
  · rwa [sub_right_comm,sub_self,zero_sub,abs_neg]
  · rw [sub_right_comm,sub_self,zero_sub,abs_neg]; exact hd'
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]; exact hd''

end Kawasaki.Auxiliary

