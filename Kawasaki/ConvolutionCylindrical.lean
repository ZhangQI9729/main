import Kawasaki.ConvolutionBrownian

/-! Every finite family of increments on different channels or disjoint intervals has the independent normal product law. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]

def IncrementsLaw (P : Measure Ω) (B : RealMode → ℝ → Ω → ℝ) :=
  ∀ (J : Type) [Fintype J] (i : J → RealMode) (u v : J → ℝ), (∀ k, u k ≤ v k) →
    (∀ k l, k ≠ l → i k ≠ i l ∨ Disjoint (Ioc (u k) (v k)) (Ioc (u l) (v l))) →
      MeasurePreserving (fun w k => B (i k) (v k) w - B (i k) (u k) w)
        P (normalProduct (fun k => v k-u k))

structure TwoSided (P : Measure Ω) (B : RealMode → ℝ → Ω → ℝ) : Prop where
  measurable : ∀ i t, Measurable (B i t)
  continuous : ∀ i w, Continuous fun t => B i t w
  zero : ∀ i, B i 0 = 0
  increments : IncrementsLaw P B

def Driven (ξ : Isonormal P SpaceTime) (a d : ℝ) (B : RealMode → ℝ → Ω → ℝ) :=
  ∀ i t, B i t =ᵐ[P] raw ξ a d i t

omit [IsProbabilityMeasure P] in
theorem Driven.inc (h : Driven ξ a d B) (i : RealMode) (hst : s ≤ t) :
    (fun w => B i t w-B i s w) =ᵐ[P] ξ.action (edge a d i s t) :=
  ((h i t).sub (h i s)).trans (raw_diff ξ a d i hst)

theorem Driven.increments (h : Driven ξ a d B) (ha : 0 < a) (hd : 0 < d)
    (hm : ∀ i t, Measurable (B i t)) : IncrementsLaw P B := by
  classical
  intro J _ f u v hu he
  let x k := edge a d (f k) (u k) (v k)
  have hv k := sub_nonneg.mpr (hu k)
  have hx : ∀ k l, inner ℝ (x k) (x l) = if k = l then v k-u k else 0 := by
    intro k l
    by_cases hl : k = l
    · subst l
      rw [real_inner_self_eq_norm_sq,if_pos rfl]
      exact edge_norm ha hd _ (hu k)
    rw [if_neg hl]
    exact disjoint _ _ ha hd (he k l hl)
  have hh := ae_all_iff.mpr fun k => h.inc (f k) (hu k)
  exact ⟨measurable_pi_lambda _ fun k => (hm _ _).sub (hm _ _),
    (Measure.map_congr (hh.mono fun _ hw => funext hw)).trans (finite ξ hv hx)⟩

theorem cylindrical (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) :
    ∃ B, TwoSided P B ∧ Driven ξ a d B := by
  choose B hm hc h0 he using brownian_modification ξ ha hd
  have hh : Driven ξ a d B := he
  exact ⟨B,⟨hm,hc,h0,hh.increments ha hd hm⟩,hh⟩

end Kawasaki.Convolution

