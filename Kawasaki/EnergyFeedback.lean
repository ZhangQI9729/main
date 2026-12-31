import Kawasaki.EnergyChoice

/-! Construction of a finite adaptive schedule with prescribed accuracy. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {M D₀ ν A χ : ℝ} {x y z : Phase}
  {G₀ : Chart H M D₀ ν A χ T} {N : Net} {S : Schedule Q σ R l}
variable {k : ℝ → ℝ} {ε : ℝ} {n m j : ℕ}

namespace Chart
variable (G : Chart H M D₀ ν A χ T)

def atReal (x : Phase) (w : Noise T) (s : ℝ) := loc (G.raw x w s)

theorem atReal_cont (x : Phase) (w : Noise T) : Continuous (G.atReal x w) :=
  (loc_cont H).comp (extend_cont _ _)

theorem causal_at (hw : G.validKey x w) (hv : G.validKey x v) (hs : SameBefore l w v)
    (ht : t ∈ Icc 0 l.val) : G.atReal x w t = G.atReal x v t := by
  let u : Window T := ⟨t,ht.1,ht.2.trans l.property.2⟩
  have he := G.causal hw hv (hs.earlier (show u ≤ l from ht.2))
  rw [trace_eq,trace_eq] at he
  exact he

def Feedback (S : Schedule Q σ R l) (x y : Phase) (k : ℝ → ℝ) (ε : ℝ) (w : Noise T) :=
  ∀ t ∈ Ioc 0 l.val, ∃ r ∈ Icc 0 t, t-r ≤ ε ∧
    ‖S.control w t - clip R (k r • (G.atReal x w r - G.atReal y (S.apply w) r))‖ ≤ ε

variable [IsProbabilityMeasure Q] (hQ : Wiener T σ Q) (hσ : 0 < σ)
    (hx : ∀ᵐ w ∂Q, G.validKey x w) (hy : ∀ᵐ w ∂Q, G.validKey y w) (hR : 0 < R)
include hQ hσ hx hy hR

omit [IsProbabilityMeasure Q] in
theorem feedback_step (k : ℝ → ℝ) (n : ℕ) (hl : l ≤ h) (he : h.val-l.val ≤ mesh n)
    (hs : ∀ᵐ w ∂Q, G.Feedback S x y k (2*mesh n) w) :
    ∃ S' : Schedule Q σ R h, ∀ᵐ w ∂Q, G.Feedback S' x y k (2*mesh n) w := by
  let d := choosePulse hR n _ (G.target_meas S x y k) (G.target_past S hQ hσ hx hy k)
  let S' := S.next d hQ hσ hl
  refine ⟨S',?_⟩
  filter_upwards [hs,S.valid hy,S'.valid hy] with w hw h₁ h₂ t ht
  have hg {r : ℝ} := G.causal_at (t := r) h₁ h₂ (S.same d hQ hσ hl w)
  rcases le_or_gt t l.val with hu|hu
  · obtain ⟨r,hr,hr',hp⟩ := hw t ⟨ht.1,hu⟩
    refine ⟨r,hr,hr',?_⟩
    rw [← hg (r := r) ⟨hr.1,hr.2.trans hu⟩]
    exact (S.old d hQ hσ hl w hu).symm ▸ hp
  refine ⟨l.val,⟨l.property.1,hu.le⟩,by linarith [ht.2,mesh_pos n],?_⟩
  rw [← hg (right_mem_Icc.mpr l.property.1)]
  have hp := chosen_error hR n _ (G.target_meas S x y k) (G.target_past S hQ hσ hx hy k) w
  rw [target,trace_eq,trace_eq] at hp
  rw [show S'.control w t = d.value w from S.current d hQ hσ hl w ⟨hu,ht.2⟩]
  exact hp

theorem feedback_to (k : ℝ → ℝ) (n j : ℕ) (l : Window T) (hl : l.val ≤ j*mesh n) :
    ∃ S : Schedule Q σ R l, ∀ᵐ w ∂Q, G.Feedback S x y k (2*mesh n) w := by
  induction j generalizing l with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hl
    have he : l = (⟨0,le_rfl,G.ht⟩ : Window T) := Subtype.ext (le_antisymm hl l.property.1)
    subst l
    exact ⟨Schedule.empty Q σ G.ht hR.le,ae_of_all _ fun _ _ ht => (ht.1.not_ge ht.2).elim⟩
  | succ j ih =>
    have ha := mesh_pos n
    let r : Window T := ⟨max 0 (l.val-mesh n),le_max_left _ _,
      max_le G.ht (by linarith [l.property.2])⟩
    have hr : r ≤ l := max_le l.property.1 (sub_le_self _ ha.le)
    obtain ⟨S,hS⟩ := ih r (max_le (by positivity) (by push_cast at hl; linarith))
    exact G.feedback_step hQ hσ hx hy hR k n hr (by
      change l.val - max 0 (l.val-mesh n) ≤ mesh n
      linarith [le_max_right (0:ℝ) (l.val-mesh n)]) hS

theorem feedback (k : ℝ → ℝ) (n : ℕ) :
    ∃ S : Schedule Q σ R ⟨T,G.ht,le_rfl⟩, ∀ᵐ w ∂Q, G.Feedback S x y k (2*mesh n) w := by
  obtain ⟨j,hj⟩ := exists_nat_gt (T / mesh n)
  exact G.feedback_to hQ hσ hx hy hR k n j _ ((div_lt_iff₀ (mesh_pos n)).mp hj).le

end Chart

end Kawasaki.Energy

