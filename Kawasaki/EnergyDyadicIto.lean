import Kawasaki.EnergyDecisionLinear

/-! Dyadic adapted controls together with their actual sums of left-endpoint Wiener increments. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {T σ R K L t s a u : ℝ} {p q : Phase} {i : RealMode}
    {l h m : Window T} {w v : Noise T} {Q : Measure (Noise T)}
    {b b₁ b₂ : Noise T → ℝ → Phase} {S S₁ S₂ : Noise T → ℝ}
    {U U₁ U₂ : Noise T → Noise T} {j n k : ℕ}


def halfTime (l h : Window T) : Window T :=
  ⟨(l.val+h.val)/2,by constructor <;> linarith [l.property.1,h.property.1,l.property.2,h.property.2]⟩

theorem halfTime_bounds (hl : l ≤ h) : l ≤ halfTime l h ∧ halfTime l h ≤ h := by
  change l.val ≤ h.val at hl
  change l.val ≤ (l.val+h.val)/2 ∧ (l.val+h.val)/2 ≤ h.val
  constructor <;> linarith

theorem Decision.value_sparse (d : Decision Q l R) (w : Noise T) : Sparse (d.value w) :=
  d.sparse _

def Decision.itoSum (d : Decision Q l R) (σ : ℝ) (h : Window T) (w : Noise T) :=
  -score σ (d.value w) (noiseDelta l h w)

theorem Decision.itoSum_meas (d : Decision Q l R) (σ : ℝ) (h : Window T) :
    Measurable (d.itoSum σ h) :=
  (meas_index d.meas (f := fun i => score σ (d.coeff i) ∘ noiseDelta l h)
    fun i => (score_meas (d.sparse i) σ).comp (delta_meas l h)).neg

theorem rect_split (p : Phase) (ha : l ≤ m) (hb : m ≤ h) :
    rectangle l h p = rectangle l m p + rectangle m h p := by
  have hd : Disjoint (Ioc l.val m.val) (Ioc m.val h.val) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  unfold rectangle
  rw [← Ioc_union_Ioc_eq_Ioc (show l.val ≤ m.val from ha) (show m.val ≤ h.val from hb),
    indicator_union_of_disjoint hd]
  rfl

theorem Decision.itoSum_split (d : Decision Q l R) (ha : l ≤ m) (σ : ℝ) (h : Window T) :
    d.itoSum σ h = d.itoSum σ m + (d.delay ha).itoSum σ h := by
  funext w
  have he : noiseDelta l h w = noiseDelta l m w + noiseDelta m h w := by
    funext i
    simp only [noiseDelta,Pi.add_apply]
    ring
  change -score σ (d.value w) (noiseDelta l h w) =
    -score σ (d.value w) (noiseDelta l m w) + -score σ (d.value w) (noiseDelta m h w)
  rw [he,score_add (d.value_sparse w),neg_add]

inductive DyadicIto (Q : Measure (Noise T)) (σ R : ℝ) :
    ℕ → Window T → Window T → (Noise T → ℝ → Phase) → (Noise T → ℝ) → Prop
  | step {l h : Window T} (hl : l ≤ h) (d : Decision Q l R) :
    DyadicIto Q σ R 0 l h (fun w => rectangle l h (d.value w)) (d.itoSum σ h)
  | join {l h : Window T} {n : ℕ} {b₁ b₂ : Noise T → ℝ → Phase} {S₁ S₂ : Noise T → ℝ}
    (left : DyadicIto Q σ R n l (halfTime l h) b₁ S₁)
    (right : DyadicIto Q σ R n (halfTime l h) h b₂ S₂) :
    DyadicIto Q σ R (n+1) l h (b₁+b₂) (S₁+S₂)

end Kawasaki.Energy

