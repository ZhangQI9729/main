import Kawasaki.FieldWindow

/-! §6 p:ctight, common subsequence with compatible versions. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Equilibrium
variable {ρ F : Plane → ℝ} {H : Cutoff ρ} {g R b a d : ℝ} {ha : 0 < a}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))

def CommonLimit (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (d : ℝ) (φ : ℕ → ℕ) {W : Type} [MeasurableSpace W] (P : Measure W)
    [IsProbabilityMeasure P] (Y : FieldVersions H W) :=
  ∀ (s : ℝ) (hs : 0 < s) (T : ℝ), 0 ≤ T →
    WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n))
      (fun n => (hx (φ n)).fieldPath H d s T) P (Y.path hs T)

theorem common_limit (ht : ∀ s T : ℝ, 0 < s → 0 ≤ T →
    CTight μ (fun n => (hx n).fieldPath H d s T)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P : Measure W)
      (_ : IsProbabilityMeasure P) (Y : FieldVersions H W), StrictMono φ ∧ CommonLimit hx d φ P Y := by
  let Z (n : ℕ) (w : Ω n) : DiagonalPath H :=
    fun i => (hx n).fieldPath H d (loss i) (horizon i) w
  have hs (i n) : TopologicalSpace.IsSeparable (range fun w => Z n w i) :=
    (hx n).chain.separable_window (horizon i) _
  have ha' : ∀ z ∈ ⋃ n, range (Z n), FieldVersions.agreesAt H z := by
    intro z hz i j t u he
    obtain ⟨n,w,rfl⟩ := mem_iUnion.mp hz
    change coeff H _ (extendField H _ ((K n).gridX d b (X n t w))) =
      coeff H _ (extendField H _ ((K n).gridX d b (X n u w)))
    funext k
    rw [extendField_coeff,extendField_coeff,he]
  obtain ⟨φ,W,mW,P,hP,Y,hφ,hl,hy⟩ := path_product_limit Z hs
    (fun i => ht _ _ (loss_pos i) (horizon_pos i).le)
  let U : FieldVersions H W := ⟨Y,fun i => (hl i).limit,fun w => (hy w).2,
    fun w => FieldVersions.closure_agrees ha' (hy w).1 (hy w).2⟩
  refine ⟨φ,W,mW,P,hP,U,hφ,?_⟩
  intro s hs T hT
  obtain ⟨i,hi,he⟩ := large_window hs T
  refine (hl i).mapping (DPath.cut (lipschitz_weaken H he) hi.le)
    (fun n => (ht s T hs hT).meas (φ n)) (U.path_meas hs hT) ?_
    (ae_of_all _ (U.path_cut hs he hi.le))
    (ae_of_all _ fun w => DPath.cut_continuousAt _ _ ((hy w).2 i))
  apply Eventually.of_forall
  intro n
  apply ae_of_all
  intro w
  apply DPath.ext
  intro t
  exact (weaken_field H he ((K (φ n)).gridX d b (X (φ n) t w))).symm

theorem ctight_full (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hd : 0 < d) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b)) :
    (∀ s T : ℝ, 0 < s → 0 ≤ T → CTight μ (fun n => (hx n).fieldPath H d s T)) ∧
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P : Measure W)
      (_ : IsProbabilityMeasure P) (Y : FieldVersions H W), StrictMono φ ∧ CommonLimit hx d φ P Y := by
  have ht (s T : ℝ) (hs : 0 < s) (hT : 0 ≤ T) := ctight hx h hf hn hd hg hb hb' hk hX hT hs
  exact ⟨ht,common_limit hx ht⟩

end Kawasaki.Equilibrium
