import Kawasaki.WickTimeWindow

/-! One continuous-path version for the sharp and smooth cutoffs, in every finite moment. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}

structure PathWick (P : Measure Ω) (H : Cutoff ρ) (s D : ℝ) (m : ℕ)
    (Z : Ω → C(Window T,Spectrum)) (F : Ω → C(Window T,Little H (-s))) : Prop where
  measurable : StronglyMeasurable F
  moments : AllLp P F
  finite : ∀ b i, AllLp P (pathCutoffs H s D m Z b i)
  convergence : ∀ b, MomentLimit P (pathCutoffs H s D m Z b) F
  radial : ∀ b y, Chaos.unitRadii y →
    (∀ i, AllLp P (fun w => pathPowerAt H (-s) D m b (y i) (Z w))) ∧
    MomentLimit P (fun i w => pathPowerAt H (-s) D m b (y i) (Z w)) F

variable {F : Ω → C(Window T,Little H (-s))}

omit [IsProbabilityMeasure P] in
theorem probability_of_moments {E : Type} [NormedAddCommGroup E] {G : ℕ → Ω → E} {Y : Ω → E}
    (hf : ∀ n, AllLp P (G n)) (hy : AllLp P Y) (h : MomentLimit P G Y) :
    TendstoInMeasure P G atTop Y := by
  have ht := ENNReal.tendsto_ofReal (h 1 le_rfl)
  simp only [ENNReal.ofReal_zero,Real.rpow_one] at ht
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun n => (hf n).integrable.aestronglyMeasurable) hy.integrable.aestronglyMeasurable ?_
  apply ht.congr
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact ofReal_integral_norm_eq_lintegral_enorm ((hf n).sub hy).integrable

omit [IsProbabilityMeasure P] in
theorem probability_of_paths {I : Type} [TopologicalSpace I] [CompactSpace I]
    {E : Type} [NormedAddCommGroup E] {G : ℕ → Ω → C(I,E)} {Y : Ω → C(I,E)}
    (hf : ∀ n, AllLp P (G n)) (hy : AllLp P Y) (h : MomentLimit P G Y) :
    TendstoInMeasure P G atTop Y :=
  probability_of_moments hf hy h

omit [IsProbabilityMeasure P] in
theorem PathWick.probability (h : PathWick P H s D m Z F) (b : Bool) :
    TendstoInMeasure P (pathCutoffs H s D m Z b) atTop F :=
  probability_of_paths (h.finite b) h.moments (h.convergence b)

omit [MeasurableSpace Ω] in
theorem pathPair_left (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (Z : Ω → C(Window T,Spectrum))
    (e : Bool) (y : ℕ → ℝ) :
    pathPair H s D m Z e y false = pathCutoffs H s D m Z false := by
  funext i w
  ext1 t
  rfl

omit [MeasurableSpace Ω] in
theorem pathPair_right (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (Z : Ω → C(Window T,Spectrum))
    (e : Bool) (y : ℕ → ℝ) :
    pathPair H s D m Z e y true = fun i w => pathPowerAt H (-s) D m e (y i) (Z w) := by
  funext i w
  ext1 t
  rfl

theorem CutoffIncrements.limit (hZ : StronglyMeasurable Z) (hz : Marginals P Z M D)
    (ht : ∀ e y, Chaos.unitRadii y → CutoffIncrements P H s D m Z L e y)
    (hT : 0 < T) (hD : 0 < D) (hm : m ≤ 4) (hs : 0 < s) : ∃ F, PathWick P H s D m Z F := by
  letI : MeasurableSpace C(Window T,Little H (-s)) := borel _
  letI : BorelSpace C(Window T,Little H (-s)) := ⟨rfl⟩
  have hn : Chaos.unitRadii Nat.cast := fun _ => ⟨le_rfl,by linarith⟩
  have hme (e y b i) := (pathPair_meas hZ H s D m e y b i).measurable
  have hf (e y hy) := CutoffIncrements.all hZ hz (ht e y hy) hT
  have hc (e y hy) := CutoffIncrements.joint hy hZ hz (ht e y hy) hT hD hm hs
  have hu := (hc false _ hn).fixed false
  obtain ⟨F,hF,u,hu',hv⟩ := borel_versions (fun _ : Unit => P) _ (hme false Nat.cast false)
    (fun _ => hu.probability (hf false _ hn false))
  have hv' := (hv ()).2
  rw [pathPair_left] at hv'
  have hl (e y hy) := (hc e y hy).transfer (hme e y) (hf e y hy) hF
    (by rw [pathPair_left]; exact hv') true
  have he (b) : pathPair H s D m Z b Nat.cast true = pathCutoffs H s D m Z b := by
    rw [pathPair_right]
    funext i w
    exact pathPowerAt_nat H (-s) D m b i (Z w)
  refine ⟨F,hF.stronglyMeasurable,
    (hu.limit (hme false Nat.cast false) (hf false _ hn false) hF hu' (hv ()).1).1,?_,?_,?_⟩
  · intro b
    rw [← he]
    exact hf b _ hn true
  · intro b
    rw [← he]
    exact hl b _ hn
  intro e y hy
  have hg := hf e y hy true
  have hi := hl e y hy
  rw [pathPair_right] at hg hi
  exact ⟨hg,hi⟩

end Kawasaki.Wick
