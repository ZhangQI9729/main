import Kawasaki.SliceConvergence

/-! One deterministic subsequence works for both solutions, both
powers and almost every time. The solutions may live on unrelated spaces. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
variable {W W' : Type} [m : MeasurableSpace W] [m' : MeasurableSpace W']
    {P : Measure W} {P' : Measure W'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : FieldVersions H W} {Y' : FieldVersions H W'} {U V U' V' : WickMap H}
    {T M d : ℝ} {φ : ℕ → ℕ} {r : ℕ}

abbrev Rough (H : Cutoff ρ) := Little H (-(1/8))
abbrev timeLaw (T : ℝ) := volume.restrict (Ioc 0 T)

def AtPoint (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (x : Little H (-1)) (u v : Rough H) :=
  Tendsto (fun n => wickField H (-1) (-(1/8)) D 2 (φ n) x) atTop (𝓝 u) ∧
  Tendsto (fun n => wickField H (-1) (-(1/8)) D 3 (φ n) x) atTop (𝓝 v)

def Converges (P : Measure W) (Y : FieldVersions H W) (U V : WickMap H)
    (T D : ℝ) (φ : ℕ → ℕ) :=
  ∀ᵐ w ∂P, ∀ᵐ t ∂timeLaw T, AtPoint H D φ (Y.base (w,t)) (U (Y.base (w,t))) (V (Y.base (w,t)))

omit [IsProbabilityMeasure P] in
theorem Converges.sub (h : Converges P Y U V T D φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Converges P Y U V T D (φ ∘ ψ) := by
  filter_upwards [h] with w hw
  filter_upwards [hw] with t ht
  exact ⟨ht.1.comp hψ.tendsto_atTop,ht.2.comp hψ.tendsto_atTop⟩

theorem refine_wick (h : FieldSolution P Y M a d ν A χ U V)
    (hc : χ ≠ 0) (ht : 0 ≤ T) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Converges P Y U V T (wickScale a d ν) (φ ∘ ψ) := by
  obtain ⟨hm,hn,hu,hv⟩ := h.wick hc
  obtain ⟨u,hu',hU⟩ := ((wick_product_limit hm hu ht).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv',hV⟩ := ((wick_product_limit hn hv ht).comp
    (hφ.comp hu').tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu'.comp hv',?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hU,Measure.ae_ae_of_ae_prod hV] with w hw hw'
  filter_upwards [hw,hw'] with t hr hr'
  exact ⟨hr.comp hv'.tendsto_atTop,hr'⟩

theorem common_wick (h : FieldSolution P Y M a d ν A χ U V)
    (h' : FieldSolution P' Y' M a d ν A χ U' V') (hc : χ ≠ 0) (ht : 0 ≤ T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Converges P Y U V T (wickScale a d ν) φ ∧
      Converges P' Y' U' V' T (wickScale a d ν) φ := by
  obtain ⟨u,hu,h₁⟩ := refine_wick h hc ht strictMono_id
  obtain ⟨v,hv,h₂⟩ := refine_wick h' hc ht hu
  exact ⟨u ∘ v,hu.comp hv,h₁.sub hv,h₂⟩

def version (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) (x : Little H (-1)) :=
  limUnder atTop (fun n => wickField H (-1) (-(1/8)) D r (φ n) x)

theorem limit_meas {X F : Type} [MeasurableSpace X] [MetricSpace F]
    [MeasurableSpace F] [BorelSpace F] [Nonempty F] [CompleteSpace F]
    [SecondCountableTopology F] {f : ℕ → X → F} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => limUnder atTop (fun n => f n x)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := f)
    (fun n => (hf n).stronglyMeasurable)).measurable

theorem version_meas (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (r : ℕ) :
    Measurable (version H D φ r) :=
  limit_meas (f := fun n => wickField H (-1) (-(1/8)) D r (φ n))
    (fun _ => (wickField_cont _ _ _ _ _ _).measurable)

end Kawasaki.Comparison

