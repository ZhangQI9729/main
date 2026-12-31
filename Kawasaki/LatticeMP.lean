import Kawasaki.Probe

/-! The lattice hypotheses (ii) and (iii) of p:subseq-mp and the
uniform-integrability estimates that follow from the heat rates. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {ℓ : ∀ n, ((K n).gridHeat (β n) ha b).Schedule}
    {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
variable {D ν A χ : ℝ}

def LatticeDrift (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℝ → Ω n → Config (Grid (size n)))
    (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ) (ha : 0 < a)
    (ρ : Plane → ℝ) (D d b ν A χ T : ℝ) :=
  ∀ (p : Probe) (δ : ℝ), 0 < δ →
    Tendsto (fun j : ℕ × ℕ => (μ j.2).real {w | δ < peak (occupation (X j.2)
      ((K j.2).generatorError ρ D (β j.2) ha d b ν A χ p.support p.z j.1) 0) 0 T w})
      (atTop.curry atTop) (𝓝 0)

def LatticeBracket (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℝ → Ω n → Config (Grid (size n)))
    (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ) (ha : 0 < a) (d b T : ℝ) :=
  ∀ (p q : Probe) (δ : ℝ), 0 < δ →
    Tendsto (fun n => (μ n).real (discrepancy T δ
      (bracketArray (heatArray K β ha b) X (p.grid K d b) (q.grid K d b) n)
      (fun t _ => t * p.energy q a d))) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem LatticeDrift.approx (h : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    (p : Probe) (H : Cutoff ρ) (s : ℝ) :
    DriftApprox μ X (heatArray K β ha b) (observedField H s K d b) T
      (p.grid K d b) (p.cut H s D ν A χ) := by
  intro δ hδ
  apply (h p δ hδ).congr
  intro j
  rw [p.cut_eq]
  rfl

namespace Probe
variable (p q : Probe) (hx : ∀ n, Chain (ℓ n) (μ n) (X n))
    (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
include hx hd hb hn hk

theorem bracket_test (hu : LatticeBracket μ X K β ha d b T) :
    BracketTest μ X (heatArray K β ha b) T (p.grid K d b) (q.grid K d b) (p.energy q a d) := by
  obtain ⟨_,_,hf⟩ := p.rates ha hd hb hn hk β
  obtain ⟨_,_,hg⟩ := q.rates ha hd hb hn hk β
  refine ⟨fun t ht δ hδ => ?_,fun _ ht => bounded_bracket hx ht.1
    (hf.mono fun _ he x => (he x).1) (hg.mono fun _ he x => (he x).1)⟩
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ (hu p q δ hδ)
  exact fun _ => measureReal_mono (fun _ hw => ⟨t,ht,hw⟩) (measure_ne_top _ _)

theorem drift_test {W : Type} [MeasurableSpace W] {P : Measure W} {Y : ℝ → W → Little H s}
    {L : ℝ → W → ℝ} (hr : ∀ n, (ℓ n).Runs 0)
    (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    (hv : UniformProb P T (fun j => integrated Y (p.cut H s D ν A χ j)) L) :
    DriftTest μ X (heatArray K β ha b) (observedField H s K d b) P Y T
      (p.grid K d b) (p.view H s) (p.cut H s D ν A χ) L := by
  obtain ⟨_,hV,he⟩ := p.rates ha hd hb hn hk β
  exact ⟨p.view_cont _ _,p.grid_eq hn H s d b,p.cut_cont _ _ _ _ _ _,hu.approx p H s,hv,
    fun _ ht => dynkin_fourth hx hr ht.1 hV he⟩

end Probe
end Kawasaki
