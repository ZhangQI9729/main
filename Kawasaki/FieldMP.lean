import Kawasaki.LatticeMP
import Kawasaki.WickField

/-! §6 p:subseq-mp for the sampled field. All tests use the same
adapted versions independently of their partner in each bracket. -/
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
variable {W : Type} [mW : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {D ν A χ : ℝ} {Y : ℝ → W → Little H s}
    {hm : ∀ t, Measurable (Y t)} {hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)}
    {Z : ℝ → W → Little H (-(1/8))}

def Probe.drift (p : Probe) (ν A χ : ℝ) (Y : ℝ → W → Little H s)
    (Z : ℝ → W → Little H (-(1/8))) (t : ℝ) (w : W) :=
  ∫ r in (0:ℝ)..t, driftFunctional H s (-(1/8)) ν A χ p.support p.z (Y r w) (Z r w)

def Probe.mp (p : Probe) (ν A χ : ℝ) (Y : ℝ → W → Little H s)
    (Z : ℝ → W → Little H (-(1/8))) :=
  fluctuation Y (p.view H s) (p.drift ν A χ Y Z)

def RemoveDrift (P : Measure W) (Y : ℝ → W → Little H s) (Z : ℝ → W → Little H (-(1/8)))
    (D ν A χ T : ℝ) :=
  ∀ p : Probe, UniformProb P T (fun j => integrated Y (p.cut H s D ν A χ j)) (p.drift ν A χ Y Z)

def MartingaleIdentities (P : Measure W) (𝓖 : Filtration ℝ mW) (Y : ℝ → W → Little H s)
    (Z : ℝ → W → Little H (-(1/8))) (a d ν A χ T : ℝ) :=
  ∃ M : Probe → ℝ → W → ℝ,
    (∀ p, ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M p t w = p.mp ν A χ Y Z t w) ∧
    ∀ p q, LinearBracket P 𝓖 T (M p) (M q) (p.energy q a d)

theorem MartingaleIdentities.completed {𝓖 : Filtration ℝ mW}
    (h : MartingaleIdentities P 𝓖 Y Z a d ν A χ T) :
    MartingaleIdentities P.completion (completedPast P 𝓖)
      (fun t => Y t ∘ project P) (fun t => Z t ∘ project P) a d ν A χ T := by
  obtain ⟨M,he,hb⟩ := h
  exact ⟨fun p t => M p t ∘ project P,fun p => he p,fun p q => (hb p q).completed⟩

theorem field_mp (hl : ChainLimit hx (observedField H s K d b) P hm hc T)
    (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hc' : LatticeBracket μ X K β ha d b T)
    (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    (hv : RemoveDrift P Y Z D ν A χ T) :
    MartingaleIdentities P (naturalPast hm) Y Z a d ν A χ T := by
  have ht (p : Probe) := p.drift_test (hx := hx) hd hb hn hk hl.runs hu (hv p)
  choose L hL using fun p => hl.cutoff_version (ht p).cuts (hv p)
  refine ⟨fun p => fluctuation Y (p.view H s) (L p),?_,fun p q =>
    hl.bracket (ht p) (hL p) (ht q) (hL q) (p.bracket_test (hx := hx) q hd hb hn hk hc')⟩
  intro p
  filter_upwards [(hL p).equal] with w hw t htm
  rw [Probe.mp,fluctuation,fluctuation,hw t htm]

theorem field_mp_completed (hl : ChainLimit hx (observedField H s K d b) P hm hc T)
    (hd : 0 < d) (hb : b < 1) (hn : Tendsto size atTop atTop)
    (hk : ∀ᶠ n in atTop, (K n).TranslationInvariant)
    (hc' : LatticeBracket μ X K β ha d b T)
    (hu : LatticeDrift μ X K β ha ρ D d b ν A χ T)
    (hv : RemoveDrift P Y Z D ν A χ T) :
    MartingaleIdentities P.completion (completedPast P (naturalPast hm))
      (fun t => Y t ∘ project P) (fun t => Z t ∘ project P) a d ν A χ T :=
  (field_mp hl hd hb hn hk hc' hu hv).completed

end Kawasaki
