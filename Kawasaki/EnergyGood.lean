import Kawasaki.EnergyChart

/-! Increasing measurable sets with uniform energy constants. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
namespace Chart
variable (G : Chart H M D ν A χ T)

def good (z : Phase) (K : ℝ) : Set (Noise T) :=
  {w | G.validKey z w ∧ ‖z‖^2 ≤ K ∧ BaseCap G.C ν A χ D T G.φ (G.raw z w) K}

theorem good_meas (z : Phase) (K : ℝ) : MeasurableSet (G.good z K) := by
  have hk : MeasurableSet { _w : Noise T | ‖z‖^2 ≤ K } := measurableSet_le measurable_const measurable_const
  refine (G.key_meas z).inter (hk.inter ?_)
  apply eventually_meas (f := fun n w => ∫ t, baseRate G.C ν A χ D (G.φ n) (G.raw z w t)
    ∂timeLaw T)
  intro n
  have hp : Measurable (G.path z) := G.path_meas.comp (measurable_const.prodMk measurable_id)
  have he : Measurable (fun q : Noise T × ℝ => G.raw z q.1 q.2) :=
    (extend_joint G.ht).comp ((hp.comp measurable_fst).prodMk measurable_snd)
  exact ((baseRate_cont H G.C ν A χ D _).measurable.comp he).stronglyMeasurable.integral_prod_right'.measurable

theorem good_mono (z : Phase) : Monotone (G.good z) :=
  fun _ _ hab _ hw => ⟨hw.1,hw.2.1.trans hab,hw.2.2.mono fun _ h => h.trans hab⟩

theorem eventual_good (h : G.validKey z w) : ∀ᶠ K : ℝ in atTop, w ∈ G.good z K := by
  obtain ⟨B,hB⟩ := (G.ready h).cap G.C A G.hn
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (‖z‖^2)] with K hk hl
  exact ⟨h,hl,hB.mono fun _ hn => hn.trans hk⟩

theorem anchor (h : w ∈ G.good z K) :
    Anchor G.C ν A χ M D T G.φ (G.raw z w) (G.cube z w) K :=
  ⟨G.dual,G.hn,G.hc,G.ht,G.seq,G.ready h.1,h.2.2,by rw [G.initial h.1]; exact h.2.1⟩

end Chart

def Adds (w u : Noise T) (b : ℝ → Phase) :=
  ∀ i (r : Window T), u i r - w i r = ∫ s, √(rate i)*b s i ∂timeLaw r

theorem Adds.zero (w : Noise T) : Adds w w 0 := by
  intro i r
  simp

theorem action_zero (t : ℝ) : action t 0 = 0 := by simp [action,accum]

theorem Chart.drive (G : Chart H M D ν A χ T) (hz : G.validKey z w)
    (hx : G.validKey x u) (h : Adds w u b) (hb : MemLp b 2 (timeLaw T))
    (hl : ‖x‖^2 ≤ L) (ha : action T b ≤ L) :
    Driven ν A χ M D T G.φ (G.raw z w) (G.cube z w) (G.raw x u) (G.cube x u) b L := by
  refine ⟨G.ready hx,?_,hb,(G.initial hx).symm ▸ hl,ha⟩
  intro i t ht
  exact (congrArg₂ (· - ·) (G.observe hx i ⟨t,ht⟩) (G.observe hz i ⟨t,ht⟩)).trans (h _ _)

theorem Chart.plain (G : Chart H M D ν A χ T) (hz : G.validKey z w)
    (hx : G.validKey x w) (hl : ‖x‖^2 ≤ L) :
    Driven ν A χ M D T G.φ (G.raw z w) (G.cube z w) (G.raw x w) (G.cube x w) 0 L :=
  G.drive hz hx (Adds.zero _) (MemLp.zero) hl (by rw [action_zero]; exact (sq_nonneg _).trans hl)

end Kawasaki.Energy

