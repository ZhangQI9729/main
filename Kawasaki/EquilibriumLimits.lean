import Kawasaki.FieldSolution

/-! §6 th:equilibrium-limits under the displayed static estimates
e:prep0 and e:prep1. No tightness, martingale, bracket, or
regularity estimate is assumed of the limit beyond CommonLimit. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T s a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β C : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {D ν A χ : ℝ} {φ : ℕ → ℕ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : FieldVersions H W}

namespace Equilibrium.CommonLimit
variable {F : Plane → ℝ} {g R M : ℝ}
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
include h hf hn hd hg

theorem critical
    {hc : ∀ n, Equilibrium (K n) (β n) (m n) ha (1/2) (μ n) (X n)}
    (hl : CommonLimit hc d φ P Y) (hφ : Tendsto φ atTop atTop)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d (1/2)) atTop (𝓝 M))
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g (1/2) (mesh (size n))))
    (hβ : ∀ᶠ n in atTop, β n = criticalBeta (mesh (size n))
      (accel a (1/2) (mesh (size n))) (amplitude d (1/2) (mesh (size n)))
      ((K n).counterterm d (1/2)) A)
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d (1/2)))
    (hV : extendedMoments H size K β m
      (fun n => (K n).gridWick d (1/2) ((K n).counterterm d (1/2)) 3))
    (hw : ∀ r ∈ ({2,3} : Set ℕ), StaticApproximation H size K β m
      (wickScale a d (moment2 F / (4*a*g^2))) d (1/2) (fun n => (K n).counterterm d (1/2)) r) :
    ∃ U V, StationarySolution P Y M a d (moment2 F / (4*a*g^2)) A (d^2/(6*a)) U V := by
  obtain ⟨R,hR,hr⟩ := annulus_exists
  have hb : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,he⟩ := h.kaclog hf hn hg hd (by norm_num : (0:ℝ) < 1/2) hb hk
  have hth := critical_thermal hn hg he hβ
  have hu := sampled_critical_drift h hf hR hr hn ha hd hg hk hβ hX hV
  obtain ⟨U,hU⟩ := hl.power hφ hn hX (hw 2 (by simp))
  obtain ⟨V,hW⟩ := hl.power hφ hn hX (hw 3 (by simp))
  exact ⟨U,V,hl.identify hφ hn hX hd hb (hk.mono fun _ h' => h'.invariant) hm
    (fun _ hT => lattice_bracket hc h hf hR hr hn hd hg le_rfl hb hk hth hX hT)
    (fun _ hT => lattice_drift hc hn hT hu (Or.inr (hw 3 (by simp)).first))
    (fun _ => ⟨hU,hW⟩)⟩

theorem stable
    (hl : CommonLimit hx d φ P Y) (hφ : Tendsto φ atTop atTop)
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b)) :
    StationarySolution P Y M a d (moment2 F / (4*a*g^2)) A 0 0 0 := by
  obtain ⟨R,hR,hr⟩ := annulus_exists
  have hth := stable_thermal hn hg ha hb.le hb' hβ
  have hu := sampled_stable_drift h hf hR hr hn ha hd hg hb hb' hk hβ hX
  exact hl.identify hφ hn hX hd hb' (hk.mono fun _ h' => h'.invariant) hm
    (fun _ hT => lattice_bracket hx h hf hR hr hn hd hg hb.le hb' hk hth hX hT)
    (fun _ hT => lattice_drift hx hn hT (C := fun _ => 0) (H := H) hu (Or.inl rfl))
    (fun h => (h rfl).elim)

end Equilibrium.CommonLimit
end Kawasaki
