import Kawasaki.PathLaw

/-! Collect the estimates used in §8. Both temperature regimes
supply them from the specific static bounds of §4. -/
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

namespace Equilibrium

structure FieldEstimates (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (H : Cutoff ρ) (d M ν A χ : ℝ) : Prop where
  hd : 0 < d
  hb : b < 1
  hn : Tendsto size atTop atTop
  hk : ∀ᶠ n in atTop, (K n).TranslationInvariant
  mass : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M)
  moments : extendedMoments H size K β m (fun n => (K n).gridX d b)
  wick : χ ≠ 0 → ∀ r ∈ ({2,3} : Set ℕ), StaticApproximation H size K β m
    (wickScale a d ν) d b (fun n => (K n).counterterm d b) r
  tight : ∀ s T : ℝ, 0 < s → 0 ≤ T → CTight μ (fun n => (hx n).fieldPath H d s T)
  bracket : ∀ T, 0 ≤ T → LatticeBracket μ X K β ha d b T
  drift : ∀ T, 0 ≤ T → LatticeDrift μ X K β ha ρ (wickScale a d ν) d b ν A χ T

namespace FieldEstimates
variable {F : Plane → ℝ} {g R M : ℝ}
    (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (hn : Tendsto size atTop atTop) (hd : 0 < d) (hg : 0 < g)
include h hf hn hd hg

theorem critical
    (hc : ∀ n, Equilibrium (K n) (β n) (m n) ha (1/2) (μ n) (X n))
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
    FieldEstimates hc H d M (moment2 F / (4*a*g^2)) A (d^2/(6*a)) := by
  obtain ⟨P,hP,hp⟩ := annulus_exists
  have hb : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,_,he⟩ := h.kaclog hf hn hg hd (by norm_num : (0:ℝ) < 1/2) hb hk
  have hth := critical_thermal hn hg he hβ
  have hu := sampled_critical_drift h hf hP hp hn ha hd hg hk hβ hX hV
  exact ⟨hd,hb,hn,hk.mono fun _ h' => h'.invariant,hm,hX,fun _ => hw,
    fun _ _ hs hT => ctight hc h hf hn hd hg le_rfl hb hk hX hT hs,
    fun _ hT => lattice_bracket hc h hf hP hp hn hd hg le_rfl hb hk hth hX hT,
    fun _ hT => lattice_drift hc hn hT hu (Or.inr (hw 3 (by simp)).first)⟩

theorem stable
    (hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A))
    (hX : extendedMoments H size K β m (fun n => (K n).gridX d b)) :
    FieldEstimates hx H d M (moment2 F / (4*a*g^2)) A 0 := by
  obtain ⟨P,hP,hp⟩ := annulus_exists
  have hth := stable_thermal hn hg ha hb.le hb' hβ
  have hu := sampled_stable_drift h hf hP hp hn ha hd hg hb hb' hk hβ hX
  exact ⟨hd,hb',hn,hk.mono fun _ h' => h'.invariant,hm,hX,fun h => (h rfl).elim,
    fun _ _ hs hT => ctight hx h hf hn hd hg hb.le hb' hk hX hT hs,
    fun _ hT => lattice_bracket hx h hf hP hp hn hd hg hb.le hb' hk hth hX hT,
    fun _ hT => lattice_drift hx hn hT (C := fun _ => 0) (H := H) hu (Or.inl rfl)⟩

omit h hf hn hd hg in
theorem stationary (h : FieldEstimates hx H d M ν A χ) (hl : CommonLimit hx d φ P Y)
    (hφ : Tendsto φ atTop atTop) : ∃ U V, StationarySolution P Y M a d ν A χ U V := by
  have hu {U V : WickMap H} := hl.identify (U := U) (V := V) hφ h.hn h.moments h.hd h.hb h.hk h.mass h.bracket h.drift
  by_cases he : χ = 0
  · exact ⟨0,0,hu (fun h => (h he).elim)⟩
  obtain ⟨U,hU⟩ := hl.power hφ h.hn h.moments (h.wick he 2 (by simp))
  obtain ⟨V,hV⟩ := hl.power hφ h.hn h.moments (h.wick he 3 (by simp))
  exact ⟨U,V,hu (fun _ => ⟨hU,hV⟩)⟩

end FieldEstimates
end Equilibrium
end Kawasaki
