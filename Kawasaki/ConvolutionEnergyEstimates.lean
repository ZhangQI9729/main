import Kawasaki.ConvolutionStrongPowers

/-! Both critical a priori inequalities on the driving probability space, stopped at any prefix where the three negative Hölder norms are controlled. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}

theorem TwoSided.energy_estimates (hb : TwoSided P B) (H : Cutoff ρ) (M A R : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (ht : 0 < T)
    (hs : 0 < s) (hs' : s ≤ 1/8) :
    ∃ (K L : ℝ) (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum))
        (Y : Ω → Fin 3 → Paths H T) (V : Ω → Fin 3 → C(Window T,Little H (-s))),
      0 < K ∧ 0 < L ∧ StationaryConvolution P B a d hn X ∧
      (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧ Limits P H s 0 (wickScale a d ν) Z V ∧
      ∀ᵐ w ∂P, let z := viewPath (Y w 0)
        let Sol := fun p => EnhancedEquation ht.le M ν A (d^2/(6*a)) p z (Y w)
        LinearReference ht.le H M ν (noisePath ht.le (scaled B a d) w) z ∧
        (∀ j t, coeff H roughOrder (Y w j t) = coeff H (-s) (V w j t)) ∧
        (∀ p, ∃! U, Sol p U) ∧
        ∀ t : Window T, (∀ j u, u ≤ t → ‖V w j u‖ ≤ R) →
          (∀ p U, Sol p U → ‖shorten t.property.2 U‖^2 + gradTime ht.le U t +
            fourthTime ht.le ρ U t ≤ K*(1+‖U ⟨0,le_rfl,ht.le⟩‖^2)) ∧
          (∀ p q U V', Sol p U → Sol q V' → DifferenceBound t.property.1 ν L
            (shorten t.property.2 U) (shorten t.property.2 V')) := by
  have hc : 0 < d^2/(6*a) := by positivity
  obtain ⟨K,hK,hk⟩ := enhanced_bound H ht.le hn hc M A R
  obtain ⟨L,hL,hl⟩ := enhanced_difference H hn hc M A R
  obtain ⟨X,Z,Y,V,φ,hx,hz,hy,hv,hφ,he⟩ := hb.strong_powers H M A ha hd hn ht hs hs'
  refine ⟨K,L,X,Z,Y,V,hK,hL,hx,hz,hy,hv,?_⟩
  filter_upwards [he] with w hw
  refine ⟨hw.1,hw.2.1,hw.2.2.2.2,fun t hr => ?_⟩
  have hu (j) (u : Window T) (h : u ≤ t) := (hw.2.2.1 j u).trans (hr j u h)
  have hR : 0 ≤ R := (norm_nonneg _).trans (hu 0 t le_rfl)
  have hW : ‖fun j => shorten t.property.2 (Y w j)‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR).mpr fun j => (ContinuousMap.norm_le _ hR).mpr
      fun u => hu j (includeTime t.property.2 u) u.property.2
  have h := hw.2.2.2.1
  exact ⟨fun _ _ hU => hk h hφ.tendsto_atTop hU t hu,fun _ _ _ _ hU hV =>
    (hl (h.shorten_to t.property.2) hφ.tendsto_atTop hW
      (hU.shorten_to t.property.1 t.property.2) (hV.shorten_to t.property.1 t.property.2)).1⟩

end Kawasaki.Convolution

