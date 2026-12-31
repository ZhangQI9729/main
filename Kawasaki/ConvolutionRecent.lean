import Kawasaki.ConvolutionTruncation

/-! Sobolev coordinates of the stochastic integral on a finite past interval. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {Z : Ω → C(Window T,Spectrum)} {m p n : ℕ}
open scoped ComplexConjugate
variable {V : Ω → ℝ → RealMode → ℝ} {Y : ℝ → Ω → FourierL2} {u : ℝ} {k : Frequency}

theorem assemble_change (hut : u ≤ t) {x y z : RealMode → ℝ}
    (he : ∀ i, z i = x i - exp (-(OU.damping ν 0 i*(t-u))) * y i) (k : Frequency) :
    assemble 0 z k = assemble 0 x k - (attenuation ν (t-u) k:ℂ) * assemble 0 y k := by
  have hp (k : HalfWave) :
      pairValue z k = pairValue x k - (attenuation ν (t-u) k.val:ℂ)*pairValue y k := by
    simp only [pairValue,he,attenuation,if_neg k.nonzero,OU.damping,rate,sub_zero,
      max_eq_left (sub_nonneg.mpr hut),Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_mul,
      show omega k.val * (ν * omega k.val) = ν * omega k.val ^ 2 by ring]
    ring
  rcases frequency_cases k with rfl|hk|hk
  · simp [assemble_zero]
  · simp only [assemble_pos _ _ ⟨k,hk⟩]
    exact hp ⟨_,hk⟩
  · have hn (v : RealMode → ℝ) : assemble 0 v k = conj (pairValue v ⟨-k,hk⟩) := by
      simpa only [neg_neg] using assemble_neg 0 v ⟨-k,hk⟩
    simp only [hn,hp,map_sub,map_mul,Complex.conj_ofReal]
    simp [attenuation,omega_len]

def finiteField (hν : 0 < ν) (Y : ℝ → Ω → FourierL2) (u t : ℝ) (w : Ω) :=
  Y t w - tail hν (t-u) (Y u w)

omit [IsProbabilityMeasure P] in
theorem Spatial.finite_modes (h : Spatial P (fun w t => process ξ a d hν t w) s Y) (hut : u ≤ t) :
    ∀ᵐ w ∂P, (finiteField hν Y u t w : Spectrum) =
      sobScaled (-s) (assemble 0 (fun i => ξ.action (recent a d hν u t i) w)) := by
  filter_upwards [h.modes t,h.modes u,recent_process ξ a d hν u t] with w ht hu he
  funext k
  change Y t w k - (attenuation ν (t-u) k:ℂ)*Y u w k = _
  rw [ht,hu,sobScaled,sobScaled,sobScaled,assemble_change hut he]
  ring

omit [IsProbabilityMeasure P] in
theorem Spatial.finite_lp (h : Spatial P V s Y) (hν : 0 < ν) (u t : ℝ) : AllLp P (finiteField hν Y u t) :=
  (h.lp t).sub ((h.lp u).mono
    ((tail_cont hν (t-u)).comp_aestronglyMeasurable (h.lp u 2 (by norm_num)).aestronglyMeasurable)
    (tail_norm hν (t-u) <| Y u ·))

end Kawasaki.Convolution

