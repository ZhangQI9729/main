import Kawasaki.TimeSlots

/-! The fourth moment is sufficient for the ordinary modulus of a
fixed observable. The bound is in outer probability. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem

theorem lzCost_pos {p : ℝ} (hp : 2 ≤ p) : 0 < lzCost p := by
  have := maximalCost_pos hp
  unfold lzCost
  positivity

def oscBound (T r V U h : ℝ) :=
  (T+1)*lzCost 4*((2*V)^2*h + 2*V*U^2)/(r/2)^4

namespace Kac
variable {I B Ω : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β α T r V U h : ℝ} {hα : 0 < α} {m : ℤ}
    {e : B → I × I} {hm : |m| ≤ (Fintype.card I : ℤ)}
    {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}

theorem heat_osc (hx : Chain (k.heatStationary β e hα m hm hp) μ X)
    (hT : 0 ≤ T) (hh : 0 < h) (hh' : h ≤ 1) (hr : 0 < r) (hv : 0 ≤ V) (hu : 0 ≤ U)
    {f : Config I → ℝ} (hf : k.HeatBounds β e hα m f V U) :
    μ.real (oscEvent (fun t w => f (X t w)) T h r) ≤ oscBound T r V U h := by
  let A (j : ℕ) := peak (increment X f (j*h)) (j*h) (j*h+2*h)
  have ha (j : ℕ) : j*h ≤ j*h+2*h := by linarith
  let C := lzCost 4 * ((2*h*V)^2 + 2*h*V*U^2)
  have hc : 0 ≤ C := by have := lzCost_pos (by norm_num : (2:ℝ) ≤ 4); unfold C; positivity
  have hs (j : ℕ) : (∫ w, A j w ^ (4:ℝ) ∂μ) ≤ C := by
    apply (heat_increments hx (ha j) (by norm_num : (2:ℝ) ≤ 4) hv hu hf).trans
    rw [add_sub_cancel_left,show (4:ℝ)/2=2 by norm_num,show (4:ℝ)-2=2 by norm_num,
      Real.rpow_two,Real.rpow_two]
  have hu' (j : ℕ) (_ : j ∈ slots T h) : μ.real {w | r/2 ≤ A j w} ≤ C/(r/2)^4 := by
    simpa only [Real.rpow_ofNat] using markov_power (half_pos hr) (by norm_num : (0:ℝ) ≤ 4)
      ((hx.increment_regular f _ _).nonneg (ha j)) (hx.increment_peak_int f (ha j) (by norm_num))
      (hs j)
  refine le_trans (finite_union_bound (slots T h) (fun j => {w | r/2 ≤ A j w}) ?_ hu') ?_
  · rintro w ⟨t,ht,s,hs,hd,he⟩
    obtain ⟨j,hj,ht',hs'⟩ := slot_pair hh ht hs hd
    refine ⟨j,hj,?_⟩
    have h1 := (hx.increment_regular f _ _).le_peak ht' w
    have h2 := (hx.increment_regular f _ _).le_peak hs' w
    rw [Real.dist_eq] at he
    have h3 := abs_sub_le (f (X t w)) (f (X (j*h) w)) (f (X s w))
    rw [abs_sub_comm (f (X (j*h) w)) (f (X s w))] at h3
    change r/2 ≤ peak (increment X f (j*h)) (j*h) (j*h+2*h) w
    unfold increment at *
    linarith
  apply (mul_le_mul_of_nonneg_right (slots_card hT hh hh') (by positivity : 0 ≤ C/(r/2)^4)).trans
  unfold C oscBound
  exact le_of_eq (by field_simp)

end Kac

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {Y : ∀ n, ℝ → Ω n → ℝ} {T V : ℝ} {U : ℕ → ℝ}

theorem modulus_of_osc (hu : Tendsto U atTop (𝓝 0))
    (he : ∀ r h : ℝ, 0 < r → 0 < h → h ≤ 1 →
      ∀ᶠ n in atTop, (μ n).real (oscEvent (Y n) T h r) ≤ oscBound T r V (U n) h) :
    Modulus μ Y T := by
  intro r hr η hη
  have hv : Tendsto (fun h => oscBound T r V 0 h) (𝓝[>] 0) (𝓝 0) := by
    have hz : oscBound T r V 0 0 = 0 := by simp [oscBound]
    have ht : Tendsto (fun h => oscBound T r V 0 h) (𝓝[>] 0) (𝓝 (oscBound T r V 0 0)) :=
      (show Continuous (fun h => oscBound T r V 0 h) by unfold oscBound; fun_prop).continuousWithinAt
    rwa [hz] at ht
  have hd : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 ∧ oscBound T r V 0 h < η := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
      hv.eventually (gt_mem_nhds hη)] with h hh h1 hb
    exact ⟨hh,h1,hb⟩
  obtain ⟨h,hh,h1,hb⟩ := hd.exists
  have hl : Tendsto (fun n => oscBound T r V (U n) h) atTop (𝓝 (oscBound T r V 0 h)) :=
    (show Continuous (fun x => oscBound T r V x h) by unfold oscBound; fun_prop).continuousAt.tendsto.comp hu
  exact ⟨h,hh,(he r h hr hh h1).and (hl.eventually (ge_mem_nhds hb)) |>.mono
    fun n hn => hn.1.trans hn.2⟩

end Kawasaki
