import Kawasaki.ChainLimit

/-! Comparison of the exact Dynkin martingale to a path functional
with fixed drift cutoff. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki

def fluctuation {W E : Type} (Y : ℝ → W → E) (v : E → ℝ) (A : ℝ → W → ℝ) (t : ℝ) (w : W) :=
  v (Y t w) - v (Y 0 w) - A t w

variable {T t : ℝ} {E : Type} [MetricSpace E] (hT : 0 ≤ T)

def DPath.cutTest (v b : E → ℝ) (t : ℝ) (f : DPath T E) :=
  v (f (point hT t)) - v (f (point hT 0)) - timeIntegral hT b t f

theorem DPath.cutTest_cont [MeasurableSpace E] [BorelSpace E] {v b : E → ℝ}
    (hv : Continuous v) (hb : Continuous b) (ht : 0 ≤ t)
    {f : DPath T E} (hf : Continuous f.val) :
    ContinuousAt (cutTest hT v b t) f :=
  ((hv.continuousAt.comp (eval_continuousAt hf _)).sub
    (hv.continuousAt.comp (eval_continuousAt hf _))).sub (integral_continuousAt hT hb ht hf)

theorem continuousWindow_test {W : Type} {Y : ℝ → W → E}
    (hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)) (v b : E → ℝ)
    (ht : t ∈ Icc 0 T) (w : W) :
    DPath.cutTest hT v b t (continuousWindow Y hc T w) =
      fluctuation Y v (integrated Y b) t w := by
  rw [DPath.cutTest,continuousWindow_integral hc b hT ht]
  change v (Y (clipTime T t) w) - v (Y (clipTime T 0) w) - _ = _
  rw [clipTime_eq ht,clipTime_eq (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)]
  rfl

omit [MetricSpace E] in
theorem dist_fluctuation {W : Type} (Y : ℝ → W → E) (v : E → ℝ) (A B : ℝ → W → ℝ)
    (t : ℝ) (w : W) :
    dist (fluctuation Y v A t w) (fluctuation Y v B t w) = dist (A t w) (B t w) := by
  simp only [fluctuation,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]

namespace JumpSystem.Chain
variable {S B W G : Type} [Fintype S] [Fintype B] [NormedAddCommGroup G]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace W] {P : Measure W}
    {X : ℝ → W → S} (h : Chain ℓ P X)

theorem dynkin_error (F : S → G) (v b : G → ℝ) {f : S → ℝ} (he : f = v ∘ F)
    (ht : t ∈ Icc 0 T) (w : W) :
    dist (J.dynkin X f 0 t w) (DPath.cutTest hT v b t (h.window T F w)) ≤
      peak (occupation X (J.L f - b ∘ F) 0) 0 T w := by
  have hu := (h.occupation_regular (J.L f - b ∘ F) 0 T).le_peak ht w
  have hh : occupation X (J.L f - b ∘ F) 0 t w =
      occupation X (J.L f) 0 t w - occupation X (b ∘ F) 0 t w :=
    intervalIntegral.integral_sub (h.time_integrable (J.L f) _ _ _) (h.time_integrable (b ∘ F) _ _ _)
  rw [hh] at hu
  rw [dynkin_of_le ht.1,DPath.cutTest,h.window_integral F b hT ht,window_eval,window_eval]
  simp only [DPath.point,clipTime_eq ht,clipTime_eq (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)]
  have h0 (r) : f (X r w) = v (F (X r w)) := congrFun he _
  rw [← h0,← h0,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hu

end JumpSystem.Chain
end Kawasaki
