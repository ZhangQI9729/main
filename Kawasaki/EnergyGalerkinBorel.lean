import Kawasaki.EnergyGalerkinUniqueness
import Kawasaki.EnergyGalerkinExistence
import Kawasaki.EnergyDecoder

/-! The unshifted finite dynamics are Borel in the initial point and driving increments. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

def galGraph (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ) :=
  {a : (Phase × Noise T) × Trajectory T | Galerkin ht ρ D M ν A χ n a.1.1 a.1.2 a.2}

theorem galClosed (ht : 0 ≤ T) (H : Cutoff ρ) (D M ν A χ : ℝ) (hn : 0 < n) :
    IsClosed (galGraph ht ρ D M ν A χ n) := by
  have eq : galGraph ht ρ D M ν A χ n =
      {a : (Phase × Noise T) × Trajectory T | ∀ r, InBand n (a.2 r)} ∩
      {a | a.2 ⟨0,le_rfl,ht⟩ = diskPhase n a.1.1} ∩
      {a | ∀ i ∈ cut n, ∀ r : Window T, weakNoise ht ν A 0 i r a.2 0 +
        χ*rate i*(∫ t, sharpCube ρ D M n i (unfoldPath ht a.2 t) ∂timeLaw r) = a.1.2 i r} := by
    ext a
    exact ⟨fun h => ⟨⟨h.band,h.start⟩,h.equation⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [eq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [InBand,setOf_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((phase_eval i).comp ((continuous_eval_const r).comp continuous_snd))
        continuous_const
  · exact isClosed_eq ((continuous_eval_const _).comp continuous_snd)
      ((diskPhase_cont _).comp continuous_fst.fst)
  · simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun r =>
      isClosed_eq (((weakNoise_cont ht ν A 0 i r).comp
        (continuous_snd.prodMk continuous_const)).add (continuous_const.mul
          ((integrate_cont ht (sharpCube_cont H hn D M i) r).comp continuous_snd)))
            ((continuous_eval_const r).comp ((continuous_apply i).comp continuous_fst.snd))

theorem gal_inj (ht : 0 ≤ T) (H : Cutoff ρ) (D M A : ℝ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) :
    InjOn Prod.fst (galGraph ht ρ D M ν A χ n) := by
  rintro ⟨⟨p,w⟩,X⟩ hx ⟨a,Y⟩ hy (he : (p,w) = a)
  subst a
  exact Prod.ext rfl (Galerkin.unique hx hy H hn hν hc)

def diskRun (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ)
    (p : Phase) (w : Noise T) := (undo Prod.fst (galGraph ht ρ D M ν A χ n) (p,w)).2

theorem diskRun_meas (ht : 0 ≤ T) (H : Cutoff ρ) (D M A : ℝ)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) :
    Measurable (Function.uncurry (diskRun ht ρ D M ν A χ n)) :=
  letI : StandardBorelSpace (Phase × Noise T) := StandardBorelSpace.prod
  (undo_meas (galClosed ht H D M ν A χ hn).measurableSet measurable_fst
    (gal_inj ht H D M A hn hν hc)).snd

theorem Galerkin.run_eq (hx : Galerkin ht ρ D M ν A χ n p w X)
    (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) :
    diskRun ht ρ D M ν A χ n p w = X :=
  congrArg Prod.snd (undo_on (gal_inj ht H D M A hn hν hc) (x := ((p,w),X)) hx)

theorem LinearReference.diskRun_solution (hz : LinearReference ht H M ν w Z)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D A : ℝ) (p : Phase) :
    Galerkin ht ρ D M ν A χ n p w (diskRun ht ρ D M ν A χ n p w) := by
  obtain ⟨X,hx,_⟩ := hz.galerkin_exists hn hν hc D A p
  rwa [hx.run_eq H hn hν hc]

end Kawasaki.Energy

