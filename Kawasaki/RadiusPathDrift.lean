import Kawasaki.RadiusResidual
import Kawasaki.WickDrift

/-! Comparison of real-radius integrated drifts on individual paths. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki
open Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s D ν A χ : ℝ} {W : Type}

def radiusPower (H : Cutoff ρ) (s D : ℝ) (b : Bool) (j : ℝ) (v : Little H s) :=
  Chaos.powerAt H (-(1/8)) D 3 b j (coeff H s v)

theorem radiusPower_cont (H : Cutoff ρ) (s D : ℝ) (b : Bool) (j : ℝ) :
    Continuous (radiusPower H s D b j) :=
  (Chaos.powerAt_cont _ _ _ _ _ _).comp (continuous_pi (coeff_cont _ _))

def Probe.radius (p : Probe) (H : Cutoff ρ) (s D ν A χ : ℝ) (b : Bool) (j : ℝ)
    (v : Little H s) :=
  radiusDrift ρ D ν A χ p.support p.z b j (coeff H s v)

theorem Probe.radius_cont (p : Probe) (H : Cutoff ρ) (s D ν A χ : ℝ) (b : Bool) (j : ℝ) :
    Continuous (p.radius H s D ν A χ b j) := by
  have hc : Continuous (fun u => fourierT (Chaos.polynomialAt ρ D 3 b j u)) :=
    continuous_pi fun k => (fourierT_cont k).comp
      ((hermiteT_cont 3 _).comp (Chaos.project_cont _ _))
  exact ((polyPair_cont _ _).add (continuous_const.mul ((polyPair_cont _ _).comp hc))).comp
    (continuous_pi (coeff_cont H s))

theorem Probe.radius_control (p : Probe) (Y : ℝ → W → Little H s)
    (Z : ℝ → W → Little H (-(1/8))) (w : W) (ν A χ D : ℝ) (b : Bool) (j : ℝ)
    (hc : ContinuousOn (fun t => Y t w) (Ici 0))
    (hz : MemLp (fun t => Z t w) 8 (volume.restrict (Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (p.drift ν A χ Y Z t w) (integrated Y (p.radius H s D ν A χ b j) t w) ≤
      |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z) *
        ∫ r in Ioc 0 T, ‖radiusPower H s D b j (Y r w) - Z r w‖ := by
  let X := fun r => radiusPower H s D b j (Y r w)
  let B := fun r => p.radius H s D ν A χ b j (Y r w)
  let R := fun r => driftFunctional H s (-(1/8)) ν A χ p.support p.z (Y r w) (Z r w)
  let C := |χ| * pairingCost (-(1/8)) p.support (lapCoeff p.z)
  let E := fun r => χ * polyPair p.support (lapCoeff p.z) (coeff H _ (X r - Z r w))
  have he (r) : B r - R r = E r := by
    unfold B radius R
    rw [← show driftFunctional H s (-(1/8)) ν A χ p.support p.z (Y r w) (X r) =
        radiusDrift ρ D ν A χ p.support p.z b j (coeff H s (Y r w)) by
          simp only [driftFunctional,X,radiusPower,radiusDrift,Chaos.powerAt_coeff],
      driftFunctional_diff]
  have hx : MemLp X 8 (volume.restrict (Ioc 0 T)) :=
    time_cont_lp ((radiusPower_cont _ _ _ _ _).comp_continuousOn hc) T
  have hi := ((hx.sub hz).integrable (by norm_num)).norm.const_mul C
  have hu (r) : |E r| ≤ C * ‖X r - Z r w‖ := by
    unfold E C
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (polyPair_le _ _ _ _ _) (abs_nonneg _)
  have hm : AEStronglyMeasurable E (volume.restrict (Ioc 0 T)) :=
    (((polyPair_cont _ _).comp (continuous_pi (coeff_cont H _))).comp_aestronglyMeasurable
      (hx.sub hz).aestronglyMeasurable).const_mul χ
  have hiE : IntegrableOn E (Ioc 0 T) :=
    hi.mono' hm (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hu r)
  have hB : IntegrableOn B (Ioc 0 t) :=
    (((p.radius_cont H s D ν A χ b j).comp_continuousOn hc).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hR : IntegrableOn R (Ioc 0 t) := by
    have eq : R = B - E := funext fun r => by rw [Pi.sub_apply,← he,sub_sub_cancel]
    rw [eq]
    exact hB.sub (hiE.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  rw [dist_comm,Real.dist_eq,drift,integrated,intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1,← integral_sub hB hR]
  simp only [he]
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_set hiE.abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ h => Ioc_subset_Ioc le_rfl ht.2 h)).trans ?_
  rw [← integral_const_mul]
  exact integral_mono hiE.abs hi hu


end Kawasaki

