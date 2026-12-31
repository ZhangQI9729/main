import Kawasaki.Recovery

/-! The equality case of projecting relative entropy. In particular, minimal entropy
of a path law at fixed initial law forces exactly the initial-density tilt. -/
open MeasureTheory InformationTheory Filter Set Real
open scoped ENNReal Topology
namespace Kawasaki

variable {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]

theorem entropy_equality_tilt (P Q : ProbabilityMeasure E) {Y : E → S}
    (hy : Measurable Y) (hfin : klDiv (P : Measure E) Q ≠ ∞)
    (heq : klDiv (P : Measure E) Q ≤ klDiv ((P : Measure E).map Y) ((Q : Measure E).map Y)) :
    (P : Measure E) = (Q : Measure E).withDensity
      ((((P : Measure E).map Y).rnDeriv ((Q : Measure E).map Y)) ∘ Y) := by
  let p := (P : Measure E).map Y
  let q := (Q : Measure E).map Y
  haveI : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map hy.aemeasurable
  haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map hy.aemeasurable
  have hk : klDiv (P : Measure E) Q = klDiv p q := heq.antisymm (entropy_map_le hy)
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hfin
  obtain ⟨hb,hj⟩ := klDiv_ne_top_iff.mp (show klDiv p q ≠ ∞ by rwa [← hk])
  let d := (p.rnDeriv q) ∘ Y
  have hd : Measurable d := (p.measurable_rnDeriv q).comp hy
  let R := (Q : Measure E).withDensity d
  haveI : IsProbabilityMeasure R := by
    obtain ⟨ν,_,hν,_⟩ := lift_law Q Y hy (P.map hy.aemeasurable) hb
    change (ν : Measure E) = R at hν
    rw [← hν]
    infer_instance
  have hpos : ∀ᵐ x ∂(P : Measure E), 0 < d x :=
    ae_of_ae_map hy.aemeasurable (Measure.rnDeriv_pos hb)
  have hr : (P : Measure E) ≪ R := by
    apply Measure.AbsolutelyContinuous.mk
    intro s _ hs
    have hh : ∀ᵐ x ∂R, x ∉ s := by rw [ae_iff]; simpa using hs
    have hz := ha.ae_le ((ae_withDensity_iff hd).mp hh)
    have hw : ∀ᵐ x ∂(P : Measure E), x ∉ s := by
      filter_upwards [hz,hpos] with x hx hx'
      exact hx hx'.ne'
    simpa [ae_iff] using hw
  have hlog : llr (P : Measure E) R =ᵐ[(P : Measure E)]
      (llr (P : Measure E) Q - llr p q ∘ Y) := by
    have hchain := ha.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := (Q : Measure E)) hr)
    have hdens : R.rnDeriv Q =ᵐ[(P : Measure E)] d :=
      ha.ae_le (Measure.rnDeriv_withDensity _ hd)
    filter_upwards [hchain, hdens, hpos, Measure.rnDeriv_pos hr,
      hr.ae_le (Measure.rnDeriv_lt_top (P : Measure E) R),
      ha.ae_le (Measure.rnDeriv_lt_top R (Q : Measure E))] with x hch hd' hp hu ht hv
    change log ((P : Measure E).rnDeriv R x).toReal =
      log ((P : Measure E).rnDeriv Q x).toReal - log (d x).toReal
    rw [← hch, Pi.mul_apply, ← hd', ENNReal.toReal_mul,
      log_mul (ENNReal.toReal_ne_zero.mpr ⟨hu.ne',ht.ne⟩)
        (ENNReal.toReal_ne_zero.mpr ⟨hd'.trans_ne hp.ne',hv.ne⟩), add_sub_cancel_right]
  have hj' : Integrable (llr p q ∘ Y) (P : Measure E) := hj.comp_measurable hy
  have hh : Integrable (llr (P : Measure E) R) (P : Measure E) :=
    (hi.sub hj').congr hlog.symm
  have hi' : (∫ x, llr (P : Measure E) Q x ∂(P : Measure E)) =
      ∫ y, llr p q y ∂p := by
    rw [← toReal_klDiv_of_measure_eq ha (by simp), ← toReal_klDiv_of_measure_eq hb (by simp), hk]
  have hy' : (∫ x, (llr p q ∘ Y) x ∂(P : Measure E)) = ∫ y, llr p q y ∂p :=
    (integral_map hy.aemeasurable hj.aestronglyMeasurable).symm
  change (P : Measure E) = R
  apply klDiv_eq_zero_iff.mp
  rw [klDiv_of_ac_of_integrable hr hh, integral_congr_ae hlog, integral_sub' hi hj', hi', hy',
    sub_self, probReal_univ, probReal_univ, zero_add, sub_self, ENNReal.ofReal_zero]

end Kawasaki
