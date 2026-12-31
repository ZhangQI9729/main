import Kawasaki.EnergyMildField

/-! The precise initial-time exponents and convolution norm in the shifted equation for arbitrary regular input paths. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

variable {ht : 0 ≤ T} {w : Noise T} {X Y Z : Trajectory T} {p : Phase} {q : Frequency}
  {b : ℝ} {U F L : ℝ → ℝ}

structure MildRegularity (ht : 0 ≤ T) (ν A χ : ℝ) (x y f : ℝ → Rough H) : Prop where
  load : MemLp (loadSize χ A x f) 8 (timeLaw T)
  mild : ∀ t ∈ Icc 0 T,
    data (x t-y t) = heat 0 (ν*t) (data (x 0-y 0)) + convolution ν t (loadField χ A x f)
  free : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
    BesovBound ρ (5/4) (heat 0 (ν*t) (data (x 0-y 0))) (C*t^(-(11:ℝ)/32)) ∧
    BesovBound ρ (1/2) (heat 0 (ν*t) (data (x 0-y 0))) (B*t^(-(5:ℝ)/32))
  smooth : ∃ Z : C(Window T,Little H (5/4)), Z ⟨0,le_rfl,ht⟩ = 0 ∧
    ∀ t : Window T, coeff H (5/4) (Z t) = convolution ν t (loadField χ A x f)
  positive : ∀ s : ℝ, 0 < s → ∃ V : C(Icc s T,Little H (5/4)),
    ∀ t : Icc s T, coeff H (5/4) (V t) = data (x t-y t)

theorem SameIncrements.regularity (h : SameIncrements ν A χ T x y f)
    (hx : Ready M D χ T φ x f) (hy : Ready M D 0 T φ y 0) (hn : 0 < ν) (ht : 0 ≤ T) :
    MildRegularity ht ν A χ x y f := by
  have h0 : data (x 0-y 0) 0 = 0 := by
    rw [data_sub,data,data,Pi.sub_apply,(hx.mass _ (left_mem_Icc.mpr ht)).1,
      (hy.mass _ (left_mem_Icc.mpr ht)).1,sub_self]
  have hb := little_bound H roughOrder (x 0-y 0)
  obtain ⟨_,_,hk⟩ := schauder H hn
  obtain ⟨Z,hz,_,he⟩ := hk ht (hx.load_int A) (hx.load_lp A) (load_bound χ A x f)
  refine ⟨hx.load_lp A,fun _ hr => h.mild hx hy hn hr,free_exponents H hn h0 hb,
    ⟨Z,hz,fun t => (he t).1⟩,fun s hs => ?_⟩
  obtain ⟨U,hu⟩ := free_path H hn h0 hb hs T
  let ι : C(Icc s T,Window T) := ⟨fun t => ⟨t,hs.le.trans t.property.1,t.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  refine ⟨U + Z.comp ι,fun t => ?_⟩
  have hc := coeff_sub H (5/4) (U t + Z (ι t)) (Z (ι t))
  rw [add_sub_cancel_right,hu,(he (ι t)).1] at hc
  exact (eq_sub_iff_add_eq.mp hc).symm.trans (h.mild hx hy hn (ι t).property).symm

end Kawasaki.Energy

