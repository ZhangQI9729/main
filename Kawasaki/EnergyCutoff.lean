import Kawasaki.EnergyGradient

/-! The real coordinates of the smooth cutoff and the exact values of
its Wick polynomials on a sufficiently fine quadrature grid. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {u v : Spectrum} {x y : Phase} {i : RealMode} {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
open Finset
open Auxiliary (cx)
variable {J N m n : ℕ} {p q : RealMode → ℝ} {f g : Grid N → ℝ}
  {C D F R B L U G Z : ℝ}

def filterMode (ρ : Plane → ℝ) (J : ℕ) (i : RealMode) := cutSymbol ρ J i.1.val
def row (ρ : Plane → ℝ) (J : ℕ) (u : Spectrum) (i : RealMode) :=
  filterMode ρ J i * read u i

def nodes (ρ : Plane → ℝ) (J N : ℕ) (u : Spectrum) (x : Grid N) :=
  (lowPass ρ J u (gridPoint x)).re

theorem row_read (H : Cutoff ρ) (J : ℕ) (u : Spectrum) :
    read (cutSpectrum ρ J u) = row ρ J u := by
  funext i
  rw [RealMode.read,cutSpectrum,H.cut_neg,mul_left_comm,Complex.re_ofReal_mul]; rfl

theorem nodes_waves (H : Cutoff ρ) (hJ : 0 < J) (hu : RealSpectrum u)
    (hm : u 0 = (M : ℂ)) (N : ℕ) (x : Grid N) :
    nodes ρ J N u x = M + waves (2*J) N (row ρ J u) x := by
  have hj : 0 < (J:ℝ) := by positivity
  have he : lowPass ρ J u = trigSum (disk (2*J)) (cutSpectrum ρ J u) := by
    apply H.lowPass_on hj
    intro k hk
    apply mem_disk.mpr
    push_cast
    exact (le_of_not_ge (mt (H.zero hj) hk))
  have hh : cutSpectrum ρ J u 0 = M := by
    rw [cutSpectrum,H.one hj (by simp),Complex.ofReal_one,one_mul,hm]
  have hg := assemble_read (hu.cut H J)
  rw [hh,row_read H] at hg
  rw [nodes,he,← hg,projection,Complex.ofReal_re]; rfl

theorem nodes_diff (H : Cutoff ρ) (hJ : 0 < J) (hu : RealSpectrum u)
    (hm : u 0 = (M : ℂ)) (hv : RealSpectrum v) (hn : v 0 = (M : ℂ)) (N : ℕ) :
    nodes ρ J N u - nodes ρ J N v = waves (2*J) N (row ρ J (u-v)) := by
  funext x
  simp only [Pi.sub_apply,nodes_waves H hJ hu hm,nodes_waves H hJ hv hn,
    add_sub_add_left_eq_sub,waves,series,row,RealMode.read,mul_sub,Complex.sub_re,
    sub_mul,sum_sub_distrib]

theorem nodes_wick (H : Cutoff ρ) (hu : RealSpectrum u)
    (hN : 2*m*J ≤ N) (D : ℝ) :
    spec (poly m (smoothVariance ρ D J) (nodes ρ J N u)) = wickApprox ρ D m J u := by
  have he : cx (poly m (smoothVariance ρ D J) (nodes ρ J N u)) =
      fun x : Grid N => cutoffWick ρ m J (smoothVariance ρ D J) u (gridPoint x) := by
    funext x
    exact hermiteT_real ((hu.cut H J).real _ _) _ _
  rw [spec,he,grid_exact_reconstruct hN (cutoffWick_support _ _ _ _ _)]
  rfl

theorem spec_nodes (H : Cutoff ρ) (hJ : 0 < J) (hu : RealSpectrum u)
    (hN : 2*J ≤ N) :
    spec (nodes ρ J N u) = cutSpectrum ρ J u := by
  have ht := nodes_wick H hu (m := 1) (by simpa only [mul_one] using hN) 0
  change spec (nodes ρ J N u) = fourierT (lowPass ρ J u) at ht
  rw [ht]
  funext k
  rw [lowPass,fourierT_sum]
  split
  · rfl
  · rename_i hk
    exact (H.cut_covers (by positivity : 0 < (J:ℝ)) u k hk).symm

theorem size_spec (H : Cutoff ρ) (f : Grid N → ℝ) (h : BesovBound ρ (-(1/8)) (spec f) B) :
    size ρ f ≤ 6 * 64^|-(1/8:ℝ)| * B := H.grid_restrict_ext _ h

end Kawasaki.Energy

