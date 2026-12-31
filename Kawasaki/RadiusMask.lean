import Kawasaki.FreeCauchy

/-! Both Fourier cutoffs with an arbitrary real radius. The integer ceiling only bounds the finite support. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

variable {b : Bool} {r : ℕ → ℝ}

def radiusMask (ρ : Plane → ℝ) (sharp : Bool) (R : ℝ) (k : Frequency) :=
  if sharp then (if freqLen k ≤ R then (1:ℝ) else 0) else cutSymbol ρ R k

theorem radius_pass (H : Cutoff ρ) (b : Bool) (hJ : 0 < J) (hr : (J:ℝ) ≤ R) :
    Pass (radiusMask ρ b R) J := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  cases b
  · exact ⟨H.cut_neg R,fun _ => H.nonneg _,H.cut_le_one R,
      fun _ hk => H.one hR (hk.trans hr)⟩
  · constructor
    · intro k; simp [radiusMask]
    · intro k; simp only [radiusMask,if_true]; split <;> norm_num
    · intro k; simp only [radiusMask,if_true]; split <;> norm_num
    · intro k hk; simp [radiusMask,hk.trans hr]

theorem radius_support (H : Cutoff ρ) (b : Bool) (hR : 0 < R)
    (k : Frequency) (hk : k ∉ freqBox ⌈2*R⌉₊) : radiusMask ρ b R k = 0 := by
  have hb : 2*R < freqLen k := by
    by_contra! h
    exact hk (mem_freqBox.mpr (inBox_of_freqLen (h.trans (Nat.le_ceil _))))
  cases b
  · exact H.zero hR hb.le
  · simp [radiusMask,show ¬ freqLen k ≤ R by linarith]

def cutAt (ρ : Plane → ℝ) (b : Bool) (R : ℝ) :=
  project ⌈2*R⌉₊ (radiusMask ρ b R)

def varianceAt (ρ : Plane → ℝ) (D : ℝ) (b : Bool) (R : ℝ) :=
  ∑ k ∈ freqBox ⌈2*R⌉₊, radiusMask ρ b R k ^ 2 * freeVariance D k

def polynomialAt (ρ : Plane → ℝ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (z : Spectrum) :=
  hermiteT m (cutAt ρ b R z) (varianceAt ρ D b R)

def powerAt (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (z : Spectrum) :=
  encode H s (freqBox (m*⌈2*R⌉₊)) (fourierT (polynomialAt ρ D m b R z))

theorem powerAt_nat (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (b : Bool) (i : ℕ) :
    powerAt H s D m b i = power H s D m b i := by
  have he : ⌈2*(i:ℝ)⌉₊ = 2*i := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.ceil_natCast]
  funext z
  simp only [powerAt,polynomialAt,varianceAt,cutAt,he,show m*(2*i) = 2*m*i by ring]
  rfl

theorem cutAt_smooth (ρ : Plane → ℝ) (R : ℝ) : cutAt ρ false R = lowPass ρ R := rfl

end Chaos

end Kawasaki

