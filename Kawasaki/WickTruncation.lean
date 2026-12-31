import Kawasaki.ComparableSymbols
import Kawasaki.FreeEnergy
import Kawasaki.StaticLimit

/-! Sharp and smooth cutoffs of the same infinite field. Here true
denotes a disk and false the smooth symbol of the chosen Little space. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
namespace Chaos
open RealMode
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}
variable {u ψ φ : Frequency → ℝ} {M s : ℝ} {k : Frequency} {l : ℕ}

def mask (ρ : Plane → ℝ) (sharp : Bool) (J : ℕ) (k : Frequency) :=
  if sharp then (if freqLen k ≤ J then (1:ℝ) else 0) else cutSymbol ρ J k

theorem mask_pass (H : Cutoff ρ) (sharp : Bool) (hJ : 0 < J) : Pass (mask ρ sharp J) J := by
  cases sharp
  · exact ⟨H.cut_neg J,fun _ => H.nonneg _,H.cut_le_one J,
      fun _ hk => H.one (by positivity) hk⟩
  · constructor
    · intro k; simp [mask]
    · intro k; simp only [mask,if_true]; split <;> norm_num
    · intro k; simp only [mask,if_true]; split <;> norm_num
    · intro k hk; simp [mask,hk]

theorem mask_support (H : Cutoff ρ) (sharp : Bool) (hJ : 0 < J)
    (k : Frequency) (hk : k ∉ freqBox (2*J)) : mask ρ sharp J k = 0 := by
  have hb : 2*(J:ℝ) < freqLen k := by
    by_contra! h
    exact hk (mem_freqBox.mpr (inBox_of_freqLen (by push_cast; exact h)))
  cases sharp
  · exact H.zero (by positivity) hb.le
  · simp [mask,show ¬ freqLen k ≤ J by linarith]

def truncation (ρ : Plane → ℝ) (sharp : Bool) (J : ℕ) :=
  project (2*J) (mask ρ sharp J)

def variance (ρ : Plane → ℝ) (D : ℝ) (sharp : Bool) (J : ℕ) :=
  ∑ k ∈ freqBox (2*J), mask ρ sharp J k ^ 2 * freeVariance D k

def wickPoly (ρ : Plane → ℝ) (D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) (z : Spectrum) :=
  hermiteT m (truncation ρ sharp J z) (variance ρ D sharp J)

def power (H : Cutoff ρ) (s D : ℝ) (m : ℕ) (sharp : Bool) (J : ℕ) (z : Spectrum) :=
  encode H s (freqBox (2*m*J)) (fourierT (wickPoly ρ D m sharp J z))

theorem smooth_truncation (ρ : Plane → ℝ) (J : ℕ) : truncation ρ false J = lowPass ρ J := by
  have he : ⌈2*(J:ℝ)⌉₊ = 2*J := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,Nat.ceil_natCast]
  funext z; rw [lowPass,he]; rfl

theorem disk_truncation (ρ : Plane → ℝ) (J : ℕ) :
    truncation ρ true J = trigSum (disk J) := by
  funext z
  apply ContinuousMap.ext
  intro v
  rw [truncation,project,trigSum_eval,trigSum_eval]
  have hs : disk J ⊆ freqBox (2*J) := fun k hk =>
    freqBox_mono (show J ≤ 2*J by omega) (mem_filter.mp hk).1
  rw [← sum_subset hs (f := fun k => ((mask ρ true J k:ℂ)*z k)*charT k v)
    (fun k _ hk => by simp [mask,mt mem_disk.mpr hk])]
  exact sum_congr rfl fun k hk => by simp [mask,mem_disk.mp hk]

theorem disk_variance (ρ : Plane → ℝ) (D : ℝ) (J : ℕ) :
    variance ρ D true J = counterterm D J := by
  have hs : disk J ⊆ freqBox (2*J) := fun k hk =>
    freqBox_mono (show J ≤ 2*J by omega) (mem_filter.mp hk).1
  rw [variance,← sum_subset hs (f := fun k => mask ρ true J k^2*freeVariance D k)
    (fun k _ hk => by simp [mask,mt mem_disk.mpr hk])]
  exact sum_congr rfl fun k hk => by simp [mask,mem_disk.mp hk]

theorem smooth_power (H : Cutoff ρ) (s a D : ℝ) (m J : ℕ) (z : Little H s) :
    power H a D m false J (Kawasaki.coeff H s z) = wickField H s a D m J z := by
  rw [power,wickPoly,smooth_truncation]
  rfl

end Chaos
end Kawasaki
