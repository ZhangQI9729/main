import Kawasaki.DynamicalLimit

/-! Every prescribed real mass is attainable, with the parity and
cardinality constraints enforced at every retained lattice size. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem Asymptotics
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}


def roundedSector (M d b : ℝ) (N : ℕ) : ℤ :=
  let k := Fintype.card (Grid N)
  (k : ℤ) + 2 * ⌊(M * (k * amplitude d b (mesh N)) - k)/2⌋

theorem rounded_parity (M d b : ℝ) (N : ℕ) :
    roundedSector M d b N ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2] := by
  rw [Int.modEq_iff_dvd,roundedSector]
  exact ⟨-⌊(M * (Fintype.card (Grid N) * amplitude d b (mesh N)) -
    (Fintype.card (Grid N):ℝ))/2⌋,by ring⟩

theorem rounded_mass (M : ℝ) (hd : 0 < d) (hb' : b < 1) :
    Tendsto (fun n => sectorMass n (roundedSector M d b n) d b) atTop (𝓝 M) := by
  have ht := (mesh_pow (show 0 < 2-b by linarith)).const_mul (2/d)
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
  let c := (Fintype.card (Grid n):ℝ)
  let D := c * amplitude d b (mesh n)
  have hn := mesh_pos n
  have hD : 0 < D := by unfold D c; rw [mesh_card,amplitude]; positivity
  have he : 2/d * mesh n ^ (2-b) = 2/D := by
    rw [Real.rpow_sub hn,Real.rpow_two]
    unfold D c
    rw [mesh_card,amplitude]
    field_simp
  rw [he,Real.norm_eq_abs,sectorMass,roundedSector]
  push_cast
  change |(c + 2 * (⌊(M*D-c)/2⌋:ℝ))/D - M| ≤ 2/D
  rw [div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_div_iff_of_pos_right hD]
  have := Int.floor_le ((M*D-c)/2)
  have := Int.lt_floor_add_one ((M*D-c)/2)
  rw [abs_le]
  constructor <;> linarith

theorem rounded_valid (M : ℝ) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ n in atTop, |roundedSector M d b n| ≤ (Fintype.card (Grid n) : ℤ) := by
  have hl := ((rounded_mass M hd hb').mul (Refresh.amplitude_zero tendsto_id hb d)).abs
  rw [mul_zero,abs_zero] at hl
  filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one)] with n hn
  have he := mesh_pos n
  have hc : 0 < (Fintype.card (Grid n):ℝ) := by rw [mesh_card]; positivity
  have ha : 0 < amplitude d b (mesh n) := by rw [amplitude]; positivity
  change |sectorMass n (roundedSector M d b n) d b * amplitude d b (mesh n)| ≤ 1 at hn
  rw [sectorMass,← div_div,div_mul_cancel₀ _ ha.ne',
    abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul] at hn
  exact_mod_cast hn

theorem RadialProfile.sampled_sectors (h : RadialProfile F R)
    (M : ℝ) (hd : 0 < d) (hg : 0 < g) (hb : 0 < b) (hb' : b < 1) :
    ∃ (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (m : ℕ → ℤ),
      Tendsto size atTop atTop ∧
      (∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)) ∧
      (∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]) ∧
      Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M) ∧
      ∀ n, (K n).Sampled F (rangeParam g b (mesh (size n))) := by
  have h0 := h.mass_half (fun n => show 0 < rangeParam g b (mesh n) by
    have := mesh_pos n; rw [rangeParam]; positivity)
    (rangeParam_limit tendsto_id g hb) (size_range tendsto_id hg hb hb')
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h0.and (rounded_valid M hd hb hb'))
  have hn (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  have hp (n : ℕ) : 0 < puncturedMass (n+N) (rangeParam g b (mesh (n+N))) F :=
    lt_of_lt_of_le (by norm_num) (hn n).1
  exact ⟨fun n => n+N,fun n => sampledKac h (hp n),fun n => roundedSector M d b (n+N),
    tendsto_add_atTop_nat N,fun n => (hn n).2,fun n => rounded_parity _ _ _ _,
    (rounded_mass M hd hb').comp (tendsto_add_atTop_nat N),fun n => sampledKac_eq h (hp n)⟩

end Kawasaki
