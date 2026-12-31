import Kawasaki.RefreshUpdate

/-! A comparison trajectory is started at the sector mean.
Its bounded Fourier remainder is needed only on steps where
the convolution obeys a prescribed threshold. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

def cost (N : ℕ) (δ V : ℝ) :=
  2*(9*(δ*V))^3 + 4*rateCost/Fintype.card (Grid N)

theorem cost_pos (N : ℕ) (hd : 0 < δ) (hv : 1 ≤ V) : 0 < cost N δ V := by
  have := rateCost_pos
  have := zero_lt_one.trans_le hv
  unfold cost; positivity

def Tracks (K : Kac (Grid N)) (Q β R A : ℝ) (σ : Config (Grid N)) (z : Grid N → ℝ) :=
  (∑ x, z x = 0) ∧ ∃ y, Region K Q β R y ∧
    ∑ x, (field K σ x - (z+y) x)^2 ≤ A

theorem Gap.tracks_init (h : Gap K β t l) (hQ : 0 < Q) (hR : 0 ≤ R)
    (hσ : |spinMean σ| ≤ 1/2) :
    Tracks K Q β R (4*Fintype.card (Grid N)) σ 0 := by
  refine ⟨by simp,0,h.region_init hQ hR,?_⟩
  calc
    _ ≤ ∑ _ : Grid N, (2:ℝ)^2 := by
      apply sum_le_sum
      intro x _
      simp only [zero_add,Pi.zero_apply,sub_zero,field]
      exact sq_le_sq.mpr ((abs_sub _ _).trans (by
        rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [K.field_bound σ x]))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

theorem forcing_le (hd : 0 < δ) (hv : 1 ≤ V) (hb : |β| ≤ 2)
    (hσ : |spinMean σ| ≤ 1/2) (hm : atanh |spinMean σ| ≤ δ*V)
    (hz : ∀ x, |z x| ≤ δ*V) (hy : ∀ x, |y x| ≤ δ)
    (hc : ∑ x, (z+y) x = 0) (x : Grid N) :
    |forcing (spinMean σ) β (z+y) (K.auxError β σ) x| ≤ cost N δ V := by
  have he (i : Grid N) : |β*(z+y) i| ≤ 4*(δ*V) := by
    rw [abs_mul,Pi.add_apply]
    exact (mul_le_mul hb (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans
      (by linarith [hz i,hy i,le_mul_of_one_le_right hd.le hv])
  have hs : ∑ i, β*(z+y) i = 0 := by rw [← mul_sum,hc,mul_zero]
  have hM : |spinMean σ| < 1 := by linarith
  apply (abs_add_le _ _).trans
  refine add_le_add ((centered_cubic hM he hs x).trans ?_) (K.auxError_bound β σ hb hσ x)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := atanh_nonneg (abs_nonneg _) hM
  have := zero_lt_one.trans_le hv
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem Tracks.step (hs : Tracks K Q β (cost N δ V) A σ z)
    (h : Gap K β t l) (hQ : 0 < Q) (hd : 0 < δ) (hv : 1 ≤ V)
    (he : cost N δ V * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ)
    (hσ : |spinMean σ| ≤ 1/2) (hm : atanh |spinMean σ| ≤ δ*V)
    (hz : ∀ x, |z x| ≤ δ*V) (ht : mag τ = mag σ) :
    Tracks K Q β (cost N δ V) ((1-t*l)*A) τ (nextZ K β t σ τ z) := by
  have hM : |spinMean σ| < 1 := by linarith
  obtain ⟨hz0,y,hy,ha⟩ := hs
  let e := K.auxError β σ
  let u := forcing (spinMean σ) β (z+y) e
  have hc : ∑ x, (z+y) x = 0 := by simp only [Pi.add_apply,sum_add_distrib,hz0,hy.1,add_zero]
  have hu : ∑ x, u x = 0 := forcing_center hM β hc (K.auxError_sum β σ)
  have hv' : ∀ x, |u x| ≤ cost N δ V :=
    forcing_le hd hv h.temperature hσ hm hz (hy.bound he) hc
  let v := fun i => lin K β t y i + t*K.apply u i
  refine ⟨nextZ_center K β t hM ht hz0,v,h.region_step hQ (cost_pos N hd hv).le hy hu hv',?_⟩
  apply le_trans _ ((h.shift_contract hM (field K σ) (z+y) e).trans
    (mul_le_mul_of_nonneg_left ha h.interval.1))
  apply sum_le_sum
  intro x _
  rw [field_update K β t hM ht,split_shift,Pi.add_apply,nextZ]
  unfold v u e
  exact le_of_eq (by ring)

theorem Tracks.conclude (hs : Tracks K Q β (cost N δ V) A σ z)
    (hd : 0 < δ) (ha : A ≤ δ^2)
    (he : cost N δ V * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ) (x : Grid N) :
    |K.field σ x / δ - z x / δ| ≤ 2 + |spinMean σ / δ| := by
  obtain ⟨_,y,hy,ha'⟩ := hs
  have hf : |field K σ x - (z+y) x| ≤ δ := by
    rw [← abs_of_pos hd]
    exact sq_le_sq.mp ((single_le_sum (f := fun i => (field K σ i-(z+y) i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ x)).trans (ha'.trans ha))
  rw [field,Pi.add_apply] at hf
  rw [← sub_div,abs_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  have hu := hy.bound he x
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hf).1,(abs_le.mp hf).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2,le_abs_self (spinMean σ),neg_le_abs (spinMean σ)]

end Kawasaki.Refresh
