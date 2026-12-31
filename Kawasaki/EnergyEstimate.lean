import Kawasaki.EnergyAction

/-! From the finite mode balance to a pathwise estimate without
cutoff or approximation error. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}
  {b c e : ℝ → Phase} {k j r : ℝ → ℝ}

def spent (ν χ T : ℝ) (J : ℕ) (x y : ℝ → Rough H) :=
  accum (fun r => payment ν χ J (x r-y r)) T

theorem spent_nn (hn : 0 < ν) (hc : 0 ≤ χ) (T : ℝ) (J : ℕ) (x y : ℝ → Rough H) :
    0 ≤ spent ν χ T J x y := accum_nonneg (fun _ => payment_nn hn hc _ _) _

def result (B T : ℝ) (k : ℝ → ℝ) (e : ℝ → Phase) (x y : ℝ → Rough H) :=
  exp B * (‖loc (x 0-y 0)‖^2 + tilt k T * action T e)

structure Estimate (ν χ T : ℝ) (φ : ℕ → ℕ) (x y : ℝ → Rough H) (k : ℝ → ℝ) (B : ℝ) : Prop where
  bound : ∀ t ∈ Icc 0 T, tilt k t * ‖loc (x t-y t)‖^2 ≤ B
  paid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, spent ν χ T (φ n) x y ≤ B+ε

theorem Dual.truncated (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hJ : 0 < J)
    (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g) (hz : Ready M D χ T φ z v)
    (hd : Shifted ν A χ T x y f g b) (hb : MemLp b 2 (timeLaw T))
    (hk : Integrable k (timeLaw T)) (hkp : ∀ t, 0 ≤ k t)
    (he : MemLp (offset k b x y) 2 (timeLaw T))
    (hr : Continuous r) (hrp : ∀ s, 0 ≤ r s)
    (hR : ∀ s, z s = y s ∨
      4*(gradient J (x s-z s) + gradient J (y s-z s)) ≤ r s)
    (hB : accum (amp C ν A χ D J z r) T ≤ B)
    (ht : t ∈ Icc 0 T) :
    tilt k t * mSq J (x t-y t) + spent ν χ t J x y ≤
      exp B * (mSq J (x 0-y 0) + tilt k T *
        accum (errors C ν χ D J x y f g (offset k b x y)) T) := by
  have hm := hd.balance (ht.1.trans ht.2) hx hy hb J
  apply damped hm ht (amp_int _ _ _ _ _ _ hz.cont hr T) (amp_nn _ _ _ _ hn _ z hrp) hB
    hk hkp (time_int ((payment_cont H J ν χ).comp (hx.cont.sub hy.cont)) T)
    (fun _ => payment_nn hn hc _ _) (errors_int C ν hJ hx hy he)
    (errors_nn _ _ _ hn _ _ _ _ _ _) (mSq_nn _ _)
  filter_upwards [hx.real,hy.real,ae_restrict_mem measurableSet_Ioc] with s hf hg hs
  have ht' := Ioc_subset_Icc_self hs
  exact h.drift hn hc hJ (hx.mass s ht') (hy.mass s ht') (hz.mass s ht')
    hf hg (hrp s) (hR s) A D (b s) (k s)

theorem estimate_limit {U : ℕ → ℝ} (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 ≤ χ) (hφ : StrictMono φ)
    (hu : Tendsto U atTop (𝓝 B))
    (he : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      tilt k t * mSq (φ n) (x t-y t) + spent ν χ t (φ n) x y ≤ U n) :
    Estimate ν χ T φ x y k B := by
  constructor
  · intro t ht
    have hh := ((mSq_limit (x t-y t)).comp hφ.tendsto_atTop).const_mul (tilt k t)
    exact le_of_tendsto_of_tendsto hh hu (he.mono fun n hn' =>
      (le_add_of_nonneg_right (spent_nn hn hc t (φ n) x y)).trans (hn' _ ht))
  intro ε hε
  filter_upwards [he,hu.eventually (gt_mem_nhds (show B < B+ε by linarith))] with n hn' hb
  exact (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (mSq_nn _ _))).trans
    ((hn' T (right_mem_Icc.mpr ht)).trans hb.le)

theorem Dual.estimate (h : Dual ρ C) (ht : 0 ≤ T) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hφ : StrictMono φ) (hx : Ready M D χ T φ x f) (hy : Ready M D χ T φ y g)
    (hz : Ready M D χ T φ z v)
    (hd : Shifted ν A χ T x y f g b) (hb : MemLp b 2 (timeLaw T))
    (hk : Integrable k (timeLaw T)) (hkp : ∀ t, 0 ≤ k t)
    (he : MemLp (offset k b x y) 2 (timeLaw T))
    (hB : ∀ᶠ n in atTop, ∃ r, Continuous r ∧ (∀ s, 0 ≤ r s) ∧
      (∀ s, z s = y s ∨ 4*(gradient (φ n) (x s-z s) + gradient (φ n) (y s-z s)) ≤ r s) ∧
      accum (amp C ν A χ D (φ n) z r) T ≤ B) :
    Estimate ν χ T φ x y k (result B T k (offset k b x y) x y) := by
  have hu := (((mSq_limit (x 0-y 0)).comp hφ.tendsto_atTop).add
    ((errors_limit C ν hφ hx hy he).const_mul (tilt k T))).const_mul (exp B)
  apply estimate_limit ht hn hc hφ hu
  filter_upwards [hB,hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hB hn'
  obtain ⟨r,hr,hp,ha,hl⟩ := hB
  exact fun _ ht' => h.truncated hn hc hn' hx hy hz hd hb hk hkp he hr hp ha hl ht'

end Kawasaki.Energy

