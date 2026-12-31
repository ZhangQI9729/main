import Kawasaki.FieldMoments

/-! Discharge the finite-volume current hypotheses from the sampled
interactions, the temperature estimate and the static maximum-field moments. -/
open Filter Real Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F P : Plane → ℝ} {g b a d R ζ : ℝ} {size : ℕ → ℕ}
    {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}

def contactValue {N : ℕ} (k : Kac (Grid N)) := k.K 0 (axes N 0)

theorem sampled_lattice (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (ha : AnnularProfile P) (hp : ContDiff ℝ ∞ P)
    (hn : Tendsto size atTop atTop) (ha₀ : 0 < a) (hd₀ : 0 < d)
    (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hz : 0 < ζ) (hz' : ζ < (7*b-3)/8)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : ThermalTemperature size β g b) (hm : FieldMoments size K β m g b) :
    ∃ (c D M T : ℝ) (r : ℕ), LatticeEstimates size K β (fun n => contactValue (K n)) m
      (fun n => annularSample P b (size n)) (fun n => thermalMajorant (K n) g b T (ζ/12))
      a d g b ζ c D M r := by
  have hb0 : 0 < b := by linarith
  obtain ⟨c,hc,he⟩ := h.entry_bound (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb0) (size_range hn hg hb0 hb') hk
  obtain ⟨B,hB,hbnd⟩ := ha.eventually_bounds h hn hg hb hb' hk
  obtain ⟨T,hT,hth⟩ := h.thermal hf ha hp hn hg hb hb' (by positivity : 0 < ζ/12) hk hβ
  obtain ⟨M,hM,h6⟩ := hm.sixth hz hT
  obtain ⟨r,_,hr⟩ := exceptional_order hz
  obtain ⟨L,hL,hh⟩ := hm.high hg hz r
  let D := 1+B+L
  have hD : 1 ≤ D := by unfold D; linarith
  have hBD : B ≤ D := by unfold D; linarith
  have hLD : L ≤ D^4 := (show L ≤ D by unfold D; linarith).trans (le_self_pow₀ hD (by decide))
  refine ⟨c,D,M,T,r,hn,ha₀,hd₀,hg,hb,hb',hz,hz',hc.le,zero_le_one.trans hD,hM,hr,?_⟩
  filter_upwards [hk,he,hbnd,hth,h6,hh] with n hkn hen hbn htn h6n hhn
  refine ⟨fun i => ?_, hkn.invariant, hkn.contact h⟩
  refine ⟨hen.1,hbn.nonneg,hbn.mass,hbn.sep,hbn.left i,hbn.right i,hbn.support,?_,
    htn i,h6n,?_⟩
  · exact fun z => (hbn.upper z).trans (mul_le_mul_of_nonneg_right hBD (by positivity))
  · have := range_positive hg b (size n)
    have := mesh_pos (size n)
    exact hhn.trans (mul_le_mul_of_nonneg_right hLD (by positivity))

theorem sampled_current (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (ha : AnnularProfile P) (hp : ContDiff ℝ ∞ P)
    (hn : Tendsto size atTop atTop) (ha₀ : 0 < a) (hd₀ : 0 < d)
    (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hβ : ThermalTemperature size β g b) (hm : FieldMoments size K β m g b)
    (i : Fin 2) : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ full : Bool,
      ∀ φ : Grid (size n) → ℝ, (∀ x, |φ x| ≤ 1) →
      (K n).resNorm (β n) (m n) (bonds (axes (size n))) (accel a b (mesh (size n)))
        (scaledCurrentError (K n) (β n) (axes (size n) i) a d b full φ) < η := by
  obtain ⟨ζ,hz,hz',_⟩ := loss_choice hb
  obtain ⟨c,D,M,T,r,u⟩ := sampled_lattice h hf ha hp hn ha₀ hd₀ hg hb hb' hz hz' hk hβ hm
  exact current_uniform size hn (k := K) (a := fun n => axes (size n) i)
    (p := fun n => annularSample P b (size n))
    (W := fun n => thermalMajorant (K n) g b T (ζ/12))
    ha₀ hd₀ hg hb hb' hz hz' u.kernel_constant u.annulus_constant u.moment_constant
    u.moment_order (u.estimates.mono fun _ hx => hx.1 i)

end Kawasaki
