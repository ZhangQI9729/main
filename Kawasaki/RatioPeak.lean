import Kawasaki.AuxScale

/-! Over a polynomially long time interval a stationary spin-chain
maximum costs only a polynomial factor, paid by taking high moments. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
variable {B A d b M ζ ρ a : ℝ} {p : ℕ}
    (h : Chain (K.auxStationary β hQ m hm hp) μ X)
    (k : Scale K β θ Q δ m c B)

include h

omit [IsProbabilityMeasure μ] in
theorem attained_peak (F : Config (Grid N) → ℝ) (hs : s ≤ t) (w : Ω) :
    ∃ r ∈ Set.Icc s t, peak (fun r w => F (X r w)) s t w = |F (X r w)| := by
  let u r := |F (X r w)|
  have hc : (u '' Set.Icc s t).Finite :=
    (Set.finite_range (fun σ => |F σ|)).subset (by rintro _ ⟨r,_,rfl⟩; exact ⟨X r w,rfl⟩)
  obtain ⟨_,⟨r,hr,rfl⟩,he⟩ := hc.isCompact.exists_isMaxOn
    (Set.Nonempty.image _ (Set.nonempty_Icc.mpr hs)) continuousOn_id
  exact ⟨r,hr,le_antisymm (peak_le hs fun z hz => he (Set.mem_image_of_mem u hz))
    ((h.eval_regular F s t).le_peak hr w)⟩

omit [IsProbabilityMeasure μ] in
theorem peak_power (F : Config (Grid N) → ℝ) (hs : s ≤ t) (w : Ω) (p : ℕ) :
    peak (fun r w => F (X r w)) s t w ^ p =
      peak (fun r w => F (X r w)^p) s t w := by
  obtain ⟨r,hr,he⟩ := attained_peak h F hs w
  apply le_antisymm
  · rw [he,← abs_pow]
    exact (h.eval_regular (fun σ => F σ^p) s t).le_peak hr w
  apply peak_le hs
  intro r hr
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((h.eval_regular F s t).le_peak hr w) _

include k

theorem eval_peak_bound (F : Config (Grid N) → ℝ) (hs : s ≤ t)
    (hf : ∀ σ, 0 ≤ F σ) (hA : 0 ≤ A) (he : ∑ σ, K.gibbs β m σ * F σ ≤ A) :
    Integrable (peak (fun r w => F (X r w)) s t) μ ∧
    (∫ w, peak (fun r w => F (X r w)) s t w ∂μ) ≤ (1+exitCost N*(t-s))*A := by
  have hu : Q ≤ Fintype.card (Grid N) := by
    rw [k.hq]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ k.hd.le k.unit)
  have hr (r) : ∀ᵐ w ∂μ, ∑ b, (K.auxSystem β hQ).rate (X r w) b ≤ exitCost N :=
    (Kac.stationary_sector (k := K) (β := β) h (fun _ => rfl) hm hp).mono fun w hw =>
      exit_bound K k.temp hQ hu (k.spin (hw r).1)
  have hi (r) := h.integrable_eval r F
  have hpos (r w) := hf (X r w)
  have hm (r) : (∫ w, F (X r w) ∂μ) ≤ A := by rw [h.marginal]; exact he
  have hb := h.loss (U := fun s w => F (X s w)) (fun r => h.adapted_eval (le_refl r) F)
    hi hpos (norm_nonneg F) (fun r w => (le_abs_self _).trans (by
      rw [← norm_eq_abs]; exact norm_le_pi_norm _ _)) hr (exitCost_pos N).le
    (L := 0) (fun _ _ _ => ae_of_all _ fun w e => by simp [e]) le_rfl hm
  obtain ⟨hh,hb'⟩ := peak_loss hi hpos (fun r => h.measurable_eval r F)
    (mul_nonneg (add_nonneg (exitCost_pos N).le le_rfl) hA) hb hs (h.eval_regular F s t)
  exact ⟨hh,hb'.trans ((add_le_add (hm _) le_rfl).trans_eq (by ring))⟩

def ratioPeak (K : Kac (Grid N)) (δ : ℝ) (X : ℝ → Ω → Config (Grid N)) (a : ℝ) :=
  peak (fun r w => K.fieldRatio δ (X r w)) (a-Fintype.card (Grid N)) (a+1)

theorem ratioPeak_bound (hA : 0 ≤ A)
    (he : ∑ σ, K.gibbs β m σ * K.fieldRatio δ σ ^ p ≤ A) (a : ℝ) :
    Integrable (fun w => ratioPeak K δ X a w ^ p) μ ∧
    (∫ w, ratioPeak K δ X a w ^ p ∂μ) ≤
      (1+exitCost N*(1+Fintype.card (Grid N)))*A := by
  have hs : a - Fintype.card (Grid N) ≤ a+1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Grid N))]
  simp only [ratioPeak,peak_power h _ hs]
  rw [← show (a+1)-(a-Fintype.card (Grid N)) = 1+Fintype.card (Grid N) by ring]
  exact eval_peak_bound h k _ hs (fun σ => pow_nonneg
    (zero_le_one.trans (K.ratio_one k.hd σ)) _) hA he

end Kawasaki.Auxiliary
