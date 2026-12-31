import Kawasaki.RefreshFinite

/-! Proposition l:mom, stable branch. All estimates are deduced from
the sampled Kac profile, temperature scaling and the sector constraint.
The auxiliary dynamics are uniformized for this fixed-time argument. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open Refresh
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β : ℕ → ℝ} {a b d g A R M : ℝ} {F ρ : Plane → ℝ} {m : ℕ → ℤ}

theorem RadialProfile.stable_moments (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    (H : Cutoff ρ) (hn : Tendsto size atTop atTop)
    (ha : 0 < a) (hg : 0 < g) (hd : 0 < d) (hb : 1/2 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (ht : Tendsto (fun n => tempScale (mesh (size n)) (accel a b (mesh (size n))) (β n))
      atTop (𝓝 A)) (hA : A < 4*π^2*(moment2 F / (4*a*g^2)))
    (hm : Tendsto (fun n => sectorMass (size n) (m n) d b) atTop (𝓝 M))
    (hsec : ∀ᶠ n in atTop, ∑ σ, (K n).gibbs (β n) (m n) σ = 1) :
    extendedMoments H size K β m (fun n => (K n).gridX d b) := by
  intro s hs q
  obtain ⟨p,hp⟩ := exists_nat_gt (max (q:ℝ) (2/s))
  obtain ⟨hq,hsp⟩ := max_lt_iff.mp hp
  have hq' : q < p := Nat.cast_lt.mp hq
  have hp' : 0 < p := Nat.zero_le q |>.trans_lt hq'
  have hsp' := (div_lt_iff₀' hs).mp hsp
  obtain ⟨J,_,hJ⟩ := H.sampling
  obtain ⟨E,hE,he⟩ := embeds H hs
  have hb0 : 0 < b := by linarith
  obtain ⟨⟨l,L,T,hl,_,hT,hr⟩,_⟩ := h.rates hf hn ha hg hd hb0 hb' hk ht hA
  obtain ⟨B,hB,hsum⟩ := h.kacsums hf hn hg hd hb0 hb' hk
  obtain ⟨c,C,hc,_,hgap⟩ := h.gap hf (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb0) (size_range hn hg hb0 hb') hk
  let U := multiplierCost T p
  have hU : 0 < U := by unfold U multiplierCost; have := mgfCost_pos; positivity
  let M' := |M|+1
  have hm' : |M| < M' := by unfold M'; linarith
  have hM : 0 ≤ M' := (abs_nonneg _).trans hm'.le
  let Q (n : ℕ) := fluctScale d b (mesh (size n))
  let δ (n : ℕ) := amplitude d b (mesh (size n))
  have hβ := stable_parameters (mesh_tendsto.comp hn) (fun _ => mesh_pos _) ha hb' ht
  have hβ' : Tendsto (fun n => |β n-1|) atTop (𝓝 0) := by simpa using (hβ.sub_const 1).abs
  have hβ2 : Tendsto (fun n => |β n|) atTop (𝓝 1) := by simpa using hβ.abs
  have hδ : Tendsto δ atTop (𝓝 0) := amplitude_zero hn hb0 d
  have hv : Tendsto (fun n => l/Q n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (fluct_limit hn hd hb')
  have hw := (width_top hn).const_mul_atTop hU
  have hw' := card_top hn
  have hbδ : Tendsto (fun n => B*δ n) atTop (𝓝 0) := by simpa using hδ.const_mul B
  have hmδ : Tendsto (fun n => M'*δ n) atTop (𝓝 0) := by simpa using hδ.const_mul M'
  refine ⟨1+bound E M' (4*T) s p J,add_pos one_pos (bound_pos hE hM _ _ hsp'),?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 16),hk,hr,hgap,hsum,hsec,
    (fluct_limit hn hd hb').eventually (eventually_ge_atTop 1),
    hδ.eventually (ge_mem_nhds zero_lt_one),hv.eventually (ge_mem_nhds zero_lt_one),
    hv.eventually (ge_mem_nhds (half_pos hc)),hβ'.eventually (ge_mem_nhds (half_pos hc)),
    hβ2.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2)),
    hw'.eventually (eventually_ge_atTop (16/(auxFloor*l))),
    hw'.eventually (eventually_ge_atTop (2*E^p)),
    hw.eventually (eventually_ge_atTop 1),hw.eventually (eventually_ge_atTop (M'/slopeMin 1)),
    hbδ.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    hmδ.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hm.abs.eventually (ge_mem_nhds hm'),close_region hn hb d B U T]
    with n hN hk' hrate hg' hS hsec' h1 hδ' h2 h3 hbe hbe' hn' he' hu hu' hbδ' hmδ' hm'' hclose
  apply (reduce_order H s (K n) (β n) (m n) ((K n).gridX d b) hq'.le).trans
  apply add_le_add le_rfl
  have hpδ : 0 < δ n := by have := mesh_pos (size n); unfold δ amplitude; positivity
  have hQ : Q n = Fintype.card (Grid (size n))*δ n^2 := by rw [mesh_card]; rfl
  exact finite_grid H hJ hp' hsp' hE he hN hl hT hB hpδ hδ' hQ h1 h2 h3 hn' he'
    hk'.invariant hrate.1 hg' hbe' hbe hrate.2.1 hrate.2.2 hS.2 hbδ' rfl hu hclose hsec'
    (fun σ hσ => by rw [spinMean,hσ,div_div]; exact hm'') hmδ' hu'

end Kawasaki
