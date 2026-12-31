import Kawasaki.LowFrequency
import Kawasaki.RiemannGrid

/-! The sampled profile fits inside the lattice for both relevant meshes. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {size : ℕ → ℕ} {g b : ℝ}

theorem rangeParam_limit (hs : Tendsto size atTop atTop) (g : ℝ) (hb : 0 < b) :
    Tendsto (fun n => rangeParam g b (mesh (size n))) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((mesh_pow hb).comp hs).const_mul g

theorem contains_box {γ : ℕ → ℝ} (hp : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hr : Tendsto (fun n => mesh (size n) / γ n) atTop (𝓝 0)) :
    Tendsto (fun n => γ n * (size n : ℝ)) atTop atTop := by
  have ht := (tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall
    (fun n => show mesh (size n) / γ n ∈ Set.Ioi 0 from div_pos (mesh_pos _) (hp _))⟩
    : Tendsto (fun n => mesh (size n) / γ n) atTop (𝓝[>] (0 : ℝ))).inv_tendsto_nhdsGT_zero
  apply tendsto_atTop.2
  intro R
  filter_upwards [ht.eventually (eventually_ge_atTop (2*R+1)),
    hγ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn h1
  change 2*R+1 ≤ (mesh (size n) / γ n)⁻¹ at hn
  rw [mesh, inv_div, div_inv_eq_mul] at hn
  linarith

theorem size_range (hs : Tendsto size atTop atTop) (hg : 0 < g) (hb : 0 < b)
    (hb' : b < 1) :
    Tendsto (fun n => rangeParam g b (mesh (size n)) * size n) atTop atTop := by
  apply contains_box _ (rangeParam_limit hs g hb)
  · exact range_limit (mesh_tendsto.comp hs) (fun _ => mesh_pos _) hb' g
  · intro n
    have := mesh_pos (size n)
    unfold rangeParam
    positivity

end Kawasaki

