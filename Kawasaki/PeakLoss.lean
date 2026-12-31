import Kawasaki.Doob

/-! A one-sided L¹ increment estimate controls a running maximum.
It is enough to count decreases by looking backwards from the endpoint. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : ℝ → Ω → ℝ} {A a T : ℝ}

theorem mesh_int (hi : ∀ s, Integrable (U s) μ) (D : Finset ℝ) :
    Integrable (maxMesh U D) μ := by
  induction D using Finset.induction_on with
  | empty =>
    rw [funext (maxMesh_empty U)]
    exact integrable_const _
  | @insert x D _ ih =>
    rw [show maxMesh U (insert x D) = fun w => max |U x w| (maxMesh U D w)
      from funext (maxMesh_insert U x D)]
    exact (hi x).abs.sup ih

theorem loss_mesh (hi : ∀ s, Integrable (U s) μ) (hp : ∀ s w, 0 ≤ U s w)
    (hA : 0 ≤ A) (hl : ∀ s t, s ≤ t → (∫ w, max (U s w-U t w) 0 ∂μ) ≤ A*(t-s))
    (ha : a ≤ T) (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Set.Icc a T) :
    (∫ w, maxMesh U (insert T D) w ∂μ) ≤ (∫ w, U T w ∂μ)+A*(T-a) := by
  induction D using Finset.induction_on_min generalizing a with
  | h0 =>
    simp only [maxMesh_insert,maxMesh_empty,abs_of_nonneg (hp _ _),max_eq_left (hp _ _)]
    exact le_add_of_nonneg_right (mul_nonneg hA (sub_nonneg.mpr ha))
  | step x D hx ih =>
    let E := insert T D
    have hT : T ∈ E := mem_insert_self _ _
    let y := E.min' ⟨T,hT⟩
    have hy : y ∈ E := E.min'_mem _
    have hxy : x ≤ y := by
      rcases mem_insert.mp hy with ht | ht
      · exact ht.symm ▸ (hd x (mem_insert_self _ _)).2
      exact (hx _ ht).le
    have hx' := (hd x (mem_insert_self _ _)).1
    have hD : ∀ t ∈ D, t ∈ Set.Icc y T := fun t ht =>
      ⟨E.min'_le _ (mem_insert_of_mem ht),(hd _ (mem_insert_of_mem ht)).2⟩
    have hj := ih (E.min'_le _ hT) hD
    have hu (w : Ω) : maxMesh U (insert T (insert x D)) w ≤
        maxMesh U E w + max (U x w-U y w) 0 := by
      rw [insert_comm,maxMesh_insert,abs_of_nonneg (hp _ _)]
      have hb := le_maxMesh (M := U) hy w
      rw [abs_of_nonneg (hp _ _)] at hb
      exact max_le (by linarith [le_max_left (U x w-U y w) 0])
        (le_add_of_nonneg_right (le_max_right _ _))
    have hh : Integrable (fun w => max (U x w-U y w) 0) μ :=
      ((hi x).sub (hi y)).sup (integrable_const 0)
    apply (integral_mono (mesh_int hi _) ((mesh_int hi E).add hh) hu).trans
    simp only [Pi.add_apply]
    rw [integral_add (mesh_int hi E) hh]
    exact (add_le_add hj (hl _ _ hxy)).trans (by linarith [mul_le_mul_of_nonneg_left hx' hA])

theorem peak_loss (hi : ∀ s, Integrable (U s) μ) (hp : ∀ s w, 0 ≤ U s w)
    (hm : ∀ s, Measurable (U s))
    (hA : 0 ≤ A) (hl : ∀ s t, s ≤ t → (∫ w, max (U s w-U t w) 0 ∂μ) ≤ A*(t-s))
    (ha : a ≤ T) (hr : RegularOn U a T) : Integrable (peak U a T) μ ∧
    (∫ w, peak U a T w ∂μ) ≤ (∫ w, U T w ∂μ)+A*(T-a) := by
  obtain ⟨g,hg⟩ := (watch_countable a T).exists_eq_range (Set.insert_nonempty _ _)
  refine limit_moment (f := fun n => capped U ((range n).image g) n)
    (fun n => measurable_const.min (maxMesh_measurable (fun r _ => hm r)))
    (fun n w => le_min (by positivity) (maxMesh_nonneg _ _ _))
    (fun n => (integrable_const _).inf (mesh_int hi _)) ?_ (hr.approx ha hg)
  intro n
  let D := (range n).image g
  have hd (t : ℝ) (ht : t ∈ D) : t ∈ Set.Icc a T := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht
    exact watch_sub ha (hg.symm ▸ Set.mem_range_self r)
  exact (integral_mono ((integrable_const (n:ℝ)).inf (mesh_int hi D))
    (mesh_int hi (insert T D)) (fun w =>
      (min_le_right _ _).trans (maxMesh_mono (subset_insert T D) w))).trans
        (loss_mesh hi hp hA hl ha D hd)

end Kawasaki
