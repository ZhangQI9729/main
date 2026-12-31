import Kawasaki.WickVersion

/-! A single Borel spectrum with pointwise consistent values in
every negative little Hölder–Besov space. No uncountable intersection
of full-measure sets is taken. -/
open MeasureTheory Filter
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s a D : ℝ}
    {μ : Measure (Little h s)} [IsFiniteMeasure μ] {r : ℕ}

theorem coeff_zero (h : Cutoff ρ) (a : ℝ) : coeff h a 0 = 0 := by
  simpa only [sub_self] using coeff_sub h a 0 0

def allNegative (h : Cutoff ρ) : Set Spectrum :=
  ⋂ j : ℕ, Set.range (coeff h (-(1/((j:ℝ)+1))))

theorem allNegative_meas (h : Cutoff ρ) : MeasurableSet (allNegative h) :=
  MeasurableSet.iInter fun _ => coeff_image h _

theorem allNegative.mem {u : Spectrum} (hu : u ∈ allNegative h) (ha : 0 < a) :
    u ∈ Set.range (coeff h (-a)) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  obtain ⟨v,hv⟩ := Set.mem_iInter.mp hu n
  rw [← hv]
  obtain ⟨w,he,_⟩ := weaker_little h (little_bound h _ v) (sub_pos.mpr hn)
  rw [show -a = -(1/((n:ℝ)+1)) - (a-1/((n:ℝ)+1)) by ring]
  exact ⟨w,he⟩

def SharedWick (μ : Measure (Little h s)) (D : ℝ) (r : ℕ) (U : Little h s → Spectrum) :=
  Measurable U ∧ ∀ a : ℝ, 0 < a → ∃ W : Little h s → Little h (-a),
    WickVersion μ D r W ∧ ∀ x, coeff h (-a) (W x) = U x

theorem shared_wick (hu : AllLp μ (fun x => x))
    (hc : ∀ a : ℝ, 0 < a → MomentCauchy μ (wickField h s (-a) D r)) :
    ∃ U : Little h s → Spectrum, SharedWick μ D r U := by
  classical
  choose W hw using fun a ha => wick_version hu (hc a ha)
  let F := coeff h (-1) ∘ W 1 zero_lt_one
  have hm : Measurable F := (coeff_embedding h _).measurable.comp (hw 1 zero_lt_one).meas
  let A := F ⁻¹' allNegative h
  have hA : MeasurableSet A := hm (allNegative_meas h)
  have hfull : ∀ᵐ x ∂μ, x ∈ A := by
    have hb (j : ℕ) : ∀ᵐ x ∂μ, F x ∈ Set.range (coeff h (-(1/((j:ℝ)+1)))) := by
      filter_upwards [(hw 1 zero_lt_one).agrees (hw (1/((j:ℝ)+1)) (by positivity))] with x hx
      exact ⟨_,hx.symm⟩
    exact (ae_all_iff.mpr hb).mono fun _ hx => Set.mem_iInter.mpr hx
  let U := A.indicator F
  have hU : Measurable U := hm.indicator hA
  refine ⟨U,hU,fun a ha => ?_⟩
  have hu' (x) : U x ∈ Set.range (coeff h (-a)) := by
    by_cases hx : x ∈ A
    · rw [show U x = F x from Set.indicator_of_mem hx _]
      exact allNegative.mem hx ha
    rw [show U x = 0 from Set.indicator_of_notMem hx _]
    exact ⟨0,coeff_zero _ _⟩
  choose V hV using hu'
  have hv : Measurable V := (coeff_embedding h _).measurable_comp_iff.mp
    (by rw [show coeff h (-a) ∘ V = U from funext hV]; exact hU)
  refine ⟨V,(hw a ha).congr hv ?_,hV⟩
  filter_upwards [hfull,(hw 1 zero_lt_one).agrees (hw a ha)] with x hx he
  apply coeff_injective h (-a)
  rw [hV,show U x = F x from Set.indicator_of_mem hx _]
  exact he.symm

theorem GridLimit.shared {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {m : ℕ → ℤ} {β C : ℕ → ℝ} {d b : ℝ}
    (hl : GridLimit h size K β m d b s μ) (hs : s < 0)
    (hn : Tendsto size atTop atTop)
    (hx : extendedMoments h size K β m (fun n => (K n).gridX d b))
    (hw : StaticApproximation h size K β m D d b C r) :
    ∃ U : Little h s → Spectrum, SharedWick μ D r U :=
  shared_wick (hl.allLp hs hx) fun _ ha => hl.wick_cauchy hn ha hw

end Kawasaki
