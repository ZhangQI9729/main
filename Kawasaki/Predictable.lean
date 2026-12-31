import Kawasaki.DynkinBracket
import Mathlib.Probability.Process.Predictable

/-! Predictability of continuous adapted processes and of left limits
on a half-line, with the initial value at its left endpoint. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {a : ℝ}

def beforeTime (a : ℝ) (n : ℕ) (t : ℝ) :=
  max a (((⌈t*((n:ℝ)+1)⌉ : ℝ)-1)/((n:ℝ)+1))

theorem beforeTime_estimate (n : ℕ) {t : ℝ} (ht : a ≤ t) :
    t - 1/((n:ℝ)+1) ≤ beforeTime a n t ∧ beforeTime a n t ≤ t ∧
    (a < t → beforeTime a n t < t) := by
  have hn : (0:ℝ)<n+1 := by positivity
  obtain ⟨hl,hr⟩ := Int.ceil_eq_iff.mp (rfl : ⌈t*((n:ℝ)+1)⌉ = ⌈t*((n:ℝ)+1)⌉)
  have hlt := (div_lt_iff₀ hn).mpr hl
  unfold beforeTime
  refine ⟨le_max_of_le_right ?_,max_le ht hlt.le,fun h => max_lt h hlt⟩
  rw [le_div_iff₀ hn,sub_mul,div_mul_cancel₀ _ hn.ne']
  linarith

theorem beforeTime_limit {t : ℝ} (ht : a ≤ t) :
    Tendsto (fun n => beforeTime a n t) atTop (𝓝 t) := by
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
  rw [sub_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    (fun n => (beforeTime_estimate n ht).1) (fun n => (beforeTime_estimate n ht).2.1)

def tick (a : ℝ) (n : ℕ) (k : ℤ) : Set.Ici a :=
  ⟨max a ((k:ℝ)/((n:ℝ)+1)),Set.mem_Ici.mpr (le_max_left _ _)⟩

theorem tick_iff (n : ℕ) (k : ℤ) {t : Set.Ici a} :
    t ∈ Set.Ioc (tick a n (k-1)) (tick a n k) ↔
      a < t.val ∧ ⌈t.val*((n:ℝ)+1)⌉ = k := by
  have hn : (0:ℝ)<n+1 := by positivity
  change (max a (((k-1:ℤ):ℝ)/((n:ℝ)+1)) < t.val ∧
    t.val ≤ max a ((k:ℝ)/((n:ℝ)+1))) ↔ _
  rw [max_lt_iff,le_max_iff,Int.ceil_eq_iff,Int.cast_sub,Int.cast_one,
    div_lt_iff₀ hn,le_div_iff₀ hn]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.resolve_left h.1.1.not_ge⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,.inr h.2.2⟩⟩

variable {Ω : Type} {m : MeasurableSpace Ω}

def afterStart (𝓕 : Filtration ℝ m) (a : ℝ) : Filtration (Set.Ici a) m where
  seq t := 𝓕 t
  mono' _ _ h := 𝓕.mono h
  le' t := 𝓕.le t

theorem predictable_step {𝓕 : Filtration ℝ m} {U : ℝ → Ω → ℝ}
    (h : StronglyAdapted 𝓕 U) (a : ℝ) (n : ℕ) :
    IsPredictable (afterStart 𝓕 a) (fun t => U (beforeTime a n t.val)) := by
  classical
  apply Measurable.stronglyMeasurable
  intro A hA
  have he : (Function.uncurry (fun t : Set.Ici a => U (beforeTime a n t.val))) ⁻¹' A =
      ({(⊥ : Set.Ici a)} ×ˢ (U a ⁻¹' A)) ∪
      ⋃ k : ℤ, Set.Ioc (tick a n (k-1)) (tick a n k) ×ˢ
        (U (tick a n (k-1)).val ⁻¹' A) := by
    ext ⟨t,w⟩
    simp only [Set.mem_preimage,Function.uncurry,Set.mem_union,Set.mem_prod,
      Set.mem_singleton_iff,Set.mem_iUnion,tick_iff]
    have heq (k : ℤ) (hk : ⌈t.val*((n:ℝ)+1)⌉ = k) :
        beforeTime a n t.val = (tick a n (k-1)).val := by
      simp only [beforeTime,hk,tick,Int.cast_sub,Int.cast_one]
    rcases (Set.mem_Ici.mp t.property).eq_or_lt with ht|ht
    · have hb : t = ⊥ := Subtype.ext ht.symm
      have hx : beforeTime a n t.val = a :=
        le_antisymm ((beforeTime_estimate n (Set.mem_Ici.mp t.property)).2.1.trans_eq ht.symm) (le_max_left _ _)
      rw [hx]
      simp [hb]
    · refine ⟨fun hu => .inr ⟨_,⟨ht,rfl⟩,by rwa [← heq _ rfl]⟩,?_⟩
      rintro (⟨he,_⟩|⟨k,⟨_,hk⟩,hu⟩)
      · exact (ht.ne (congrArg Subtype.val he.symm)).elim
      · rwa [heq _ hk]
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod (𝓕 := afterStart 𝓕 a)
    ((h a).measurable hA)).union (MeasurableSet.iUnion fun k =>
      measurableSet_predictable_Ioc_prod _ _ ((h _).measurable hA))

theorem predictable_limit {𝓕 : Filtration ℝ m} {U : ℝ → Ω → ℝ}
    (h : StronglyAdapted 𝓕 U) {V : Set.Ici a → Ω → ℝ}
    (he : ∀ t w, Tendsto (fun n => U (beforeTime a n t.val) w) atTop (𝓝 (V t w))) :
    IsPredictable (afterStart 𝓕 a) V := by
  apply stronglyMeasurable_of_tendsto atTop (fun n => predictable_step h a n)
  exact tendsto_pi_nhds.mpr fun p => he p.1 p.2

theorem predictable_continuous {𝓕 : Filtration ℝ m} {U : ℝ → Ω → ℝ}
    (h : StronglyAdapted 𝓕 U) (hc : ∀ w, Continuous (fun t => U t w)) (a : ℝ) :
    IsPredictable (afterStart 𝓕 a) (fun t => U t.val) :=
  predictable_limit h fun t w => ((hc w).tendsto t.val).comp (beforeTime_limit (Set.mem_Ici.mp t.property))

end Kawasaki.JumpSystem
