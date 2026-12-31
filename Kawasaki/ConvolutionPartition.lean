import Kawasaki.ConvolutionCylindrical

/-! Recover an array of Brownian observations from its consecutive differences and its anchored value at time zero. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}

def differences (j : Fin (n+1)) (x : ι → Fin (n+1) → ℝ) :
    (ι → ℝ) × (ι × Fin n → ℝ) :=
  (fun i => x i j, fun k => x k.1 k.2.succ - x k.1 k.2.castSucc)

theorem differences_embedding (j : Fin (n+1)) :
    MeasurableEmbedding (differences (ι := ι) j) := by
  apply Measurable.measurableEmbedding (by unfold differences; fun_prop)
  intro x y h
  have he (i : ι) (k : Fin (n+1)) : x i k - y i k = x i 0 - y i 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hh : x i k.succ - x i k.castSucc = y i k.succ - y i k.castSucc :=
        congrFun (congrArg Prod.snd h) (i,k)
      linarith
  funext i k
  have hj : x i j = y i j := congrFun (congrArg Prod.fst h) i
  linarith [he i k,he i j]

def observations (B : RealMode → ℝ → Ω → ℝ) (f : ι → RealMode)
    (t : Fin (n+1) ↪o ℝ) (w : Ω) (i : ι) (k : Fin (n+1)) := B (f i) (t k) w

omit [IsProbabilityMeasure P] [Fintype ι] in
theorem TwoSided.observations_meas (h : TwoSided P B) (f : ι → RealMode)
    (t : Fin (n+1) ↪o ℝ) : Measurable (observations B f t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => h.measurable _ _

omit [IsProbabilityMeasure P] in
theorem TwoSided.partition (h : TwoSided P B) {f : ι → RealMode}
    (hf : Function.Injective f) (t : Fin (n+1) ↪o ℝ) {j : Fin (n+1)} (hj : t j = 0) :
    (P.map (observations B f t)).map (differences j) =
    (normalProduct (fun k : ι × Fin n => t k.2.succ - t k.2.castSucc)).map
      (fun z => ((0 : ι → ℝ),z)) := by
  have hd (i l : Fin n) (hil : i < l) :
      Disjoint (Ioc (t i.castSucc) (t i.succ)) (Ioc (t l.castSucc) (t l.succ)) :=
    Set.disjoint_left.mpr fun x hx hy =>
      not_lt.mpr (hx.2.trans (t.monotone (Fin.succ_le_castSucc_iff.mpr hil))) hy.1
  have hi := h.increments (ι × Fin n) (fun k => f k.1) (fun k => t k.2.castSucc)
    (fun k => t k.2.succ) (fun _ => t.monotone Fin.castSucc_lt_succ.le) (by
      rintro ⟨i,l⟩ ⟨i',l'⟩ hn
      by_cases he : i = i'
      · subst i'
        have hl : l ≠ l' := fun e => hn (by rw [e])
        exact Or.inr (hl.lt_or_gt.elim (hd l l') (fun h => (hd _ _ h).symm))
      exact Or.inl (hf.ne he))
  rw [Measure.map_map (differences_embedding j).measurable (h.observations_meas f t),
    ← hi.map_eq,Measure.map_map (by fun_prop) hi.measurable]
  congr 1
  funext w
  simp [differences,observations,hj,h.zero]
  rfl

end Kawasaki.Convolution

