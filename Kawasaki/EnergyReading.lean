import Kawasaki.EnergyNoise

/-! A path determines its input. On the compatible set this is injective,
even with the initial field stored solely as an H⁻¹ state. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {p q : Paths H T}

def selectedCube (ht : 0 ≤ T) (D χ : ℝ) (φ : ℕ → ℕ) (p : Paths H T) :=
  if χ = 0 then (0 : ℝ → Rough H) else values ht D φ 3 p

def readNoise (ht : 0 ≤ T) (D ν A χ : ℝ) (φ : ℕ → ℕ) (p : Paths H T) :=
  collectNoise ht (readWindow ht H D ν A χ φ p)

def input (ht : 0 ≤ T) (D ν A χ : ℝ) (φ : ℕ → ℕ) (p : Paths H T) :=
  (loc (extend ht p 0),readNoise ht D ν A χ φ p)

theorem input_meas (ht : 0 ≤ T) (H : Cutoff ρ) (D ν A χ : ℝ) (φ : ℕ → ℕ) :
    Measurable (input ht D ν A χ φ (H := H)) :=
  ((loc_cont H).measurable.comp (continuous_eval_const _).measurable).prodMk
    ((collectNoise_meas ht).comp (readWindow_meas ht D ν A χ φ))

theorem obs_cube (ht : 0 ≤ T) (D ν A χ : ℝ) (φ : ℕ → ℕ) (p : Paths H T) (i : RealMode) :
    obs ν A χ i (extend ht p) (selectedCube ht D χ φ p) =
      obs ν A χ i (extend ht p) (values ht D φ 3 p) := by
  by_cases hc : χ = 0
  · subst χ; funext t; simp only [obs,linear_velocity]
  rw [selectedCube,if_neg hc]

theorem readNoise_eq (ht : 0 ≤ T) (hp : p ∈ compatible ht H M D χ φ)
    (ν A : ℝ) (i : RealMode) (r : Window T) :
    readNoise ht D ν A χ φ p i r =
      obs ν A χ i (extend ht p) (selectedCube ht D χ φ p) r := by
  rw [obs_cube]
  apply collectNoise_eval (F := readWindow ht H D ν A χ φ p)
  intro j
  apply continuousOn_iff_continuous_restrict.mp
  by_cases hc : χ = 0
  · subst χ; exact linear_obs_cont ht (extend_cont ht _) _ _ _
  exact obs_cont (hp.2 hc).2 ν A χ j ht

theorem recover {x : Rough H} (hx : RealAt M x) : spectrum M (loc x) = data x :=
  spectrum_state ((little_bound H roughOrder x).sobolev H (by norm_num [roughOrder] :
      (-1:ℝ) < roughOrder)).1 hx.2 hx.1

theorem input_inj (ht : 0 ≤ T) (hn : 0 < ν) (hφ : StrictMono φ) :
    InjOn (input ht (H := H) D ν A χ φ) (compatible ht H M D χ φ) := by
  intro p hp q hq he
  apply compatible_inj ht hn (A := A) hφ (clock_dense ht) hp hq
  refine Prod.ext ?_ (funext fun i => funext fun n => ?_)
  · have ha : loc (extend ht p 0) = loc (extend ht q 0) := congrArg Prod.fst he
    exact ((recover (M := M) (hp.1 _ (left_mem_Icc.mpr ht))).symm.trans
      (congrArg (spectrum M) ha)).trans (recover (hq.1 _ (left_mem_Icc.mpr ht)))
  · have ha : readNoise ht D ν A χ φ p i (clock ht n) =
        readNoise ht D ν A χ φ q i (clock ht n) :=
      congrArg (fun y => y.2 i (clock ht n)) he
    rw [readNoise_eq ht hp,readNoise_eq ht hq,obs_cube,obs_cube] at ha
    exact ha

end Kawasaki.Energy

