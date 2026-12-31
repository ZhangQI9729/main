import Kawasaki.GridAverage

/-! e:kbond. Two symmetric averages, one over the actual interaction
and one over the uniform projection. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def edges (K : Kac (Grid N)) (F : Grid N → Grid N → ℝ) :=
  av (fun i => ∑ j, K.K i j * F i j)

theorem edges_swap (K : Kac (Grid N)) (F : Grid N → Grid N → ℝ) :
    edges K (fun i j => F j i) = edges K F := by
  rw [edges,edges,av,av,sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [K.symm]

theorem edges_mono {F G : Grid N → Grid N → ℝ} (K : Kac (Grid N))
    (h : ∀ i j, F i j ≤ G i j) : edges K F ≤ edges K G :=
  av_mono fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (K.nonneg _ _)

theorem edges_abs (K : Kac (Grid N)) (F : Grid N → Grid N → ℝ) :
    |edges K F| ≤ edges K (fun i j => |F i j|) := by
  apply (av_abs _).trans
  refine av_mono fun i => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (K.nonneg _ _)]

theorem edges_add (K : Kac (Grid N)) (F G : Grid N → Grid N → ℝ) :
    edges K (fun i j => F i j + G i j) = edges K F + edges K G := by
  simp only [edges,mul_add,sum_add_distrib,av_add]

theorem edges_sub (K : Kac (Grid N)) (F G : Grid N → Grid N → ℝ) :
    edges K (fun i j => F i j - G i j) = edges K F - edges K G := by
  simp only [edges,mul_sub,sum_sub_distrib,av_sub]

theorem edges_scale (K : Kac (Grid N)) (t : ℝ) (F : Grid N → Grid N → ℝ) :
    edges K (fun i j => t * F i j) = t * edges K F := by
  simp only [edges,mul_left_comm (K.K _ _) t,← mul_sum,av_mul]

theorem edges_left (K : Kac (Grid N)) (f : Grid N → ℝ) :
    edges K (fun i _ => f i) = av f := by simp only [edges,← sum_mul,K.mass,one_mul]

theorem edges_apply (K : Kac (Grid N)) (f g : Grid N → ℝ) :
    edges K (fun i j => f i * g j) = av (fun i => f i * K.apply g i) := by
  simp only [edges,Kac.apply,mul_left_comm (K.K _ _) (f _),← mul_sum]

def bond (K : Kac (Grid N)) (f g : Grid N → ℝ) :=
  av (fun i => f i * g i) - av (fun i => f i * K.apply g i)

theorem bond_identity (K : Kac (Grid N)) (f g : Grid N → ℝ) :
    edges K (fun i j => (f i-f j)*(g i-g j)) = 2*bond K f g := by
  have he : edges K (fun _ j => f j*g j) = av (fun i => f i*g i) :=
    (edges_swap K (fun i _ => f i*g i)).trans (edges_left _ _)
  have ht := edges_swap K (fun i j => f i*g j)
  simp only [sub_mul,mul_sub,edges_sub,he,ht,edges_left,edges_apply,bond]
  ring

def testCov (f g : Grid N → ℝ) := av (fun i => f i*g i) - av f * av g

theorem uniform_identity (f g : Grid N → ℝ) :
    av (fun i => av (fun j => (f i-f j)*(g i-g j))) = 2*testCov f g := by
  simp only [sub_mul,mul_sub,av_sub,av_const,av_right,av_mul,testCov]
  ring

theorem lead (hp : Even p) (hp' : 2 ≤ p) (hy : ∑ i, y i = 0) :
    momentGrid y (p+2) ≤ 2^p*8 * testCov (y^(p-1)) (y^3) := by
  have he : av y = 0 := by rw [av,hy,mul_zero]
  have hb (i : Grid N) : |y i|^(p+2) ≤ av (fun j => |y i-y j|^(p+2)) := by
    have ht := av_abs (fun j => y i-y j)
    rw [av_sub,av_const,he,sub_zero] at ht
    exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans (av_pow _ fun _ => abs_nonneg _)
  apply (av_mono hb).trans
  apply le_trans (av_mono fun i => av_mono fun j => cubic_coercive hp hp' (y i) (y j))
  simp only [av_mul]
  have hu := uniform_identity (y^(p-1)) (y^3)
  simp only [Pi.pow_apply] at hu
  rw [hu]
  exact le_of_eq (by ring)

end Kawasaki.Auxiliary
