import Kawasaki.DynkinApprox

/-! Joint laws with each of the two martingales in p:subseq-mp. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
open JumpSystem
variable {T t : ℝ} {Ω : ℕ → Type} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {S B : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, Fintype (B n)]
    {J : ∀ n, JumpSystem (S n) (B n)} {ℓ : ∀ n, (J n).Schedule}
    {X : ∀ n, ℝ → Ω n → S n} {hx : ∀ n, Chain (ℓ n) (μ n) (X n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {F : ∀ n, S n → E}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {hm : ∀ t, Measurable (Y t)}
    {hc : ∀ w, ContinuousOn (fun r => Y r w) (Ici 0)}
    {f g : ∀ n, S n → ℝ} {v u : E → ℝ} {b : ℕ → E → ℝ}
    {A D : ℝ → W → ℝ}

def bracketArray (J : ∀ n, JumpSystem (S n) (B n)) (X : ∀ n, ℝ → Ω n → S n)
    (f g : ∀ n, S n → ℝ) :=
  fun n => (J n).compensator (X n) (f n) (g n) 0

def productArray (J : ∀ n, JumpSystem (S n) (B n)) (X : ∀ n, ℝ → Ω n → S n)
    (f g : ∀ n, S n → ℝ) :=
  fun n => (J n).covResidual (X n) (f n) (g n) 0

def corrected (M L : ℝ → W → ℝ) (c : ℝ) (t : ℝ) (w : W) := M t w * L t w - t*c

structure BracketTest (μ : ∀ n, Measure (Ω n)) (X : ∀ n, ℝ → Ω n → S n)
    (J : ∀ n, JumpSystem (S n) (B n)) (T : ℝ) (f g : ∀ n, S n → ℝ) (c : ℝ) : Prop where
  conv : ∀ t ∈ Icc 0 T, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => (μ n).real {w | δ < dist (bracketArray J X f g n t w) (t*c)}) atTop (𝓝 0)
  bound : ∀ t ∈ Icc 0 T, SecondBound μ (fun n => bracketArray J X f g n t)

namespace ChainLimit
variable {c : ℝ} {b' : ℕ → E → ℝ} {A' D' : ℝ → W → ℝ}
    (hl : ChainLimit hx F P hm hc T)
    (hu : DriftTest μ X J F P Y T f v b A)
    (hd : AdaptedVersion P (naturalPast hm) T A D)
    (hu' : DriftTest μ X J F P Y T g u b' A')
    (hd' : AdaptedVersion P (naturalPast hm) T A' D')
    (hk : BracketTest μ X J T f g c)
include hl hu hd

theorem joint_martingale (ht : t ∈ Icc 0 T) :
    JointAt μ (fun n => (hx n).window T (F n)) P (continuousWindow Y hc T)
      (dynkinArray J X f) (fluctuation Y v D) t := by
  have hi := ApproxLaw.exact_map hl.weak measurable_id
    (ae_of_all _ fun _ => continuousAt_id)
  have ha := hl.approx hu hd ht
  exact ⟨(hi.pair ha).weak hl.weak,(hu.fourth t ht).second ha.1⟩

include hu' hd' hk in
theorem joint_corrected (ht : t ∈ Icc 0 T) :
    JointAt μ (fun n => (hx n).window T (F n)) P (continuousWindow Y hc T)
      (productArray J X f g) (corrected (fluctuation Y v D) (fluctuation Y u D') c) t := by
  have hi := ApproxLaw.exact_map hl.weak measurable_id
    (ae_of_all _ fun _ => continuousAt_id)
  have ha := hl.approx hu hd ht
  have hb := hl.approx hu' hd' ht
  have hm' (n) : Measurable (bracketArray J X f g n t) :=
    ((hx n).compensator_adapted (f n) (g n) 0 t).measurable.mono ((hx n).past.le t) le_rfl
  have hc' := ApproxLaw.const (P := P) (fun n => (hx n).window T (F n))
    (continuousWindow Y hc T) hm' _ (hk.conv t ht)
  have he := (hi.pair ((ha.pair hb).pair hc')).weak hl.weak
  let G (x : DPath T E × (ℝ × ℝ) × ℝ) := (x.1,x.2.1.1*x.2.1.2-x.2.2)
  have hg : Continuous G := by unfold G; fun_prop
  exact ⟨he.continuous hg,((hu.fourth t ht).product (hu'.fourth t ht) ha.1 hb.1).sub
    (hk.bound t ht) (fun n => (ha.1 n).mul (hb.1 n)) hm'⟩

end ChainLimit
end Kawasaki
