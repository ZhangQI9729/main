import Kawasaki.PathCompactness
import Kawasaki.FieldModulus

/-! Tightness and the ordinary modulus criterion for J₁. Probability
estimates are valid for outer probabilities as well. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : Type} [MetricSpace E] {T : ℝ}
    {Y : ∀ n, ℝ → Ω n → E} {Z : ∀ n, Ω n → DPath T E}

def Represents (Y : ∀ n, ℝ → Ω n → E) (Z : ∀ n, Ω n → DPath T E) :=
  ∀ n w t, Z n w t = Y n t w

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, IsProbabilityMeasure (μ n)] in
theorem Represents.small (hz : Represents Y Z) {n : ℕ} {w : Ω n} {h r : ℝ}
    (he : w ∉ oscEvent (Y n) T h r) : DPath.SmallOsc (Z n w) h r := by
  intro t s ht
  rw [hz,hz]
  rw [Subtype.dist_eq,Real.dist_eq] at ht
  exact le_of_not_gt fun hh => he ⟨t,t.property,s,s.property,ht,hh⟩

theorem Modulus.tight [CompleteSpace E] (h : Modulus μ Y T) (hz : Represents Y Z) (hT : 0 ≤ T)
    (hc : ∀ n, CompactLaw (μ n) (Z n))
    (ht : ∀ t : Window T, TightFamily μ (fun n => Y n t)) :
    TightFamily μ Z := by
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨u,hu,c,hu',hcu⟩ := posSumOfEncodable he ℕ
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  letI : Nonempty (Window T) := ⟨⟨0,le_rfl,hT⟩⟩
  let d := denseSeq (Window T)
  choose K hk hK using fun i => ht (d i) _ (hu i)
  choose C hc' hC using fun n => hc n _ he
  choose δ hδ hδ' using fun k => h (r k) (hr k) (u k) (hu k)
  choose N hN using fun k => eventually_atTop.mp (hδ' k)
  let A (n : ℕ) := {f ∈ C n | (∀ i, f (d i) ∈ K i) ∧
    ∀ k, N k ≤ n → DPath.SmallOsc f (δ k) (r k)}
  have ha : IsCompact (closure (⋃ n, A n)) := by
    refine DPath.compact_closure (denseRange_denseSeq _) hk hc' (fun _ _ hf => hf.1)
      (fun _ _ hf => hf.2.1) ?_
    intro b hb
    obtain ⟨k,hk'⟩ := exists_nat_one_div_lt hb
    refine ⟨δ k,hδ k,?_⟩
    filter_upwards [eventually_ge_atTop (N k)] with n hn f hf x y hxy
    exact (hf.2.2 k hn x y hxy).trans hk'.le
  refine ⟨_,ha,fun n => ?_⟩
  let B (i : ℕ) := {w | Y n (d i) w ∉ K i}
  let D (k : ℕ) := {w | N k ≤ n ∧ w ∈ oscEvent (Y n) T (δ k) (r k)}
  have hb : (μ n).real (⋃ i, B i) ≤ ε/3 :=
    (countable_union_bound B hu'.summable (fun _ hw => mem_iUnion.mp hw) (fun i => hK i n)).trans
      (hu'.tsum_eq.le.trans hcu)
  have hd : (μ n).real (⋃ i, D i) ≤ ε/3 := by
    refine (countable_union_bound D hu'.summable (fun _ hw => mem_iUnion.mp hw) ?_).trans
      (hu'.tsum_eq.le.trans hcu)
    intro k
    by_cases hh : N k ≤ n
    · exact (measureReal_mono (fun w hw => hw.2) (measure_ne_top _ _)).trans (hN k n hh)
    simpa [D,hh] using (hu k).le
  have htotal := (measureReal_union_le (μ := μ n) {w | Z n w ∉ C n} ((⋃ i, B i) ∪ ⋃ k, D k)).trans
    (add_le_add (hC n) ((measureReal_union_le _ _).trans (add_le_add hb hd)))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (htotal.trans (by linarith))
  intro w hw
  by_contra hbad
  simp only [mem_union,mem_setOf_eq,mem_iUnion,B,D] at hbad
  push Not at hbad
  apply hw
  apply subset_closure
  apply mem_iUnion.mpr
  refine ⟨n,hbad.1,fun i => ?_,fun k hkn => hz.small (hbad.2.2 k hkn)⟩
  rw [hz]
  exact hbad.2.1 i

end Kawasaki
