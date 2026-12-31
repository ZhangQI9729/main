import Kawasaki.TorusSeries

/-! Smoothness of a torus function means smoothness of its periodic
lift to ℝ². In particular, every trigonometric polynomial is smooth. -/
open MeasureTheory UnitAddTorus Finset Real
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Kawasaki

def wrapT (x : Plane) : Torus :=
  fun i => ((if i = 0 then x.1 else x.2 : ℝ) : UnitAddCircle)

theorem wrapT_add (x y : Plane) : wrapT (x+y) = wrapT x + wrapT y := by
  ext i
  simp only [wrapT,Pi.add_apply,Prod.fst_add,Prod.snd_add]
  split <;> rw [AddCircle.coe_add]

theorem circle_lift (v : UnitAddCircle) : ∃ t : ℝ, |t| ≤ 1 ∧ (t:UnitAddCircle) = v := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
  exact ⟨x - round x, (abs_sub_round _).trans (by norm_num),
    by rw [AddCircle.coe_sub,circle_int,sub_zero]⟩

theorem wrapT_surj (v : Torus) : ∃ x : Plane, ‖x‖ ≤ 1 ∧ wrapT x = v := by
  obtain ⟨x,hx,he⟩ := circle_lift (v 0)
  obtain ⟨y,hy,he'⟩ := circle_lift (v 1)
  refine ⟨(x,y), by simpa [Prod.norm_def] using And.intro hx hy, ?_⟩
  ext i
  fin_cases i
  · exact he
  · exact he'

def SmoothT (f : C(Torus,ℂ)) := ContDiff ℝ ∞ (fun x : Plane => f (wrapT x))

theorem charT_smooth (k : Frequency) : SmoothT (charT k) := by
  simp only [SmoothT, charT,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,wrapT,
    if_true,one_ne_zero,if_false,fourier_coe_apply]
  have hx : ContDiff ℝ ∞ (fun x : Plane => (x.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun x : Plane => (x.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (ContDiff.cexp ((contDiff_const.mul hx).div_const _)).mul
    (ContDiff.cexp ((contDiff_const.mul hy).div_const _))

theorem trigSum_smooth (S : Finset Frequency) (u : Spectrum) : SmoothT (trigSum S u) := by
  simp only [SmoothT,trigSum_eval]
  exact ContDiff.sum fun k _ => contDiff_const.mul (charT_smooth k)

def translateT (w : Torus) (f : C(Torus,ℂ)) : C(Torus,ℂ) :=
  ⟨fun x => f (x+w), f.continuous.comp (continuous_id.add continuous_const)⟩

def differenceT (w : Torus) (f : C(Torus,ℂ)) : ℕ → C(Torus,ℂ)
  | 0 => f
  | m+1 => translateT w (differenceT w f m) - differenceT w f m

theorem fourierT_translate (w : Torus) (f : C(Torus,ℂ)) (k : Frequency) :
    fourierT (translateT w f) k = charT k w * fourierT f k := by
  rw [fourierT,fourierT, ← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ w]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change f (x+w) * conj (charT k x) = _
  simp only [charT_translate,map_mul,← Complex.inv_eq_conj (charT_abs k w)]
  have h : charT k w ≠ 0 := norm_pos_iff.mp (by simp)
  field_simp

theorem fourierT_difference (w : Torus) (f : C(Torus,ℂ)) (m : ℕ) (k : Frequency) :
    fourierT (differenceT w f m) k = (charT k w - 1)^m * fourierT f k := by
  induction m with
  | zero => simp [differenceT]
  | succ m ih =>
    rw [differenceT,fourierT_sub,fourierT_translate,ih,pow_succ]
    ring

theorem differenceT_apply (l : ℂ →ₗ[ℝ] ℝ) (w : Plane) (f : C(Torus,ℂ)) (m : ℕ) (x : Plane) :
    l (differenceT (wrapT w) f m (wrapT x)) = forward w (fun z => l (f (wrapT z))) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [differenceT,ContinuousMap.sub_apply,map_sub,translateT,ContinuousMap.coe_mk,
      ← wrapT_add,ih,forward]

end Kawasaki
