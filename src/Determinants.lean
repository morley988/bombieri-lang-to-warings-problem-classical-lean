import Charts
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Valuation.Integral

-- GeneralRows
section UnitGeneralRows
/-! Complete the vertical rows after killing all q parameters. -/
open Varying Set
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)

open CubicUniform (IntegralForm LiftTheorem integral_bracket extends_direction rows_independent append_rows bracket mixed)
variable {k E τ : Type} [Field k] [Field E] [Algebra k E] [CharZero k] [CharZero E] {q D j m : ℕ}

def GoodRow (c : Fin q → k) (A : Abs E) : Prop :=
  ∃ β : Abs k, Extends β A ∧ ∀ r, β (c r) = 0

def goodVectors (u : Fin D → E) (c : Fin q → k) : Set (Fin D → E) :=
  {x | ∃ A : Abs E, GoodRow c A ∧ (fun i => A (u i)) = x}

theorem constant_independent {u : Fin D → E} {c : Fin q → k}
    (hi : AlgebraicIndependent ℚ (graphTuple u c)) : AlgebraicIndependent ℚ c := by
  have : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k E)
    (hi.comp Sum.inr Sum.inr_injective)

theorem good_span {u : Fin D → E} {c : Fin q → k}
    (hi : AlgebraicIndependent ℚ (graphTuple u c)) {t : τ → E}
    (ht : IsTranscendenceBasis k t) : Submodule.span E (goodVectors u c) = ⊤ := by
  classical
  have : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨S,hS,hs⟩ := extend_independent (constant_independent hi)
  let s : S → k := Subtype.val
  let b := Sum.elim t (algebraMap k E ∘ s)
  have hb : IsTranscendenceBasis ℚ b := hs.sumElim_comp ht
  choose d hd using fun a : τ ⊕ S => deriv_of_values hb (Function.update (fun _ => (0:E)) a 1)
  choose β hβ using fun a => extends_direction hs (t := t) (d a) a (hd a)
  refine top_unique fun v _ => ?_
  obtain ⟨A,hA⟩ := prescribe hi (Sum.elim v 0)
  have ha (r : Fin q) : A (algebraMap k E (c r)) = 0 := hA (Sum.inr r)
  obtain ⟨T,hT⟩ := finite_evaluation hb u A d hd
  have he : v = ∑ a ∈ T, A (b a) • (fun i => d a (u i)) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (hA (Sum.inl i)).symm.trans (hT i)
  rw [he]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases hz : A (b a) = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨d a,⟨β a,hβ a,fun r => ?_⟩,rfl⟩
  let l : τ ⊕ S := Sum.inr ⟨c r,hS ⟨r,rfl⟩⟩
  have hl : b l = algebraMap k E (c r) := rfl
  have hn : l ≠ a := fun h => hz (by rw [← h,hl,ha])
  apply (algebraMap k E).injective
  rw [map_zero,← hβ a,← hl,hd,Function.update_of_ne hn]

theorem complete {u : Fin (j+m) → E} {c : Fin q → k}
    (hi : AlgebraicIndependent ℚ (graphTuple u c)) {a : Fin j → Fin (j+m)}
    (ht : IsTranscendenceBasis k (u ∘ a)) {δ : Fin j → Derivation k E E}
    (hd : Dual k (u ∘ a) δ) :
    ∃ H : Fin m → Abs E, (∀ i, GoodRow c (H i)) ∧ bracket (mixed δ H) u ≠ 0 := by
  obtain ⟨A,hA,hv,hh⟩ := append_rows _ (rows_independent hd) _ (good_span hi ht) m le_rfl
  choose H hH he using hh
  refine ⟨H,hH,?_⟩
  have e : Matrix.of (fun i b => mixed δ H i (u b)) = Matrix.of A := by
    apply Matrix.ext
    intro i b
    simp only [Matrix.of_apply,mixed]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · rw [Fin.append_left,hv]
      rfl
    · rw [Fin.append_right,← he]
  unfold bracket
  rw [e]
  have hunit : IsUnit (Matrix.of A) := Matrix.linearIndependent_rows_iff_isUnit.mp hA
  exact ((Matrix.of A).isUnit_iff_isUnit_det.mp hunit).ne_zero

theorem GoodRow.kill {c : Fin q → k} {A : Abs E} (h : GoodRow c A) (r : Fin q) :
    A (algebraMap k E (c r)) = 0 := by
  obtain ⟨β,hβ,hc⟩ := h
  rw [hβ,hc,map_zero]

theorem mixed_kills {c : Fin q → k} (δ : Fin j → Derivation k E E) (H : Fin m → Abs E)
    (h : ∀ i, GoodRow c (H i)) (l : Fin (j+m)) (r : Fin q) :
    mixed δ H l (algebraMap k E (c r)) = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [mixed,Fin.append_left,Derivation.restrictScalars_apply,Derivation.map_algebraMap]
  · rw [mixed,Fin.append_right]
    exact (h i).kill r

def Chart (B : Data q D) (d : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin q → k) (n : k),
    AlgebraicIndependent ℚ (graphTuple u c) →
    (∑ a, (B.w a : E) * (algebraMap k E (c a) + ∑ i, (B.mat a i : E) * u i ^ d) ^ q) = algebraMap k E n →
    ∀ V : ValuationSubring E, (∀ z : k, algebraMap k E z ∈ V) →
    ∀ F : Fin D → Abs E, (∀ i r, F i (algebraMap k E (c r)) = 0) →
    IntegralForm V F (bracket F u) ∧ ∀ i, IntegralForm V F (bracket F u * u i)

theorem Chart.geometry {B : Data q D} {d : ℕ} (lift : LiftTheorem) (chart : Chart B d) :
    Geometry B d := by
  intro k E _ _ _ _ _ u c n hgen hi he j a ht δ hd
  have hle : j ≤ D := by
    simpa only [Fintype.card_fin,Module.finrank_pi] using (rows_independent hd).fintype_card_le_finrank
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨H,hH,hn⟩ := complete hi ht hd
  let F := mixed δ H
  have test : LiftTests k E := lift k E (by
    rw [← hgen]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
  have hH0 (i) : CubicUniform.GoodRow (fun _ => (0:k)) (H i) := by
    obtain ⟨β,hβ,_⟩ := hH i
    exact ⟨β,hβ,fun _ => map_zero _⟩
  have hlocal (z : E) (hz : ∀ V : ValuationSubring E, (∀ r : k, algebraMap k E r ∈ V) →
      IntegralForm V F z) : AllRegular δ z := by
    intro V hv
    exact hz V hv _ IntegralJac.zero (fun _ _ => IntegralJac.add)
      (fun _ ha _ => IntegralJac.mul ha) (integral_bracket test ht hd H hH0 V hv)
  have reg := fun V hv => chart k E u c n hi he V hv F (mixed_kills δ H hH)
  exact ⟨_,hn,hlocal _ (fun V hv => (reg V hv).1),
    fun q => hlocal _ (fun V hv => (reg V hv).2 (a q))⟩


#print axioms Chart.geometry

end
end DiagonalUniform

end UnitGeneralRows

-- GeneralMatrix
section UnitGeneralMatrix
/-! A matrix for every rational diagonal form of degree q in q variables. -/
open BLWaring.Geometry MvPolynomial
namespace DiagonalUniform
noncomputable section
variable {D d q : ℕ}

def coeff (B : Data q D) (E : Type) [Field E] : Fin q → Fin D → E :=
  fun i j => (B.mat i j : E)

def weight (B : Data q D) (E : Type) [Field E] : Fin q → E :=
  fun i => (B.w i : E)

theorem weight_ne (B : Data q D) (E : Type) [Field E] [CharZero E] (i) :
    weight B E i ≠ 0 := Rat.cast_ne_zero.mpr (B.hw i)

def GoodMatrix (B : Data q D) : Prop :=
  ∀ (E : Type) [Field E] [CharZero E], IndependentColumns (coeff B E) ∧
    TransverseColumns (weight B E) (coeff B E)

theorem good_matrix (D : ℕ) (hq : 3 ≤ q) (w : Fin q → ℚ) (hw : ∀ i, w i ≠ 0) :
    ∃ B : Data q D, B.w = w ∧ GoodMatrix B := by
  obtain ⟨t,_,ht⟩ := exists_good_matrix_avoiding (by omega) w hw D 1 one_ne_zero
  refine ⟨⟨hq,w,hw,fun i j => (t (i,j) : ℤ)⟩,rfl,?_⟩
  intro E _ _
  apply column_conditions_of_tests
  intro J h
  have ha := (map_ne_zero_iff (algebraMap ℚ E) (algebraMap ℚ E).injective).mpr (ht J h)
  rw [map_columnTest] at ha
  have hc (z : ℚ) : algebraMap ℚ E z = (z:E) := by simp
  simp only [map_natCast] at ha
  unfold weight
  simpa only [coeff,hc,Int.cast_natCast] using ha

theorem polynomial_nonzero (B : Data q D) (hd : 0 < d) : polynomial B d ≠ 0 := by
  let u : Fin D → ℚ := fun _ => 0
  let j : Fin q := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) B.hq⟩
  let c : Fin q → ℚ := fun a => if a = j then 1 else 0
  intro h
  have he := polynomial_eval (B:=B) (d:=d) u c
  rw [h,map_zero] at he
  have hq : q ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 3) B.hq).ne'
  simp [u,c,zero_pow hd.ne',ite_pow,zero_pow hq] at he
  exact B.hw j he.symm

theorem level_nonzero {k E : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    {B : Data q D} {u : Fin D → E} {c : Fin q → k} {n : E}
    (hd : 0 < d) (hi : AlgebraicIndependent ℚ (graphTuple u c))
    (he : (∑ a, (B.w a : E) * (algebraMap k E (c a) + ∑ i, (B.mat a i : E) * u i ^ d) ^ q) = n) :
    n ≠ 0 := by
  intro hn
  apply polynomial_nonzero B hd
  apply hi
  rw [polynomial_eval,he,hn,map_zero]

#print axioms good_matrix

end
end DiagonalUniform

end UnitGeneralMatrix

-- GeneralResidue
section UnitGeneralResidue
/-! The nonzero residual case admits an active direction away from the pole. -/
open BLWaring.Geometry Finset
namespace DiagonalUniform
noncomputable section
variable {K : Type} [Field K] [CharZero K] {q D d : ℕ} {B : Data q D}

theorem off_pole (hB : GoodMatrix B) (hd : 2 ≤ d) (v : Fin D → K)
    (p : Fin D) (hp : v p = 1) (y : Fin q → K)
    (hy : y = liftValue (coeff B K) d v) (hf : ∑ a, weight B K a * y a ^ q = 0) (hn : y ≠ 0) :
    ∃ i, i ≠ p ∧ v i ≠ 0 ∧ (∑ a, weight B K a * ((q:K) * (y a)^(q-1)) * (B.mat a i : K)) ≠ 0 := by
  classical
  have hq := B.hq
  let g := gradient (weight B K) y
  let C := coeff B K
  have g0 : g y = 0 := by
    rw [show g = _ from rfl,gradient_apply,diagonalDerivative]
    have ha (i) : weight B K i * ((q:K)*y i^(q-1)) * y i =
        (q:K) * (weight B K i * y i^q) := by
      have hh : y i^(q-1)*y i = y i^q := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      rw [← hh]
      ring
    simp_rw [ha,← Finset.mul_sum,hf,mul_zero]
  obtain ⟨hI,hT⟩ := hB K
  have hit : ∃ i ∈ active v, g (col C i) ≠ 0 := by
    rcases lt_or_ge #(active v) q with hs | hs
    · simp only [g,gradient_apply]
      apply hT _ hs y _ hn
      · simpa [formValue] using hf
      rw [hy]
      exact lift_mem_span C (by omega) v
    exact not_annihilate_spanning (spans_of_card_ge hI _ hs)
      (gradient_nonzero (by omega) _ _ (weight_ne B K) hn)
  have hh : ∃ i ∈ active v, i ≠ p ∧ g (col C i) ≠ 0 := by
    by_contra! h
    have hy' : y = ∑ i ∈ active v, v i ^ d • col C i := hy.trans (lift_eq_sum_active C (by omega) v)
    have e := congrArg g hy'
    rw [g0,map_sum,Finset.sum_eq_single p] at e
    · rw [hp,one_pow,one_smul] at e
      obtain ⟨i,hi,hg⟩ := hit
      rcases eq_or_ne i p with rfl|hne
      · exact hg e.symm
      exact hg (h i hi hne)
    · intro i hi hip
      rw [map_smul,h i hi hip,smul_zero]
    · simp [hp]
  obtain ⟨i,hi,hip,hg⟩ := hh
  refine ⟨i,hip,(mem_active v _).mp hi,?_⟩
  simpa [g,diagonalDerivative,C,coeff,col] using hg

theorem on_cone (hB : GoodMatrix B) (hd : 2 ≤ d) (v : Fin D → K)
    (p : Fin D) (hp : v p = 1) (hy : liftValue (coeff B K) d v = 0) :
    ∃ J : Finset (Fin D), #J = q ∧ p ∉ J ∧ ∀ i ∈ J, v i ≠ 0 := by
  have hv : v ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hc := many_active_of_zero (hB K).1 (by omega) v hv hy
  have ha : q ≤ #((active v).erase p) := by
    rw [card_erase_of_mem (by simp [hp])]
    omega
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq ha
  exact ⟨J,hc,fun hit => notMem_erase _ _ (hJ hit),fun i hi =>
    (mem_active v i).mp (mem_of_mem_erase (hJ hi))⟩

end
end DiagonalUniform

end UnitGeneralResidue

-- FormRows
section UnitFormRows
/-! The module of integral brackets, with basic differential calculus. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

theorem IntegralForm.zero : IntegralForm V F 0 := fun _ h _ _ _ => h

theorem IntegralForm.add {x y : E} (hx : IntegralForm V F x) (hy : IntegralForm V F y) :
    IntegralForm V F (x+y) := fun P h a m b => a _ _ (hx P h a m b) (hy P h a m b)

theorem IntegralForm.mul {x a : E} (hx : IntegralForm V F x) (ha : a ∈ V) :
    IntegralForm V F (a*x) := fun P h s m b => m _ ha _ (hx P h s m b)

theorem IntegralForm.base {u : Fin D → E} (h : ∀ i, u i ∈ V) :
    IntegralForm V F (bracket F u) := fun _ _ _ _ b => b _ h

def grad (F : Fin D → Abs E) (x : E) := fun i => F i x

theorem grad_add (F : Fin D → Abs E) (x y : E) :
    grad F (x+y) = grad F x + grad F y := funext fun i => map_add (F i) _ _

theorem grad_mul (F : Fin D → Abs E) (x y : E) :
    grad F (x*y) = x • grad F y + y • grad F x := funext fun i => (F i).leibniz _ _

theorem grad_pow (F : Fin D → Abs E) (x : E) (n : ℕ) :
    grad F (x ^ n) = ((n:E)*x^(n-1)) • grad F x := by
  ext i
  simp only [grad,Derivation.leibniz_pow, Pi.smul_apply, smul_eq_mul,nsmul_eq_mul,mul_assoc]

theorem grad_inv (F : Fin D → Abs E) (x : E) :
    grad F x⁻¹ = (-(x⁻¹)^2) • grad F x := funext fun i => (F i).leibniz_inv x

theorem grad_sum {ι : Type} [Fintype ι] (F : Fin D → Abs E) (x : ι → E) :
    grad F (∑ i, x i) = ∑ i, grad F (x i) := by
  ext i
  simp only [grad, map_sum,Finset.sum_apply]

@[simp] theorem grad_one (F : Fin D → Abs E) : grad F 1 = 0 :=
  funext fun i => (F i).map_one_eq_zero

@[simp] theorem grad_int (F : Fin D → Abs E) (x : ℤ) : grad F (x:E) = 0 := by
  ext i
  simp [grad]

def rows (F : Fin D → Abs E) (x : Fin D → E) : Matrix (Fin D) (Fin D) E :=
  Matrix.of fun i => grad F (x i)

theorem rows_det (F : Fin D → Abs E) (u : Fin D → E) :
    (rows F u).det = bracket F u := Matrix.det_transpose _

theorem IntegralForm.det {A : Matrix (Fin D) (Fin D) E}
    (h : ∀ i, ∃ x ∈ V, A i = grad F x) : IntegralForm V F A.det := by
  choose u hu he using h
  rw [show A = rows F u from Matrix.ext fun i j => congrFun (he i) j,rows_det]
  exact .base hu

theorem finite_chart {u : Fin D → E} (hu : ∀ i, u i ∈ V) :
    IntegralForm V F (bracket F u) ∧ ∀ i, IntegralForm V F (bracket F u * u i) := by
  exact ⟨.base hu, fun i => mul_comm (u i) _ ▸ (IntegralForm.base hu (F:=F)).mul (hu i)⟩

end
end CubicUniform

end UnitFormRows

-- PoleRows
section UnitPoleRows
/-! Coordinates near a pole and conversion back to the affine determinant. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

def pole (F : Fin D → Abs E) (t : E) (v : Fin D → E) (p : Fin D) :=
  (rows F v).updateRow p (grad F t)

@[simp] theorem pole_p (p : Fin D) (t : E) (v : Fin D → E) :
    pole F t v p p = grad F t := updateRow_self

theorem pole_other {p i : Fin D} (t : E) (v : Fin D → E) (hi : i ≠ p) :
    pole F t v p i = grad F (v i) := updateRow_ne hi

theorem pole_det (p : Fin D) (u : Fin D → E) (t : E) (ht : t = (u p)⁻¹) :
    (pole F t (fun i => t*u i) p).det = -(t^(D+1)) * bracket F u := by
  let A := t • rows F u
  let B := A.updateRow p (grad F t)
  have he : grad F t = (-t) • A p := by
    have hx : A p = t • grad F (u p) := rfl
    rw [hx,smul_smul,ht,grad_inv,neg_mul,sq]
  have hb : B.det = -(t^(D+1)) * bracket F u := by
    unfold B
    rw [he,det_updateRow_smul,updateRow_eq_self]
    unfold A
    rw [Matrix.det_smul,Fintype.card_fin,rows_det,pow_succ]
    ring
  refine Eq.trans (det_shear B _ {p} ?_ ?_) hb
  · rintro _ rfl
    exact updateRow_self.trans updateRow_self.symm
  intro i
  by_cases hi : i = p
  · subst i
    rw [pole_p,show B p = grad F t from updateRow_self,sub_self]
    exact Submodule.zero_mem _
  rw [pole_other _ _ hi,grad_mul,show B i = t • grad F (u i) from updateRow_ne hi,
    add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl,updateRow_self⟩)

theorem from_pole {u : Fin D → E} {t : E} {p : Fin D} {m : ℕ}
    (hD : m = D+2) (ht : t = (u p)⁻¹) (hn : t ≠ 0) (hm : t ∈ V)
    (hv : ∀ i, t * u i ∈ V)
    (hz : IntegralForm V F ((pole F t (fun i => t*u i) p).det / t^m)) :
    IntegralForm V F (bracket F u) ∧ ∀ i, IntegralForm V F (bracket F u * u i) := by
  rw [pole_det p u t ht,hD,show D+2 = D+1+1 by rfl,pow_succ _ (D+1)] at hz
  constructor
  · convert hz.mul (neg_mem hm) using 1
    field_simp
  · intro i
    convert hz.mul (neg_mem (hv i)) using 1
    field_simp

omit [CharZero E] in
theorem pick_pole {u : Fin D → E} (h : ¬∀ i, u i ∈ V) :
    ∃ p, (u p)⁻¹ ≠ 0 ∧ (u p)⁻¹ ∈ V ∧ u p ∉ V ∧ ∀ i, (u p)⁻¹*u i ∈ V := by
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨p,hp,c,hc,he⟩ := pivot V u ⟨j,fun hz => hj (hz ▸ V.zero_mem)⟩
  have hm : u p ∉ V := fun hn => hj ((he j) ▸ mul_mem (hc j) hn)
  refine ⟨p,inv_ne_zero hp,(V.mem_or_inv_mem _).resolve_left hm,hm,fun i => ?_⟩
  rw [← he i,mul_left_comm,inv_mul_cancel₀ hp,mul_one]
  exact hc i

end
end CubicUniform

end UnitPoleRows

-- SpanRows
section UnitSpanRows
/-! A change of generators over the valuation ring. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {A B : Matrix (Fin D) (Fin D) E}

def vspan (V : ValuationSubring E) (B : Matrix (Fin D) (Fin D) E) :=
  Submodule.span V (Set.range fun i => B i)

omit [CharZero E] in
theorem vspan_row (V : ValuationSubring E) (B : Matrix (Fin D) (Fin D) E) (i : Fin D) :
    B i ∈ vspan V B := Submodule.subset_span (Set.mem_range_self i)

omit [CharZero E] in
theorem vspan_smul {x : Fin D → E} {a : E} (ha : a ∈ V) (hx : x ∈ vspan V B) :
    a • x ∈ vspan V B := (vspan V B).smul_mem (⟨a,ha⟩ : V) hx

omit [CharZero E] in
theorem det_span (h : ∀ i, A i ∈ vspan V B) :
    ∃ c ∈ V, A.det = c * B.det := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun V).mp (h i)
  let T : Matrix (Fin D) (Fin D) V := Matrix.of t
  have he : A = (T.map V.subtype) * B := by
    ext i j
    have hh := congrFun (ht i) j
    simp only [Finset.sum_apply,Pi.smul_apply] at hh
    rw [← hh,Matrix.mul_apply]
    rfl
  refine ⟨_,(T.det).property,?_⟩
  rw [he,det_mul]
  change (V.subtype.mapMatrix T).det * B.det = V.subtype T.det * B.det
  rw [V.subtype.map_det]

theorem IntegralForm.of_span {a : E} (h : ∀ i, A i ∈ vspan V B)
    (hB : IntegralForm V F (B.det / a)) : IntegralForm V F (A.det / a) := by
  obtain ⟨c,hc,e⟩ := det_span h
  rw [e,mul_div_assoc]
  exact hB.mul hc

omit [CharZero E] in
theorem det_exchange (A : Matrix (Fin D) (Fin D) E) (c : Fin D → E) (p i : Fin D)
    (hip : i ≠ p) (s : E) (u : Fin D → E)
    (he : u = s • A p + ∑ j, c j • A j) :
    (A.updateRow i u).det = c i * A.det := by
  rw [he,det_updateRow_add,det_updateRow_smul,det_updateRow_eq_zero hip.symm,
    mul_zero,zero_add,det_updateRow_sum,smul_eq_mul]

end
end CubicUniform

end UnitSpanRows

-- CubicMatrix
section UnitCubicMatrix
/-! Specialize the earlier integer matrix certificate at (1,1,1). -/
open Varying BLWaring.Geometry MvPolynomial
namespace CubicUniform
noncomputable section
variable {D d : ℕ}

def coeff (B : Matrix3 D) (E : Type) [Field E] : Fin 3 → Fin D → E :=
  fun i j => (B i j : E)

def GoodMatrix (B : Matrix3 D) : Prop :=
  ∀ (E : Type) [Field E] [CharZero E], IndependentColumns (coeff B E) ∧
    TransverseColumns (fun _ => 1) (coeff B E)

theorem good_matrix (D : ℕ) : ∃ B : Matrix3 D, GoodMatrix B := by
  obtain ⟨t,_,ht⟩ := exists_good_matrix_avoiding (K:=ℚ) (k:=3) (by decide)
    (fun _ => 1) (fun _ => one_ne_zero) D 1 one_ne_zero
  refine ⟨fun i j => (t (i,j) : ℤ),?_⟩
  intro E _ _
  apply column_conditions_of_tests
  intro J h
  have ha := (map_ne_zero_iff (algebraMap ℚ E) (algebraMap ℚ E).injective).mpr (ht J h)
  rw [map_columnTest] at ha
  simpa only [coeff,map_one,map_natCast,Int.cast_natCast] using ha

theorem polynomial_nonzero (B : Matrix3 D) (hd : 0 < d) : polynomial B d ≠ 0 := by
  let u : Fin D → ℚ := fun _ => 0
  let c : Fin 3 → ℚ := fun a => if a = 0 then 1 else 0
  intro h
  have he := polynomial_eval (B:=B) (d:=d) u c
  rw [h,map_zero] at he
  simp [u,c,zero_pow hd.ne'] at he

theorem level_nonzero {k E : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    {B : Matrix3 D} {u : Fin D → E} {c : Fin 3 → k} {n : E}
    (hd : 0 < d) (hi : AlgebraicIndependent ℚ (graphTuple u c))
    (he : (∑ a, (algebraMap k E (c a) + ∑ i, (B a i : E) * u i ^ d) ^ 3) = n) :
    n ≠ 0 := by
  intro hn
  apply polynomial_nonzero B hd
  apply hi
  rw [polynomial_eval,he,hn,map_zero]

end
end CubicUniform

end UnitCubicMatrix

-- CubicResidue
section UnitCubicResidue
/-! The nonzero residual case admits an active direction away from the pole. -/
open BLWaring.Geometry Finset
namespace CubicUniform
noncomputable section
variable {K : Type} [Field K] [CharZero K] {D d : ℕ} {B : Matrix3 D}

theorem off_pole (hB : GoodMatrix B) (hd : 2 ≤ d) (v : Fin D → K)
    (p : Fin D) (hp : v p = 1) (y : Fin 3 → K)
    (hy : y = liftValue (coeff B K) d v) (hf : ∑ a, y a ^ 3 = 0) (hn : y ≠ 0) :
    ∃ i, i ≠ p ∧ v i ≠ 0 ∧ (∑ a, 3 * (y a)^2 * (B a i : K)) ≠ 0 := by
  classical
  let g := gradient (fun _ => 1) y
  let C := coeff B K
  have g0 : g y = 0 := by
    simp only [g,gradient_apply,diagonalDerivative,Nat.cast_ofNat,one_mul]
    change ∑ i, 3 * y i^2 * y i = 0
    simp_rw [mul_assoc,← pow_succ,← Finset.mul_sum,hf,mul_zero]
  obtain ⟨hI,hT⟩ := hB K
  have hit : ∃ i ∈ active v, g (col C i) ≠ 0 := by
    rcases lt_or_ge #(active v) 3 with hs | hs
    · simp only [g,gradient_apply]
      apply hT _ hs y _ hn
      · simpa [formValue] using hf
      rw [hy]
      exact lift_mem_span C (by omega) v
    exact not_annihilate_spanning (spans_of_card_ge hI _ hs)
      (gradient_nonzero (by decide) _ _ (fun _ => one_ne_zero) hn)
  have hh : ∃ i ∈ active v, i ≠ p ∧ g (col C i) ≠ 0 := by
    by_contra! h
    have hy' : y = ∑ i ∈ active v, v i ^ d • col C i := hy.trans (lift_eq_sum_active C (by omega) v)
    have e := congrArg g hy'
    rw [g0,map_sum,Finset.sum_eq_single p] at e
    · rw [hp,one_pow,one_smul] at e
      obtain ⟨i,hi,hg⟩ := hit
      rcases eq_or_ne i p with rfl|hne
      · exact hg e.symm
      exact hg (h i hi hne)
    · intro i hi hip
      rw [map_smul,h i hi hip,smul_zero]
    · simp [hp]
  obtain ⟨i,hi,hip,hg⟩ := hh
  refine ⟨i,hip,(mem_active v _).mp hi,?_⟩
  simpa [g,diagonalDerivative,C,coeff,col] using hg

theorem on_cone (hB : GoodMatrix B) (hd : 2 ≤ d) (v : Fin D → K)
    (p : Fin D) (hp : v p = 1) (hy : liftValue (coeff B K) d v = 0) :
    ∃ J : Finset (Fin D), #J = 3 ∧ p ∉ J ∧ ∀ i ∈ J, v i ≠ 0 := by
  have hv : v ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hc := many_active_of_zero (hB K).1 (by omega) v hv hy
  have ha : 3 ≤ #((active v).erase p) := by
    rw [card_erase_of_mem (by simp [hp])]
    omega
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq ha
  exact ⟨J,hc,fun hit => notMem_erase _ _ (hJ hit),fun i hi =>
    (mem_active v i).mp (mem_of_mem_erase (hJ hi))⟩

end
end CubicUniform

end UnitCubicResidue

-- LogRows
section UnitLogRows
/-! A determinant containing dt tolerates logarithmic derivatives of a divisor of t.
The argument permits any number of other rows and an arbitrary valuation rank. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {z w t : E} {A : Matrix (Fin D) (Fin D) E} {p q : Fin D}

def LogRow (V : ValuationSubring E) (F : Fin D → Abs E) (t z : E) (r : Fin D → E) : Prop :=
  ∃ x ∈ V, ∃ a ∈ V, ∃ b : E, r = grad F x + (a/z) • grad F z + b • grad F t

theorem LogRow.ordinary {r : Fin D → E} {x : E} (hx : x ∈ V) (he : r = grad F x) :
    LogRow V F t z r := ⟨x,hx,0,V.zero_mem,0,by simp [he]⟩

theorem logRow_quotient {x y : E} {m : ℕ} (hy : y = t^m * z)
    (hn : t ≠ 0) (hz : z ≠ 0) (hv : x / y ∈ V) :
    LogRow V F t z (y⁻¹ • grad F x) := by
  let Y := x / y
  have hny : y ≠ 0 := hy.symm ▸ mul_ne_zero (pow_ne_zero _ hn) hz
  have he : x = y * Y := (mul_div_cancel₀ x hny).symm
  refine ⟨Y,hv,Y,hv,(Y * z * ((m:E) * t^(m-1))) / y,?_⟩
  have hx : grad F x = y • grad F Y + Y • grad F y := (congrArg (grad F) he).trans (grad_mul _ _ _)
  have hdy : grad F y = t^m • grad F z + z • (((m:E)*t^(m-1)) • grad F t) := by
    rw [hy,grad_mul,grad_pow]
  rw [hx,hdy]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hy]
  field_simp
  ring

theorem two_rows (_hpq : p ≠ q) (he : t = z*w) (hz : z ∈ V) (hw : w ∈ V)
    (ha : A p = grad F w) (hb : A q = grad F z)
    (hr : ∀ i, i ≠ p → i ≠ q → LogRow V F t z (A i)) : IntegralForm V F A.det := by
  let S : Set (Fin D) := {p,q}
  have hx : ∀ i, ∃ x ∈ V, (i ∈ S → grad F x = A i) ∧
      A i - grad F x ∈ Submodule.span E (A '' S) := by
    intro i
    by_cases hip : i = p
    · subst i
      exact ⟨w,hw,fun _ => ha.symm,by rw [ha,sub_self]; exact Submodule.zero_mem _⟩
    by_cases hiq : i = q
    · subst i
      exact ⟨z,hz,fun _ => hb.symm,by rw [hb,sub_self]; exact Submodule.zero_mem _⟩
    obtain ⟨x,hx,a,_,b,hi⟩ := hr i hip hiq
    refine ⟨x,hx,fun hi => False.elim (by simp [S,hip,hiq] at hi),?_⟩
    let M := Submodule.span E (A '' S)
    have h1 : grad F w ∈ M := Submodule.subset_span ⟨p,by simp [S],ha⟩
    have h2 : grad F z ∈ M := Submodule.subset_span ⟨q,by simp [S],hb⟩
    rw [hi,add_assoc,add_sub_cancel_left,he,grad_mul]
    exact M.add_mem (M.smul_mem _ h2) (M.smul_mem _
      (M.add_mem (M.smul_mem _ h1) (M.smul_mem _ h2)))
  choose u hu hs hd using hx
  have hd' (i) : rows F u i - A i ∈ Submodule.span E (A '' S) := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ (hd i)
  rw [← det_shear A (rows F u) S hs hd',rows_det]
  exact .base hu

theorem one_log_term (hpq : p ≠ q) (he : t = z*w) (hz : z ∈ V) (hw : w ∈ V)
    (hn : z ≠ 0) (ha : A p = grad F t) (hb : A q = grad F z)
    (hr : ∀ i, i ≠ p → i ≠ q → LogRow V F t z (A i)) : IntegralForm V F (A.det/z) := by
  have hdet : A.det = z * (A.updateRow p (grad F w)).det := by
    calc
      A.det = (A.updateRow p (A p)).det := by rw [updateRow_eq_self]
      _ = _ := by
        rw [ha,he,grad_mul,det_updateRow_add,det_updateRow_smul,det_updateRow_smul,
          ← hb,det_updateRow_eq_zero hpq.symm,mul_zero,add_zero]
  rw [hdet,mul_div_cancel_left₀ _ hn]
  refine two_rows hpq he hz hw updateRow_self ((updateRow_ne hpq.symm).trans hb) ?_
  intro i hip hiq
  rw [show A.updateRow p (grad F w) i = A i from updateRow_ne hip]
  exact hr i hip hiq

theorem log_det (he : t = z*w) (hz : z ∈ V) (hw : w ∈ V) (hn : z ≠ 0)
    (ha : A p = grad F t) (hr : ∀ i, i ≠ p → LogRow V F t z (A i)) :
    IntegralForm V F A.det := by
  suffices hs : ∀ S : Finset (Fin D), ∀ M : Matrix (Fin D) (Fin D) E,
      M p = grad F t → (∀ i, i ≠ p → LogRow V F t z (M i)) →
      (∀ i ∉ S, i ≠ p → ∃ x ∈ V, M i = grad F x) → IntegralForm V F M.det from
    hs Finset.univ A ha hr (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro M hm hr hu
    apply IntegralForm.det
    intro i
    by_cases hi : i = p
    · subst i
      exact ⟨t,he.symm ▸ mul_mem hz hw,hm⟩
    exact hu i (by simp) hi
  | @insert q S _ ih =>
    intro M hm hr hu
    by_cases hqp : q = p
    · refine ih M hm hr fun i hi hip => hu i ?_ hip
      simp [hqp,hi,hip]
    obtain ⟨x,hx,a,ha,b,heq⟩ := hr q hqp
    have hOne := one_log_term (Ne.symm hqp) he hz hw hn (A := M.updateRow q (grad F z))
      ((updateRow_ne (Ne.symm hqp)).trans hm) updateRow_self (by
        intro i hip hiq
        rw [show M.updateRow q (grad F z) i = M i from updateRow_ne hiq]
        exact hr i hip)
    have hOrd : IntegralForm V F (M.updateRow q (grad F x)).det := by
      refine ih _ ((updateRow_ne (Ne.symm hqp)).trans hm) ?_ ?_
      · intro i hip
        by_cases hi : i = q
        · subst i
          exact .ordinary hx updateRow_self
        rw [show M.updateRow q (grad F x) i = M i from updateRow_ne hi]
        exact hr i hip
      · intro i hi hip
        by_cases hiq : i = q
        · subst i
          exact ⟨x,hx,updateRow_self⟩
        rw [show M.updateRow q (grad F x) i = M i from updateRow_ne hiq]
        exact hu i (by simp [hiq,hi]) hip
    have hd : M.det = (M.updateRow q (grad F x)).det +
        a * ((M.updateRow q (grad F z)).det / z) := by
      calc
        M.det = (M.updateRow q (M q)).det := by rw [updateRow_eq_self]
        _ = _ := by
          rw [heq,det_updateRow_add,det_updateRow_smul,← hm,det_updateRow_eq_zero (Ne.symm hqp),
            mul_zero,add_zero,det_updateRow_add,det_updateRow_smul,div_mul_eq_mul_div,mul_div_assoc]
    rw [hd]
    exact hOrd.add (hOne.mul ha)

#print axioms log_det

end
end CubicUniform

end UnitLogRows

-- Divide
section UnitDivide
/-! A rank-free valuation argument for the logarithmic terms. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

omit [CharZero E] in
theorem divide_pivot {x : Fin 3 → E} (h : ∃ i, x i ≠ 0) (V : ValuationSubring E) :
    ∃ p, x p ≠ 0 ∧ ∀ i, x i / x p ∈ V := by
  obtain ⟨p,hp,c,hc,he⟩ := pivot V x h
  refine ⟨p,hp,fun i => ?_⟩
  rw [← he i,mul_div_cancel_right₀ _ hp]
  exact hc i

omit [CharZero E] in
theorem cube_mem {x : E} (h : x ^ 3 ∈ V) : x ∈ V := by
  by_cases hx : x ∈ V
  · exact hx
  have hh : x ≠ 0 := fun he => hx (he ▸ V.zero_mem)
  have hi := (V.mem_or_inv_mem _).resolve_left hx
  convert mul_mem h (pow_mem hi 2) using 1
  field_simp

omit [CharZero E] in
theorem divide_power {d : ℕ} {x t : E} (hx : x ≠ 0) (ht : t ≠ 0) (hxV : x ∈ V)
    (h : t^d / x ∈ V) (hd : 1 ≤ d) :
    ∃ m : ℕ, ∃ z w : E, z ∈ V ∧ w ∈ V ∧ z ≠ 0 ∧ x = t^m * z ∧ t = z*w := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases he : d = 0
    · subst d
      rw [pow_one] at h
      exact ⟨0,x,t/x,hxV,h,hx,by simp,by field_simp⟩
    rcases V.mem_or_inv_mem (t^d / x) with hm | hm
    · exact ih hm (by omega)
    rw [inv_div] at hm
    refine ⟨d,x/t^d,t^(d+1)/x,hm,h,div_ne_zero hx (pow_ne_zero _ ht),?_,?_⟩
    · field_simp
    · rw [pow_succ]
      field_simp

omit [CharZero E] in
theorem pivot_divides {y : Fin 3 → E} {n t : E} {d : ℕ}
    (he : ∑ i, y i ^ 3 = n*t^(d*3)) (hn : n ≠ 0) (ht : t ≠ 0)
    (hv : n⁻¹ ∈ V) :
    ∃ a, y a ≠ 0 ∧ (∀ i, y i / y a ∈ V) ∧ t^d / y a ∈ V := by
  have hy : ∃ i, y i ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hn (pow_ne_zero (d*3) ht)
    rw [← he]; simp [h]
  obtain ⟨a,ha,hq⟩ := divide_pivot hy V
  refine ⟨a,ha,hq,cube_mem ?_⟩
  have hz : (t^d / y a)^3 = n⁻¹ * ∑ i, (y i / y a)^3 := by
    simp only [div_pow,← Finset.sum_div,he,pow_mul]
    field_simp
  rw [hz]
  exact mul_mem hv (sum_mem fun i _ => pow_mem (hq i) 3)

end
end CubicUniform

end UnitDivide

-- ConeDet
section UnitConeDet
/-! The residue-zero chart. Divide precisely two rows by the minimum-valued entry. -/
open Finset
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {A : Matrix (Fin D) (Fin D) E} {p : Fin D}
    {e : Fin 3 ↪ Fin D} {y : Fin 3 → E} {t n : E} {d : ℕ}

omit [CharZero E] in
theorem det_three (A : Matrix (Fin D) (Fin D) E) (c : Fin 3 → E) (a : Fin 3)
    (h : p ≠ e a) (s : E) (u : Fin D → E)
    (he : u = s • A p + ∑ j, c j • A (e j)) :
    (A.updateRow (e a) u).det = c a * A.det := by
  let T := {i | i ≠ e a}
  have hsum : (∑ j ∈ univ.erase a, c j • A (e j)) ∈ Submodule.span E (A '' T) := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨e j,fun hx => (mem_erase.mp hj).1 (e.injective hx),rfl⟩)
  rw [he,det_updateRow_add,det_updateRow_smul,det_updateRow_eq_zero h,mul_zero,zero_add,
    ← add_sum_erase _ _ (mem_univ a),det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
    det_update_mem A T (fun hh => hh rfl) _ hsum,add_zero]

theorem exchange_y (hy : ∑ a, y a ^ 3 = n*t^(d*3))
    (hp : A p = grad F t) (he : ∀ a, A (e a) = grad F (y a)) (a : Fin 3) (h : p ≠ e a) :
    t^(d*3) * (A.updateRow (e a) (grad F n)).det = 3*(y a)^2*A.det := by
  have hg := congrArg (grad F) hy
  rw [grad_sum,grad_mul,grad_pow] at hg
  simp_rw [grad_pow] at hg
  let s := -(n * ((↑(d*3) : E) * t^(d*3-1)))
  have hu : t^(d*3) • grad F n =
      s • A p + ∑ j, (3*(y j)^2) • A (e j) := by
    rw [hp]
    simp_rw [he]
    norm_num only [Nat.cast_ofNat,show 3-1=2 by decide] at hg
    rw [hg,smul_smul, neg_smul,neg_add_cancel_left]
  rw [← det_updateRow_smul]
  exact det_three A (fun j => 3*(y j)^2) a h s _ hu

theorem cone_det (hd : 2 ≤ d) (hn : n ≠ 0) (ht : t ≠ 0) (hni : n⁻¹ ∈ V) (hnV : n ∈ V)
    (h3 : (3:E)⁻¹ ∈ V) (hyV : ∀ a, y a ∈ V) (hy : ∑ a, y a ^ 3 = n*t^(d*3))
    (hp : A p = grad F t) (he : ∀ a, A (e a) = grad F (y a))
    (hpe : ∀ i, p ≠ e i)
    (ho : ∀ i, i ≠ p → (∀ j, i ≠ e j) → ∃ x ∈ V, A i = grad F x) :
    IntegralForm V F (A.det / t^(d*3)) := by
  obtain ⟨a,ha,hq,hr⟩ := pivot_divides hy hn ht hni
  obtain ⟨m,z,w,hz,hw,hz0,heq,htw⟩ := divide_power ha ht (hyV a) hr (by omega)
  let T := (univ.image e).erase (e a)
  let l : Fin D → E := fun i => if i ∈ T then (y a)⁻¹ else 1
  let M := A.updateRow (e a) (grad F n)
  let N : Matrix (Fin D) (Fin D) E := Matrix.of fun i => l i • M i
  have hN (i) : N i = l i • M i := rfl
  have hcard : #T = 2 := by
    unfold T
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ a)),card_image_of_injective _ e.injective,
      card_univ,Fintype.card_fin]
  have hprod : (∏ i, l i) = ((y a)⁻¹)^2 := by
    unfold l
    rw [prod_ite_mem _ _ (fun _ => (y a)⁻¹),univ_inter,prod_const,hcard]
  have hdet : N.det = ((y a)⁻¹)^2 * M.det := (det_mul_column l M).trans (by rw [hprod])
  have hpT : p ∉ T := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_of_mem_erase hi)
    exact hpe j hj.symm
  have hpN : N p = grad F t := by
    rw [hN,show l p = 1 from ite_eq_right hpT,one_smul,show M p = A p from updateRow_ne (hpe a),hp]
  have hlog : ∀ i, i ≠ p → LogRow V F t z (N i) := by
    intro i hip
    rw [hN]
    by_cases hia : i = e a
    · subst i
      rw [show l (e a) = 1 from ite_eq_right (notMem_erase _ _),one_smul]
      exact .ordinary hnV updateRow_self
    rw [show M i = A i from updateRow_ne hia]
    by_cases hi : i ∈ T
    · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_of_mem_erase hi)
      rw [show l (e j) = (y a)⁻¹ from ite_eq_left hi,he]
      exact logRow_quotient heq ht hz0 (hq j)
    rw [show l i = 1 from ite_eq_right hi,one_smul]
    obtain ⟨x,hx,hX⟩ := ho i hip (fun j hj => hi (mem_erase.mpr
      ⟨hia,mem_image.mpr ⟨j,mem_univ j,hj.symm⟩⟩))
    exact .ordinary hx hX
  have hh := (log_det htw hz hw hz0 hpN hlog).mul h3
  have he' : t^(d*3) * M.det = 3*(y a)^2 * A.det := exchange_y hy hp he a (hpe a)
  have heq' : A.det / t^(d*3) = (3:E)⁻¹ * N.det := by
    rw [hdet]
    field_simp
    linear_combination -he'
  rw [heq']
  exact hh

#print axioms cone_det

end
end CubicUniform

end UnitConeDet

-- DualColumns
section UnitDualColumns
/-! Dual coordinates on a selected set of three columns. -/
open BLWaring.Geometry Finset
namespace CubicUniform
noncomputable section
variable {D : ℕ} {B : Matrix3 D} {J : Finset (Fin D)}

theorem dual_columns (hB : GoodMatrix B) (hJ : #J = 3) (j : Fin D) (hj : j ∈ J)
    (k : Type) [Field k] [CharZero k] :
    ∃ l : Fin 3 → k, ∀ i ∈ J, ∑ a, l a * (B a i : k) = if i = j then 1 else 0 := by
  have hI := (hB k).1 J hJ.le
  have hs := hI.span_eq_top_of_card_eq_finrank' (by simpa using hJ)
  let b := Module.Basis.mk hI hs.ge
  let L := b.coord ⟨j,hj⟩
  let e := Pi.basisFun k (Fin 3)
  refine ⟨fun a => L (e a),?_⟩
  intro i hi
  let x := col (coeff B k) i
  have h1 : L x = if i = j then 1 else 0 := by
    have hx : x = b ⟨i,hi⟩ := (Module.Basis.mk_apply hI hs.ge ⟨i,hi⟩).symm
    rw [hx,show L = _ from rfl,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp [Finsupp.single_apply,eq_comm]
  have h2 := congrArg L (e.sum_repr x)
  rw [h1,map_sum] at h2
  simp_rw [map_smul,smul_eq_mul] at h2
  simp only [e,Pi.basisFun_repr] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem enumerate_three (hJ : #J = 3) :
    ∃ e : Fin 3 ↪ Fin D, ∀ i, i ∈ J ↔ ∃ j, e j = i := by
  let f := (equivFinOfCardEq hJ).symm
  refine ⟨⟨fun i => f i,Subtype.val_injective.comp f.injective⟩,fun i => ⟨fun hi => ?_,?_⟩⟩
  · exact ⟨f.symm ⟨i,hi⟩,congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
  rintro ⟨j,rfl⟩
  exact (f j).property

end
end CubicUniform

end UnitDualColumns

-- PoleJac
section UnitPoleJac
/-! Jacobian matrix in an affine chart at infinity. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {c : Fin 3 → E} {t : E} {v : Fin D → E} {B : Matrix3 D} {p : Fin D} {d : ℕ}

def scaled (B : Matrix3 D) (d : ℕ) (c : Fin 3 → E) (t : E) (v : Fin D → E) (a : Fin 3) :=
  c a * t^d + ∑ i, (B a i : E) * v i ^ d

def jac (B : Matrix3 D) (d : ℕ) (c : Fin 3 → E) (t : E) (v : Fin D → E) (p : Fin D)
    (a : Fin 3) (i : Fin D) :=
  if i = p then c a * ((d:E)*t^(d-1)) else (B a i : E) * ((d:E)*v i^(d-1))

omit [CharZero E] in
theorem scaled_eq {n : E} (t : E) {u : Fin D → E}
    (h : (∑ a, (c a + ∑ i, (B a i : E) * u i ^ d) ^ 3) = n) :
    ∑ a, scaled B d c t (fun i => t*u i) a ^ 3 = n*t^(d*3) := by
  have hs (a) : scaled B d c t (fun i => t*u i) a =
      (c a + ∑ i, (B a i : E)*u i^d) * t^d := by
    rw [scaled,add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,mul_assoc,mul_comm (t^d)]
  simp_rw [hs,mul_pow,← Finset.sum_mul,h,pow_mul]

omit [CharZero E] in
theorem scaled_mem (B : Matrix3 D) (d : ℕ) (hc : ∀ i, c i ∈ V) (ht : t ∈ V)
    (hv : ∀ i, v i ∈ V) (a : Fin 3) : scaled B d c t v a ∈ V :=
  add_mem (mul_mem (hc a) (pow_mem ht _)) (sum_mem fun i _ =>
    mul_mem (intCast_mem _ _) (pow_mem (hv i) _))

omit [CharZero E] in
theorem jac_mem (B : Matrix3 D) (d : ℕ) (hc : ∀ i, c i ∈ V) (ht : t ∈ V)
    (hv : ∀ i, v i ∈ V) (p : Fin D) (a : Fin 3) (i : Fin D) : jac B d c t v p a i ∈ V := by
  rw [jac]
  split
  · exact mul_mem (hc _) (mul_mem (natCast_mem _ _) (pow_mem ht _))
  exact mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) (pow_mem (hv i) _))

theorem scaled_grad (B : Matrix3 D) (d : ℕ) (t : E) (hp : v p = 1)
    (hc : ∀ a, grad F (c a) = 0) (a : Fin 3) :
    grad F (scaled B d c t v a) = ∑ i, jac B d c t v p a i • pole F t v p i := by
  rw [scaled,grad_add,grad_mul,hc,smul_zero,add_zero,grad_pow,smul_smul,grad_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ (fun i => jac B d c t v p a i • pole F t v p i) (Finset.mem_univ p)]
  rw [grad_mul,grad_int,smul_zero,add_zero,hp,one_pow,grad_one,smul_zero,zero_add,
    jac,ite_eq_left rfl,pole_p]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hip := (Finset.mem_erase.mp hi).1
  rw [grad_mul,grad_int,smul_zero,add_zero,grad_pow,smul_smul,jac,ite_eq_right hip,
    pole_other _ _ hip]

omit [CharZero E] in
theorem linear_combination_rows (J : Fin 3 → Fin D → E) (w : Fin 3 → E)
    (A : Matrix (Fin D) (Fin D) E) (g : Fin 3 → Fin D → E)
    (hg : ∀ a, g a = ∑ i, J a i • A i) :
    ∑ a, w a • g a = ∑ i, (∑ a, w a * J a i) • A i := by
  simp_rw [hg,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

#print axioms scaled_grad

end
end CubicUniform

end UnitPoleJac

-- SpanReplace
section UnitSpanReplace
/-! Invert the differential of the lift on the three selected coordinates. -/
open Finset
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

omit [CharZero E] in
theorem span_by_dual {A M : Matrix (Fin D) (Fin D) E} (J : Finset (Fin D))
    (L : Fin 3 → Fin D → E) (hL : ∀ a i, L a i ∈ V)
    (h1 : ∀ a, (∑ i, L a i • A i) ∈ vspan V M)
    (h2 : ∀ i ∉ J, A i ∈ vspan V M)
    (hd : ∀ j ∈ J, ∃ w : Fin 3 → E, (∀ a, w a ∈ V) ∧
      ∀ i ∈ J, ∑ a, w a * L a i = if i = j then 1 else 0) :
    ∀ i, A i ∈ vspan V M := by
  intro j
  by_cases hj : j ∈ J
  · obtain ⟨w,hw,he⟩ := hd j hj
    let c := fun i => ∑ a, w a * L a i
    have ht : (∑ i, c i • A i) ∈ vspan V M := by
      rw [← linear_combination_rows L w A _ (fun _ => rfl)]
      exact (vspan V M).sum_mem fun a _ => vspan_smul (hw a) (h1 a)
    have ho : (∑ i ∈ univ.erase j, c i • A i) ∈ vspan V M := by
      apply Submodule.sum_mem
      intro i hi
      by_cases h : i ∈ J
      · rw [show c i = 0 from (he i h).trans (ite_eq_right (mem_erase.mp hi).1),zero_smul]
        exact (vspan V M).zero_mem
      exact vspan_smul (sum_mem fun a _ => mul_mem (hw a) (hL a i)) (h2 i h)
    rw [← add_sum_erase _ _ (mem_univ j),
      show c j = 1 from (he j hj).trans (ite_eq_left rfl),one_smul] at ht
    simpa only [add_sub_cancel_right] using (vspan V M).sub_mem ht ho
  exact h2 j hj

variable {k : Type} [Field k] [CharZero k] [Algebra k E] {J : Finset (Fin D)}
  {c : Fin 3 → E} {t : E} {v : Fin D → E} {B : Matrix3 D} {p : Fin D} {d : ℕ}

theorem jac_dual (hB : GoodMatrix B) (hJ : #J = 3) (hp : p ∉ J) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V)
    (hu : ∀ i ∈ J, v i ≠ 0 ∧ (v i)⁻¹ ∈ V) (c : Fin 3 → E) (t : E) :
    ∀ j ∈ J, ∃ w : Fin 3 → E, (∀ a, w a ∈ V) ∧
      ∀ i ∈ J, ∑ a, w a * jac B d c t v p a i = if i = j then 1 else 0 := by
  intro j hj
  obtain ⟨l,hl⟩ := dual_columns hB hJ j hj k
  let b := fun i => (d:E) * v i^(d-1)
  have hb : b j ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hu j hj).1)
  have hV : (b j)⁻¹ ∈ V := by
    have hm := hk (d:k)⁻¹
    rw [map_inv₀,map_natCast] at hm
    unfold b
    rw [mul_inv,← inv_pow]
    exact mul_mem hm (pow_mem (hu j hj).2 _)
  refine ⟨fun a => algebraMap k E (l a) * (b j)⁻¹,
    fun a => mul_mem (hk _) hV,fun i hi => ?_⟩
  have hip : i ≠ p := fun e => hp (e ▸ hi)
  have he := congrArg (algebraMap k E) (hl i hi)
  simp only [map_sum,map_mul,map_intCast] at he
  calc
    _ = (∑ a, algebraMap k E (l a) * (B a i : E)) * ((b j)⁻¹ * b i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [jac,ite_eq_right hip]
      change _ * ((B a i : E) * b i) = _
      ring
    _ = _ := by
      rw [he]
      by_cases hij : i = j
      · subst i
        simp [hb]
      simp [hij]

end
end CubicUniform

end UnitSpanReplace

-- SingularDet
section UnitSingularDet
/-! Use three active coordinates other than the pole on the residual cone. -/
open Finset
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {c : Fin 3 → E} {t n : E} {v : Fin D → E} {B : Matrix3 D} {p : Fin D} {d : ℕ}

theorem singular_det (hB : GoodMatrix B) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V) (hc : ∀ a, grad F (c a) = 0)
    (hp : v p = 1) (ht : t ≠ 0) (hn : n ≠ 0) (hcV : ∀ a, c a ∈ V)
    (htV : t ∈ V) (hnV : n ∈ V) (hni : n⁻¹ ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, scaled B d c t v a ^ 3 = n*t^(d*3))
    (J : Finset (Fin D)) (hJ : #J = 3) (hjp : p ∉ J)
    (hju : ∀ i ∈ J, v i ≠ 0 ∧ (v i)⁻¹ ∈ V) :
    IntegralForm V F ((pole F t v p).det / t^(d*3)) := by
  classical
  let y := scaled B d c t v
  let A := pole F t v p
  obtain ⟨e,he⟩ := enumerate_three hJ
  let M : Matrix (Fin D) (Fin D) E := Matrix.of fun i =>
    if h : ∃ j, e j = i then grad F (y h.choose) else A i
  have hM (a) : M (e a) = grad F (y a) := by
    have h : ∃ j, e j = e a := ⟨a,rfl⟩
    change (if g : ∃ j, e j = e a then grad F (y g.choose) else A (e a)) = _
    rw [dite_eq_left h,e.injective h.choose_spec]
  have ho (i) (hi : i ∉ J) : M i = A i := by
    have hn : ¬∃ j, e j = i := fun hh => hi ((he i).mpr hh)
    exact dite_eq_right hn
  have hs : ∀ i, A i ∈ vspan V M := by
    refine span_by_dual J _ (jac_mem B d hcV htV hv p) ?_ ?_ (jac_dual hB hJ hjp hd hk hju c t)
    · intro a
      rw [← scaled_grad B d t hp hc a]
      exact hM a ▸ vspan_row V M (e a)
    · intro i hi
      rw [← ho i hi]
      exact vspan_row V M i
  apply IntegralForm.of_span hs
  have h3 : (3:E)⁻¹ ∈ V := by simpa only [map_inv₀,map_ofNat] using hk (3:k)⁻¹
  refine cone_det hd hn ht hni hnV h3 (scaled_mem B d hcV htV hv) hy
    ((ho p hjp).trans (pole_p _ _ _)) hM ?_ ?_
  · exact fun a h => hjp ((he p).mpr ⟨a,h.symm⟩)
  · intro i hip hi
    have hiJ : i ∉ J := fun h => (he i).mp h |>.elim (fun j hj => hi j hj.symm)
    exact ⟨v i,hv i,(ho i hiJ).trans (pole_other _ _ hip)⟩

#print axioms singular_det

end
end CubicUniform

end UnitSingularDet

-- SmoothDet
section UnitSmoothDet
/-! At a smooth point one unit partial derivative suffices. -/
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {c : Fin 3 → E} {t n : E} {v : Fin D → E} {B : Matrix3 D} {p : Fin D} {d : ℕ}

def partialAt (B : Matrix3 D) (d : ℕ) (y : Fin 3 → E) (v : Fin D → E) (i : Fin D) :=
  ((d:E)*v i^(d-1)) * ∑ a, 3*y a^2 * (B a i : E)

theorem smooth_det (hp : v p = 1) (hc : ∀ a, grad F (c a) = 0)
    (ht : t ≠ 0) (hnV : n ∈ V) (htV : t ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, scaled B d c t v a ^ 3 = n*t^(d*3))
    (i : Fin D) (hip : i ≠ p)
    (hn : partialAt B d (scaled B d c t v) v i ≠ 0)
    (hu : (partialAt B d (scaled B d c t v) v i)⁻¹ ∈ V) :
    IntegralForm V F ((pole F t v p).det / t^(d*3)) := by
  let y := scaled B d c t v
  let A := pole F t v p
  let w := fun a => 3 * y a ^ 2
  let b := fun i => ∑ a, w a * jac B d c t v p a i
  let s := -(n * ((↑(d*3) : E) * t^(d*3-1)))
  have hg := congrArg (grad F) hy
  rw [grad_sum,grad_mul,grad_pow] at hg
  simp_rw [grad_pow] at hg
  norm_num only [Nat.cast_ofNat,show 3-1=2 by decide] at hg
  have he : t^(d*3) • grad F n = s • A p + ∑ j, b j • A j := by
    have e := linear_combination_rows _ w A _ (scaled_grad B d t hp hc)
    rw [show (∑ j, b j • A j) = _ from e.symm]
    unfold w y
    rw [hg,smul_smul,show A p = grad F t from pole_p _ _ _,neg_smul,neg_add_cancel_left]
  have hdet := det_exchange A b p i hip s _ he
  rw [det_updateRow_smul] at hdet
  have hbi : b i = partialAt B d (scaled B d c t v) v i := by
    unfold b w y partialAt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [jac,ite_eq_right hip]
    ring
  rw [hbi] at hdet
  have h1 : IntegralForm V F (A.updateRow i (grad F n)).det := by
    apply IntegralForm.det
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨n,hnV,updateRow_self⟩
    rw [show A.updateRow i (grad F n) j = A j from updateRow_ne hji]
    by_cases hjp : j = p
    · subst j
      exact ⟨t,htV,pole_p _ _ _⟩
    exact ⟨v j,hv j,pole_other _ _ hjp⟩
  change IntegralForm V F (A.det / t^(d*3))
  convert h1.mul hu using 1
  field_simp
  linear_combination -hdet

#print axioms smooth_det

end
end CubicUniform

end UnitSmoothDet

-- AtInfinity
section UnitAtInfinity
/-! Reduce the equation modulo the maximal ideal and treat both possibilities. -/
open IsLocalRing BLWaring.Geometry
open Varying Matrix
namespace CubicUniform
noncomputable section

variable {D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {c : Fin 3 → E} {t n : E} {v : Fin D → E} {B : Matrix3 D} {p : Fin D} {d : ℕ}

omit [CharZero E] in
theorem residue_unit {x : V} (h : residue V x ≠ 0) :
    V.subtype x ≠ 0 ∧ (V.subtype x)⁻¹ ∈ V := by
  have hu := (residue_ne_zero_iff_isUnit x).mp h
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  have he : V.subtype x * V.subtype y = 1 := by rw [← map_mul,hy,map_one]
  have hx := (hu.map V.subtype).ne_zero
  refine ⟨hx,?_⟩
  rw [inv_eq_of_mul_eq_one_right he]
  exact y.2

omit [CharZero E] in
theorem residue_char (hk : ∀ z : k, algebraMap k E z ∈ V) :
    CharZero (ResidueField V) := by
  let h : k →+* V := (algebraMap k E).codRestrict V.toSubring hk
  let f := (residue V).comp h
  let : Algebra k (ResidueField V) := f.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap k (ResidueField V)).injective

set_option maxHeartbeats 900000 in
theorem at_infinity (hB : GoodMatrix B) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V) (hc : ∀ a, grad F (c a) = 0)
    (hp : v p = 1) (ht : t ≠ 0) (hn : n ≠ 0) (hcV : ∀ a, c a ∈ V)
    (htV : t ∈ V) (htu : t⁻¹ ∉ V) (hnV : n ∈ V) (hni : n⁻¹ ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, scaled B d c t v a ^ 3 = n*t^(d*3)) :
    IntegralForm V F ((pole F t v p).det / t^(d*3)) := by
  let T : V := ⟨t,htV⟩
  let C : Fin 3 → V := fun a => ⟨c a,hcV a⟩
  let N : V := ⟨n,hnV⟩
  let U : Fin D → V := fun i => ⟨v i,hv i⟩
  let Y : Fin 3 → V := fun a => C a * T^d + ∑ i, (B a i : V) * U i ^ d
  let R := residue V
  let u := fun i => R (U i)
  let y := fun a => R (Y a)
  have := residue_char hk
  have hT : R T = 0 := by
    by_contra hm
    exact htu (residue_unit hm).2
  have hu : u p = 1 := by
    have he : U p = 1 := Subtype.ext hp
    exact (congrArg R he).trans (map_one R)
  have hY (a) : V.subtype (Y a) = scaled B d c t v a := by
    simp only [Y,map_add,map_mul,map_pow,map_sum,map_intCast]
    rfl
  have he : ∑ a, Y a ^ 3 = N*T^(d*3) := by
    apply (show Function.Injective V.subtype from Subtype.val_injective)
    simp only [map_sum,map_pow,hY,map_mul]
    exact hy
  have hf : ∑ a, y a ^ 3 = 0 := by
    have hh := congrArg R he
    simpa only [map_sum,map_pow,map_mul,hT,zero_pow (show d*3 ≠ 0 by omega),mul_zero] using hh
  have hl : y = liftValue (coeff B (ResidueField V)) d u := by
    funext a
    simp only [y,Y,map_add,map_mul,map_pow,map_sum,map_intCast,hT,zero_pow (show d ≠ 0 by omega),
      mul_zero,zero_add]
    rfl
  by_cases h : y = 0
  · obtain ⟨J,hJ,hpJ,hj⟩ := on_cone hB hd u p hu (hl.symm.trans h)
    exact singular_det hB hd hk hc hp ht hn hcV htV hnV hni hv hy J hJ hpJ
      (fun i hi => residue_unit (hj i hi))
  obtain ⟨i,hip,hi,hg⟩ := off_pole hB hd u p hu y hl hf h
  let b : V := (d:V)*U i^(d-1) * ∑ a, 3*(Y a)^2 * (B a i : V)
  have hb : R b ≠ 0 := by
    simp only [b,map_mul,map_natCast,map_pow,map_sum,map_intCast,map_ofNat]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hi)) hg
  have hbe : V.subtype b = partialAt B d (scaled B d c t v) v i := by
    simp only [b,map_mul,map_natCast,map_pow,map_sum,map_intCast,map_ofNat,hY]
    rfl
  have hbu := residue_unit hb
  rw [hbe] at hbu
  exact smooth_det hp hc ht hnV htV hv hy i hip hbu.1 hbu.2

#print axioms at_infinity

end
end CubicUniform

end UnitAtInfinity

-- GeneralPoleJac
section UnitGeneralPoleJac
/-! Jacobian matrix in an affine chart at infinity. -/
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {c : Fin q → E} {t : E} {v : Fin D → E} {B : Data q D} {p : Fin D} {d : ℕ}

def scaled (B : Data q D) (d : ℕ) (c : Fin q → E) (t : E) (v : Fin D → E) (a : Fin q) :=
  c a * t^d + ∑ i, (B.mat a i : E) * v i ^ d

def jac (B : Data q D) (d : ℕ) (c : Fin q → E) (t : E) (v : Fin D → E) (p : Fin D)
    (a : Fin q) (i : Fin D) :=
  if i = p then c a * ((d:E)*t^(d-1)) else (B.mat a i : E) * ((d:E)*v i^(d-1))

omit [CharZero E] in
theorem scaled_eq {n : E} (t : E) {u : Fin D → E}
    (h : (∑ a, weight B E a * (c a + ∑ i, (B.mat a i : E) * u i ^ d) ^ q) = n) :
    ∑ a, weight B E a * scaled B d c t (fun i => t*u i) a ^ q = n*t^(d*q) := by
  have hs (a) : scaled B d c t (fun i => t*u i) a =
      (c a + ∑ i, (B.mat a i : E)*u i^d) * t^d := by
    rw [scaled,add_mul,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,mul_assoc,mul_comm (t^d)]
  simp_rw [hs,mul_pow]
  rw [← h,pow_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

omit [CharZero E] in
theorem scaled_mem (B : Data q D) (d : ℕ) (hc : ∀ i, c i ∈ V) (ht : t ∈ V)
    (hv : ∀ i, v i ∈ V) (a : Fin q) : scaled B d c t v a ∈ V :=
  add_mem (mul_mem (hc a) (pow_mem ht _)) (sum_mem fun i _ =>
    mul_mem (intCast_mem _ _) (pow_mem (hv i) _))

omit [CharZero E] in
theorem jac_mem (B : Data q D) (d : ℕ) (hc : ∀ i, c i ∈ V) (ht : t ∈ V)
    (hv : ∀ i, v i ∈ V) (p : Fin D) (a : Fin q) (i : Fin D) : jac B d c t v p a i ∈ V := by
  rw [jac]
  split
  · exact mul_mem (hc _) (mul_mem (natCast_mem _ _) (pow_mem ht _))
  exact mul_mem (intCast_mem _ _) (mul_mem (natCast_mem _ _) (pow_mem (hv i) _))

theorem scaled_grad (B : Data q D) (d : ℕ) (t : E) (hp : v p = 1)
    (hc : ∀ a, grad F (c a) = 0) (a : Fin q) :
    grad F (scaled B d c t v a) = ∑ i, jac B d c t v p a i • pole F t v p i := by
  rw [scaled,grad_add,grad_mul,hc,smul_zero,add_zero,grad_pow,smul_smul,grad_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ (fun i => jac B d c t v p a i • pole F t v p i) (Finset.mem_univ p)]
  rw [grad_mul,grad_int,smul_zero,add_zero,hp,one_pow,grad_one,smul_zero,zero_add,
    jac,ite_eq_left rfl,pole_p]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hip := (Finset.mem_erase.mp hi).1
  rw [grad_mul,grad_int,smul_zero,add_zero,grad_pow,smul_smul,jac,ite_eq_right hip,
    pole_other _ _ hip]

omit [CharZero E] in
theorem linear_combination_rows (J : Fin q → Fin D → E) (w : Fin q → E)
    (A : Matrix (Fin D) (Fin D) E) (g : Fin q → Fin D → E)
    (hg : ∀ a, g a = ∑ i, J a i • A i) :
    ∑ a, w a • g a = ∑ i, (∑ a, w a * J a i) • A i := by
  simp_rw [hg,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

#print axioms scaled_grad

end
end DiagonalUniform

end UnitGeneralPoleJac

-- GeneralDivide
section UnitGeneralDivide
/-! Divisibility for a weighted diagonal equation. -/
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

omit [CharZero E] in
theorem pow_test {x : E} (hq : 0 < q) (h : x ^ q ∈ V) : x ∈ V := by
  by_cases hx : x ∈ V
  · exact hx
  have hh : x ≠ 0 := fun he => hx (he ▸ V.zero_mem)
  have hi := (V.mem_or_inv_mem _).resolve_left hx
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  convert mul_mem h (pow_mem hi r) using 1
  rw [pow_succ,inv_pow]
  field_simp

omit [CharZero E] in
theorem pivot_divides {w y : Fin q → E} {n t : E} {d : ℕ}
    (hq : 0 < q) (hw : ∀ a, w a ∈ V)
    (he : ∑ i, w i * y i ^ q = n*t^(d*q)) (hn : n ≠ 0) (ht : t ≠ 0)
    (hv : n⁻¹ ∈ V) :
    ∃ a, y a ≠ 0 ∧ (∀ i, y i / y a ∈ V) ∧ t^d / y a ∈ V := by
  have hy : ∃ i, y i ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hn (pow_ne_zero (d*q) ht)
    rw [← he]; simp [h,zero_pow hq.ne']
  obtain ⟨a,ha,u,hu,he'⟩ := pivot V y hy
  have hh (i) : y i / y a ∈ V := by
    rw [← he' i,mul_div_cancel_right₀ _ ha]
    exact hu i
  refine ⟨a,ha,hh,pow_test hq ?_⟩
  have hz : (t^d / y a)^q = n⁻¹ * ∑ i, w i * (y i / y a)^q := by
    simp only [div_pow,← mul_div_assoc,← Finset.sum_div,he,pow_mul]
    field_simp
  rw [hz]
  exact mul_mem hv (sum_mem fun i _ => mul_mem (hw i) (pow_mem (hh i) q))

theorem grad_rat (F : Fin D → Abs E) (x : ℚ) : grad F (x:E) = 0 := by
  funext i
  simpa only [grad,Pi.zero_apply,show (x:E) = algebraMap ℚ E x by simp] using (F i).map_algebraMap x

theorem grad_diagonal {w y : Fin q → E} {n t : E} {d : ℕ}
    (hw : ∀ i, grad F (w i) = 0) (he : ∑ i, w i * y i ^ q = n*t^(d*q)) :
    (∑ i, (w i * ((q:E)*y i^(q-1))) • grad F (y i)) =
      n • ((↑(d*q):E) * t^(d*q-1)) • grad F t + t^(d*q) • grad F n := by
  have hg := congrArg (grad F) he
  rw [grad_sum,grad_mul,grad_pow] at hg
  refine Eq.trans ?_ hg
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_mul,hw,smul_zero,add_zero,grad_pow,smul_smul]

end
end DiagonalUniform

end UnitGeneralDivide

-- GeneralConeDet
section UnitGeneralConeDet
/-! The residue-zero chart. Divide precisely q-1 rows by the minimum-valued entry. -/
open Finset
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {A : Matrix (Fin D) (Fin D) E} {p : Fin D}
    {e : Fin q ↪ Fin D} {y W : Fin q → E} {t n : E} {d : ℕ}

omit [CharZero E] in
theorem det_selected (A : Matrix (Fin D) (Fin D) E) (c : Fin q → E) (a : Fin q)
    (h : p ≠ e a) (s : E) (u : Fin D → E)
    (he : u = s • A p + ∑ j, c j • A (e j)) :
    (A.updateRow (e a) u).det = c a * A.det := by
  let T := {i | i ≠ e a}
  have hsum : (∑ j ∈ univ.erase a, c j • A (e j)) ∈ Submodule.span E (A '' T) := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨e j,fun hx => (mem_erase.mp hj).1 (e.injective hx),rfl⟩)
  rw [he,det_updateRow_add,det_updateRow_smul,det_updateRow_eq_zero h,mul_zero,zero_add,
    ← add_sum_erase _ _ (mem_univ a),det_updateRow_add,det_updateRow_smul,updateRow_eq_self,
    det_update_mem A T (fun hh => hh rfl) _ hsum,add_zero]

theorem exchange_y (hW : ∀ i, grad F (W i) = 0) (hy : ∑ a, W a * y a ^ q = n*t^(d*q))
    (hp : A p = grad F t) (he : ∀ a, A (e a) = grad F (y a)) (a : Fin q) (h : p ≠ e a) :
    t^(d*q) * (A.updateRow (e a) (grad F n)).det = (W a*((q:E)*(y a)^(q-1)))*A.det := by
  have hg := grad_diagonal hW hy
  let s := -(n * ((↑(d*q) : E) * t^(d*q-1)))
  have hu : t^(d*q) • grad F n =
      s • A p + ∑ j, (W j*((q:E)*y j^(q-1))) • A (e j) := by
    rw [hp]
    simp_rw [he]
    rw [hg,smul_smul, neg_smul,neg_add_cancel_left]
  rw [← det_updateRow_smul]
  exact det_selected A (fun j => W j*((q:E)*y j^(q-1))) a h s _ hu

theorem cone_det (hd : 2 ≤ d) (hn : n ≠ 0) (ht : t ≠ 0) (hni : n⁻¹ ∈ V) (hnV : n ∈ V)
    (hq : 0 < q) (hW : ∀ i, grad F (W i) = 0) (hWV : ∀ i, W i ∈ V)
    (hWn : ∀ i, W i ≠ 0) (hI : ∀ i, (W i * (q:E))⁻¹ ∈ V) (hyV : ∀ a, y a ∈ V) (hy : ∑ a, W a * y a ^ q = n*t^(d*q))
    (hp : A p = grad F t) (he : ∀ a, A (e a) = grad F (y a))
    (hpe : ∀ i, p ≠ e i)
    (ho : ∀ i, i ≠ p → (∀ j, i ≠ e j) → ∃ x ∈ V, A i = grad F x) :
    IntegralForm V F (A.det / t^(d*q)) := by
  obtain ⟨a,ha,hqu,hr⟩ := pivot_divides hq hWV hy hn ht hni
  obtain ⟨m,z,w,hz,hw,hz0,heq,htw⟩ := divide_power ha ht (hyV a) hr (by omega)
  let T := (Finset.univ.image e).erase (e a)
  let l : Fin D → E := fun i => if i ∈ T then (y a)⁻¹ else 1
  let M := A.updateRow (e a) (grad F n)
  let N : Matrix (Fin D) (Fin D) E := Matrix.of fun i => l i • M i
  have hN (i) : N i = l i • M i := rfl
  have hcard : #T = q-1 := by
    unfold T
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ a)),card_image_of_injective _ e.injective,
      card_univ,Fintype.card_fin]
  have hprod : (∏ i, l i) = ((y a)⁻¹)^(q-1) := by
    unfold l
    rw [prod_ite_mem _ _ (fun _ => (y a)⁻¹),univ_inter,prod_const,hcard]
  have hdet : N.det = ((y a)⁻¹)^(q-1) * M.det := (det_mul_column l M).trans (by rw [hprod])
  have hpT : p ∉ T := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_of_mem_erase hi)
    exact hpe j hj.symm
  have hpN : N p = grad F t := by
    rw [hN,show l p = 1 from ite_eq_right hpT,one_smul,show M p = A p from updateRow_ne (hpe a),hp]
  have hlog : ∀ i, i ≠ p → LogRow V F t z (N i) := by
    intro i hip
    rw [hN]
    by_cases hia : i = e a
    · subst i
      rw [show l (e a) = 1 from ite_eq_right (notMem_erase _ _),one_smul]
      exact .ordinary hnV updateRow_self
    rw [show M i = A i from updateRow_ne hia]
    by_cases hi : i ∈ T
    · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_of_mem_erase hi)
      rw [show l (e j) = (y a)⁻¹ from ite_eq_left hi,he]
      exact logRow_quotient heq ht hz0 (hqu j)
    rw [show l i = 1 from ite_eq_right hi,one_smul]
    obtain ⟨x,hx,hX⟩ := ho i hip (fun j hj => hi (mem_erase.mpr
      ⟨hia,mem_image.mpr ⟨j,mem_univ j,hj.symm⟩⟩))
    exact .ordinary hx hX
  have hh := (log_det htw hz hw hz0 hpN hlog).mul (hI a)
  have he' : t^(d*q) * M.det = (W a*((q:E)*y a^(q-1))) * A.det := exchange_y hW hy hp he a (hpe a)
  have heq' : A.det / t^(d*q) = (W a*(q:E))⁻¹ * N.det := by
    have hw := hWn a
    have hq0 : (q:E) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [hdet,inv_pow]
    field_simp
    linear_combination -he'
  rw [heq']
  exact hh

#print axioms cone_det

end
end DiagonalUniform

end UnitGeneralConeDet

-- GeneralDual
section UnitGeneralDual
/-! Dual coordinates on a selected set of three columns. -/
open BLWaring.Geometry Finset
namespace DiagonalUniform
noncomputable section
variable {q D : ℕ} {B : Data q D} {J : Finset (Fin D)}

theorem dual_columns (hB : GoodMatrix B) (hJ : #J = q) (j : Fin D) (hj : j ∈ J)
    (k : Type) [Field k] [CharZero k] :
    ∃ l : Fin q → k, ∀ i ∈ J, ∑ a, l a * (B.mat a i : k) = if i = j then 1 else 0 := by
  have hI := (hB k).1 J hJ.le
  have hs := hI.span_eq_top_of_card_eq_finrank' (by simpa using hJ)
  let b := Module.Basis.mk hI hs.ge
  let L := b.coord ⟨j,hj⟩
  let e := Pi.basisFun k (Fin q)
  refine ⟨fun a => L (e a),?_⟩
  intro i hi
  let x := BLWaring.Geometry.col (coeff B k) i
  have h1 : L x = if i = j then 1 else 0 := by
    have hx : x = b ⟨i,hi⟩ := (Module.Basis.mk_apply hI hs.ge ⟨i,hi⟩).symm
    rw [hx,show L = _ from rfl,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp [Finsupp.single_apply,eq_comm]
  have h2 := congrArg L (e.sum_repr x)
  rw [h1,map_sum] at h2
  simp_rw [map_smul,smul_eq_mul] at h2
  simp only [e,Pi.basisFun_repr] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem enumerate_three (hJ : #J = q) :
    ∃ e : Fin q ↪ Fin D, ∀ i, i ∈ J ↔ ∃ j, e j = i := by
  let f := (equivFinOfCardEq hJ).symm
  refine ⟨⟨fun i => f i,Subtype.val_injective.comp f.injective⟩,fun i => ⟨fun hi => ?_,?_⟩⟩
  · exact ⟨f.symm ⟨i,hi⟩,congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
  rintro ⟨j,rfl⟩
  exact (f j).property

end
end DiagonalUniform

end UnitGeneralDual

-- GeneralSpan
section UnitGeneralSpan
/-! Invert the differential of the lift on the three selected coordinates. -/
open Finset
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

omit [CharZero E] in
theorem span_by_dual {A M : Matrix (Fin D) (Fin D) E} (J : Finset (Fin D))
    (L : Fin q → Fin D → E) (hL : ∀ a i, L a i ∈ V)
    (h1 : ∀ a, (∑ i, L a i • A i) ∈ vspan V M)
    (h2 : ∀ i ∉ J, A i ∈ vspan V M)
    (hd : ∀ j ∈ J, ∃ w : Fin q → E, (∀ a, w a ∈ V) ∧
      ∀ i ∈ J, ∑ a, w a * L a i = if i = j then 1 else 0) :
    ∀ i, A i ∈ vspan V M := by
  intro j
  by_cases hj : j ∈ J
  · obtain ⟨w,hw,he⟩ := hd j hj
    let c := fun i => ∑ a, w a * L a i
    have ht : (∑ i, c i • A i) ∈ vspan V M := by
      rw [← linear_combination_rows L w A _ (fun _ => rfl)]
      exact (vspan V M).sum_mem fun a _ => vspan_smul (hw a) (h1 a)
    have ho : (∑ i ∈ univ.erase j, c i • A i) ∈ vspan V M := by
      apply Submodule.sum_mem
      intro i hi
      by_cases h : i ∈ J
      · rw [show c i = 0 from (he i h).trans (ite_eq_right (mem_erase.mp hi).1),zero_smul]
        exact (vspan V M).zero_mem
      exact vspan_smul (sum_mem fun a _ => mul_mem (hw a) (hL a i)) (h2 i h)
    rw [← add_sum_erase _ _ (mem_univ j),
      show c j = 1 from (he j hj).trans (ite_eq_left rfl),one_smul] at ht
    simpa only [add_sub_cancel_right] using (vspan V M).sub_mem ht ho
  exact h2 j hj

variable {k : Type} [Field k] [CharZero k] [Algebra k E] {J : Finset (Fin D)}
  {c : Fin q → E} {t : E} {v : Fin D → E} {B : Data q D} {p : Fin D} {d : ℕ}

theorem jac_dual (hB : GoodMatrix B) (hJ : #J = q) (hp : p ∉ J) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V)
    (hu : ∀ i ∈ J, v i ≠ 0 ∧ (v i)⁻¹ ∈ V) (c : Fin q → E) (t : E) :
    ∀ j ∈ J, ∃ w : Fin q → E, (∀ a, w a ∈ V) ∧
      ∀ i ∈ J, ∑ a, w a * jac B d c t v p a i = if i = j then 1 else 0 := by
  intro j hj
  obtain ⟨l,hl⟩ := dual_columns hB hJ j hj k
  let b := fun i => (d:E) * v i^(d-1)
  have hb : b j ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hu j hj).1)
  have hV : (b j)⁻¹ ∈ V := by
    have hm := hk (d:k)⁻¹
    rw [map_inv₀,map_natCast] at hm
    unfold b
    rw [mul_inv,← inv_pow]
    exact mul_mem hm (pow_mem (hu j hj).2 _)
  refine ⟨fun a => algebraMap k E (l a) * (b j)⁻¹,
    fun a => mul_mem (hk _) hV,fun i hi => ?_⟩
  have hip : i ≠ p := fun e => hp (e ▸ hi)
  have he := congrArg (algebraMap k E) (hl i hi)
  simp only [map_sum,map_mul,map_intCast] at he
  calc
    _ = (∑ a, algebraMap k E (l a) * (B.mat a i : E)) * ((b j)⁻¹ * b i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [jac,ite_eq_right hip]
      change _ * ((B.mat a i : E) * b i) = _
      ring
    _ = _ := by
      rw [he]
      by_cases hij : i = j
      · subst i
        simp [hb]
      simp [hij]

end
end DiagonalUniform

end UnitGeneralSpan

-- GeneralSingular
section UnitGeneralSingular
/-! Use three active coordinates other than the pole on the residual cone. -/
open Finset
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {c : Fin q → E} {t n : E} {v : Fin D → E} {B : Data q D} {p : Fin D} {d : ℕ}

theorem singular_det (hB : GoodMatrix B) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V) (hc : ∀ a, grad F (c a) = 0)
    (hp : v p = 1) (ht : t ≠ 0) (hn : n ≠ 0) (hcV : ∀ a, c a ∈ V)
    (htV : t ∈ V) (hnV : n ∈ V) (hni : n⁻¹ ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, weight B E a * scaled B d c t v a ^ q = n*t^(d*q))
    (J : Finset (Fin D)) (hJ : #J = q) (hjp : p ∉ J)
    (hju : ∀ i ∈ J, v i ≠ 0 ∧ (v i)⁻¹ ∈ V) :
    IntegralForm V F ((pole F t v p).det / t^(d*q)) := by
  classical
  let y := scaled B d c t v
  let A := pole F t v p
  obtain ⟨e,he⟩ := enumerate_three hJ
  let M : Matrix (Fin D) (Fin D) E := Matrix.of fun i =>
    if h : ∃ j, e j = i then grad F (y h.choose) else A i
  have hM (a) : M (e a) = grad F (y a) := by
    have h : ∃ j, e j = e a := ⟨a,rfl⟩
    change (if g : ∃ j, e j = e a then grad F (y g.choose) else A (e a)) = _
    rw [dite_eq_left h,e.injective h.choose_spec]
  have ho (i) (hi : i ∉ J) : M i = A i := by
    have hn : ¬∃ j, e j = i := fun hh => hi ((he i).mpr hh)
    exact dite_eq_right hn
  have hs : ∀ i, A i ∈ vspan V M := by
    refine span_by_dual J _ (jac_mem B d hcV htV hv p) ?_ ?_ (jac_dual hB hJ hjp hd hk hju c t)
    · intro a
      rw [← scaled_grad B d t hp hc a]
      exact hM a ▸ vspan_row V M (e a)
    · intro i hi
      rw [← ho i hi]
      exact vspan_row V M i
  apply IntegralForm.of_span hs
  have hq := B.hq
  have hvw (a) : weight B E a ∈ V := by
    simpa only [weight,map_ratCast] using hk (B.w a : k)
  have hi (a) : (weight B E a * (q:E))⁻¹ ∈ V := by
    simpa only [weight,map_ratCast,map_inv₀,map_mul,map_natCast] using hk ((B.w a : k) * (q:k))⁻¹
  refine cone_det hd hn ht hni hnV (by omega) (fun i => grad_rat F (B.w i))
    hvw (weight_ne B E) hi (scaled_mem B d hcV htV hv) hy
    ((ho p hjp).trans (pole_p _ _ _)) hM ?_ ?_
  · exact fun a h => hjp ((he p).mpr ⟨a,h.symm⟩)
  · intro i hip hi
    have hiJ : i ∉ J := fun h => (he i).mp h |>.elim (fun j hj => hi j hj.symm)
    exact ⟨v i,hv i,(ho i hiJ).trans (pole_other _ _ hip)⟩

#print axioms singular_det

end
end DiagonalUniform

end UnitGeneralSingular

-- GeneralSmooth
section UnitGeneralSmooth
/-! At a smooth point one unit partial derivative suffices. -/
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {c : Fin q → E} {t n : E} {v : Fin D → E} {B : Data q D} {p : Fin D} {d : ℕ}

def partialAt (B : Data q D) (d : ℕ) (y : Fin q → E) (v : Fin D → E) (i : Fin D) :=
  ((d:E)*v i^(d-1)) * ∑ a, weight B E a * ((q:E) * y a^(q-1)) * (B.mat a i : E)

theorem smooth_det (hp : v p = 1) (hc : ∀ a, grad F (c a) = 0)
    (ht : t ≠ 0) (hnV : n ∈ V) (htV : t ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, weight B E a * scaled B d c t v a ^ q = n*t^(d*q))
    (i : Fin D) (hip : i ≠ p)
    (hn : partialAt B d (scaled B d c t v) v i ≠ 0)
    (hu : (partialAt B d (scaled B d c t v) v i)⁻¹ ∈ V) :
    IntegralForm V F ((pole F t v p).det / t^(d*q)) := by
  let y := scaled B d c t v
  let A := pole F t v p
  let w := fun a => weight B E a * ((q:E) * y a ^ (q-1))
  let b := fun i => ∑ a, w a * jac B d c t v p a i
  let s := -(n * ((↑(d*q) : E) * t^(d*q-1)))
  have hg := grad_diagonal (fun i => grad_rat F (B.w i)) hy
  have he : t^(d*q) • grad F n = s • A p + ∑ j, b j • A j := by
    have e := linear_combination_rows _ w A _ (scaled_grad B d t hp hc)
    rw [show (∑ j, b j • A j) = _ from e.symm]
    unfold w y weight
    rw [hg,smul_smul,show A p = grad F t from pole_p _ _ _,neg_smul,neg_add_cancel_left]
  have hdet := det_exchange A b p i hip s _ he
  rw [det_updateRow_smul] at hdet
  have hbi : b i = partialAt B d (scaled B d c t v) v i := by
    unfold b w y partialAt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [jac,ite_eq_right hip]
    ring
  rw [hbi] at hdet
  have h1 : IntegralForm V F (A.updateRow i (grad F n)).det := by
    apply IntegralForm.det
    intro j
    by_cases hji : j = i
    · subst j
      exact ⟨n,hnV,updateRow_self⟩
    rw [show A.updateRow i (grad F n) j = A j from updateRow_ne hji]
    by_cases hjp : j = p
    · subst j
      exact ⟨t,htV,pole_p _ _ _⟩
    exact ⟨v j,hv j,pole_other _ _ hjp⟩
  change IntegralForm V F (A.det / t^(d*q))
  convert h1.mul hu using 1
  field_simp
  linear_combination -hdet

#print axioms smooth_det

end
end DiagonalUniform

end UnitGeneralSmooth

-- GeneralInfinity
section UnitGeneralInfinity
/-! Reduce the equation modulo the maximal ideal and treat both possibilities. -/
open IsLocalRing BLWaring.Geometry
open Varying Matrix
namespace DiagonalUniform
noncomputable section
open CubicUniform (grad grad_add grad_mul grad_sum grad_pow grad_int grad_one
  bracket IntegralForm rows pole pole_p pole_other from_pole pick_pole finite_chart
  vspan vspan_smul vspan_row det_exchange log_det LogRow logRow_quotient divide_power
  residue_unit residue_char)
variable {q D : ℕ} {E : Type} [Field E] [CharZero E]
  {V : ValuationSubring E} {F : Fin D → Abs E}

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
  {c : Fin q → E} {t n : E} {v : Fin D → E} {B : Data q D} {p : Fin D} {d : ℕ}

set_option maxHeartbeats 900000 in
theorem at_infinity (hB : GoodMatrix B) (hd : 2 ≤ d)
    (hk : ∀ z : k, algebraMap k E z ∈ V) (hc : ∀ a, grad F (c a) = 0)
    (hp : v p = 1) (ht : t ≠ 0) (hn : n ≠ 0) (hcV : ∀ a, c a ∈ V)
    (htV : t ∈ V) (htu : t⁻¹ ∉ V) (hnV : n ∈ V) (hni : n⁻¹ ∈ V) (hv : ∀ i, v i ∈ V)
    (hy : ∑ a, weight B E a * scaled B d c t v a ^ q = n*t^(d*q)) :
    IntegralForm V F ((pole F t v p).det / t^(d*q)) := by
  let T : V := ⟨t,htV⟩
  let C : Fin q → V := fun a => ⟨c a,hcV a⟩
  let N : V := ⟨n,hnV⟩
  let U : Fin D → V := fun i => ⟨v i,hv i⟩
  let Y : Fin q → V := fun a => C a * T^d + ∑ i, (B.mat a i : V) * U i ^ d
  let R := residue V
  let u := fun i => R (U i)
  let y := fun a => R (Y a)
  have := residue_char hk
  let f : k →+* V := (algebraMap k E).codRestrict V.toSubring hk
  let W := fun a => f (B.w a : k)
  have hW (a) : V.subtype (W a) = weight B E a := (map_ratCast (algebraMap k E) (B.w a))
  have hR (a) : R (W a) = weight B (ResidueField V) a := map_ratCast (R.comp f) (B.w a)
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 3) B.hq).ne'
  have hT : R T = 0 := by
    by_contra hm
    exact htu (residue_unit hm).2
  have hu : u p = 1 := by
    have he : U p = 1 := Subtype.ext hp
    exact (congrArg R he).trans (map_one R)
  have hY (a) : V.subtype (Y a) = scaled B d c t v a := by
    simp only [Y,map_add,map_mul,map_pow,map_sum,map_intCast]
    rfl
  have he : ∑ a, W a * Y a ^ q = N*T^(d*q) := by
    apply (show Function.Injective V.subtype from Subtype.val_injective)
    simp only [map_sum,map_pow,hY,map_mul,hW]
    exact hy
  have hf : ∑ a, weight B (ResidueField V) a * y a ^ q = 0 := by
    have hh := congrArg R he
    simpa only [map_sum,map_pow,map_mul,hR,hT,zero_pow (mul_ne_zero (show d ≠ 0 by omega) hq0),mul_zero] using hh
  have hl : y = liftValue (coeff B (ResidueField V)) d u := by
    funext a
    simp only [y,Y,map_add,map_mul,map_pow,map_sum,map_intCast,hT,zero_pow (show d ≠ 0 by omega),
      mul_zero,zero_add]
    rfl
  by_cases h : y = 0
  · obtain ⟨J,hJ,hpJ,hj⟩ := on_cone hB hd u p hu (hl.symm.trans h)
    exact singular_det hB hd hk hc hp ht hn hcV htV hnV hni hv hy J hJ hpJ
      (fun i hi => residue_unit (hj i hi))
  obtain ⟨i,hip,hi,hg⟩ := off_pole hB hd u p hu y hl hf h
  let b : V := (d:V)*U i^(d-1) * ∑ a, W a * ((q:V) * (Y a)^(q-1)) * (B.mat a i : V)
  have hb : R b ≠ 0 := by
    simp only [b,map_mul,map_natCast,map_pow,map_sum,map_intCast,hR]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hi)) hg
  have hbe : V.subtype b = partialAt B d (scaled B d c t v) v i := by
    simp only [b,map_mul,map_natCast,map_pow,map_sum,map_intCast,hW,hY]
    rfl
  have hbu := residue_unit hb
  rw [hbe] at hbu
  exact smooth_det hp hc ht hnV htV hv hy i hip hbu.1 hbu.2

#print axioms at_infinity

end
end DiagonalUniform

end UnitGeneralInfinity

-- GeneralCharts
section UnitGeneralCharts
/-! All local charts, with an exponent chosen arbitrarily far out. -/
open Varying WaringInput WaringInput.UniformPoints.PointBounds
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)
open CubicUniform (grad finite_chart pick_pole from_pole LiftTheorem)


theorem GoodMatrix.chart {q D d : ℕ} {B : Data q D} (hB : GoodMatrix B)
    (hd : 2 ≤ d) (hD : d*q = D+2) : Chart B d := by
  intro k E _ _ _ _ _ u c n hi he V hk F hF
  by_cases hu : ∀ i, u i ∈ V
  · exact finite_chart hu
  obtain ⟨p,hp,hv,hm,hw⟩ := pick_pole hu
  let t := (u p)⁻¹
  have hn := level_nonzero (B:=B) (by omega) hi he
  have hc : ∀ a, grad F (algebraMap k E (c a)) = 0 := fun a => funext fun i => hF i a
  have hni : (algebraMap k E n)⁻¹ ∈ V := by rw [← map_inv₀]; exact hk _
  have ht : t⁻¹ ∉ V := by simpa only [t,inv_inv]
  have he' := scaled_eq (B:=B) (c:=fun i => algebraMap k E (c i)) (d:=d) (u:=u) t he
  have hp' : t * u p = 1 := inv_mul_cancel₀ (by intro h; simp [h] at hp)
  apply from_pole hD (p:=p) rfl hp hv hw
  exact at_infinity hB hd hk hc (p:=p) hp' hp hn (fun i => hk _) hv ht (hk _) hni hw he'


open BLWaring PrimeSpectrum Finset

theorem all_charts (h : Lang) (lift : LiftTheorem) (q : ℕ) (hq : 3 ≤ q)
    (d : ℕ) (hd : 2 ≤ d) : DiagonalChartInput q d := by
  intro a ha
  obtain ⟨B,hw,hB⟩ := good_matrix (d*q-2) hq a ha
  have hdim : d*q = d*q-2+2 := by
    have h1 := Nat.mul_le_mul hd hq
    omega
  have hu := uniform_of_geometry h ((hB.chart hd hdim).geometry lift) hdim.symm
  rw [hw] at hu
  obtain ⟨g,hg,M,hM⟩ := hu
  refine ⟨B.mat,basicOpen g,?_,M,?_⟩
  · exact ⟨⟨⊥,inferInstance⟩,hg⟩
  · intro c n S hs
    exact hM c n S hs

theorem all_Kstar (h : Lang) (lift : LiftTheorem) (q : ℕ) (hq : 3 ≤ q) :
    HypothesisKstar q :=
  hypothesisKstar_of_charts hq (all_charts h lift q hq)

theorem all_pointwise (h : Lang) (lift : LiftTheorem) (q : ℕ) (hq : 3 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : MvPolynomial (Fin q) ℚ, H ≠ 0 ∧ weightedPolynomial q (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations q n | MvPolynomial.eval (castVec x) H ≠ 0} : ℝ) ≤
          A * (n : ℝ)^ε :=
  pointwise_of_charts hq (all_charts h lift q hq) hε

#print axioms GoodMatrix.chart
#print axioms all_charts
#print axioms all_Kstar
#print axioms all_pointwise

end
end DiagonalUniform

end UnitGeneralCharts

-- DualLift
section UnitDualLift
/-! Lift a derivation of the coefficient field by formal smoothness of a ring.
The square-zero extension is given the twisted algebra structure on the base. -/
open Varying TrivSqZeroExt
namespace CubicUniform
noncomputable section

variable {k R E : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]

def twist (R : Type) [CommRing R] [Algebra k R] (β : Abs k) :
    k →+* TrivSqZeroExt R R where
  toFun x := TrivSqZeroExt.inl (algebraMap k R x) + TrivSqZeroExt.inr (algebraMap k R (β x))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    simp [Derivation.leibniz,smul_eq_mul]
    rw [mul_comm (algebraMap k R (β x))]

theorem twist_lift [Algebra.FormallySmooth k R] (β : Abs k) :
    ∃ f : R →+* TrivSqZeroExt R R, (∀ a, (f a).fst = a) ∧
      ∀ c, (f (algebraMap k R c)).snd = algebraMap k R (β c) := by
  let : Algebra k (TrivSqZeroExt R R) := (twist R β).toAlgebra
  let g : TrivSqZeroExt R R →ₐ[k] R :=
    { (fstHom R R R).toRingHom with
      commutes' := by
        intro x
        change ((twist R β) x).fst = _
        simp [twist] }
  have hs : Function.Surjective g := fst_surjective
  have hn : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2,kerIdeal_sq R R⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k R) g hs hn
  refine ⟨f.toRingHom,Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k R) g hs hn,?_⟩
  intro c
  change (f (algebraMap k R c)).snd = _
  rw [f.commutes]
  change ((twist R β) c).snd = _
  simp [twist]

theorem extend_on_smooth [Algebra.FormallySmooth k R] [Algebra ℚ R] (β : Abs k) :
    ∃ b : Derivation ℚ R R, ∀ c, b (algebraMap k R c) = algebraMap k R (β c) := by
  obtain ⟨f,hf,he⟩ := twist_lift (R:=R) β
  let l := (sndHom R R).toAddMonoidHom.comp f.toAddMonoidHom
  let L : R →ₗ[ℚ] R := { l with map_smul' := fun c x => map_rat_smul l c x }
  refine ⟨Derivation.mk' L ?_,he⟩
  intro x y
  change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
  rw [map_mul,snd_mul,hf,hf,smul_eq_mul,op_smul_eq_mul,mul_comm _ y]
  rfl

variable [Field E] [CharZero E] [Algebra R E]

theorem frac_derivation [Algebra ℚ R] [IsFractionRing R E]
    (b : Derivation ℚ R R) :
    ∃ D : Abs E, ∀ x, D (algebraMap R E x) = algebraMap R E (b x) := by
  have : Algebra.FormallyEtale R E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  let d := (Algebra.linearMap R E).compDer b
  let f : Ω[E⁄ℚ] →ₗ[E] E :=
    (LinearMap.liftBaseChange E d.liftKaehlerDifferential).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ R E).symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D ℚ E),fun x => ?_⟩
  change f (KaehlerDifferential.D ℚ E (algebraMap R E x)) = _
  simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem lift_on_smooth [Algebra k E] [IsScalarTower k R E]
    [Algebra.FormallySmooth k R] [IsFractionRing R E] (β : Abs k) :
    ∃ D : Abs E, Extends β D ∧ ∀ x, D (algebraMap R E x) ∈ Set.range (algebraMap R E) := by
  let : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ k)
  obtain ⟨b,hb⟩ := extend_on_smooth (R:=R) β
  obtain ⟨D,hD⟩ := frac_derivation (E:=E) b
  refine ⟨D,fun c => ?_,fun x => ⟨_,(hD x).symm⟩⟩
  rw [IsScalarTower.algebraMap_apply k R E,hD,hb,IsScalarTower.algebraMap_apply k R E]

#print axioms lift_on_smooth

end
end CubicUniform

end UnitDualLift

-- BoundedModel
section UnitBoundedModel
/-! A finite type model, oriented to be inside a given valuation ring. -/
open Varying Set
namespace CubicUniform
noncomputable section

variable {k E : Type} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem finite_model (h : (⊤ : IntermediateField k E).FG)
    (hk : ∀ c : k, algebraMap k E c ∈ V) (S : Set E) (hs : S.Finite)
    (hv : ∀ x ∈ S, x ∈ V) :
    ∃ A : Subalgebra k E, Algebra.FiniteType k A ∧ IsFractionRing A E ∧
      (∀ x ∈ S, x ∈ A) ∧ ∀ x ∈ A, x ∈ V := by
  classical
  obtain ⟨G,hG⟩ := h
  let f := fun x : E => if x ∈ V then x else x⁻¹
  let T := S ∪ f '' (G : Set E)
  have hT : T.Finite := hs.union (G.finite_toSet.image f)
  have hV : ∀ x ∈ T, x ∈ V := by
    rintro x (hx|⟨x,_,rfl⟩)
    · exact hv x hx
    unfold f
    split
    · assumption
    · exact (V.mem_or_inv_mem x).resolve_left (by assumption)
  have htop : IntermediateField.adjoin k T = ⊤ := by
    apply top_unique
    rw [← hG,IntermediateField.adjoin_le_iff]
    intro x hx
    have hm := IntermediateField.subset_adjoin k T (show f x ∈ T from Or.inr ⟨x,hx,rfl⟩)
    unfold f at hm
    split at hm
    · exact hm
    · simpa using (IntermediateField.adjoin k T).inv_mem hm
  refine ⟨Algebra.adjoin k T,Algebra.FiniteType.adjoin_of_finite hT,?_,
    fun x hx => Algebra.subset_adjoin (show x ∈ T from Or.inl hx),?_⟩
  · apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin k T := htop.symm ▸ IntermediateField.mem_top
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  intro x hx
  exact Algebra.adjoin_induction (p:=fun x _ => x ∈ V) hV hk
    (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx

theorem normalized_inside (A : Subalgebra k E) (h : ∀ x ∈ A, x ∈ V) :
    ∀ x ∈ integralClosure A E, x ∈ V := by
  let f : A →+* V := (algebraMap A E).codRestrict V.toSubring (fun x => h _ x.property)
  let : Algebra A V := f.toAlgebra
  have : IsScalarTower A V E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x hx
  have hi : IsIntegral A x := hx
  have hV : V.valuation.Integers V :=
    ⟨Subtype.val_injective,fun x => (V.valuation_le_one_iff _).mpr x.2,
      fun {r} hr => ⟨⟨r,(V.valuation_le_one_iff _).mp hr⟩,rfl⟩⟩
  have : IsIntegrallyClosed V := hV.isIntegrallyClosed
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A:=V))
  exact y.property

#print axioms finite_model
#print axioms normalized_inside

end
end CubicUniform

end UnitBoundedModel

-- HeightOne
section UnitHeightOne
/-! A single exclusion requires just one prime over a principal ideal.
No smooth global compactification is required. -/
open IsLocalRing
namespace CubicUniform
noncomputable section

variable {A E : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [Field E] [Algebra A E] [IsFractionRing A E]

omit [IsIntegrallyClosed A] [IsDomain A] in
theorem small_prime {a : A} (h : ¬IsUnit a) :
    ∃ p : Ideal A, p.IsPrime ∧ a ∈ p ∧ p.height ≤ 1 := by
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp h)
  exact ⟨p,hp.1.1,hp.1.2 (Ideal.mem_span_singleton_self a),
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp⟩

theorem small_regular (p : Ideal A) [p.IsPrime] (hp : p.height ≤ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra A R] [IsLocalization.AtPrime R p] :
    IsRegularLocalRing R := by
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  have hr : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R p.primeCompl p.primeCompl_le_nonZeroDivisors
  have hd : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff,IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast hp
  have : IsPrincipalIdealRing R := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 1 4).mpr
    exact ⟨hr,fun I hi hI => eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd I hi hI)⟩
  infer_instance

theorem local_model {z : E} (hz : z ≠ 0) (a : A) (ha : algebraMap A E a = z⁻¹) (hu : ¬IsUnit a) :
    ∃ R : Subalgebra A E, IsRegularLocalRing R ∧ Algebra.EssFiniteType A R ∧ z ∉ R := by
  obtain ⟨p,hp,ham,h1⟩ := small_prime hu
  let R := Localization.subalgebra E p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : IsLocalization.AtPrime R p := inferInstanceAs (IsLocalization p.primeCompl R)
  refine ⟨R,small_regular p h1 R,Algebra.EssFiniteType.of_isLocalization R p.primeCompl,?_⟩
  intro h
  have he : algebraMap A R a * (⟨z,h⟩ : R) = 1 := by
    apply Subtype.ext
    change algebraMap A E a * z = 1
    rw [ha,inv_mul_cancel₀ hz]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff R p a).mp (IsUnit.of_mul_eq_one _ he) ham

#print axioms local_model

end
end CubicUniform

end UnitHeightOne

-- RegularTest
section UnitRegularTest
/-! Interface to two standard commutative algebra results in the Tau Ceti project.
The hypotheses are isolated here to keep the other developments portable. -/
open Varying IsLocalRing
namespace CubicUniform
noncomputable section

def FiniteNormalization : Prop :=
  ∀ (k A E : Type) [Field k] [CharZero k] [CommRing A] [Field E] [Algebra k A] [Algebra.FiniteType k A]
    [IsDomain A] [Algebra A E] [IsFractionRing A E], Module.Finite A (integralClosure A E)

def RegularSmooth : Prop :=
  ∀ (k R : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [Algebra.EssFiniteType k R] [IsRegularLocalRing R]
    [Algebra.FormallySmooth k (ResidueField R)], Algebra.FormallySmooth k R

variable {k E A : Type} [Field k] [CharZero k] [Field E] [CharZero E] [Algebra k E]
    [CommRing A] [IsDomain A] [Algebra A E] [IsFractionRing A E]
    [Algebra k A] [IsScalarTower k A E] [Algebra.FiniteType k A]

theorem regular_smooth (smooth : RegularSmooth) (k R : Type)
    [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    [IsRegularLocalRing R] : Algebra.FormallySmooth k R := by
  have : Algebra.EssFiniteType k (ResidueField R) := .comp _ R _
  have : Algebra.FormallySmooth k (ResidueField R) := .of_perfectField
  exact smooth k R

theorem regular_test (smooth : RegularSmooth) [IsIntegrallyClosed A]
    {S : Set E} (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap A E))
    {z : E} (hz : z ≠ 0) (a : A) (ha : algebraMap A E a = z⁻¹) (hu : ¬IsUnit a) :
    ∃ R : Subring E, (∀ s ∈ S, s ∈ R) ∧ z ∉ R ∧
      ∀ β : Abs k, ∃ D : Abs E, Extends β D ∧ ∀ x ∈ R, D x ∈ R := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨R,hr,hf,hzR⟩ := local_model hz a ha hu
  have : Algebra.EssFiniteType k R := .comp k A R
  have : Algebra.FormallySmooth k R := regular_smooth smooth k R
  refine ⟨R.toSubring,?_,hzR,?_⟩
  · intro s hs
    obtain ⟨x,rfl⟩ := hS s hs
    exact R.algebraMap_mem x
  · intro β
    obtain ⟨D,hD,hd⟩ := lift_on_smooth (R:=R) (E:=E) β
    refine ⟨D,hD,fun x hx => ?_⟩
    obtain ⟨y,hy⟩ := hd ⟨x,hx⟩
    change (y:E) = D x at hy
    rw [← hy]
    exact y.property

#print axioms regular_test

end
end CubicUniform

end UnitRegularTest

-- CubicCharts
section UnitCubicCharts
/-! All local charts, with an exponent chosen arbitrarily far out. -/
open Varying WaringInput WaringInput.UniformPoints.PointBounds
namespace CubicUniform
noncomputable section

theorem GoodMatrix.chart {D d : ℕ} {B : Matrix3 D} (hB : GoodMatrix B)
    (hd : 2 ≤ d) (hD : d*3 = D+2) : Chart B d := by
  intro k E _ _ _ _ _ u c n hi he V hk F hF
  by_cases hu : ∀ i, u i ∈ V
  · exact finite_chart hu
  obtain ⟨p,hp,hv,hm,hw⟩ := pick_pole hu
  let t := (u p)⁻¹
  have hn := level_nonzero (by omega) hi he
  have hc : ∀ a, grad F (algebraMap k E (c a)) = 0 := fun a => funext fun i => hF i a
  have hni : (algebraMap k E n)⁻¹ ∈ V := by rw [← map_inv₀]; exact hk _
  have ht : t⁻¹ ∉ V := by simpa only [t,inv_inv]
  have he' := scaled_eq (B:=B) (c:=fun i => algebraMap k E (c i)) (d:=d) (u:=u) t he
  have hp' : t * u p = 1 := inv_mul_cancel₀ (by intro h; simp [h] at hp)
  apply from_pole hD (p:=p) rfl hp hv hw
  exact at_infinity hB hd hk hc (p:=p) hp' hp hn (fun i => hk _) hv ht (hk _) hni hw he'

theorem cubic_charts : Charts := by
  intro N
  let d := max N 2
  have hd : 2 ≤ d := le_max_right _ _
  obtain ⟨B,hB⟩ := good_matrix (d*3-2)
  exact ⟨d,le_max_left _ _,hd,B,hB.chart hd (by omega)⟩

theorem sixth_of_lift (h : Lang) (lift : LiftTheorem) : CubicMoment :=
  sixth_of_charts h lift cubic_charts

theorem announced_sixth_of_lift (h : Statement) (lift : LiftTheorem) : CubicMoment :=
  sixth_of_lift h.2.1 lift

#print axioms cubic_charts
#print axioms sixth_of_lift
#print axioms announced_sixth_of_lift
#check @sixth_of_lift

end
end CubicUniform

end UnitCubicCharts

-- NormalizedLift
section UnitNormalizedLift
/-! Prove the lifting property using the normalization and smoothness results. -/
open Varying WaringInput WaringInput.UniformPoints.PointBounds
namespace CubicUniform
noncomputable section

theorem normalized_lift (finite : FiniteNormalization) (smooth : RegularSmooth) :
    LiftTheorem := by
  intro k E _ _ _ _ _ h V hk S hs hv z hz
  have hz0 : z ≠ 0 := fun he => hz (he ▸ V.zero_mem)
  have hzi := (V.mem_or_inv_mem z).resolve_left hz
  have hS : ∀ x ∈ insert z⁻¹ S, x ∈ V := by
    rintro x (rfl|hx)
    · exact hzi
    exact hv x hx
  obtain ⟨A,hfin,hfrac,hA,hV⟩ := finite_model h hk _ (hs.insert z⁻¹) hS
  let B := integralClosure A E
  have hB := normalized_inside A hV
  have : Module.Finite A B := finite k A E
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans hfin (Module.Finite.finiteType B)
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension E
  let a : B := algebraMap A B ⟨z⁻¹,hA _ (Set.mem_insert _ _)⟩
  have ha : algebraMap B E a = z⁻¹ := rfl
  have hu : ¬IsUnit a := by
    intro hun
    obtain ⟨b,hb⟩ := hun.exists_right_inv
    have hb' := congrArg (algebraMap B E) hb
    rw [map_mul,ha,map_one,inv_mul_eq_one₀ hz0] at hb'
    have hm : algebraMap B E b ∈ V := hB _ b.property
    exact hz (hb' ▸ hm)
  apply regular_test smooth _ hz0 a ha hu
  intro x hx
  exact ⟨algebraMap A B ⟨x,hA _ (Set.mem_insert_of_mem _ hx)⟩,rfl⟩

theorem sixth_of_algebra (lang : Lang) (finite : FiniteNormalization) (smooth : RegularSmooth) :
    CubicMoment :=
  sixth_of_lift lang (normalized_lift finite smooth)

theorem announced_sixth_of_algebra (h : Statement) (finite : FiniteNormalization)
    (smooth : RegularSmooth) : CubicMoment :=
  sixth_of_algebra h.2.1 finite smooth

#print axioms normalized_lift
#print axioms sixth_of_algebra
#print axioms announced_sixth_of_algebra
#check @sixth_of_algebra

end
end CubicUniform

end UnitNormalizedLift

-- GeneralMoment
section UnitGeneralMoment
/-! Critical moments for all degrees, including even degrees. -/
open BLWaring WaringInput.UniformPoints.PointBounds MeasureTheory
open scoped Interval
namespace DiagonalUniform
noncomputable section

def Moment (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P →
    (∫ t : ℝ in 0..1, ‖weylSum q ⌊P⌋₊ t‖ ^ (2*q)) ≤ A * P ^ ((q:ℝ) + ε)

theorem all_moments (lang : Lang) (lift : CubicUniform.LiftTheorem)
    (q : ℕ) (hq : 3 ≤ q) : Moment q := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  let d := max 2 N
  have hd : 2 ≤ d := le_max_left _ _
  have hNd : N ≤ d := le_max_right _ _
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : 2/ε < (d:ℝ) := hN.trans_le (by exact_mod_cast hNd)
  have he : 2 / (d : ℝ) ≤ ε := by
    apply (div_le_iff₀ hd0).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp ht).le
  have hD : d*q-2+2 = d*q := by have := Nat.mul_le_mul hd hq; omega
  obtain ⟨A,hA⟩ := analytic_moment_from_uniform q d (d*q-2) (by omega) hD
    (all_charts lang lift q hq d hd).signed
  refine ⟨A, fun P hP => (hA P hP).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hP (add_le_add_right he _)) (by positivity)

theorem all_from_algebra (h : Lang) (finite : CubicUniform.FiniteNormalization)
    (smooth : CubicUniform.RegularSmooth) :
    ∀ q : ℕ, 3 ≤ q → (∀ d : ℕ, 2 ≤ d → DiagonalChartInput q d) ∧ HypothesisKstar q ∧ Moment q := by
  intro q hq
  have l := CubicUniform.normalized_lift finite smooth
  exact ⟨all_charts h l q hq,all_Kstar h l q hq,all_moments h l q hq⟩

#print axioms all_from_algebra
#check @all_from_algebra

end
end DiagonalUniform

end UnitGeneralMoment
