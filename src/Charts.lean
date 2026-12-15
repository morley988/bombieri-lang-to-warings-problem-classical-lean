import Foundations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Regular.SMul
import Mathlib.Computability.Ackermann
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Ring

-- FiniteTests
section UnitFiniteTests
/-!
A finite linear integrality problem over any valuation ring can be tested with
subrings meeting finitely many membership tests and just one nonmembership test.
-/
namespace Varying
noncomputable section
variable {E ι : Type} [Field E] [Fintype ι] {j : ℕ}

def evaluate (h : ι → E) (M : ι → Fin j → E) (t : Fin j → E) (i : ι) :=
  h i + ∑ a, t a * M i a

def Testable (V : ValuationSubring E) (h : ι → E) (M : ι → Fin j → E) : Prop :=
  ∀ S : Set E, S.Finite → (∀ s ∈ S, s ∈ V) → ∀ z, z ∉ V →
    ∃ R : Subring E, (∀ s ∈ S, s ∈ R) ∧ z ∉ R ∧
      ∃ t : Fin j → E, ∀ i, evaluate h M t i ∈ R

theorem pivot (V : ValuationSubring E) (x : ι → E) (h : ∃ i, x i ≠ 0) :
    ∃ p, x p ≠ 0 ∧ ∃ c : ι → E, (∀ i, c i ∈ V) ∧ ∀ i, c i * x p = x i := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (x i))
    ⟨a,Finset.mem_univ _⟩
  choose c hc using fun i => (V.valuation_le_iff _ _).mp (hp i (Finset.mem_univ i))
  refine ⟨p,fun he => ha ?_,fun i => (c i : E),fun i => (c i).2,hc⟩
  rw [← hc a,he,mul_zero]

theorem solve_tests (V : ValuationSubring E) (h : ι → E) (M : ι → Fin j → E)
    (ht : Testable V h M) : ∃ t, ∀ i, evaluate h M t i ∈ V := by
  classical
  induction j generalizing h with
  | zero =>
    refine ⟨0,fun i => ?_⟩
    simp only [evaluate,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    by_contra hn
    obtain ⟨R,_,hz,t,he⟩ := ht ∅ Set.finite_empty (by simp) _ hn
    exact hz (by simpa [evaluate] using he i)
  | succ j ih =>
    let A (i : ι) (a : Fin j) := M i a.succ
    by_cases hh : ∃ i, M i 0 ≠ 0
    · obtain ⟨p,hp,c,hc,hm⟩ := pivot V (fun i => M i 0) hh
      let f (i : ι) := h i - c i * h p
      let B (i : ι) (a : Fin j) := A i a - c i * A p a
      have elim (t : Fin (j+1) → E) (i : ι) :
          evaluate f B (fun a => t a.succ) i =
            evaluate h M t i - c i * evaluate h M t p := by
        simp only [evaluate,f,B,A,Fin.sum_univ_succ (n := j),mul_sub,Finset.sum_sub_distrib]
        simp only [mul_left_comm _ (c i),← Finset.mul_sum]
        rw [← hm i]
        ring
      have hn : Testable V f B := by
        intro S hS hv z hz
        obtain ⟨R,hr,hz',t,he⟩ := ht (S ∪ Set.range c) (hS.union (Set.finite_range c))
          (fun s hs => hs.elim (hv s) (by rintro ⟨i,rfl⟩; exact hc i)) _ hz
        refine ⟨R,fun a ha => hr _ (.inl ha),hz',fun a => t a.succ,fun i => ?_⟩
        rw [elim]
        exact sub_mem (he _) (mul_mem (hr _ (.inr ⟨i,rfl⟩)) (he _))
      obtain ⟨t,he⟩ := ih f B hn
      let t' : Fin (j+1) → E := Fin.cons (-(evaluate h A t p) / M p 0) t
      have hzero : evaluate h M t' p = 0 := by
        rw [evaluate,Fin.sum_univ_succ]
        simp only [t',Fin.cons_zero,Fin.cons_succ,div_mul_cancel₀ _ hp,evaluate,A]
        ring
      refine ⟨t',fun i => ?_⟩
      have eq := elim t' i
      simp only [t',Fin.cons_succ] at eq
      change evaluate f B t i = evaluate h M t' i - c i * evaluate h M t' p at eq
      rw [hzero,mul_zero,sub_zero] at eq
      exact eq ▸ he i
    · push Not at hh
      have tail (t : Fin (j+1) → E) (i : ι) :
          evaluate h M t i = evaluate h A (fun a => t a.succ) i := by
        rw [evaluate,Fin.sum_univ_succ,hh,mul_zero,zero_add]
        rfl
      have hn : Testable V h A := by
        intro S hS hv z hz
        obtain ⟨R,hr,hz',t,he⟩ := ht S hS hv z hz
        exact ⟨R,hr,hz',fun a => t a.succ,fun i => (tail t i) ▸ he i⟩
      obtain ⟨t,he⟩ := ih h A hn
      refine ⟨Fin.cons 0 t,fun i => ?_⟩
      rw [tail]
      simpa only [Fin.cons_succ] using he i

#print axioms solve_tests
end
end Varying

end UnitFiniteTests

-- UltraField
section UnitUltraField
/-!
Ultraproducts of varying fields using the kernel of eventual vanishing.
This module is independent of the Waring family and of all Diophantine hypotheses.
-/

open Filter
namespace Varying
noncomputable section
variable {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]

def vanishing : Ideal (∀ i, F i) where
  carrier := {x | ∀ᶠ i in (U : Filter I), x i = 0}
  zero_mem' := .of_forall (fun _ => rfl)
  add_mem' := by
    intro a b ha hb
    exact (ha.and hb).mono fun i h => show a i + b i = 0 by rw [h.1,h.2,zero_add]
  smul_mem' := by
    intro a x hx
    exact hx.mono fun i h => show a i * x i = 0 by rw [h,mul_zero]

theorem maximal : (vanishing U F).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_,?_⟩
  · change ¬ ∀ᶠ i in (U : Filter I), (1 : F i) = 0
    exact fun h => h.exists.elim fun _ e => one_ne_zero e
  intro J x hJ hx h
  have hu : ∀ᶠ i in (U : Filter I), x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
  have hdiff : 1 - x⁻¹*x ∈ vanishing U F :=
    hu.mono fun i hi => show (1 : F i) - (x i)⁻¹ * x i = 0 by rw [inv_mul_cancel₀ hi,sub_self]
  have hsum := J.add_mem (hJ hdiff) (J.mul_mem_left x⁻¹ h)
  rwa [sub_add_cancel] at hsum

def ProdK := (∀ i, F i) ⧸ vanishing U F

instance instField : Field (ProdK U F) :=
  letI := maximal U F
  Ideal.Quotient.field _

def send : (∀ i, F i) →+* ProdK U F := Ideal.Quotient.mk (vanishing U F)

theorem onto : Function.Surjective (send U F) := Ideal.Quotient.mk_surjective

theorem zero_iff {x : ∀ i, F i} :
    send U F x = 0 ↔ ∀ᶠ i in (U : Filter I), x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem ne_iff {x : ∀ i, F i} :
    send U F x ≠ 0 ↔ ∀ᶠ i in (U : Filter I), x i ≠ 0 :=
  (not_congr (zero_iff U F)).trans Ultrafilter.eventually_not.symm

theorem eq_iff {x y : ∀ i, F i} :
    send U F x = send U F y ↔ ∀ᶠ i in (U : Filter I), x i = y i := by
  rw [← sub_eq_zero, ← map_sub, zero_iff]
  exact eventually_congr (.of_forall fun i => sub_eq_zero)

theorem inv_send (x : ∀ i, F i) : (send U F x)⁻¹ = send U F (fun i => (x i)⁻¹) := by
  by_cases h : send U F x = 0
  · rw [h,inv_zero]
    exact ((zero_iff U F).mpr (((zero_iff U F).mp h).mono fun i hi => by simp [hi])).symm
  · apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← map_one (send U F),eq_iff]
    exact ((ne_iff U F).mp h).mono fun i hi => mul_inv_cancel₀ hi

abbrev Constants (k : Type) [Field k] := ProdK U (fun _ : I => k)

def extend (G : I → Type) [∀ i, Field (G i)] (f : ∀ i, F i →+* G i) :
    ProdK U F →+* ProdK U G :=
  Ideal.Quotient.lift (vanishing U F)
    ((send U G).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (by
      intro x h
      apply (zero_iff U G).mpr
      exact (show ∀ᶠ i in (U : Filter I), x i = 0 from h).mono fun i hi =>
        show f i (x i) = 0 by rw [hi,map_zero])

theorem extend_apply (G : I → Type) [∀ i, Field (G i)] (f : ∀ i, F i →+* G i)
    (x : ∀ i, F i) : extend U F G f (send U F x) = send U G (fun i => f i (x i)) := rfl

def diagonal (k : Type) [Field k] : k →+* Constants U k :=
  (send U _).comp (Pi.constRingHom I k)

theorem send_det {n : Type} [Fintype n] [DecidableEq n] (M : ∀ i, Matrix n n (F i)) :
    send U F (fun i => (M i).det) =
      (Matrix.of fun a b => send U F (fun i => M i a b)).det := by
  let A : Matrix n n (∀ i, F i) := Matrix.of fun a b i => M i a b
  have h : (fun i => (M i).det) = A.det := by
    funext i
    exact ((Pi.evalRingHom F i).map_det A).symm
  rw [h]
  exact (send U F).map_det A

end
end Varying

end UnitUltraField

-- UltraValuation
section UnitUltraValuation
/-! Valuation rings and derivations on a product of varying fields. -/
open Filter
namespace Varying
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]
variable (O : ∀ i, ValuationSubring (F i))

def onLarge : Subring (∀ i, F i) where
  carrier := {x | ∀ᶠ i in (U : Filter I), x i ∈ O i}
  zero_mem' := .of_forall fun i => (O i).zero_mem
  one_mem' := .of_forall fun i => (O i).one_mem
  add_mem' {_ _} hx hy := (hx.and hy).mono fun i h => (O i).add_mem _ _ h.1 h.2
  neg_mem' {_} hx := hx.mono fun i h => (O i).neg_mem _ h
  mul_mem' {_ _} hx hy := (hx.and hy).mono fun i h => (O i).mul_mem _ _ h.1 h.2

theorem onLarge_mem {x : ∀ i, F i} :
    send U F x ∈ (onLarge U F O).map (send U F) ↔ ∀ᶠ i in (U : Filter I), x i ∈ O i := by
  change (∃ y ∈ onLarge U F O, send U F y = send U F x) ↔ _
  constructor
  · rintro ⟨y,hy,heq⟩
    change ∀ᶠ i in (U : Filter I), y i ∈ O i at hy
    exact (hy.and ((eq_iff U F).mp heq)).mono fun i hi => hi.2 ▸ hi.1
  · exact fun h => ⟨x,h,rfl⟩

def ringAt : ValuationSubring (ProdK U F) :=
  ⟨(onLarge U F O).map (send U F), by
    intro z
    obtain ⟨x,rfl⟩ := onto U F z
    change send U F x ∈ (onLarge U F O).map (send U F) ∨
      (send U F x)⁻¹ ∈ (onLarge U F O).map (send U F)
    rw [inv_send, onLarge_mem, onLarge_mem, ← Ultrafilter.eventually_or]
    exact .of_forall fun i => (O i).mem_or_inv_mem (x i)⟩

theorem ringAt_mem {x : ∀ i, F i} :
    send U F x ∈ ringAt U F O ↔ ∀ᶠ i in (U : Filter I), x i ∈ O i :=
  onLarge_mem U F O

/-- Apply arbitrary functions point by point. Equality on a large set suffices. -/
def pointwise (f : ∀ i, F i → F i) (z : ProdK U F) : ProdK U F :=
  send U F (fun i => f i ((onto U F z).choose i))

theorem pointwise_apply (f : ∀ i, F i → F i) (x : ∀ i, F i) :
    pointwise U F f (send U F x) = send U F (fun i => f i (x i)) :=
  (eq_iff U F).mpr (((eq_iff U F).mp (onto U F (send U F x)).choose_spec).mono
    fun i hi => congrArg (f i) hi)

variable (k : Type) [Field k] [∀ i, Algebra k (F i)]

def embedConstants : Constants U k →+* ProdK U F :=
  extend U (fun _ => k) F fun i => algebraMap k (F i)

theorem constants_integral (ho : ∀ᶠ i in (U : Filter I), ∀ x : k, algebraMap k (F i) x ∈ O i)
    (c : Constants U k) : embedConstants U F k c ∈ ringAt U F O := by
  obtain ⟨a,rfl⟩ := onto U (fun _ => k) c
  apply (ringAt_mem U F O (x := fun i => algebraMap k (F i) (a i))).mpr
  exact ho.mono fun i hi => hi (a i)

section derivations
local instance : Algebra (Constants U k) (ProdK U F) := (embedConstants U F k).toAlgebra

def diff (δ : ∀ i, Derivation k (F i) (F i)) :
    Derivation (Constants U k) (ProdK U F) (ProdK U F) := by
  refine Derivation.mk' { toFun := pointwise U F (fun i => δ i), map_add' := ?_, map_smul' := ?_ } ?_
  · intro x y
    obtain ⟨a,rfl⟩ := onto U F x
    obtain ⟨b,rfl⟩ := onto U F y
    simp only [← map_add,pointwise_apply]
    apply (eq_iff U F).mpr
    exact .of_forall fun i => map_add (δ i) _ _
  · intro c x
    obtain ⟨a,rfl⟩ := onto U F x
    obtain ⟨b,rfl⟩ := onto U (fun _ => k) c
    simp only [Algebra.smul_def, RingHom.id_apply]
    change pointwise U F _ (send U F (fun i => algebraMap k (F i) (b i)) * send U F a) =
      send U F (fun i => algebraMap k (F i) (b i)) * pointwise U F _ (send U F a)
    rw [← map_mul, pointwise_apply, pointwise_apply, ← map_mul]
    apply (eq_iff U F).mpr
    exact .of_forall fun i => by simpa only [Algebra.smul_def,Pi.mul_apply] using (δ i).map_smul (b i) (a i)
  · intro x y
    obtain ⟨a,rfl⟩ := onto U F x
    obtain ⟨b,rfl⟩ := onto U F y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ← map_mul, pointwise_apply, ← map_add]
    apply (eq_iff U F).mpr
    exact .of_forall fun i => (δ i).leibniz (a i) (b i)

theorem diff_apply (δ : ∀ i, Derivation k (F i) (F i)) (x : ∀ i, F i) :
    diff U F k δ (send U F x) = send U F (fun i => δ i (x i)) :=
  pointwise_apply U F (fun i => δ i) x

end derivations
#print axioms ringAt_mem
#print axioms diff_apply
end
end Varying

end UnitUltraValuation

-- Jacobian
section UnitJacobian
/-! Determinants of vertical derivatives over a valuation ring. -/
namespace Varying
noncomputable section
variable {E : Type} [Field E] {j : ℕ}

def jacobian (δ : Fin j → E → E) (x : Fin j → E) : E :=
  (Matrix.of fun i k => δ i (x k)).det

/-- One determinant, as required by the announced formulation. -/
def IntegralJac (O : ValuationSubring E) (δ : Fin j → E → E) (w : E) : Prop :=
  ∃ a : E, a ∈ O ∧ ∃ u : Fin j → E, (∀ i, u i ∈ O) ∧ w = a * jacobian δ u

variable {O : ValuationSubring E} {δ : Fin j → E → E}

theorem IntegralJac.zero : IntegralJac O δ 0 :=
  ⟨0,O.zero_mem,fun _ => 0,fun _ => O.zero_mem,(zero_mul _).symm⟩

theorem IntegralJac.base {x : Fin j → E} (h : ∀ i, x i ∈ O) :
    IntegralJac O δ (jacobian δ x) :=
  ⟨1,O.one_mem,x,h,(one_mul _).symm⟩

theorem IntegralJac.mul {c w : E} (hc : c ∈ O) (hw : IntegralJac O δ w) :
    IntegralJac O δ (c * w) := by
  obtain ⟨a,ha,u,hu,rfl⟩ := hw
  exact ⟨c*a,mul_mem hc ha,u,hu,(mul_assoc _ _ _).symm⟩

theorem IntegralJac.add {w v : E} (hw : IntegralJac O δ w) (hv : IntegralJac O δ v) :
    IntegralJac O δ (w + v) := by
  obtain ⟨a,ha,u,hu,rfl⟩ := hw
  obtain ⟨b,hb,s,hs,rfl⟩ := hv
  by_cases h : jacobian δ u = 0
  · rw [h,mul_zero,zero_add]
    exact ⟨b,hb,s,hs,rfl⟩
  by_cases k : jacobian δ s = 0
  · rw [k,mul_zero,add_zero]
    exact ⟨a,ha,u,hu,rfl⟩
  rcases O.mem_or_inv_mem (jacobian δ u / jacobian δ s) with r|r
  · refine ⟨_,add_mem (mul_mem ha r) hb,s,hs,?_⟩
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ k]
  · rw [inv_div] at r
    refine ⟨_,add_mem ha (mul_mem hb r),u,hu,?_⟩
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ h]

theorem IntegralJac.sum {ι : Type*} {s : Finset ι} {w : ι → E}
    (h : ∀ i ∈ s, IntegralJac O δ (w i)) :
    IntegralJac O δ (∑ i ∈ s, w i) :=
  Finset.sum_induction w (IntegralJac O δ) (fun _ _ => IntegralJac.add) IntegralJac.zero h

/-- The extra rows need only take integral values on this one finite list of inputs. -/
theorem remove_horizontal (k : ℕ) (A : Fin (j+k) → Fin (j+k) → E) (u : Fin (j+k) → E)
    (hu : ∀ a, u a ∈ O)
    (hv : ∀ i b, A (Fin.castAdd k i) b = δ i (u b))
    (hh : ∀ i b, A (Fin.natAdd j i) b ∈ O) :
    IntegralJac O δ (Matrix.of A).det := by
  induction k with
  | zero =>
    have h : A = fun i b => δ i (u b) := funext fun i => funext fun b => hv i b
    rw [h]
    exact IntegralJac.base hu
  | succ k ih =>
    rw [Matrix.det_succ_row _ (Fin.last (j+k))]
    apply IntegralJac.sum
    intro b _
    apply IntegralJac.mul
    · apply mul_mem (pow_mem (neg_mem O.one_mem) _)
      simpa only [Matrix.of_apply, Fin.natAdd_last] using hh (Fin.last k) b
    · rw [Fin.succAbove_last]
      refine ih (fun i a => A i.castSucc (b.succAbove a)) (fun a => u (b.succAbove a))
        (fun _ => hu _) ?_ ?_
      · intro i a
        rw [Fin.castSucc_castAdd,hv]
      · intro i a
        rw [Fin.castSucc_natAdd]
        exact hh _ _

#print axioms remove_horizontal
end
end Varying

end UnitJacobian

-- AnnouncedUniform
section UnitAnnouncedUniform
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace WaringInput

noncomputable section

namespace DynamicalSetting

open MvPolynomial Filter Topology

section basics

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end basics

end DynamicalSetting

end

noncomputable section

namespace BirationalTypes

open MvPolynomial DynamicalSetting

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end forms

end BirationalTypes

end

noncomputable section

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes

section

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}

end

end UniformBounds.GeneralPosition

end

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop := Uniformly fun B K X => (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

def Lang : Prop := Uniformly fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop := Uniformly fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) → (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count



end WaringInput

end UnitAnnouncedUniform

-- Transfer
section UnitTransfer
/-!
Descent of the regularity test. The witnesses at a valuation of the ultraproduct
may depend on that valuation. They need no a priori degree or height bound.
-/
open Filter WaringInput.BirationalTypes
namespace Varying
noncomputable section
variable {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]
variable {j : ℕ} (O : ∀ i, ValuationSubring (F i))
variable {k : Type} [Field k] [∀ i, Algebra k (F i)]
variable (δ : ∀ i, Fin j → Derivation k (F i) (F i)) (w : ∀ i, F i)

def vertical : Fin j → ProdK U F → ProdK U F :=
  fun a => pointwise U F fun i => δ i a

theorem transfer_jac (h : IntegralJac (ringAt U F O) (vertical U F δ) (send U F w)) :
    ∀ᶠ i in (U : Filter I), IntegralJac (O i) (fun a => δ i a) (w i) := by
  obtain ⟨a,ha,u,hu,heq⟩ := h
  obtain ⟨c,rfl⟩ := onto U F a
  choose v hv using fun b => onto U F (u b)
  have huv : ∀ᶠ i in (U : Filter I), ∀ b, v b i ∈ O i :=
    eventually_all.mpr fun b => (ringAt_mem U F O).mp (by rw [hv]; exact hu b)
  have hdet : jacobian (vertical U F δ) u =
      send U F (fun i => jacobian (fun a => δ i a) (fun b => v b i)) := by
    unfold jacobian
    rw [send_det U F (fun i => Matrix.of fun a b => δ i a (v b i))]
    congr 2
    funext a b
    rw [← hv b]
    exact pointwise_apply U F (fun i => δ i a) _
  rw [hdet,← map_mul,eq_iff] at heq
  exact (((ringAt_mem U F O).mp ha).and (huv.and heq)).mono fun i hi =>
    ⟨c i,hi.1,fun b => v b i,hi.2.1,hi.2.2⟩

def Good (O : ∀ i, ValuationSubring (F i)) : Prop :=
  ∀ i, ∀ c : k, algebraMap k (F i) c ∈ O i

def Descends : Prop :=
  ∀ O : ∀ i, ValuationSubring (F i), Good (k := k) F O →
    IntegralJac (ringAt U F O) (vertical U F δ) (send U F w)

theorem transfer_regular (h : Descends U F δ w) :
    ∀ᶠ i in (U : Filter I), Regular (δ i) 1 (w i) := by
  classical
  by_contra bad
  have pick (i : I) : ∃ V : ValuationSubring (F i), (∀ c : k, algebraMap k (F i) c ∈ V) ∧
      (¬ Regular (δ i) 1 (w i) → ¬ IntegralJac V (fun a => δ i a) (w i)) := by
    by_cases e : Regular (δ i) 1 (w i)
    · exact ⟨⊤, fun _ => ValuationSubring.mem_top _, fun hn => (hn e).elim⟩
    have hh := e
    unfold Regular at hh
    push Not at hh
    obtain ⟨V,_,hc,hv⟩ := hh
    refine ⟨V,hc,fun _ ⟨a,ha,u,hu,heq⟩ => hv ⟨a,ha⟩ (fun b => ⟨u b,hu b⟩) ?_⟩
    rw [pow_one]
    exact heq
  choose V hc hv using pick
  obtain ⟨i,hi,he⟩ := ((Ultrafilter.eventually_not.mpr bad).and
    (transfer_jac U F V δ w (h V hc))).exists
  exact hv i hi he

#print axioms transfer_regular
end
end Varying

end UnitTransfer

-- UniformCover
section UnitUniformCover
/-!
The cover in the middle conjunct of the December announcement is sufficient for the
arithmetic argument if the positive-dimensional pieces cannot sweep the affine graph.
The ground field in the application of the announced statement is the algebraic
closure of the rationals, and the point field is obtained using the empty set.
-/

open MvPolynomial Finset
open WaringInput.DynamicalSetting
open WaringInput.UniformBounds.GeneralPosition
open WaringInput.UniformPoints.PointBounds
open WaringInput.BirationalTypes
namespace CubicUniform
noncomputable section

abbrev K := AlgebraicClosure ℚ
abbrev Matrix3 (D : ℕ) := Fin 3 → Fin D → ℤ
abbrev Root (D : ℕ) := Fin D → ℚ

def includeQ {D : ℕ} (x : Root D) : Fin D → K := fun i => (x i : K)

theorem includeQ_injective {D : ℕ} : Function.Injective (@includeQ D) := by
  intro x y h
  funext i
  exact Rat.cast_injective (congrFun h i : (x i : K) = y i)

def form (x : Root 3) : ℚ := ∑ i, x i ^ 3

variable {D : ℕ}

def rowPoly (B : Matrix3 D) (d : ℕ) (c : Root 3) (i : Fin 3) :
    MvPolynomial (Fin D) K :=
  C (c i : K) + ∑ j, C (B i j : K) * X j ^ d

def fibreEq (B : Matrix3 D) (d : ℕ) (c : Root 3) (n : ℚ) :
    MvPolynomial (Fin D) K :=
  (∑ i, rowPoly B d c i ^ 3) + C (-(n : K))

def fibre (B : Matrix3 D) (d : ℕ) (c : Root 3) (n : ℚ) : Set (Fin D → K) :=
  {x | eval x (fibreEq B d c n) = 0}

theorem degreeRow (B : Matrix3 D) (d : ℕ) (c : Root 3) (i : Fin 3) :
    (rowPoly B d c i).totalDegree ≤ d := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add, totalDegree_X_pow, le_refl]

theorem degreeFibre (B : Matrix3 D) (d : ℕ) (c : Root 3) (n : ℚ) :
    (fibreEq B d c n).totalDegree ≤ 3*d := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact totalDegree_finsetSum_le fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (degreeRow B d c i))
  · simp

theorem fibre_cut (B : Matrix3 D) (d : ℕ) (c : Root 3) (n : ℚ) :
    CutOutInWeight (3*d) (fibre B d c n) := by
  refine ⟨{fibreEq B d c n}, ?_, ?_⟩
  · simpa only [Set.mem_singleton_iff, forall_eq] using degreeFibre B d c n
  · ext x
    simp [fibre]

theorem rational_fibre (B : Matrix3 D) (d : ℕ) (c : Root 3) (n : ℚ) (u : Root D) :
    includeQ u ∈ fibre B d c n ↔ form (c + BLWaring.liftQ B d u) = n := by
  change eval _ _ = 0 ↔ _
  rw [← Rat.cast_inj (α := K)]
  simp [form, BLWaring.liftQ, fibreEq, rowPoly, includeQ, map_sum, add_neg_eq_zero]

def exceptional (b : ℕ) (X Z : Set (Fin D → K)) : Prop :=
  Irred X Z ∧ CutOutInWeight b Z ∧ ∀ e, ¬ Dominates e Z

/-- Apply only Lang, using a rank-one bottom intermediate field. -/
theorem rational_cover (h : Lang) {σ : ℕ} (hD : D ≤ σ) (hs : 1 ≤ σ)
    {X : Set (Fin D → K)} (hX : CutOutInWeight σ X) :
    ∃ 𝒵 : Set (Set (Fin D → K)), 𝒵.encard ≤ ack 23 (σ+1) ∧
      (∀ u : Root D, includeQ u ∈ X → ∃ Z ∈ 𝒵, includeQ u ∈ Z) ∧
      ∀ Z ∈ 𝒵, exceptional (ack 23 (σ+1)) X Z := by
  let F := IntermediateField.adjoin ℚ (∅ : Set K)
  let L := (⊥ : IntermediateField F K)
  have ht : AlgebraicIndepOn ℚ id (∅ : Set K) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ K).injective
  have hr : Module.rank F L ≤ σ := by
    rw [show L = ⊥ from rfl, IntermediateField.rank_bot]
    exact_mod_cast hs
  obtain ⟨𝒵,hb,hcov,hz⟩ := h K σ D hD ∅ ht L hr X hX
  refine ⟨𝒵,hb,?_,hz⟩
  intro u hu
  apply hcov
  refine ⟨hu,fun i => ?_⟩
  change (u i : K) ∈ (⊥ : IntermediateField F K)
  exact IntermediateField.mem_bot.mpr ⟨(u i : F), map_ratCast _ _⟩

/-- At most one retained point in each member of a bounded cover. Overlaps are allowed. -/
theorem separated_cover {α β : Type} (S : Finset α) (𝒵 : Set (Set β)) (f : α → β)
    (b : ℕ) (hcard : 𝒵.encard ≤ b) (hcov : ∀ x ∈ S, ∃ Z ∈ 𝒵, f x ∈ Z)
    (hsep : ∀ Z ∈ 𝒵, ∀ x ∈ S, ∀ y ∈ S, f x ∈ Z → f y ∈ Z → x = y) :
    S.card ≤ b := by
  classical
  choose Z hm he using fun x : S => hcov x x.property
  let z : S → 𝒵 := fun x => ⟨Z x,hm x⟩
  have hinj : Function.Injective z := by
    intro x y hxy
    have hh : Z x = Z y := congrArg Subtype.val hxy
    exact Subtype.ext (hsep (Z x) (hm x) x x.property y y.property (he x) (hh.symm ▸ he y))
  have fin := Set.finite_of_encard_le_coe hcard
  let := fin.fintype
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hcard
  have h1 := Fintype.card_le_of_injective z hinj
  simpa using h1.trans (show Fintype.card 𝒵 ≤ b from by exact_mod_cast hcard)

/-- Only a geometric assertion about pieces of a fixed bounded complexity remains. -/
def Exclusion (B : Matrix3 D) (d b : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin D ⊕ Fin 3) ℚ, g ≠ 0 ∧
    ∀ c n Z, exceptional b (fibre B d c n) Z →
      ∀ u v : Root D, includeQ u ∈ Z → includeQ v ∈ Z →
        eval (Sum.elim u c) g ≠ 0 → eval (Sum.elim v c) g ≠ 0 → u = v

theorem uniform_bound (h : Lang) (B : Matrix3 D) (d : ℕ) (hd : 2 ≤ d) (hD : D+2 = d*3)
    (he : Exclusion B d (ack 23 (3*d+1))) : BLWaring.UniformBound form B d := by
  obtain ⟨g,hg,hsep⟩ := he
  refine ⟨g,hg,ack 23 (3*d+1),fun c n S hS => ?_⟩
  obtain ⟨𝒵,hcard,hcov,hz⟩ :=
    rational_cover h (by omega : D ≤ 3*d) (by omega) (fibre_cut B d c n)
  apply separated_cover S 𝒵 includeQ _ hcard
  · exact fun u hu => hcov u ((rational_fibre B d c n u).mpr (hS u hu).1)
  · intro Z hZ u hu v hv huZ hvZ
    exact hsep c n Z (hz Z hZ) u v huZ hvZ (hS u hu).2 (hS v hv).2

#print axioms rational_cover
#print axioms uniform_bound

end
end CubicUniform

end UnitUniformCover

-- InfiniteSample
section UnitInfiniteSample
namespace InfiniteSample
open MvPolynomial

theorem regular_iff {R : Type*} [CommRing R] (a : R) :
    a ∈ nonZeroDivisors R ↔ IsSMulRegular R a := by
  rw [mem_nonZeroDivisors_iff, isSMulRegular_iff_right_eq_zero_of_smul]
  exact ⟨And.left, fun h => ⟨h, fun x hx => h x (by rwa [smul_eq_mul, mul_comm])⟩⟩

variable {σ K : Type*} [Field K]

noncomputable def equations (S : Set (σ → K)) : Ideal (MvPolynomial σ K) :=
  ⨅ x ∈ S, RingHom.ker (eval x)

theorem mem_eqs {S : Set (σ → K)} {p : MvPolynomial σ K} :
    p ∈ equations S ↔ ∀ x ∈ S, eval x p = 0 := by
  simp [equations, Submodule.mem_iInf, RingHom.mem_ker]

theorem thin [Finite σ] (S : Set (σ → K)) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ p : MvPolynomial σ K,
      p ∉ equations T → {x ∈ T | eval x p = 0}.Finite := by
  classical
  let R := MvPolynomial σ K
  let A : Set (Ideal R) := {I | ∃ T ⊆ S, T.Infinite ∧ equations T = I}
  obtain ⟨I, ⟨T,hT,hi,rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) A ⟨_,S,Set.Subset.rfl,hS,rfl⟩
  refine ⟨T,hT,hi,?_⟩
  intro p hp
  by_contra hinf
  let U := {x ∈ T | eval x p = 0}
  apply hm (equations U) ⟨U,fun x hx => hT hx.1,hinf,rfl⟩
  exact lt_of_le_not_ge (fun _ h => mem_eqs.mpr fun x hx => mem_eqs.mp h x hx.1)
    (fun h => hp (h (mem_eqs.mpr fun x hx => hx.2)))

theorem samplePrime {T : Set (σ → K)} (hi : T.Infinite)
    (ht : ∀ p : MvPolynomial σ K, p ∉ equations T → {x ∈ T | eval x p = 0}.Finite) :
    (equations T).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := hi.nonempty
    have he := mem_eqs.mp (show (1 : MvPolynomial σ K) ∈ equations T by simp [h]) x hx
    simp at he
  · intro p q hpq
    by_contra! h
    apply hi
    apply ((ht p h.1).union (ht q h.2)).subset
    intro x hx
    have he := mem_eqs.mp hpq x hx
    rw [map_mul, mul_eq_zero] at he
    exact he.imp (fun e => ⟨hx,e⟩) (fun e => ⟨hx,e⟩)

theorem select [Finite σ] (S : Set (σ → K)) (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ (equations T).IsPrime ∧
    ∃ G : Finset (MvPolynomial σ K), Ideal.span (G : Set (MvPolynomial σ K)) = equations T ∧
    ∀ p : MvPolynomial σ K, p ∉ equations T → {x ∈ T | eval x p = 0}.Finite := by
  obtain ⟨T,hT,hi,ht⟩ := thin S hS
  obtain ⟨G,hG⟩ := (equations T).fg_of_isNoetherianRing
  exact ⟨T,hT,hi,samplePrime hi ht,G,hG,ht⟩

#print axioms regular_iff
#print axioms mem_eqs
#print axioms thin
#print axioms samplePrime
#print axioms select
end InfiniteSample

end UnitInfiniteSample

-- GenericPiece
section UnitGenericPiece
/-! Generic points and the coordinate-map witness in the announced definition. -/
open MvPolynomial
open WaringInput.DynamicalSetting
open WaringInput.UniformBounds.GeneralPosition
open WaringInput.BirationalTypes

namespace CubicUniform
noncomputable section
variable {N : ℕ} {k : Type} [Field k] {U Z : Set (Fin N → k)}

def Generic {E : Type} [Field E] [Algebra k E] (Z : Set (Fin N → k))
    (x : Fin N → E) : Prop :=
  ∀ p : MvPolynomial (Fin N) k, aeval x p = 0 ↔ ∀ y ∈ Z, eval y p = 0

theorem equations_prime (h : Irred U Z) : (InfiniteSample.equations Z).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_,fun {p q} hpq => ?_⟩
  · intro htop
    obtain ⟨x,hx⟩ := h.2.1
    have hone : (1 : MvPolynomial (Fin N) k) ∈ InfiniteSample.equations Z := by simp [htop]
    have := InfiniteSample.mem_eqs.mp hone x hx
    simp at this
  · exact (h.2.2 p q (InfiniteSample.mem_eqs.mp hpq)).imp
      InfiniteSample.mem_eqs.mpr InfiniteSample.mem_eqs.mpr

theorem generic_exists (h : Irred U Z) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (x : Fin N → E), Generic Z x := by
  let I := InfiniteSample.equations Z
  let : I.IsPrime := equations_prime h
  let R := MvPolynomial (Fin N) k ⧸ I
  let E := FractionRing R
  let φ := (IsScalarTower.toAlgHom k R E).comp (Ideal.Quotient.mkₐ k I)
  let x : Fin N → E := fun i => φ (X i)
  refine ⟨E,inferInstance,inferInstance,x,fun p => ?_⟩
  have hx : aeval x = φ := MvPolynomial.algHom_ext fun i => aeval_X x i
  rw [hx,← InfiniteSample.mem_eqs]
  change algebraMap R E (Ideal.Quotient.mk I p) = 0 ↔ p ∈ I
  rw [map_eq_zero_iff _ (IsFractionRing.injective R E), Ideal.Quotient.eq_zero_iff_mem]

variable {E : Type} [Field E] [Algebra k E] {x : Fin N → E}

theorem Generic.nonconstant (hx : Generic Z x) (hz : Z.Nontrivial) :
    IntermediateField.adjoin k (Set.range x) ≠ ⊥ := by
  intro hb
  have h (i : Fin N) : x i ∈ (⊥ : IntermediateField k E) := by
    rw [← hb]
    exact IntermediateField.subset_adjoin k _ ⟨i,rfl⟩
  obtain ⟨a,ha,b,hb',hne⟩ := hz
  apply hne
  funext i
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp (h i)
  have hz' := (hx (X i - C c)).mp (by simp [hc])
  have ha' : a i = c := by simpa [sub_eq_zero] using hz' a ha
  have hb'' : b i = c := by simpa [sub_eq_zero] using hz' b hb'
  exact ha'.trans hb''.symm

theorem Generic.dominates (hx : Generic Z x) (hz : Z.Nontrivial)
    (hgt : GeneralType k (IntermediateField.adjoin k (Set.range x))) : Dominates N Z := by
  refine ⟨E,inferInstance,inferInstance,x,fun i => X i,1,
    IntermediateField.adjoin k (Set.range x),hx,?_,?_,?_,hx.nonconstant hz,hgt⟩
  · intro i
    rw [totalDegree_X]
    exact Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  · simp
  · simp

theorem Generic.in_fibre {B : Matrix3 N} {d : ℕ} {c : Root 3} {n : ℚ}
    {W : Set (Fin N → K)} {L : Type} [Field L] [Algebra K L] {y : Fin N → L}
    (hy : Generic W y) (h : Irred (fibre B d c n) W) :
    aeval y (fibreEq B d c n) = 0 := by
  apply (hy _).mpr
  obtain ⟨T,hT⟩ := h.1
  intro z hz
  rw [hT] at hz
  exact hz.1

#print axioms generic_exists
#print axioms Generic.dominates
end
end CubicUniform

end UnitGenericPiece

-- CubeTest
section UnitCubeTest
open Finset MvPolynomial
namespace CubeTest

variable {I : Type} {D d : ℕ}

def L (B : I → Fin D → ℤ) (d : ℕ) (u : Fin D → ℚ) (i : I) : ℚ :=
  ∑ j, (B i j : ℚ) * u j ^ d

def Bound (f : (I → ℚ) → ℚ) (B : I → Fin D → ℤ) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin D ⊕ I) ℚ, p ≠ 0 ∧ ∃ M : ℕ,
    ∀ (c : I → ℚ) (m : ℚ) (A : Finset (Fin D → ℚ)),
      (∀ u ∈ A, f (c + L B d u) = m ∧ eval (Sum.elim u c) p ≠ 0) → #A ≤ M

noncomputable def twist (s : I → ℤ) (p : MvPolynomial (Fin D ⊕ I) ℚ) :=
  bind₁ (Sum.elim (fun j => X (Sum.inl j))
    (fun i => C (s i : ℚ) * X (Sum.inr i))) p

theorem twist_eval (s : I → ℤ) (p : MvPolynomial (Fin D ⊕ I) ℚ)
    (u : Fin D → ℚ) (c : I → ℚ) :
    eval (Sum.elim u c) (twist s p) =
      eval (Sum.elim u fun i => (s i : ℚ) * c i) p := by
  let V : Fin D ⊕ I → MvPolynomial (Fin D ⊕ I) ℚ :=
    Sum.elim (fun j => X (Sum.inl j)) (fun i => C (s i : ℚ) * X (Sum.inr i))
  change aeval (Sum.elim u c) (bind₁ V p) = aeval _ p
  rw [aeval_bind₁]
  have h : (fun j => aeval (Sum.elim u c) (V j)) =
      Sum.elim u (fun i => (s i : ℚ) * c i) := by
    funext j
    cases j <;> simp [V]
  rw [h]

theorem twist_ne_zero (s : I → ℤ) (hs : ∀ i, (s i : ℚ)^2 = 1)
    (p : MvPolynomial (Fin D ⊕ I) ℚ) (hp : p ≠ 0) : twist s p ≠ 0 := by
  intro hz
  apply hp
  apply MvPolynomial.funext
  intro x
  have h := twist_eval s p (x ∘ Sum.inl) (fun i => (s i : ℚ) * x (Sum.inr i))
  have key : (fun i => (s i : ℚ) * ((s i : ℚ) * x (Sum.inr i))) = x ∘ Sum.inr := by
    funext i
    rw [← mul_assoc, ← pow_two, hs, one_mul]
    rfl
  rw [hz, map_zero, key, Sum.elim_comp_inl_inr] at h
  rw [map_zero]
  exact h.symm

theorem signed_cubes [Fintype I] (B : I → Fin D → ℤ) (s : I → ℤ)
    (hs : ∀ i, (s i : ℚ)^2 = 1)
    (h : Bound (fun x => ∑ i, x i ^ 3) B d) :
    Bound (fun x => ∑ i, (s i : ℚ) * x i ^ 3) (fun i j => s i * B i j) d := by
  obtain ⟨p,hp,M,hM⟩ := h
  refine ⟨twist s p,twist_ne_zero s hs p hp,M,?_⟩
  intro c m A hA
  apply hM (fun i => (s i : ℚ) * c i) m A
  intro u hu
  obtain ⟨hv,hp'⟩ := hA u hu
  rw [twist_eval] at hp'
  refine ⟨?_,hp'⟩
  change (∑ i, ((s i : ℚ) * c i + L B d u i)^3) = m
  refine Eq.trans ?_ hv
  apply Finset.sum_congr rfl
  intro i _
  have hl : L (fun i j => s i * B i j) d u i = (s i : ℚ) * L B d u i := by
    simp [L, Finset.mul_sum, mul_assoc]
  change _ = (s i : ℚ) * (c i + L (fun i j => s i * B i j) d u i)^3
  rw [hl]
  have he : (s i : ℚ) * c i + L B d u i = (s i : ℚ) * (c i + (s i : ℚ) * L B d u i) := by
    rw [mul_add, ← mul_assoc, ← pow_two, hs, one_mul]
  rw [he, mul_pow, show (s i : ℚ)^3 = s i by rw [pow_succ, hs, one_mul]]

theorem epsilon_from_cofinal (f : ℝ → ℝ)
    (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧
      ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → f P ≤ A * P ^ (3 + 2 / (d : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → f P ≤ A * P ^ (3 + ε) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  obtain ⟨d,hNd,hd,A,hA⟩ := h N
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ht : 2/ε < (d:ℝ) := hN.trans_le (by exact_mod_cast hNd)
  have he : 2 / (d : ℝ) ≤ ε := by
    apply (div_le_iff₀ hd0).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp ht).le
  refine ⟨A, fun P hP => (hA P hP).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP (by linarith)) (by positivity)

#print axioms signed_cubes
#print axioms epsilon_from_cofinal

abbrev Side := Fin 3 ⊕ Fin 3

def signs : Side → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)

def AllBlocks (d D : ℕ) : Prop :=
  ∀ J : Finset Side, #J = 3 → ∃ B : J → Fin D → ℤ,
    Bound (fun x => ∑ i : J, signs i * x i ^ 3) B d

def Relabel : Prop :=
  ∀ {I K : Type} {D d : ℕ} (e : I ≃ K) {f : (I → ℚ) → ℚ}
    {B : I → Fin D → ℤ}, Bound f B d →
    Bound (fun x : K → ℚ => f (x ∘ e)) (fun j => B (e.symm j)) d

theorem to_blocks (relabel : Relabel) (B : Fin 3 → Fin D → ℤ)
    (h : Bound (fun x => ∑ i, x i ^ 3) B d) : AllBlocks d D := by
  intro J hJ
  let e : Fin 3 ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ)).symm
  let s : Fin 3 → ℤ := fun i => Sum.elim (fun _ => 1) (fun _ => -1) (e i).val
  have hs (i : Fin 3) : (s i : ℚ)^2 = 1 := by
    unfold s
    cases (e i).val <;> norm_num
  have he (i : Fin 3) : (s i : ℚ) = signs (e i).val := by
    unfold s signs
    cases (e i).val <;> norm_num
  have h' := relabel e (signed_cubes B s hs h)
  have hf : (fun x : J → ℚ => ∑ i : Fin 3, (s i : ℚ) * (x ∘ e) i ^ 3) =
      (fun x : J → ℚ => ∑ j : J, signs j * x j ^ 3) := by
    funext x
    simp only [he, Function.comp_apply]
    exact e.sum_comp (fun j : J => signs j * x j ^ 3)
  rw [hf] at h'
  exact ⟨_,h'⟩

theorem conclude (relabel : Relabel) (f : ℝ → ℝ)
    (count : ∀ d D : ℕ, d ≠ 0 → D+2 = d*3 → AllBlocks d D →
      ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → f P ≤ A * P ^ (3 + 2 / (d : ℝ)))
    (lift : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧
      ∃ B : Fin 3 → Fin (d*3-2) → ℤ, Bound (fun x => ∑ i, x i ^ 3) B d) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → f P ≤ A * P ^ (3 + ε) := by
  apply epsilon_from_cofinal
  intro N
  obtain ⟨d,hN,hd,B,hB⟩ := lift N
  exact ⟨d,hN,hd,count d (d*3-2) (by omega) (by omega) (to_blocks relabel B hB)⟩

#print axioms to_blocks
#print axioms conclude
end CubeTest

end UnitCubeTest

-- ProjectAdapter
section UnitProjectAdapter
open Finset MeasureTheory
open scoped Interval

namespace BLWaring

theorem cubic_sixth_of_positive_lifts
    (lift : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧
      ∃ B : Fin 3 → Fin (d*3-2) → ℤ,
        UniformBound (fun x => ∑ i, x i ^ 3) B d) :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P →
      (∫ t : ℝ in 0..1, ‖weylSum 3 ⌊P⌋₊ t‖ ^ 6) ≤ A * P ^ (3 + ε) := by
  have reindex : CubeTest.Relabel := by
    intro I K D d e f B h
    exact UniformBound.reindex (R := ℚ) (F := f) (B := B) (d := d) e h
  refine CubeTest.conclude reindex
    (fun P => ∫ t : ℝ in 0..1, ‖weylSum 3 ⌊P⌋₊ t‖ ^ 6) ?_ lift
  intro d D hd hD blocks
  have hu : BlockUniformity 3 d D (sgn 3) := blocks
  have h := analytic_moment_from_uniform 3 d D hd hD hu
  norm_num only [Nat.cast_ofNat, show 2 * (3 : ℕ) = 6 by decide] at h
  exact h

#print axioms cubic_sixth_of_positive_lifts
end BLWaring

end UnitProjectAdapter

-- Escape
section UnitEscape
/-!
Passing from the announced cover to one geometric problem about fields.
The family below contains no assumptions about rational points or their cardinalities.
-/
open MvPolynomial Filter
open WaringInput.DynamicalSetting WaringInput.BirationalTypes
open WaringInput.UniformBounds.GeneralPosition
open WaringInput.UniformPoints.PointBounds
namespace CubicUniform
noncomputable section
variable {D : ℕ}

abbrev GraphPoly (D : ℕ) := MvPolynomial (Fin D ⊕ Fin 3) ℚ
abbrev Tests (D : ℕ) := Finset {p : GraphPoly D // p ≠ 0}

def specialize (c : Root 3) (p : GraphPoly D) : MvPolynomial (Fin D) K :=
  MvPolynomial.map (algebraMap ℚ K) (bind₁ (Sum.elim X (fun i => C (c i))) p)

theorem rational_specialize (u : Root D) (c : Root 3) (p : GraphPoly D) :
    eval (includeQ u) (specialize c p) = algebraMap ℚ K (eval (Sum.elim u c) p) := by
  rw [specialize,← show (⇑(algebraMap ℚ K) ∘ u) = includeQ u from rfl,← map_eval]
  congr 1
  change (aeval u) ((bind₁ _) p) = (aeval (Sum.elim u c)) p
  rw [aeval_bind₁]
  congr 2
  funext j
  cases j <;> simp

structure Piece (B : Matrix3 D) (d b : ℕ) where
  c : Root 3
  n : ℚ
  Z : Set (Fin D → K)
  hir : Irred (fibre B d c n) Z
  hcut : CutOutInWeight b Z
  hnt : Z.Nontrivial
  E : Type
  [field : Field E]
  [alg : Algebra K E]
  x : Fin D → E
  hx : Generic Z x

attribute [instance] Piece.field Piece.alg

variable {B : Matrix3 D} {d b : ℕ}

def Piece.big (r : Piece B d b) : Prop :=
  GeneralType K (IntermediateField.adjoin K (Set.range r.x))

def Piece.avoids (r : Piece B d b) (p : GraphPoly D) : Prop :=
  aeval r.x (specialize r.c p) ≠ 0

theorem Piece.equation (r : Piece B d b) :
    aeval r.x (fibreEq B d r.c r.n) = 0 := r.hx.in_fibre r.hir

theorem Piece.big_dominates (r : Piece B d b) (h : r.big) : Dominates D r.Z :=
  r.hx.dominates r.hnt h

/-- The purely geometric residual theorem. No point-count hypotheses appear. -/
def Sweeping (B : Matrix3 D) (d b : ℕ) : Prop :=
  ∀ r : Tests D → Piece B d b,
    (∀ p : GraphPoly D, p ≠ 0 → ∀ᶠ i in atTop, (r i).avoids p) → ∃ i, (r i).big

theorem escape_piece (he : ¬ Exclusion B d b) (i : Tests D) :
    ∃ r : Piece B d b, (∀ p ∈ i, r.avoids p.val) ∧ ¬ r.big := by
  classical
  unfold Exclusion at he
  push Not at he
  let g : GraphPoly D := ∏ p ∈ i, p.val
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.property
  obtain ⟨c,n,Z,hex,u,v,hu,hv,hgu,_,hne⟩ := he g hg
  obtain ⟨E,f,a,x,hx⟩ := generic_exists hex.1
  have hnt : Z.Nontrivial := ⟨_,hu,_,hv,fun h => hne (includeQ_injective h)⟩
  let r : Piece B d b := @Piece.mk D B d b c n Z hex.1 hex.2.1 hnt E f a x hx
  refine ⟨r,?_,fun hh => hex.2.2 D (r.big_dominates hh)⟩
  intro p hp hzero
  have hval := (hx (specialize c p.val)).mp hzero _ hu
  rw [rational_specialize,map_eq_zero_iff _ (algebraMap ℚ K).injective] at hval
  have hprod : ∏ p ∈ i, eval (Sum.elim u c) p.val ≠ 0 := by
    simpa only [g,map_prod] using hgu
  exact Finset.prod_ne_zero_iff.mp hprod p hp hval

theorem Sweeping.exclusion (h : Sweeping B d b) : Exclusion B d b := by
  classical
  by_contra he
  choose r hr hn using fun i => escape_piece he i
  apply (show ¬ ∃ i, (r i).big from fun ⟨i,hi⟩ => hn i hi) (h r ?_)
  intro p hp
  let a : {p : GraphPoly D // p ≠ 0} := ⟨p,hp⟩
  exact (eventually_ge_atTop ({a} : Tests D)).mono fun i hi =>
    hr i a (Finset.singleton_subset_iff.mp hi)

open MeasureTheory
open scoped Interval

def CubicMoment : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P →
    (∫ t : ℝ in 0..1, ‖BLWaring.weylSum 3 ⌊P⌋₊ t‖ ^ 6) ≤ A * P ^ (3 + ε)

theorem sixth_of_sweeping (h : Lang)
    (sweep : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧
       ∃ B : Matrix3 (d*3-2), Sweeping B d (ack 23 (3*d+1))) : CubicMoment := by
  apply BLWaring.cubic_sixth_of_positive_lifts
  intro N
  obtain ⟨d,hN,hd,B,hs⟩ := sweep N
  exact ⟨d,hN,hd,B,uniform_bound h B d hd (by omega) hs.exclusion⟩

#print axioms escape_piece
#print axioms Sweeping.exclusion
#print axioms sixth_of_sweeping
end
end CubicUniform

end UnitEscape

-- Frames
section UnitFrames
/-! A sufficient collection of differential data for the cubic sixth moment. -/
open Filter WaringInput.BirationalTypes WaringInput.UniformPoints.PointBounds
open Varying MvPolynomial
namespace CubicUniform
noncomputable section

variable {D d b : ℕ} {B : Matrix3 D}

namespace Piece

variable (r : Piece B d b)

abbrev coordField := IntermediateField.adjoin K (Set.range r.x)

def coord (a : Fin D) : r.coordField := ⟨r.x a,IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩⟩

theorem generating : IntermediateField.adjoin K (Set.range r.coord) = ⊤ := by
  apply IntermediateField.lift_injective r.coordField
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  rfl

theorem fg : (⊤ : IntermediateField K r.coordField).FG := by
  rw [← r.generating]
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

theorem coord_generic : Generic r.Z r.coord := by
  intro p
  rw [← r.hx, ← map_eq_zero_iff r.coordField.val r.coordField.val.injective,comp_aeval_apply]
  rfl

theorem coord_avoids (p : GraphPoly D) (h : r.avoids p) :
    aeval r.coord (specialize r.c p) ≠ 0 := by
  rw [← map_ne_zero_iff r.coordField.val r.coordField.val.injective,comp_aeval_apply]
  exact h

end Piece

variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)
abbrev Model (i : I) : Type := (r i).coordField

/-- A choice of basis indices that works in almost all the pieces. -/
def Framed {j : ℕ} (a : Fin j → Fin D)
    (δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)) : Prop :=
  ∀ᶠ i in (U : Filter I), IsTranscendenceBasis K ((r i).coord ∘ a) ∧
    (Matrix.of fun ℓ q => δ i ℓ ((r i).coord (a q))) = 1

def limitCoord (n : Fin D) : ProdK U (Model r) :=
  send U (Model r) fun i => (r i).coord n

/-- Testing every family of valuation rings is enough. -/
def testRegular {j : ℕ} (δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i))
    (g : ProdK U (Model r)) : Prop :=
  ∀ O : ∀ i, ValuationSubring (Model r i), Good (k := K) (Model r) O →
    IntegralJac (ringAt U (Model r) O) (vertical U (Model r) δ) g

theorem some_big {j : ℕ} {a : Fin j → Fin D}
    {δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)}
    (frame : Framed U r a δ) {g : ProdK U (Model r)} (hg : g ≠ 0)
    (h : testRegular U r δ g) (hz : ∀ q, testRegular U r δ (g * limitCoord U r (a q))) :
    ∃ i, (r i).big := by
  obtain ⟨w,rfl⟩ := onto U (Model r) g
  have h₁ := transfer_regular U (Model r) δ w h
  have h₂ : ∀ᶠ i in (U : Filter I), ∀ q, Regular (δ i) 1 (w i * (r i).coord (a q)) := by
    refine eventually_all.mpr fun q => transfer_regular U (Model r) δ
      (w * fun i => (r i).coord (a q)) ?_
    unfold Descends
    rw [map_mul]
    exact hz q
  obtain ⟨i,⟨ht,hd⟩,hwi,hr,hrz⟩ := (frame.and (((ne_iff U (Model r)).mp hg).and (h₁.and h₂))).exists
  exact ⟨i,(r i).fg,j,_,δ i,1,w i,ht,hd,one_pos,hwi,hr,hrz⟩

#print axioms some_big
end
end CubicUniform

end UnitFrames

-- UltraPolynomial
section UnitUltraPolynomial
/-! Polynomial evaluation across an ultrafilter, including families of bounded degree. -/
open Filter MvPolynomial
namespace Varying
noncomputable section

variable {σ I : Type} {k : Type} [Field k] (U : Ultrafilter I)
variable (F : I → Type) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

abbrev evAt (k : Type) [Field k] (i : I) : (I → k) →+* k := Pi.evalRingHom (fun _ => k) i

@[instance_reducible] def constAlg (k : Type) [Field k] [∀ i, Algebra k (F i)] :
    Algebra (Constants U k) (ProdK U F) := (embedConstants U F k).toAlgebra

attribute [local instance] constAlg

def tuple (x : ∀ i, σ → F i) : σ → ProdK U F := fun a => send U F fun i => x i a

theorem eval_limit (x : ∀ i, σ → F i) (q : MvPolynomial σ (I → k)) :
    aeval (tuple U F x) (MvPolynomial.map (send U (fun _ => k)) q) =
      send U F (fun i => aeval (x i) (MvPolynomial.map (evAt k i) q)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [map_C,aeval_C]; rfl
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    rw [← map_add]
    rfl
  | mul_X a s ha =>
    simp only [map_mul,map_X,aeval_X,ha,tuple]
    rw [← map_mul]
    rfl

theorem bounded_lift [Finite σ] {b : ℕ} (p : I → MvPolynomial σ k) (h : ∀ i, (p i).totalDegree ≤ b) :
    ∃ q : MvPolynomial σ (I → k), ∀ i, MvPolynomial.map (evAt k i) q = p i := by
  classical
  have hfin : {m : σ →₀ ℕ | ∀ s, m s ≤ b}.Finite := by
    let f : (σ → Fin (b+1)) → (σ →₀ ℕ) :=
      fun v => Finsupp.equivFunOnFinite.symm fun s => (v s).val
    refine (Set.finite_range f).subset fun m hm => ⟨fun s => ⟨m s, Nat.lt_succ_of_le (hm s)⟩,?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply m
  let S := hfin.toFinset
  refine ⟨∑ m ∈ S, monomial m (fun i => (p i).coeff m),fun i => ?_⟩
  simp only [map_sum,map_monomial]
  have hs : (p i).support ⊆ S := fun m hm => hfin.mem_toFinset.mpr fun s =>
    (monomial_le_degreeOf s hm).trans ((degreeOf_le_totalDegree _ _).trans (h i))
  refine Eq.trans (Finset.sum_subset (f := fun m => monomial m ((p i).coeff m)) hs ?_).symm
    (MvPolynomial.as_sum (p i)).symm
  intro m _ hn
  rw [notMem_support_iff.mp hn,map_zero]

theorem indep_limit (x : ∀ i, σ → F i)
    (h : ∀ᶠ i in (U : Filter I), AlgebraicIndependent k (x i)) :
    AlgebraicIndependent (Constants U k) (tuple U F x) := by
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective _ (onto U (fun _ => k)) p
  rw [eval_limit,zero_iff] at hp
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  change send U (fun _ => k) _ = 0
  rw [zero_iff]
  apply (hp.and h).mono
  intro i hi
  have hz := congrArg (fun p : MvPolynomial σ k => p.coeff m) (algebraicIndependent_iff.mp hi.2 _ hi.1)
  rw [coeff_map] at hz
  exact hz

#print axioms bounded_lift
#print axioms indep_limit
end
end Varying

end UnitUltraPolynomial

-- UltraClosed
section UnitUltraClosed
/-! Algebraic closedness for a product of algebraically closed fields. -/
open Filter Polynomial
namespace Varying
noncomputable section

variable {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]

theorem eventually_choose {p : ∀ i, F i → Prop}
    (h : ∀ᶠ i in (U : Filter I), ∃ y, p i y) :
    ∃ y : ∀ i, F i, ∀ᶠ i in (U : Filter I), p i (y i) := by
  classical
  let y := fun i => if h' : ∃ a, p i a then h'.choose else 0
  exact ⟨y,h.mono fun i hi => by simp only [y,dite_eq_left hi]; exact hi.choose_spec⟩

instance prod_closed [∀ i, IsAlgClosed (F i)] : IsAlgClosed (ProdK U F) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  let n := p.natDegree
  have hn : 0 < (n : WithBot ℕ) := by
    change 0 < (p.natDegree : WithBot ℕ)
    rw [← degree_eq_natDegree hm.ne_zero]
    exact degree_pos_of_irreducible hi
  have hne : p.coeff n ≠ 0 := hm.coeff_natDegree.symm ▸ one_ne_zero
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective _ (onto U F) p
  rw [Polynomial.coeff_map,ne_iff] at hne
  have h : ∀ᶠ i in (U : Filter I), ∃ y : F i, eval y (q.map (Pi.evalRingHom F i)) = 0 := by
    refine hne.mono fun i hq => IsAlgClosed.exists_root _ (ne_of_gt (hn.trans_le ?_))
    apply le_degree_of_ne_zero
    rw [Polynomial.coeff_map]
    exact hq
  obtain ⟨y,hy⟩ := eventually_choose U F h
  refine ⟨send U F y,?_⟩
  rw [eval_map_apply,zero_iff]
  exact hy.mono fun i h' => (eval_map_apply (p := q) (Pi.evalRingHom F i) y).symm.trans h'

#print axioms prod_closed
end
end Varying

end UnitUltraClosed

-- EvalBasis
section UnitEvalBasis
/-! Specialization in an algebraically closed extension, including arbitrary sets of equations. -/
open MvPolynomial
namespace Varying
noncomputable section
variable {k E H σ τ : Type} [Field k] [Field E] [Algebra k E] [Field H] [Algebra k H]

theorem embed_basis [IsAlgClosed H] {x : τ → E} {z : τ → H}
    (hx : IsTranscendenceBasis k x) (hz : AlgebraicIndependent k z) :
    ∃ φ : E →ₐ[k] H, ∀ i, φ (x i) = z i := by
  let R := IntermediateField.adjoin k (Set.range x)
  let S := IntermediateField.adjoin k (Set.range z)
  let e : R →ₐ[k] H := S.val.comp (hx.1.aevalEquivField.symm.trans hz.aevalEquivField).toAlgHom
  let : Algebra R H := e.toRingHom.toAlgebra
  have : IsScalarTower k R H := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  have : Algebra.IsAlgebraic R E := hx.isAlgebraic_field
  let φ : E →ₐ[R] H := IsAlgClosed.lift
  refine ⟨φ.restrictScalars k,fun i => ?_⟩
  let q := algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)) (X i)
  have h : algebraMap R E (hx.1.aevalEquivField q) = x i :=
    (hx.1.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X x i)
  change φ (x i) = z i
  rw [← h,φ.commutes]
  change S.val (hz.aevalEquivField (hx.1.aevalEquivField.symm (hx.1.aevalEquivField q))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hz.aevalEquivField_algebraMap_apply_coe (X i)).trans (aeval_X z i)

theorem recover_indep [IsAlgClosed k] [Finite σ] (T : Set (MvPolynomial σ k))
    (x : σ → E) (y : σ → H) (a : τ → σ)
    (hx : ∀ p : MvPolynomial σ k, aeval x p = 0 ↔ ∀ v : σ → k,
        (∀ q ∈ T, eval v q = 0) → eval v p = 0)
    (hy : ∀ q ∈ T, aeval y q = 0) (hi : AlgebraicIndependent k (y ∘ a)) :
    AlgebraicIndependent k (x ∘ a) := by
  rw [algebraicIndependent_iff]
  intro p hp
  rw [← aeval_rename] at hp
  have hv : rename a p ∈ vanishingIdeal k (zeroLocus k (Ideal.span T)) := by
    rw [mem_vanishingIdeal_iff,zeroLocus_span]
    exact (hx _).mp hp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hv
  have he := mem_vanishingIdeal_iff.mp (radical_le_vanishingIdeal_zeroLocus
      (K := H) (Ideal.span T) hv) y (by rw [zeroLocus_span]; exact hy)
  rw [aeval_rename] at he
  exact algebraicIndependent_iff.mp hi p he

theorem large_field (k τ : Type) [Field k] :
    ∃ (H : Type) (_ : Field H) (_ : Algebra k H) (_ : IsAlgClosed H) (z : τ → H),
      AlgebraicIndependent k z := by
  let R := MvPolynomial τ k
  let E := FractionRing R
  let H := AlgebraicClosure E
  let φ := (IsScalarTower.toAlgHom k E H).comp (IsScalarTower.toAlgHom k R E)
  refine ⟨H,inferInstance,inferInstance,inferInstance,fun i => φ (X i),?_⟩
  have he : aeval (fun i => φ (X i)) = φ :=
    MvPolynomial.algHom_ext fun i => aeval_X _ i
  rw [algebraicIndependent_iff,he]
  exact fun p h => (map_eq_zero_iff φ
    ((algebraMap E H).injective.comp (IsFractionRing.injective R E))).mp h

#print axioms embed_basis
#print axioms recover_indep
end
end Varying

end UnitEvalBasis

-- ChooseBasis
section UnitChooseBasis
/-! Finite choice and maximality tests for a transcendence basis. -/
open Set
namespace Varying
noncomputable section
variable {k E σ τ : Type} [Field k] [Field E] [Algebra k E]

theorem algebraic_from_generators {x : σ → E}
    (h : IntermediateField.adjoin k (range x) = ⊤) (S : Set E)
    (hs : ∀ a, IsAlgebraic (Algebra.adjoin k S) (x a)) :
    Algebra.IsAlgebraic (Algebra.adjoin k S) E := by
  let R := Algebra.adjoin k S
  refine ⟨fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin k (range x) := h.symm ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction k (p := fun z _ => IsAlgebraic R z)
    ?_ ?_ (fun _ _ _ _ a b => a.add b) (fun _ _ a => a.inv) (fun _ _ _ _ a b => a.mul b) hz
  · rintro _ ⟨i,rfl⟩
    exact hs i
  · intro c
    exact isAlgebraic_algebraMap (R := R) ⟨_, R.algebraMap_mem c⟩

theorem choose_basis [Finite σ] {x : σ → E} (h : IntermediateField.adjoin k (range x) = ⊤) :
    ∃ j, ∃ a : Fin j → σ, IsTranscendenceBasis k (x ∘ a) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) E :=
    algebraic_from_generators h _ fun i =>
      isAlgebraic_algebraMap (R := Algebra.adjoin k (range x)) ⟨x i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  obtain ⟨S,hS,hb⟩ := exists_isTranscendenceBasis_subset (R := k) (range x)
  let : Fintype S := ((finite_range x).subset hS).fintype
  choose a ha using fun t : S => hS t.property
  let e := (Fintype.equivFin S).symm
  refine ⟨_, a ∘ e,?_⟩
  rw [show x ∘ (a ∘ e) = (Subtype.val : S → E) ∘ e from funext fun i => ha (e i)]
  exact hb.comp_equiv e

def extra (a : τ → σ) (b : σ) (i : Option τ) : σ := i.elim b a

theorem extra_iff (x : σ → E) (a : τ → σ) (b : σ) :
    AlgebraicIndependent k (x ∘ extra a b) ↔
      AlgebraicIndependent k (x ∘ a) ∧ Transcendental (Algebra.adjoin k (range (x ∘ a))) (x b) := by
  have e : x ∘ extra a b = fun i : Option τ => i.elim (x b) (x ∘ a) := by
    funext i
    cases i <;> rfl
  rw [e,AlgebraicIndependent.option_iff]

theorem no_extra {x : σ → E} {a : τ → σ} (h : IsTranscendenceBasis k (x ∘ a)) (b : σ) :
    ¬ AlgebraicIndependent k (x ∘ extra a b) :=
  fun hh => ((extra_iff x a b).mp hh).2 ((h.1.isTranscendenceBasis_iff_isAlgebraic.mp h).1 _)

theorem basis_of_no_extra {x : σ → E} {a : τ → σ}
    (h : IntermediateField.adjoin k (range x) = ⊤) (hi : AlgebraicIndependent k (x ∘ a))
    (he : ∀ b, ¬ AlgebraicIndependent k (x ∘ extra a b)) :
    IsTranscendenceBasis k (x ∘ a) := by
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  refine algebraic_from_generators h _ fun b => ?_
  by_contra ht
  exact he b ((extra_iff x a b).mpr ⟨hi,ht⟩)

variable (k) in
def inner (x : σ → E) (i : σ) : IntermediateField.adjoin k (range x) :=
  ⟨x i,IntermediateField.subset_adjoin k _ ⟨i,rfl⟩⟩

theorem inner_gen (k : Type) [Field k] [Algebra k E] (x : σ → E) :
    IntermediateField.adjoin k (range (inner k x)) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin k (range x))
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← range_comp]
  rfl

#print axioms choose_basis
#print axioms basis_of_no_extra
end
end Varying

end UnitChooseBasis

-- StableRank
section UnitStableRank
/-! The coordinate dimension of bounded-degree pieces cannot jump in the limit. -/
open Filter MvPolynomial Set
namespace Varying
noncomputable section
attribute [local instance] constAlg

variable {I k σ τ H : Type} [Field k] [Field H] [Algebra k H]
variable (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
variable (x : ∀ i, σ → F i) (T : I → Set (MvPolynomial σ k))

def Presents (b : ℕ) : Prop :=
  ∀ i, (∀ q ∈ T i, q.totalDegree ≤ b) ∧ ∀ p : MvPolynomial σ k,
    aeval (x i) p = 0 ↔ ∀ v : σ → k, (∀ q ∈ T i, eval v q = 0) → eval v p = 0

variable {b : ℕ} [Finite σ]

theorem transfer_equations (ht : Presents F x T b) (y : I → σ → H)
    (h : ∀ p : MvPolynomial σ (Constants U k), aeval (tuple U F x) p = 0 →
        aeval (tuple U (fun _ => H) y) p = 0) :
    ∀ᶠ i in (U : Filter I), ∀ q ∈ T i, aeval (y i) q = 0 := by
  classical
  by_contra bad
  have pick (i : I) : ∃ p : MvPolynomial σ k, p.totalDegree ≤ b ∧ aeval (x i) p = 0 ∧
      (aeval (y i) p = 0 → ∀ q ∈ T i, aeval (y i) q = 0) := by
    by_cases hh : ∀ q ∈ T i, aeval (y i) q = 0
    · exact ⟨0,by simp,by simp,fun _ => hh⟩
    push Not at hh
    obtain ⟨p,hp,hne⟩ := hh
    exact ⟨p,(ht i).1 p hp,((ht i).2 p).mpr (fun v hv => hv p hp),
      fun hh => (hne hh).elim⟩
  choose p hdeg hzero hfail using pick
  obtain ⟨q,hq⟩ := bounded_lift p hdeg
  apply bad
  have hh := h (MvPolynomial.map (send U (fun _ => k)) q) (by
    rw [eval_limit,zero_iff]
    exact .of_forall fun i => by rw [hq,hzero])
  rw [eval_limit,zero_iff] at hh
  exact hh.mono fun i hi => hfail i (by rwa [hq] at hi)

def gx (k : Type) [Field k] [∀ i, Algebra k (F i)] :=
  inner (Constants U k) (tuple U F x)

theorem independent_descends [IsAlgClosed k] [Finite τ] (ht : Presents F x T b)
    {a : τ → σ} (hb : IsTranscendenceBasis (Constants U k) (gx U F x k ∘ a)) :
    ∀ᶠ i in (U : Filter I), AlgebraicIndependent k (x i ∘ a) := by
  obtain ⟨H,_,_,_,z,hz⟩ := large_field k τ
  let G := fun _ : I => H
  have hzi := indep_limit U G (fun _ => z) (Eventually.of_forall fun _ => hz)
  obtain ⟨φ,hφ⟩ := embed_basis hb hzi
  choose v hv using fun n => onto U G (φ (gx U F x k n))
  let y : I → σ → H := fun i n => v n i
  have hy : tuple U G y = φ ∘ gx U F x k := funext hv
  have hy' : ∀ᶠ i in (U : Filter I), y i ∘ a = z := by
    have hh : ∀ᶠ i in (U : Filter I), ∀ l, y i (a l) = z l :=
      eventually_all.mpr fun l => (eq_iff U G).mp ((hv (a l)).trans (hφ l))
    exact hh.mono fun _ h => funext h
  have eqn : ∀ p : MvPolynomial σ (Constants U k), aeval (tuple U F x) p = 0 →
      aeval (tuple U G y) p = 0 := by
    intro p hp
    have hs : aeval (gx U F x k) p = 0 := by
      let S := IntermediateField.adjoin (Constants U k) (range (tuple U F x))
      rw [← map_eq_zero_iff S.val S.val.injective,comp_aeval_apply]
      exact hp
    rw [hy,Function.comp_def,← comp_aeval_apply,hs,map_zero]
  exact ((transfer_equations U F x T ht y eqn).and hy').mono fun i hi =>
    recover_indep (T i) (x i) (y i) a (ht i).2 hi.1 (by rw [hi.2]; exact hz)

theorem stable_rank [IsAlgClosed k] (ht : Presents F x T b)
    (hgen : ∀ i, IntermediateField.adjoin k (range (x i)) = ⊤) :
    ∃ j, ∃ a : Fin j → σ, IsTranscendenceBasis (Constants U k) (gx U F x k ∘ a) ∧
      ∀ᶠ i in (U : Filter I), IsTranscendenceBasis k (x i ∘ a) := by
  obtain ⟨j,a,hb⟩ := choose_basis (inner_gen (Constants U k) (tuple U F x))
  refine ⟨j,a,hb,?_⟩
  have hne : ∀ᶠ i in (U : Filter I), ∀ s : σ, ¬ AlgebraicIndependent k (x i ∘ extra a s) := by
    refine eventually_all.mpr fun s => Ultrafilter.eventually_not.mpr fun h => no_extra hb s ?_
    let S := IntermediateField.adjoin (Constants U k) (range (tuple U F x))
    exact AlgebraicIndependent.of_comp S.val (indep_limit U F (fun i => x i ∘ extra a s) h)
  exact ((independent_descends U F x T ht hb).and hne).mono fun i hi =>
    basis_of_no_extra (hgen i) hi.1 hi.2

#print axioms stable_rank
end
end Varying

end UnitStableRank

-- BasisTools
section UnitBasisTools
/-!
Interface used when forming the vertical rows. The resolution port supplies both
properties. The following smaller proof needs only the field and étale APIs.
-/
open MvPolynomial
namespace Varying
noncomputable section

structure BasisTools : Prop where
  create : ∀ (k E : Type) [Field k] [Field E] [CharZero k] [Algebra k E] {j : ℕ} (z : Fin j → E),
    IsTranscendenceBasis k z → ∀ i, ∃ D : Derivation k E E,
    D (z i) = 1 ∧ ∀ r, r ≠ i → D (z r) = 0
  unique : ∀ (k E H : Type) [Field k] [Field E] [Field H] [CharZero k] [Algebra k E]
    [Algebra E H] [Algebra k H] [IsScalarTower k E H] {j : ℕ} (z : Fin j → E),
    IsTranscendenceBasis k z → ∀ d e : Derivation k E H, (∀ i, d (z i) = e (z i)) → d = e

variable {k E H τ : Type} [Field k] [Field E] [Algebra k E] [CharZero k]
variable {z : τ → E}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem etale_coordinates (h : IsTranscendenceBasis k z) [Algebra (MvPolynomial τ k) E]
    (ha : ∀ p, algebraMap (MvPolynomial τ k) E p = aeval z p) :
    Algebra.FormallyEtale (MvPolynomial τ k) E := by
  let R := MvPolynomial τ k
  let L := IntermediateField.adjoin k (Set.range z)
  let f : R →+* L := (algebraMap (Algebra.adjoin k (Set.range z)) L).comp h.1.aevalEquiv.toRingEquiv.toRingHom
  let : Algebra R L := f.toAlgebra
  have : IsFractionRing R L := IsFractionRing.of_ringEquiv_left h.1.aevalEquiv.toRingEquiv (fun _ => rfl)
  have : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun p =>
    (ha p).trans (h.1.algebraMap_aevalEquiv p).symm
  have : Algebra.FormallyEtale R L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  have : Algebra.IsAlgebraic L E := h.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.FormallyEtale L E := Algebra.FormallyEtale.of_isSeparable _ _
  exact Algebra.FormallyEtale.comp R L E

theorem deriv_of_values (h : IsTranscendenceBasis k z) (v : τ → E) :
    ∃ D : Derivation k E E, ∀ i, D (z i) = v i := by
  let R := MvPolynomial τ k
  let : Algebra R E := (aeval z (R := k)).toRingHom.toAlgebra
  have : IsScalarTower k R E := IsScalarTower.of_algebraMap_eq fun c => (aeval_C z c).symm
  have : Algebra.FormallyEtale R E := etale_coordinates h (fun _ => rfl)
  let d : Derivation k R E := MvPolynomial.mkDerivation k v
  let f : Ω[E⁄k] →ₗ[E] E :=
    (LinearMap.liftBaseChange E d.liftKaehlerDifferential).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R E).symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D k E),fun i => ?_⟩
  have he : algebraMap R E (X i) = z i := aeval_X _ _
  change f (KaehlerDifferential.D k E (z i)) = _
  rw [← he]
  simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]
  exact MvPolynomial.mkDerivation_X k v i

variable [Field H] [Algebra E H] [Algebra k H]

theorem deriv_unique (h : IsTranscendenceBasis k z) (d e : Derivation k E H)
    (he : ∀ i, d (z i) = e (z i)) : d = e := by
  let R := MvPolynomial τ k
  let : Algebra R E := (aeval z (R := k)).toRingHom.toAlgebra
  let : Algebra R H := ((algebraMap E H).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower k R E := IsScalarTower.of_algebraMap_eq fun c => (aeval_C z c).symm
  have : IsScalarTower R E H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyEtale R E := etale_coordinates h (fun _ => rfl)
  let b := d - e
  have hb : b.compAlgebraMap R = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.compAlgebraMap_apply, show algebraMap R E (X i) = z i from aeval_X _ _]
    exact sub_eq_zero.mpr (he i)
  let a : Derivation R E H := Derivation.mk'
    {toFun := b, map_add' := map_add b, map_smul' := by
      intro r y
      have hz : b (algebraMap R E r) = 0 := DFunLike.congr_fun hb r
      rw [Algebra.smul_def, b.leibniz,hz,smul_zero,add_zero,RingHom.id_apply,
        algebraMap_smul]} (fun x y => b.leibniz x y)
  have : Subsingleton (Derivation R E H) :=
    (KaehlerDifferential.linearMapEquivDerivation R E).surjective.subsingleton
  exact sub_eq_zero.mp (show b = 0 from Derivation.ext fun y =>
    DFunLike.congr_fun (Subsingleton.elim a 0) y)

theorem basic_tools : BasisTools := by
  constructor
  · intro k E _ _ _ _ j z hz i
    obtain ⟨D,h⟩ := deriv_of_values hz (fun r => if r = i then 1 else 0)
    exact ⟨D, by simp [h],fun r hr => by simp [h,hr]⟩
  · intro k E H _ _ _ _ _ _ _ _ j z hz d e he
    exact deriv_unique hz d e he

#print axioms basic_tools
end
end Varying

end UnitBasisTools

-- Restriction
section UnitRestriction
/-! Choose componentwise dual derivations and compare them on the finitely generated field. -/
open Filter
namespace Varying
noncomputable section

attribute [local instance] constAlg

instance prod_charzero {I : Type} {U : Ultrafilter I} {F : I → Type} [∀ i, Field (F i)]
    [∀ i, CharZero (F i)] : CharZero (ProdK U F) := by
  constructor
  intro m n h
  rw [← map_natCast (send U F),← map_natCast (send U F) n,eq_iff] at h
  obtain ⟨i,hi⟩ := h.exists
  exact Nat.cast_injective (R := F i) (by simpa only [Pi.natCast_apply] using hi)

variable {E L : Type} [Field E] [Field L] {j : ℕ}

theorem send_integral (f : E →+* L) {V : ValuationSubring L}
    {d : Fin j → E → E} {D : Fin j → L → L} {g : E}
    (he : ∀ a x, f (d a x) = D a (f x)) (h : IntegralJac (V.comap f) d g) :
    IntegralJac V D (f g) := by
  obtain ⟨c,hc,x,hx,rfl⟩ := h
  refine ⟨f c,hc,fun b => f (x b),fun b => hx b,?_⟩
  rw [map_mul,jacobian,f.map_det]
  congr 2
  exact Matrix.ext fun i b => he i (x b)

def Dual (k : Type) [Field k] [Algebra k E] (z : Fin j → E)
    (d : Fin j → Derivation k E E) : Prop :=
  (Matrix.of fun a b => d a (z b)) = 1

variable {k : Type} [Field k] [CharZero k] [Algebra k E]
    {I : Type} (U : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

theorem BasisTools.dual (api : BasisTools) {z : Fin j → E} (hz : IsTranscendenceBasis k z) :
    ∃ d, Dual k z d := by
  choose d hd h0 using api.create k E z hz
  refine ⟨d,Matrix.ext fun a b => ?_⟩
  rw [Matrix.of_apply]
  by_cases e : a = b
  · subst b
    rw [hd,Matrix.one_apply_eq]
  · rw [h0 a b (Ne.symm e),Matrix.one_apply_ne e]

theorem duals_along (api : BasisTools) (z : ∀ i, Fin j → F i)
    (h : ∀ᶠ i in (U : Filter I), IsTranscendenceBasis k (z i)) :
    ∃ δ : ∀ i, Fin j → Derivation k (F i) (F i),
      ∀ᶠ i in (U : Filter I), IsTranscendenceBasis k (z i) ∧ Dual k (z i) (δ i) := by
  classical
  have choice (i : I) : ∃ d, IsTranscendenceBasis k (z i) → Dual k (z i) d := by
    by_cases hh : IsTranscendenceBasis k (z i)
    · obtain ⟨d,hd⟩ := api.dual hh
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun he => (hh he).elim⟩
  choose d hd using choice
  exact ⟨d,h.mono fun i hi => ⟨hi,hd i hi⟩⟩

omit [CharZero k] in
theorem vertical_values (z : ∀ i, Fin j → F i)
    (δ : ∀ i, Fin j → Derivation k (F i) (F i))
    (h : ∀ᶠ i in (U : Filter I), Dual k (z i) (δ i)) (a b : Fin j) :
    vertical U F δ a (tuple U F z b) = (1 : Matrix (Fin j) (Fin j) (ProdK U F)) a b := by
  rw [vertical,tuple,pointwise_apply,Matrix.one_apply]
  split_ifs with e
  · rw [← map_one (send U F),eq_iff]
    exact h.mono fun i hi => (Matrix.ext_iff.mpr hi a b).trans (by subst b; exact Matrix.one_apply_eq _)
  · rw [zero_iff]
    exact h.mono fun i hi => (Matrix.ext_iff.mpr hi a b).trans (Matrix.one_apply_ne e)

theorem vertical_agrees (api : BasisTools) (S : IntermediateField (Constants U k) (ProdK U F))
    {z : Fin j → S} (hz : IsTranscendenceBasis (Constants U k) z)
    {d : Fin j → Derivation (Constants U k) S S} (hd : Dual (Constants U k) z d)
    (t : ∀ i, Fin j → F i) (ht : ∀ b, S.val (z b) = tuple U F t b)
    (δ : ∀ i, Fin j → Derivation k (F i) (F i))
    (h : ∀ᶠ i in (U : Filter I), Dual k (t i) (δ i)) :
    ∀ a (x : S), S.val (d a x) = vertical U F δ a (S.val x) := by
  intro a
  let L := (Algebra.linearMap S (ProdK U F)).compDer (d a)
  let R := (diff U F k fun i => δ i a).compAlgebraMap S
  have hh : L = R := by
    refine api.unique (Constants U k) S (ProdK U F) z hz _ _ (fun b => ?_)
    change S.val (d a (z b)) = vertical U F δ a (S.val (z b))
    rw [ht,vertical_values U F t δ h,show d a (z b) = _ from Matrix.ext_iff.mpr hd a b]
    simp only [Matrix.one_apply,apply_ite S.val,map_one,map_zero]
  intro x
  exact DFunLike.congr_fun hh x

#print axioms vertical_agrees
end
end Varying

end UnitRestriction

-- Horizontal
section UnitHorizontal
/-! Horizontal lifts. One exclusion test in a subring is enough. -/
namespace Varying
noncomputable section

variable {k E ι : Type} [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E] {j : ℕ}

abbrev Abs (E : Type) [Field E] [CharZero E] := Derivation ℚ E E

def Extends (β : Abs k) (D : Abs E) : Prop :=
  ∀ c, D (algebraMap k E c) = algebraMap k E (β c)

def LiftTests (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E] : Prop :=
  ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
  ∀ S : Set E, S.Finite → (∀ s ∈ S, s ∈ V) → ∀ z, z ∉ V →
    ∃ R : Subring E, (∀ s ∈ S, s ∈ R) ∧ z ∉ R ∧
      ∀ β : Abs k, ∃ D : Abs E, Extends β D ∧ ∀ x ∈ R, D x ∈ R

def applyAt (x : E) : Derivation k E E →+ E where
  toFun d := d x
  map_zero' := rfl
  map_add' _ _ := rfl

def combo (δ : Fin j → Derivation k E E) (v : Fin j → E) :=
  ∑ i, v i • δ i

omit [CharZero k] [CharZero E] in
theorem combo_apply (δ : Fin j → Derivation k E E) (v : Fin j → E) (x : E) :
    combo δ v x = ∑ i, v i * δ i x := map_sum (applyAt x) _ _

omit [CharZero k] [CharZero E] in
theorem combo_basis {δ : Fin j → Derivation k E E} {t : Fin j → E}
    (hd : Dual k t δ) (v : Fin j → E) (a : Fin j) : combo δ v (t a) = v a := by
  rw [combo_apply]
  have he (b : Fin j) : δ b (t a) = if b = a then 1 else 0 :=
    (Matrix.ext_iff.mpr hd b a).trans Matrix.one_apply
  simp [he]

def relative (D : Abs E) (h : ∀ c, D (algebraMap k E c) = 0) : Derivation k E E :=
  Derivation.mk'
    { toFun := D, map_add' := map_add D, map_smul' := by
        intro c x
        rw [Algebra.smul_def,RingHom.id_apply,D.leibniz,h,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def] }
    (fun x y => D.leibniz x y)

theorem difference_rows {δ : Fin j → Derivation k E E} {t : Fin j → E}
    (ht : IsTranscendenceBasis k t) (hd : Dual k t δ) (A B : Abs E)
    (h : ∀ c, A (algebraMap k E c) = B (algebraMap k E c)) :
    ∃ v : Fin j → E, ∀ x, A x = B x + ∑ i, v i * δ i x := by
  let d := relative (k := k) (A - B) (fun c => sub_eq_zero.mpr (h c))
  let v : Fin j → E := fun i => d (t i)
  have he : d = combo δ v := deriv_unique ht _ _ fun i => (combo_basis hd v i).symm
  refine ⟨v,fun x => ?_⟩
  rw [add_comm,← sub_eq_iff_eq_add,← combo_apply,← he]
  rfl

theorem lift_on_list (test : LiftTests k E)
    {δ : Fin j → Derivation k E E} {t : Fin j → E}
    (ht : IsTranscendenceBasis k t) (hd : Dual k t δ)
    (V : ValuationSubring E) (hv : ∀ c : k, algebraMap k E c ∈ V)
    (β : Abs k) (B : Abs E) (hb : Extends β B)
    [Fintype ι] (u : ι → E) (hu : ∀ i, u i ∈ V) :
    ∃ v : Fin j → E, ∀ i, B (u i) + ∑ a, v a * δ a (u i) ∈ V := by
  apply solve_tests V (fun i => B (u i)) (fun i a => δ a (u i))
  intro S hS hs z hz
  obtain ⟨R,hr,hz',lift⟩ := test V hv (S ∪ Set.range u) (hS.union (Set.finite_range u))
    (fun s h => h.elim (hs s) (by rintro ⟨i,rfl⟩; exact hu i)) z hz
  obtain ⟨A,ha,hia⟩ := lift β
  obtain ⟨v,he⟩ := difference_rows ht hd A B (fun c => (ha c).trans (hb c).symm)
  refine ⟨R,fun s h => hr _ (.inl h),hz',v,fun i => ?_⟩
  rw [evaluate,← he]
  exact hia (u i) (hr _ (.inr ⟨i,rfl⟩))

#print axioms difference_rows
#print axioms lift_on_list
end
end Varying

end UnitHorizontal

-- FiniteDirections
section UnitFiniteDirections
/-! Only finitely many entries in a transcendence basis are needed to evaluate
derivations on a fixed finite family. The basis itself may have any cardinality. -/
open Set
namespace Varying
noncomputable section

variable {E τ σ : Type} [Field E] [CharZero E] {b : τ → E}

theorem extend_independent (hb : AlgebraicIndependent ℚ b) :
    ∃ (S : Set E), range b ⊆ S ∧ IsTranscendenceBasis ℚ (Subtype.val : S → E) := by
  apply exists_isTranscendenceBasis_superset
  exact (algebraicIndependent_equiv (Equiv.ofInjective b hb.injective)
    (f := (Subtype.val : range b → E))).mp hb

theorem prescribe (hb : AlgebraicIndependent ℚ b) (v : τ → E) :
    ∃ D : Abs E, ∀ i, D (b i) = v i := by
  obtain ⟨S,hS,hs⟩ := extend_independent hb
  let a : τ → S := fun i => ⟨b i,hS ⟨i,rfl⟩⟩
  have ha : Function.Injective a :=
    fun i j he => hb.injective (congrArg Subtype.val he)
  obtain ⟨D,hD⟩ := deriv_of_values hs (Function.extend a v 0)
  exact ⟨D,fun i => (hD (a i)).trans (ha.extend_apply _ _ _)⟩

theorem differential_mem (hb : IsTranscendenceBasis ℚ b) (x : E) :
    KaehlerDifferential.D ℚ E x ∈ Submodule.span E
      (range (fun s => KaehlerDifferential.D ℚ E (b s))) := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have he : f.compDer (KaehlerDifferential.D ℚ E) = 0 := by
    refine deriv_unique hb _ _ (fun i => ?_)
    exact hker (Submodule.subset_span (mem_range_self i))
  exact hf (DFunLike.congr_fun he x)

theorem finite_control (hb : IsTranscendenceBasis ℚ b) (x : E) :
    ∃ s : Finset τ, ∀ d e : Abs E, (∀ i ∈ s, d (b i) = e (b i)) → d x = e x := by
  classical
  let P (y : Ω[E⁄ℚ]) := ∃ s : Finset τ, ∀ d e : Abs E, (∀ i ∈ s, d (b i) = e (b i)) →
      d.liftKaehlerDifferential y = e.liftKaehlerDifferential y
  suffices h : P (KaehlerDifferential.D ℚ E x) by
    simpa only [P,Derivation.liftKaehlerDifferential_comp_D] using h
  refine Submodule.span_induction (p := fun y _ => P y) ?_ ?_ ?_ ?_ (differential_mem hb x)
  · rintro _ ⟨i,rfl⟩
    refine ⟨{i},fun d e h => ?_⟩
    rw [Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D]
    exact h i (by simp)
  · exact ⟨∅,fun _ _ _ => by simp⟩
  · rintro y z _ _ ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,fun d e he => ?_⟩
    rw [map_add,map_add,hs d e (fun i hi => he i (Finset.mem_union_left _ hi)),
      ht d e (fun i hi => he i (Finset.mem_union_right _ hi))]
  · rintro a y _ ⟨s,hs⟩
    exact ⟨s,fun d e he => by rw [map_smul,map_smul,hs d e he]⟩

theorem finite_evaluation [Fintype σ] [DecidableEq τ] (hb : IsTranscendenceBasis ℚ b) (u : σ → E)
    (D : Abs E) (d : τ → Abs E)
    (h : ∀ a i, d a (b i) = Function.update (fun _ => (0:E)) a 1 i) :
    ∃ S : Finset τ, ∀ i, D (u i) = ∑ a ∈ S, D (b a) * d a (u i) := by
  classical
  choose s hs using fun i => finite_control hb (u i)
  let S := Finset.univ.biUnion s
  let D' : Abs E := ∑ a ∈ S, D (b a) • d a
  have he (x : E) : D' x = ∑ a ∈ S, D (b a) * d a x :=
    map_sum (applyAt x) _ _
  refine ⟨S,fun i => Eq.trans (hs i D D' ?_) (he _)⟩
  intro j hj
  have hjS : j ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
  rw [he,Finset.sum_eq_single_of_mem j hjS]
  · simp [h]
  · intro a _ ha
    simp [h,Function.update_of_ne (Ne.symm ha)]

#print axioms finite_control
#print axioms finite_evaluation
end
end Varying

end UnitFiniteDirections

-- Graph
section UnitGraph
/-! The limit graph really is the unrestricted affine graph over the rationals. -/
open Varying MvPolynomial Filter
namespace CubicUniform
noncomputable section
attribute [local instance] constAlg

variable {D d b : ℕ} {B : Matrix3 D}
variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)

abbrev ambient := ProdK U (Model r)
abbrev baseK := Constants U K
abbrev L := IntermediateField.adjoin (baseK U) (Set.range (limitCoord U r))
abbrev limitU := inner (baseK U) (limitCoord U r)
abbrev parameters (a : Fin 3) := send U (fun _ => K) fun i => ((r i).c a : K)
abbrev level := send U (fun _ => K) fun i => ((r i).n : K)

def graphTuple {k E : Type} [Field k] [Field E] [Algebra k E]
    (u : Fin D → E) (c : Fin 3 → k) : Fin D ⊕ Fin 3 → E :=
  Sum.elim u (fun a => algebraMap k E (c a))

def polynomial (B : Matrix3 D) (d : ℕ) : GraphPoly D :=
  ∑ a, (X (Sum.inr a) + ∑ i, C (B a i : ℚ) * X (Sum.inl i) ^ d) ^ 3

theorem polynomial_eval {k E : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin 3 → k) :
    aeval (graphTuple u c) (polynomial B d) =
      ∑ a, (algebraMap k E (c a) + ∑ i, (B a i : E) * u i ^ d) ^ 3 := by
  simp [polynomial,graphTuple]

theorem Piece.eval_specialize (s : Piece B d b) (p : GraphPoly D) :
    aeval s.coord (specialize s.c p) =
      aeval (graphTuple s.coord (includeQ s.c)) p := by
  rw [specialize,aeval_map_algebraMap,aeval_bind₁]
  congr 2
  funext a
  cases a <;> simp [graphTuple,includeQ]

theorem Piece.eval_polynomial (s : Piece B d b) :
    aeval s.coord (specialize s.c (polynomial B d)) =
      algebraMap K s.coordField (s.n : K) := by
  have he := s.coord_generic.in_fibre s.hir
  rw [s.eval_specialize,polynomial_eval]
  simp only [fibreEq,rowPoly,map_add,map_sum,map_pow,map_mul,aeval_C,aeval_X,
    map_neg] at he
  rw [← sub_eq_add_neg,sub_eq_zero] at he
  simpa only [includeQ,map_intCast] using he

theorem eval_graph (p : GraphPoly D) :
    (L U r).val (aeval (graphTuple (limitU U r) (parameters U r)) p) =
      send U (Model r) (fun i => aeval (r i).coord (specialize (r i).c p)) := by
  have h (i : I) := (r i).eval_specialize p
  simp_rw [h]
  clear h
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C]
    exact DFunLike.congr_fun (RingHom.ext_rat
      ((L U r).val.toRingHom.comp (algebraMap ℚ (L U r)))
      ((send U (Model r)).comp (RingHom.pi fun i => algebraMap ℚ (Model r i)))) q
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rw [← map_add]
    rfl
  | mul_X p n hp =>
    simp only [map_mul,aeval_X,hp]
    cases n with
    | inl a =>
      change send U (Model r) _ * send U (Model r) (fun i => (r i).coord a) = _
      rw [← map_mul]
      rfl
    | inr a =>
      change send U (Model r) _ * send U (Model r) (fun i =>
        algebraMap K (Model r i) ((r i).c a : K)) = _
      rw [← map_mul]
      rfl

theorem graph_independent
    (h : ∀ p : GraphPoly D, p ≠ 0 → ∀ᶠ i in (U : Filter I), (r i).avoids p) :
    AlgebraicIndependent ℚ (graphTuple (limitU U r) (parameters U r)) := by
  rw [algebraicIndependent_iff]
  intro p he
  by_contra hn
  rw [← map_eq_zero_iff (L U r).val (L U r).val.injective,eval_graph,zero_iff] at he
  obtain ⟨i,h1,h2⟩ := ((h p hn).and he).exists
  exact (r i).coord_avoids p h1 h2

theorem graph_equation :
    aeval (graphTuple (limitU U r) (parameters U r)) (polynomial B d) =
      algebraMap (baseK U) (L U r) (level U r) := by
  apply (L U r).val.injective
  refine (eval_graph U r (polynomial B d)).trans ?_
  simp_rw [Piece.eval_polynomial]
  rfl

#print axioms graph_independent
#print axioms graph_equation
end
end CubicUniform

end UnitGraph

-- GeometricReduction
section UnitGeometricReduction
/-! End-to-end reduction. The open input concerns valuations of a single generated field.
There are no varieties of bounded complexity, covers, limits or rational points in that input. -/
open Varying MvPolynomial Filter WaringInput.UniformPoints.PointBounds
namespace CubicUniform
noncomputable section
attribute [local instance] constAlg

variable {D d b : ℕ} {B : Matrix3 D}

def AllRegular {k E : Type} [Field k] [Field E] [Algebra k E] {j : ℕ}
    (δ : Fin j → Derivation k E E) (g : E) : Prop :=
  ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
    IntegralJac V (fun i => δ i) g

/-- Differential statement over arbitrary characteristic-zero fields. -/
def Geometry (B : Matrix3 D) (d : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin 3 → k) (n : k),
    IntermediateField.adjoin k (Set.range u) = ⊤ →
    AlgebraicIndependent ℚ (graphTuple u c) →
    (∑ a, (algebraMap k E (c a) + ∑ i, (B a i : E) * u i ^ d) ^ 3) = algebraMap k E n →
    ∀ (j : ℕ) (a : Fin j → Fin D), IsTranscendenceBasis k (u ∘ a) →
    ∀ δ, Dual k (u ∘ a) δ → ∃ g : E,
      g ≠ 0 ∧ AllRegular δ g ∧ ∀ q, AllRegular δ (g * u (a q))

variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)

theorem compatible_basis :
    ∃ j, ∃ a : Fin j → Fin D, IsTranscendenceBasis (baseK U) (limitU U r ∘ a) ∧
      ∀ᶠ i in (U : Filter I), IsTranscendenceBasis K ((r i).coord ∘ a) := by
  choose T hdeg hcut using fun i => (r i).hcut
  apply stable_rank U (Model r) (fun i => (r i).coord) T (b := b) _ (fun i => (r i).generating)
  intro i
  refine ⟨hdeg i,fun p => ?_⟩
  rw [(r i).coord_generic p,hcut i]
  rfl

theorem pass_down {j : ℕ}
    {d₀ : Fin j → Derivation (baseK U) (L U r) (L U r)}
    {δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)}
    (h : ∀ a (x : L U r), (L U r).val (d₀ a x) = vertical U (Model r) δ a ((L U r).val x))
    {w : L U r} (hw : AllRegular d₀ w) :
    testRegular U r δ ((L U r).val w) := by
  intro O hO
  apply send_integral (L U r).val.toRingHom h
  apply hw
  intro c
  apply ValuationSubring.mem_comap.mpr
  exact constants_integral U (Model r) O K (Eventually.of_forall hO) c

theorem Geometry.some_big (api : BasisTools) (hg : Geometry B d)
    (h : ∀ p : GraphPoly D, p ≠ 0 → ∀ᶠ i in (U : Filter I), (r i).avoids p) :
    ∃ i, (r i).big := by
  obtain ⟨j,a,hb,hbi⟩ := compatible_basis U r
  obtain ⟨d₀,hd⟩ := api.dual hb
  obtain ⟨δ,hd'⟩ := duals_along U (Model r) api (fun i => (r i).coord ∘ a) hbi
  have he := vertical_agrees U (Model r) api (L U r) hb hd
    (fun i => (r i).coord ∘ a) (fun _ => rfl) δ (hd'.mono fun _ hi => hi.2)
  have hf := graph_equation U r
  rw [polynomial_eval] at hf
  obtain ⟨g,hg',hr,hs⟩ := hg (baseK U) (L U r) (limitU U r) (parameters U r) (level U r)
    (inner_gen _ _) (graph_independent U r h) hf j a hb d₀ hd
  refine CubicUniform.some_big U r (a := a) (δ := δ) hd'
      ((map_ne_zero_iff (L U r).val (L U r).val.injective).mpr hg')
      (pass_down U r he hr) ?_
  intro q
  have hq := pass_down U r he (hs q)
  rw [map_mul] at hq
  exact hq

theorem Geometry.sweeping (hg : Geometry B d) (b : ℕ) : Sweeping B d b := by
  intro r h
  exact hg.some_big (Ultrafilter.of atTop) r basic_tools
    fun p hp => (h p hp).filter_mono (Ultrafilter.of_le atTop)

/-- The covering statement and the characteristic-zero differential assertion suffice. -/
theorem sixth_of_geometry (h : Lang)
    (hg : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧ ∃ B : Matrix3 (d*3-2), Geometry B d) :
    CubicMoment := by
  refine sixth_of_sweeping h fun N => ?_
  obtain ⟨d,hN,hd,B,hB⟩ := hg N
  exact ⟨d,hN,hd,B,hB.sweeping _⟩

#print axioms compatible_basis
#print axioms Geometry.sweeping
#print axioms sixth_of_geometry
end
end CubicUniform

end UnitGeometricReduction

-- GoodRows
section UnitGoodRows
/-! Selecting horizontal rows without assuming that the constant field has finite rank. -/
open Set Varying
namespace CubicUniform
noncomputable section
variable {k E σ τ : Type} [Field k] [Field E] [Algebra k E] [CharZero k] [CharZero E] {D : ℕ}

def GoodRow (c : Fin 3 → k) (A : Abs E) : Prop :=
  ∃ β : Abs k, Extends β A ∧ ∀ r, β (c r) = 0

def goodVectors (u : Fin D → E) (c : Fin 3 → k) : Set (Fin D → E) :=
  {x | ∃ A : Abs E, GoodRow c A ∧ (fun i => A (u i)) = x}

theorem extend_row {s : σ → k} (hs : IsTranscendenceBasis ℚ s)
    (A : Abs E) (β : Abs k) (h : ∀ i, A (algebraMap k E (s i)) = algebraMap k E (β (s i))) :
    Extends β A := by
  have : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have h' : A.compAlgebraMap k = (Algebra.linearMap k E).compDer β :=
    deriv_unique hs _ _ h
  exact fun c => DFunLike.congr_fun h' c

theorem extends_direction {s : σ → k} (hs : IsTranscendenceBasis ℚ s) {t : τ → E}
    [DecidableEq (τ ⊕ σ)] (A : Abs E) (a : τ ⊕ σ)
    (h : ∀ i, A (Sum.elim t (algebraMap k E ∘ s) i) =
      Function.update (fun _ => (0:E)) a 1 i) : ∃ β : Abs k, Extends β A := by
  obtain ⟨β,hβ⟩ := deriv_of_values hs (fun r => if Sum.inr r = a then 1 else 0)
  refine ⟨β,extend_row hs A β (fun i => ?_)⟩
  have hi := h (Sum.inr i)
  simp only [Sum.elim_inr,Function.comp_apply] at hi
  rw [hi,hβ]
  by_cases hia : Sum.inr i = a
  · simp only [hia,Function.update_self,ite_true,map_one]
  · simp only [Function.update_of_ne hia,ite_eq_right hia,map_zero]

theorem constant_independent {u : Fin D → E} {c : Fin 3 → k}
    (hi : AlgebraicIndependent ℚ (graphTuple u c)) : AlgebraicIndependent ℚ c := by
  have : IsScalarTower ℚ k E := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k E)
    (hi.comp Sum.inr Sum.inr_injective)

theorem good_span {u : Fin D → E} {c : Fin 3 → k}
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
  have ha (r : Fin 3) : A (algebraMap k E (c r)) = 0 := hA (Sum.inr r)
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

#print axioms good_span
end
end CubicUniform

end UnitGoodRows

-- Completion
section UnitCompletion
/-! Complete the vertical rows by actual derivations preserving the constant field. -/
open Varying Set
namespace CubicUniform
noncomputable section
variable {k E : Type} [Field k] [Field E] [Algebra k E] {D j m : ℕ}

theorem rows_independent {u : Fin D → E} {a : Fin j → Fin D} {δ : Fin j → Derivation k E E}
    (hd : Dual k (u ∘ a) δ) :
    LinearIndependent E (fun i => fun b => δ i (u b)) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  have he := congrFun hv (a i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  have h : combo δ v ((u ∘ a) i) = 0 := (combo_apply _ _ _).trans he
  rwa [combo_basis hd] at h

theorem append_rows (v : Fin j → Fin D → E) (hv : LinearIndependent E v)
    (S : Set (Fin D → E)) (hS : Submodule.span E S = ⊤) (n : ℕ) (hn : j+n ≤ D) :
    ∃ A : Fin (j+n) → Fin D → E, LinearIndependent E A ∧
      (∀ i, A (Fin.castAdd n i) = v i) ∧ ∀ i, A (Fin.natAdd j i) ∈ S := by
  induction n with
  | zero => exact ⟨v,hv,fun _ => rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A,hA,ha,hb⟩ := ih (by omega)
    have hx : ∃ x ∈ S, x ∉ Submodule.span E (range A) := by
      by_contra! he
      have h := Submodule.span_le.mpr he
      rw [hS,top_le_iff] at h
      have hf := finrank_span_eq_card hA
      rw [h,finrank_top,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hf
      omega
    obtain ⟨x,hx,hx'⟩ := hx
    refine ⟨Fin.snoc A x,hA.finSnoc hx',fun i => ?_,fun i => ?_⟩
    · rw [← Fin.castSucc_castAdd,Fin.snoc_castSucc,ha]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.natAdd_last]
        change Fin.snoc (α := fun _ => Fin D → E) A x (Fin.last (j+n)) ∈ S
        rw [Fin.snoc_last]
        exact hx
      · rw [← Fin.castSucc_natAdd,Fin.snoc_castSucc]
        exact hb i

variable [CharZero k] [CharZero E]

def mixed (δ : Fin j → Derivation k E E) (H : Fin m → Abs E) : Fin (j+m) → Abs E :=
  Fin.append (fun i => (δ i).restrictScalars ℚ) H

def bracket (F : Fin D → Abs E) (u : Fin D → E) : E :=
  (Matrix.of fun i a => F i (u a)).det

theorem complete {u : Fin (j+m) → E} {c : Fin 3 → k}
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

#print axioms complete
end
end CubicUniform

end UnitCompletion

-- Shear
section UnitShear
/-! Changing rows or columns by vectors from a fixed span. -/
open Matrix Set
namespace Varying
variable {E n : Type} [Field E] [Fintype n] [DecidableEq n]

theorem det_update_mem (A : Matrix n n E) (S : Set n) {i : n} (hi : i ∉ S)
    (v : n → E) (hv : v ∈ Submodule.span E (A '' S)) :
    (A.updateRow i v).det = 0 := by
  refine Submodule.span_induction (p := fun w _ => (A.updateRow i w).det = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j,hj,rfl⟩
    exact det_updateRow_eq_zero (fun h => hi (h ▸ hj))
  · simpa using A.det_updateRow_smul i 0 (0 : n → E)
  · intro x y _ _ hx hy
    rw [det_updateRow_add,hx,hy,add_zero]
  · intro c x _ hx
    rw [det_updateRow_smul,hx,mul_zero]

theorem det_shear (A B : Matrix n n E) (S : Set n) (hS : ∀ i ∈ S, B i = A i)
    (h : ∀ i, B i - A i ∈ Submodule.span E (A '' S)) : B.det = A.det := by
  classical
  suffices hh : ∀ T : Finset n, ∀ B : Matrix n n E, (∀ i ∉ T, B i = A i) →
      (∀ i ∈ S, B i = A i) → (∀ i, B i - A i ∈ Submodule.span E (A '' S)) →
      B.det = A.det from hh Finset.univ B (by simp) hS h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro M he _ _
    rw [show M = A from Matrix.ext fun i j => congrFun (he i (by simp)) j]
  | @insert i T _ ih =>
    intro M he hf hr
    by_cases hi : i ∈ S
    · refine ih M (fun j hj => ?_) hf hr
      by_cases hji : j = i
      · exact hji ▸ hf i hi
      · exact he j (by simp [hj,hji])
    let M' := M.updateRow i (A i)
    have hfix : ∀ j ∈ S, M' j = A j := by
      intro j hj
      rw [show M' j = M j from updateRow_ne (fun h => hi (h ▸ hj)),hf j hj]
    have hdet : M'.det = A.det := by
      refine ih M' ?_ hfix ?_
      · intro j hj
        by_cases hji : j = i
        · subst j
          exact updateRow_self
        · exact (updateRow_ne hji).trans (he j (by simp [hji,hj]))
      · intro j
        by_cases hji : j = i
        · subst j
          rw [show M' i = A i from updateRow_self,sub_self]
          exact Submodule.zero_mem _
        · rw [show M' j = M j from updateRow_ne hji]
          exact hr j
    have hzero : (M'.updateRow i (M i - A i)).det = 0 := by
      apply det_update_mem M' S hi
      rw [Set.image_congr (show Set.EqOn M' A S from fun _ hj => hfix _ hj)]
      exact hr i
    have ht := M'.det_updateRow_add i (M i - A i) (A i)
    rw [sub_add_cancel,hzero,zero_add] at ht
    have hrhs : M'.updateRow i (A i) = M' := updateRow_idem _ _ _ _
    have hlhs : M'.updateRow i (M i) = M := by rw [show M' = _ from rfl,updateRow_idem,updateRow_eq_self]
    rw [hlhs,hrhs] at ht
    exact ht.trans hdet

#print axioms det_shear
end Varying

end UnitShear

-- IntegralBracket
section UnitIntegralBracket
/-! Contraction of an absolute regular determinant to an integral vertical Jacobian. -/
open Varying Set
namespace CubicUniform
noncomputable section

variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero k] [CharZero E]
variable {j m D : ℕ}

theorem GoodRow.kill {c : Fin 3 → k} {A : Abs E} (h : GoodRow c A) (r : Fin 3) :
    A (algebraMap k E (c r)) = 0 := by
  obtain ⟨β,hβ,hc⟩ := h
  rw [hβ,hc,map_zero]

theorem mixed_kills {c : Fin 3 → k} (δ : Fin j → Derivation k E E) (H : Fin m → Abs E)
    (h : ∀ i, GoodRow c (H i)) (l : Fin (j+m)) (r : Fin 3) :
    mixed δ H l (algebraMap k E (c r)) = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [mixed,Fin.append_left,Derivation.restrictScalars_apply,Derivation.map_algebraMap]
  · rw [mixed,Fin.append_right]
    exact (h i).kill r

theorem integral_bracket (test : LiftTests k E)
    {t : Fin j → E} (ht : IsTranscendenceBasis k t)
    {δ : Fin j → Derivation k E E} (hd : Dual k t δ)
    {c : Fin 3 → k} (H : Fin m → Abs E) (hH : ∀ i, GoodRow c (H i))
    (V : ValuationSubring E) (hv : ∀ z : k, algebraMap k E z ∈ V)
    (u : Fin (j+m) → E) (hu : ∀ i, u i ∈ V) :
    IntegralJac V (fun i => δ i) (bracket (mixed δ H) u) := by
  choose β hβ _ using hH
  choose v he using fun i => lift_on_list test ht hd V hv (β i) (H i) (hβ i) u hu
  let A : Matrix (Fin (j+m)) (Fin (j+m)) E := Matrix.of fun i b => mixed δ H i (u b)
  let S := range (Fin.castAdd m : Fin j → Fin (j+m))
  let B : Matrix (Fin (j+m)) (Fin (j+m)) E :=
    Matrix.of <| Fin.append (fun i => A (Fin.castAdd m i))
      (fun i => A (Fin.natAdd j i) + ∑ a, v i a • A (Fin.castAdd m a))
  have hb (i : Fin j) : B (Fin.castAdd m i) = A (Fin.castAdd m i) :=
    by funext b; simp only [B,Matrix.of_apply,Fin.append_left]
  have hh (i : Fin m) : B (Fin.natAdd j i) =
      A (Fin.natAdd j i) + ∑ a, v i a • A (Fin.castAdd m a) :=
    by funext b; simp only [B,Matrix.of_apply,Fin.append_right]
  have hdet : B.det = A.det := by
    apply det_shear A B S
    · rintro _ ⟨i,rfl⟩
      exact hb i
    · intro i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [hb,sub_self]
        exact Submodule.zero_mem _
      · rw [hh,add_sub_cancel_left]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_,⟨a,rfl⟩,rfl⟩)
  change IntegralJac V _ A.det
  rw [← hdet]
  apply remove_horizontal m B u hu
  · intro i b
    rw [hb]
    simp only [A,Matrix.of_apply,mixed,Fin.append_left,Derivation.restrictScalars_apply]
  · intro i b
    rw [hh]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      A,Matrix.of_apply,mixed,Fin.append_right,Fin.append_left,Derivation.restrictScalars_apply]
    exact he i b

/-- The local statement asks for an integral combination of ordinary determinants.
It refers only to absolute derivations killing the three parameters. -/
def IntegralForm (V : ValuationSubring E) (F : Fin D → Abs E) (g : E) : Prop :=
  ∀ P : E → Prop, P 0 → (∀ x y, P x → P y → P (x+y)) →
    (∀ a ∈ V, ∀ x, P x → P (a*x)) →
    (∀ y : Fin D → E, (∀ i, y i ∈ V) → P (bracket F y)) → P g

def Chart (B : Matrix3 D) (d : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin 3 → k) (n : k),
    AlgebraicIndependent ℚ (graphTuple u c) →
    (∑ a, (algebraMap k E (c a) + ∑ i, (B a i : E) * u i ^ d) ^ 3) = algebraMap k E n →
    ∀ V : ValuationSubring E, (∀ z : k, algebraMap k E z ∈ V) →
    ∀ F : Fin D → Abs E, (∀ i r, F i (algebraMap k E (c r)) = 0) →
    IntegralForm V F (bracket F u) ∧ ∀ i, IntegralForm V F (bracket F u * u i)

def LiftTheorem : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E],
    (⊤ : IntermediateField k E).FG → LiftTests k E

theorem Chart.geometry {B : Matrix3 D} {d : ℕ} (lift : LiftTheorem) (chart : Chart B d) :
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
  have hlocal (z : E) (hz : ∀ V : ValuationSubring E, (∀ r : k, algebraMap k E r ∈ V) →
      IntegralForm V F z) : AllRegular δ z := by
    intro V hv
    exact hz V hv _ IntegralJac.zero (fun _ _ => IntegralJac.add)
      (fun _ ha _ => IntegralJac.mul ha) (integral_bracket test ht hd H hH V hv)
  have reg := fun V hv => chart k E u c n hi he V hv F (mixed_kills δ H hH)
  exact ⟨_,hn,hlocal _ (fun V hv => (reg V hv).1),
    fun q => hlocal _ (fun V hv => (reg V hv).2 (a q))⟩

open WaringInput.UniformPoints.PointBounds

theorem sixth_of_charts (h : Lang) (lift : LiftTheorem)
    (hc : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧ ∃ B : Matrix3 (d*3-2), Chart B d) :
    CubicMoment := by
  refine sixth_of_geometry h fun N => ?_
  obtain ⟨d,hN,hd,B,hB⟩ := hc N
  exact ⟨d,hN,hd,B,hB.geometry lift⟩

#print axioms integral_bracket
#print axioms Chart.geometry
#print axioms sixth_of_charts
end
end CubicUniform

end UnitIntegralBracket

-- Sixth
section UnitSixth
namespace CubicUniform
open WaringInput

/-- The exponents can be taken as large as the analytic estimate requires. -/
def Charts : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ 2 ≤ d ∧ ∃ B : Matrix3 (d*3-2), Chart B d

theorem sixth_of_statement (announced : Statement) (lift : LiftTheorem)
    (charts : Charts) : CubicMoment :=
  sixth_of_charts announced.2.1 lift charts

#print axioms sixth_of_statement
#check @sixth_of_statement
#print CubicMoment
end CubicUniform

end UnitSixth

-- RowEstimate
section UnitRowEstimate
namespace RowEstimate
open Finset

theorem row (d a b c s z : ℚ) (hd : 3 ≤ d) (hb : a ≤ b) (hc : b ≤ c)
    (hs : a + b + (3*d-4)*c ≤ s) :
    -2 * min a (z/d) ≤ max (s - d*(a+b+c)) (s - d*c - 2*z) := by
  have h₁ : -2*a ≤ s - d*(a+b+c) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (hb.trans hc)),
      mul_nonneg (sub_nonneg.mpr (show 1 ≤ d by linarith)) (sub_nonneg.mpr hc)]
  have h₂ : (2*d-2)*a - 2*z ≤ s - d*c - 2*z := by
    nlinarith [mul_nonneg (show 0 ≤ 2*d-4 by linarith) (sub_nonneg.mpr (hb.trans hc))]
  rcases le_total a (z/d) with h|h
  · rw [min_eq_left h]
    exact h₁.trans (le_max_left _ _)
  · rw [min_eq_right h]
    apply le_trans _ (le_max_right _ _)
    apply le_trans _ h₂
    have hzero : d ≠ 0 := by linarith
    have he : d*(z/d) = z := by field_simp
    nlinarith [mul_nonneg (show 0 ≤ 2*d-2 by linarith) (sub_nonneg.mpr h)]

theorem aggregate {ι : Type*} [Fintype ι] (d H : ℚ) (w : ι → ℚ) (i j k : ι)
    (hc : (Fintype.card ι : ℚ) = 3*d+1) (hH : 0 < H) (hw : ∀ t, w t ≤ H)
    (hk : w k = 0) (hij : i ≠ j) :
    0 < 6*d*H - 2 * ∑ t, w t + w i + w j := by
  classical
  let f (t : ι) := H - w t
  have hn (t : ι) : 0 ≤ f t := sub_nonneg.mpr (hw t)
  have hs : ∑ t, f t = (3*d+1)*H - ∑ t, w t := by
    simp [f, sum_sub_distrib, hc]
  have hk' := single_le_sum (f := f) (fun t _ => hn t) (mem_univ k)
  have hp : f i + f j ≤ ∑ t, f t := by
    have h := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ {i,j}) (fun t _ _ => hn t)
    simpa [hij] using h
  unfold f at hk' hp hs
  rw [hk] at hk'
  linarith

theorem strict (d a b c s : ℚ) (hd : 3 ≤ d) (ha : 0 ≤ a) (hb : a ≤ b)
    (hc : 0 < c) (hs : a + b + (3*d-4)*c ≤ s) : 0 < s - d*c := by
  nlinarith [mul_pos (show 0 < 2*d-4 by linarith) hc]

#print axioms strict
#print axioms row
#print axioms aggregate
end RowEstimate

end UnitRowEstimate

-- GeneralCover
section UnitGeneralCover
/-! Rational weights, both parities. Separate the exponent q from the auxiliary exponent d. -/
open MvPolynomial Finset
open WaringInput.DynamicalSetting WaringInput.UniformBounds.GeneralPosition
open WaringInput.UniformPoints.PointBounds
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)

structure Data (q D : ℕ) where
  hq : 3 ≤ q
  w : Fin q → ℚ
  hw : ∀ i, w i ≠ 0
  mat : Fin q → Fin D → ℤ

variable {q D : ℕ}
def rowPoly (B : Data q D) (d : ℕ) (c : Root q) (i : Fin q) :
    MvPolynomial (Fin D) K :=
  C (c i : K) + ∑ j, C (B.mat i j : K) * X j ^ d

def fibreEq (B : Data q D) (d : ℕ) (c : Root q) (n : ℚ) :
    MvPolynomial (Fin D) K :=
  (∑ i, C (B.w i : K) * rowPoly B d c i ^ q) + C (-(n : K))

def fibre (B : Data q D) (d : ℕ) (c : Root q) (n : ℚ) : Set (Fin D → K) :=
  {x | eval x (fibreEq B d c n) = 0}

theorem degreeRow (B : Data q D) (d : ℕ) (c : Root q) (i : Fin q) :
    (rowPoly B d c i).totalDegree ≤ d := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add, totalDegree_X_pow, le_refl]

theorem degreeFibre (B : Data q D) (d : ℕ) (c : Root q) (n : ℚ) :
    (fibreEq B d c n).totalDegree ≤ q*d := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (degreeRow B d c i))
  · simp

theorem fibre_cut (B : Data q D) (d : ℕ) (c : Root q) (n : ℚ) :
    CutOutInWeight (q*d) (fibre B d c n) := by
  refine ⟨{fibreEq B d c n}, ?_, ?_⟩
  · simpa only [Set.mem_singleton_iff, forall_eq] using degreeFibre B d c n
  · ext x
    simp [fibre]

theorem rational_fibre (B : Data q D) (d : ℕ) (c : Root q) (n : ℚ) (u : Root D) :
    includeQ u ∈ fibre B d c n ↔ BLWaring.weightedForm q B.w (c + BLWaring.liftQ B.mat d u) = n := by
  change eval _ _ = 0 ↔ _
  rw [← Rat.cast_inj (α := K)]
  simp [BLWaring.weightedForm, BLWaring.liftQ, fibreEq, rowPoly, includeQ, map_sum, add_neg_eq_zero]

/-- Only a geometric assertion about pieces of a fixed bounded complexity remains. -/
def Exclusion (B : Data q D) (d b : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin D ⊕ Fin q) ℚ, g ≠ 0 ∧
    ∀ c n Z, exceptional b (fibre B d c n) Z →
      ∀ u v : Root D, includeQ u ∈ Z → includeQ v ∈ Z →
        eval (Sum.elim u c) g ≠ 0 → eval (Sum.elim v c) g ≠ 0 → u = v

theorem uniform_bound (h : Lang) (B : Data q D) (d : ℕ) (hD : D+2 = d*q)
    (he : Exclusion B d (ack 23 (q*d+1))) : BLWaring.UniformBound (BLWaring.weightedForm q B.w) B.mat d := by
  rw [Nat.mul_comm] at hD
  obtain ⟨g,hg,hsep⟩ := he
  refine ⟨g,hg,ack 23 (q*d+1),fun c n S hS => ?_⟩
  obtain ⟨𝒵,hcard,hcov,hz⟩ :=
    rational_cover h (by omega : D ≤ q*d) (by omega) (fibre_cut B d c n)
  apply separated_cover S 𝒵 includeQ _ hcard
  · exact fun u hu => hcov u ((rational_fibre B d c n u).mpr (hS u hu).1)
  · intro Z hZ u hu v hv huZ hvZ
    exact hsep c n Z (hz Z hZ) u v huZ hvZ (hS u hu).2 (hS v hv).2

theorem in_fibre {N : ℕ} {B : Data q N} {d : ℕ} {c : Root q} {n : ℚ}
    {W : Set (Fin N → K)} {L : Type} [Field L] [Algebra K L] {y : Fin N → L}
    (hy : Generic W y) (h : Irred (fibre B d c n) W) :
    aeval y (fibreEq B d c n) = 0 := by
  apply (hy _).mpr
  obtain ⟨T,hT⟩ := h.1
  intro z hz
  rw [hT] at hz
  exact hz.1


#print axioms uniform_bound

end
end DiagonalUniform

end UnitGeneralCover

-- GeneralEscape
section UnitGeneralEscape
/-!
Passing from the announced cover to one geometric problem about fields.
The family below contains no assumptions about rational points or their cardinalities.
-/
open MvPolynomial Filter
open WaringInput.DynamicalSetting WaringInput.BirationalTypes
open WaringInput.UniformBounds.GeneralPosition
open WaringInput.UniformPoints.PointBounds
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)

variable {q D : ℕ}

abbrev GraphPoly (q D : ℕ) := MvPolynomial (Fin D ⊕ Fin q) ℚ
abbrev Tests (q D : ℕ) := Finset {p : GraphPoly q D // p ≠ 0}

def specialize (c : Root q) (p : GraphPoly q D) : MvPolynomial (Fin D) K :=
  MvPolynomial.map (algebraMap ℚ K) (bind₁ (Sum.elim X (fun i => C (c i))) p)

theorem rational_specialize (u : Root D) (c : Root q) (p : GraphPoly q D) :
    eval (includeQ u) (specialize c p) = algebraMap ℚ K (eval (Sum.elim u c) p) := by
  rw [specialize,← show (⇑(algebraMap ℚ K) ∘ u) = includeQ u from rfl,← map_eval]
  congr 1
  change (aeval u) ((bind₁ _) p) = (aeval (Sum.elim u c)) p
  rw [aeval_bind₁]
  congr 2
  funext j
  cases j <;> simp

structure Piece (B : Data q D) (d b : ℕ) where
  c : Root q
  n : ℚ
  Z : Set (Fin D → K)
  hir : Irred (fibre B d c n) Z
  hcut : CutOutInWeight b Z
  hnt : Z.Nontrivial
  E : Type
  [field : Field E]
  [alg : Algebra K E]
  x : Fin D → E
  hx : Generic Z x

attribute [instance] Piece.field Piece.alg

variable {B : Data q D} {d b : ℕ}

def Piece.big (r : Piece B d b) : Prop :=
  GeneralType K (IntermediateField.adjoin K (Set.range r.x))

def Piece.avoids (r : Piece B d b) (p : GraphPoly q D) : Prop :=
  aeval r.x (specialize r.c p) ≠ 0

theorem Piece.equation (r : Piece B d b) :
    aeval r.x (fibreEq B d r.c r.n) = 0 := in_fibre r.hx r.hir

theorem Piece.big_dominates (r : Piece B d b) (h : r.big) : Dominates D r.Z :=
  r.hx.dominates r.hnt h

/-- The purely geometric residual theorem. No point-count hypotheses appear. -/
def Sweeping (B : Data q D) (d b : ℕ) : Prop :=
  ∀ r : Tests q D → Piece B d b,
    (∀ p : GraphPoly q D, p ≠ 0 → ∀ᶠ i in atTop, (r i).avoids p) → ∃ i, (r i).big

theorem escape_piece (he : ¬ Exclusion B d b) (i : Tests q D) :
    ∃ r : Piece B d b, (∀ p ∈ i, r.avoids p.val) ∧ ¬ r.big := by
  classical
  unfold Exclusion at he
  push Not at he
  let g : GraphPoly q D := ∏ p ∈ i, p.val
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.property
  obtain ⟨c,n,Z,hex,u,v,hu,hv,hgu,_,hne⟩ := he g hg
  obtain ⟨E,f,a,x,hx⟩ := generic_exists hex.1
  have hnt : Z.Nontrivial := ⟨_,hu,_,hv,fun h => hne (includeQ_injective h)⟩
  let r : Piece B d b := @Piece.mk q D B d b c n Z hex.1 hex.2.1 hnt E f a x hx
  refine ⟨r,?_,fun hh => hex.2.2 D (r.big_dominates hh)⟩
  intro p hp hzero
  have hval := (hx (specialize c p.val)).mp hzero _ hu
  rw [rational_specialize,map_eq_zero_iff _ (algebraMap ℚ K).injective] at hval
  have hprod : ∏ p ∈ i, eval (Sum.elim u c) p.val ≠ 0 := by
    simpa only [g,map_prod] using hgu
  exact Finset.prod_ne_zero_iff.mp hprod p hp hval

theorem Sweeping.exclusion (h : Sweeping B d b) : Exclusion B d b := by
  classical
  by_contra he
  choose r hr hn using fun i => escape_piece he i
  apply (show ¬ ∃ i, (r i).big from fun ⟨i,hi⟩ => hn i hi) (h r ?_)
  intro p hp
  let a : {p : GraphPoly q D // p ≠ 0} := ⟨p,hp⟩
  exact (eventually_ge_atTop ({a} : Tests q D)).mono fun i hi =>
    hr i a (Finset.singleton_subset_iff.mp hi)


#print axioms Sweeping.exclusion

end
end DiagonalUniform

end UnitGeneralEscape

-- GeneralFrames
section UnitGeneralFrames
/-! A sufficient collection of differential data for the cubic sixth moment. -/
open Filter WaringInput.BirationalTypes WaringInput.UniformPoints.PointBounds
open Varying MvPolynomial
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)


variable {q D d b : ℕ} {B : Data q D}

namespace Piece

variable (r : Piece B d b)

abbrev coordField := IntermediateField.adjoin K (Set.range r.x)

def coord (a : Fin D) : r.coordField := ⟨r.x a,IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩⟩

theorem generating : IntermediateField.adjoin K (Set.range r.coord) = ⊤ := by
  apply IntermediateField.lift_injective r.coordField
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  rfl

theorem fg : (⊤ : IntermediateField K r.coordField).FG := by
  rw [← r.generating]
  exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

theorem coord_generic : Generic r.Z r.coord := by
  intro p
  rw [← r.hx, ← map_eq_zero_iff r.coordField.val r.coordField.val.injective,comp_aeval_apply]
  rfl

theorem coord_avoids (p : GraphPoly q D) (h : r.avoids p) :
    aeval r.coord (specialize r.c p) ≠ 0 := by
  rw [← map_ne_zero_iff r.coordField.val r.coordField.val.injective,comp_aeval_apply]
  exact h

end Piece

variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)
abbrev Model (i : I) : Type := (r i).coordField

/-- A choice of basis indices that works in almost all the pieces. -/
def Framed {j : ℕ} (a : Fin j → Fin D)
    (δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)) : Prop :=
  ∀ᶠ i in (U : Filter I), IsTranscendenceBasis K ((r i).coord ∘ a) ∧
    (Matrix.of fun ℓ q => δ i ℓ ((r i).coord (a q))) = 1

def limitCoord (n : Fin D) : ProdK U (Model r) :=
  send U (Model r) fun i => (r i).coord n

/-- Testing every family of valuation rings is enough. -/
def testRegular {j : ℕ} (δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i))
    (g : ProdK U (Model r)) : Prop :=
  ∀ O : ∀ i, ValuationSubring (Model r i), Good (k := K) (Model r) O →
    IntegralJac (ringAt U (Model r) O) (vertical U (Model r) δ) g

theorem some_big {j : ℕ} {a : Fin j → Fin D}
    {δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)}
    (frame : Framed U r a δ) {g : ProdK U (Model r)} (hg : g ≠ 0)
    (h : testRegular U r δ g) (hz : ∀ q, testRegular U r δ (g * limitCoord U r (a q))) :
    ∃ i, (r i).big := by
  obtain ⟨w,rfl⟩ := onto U (Model r) g
  have h₁ := transfer_regular U (Model r) δ w h
  have h₂ : ∀ᶠ i in (U : Filter I), ∀ q, Regular (δ i) 1 (w i * (r i).coord (a q)) := by
    refine eventually_all.mpr fun q => transfer_regular U (Model r) δ
      (w * fun i => (r i).coord (a q)) ?_
    unfold Descends
    rw [map_mul]
    exact hz q
  obtain ⟨i,⟨ht,hd⟩,hwi,hr,hrz⟩ := (frame.and (((ne_iff U (Model r)).mp hg).and (h₁.and h₂))).exists
  exact ⟨i,(r i).fg,j,_,δ i,1,w i,ht,hd,one_pos,hwi,hr,hrz⟩

#print axioms some_big
end
end DiagonalUniform

end UnitGeneralFrames

-- GeneralGraph
section UnitGeneralGraph
/-! The limit graph really is the unrestricted affine graph over the rationals. -/
open Varying MvPolynomial Filter
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)

attribute [local instance] constAlg

variable {q D d b : ℕ} {B : Data q D}
variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)

abbrev ambient := ProdK U (Model r)
abbrev baseK := Constants U K
abbrev L := IntermediateField.adjoin (baseK U) (Set.range (limitCoord U r))
abbrev limitU := inner (baseK U) (limitCoord U r)
abbrev parameters (a : Fin q) := send U (fun _ => K) fun i => ((r i).c a : K)
abbrev level := send U (fun _ => K) fun i => ((r i).n : K)

def graphTuple {k E : Type} [Field k] [Field E] [Algebra k E]
    (u : Fin D → E) (c : Fin q → k) : Fin D ⊕ Fin q → E :=
  Sum.elim u (fun a => algebraMap k E (c a))

def polynomial (B : Data q D) (d : ℕ) : GraphPoly q D :=
  ∑ a, C (B.w a) * (X (Sum.inr a) + ∑ i, C (B.mat a i : ℚ) * X (Sum.inl i) ^ d) ^ q

theorem polynomial_eval {k E : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin q → k) :
    aeval (graphTuple u c) (polynomial B d) =
      ∑ a, (B.w a : E) * (algebraMap k E (c a) + ∑ i, (B.mat a i : E) * u i ^ d) ^ q := by
  simp [polynomial,graphTuple]

theorem Piece.eval_specialize (s : Piece B d b) (p : GraphPoly q D) :
    aeval s.coord (specialize s.c p) =
      aeval (graphTuple s.coord (includeQ s.c)) p := by
  rw [specialize,aeval_map_algebraMap,aeval_bind₁]
  congr 2
  funext a
  cases a <;> simp [graphTuple,includeQ]

theorem Piece.eval_polynomial (s : Piece B d b) :
    aeval s.coord (specialize s.c (polynomial B d)) =
      algebraMap K s.coordField (s.n : K) := by
  have he := in_fibre s.coord_generic s.hir
  rw [s.eval_specialize,polynomial_eval]
  simp only [fibreEq,rowPoly,map_add,map_sum,map_pow,map_mul,aeval_C,aeval_X,
    map_neg] at he
  rw [← sub_eq_add_neg,sub_eq_zero] at he
  simpa only [includeQ,map_intCast,map_ratCast] using he

theorem eval_graph (p : GraphPoly q D) :
    (L U r).val (aeval (graphTuple (limitU U r) (parameters U r)) p) =
      send U (Model r) (fun i => aeval (r i).coord (specialize (r i).c p)) := by
  have h (i : I) := (r i).eval_specialize p
  simp_rw [h]
  clear h
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C]
    exact DFunLike.congr_fun (RingHom.ext_rat
      ((L U r).val.toRingHom.comp (algebraMap ℚ (L U r)))
      ((send U (Model r)).comp (RingHom.pi fun i => algebraMap ℚ (Model r i)))) q
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rw [← map_add]
    rfl
  | mul_X p n hp =>
    simp only [map_mul,aeval_X,hp]
    cases n with
    | inl a =>
      change send U (Model r) _ * send U (Model r) (fun i => (r i).coord a) = _
      rw [← map_mul]
      rfl
    | inr a =>
      change send U (Model r) _ * send U (Model r) (fun i =>
        algebraMap K (Model r i) ((r i).c a : K)) = _
      rw [← map_mul]
      rfl

theorem graph_independent
    (h : ∀ p : GraphPoly q D, p ≠ 0 → ∀ᶠ i in (U : Filter I), (r i).avoids p) :
    AlgebraicIndependent ℚ (graphTuple (limitU U r) (parameters U r)) := by
  rw [algebraicIndependent_iff]
  intro p he
  by_contra hn
  rw [← map_eq_zero_iff (L U r).val (L U r).val.injective,eval_graph,zero_iff] at he
  obtain ⟨i,h1,h2⟩ := ((h p hn).and he).exists
  exact (r i).coord_avoids p h1 h2

theorem graph_equation :
    aeval (graphTuple (limitU U r) (parameters U r)) (polynomial B d) =
      algebraMap (baseK U) (L U r) (level U r) := by
  apply (L U r).val.injective
  refine (eval_graph U r (polynomial B d)).trans ?_
  simp_rw [Piece.eval_polynomial]
  rfl

#print axioms graph_independent
#print axioms graph_equation
end
end DiagonalUniform

end UnitGeneralGraph

-- GeneralReduction
section UnitGeneralReduction
/-! End-to-end reduction. The open input concerns valuations of a single generated field.
There are no varieties of bounded complexity, covers, limits or rational points in that input. -/
open Varying MvPolynomial Filter WaringInput.UniformPoints.PointBounds
namespace DiagonalUniform
noncomputable section
open CubicUniform (K Root includeQ includeQ_injective Generic generic_exists exceptional rational_cover separated_cover)

attribute [local instance] constAlg

variable {q D d b : ℕ} {B : Data q D}

def AllRegular {k E : Type} [Field k] [Field E] [Algebra k E] {j : ℕ}
    (δ : Fin j → Derivation k E E) (g : E) : Prop :=
  ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
    IntegralJac V (fun i => δ i) g

/-- Differential statement over arbitrary characteristic-zero fields. -/
def Geometry (B : Data q D) (d : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [CharZero k] [CharZero E] [Algebra k E]
    (u : Fin D → E) (c : Fin q → k) (n : k),
    IntermediateField.adjoin k (Set.range u) = ⊤ →
    AlgebraicIndependent ℚ (graphTuple u c) →
    (∑ a, (B.w a : E) * (algebraMap k E (c a) + ∑ i, (B.mat a i : E) * u i ^ d) ^ q) = algebraMap k E n →
    ∀ (j : ℕ) (a : Fin j → Fin D), IsTranscendenceBasis k (u ∘ a) →
    ∀ δ, Dual k (u ∘ a) δ → ∃ g : E,
      g ≠ 0 ∧ AllRegular δ g ∧ ∀ q, AllRegular δ (g * u (a q))

variable {I : Type} (U : Ultrafilter I) (r : I → Piece B d b)

theorem compatible_basis :
    ∃ j, ∃ a : Fin j → Fin D, IsTranscendenceBasis (baseK U) (limitU U r ∘ a) ∧
      ∀ᶠ i in (U : Filter I), IsTranscendenceBasis K ((r i).coord ∘ a) := by
  choose T hdeg hcut using fun i => (r i).hcut
  apply stable_rank U (Model r) (fun i => (r i).coord) T (b := b) _ (fun i => (r i).generating)
  intro i
  refine ⟨hdeg i,fun p => ?_⟩
  rw [(r i).coord_generic p,hcut i]
  rfl

theorem pass_down {j : ℕ}
    {d₀ : Fin j → Derivation (baseK U) (L U r) (L U r)}
    {δ : ∀ i, Fin j → Derivation K (Model r i) (Model r i)}
    (h : ∀ a (x : L U r), (L U r).val (d₀ a x) = vertical U (Model r) δ a ((L U r).val x))
    {w : L U r} (hw : AllRegular d₀ w) :
    testRegular U r δ ((L U r).val w) := by
  intro O hO
  apply send_integral (L U r).val.toRingHom h
  apply hw
  intro c
  apply ValuationSubring.mem_comap.mpr
  exact constants_integral U (Model r) O K (Eventually.of_forall hO) c

theorem Geometry.some_big (api : BasisTools) (hg : Geometry B d)
    (h : ∀ p : GraphPoly q D, p ≠ 0 → ∀ᶠ i in (U : Filter I), (r i).avoids p) :
    ∃ i, (r i).big := by
  obtain ⟨j,a,hb,hbi⟩ := compatible_basis U r
  obtain ⟨d₀,hd⟩ := api.dual hb
  obtain ⟨δ,hd'⟩ := duals_along U (Model r) api (fun i => (r i).coord ∘ a) hbi
  have he := vertical_agrees U (Model r) api (L U r) hb hd
    (fun i => (r i).coord ∘ a) (fun _ => rfl) δ (hd'.mono fun _ hi => hi.2)
  have hf := graph_equation U r
  rw [polynomial_eval] at hf
  obtain ⟨g,hg',hr,hs⟩ := hg (baseK U) (L U r) (limitU U r) (parameters U r) (level U r)
    (inner_gen _ _) (graph_independent U r h) hf j a hb d₀ hd
  refine DiagonalUniform.some_big U r (a := a) (δ := δ) hd'
      ((map_ne_zero_iff (L U r).val (L U r).val.injective).mpr hg')
      (pass_down U r he hr) ?_
  intro q
  have hq := pass_down U r he (hs q)
  rw [map_mul] at hq
  exact hq

theorem Geometry.sweeping (hg : Geometry B d) (b : ℕ) : Sweeping B d b := by
  intro r h
  exact hg.some_big (Ultrafilter.of atTop) r basic_tools
    fun p hp => (h p hp).filter_mono (Ultrafilter.of_le atTop)

/-- The covering statement and the characteristic-zero differential assertion suffice. -/

theorem uniform_of_geometry (h : Lang) (hg : Geometry B d) (hD : D+2 = d*q) :
    BLWaring.UniformBound (BLWaring.weightedForm q B.w) B.mat d :=
  uniform_bound h B d hD (hg.sweeping _).exclusion

#print axioms uniform_of_geometry

end
end DiagonalUniform

end UnitGeneralReduction
