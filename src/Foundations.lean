import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

-- BLWaring.Prelude
section UnitPrelude
/-!
# Imports shared by the whole development

Only algebra and combinatorics from Mathlib are used: no analysis and no algebraic geometry.
-/

end UnitPrelude

-- BLWaring.Translates
section UnitTranslates
/-!
# Integral translates: the double count

This is the combinatorial core of Lemma 4.1 of the paper.  A set `X` of solutions of `F x = n` is
lifted along `x = c + L u`.  If every `x` in `X` has many good lifts `u`, and every translate `c`
carries at most `C₀` good lifts, then `X` is small.

Nothing is assumed about `F` or `L`; they are arbitrary functions, and `F` may take values in any
type.  With values in `ℚ` this serves a single equation, and with values in `Fin t → ℚ` it serves a
system of `t` equations.
-/

open Finset

namespace BLWaring

variable {V W R : Type*} [AddCommGroup V] [DecidableEq R]

/-- **Integral translates.**  Let `X` be a finite set of solutions of `F x = n`, let `Ubox` be a
finite set of lifting vectors, and let `Cbox` be a finite set containing every translate
`x - L u`.  Suppose that at least half of the `u` in `Ubox` are good for each `x` in `X`, and that
each translate `c` in `Cbox` has at most `C₀` good `u` with `F (c + L u) = n`.  Then
`#X * #Ubox ≤ 2 * C₀ * #Cbox`. -/
theorem translates_count
    (L : W → V) (F : V → R) (n : R)
    (X : Finset V) (Ubox : Finset W) (Cbox : Finset V)
    (good : V → W → Prop) [∀ c u, Decidable (good c u)] (C₀ : ℕ)
    (hX : ∀ x ∈ X, F x = n)
    (hC : ∀ x ∈ X, ∀ u ∈ Ubox, x - L u ∈ Cbox)
    (hgood : ∀ x ∈ X, #Ubox ≤ 2 * #{u ∈ Ubox | good (x - L u) u})
    (hunif : ∀ c ∈ Cbox, #{u ∈ Ubox | F (c + L u) = n ∧ good c u} ≤ C₀) :
    #X * #Ubox ≤ 2 * C₀ * #Cbox := by
  classical
  -- the good pairs `(x, u)`, and the good pairs `(c, u)`
  let S : Finset (V × W) := {p ∈ X ×ˢ Ubox | good (p.1 - L p.2) p.2}
  let T : Finset (V × W) := {p ∈ Cbox ×ˢ Ubox | F (p.1 + L p.2) = n ∧ good p.1 p.2}
  -- each `x` contributes at least `#Ubox / 2` pairs
  have hS : #X * #Ubox ≤ 2 * #S := by
    have h1 : #S = ∑ x ∈ X, #{u ∈ Ubox | good (x - L u) u} := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.mul_sum]
    calc #X * #Ubox = ∑ _x ∈ X, #Ubox := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ X, 2 * #{u ∈ Ubox | good (x - L u) u} := Finset.sum_le_sum hgood
  -- each translate `c` carries at most `C₀` pairs
  have hT : #T ≤ C₀ * #Cbox := by
    have h1 : #T = ∑ c ∈ Cbox, #{u ∈ Ubox | F (c + L u) = n ∧ good c u} := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    calc ∑ c ∈ Cbox, #{u ∈ Ubox | F (c + L u) = n ∧ good c u} ≤ ∑ _c ∈ Cbox, C₀ :=
          Finset.sum_le_sum hunif
      _ = C₀ * #Cbox := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- `(x, u) ↦ (x - L u, u)` embeds the first set of pairs in the second
  have hST : #S ≤ #T := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 - L p.2, p.2)) ?_ ?_
    · rintro ⟨x, u⟩ hp
      simp only [S, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨hx, hu⟩, hg⟩ := hp
      simp only [T, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
      refine ⟨⟨hC x hx u hu, hu⟩, ?_, hg⟩
      rw [sub_add_cancel]
      exact hX x hx
    · rintro ⟨x, u⟩ _ ⟨x', u'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have hxx : x = x' := sub_left_injective h1
      rw [hxx]
  calc #X * #Ubox ≤ 2 * #S := hS
    _ ≤ 2 * #T := Nat.mul_le_mul_left 2 hST
    _ ≤ 2 * (C₀ * #Cbox) := Nat.mul_le_mul_left 2 hT
    _ = 2 * C₀ * #Cbox := by ring

end BLWaring

end UnitTranslates

-- BLWaring.Block
section UnitBlock
/-!
# The block lemma (Lemma 4.1 of the paper)

Let `F` be a function on `ι`-tuples and let `L(u)_i = ∑ h, B i h * u_h ^ d` be the lifting map in
`D` new variables.  The geometric part of the paper (Propositions 2.1 and 3.1, which rest on the
weak Bombieri–Lang conjecture) yields a nonzero polynomial `g` and a constant `C₀` such that every
variety `F (c + L u) = n` has at most `C₀` rational points `u` with `g (u, c) ≠ 0`.  This is
recorded here as the hypothesis `UniformBound`.

From it we deduce, by the Schwartz–Zippel lemma and the double count over integral translates,
that there is a nonzero polynomial `H` with
`#{x ∈ [-Q^d, Q^d]^ι : F x = n, H x ≠ 0} * Q^D ≤ C * (Q^d)^(#ι)`,
and hence at most `C * Q^e` such solutions when `D + e = d * #ι`.  The paper has `e = 2`.

The function `F` may take values in any type.  With values in `ℚ` it is a single equation, as in
the paper.  With values in `Fin t → ℚ` it is a system of `t` equations.
-/

open Finset MvPolynomial

namespace BLWaring

/-- Cast an integer vector to a rational vector. -/
def castVec {α : Type*} (v : α → ℤ) : α → ℚ := fun i => (v i : ℚ)

theorem castVec_injective {α : Type*} : Function.Injective (castVec : (α → ℤ) → α → ℚ) := by
  intro v w h
  funext i
  have h1 : ((v i : ℤ) : ℚ) = (w i : ℚ) := congrFun h i
  exact_mod_cast h1

theorem castVec_add {α : Type*} (v w : α → ℤ) : castVec (v + w) = castVec v + castVec w := by
  funext i
  simp [castVec]

theorem castVec_sub {α : Type*} (v w : α → ℤ) : castVec (v - w) = castVec v - castVec w := by
  funext i
  simp [castVec]

section boxes

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The integer box `[-P, P]^ι`. -/
def box (P : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(P : ℤ)) P

theorem card_box (P : ℕ) : #(box ι P) = (2 * P + 1) ^ Fintype.card ι := by
  have h : ((P : ℤ) + 1 - -(P : ℤ)).toNat = 2 * P + 1 := by omega
  unfold box
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, h, Finset.card_univ]

variable {ι} in
theorem mem_box {P : ℕ} {x : ι → ℤ} : x ∈ box ι P ↔ ∀ i, -(P : ℤ) ≤ x i ∧ x i ≤ P := by
  simp [box, Fintype.mem_piFinset]

end boxes

/-- The box `[1, Q]^D` of lifting vectors. -/
def liftBox (D Q : ℕ) : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) Q

theorem card_liftBox (D Q : ℕ) : #(liftBox D Q) = Q ^ D := by
  simp [liftBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const]

theorem mem_liftBox {D Q : ℕ} {u : Fin D → ℤ} : u ∈ liftBox D Q ↔ ∀ h, 1 ≤ u h ∧ u h ≤ Q := by
  simp [liftBox, Fintype.mem_piFinset]

section lift

variable {ι : Type*} {D : ℕ}

/-- The lifting map on integer vectors: `L(u)_i = ∑ h, B i h * u_h ^ d`. -/
def liftZ (B : ι → Fin D → ℤ) (d : ℕ) (u : Fin D → ℤ) : ι → ℤ := fun i => ∑ h, B i h * u h ^ d

/-- The lifting map on rational vectors. -/
def liftQ (B : ι → Fin D → ℤ) (d : ℕ) (u : Fin D → ℚ) : ι → ℚ :=
  fun i => ∑ h, (B i h : ℚ) * u h ^ d

theorem castVec_liftZ (B : ι → Fin D → ℤ) (d : ℕ) (u : Fin D → ℤ) :
    castVec (liftZ B d u) = liftQ B d (castVec u) := by
  funext i
  simp [castVec, liftZ, liftQ]

end lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}

/-- The sum of the absolute values of the entries of `B`. -/
def matNorm (B : ι → Fin D → ℤ) : ℕ := ∑ i, ∑ h, (B i h).natAbs

omit [DecidableEq ι] in
theorem abs_liftZ_le (B : ι → Fin D → ℤ) (d Q : ℕ) (u : Fin D → ℤ) (hu : u ∈ liftBox D Q)
    (i : ι) : |liftZ B d u i| ≤ (matNorm B : ℤ) * (Q : ℤ) ^ d := by
  have hu' := mem_liftBox.mp hu
  have hterm : ∀ h, |B i h * u h ^ d| ≤ |B i h| * (Q : ℤ) ^ d := by
    intro h
    have h0 : 0 ≤ u h := by linarith [(hu' h).1]
    have h1 : |u h ^ d| ≤ (Q : ℤ) ^ d := by
      rw [abs_pow, abs_of_nonneg h0]
      exact pow_le_pow_left₀ h0 (hu' h).2 d
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hnorm : (matNorm B : ℤ) = ∑ j, ∑ h, |B j h| := by
    simp [matNorm]
  have hrow : (∑ h, |B i h|) ≤ (matNorm B : ℤ) := by
    rw [hnorm]
    exact Finset.single_le_sum (f := fun j => ∑ h, |B j h|)
      (fun j _ => Finset.sum_nonneg fun h _ => abs_nonneg _) (Finset.mem_univ i)
  calc |liftZ B d u i| = |∑ h, B i h * u h ^ d| := rfl
    _ ≤ ∑ h, |B i h * u h ^ d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, |B i h| * (Q : ℤ) ^ d := Finset.sum_le_sum fun h _ => hterm h
    _ = (∑ h, |B i h|) * (Q : ℤ) ^ d := by rw [Finset.sum_mul]
    _ ≤ (matNorm B : ℤ) * (Q : ℤ) ^ d := mul_le_mul_of_nonneg_right hrow (by positivity)

/-- **Elementary form of the uniformity statement** (Propositions 2.1 and 3.1 of the paper) for
the family of varieties `F (c + L u) = n`.  There are a nonzero polynomial `g` in the variables
`(u, c)` and a constant `C₀` such that, for every rational translate `c` and every value `n`, at
most `C₀` rational points `u` satisfy `F (c + L u) = n` and `g (u, c) ≠ 0`.

In the paper this is deduced from the weak Bombieri–Lang conjecture.  It is a hypothesis here. -/
def UniformBound {R : Type*} (F : (ι → ℚ) → R) (B : ι → Fin D → ℤ) (d : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin D ⊕ ι) ℚ, g ≠ 0 ∧ ∃ C₀ : ℕ,
    ∀ (c : ι → ℚ) (n : R) (S : Finset (Fin D → ℚ)),
      (∀ u ∈ S, F (c + liftQ B d u) = n ∧ eval (Sum.elim u c) g ≠ 0) → #S ≤ C₀

/-- The polynomial `g (u, x - L u)` in the variables `(u, x)`. -/
noncomputable def substPoly (B : ι → Fin D → ℤ) (d : ℕ) (g : MvPolynomial (Fin D ⊕ ι) ℚ) :
    MvPolynomial (Fin D ⊕ ι) ℚ :=
  bind₁ (Sum.elim (fun h => X (Sum.inl h))
    (fun i => X (Sum.inr i) - ∑ h, C (B i h : ℚ) * X (Sum.inl h) ^ d)) g

omit [Fintype ι] [DecidableEq ι] in
theorem eval_substPoly (B : ι → Fin D → ℤ) (d : ℕ) (g : MvPolynomial (Fin D ⊕ ι) ℚ)
    (u : Fin D → ℚ) (x : ι → ℚ) :
    eval (Sum.elim u x) (substPoly B d g) = eval (Sum.elim u (x - liftQ B d u)) g := by
  have h1 : eval (Sum.elim u x) (substPoly B d g)
      = eval (fun j => eval (Sum.elim u x) ((Sum.elim (fun h => X (Sum.inl h))
          (fun i => X (Sum.inr i) - ∑ h, C (B i h : ℚ) * X (Sum.inl h) ^ d) :
            Fin D ⊕ ι → MvPolynomial (Fin D ⊕ ι) ℚ) j)) g := by
    change aeval (Sum.elim u x) (bind₁ _ g) = aeval _ g
    rw [aeval_bind₁]
    rfl
  have hfun : (fun j => eval (Sum.elim u x) ((Sum.elim (fun h => X (Sum.inl h))
          (fun i => X (Sum.inr i) - ∑ h, C (B i h : ℚ) * X (Sum.inl h) ^ d) :
            Fin D ⊕ ι → MvPolynomial (Fin D ⊕ ι) ℚ) j)) = Sum.elim u (x - liftQ B d u) := by
    funext j
    rcases j with h | i
    · simp
    · simp [liftQ]
  rw [h1, hfun]

omit [Fintype ι] [DecidableEq ι] in
theorem substPoly_ne_zero (B : ι → Fin D → ℤ) (d : ℕ) {g : MvPolynomial (Fin D ⊕ ι) ℚ}
    (hg : g ≠ 0) : substPoly B d g ≠ 0 := by
  have : Infinite ℚ := Infinite.of_injective ((↑) : ℕ → ℚ) Nat.cast_injective
  intro h0
  apply hg
  apply MvPolynomial.funext
  intro pt
  have h := eval_substPoly B d g (pt ∘ Sum.inl) (pt ∘ Sum.inr + liftQ B d (pt ∘ Sum.inl))
  rw [h0, map_zero, add_sub_cancel_right, Sum.elim_comp_inl_inr] at h
  rw [map_zero]
  exact h.symm

/-- Evaluating first in the second block of variables and then in the first is the same as
evaluating in all the variables at once. -/
theorem eval_map_eval_sumAlgEquiv {σ τ : Type*} (u : σ → ℚ) (x : τ → ℚ)
    (p : MvPolynomial (σ ⊕ τ) ℚ) :
    eval u (map (eval x) (sumAlgEquiv ℚ σ τ p)) = eval (Sum.elim u x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with s | t <;> simp [hp]

/-- **The block lemma** (Lemma 4.1 of the paper), from the uniform bound.  There is a nonzero
polynomial `H` such that the solutions `x` of `F x = n` in the box `[-Q^d, Q^d]^ι` with `H x ≠ 0`
number at most `C * (Q^d)^(#ι) / Q^D`, uniformly in `n` and `Q`. -/
theorem block_bound {R : Type*} [DecidableEq R] (F : (ι → ℚ) → R) (B : ι → Fin D → ℤ) (d : ℕ)
    (hUB : UniformBound F B d) :
    ∃ H : MvPolynomial ι ℚ, H ≠ 0 ∧ ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → ∀ n : R,
      #{x ∈ box ι (Q ^ d) | F (castVec x) = n ∧ eval (castVec x) H ≠ 0} * Q ^ D
        ≤ C * (Q ^ d) ^ Fintype.card ι := by
  classical
  obtain ⟨g, hg, C₀, hC₀⟩ := hUB
  -- `g (u, x - L u)`, viewed as a polynomial in `u` whose coefficients are polynomials in `x`
  obtain ⟨G', hG'def⟩ : ∃ G : MvPolynomial (Fin D) (MvPolynomial ι ℚ),
      G = sumAlgEquiv ℚ (Fin D) ι (substPoly B d g) := ⟨_, rfl⟩
  have hG' : G' ≠ 0 := by
    rw [hG'def]
    exact (map_ne_zero_iff _ (sumAlgEquiv ℚ (Fin D) ι).injective).mpr (substPoly_ne_zero B d hg)
  -- `H` is any nonzero coefficient
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hG'
  refine ⟨G'.coeff μ, hμ, ?_⟩
  obtain ⟨β, hβ⟩ : ∃ b : ℕ, b = G'.totalDegree := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ m : ℕ, m = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ m : ℕ, m = matNorm B := ⟨_, rfl⟩
  rw [← hκ]
  refine ⟨2 * C₀ * (2 * Λ + 3) ^ κ + 3 ^ κ * (2 * β) ^ D, ?_⟩
  intro Q hQ n
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (ι → ℤ),
      X = {x ∈ box ι (Q ^ d) | F (castVec x) = n ∧ eval (castVec x) (G'.coeff μ) ≠ 0} := ⟨_, rfl⟩
  rw [← hXdef]
  have hQd : 1 ≤ Q ^ d := Nat.one_le_pow _ _ hQ
  have hQpos : 0 < Q := hQ
  by_cases hQβ : 2 * β ≤ Q
  · -- the main case: `Q` is at least twice the degree in `u`
    have key : #X * #(liftBox D Q) ≤ 2 * C₀ * #(box ι (Q ^ d + Λ * Q ^ d)) := by
      refine translates_count (liftZ B d) (fun x => F (castVec x)) n X (liftBox D Q)
        (box ι (Q ^ d + Λ * Q ^ d))
        (fun c u => eval (Sum.elim (castVec u) (castVec c)) g ≠ 0) C₀ ?_ ?_ ?_ ?_
      · -- the elements of `X` are solutions
        intro x hx
        rw [hXdef] at hx
        exact (Finset.mem_filter.mp hx).2.1
      · -- the translates lie in a box of comparable size
        intro x hx u hu
        rw [hXdef] at hx
        have hxb := mem_box.mp (Finset.mem_filter.mp hx).1
        rw [mem_box]
        intro i
        have hL := abs_le.mp (abs_liftZ_le B d Q u hu i)
        have hxi := hxb i
        rw [← hΛ] at hL
        simp only [Pi.sub_apply]
        push_cast at hxi hL ⊢
        constructor <;> linarith [hL.1, hL.2, hxi.1, hxi.2]
      · -- Schwartz–Zippel: at least half of the lifts of `x` are good
        intro x hx
        rw [hXdef] at hx
        have hxH : eval (castVec x) (G'.coeff μ) ≠ 0 := (Finset.mem_filter.mp hx).2.2
        obtain ⟨Gx, hGx⟩ : ∃ p : MvPolynomial (Fin D) ℚ, p = map (eval (castVec x)) G' :=
          ⟨_, rfl⟩
        have hGx0 : Gx ≠ 0 := by
          intro h0
          apply hxH
          have hc : Gx.coeff μ = eval (castVec x) (G'.coeff μ) := by
            rw [hGx]
            exact coeff_map _ _ _
          rw [← hc, h0]
          rfl
        have hdeg : Gx.totalDegree ≤ β := by
          rw [hGx, hβ]
          exact Finset.sup_mono (support_map_subset _ _)
        obtain ⟨SQ, hSQ⟩ : ∃ S : Finset ℚ, S = (Finset.Icc (1 : ℤ) Q).image (Int.cast : ℤ → ℚ) :=
          ⟨_, rfl⟩
        have hSQcard : #SQ = Q := by
          rw [hSQ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
          omega
        obtain ⟨PQ, hPQ⟩ : ∃ T : Finset (Fin D → ℚ), T = Fintype.piFinset fun _ : Fin D => SQ :=
          ⟨_, rfl⟩
        have hPQcard : #PQ = Q ^ D := by
          rw [hPQ, Fintype.card_piFinset, Finset.prod_const, hSQcard, Finset.card_univ,
            Fintype.card_fin]
        have hPQimage : PQ = (liftBox D Q).image castVec := by
          rw [hPQ, hSQ]
          exact Fintype.piFinset_image (fun _ : Fin D => (Int.cast : ℤ → ℚ))
            (fun _ : Fin D => Finset.Icc (1 : ℤ) Q)
        -- the zeros of `Gx` in the box are few
        have hSZ := schwartz_zippel_totalDegree hGx0 SQ
        rw [← hPQ, hSQcard] at hSZ
        have hZ : #{f ∈ PQ | eval f Gx = 0} * Q ≤ β * Q ^ D := by
          have hQq : (0 : ℚ≥0) < (Q : ℚ≥0) := by exact_mod_cast hQpos
          have h1 : (#{f ∈ PQ | eval f Gx = 0} : ℚ≥0) * (Q : ℚ≥0)
              ≤ (Gx.totalDegree : ℚ≥0) * (Q : ℚ≥0) ^ D := by
            rwa [div_le_div_iff₀ (pow_pos hQq D) hQq] at hSZ
          have h2 : #{f ∈ PQ | eval f Gx = 0} * Q ≤ Gx.totalDegree * Q ^ D := by
            exact_mod_cast h1
          exact h2.trans (Nat.mul_le_mul_right _ hdeg)
        have hsplit : #{f ∈ PQ | eval f Gx = 0} + #{f ∈ PQ | ¬ eval f Gx = 0} = Q ^ D := by
          rw [Finset.card_filter_add_card_filter_not, hPQcard]
        -- the good lifts are the nonzeros of `Gx`
        have hgoodset : #{u ∈ liftBox D Q |
              eval (Sum.elim (castVec u) (castVec (x - liftZ B d u))) g ≠ 0}
            = #{f ∈ PQ | ¬ eval f Gx = 0} := by
          rw [hPQimage, Finset.filter_image, Finset.card_image_of_injective _ castVec_injective]
          congr 1
          refine Finset.filter_congr fun u _ => ?_
          rw [hGx, hG'def, eval_map_eval_sumAlgEquiv, eval_substPoly, castVec_sub, castVec_liftZ]
        rw [hgoodset, card_liftBox]
        have h3 : 2 * #{f ∈ PQ | eval f Gx = 0} * Q ≤ Q ^ D * Q := by
          calc 2 * #{f ∈ PQ | eval f Gx = 0} * Q = 2 * (#{f ∈ PQ | eval f Gx = 0} * Q) := by ring
            _ ≤ 2 * (β * Q ^ D) := Nat.mul_le_mul_left 2 hZ
            _ = 2 * β * Q ^ D := by ring
            _ ≤ Q * Q ^ D := Nat.mul_le_mul_right _ hQβ
            _ = Q ^ D * Q := by ring
        have h4 : 2 * #{f ∈ PQ | eval f Gx = 0} ≤ Q ^ D := Nat.le_of_mul_le_mul_right h3 hQpos
        omega
      · -- the uniform bound, applied to the integral lifts of a translate `c`
        intro c _
        have hmem : ∀ û ∈ ({u ∈ liftBox D Q | F (castVec (c + liftZ B d u)) = n ∧
            eval (Sum.elim (castVec u) (castVec c)) g ≠ 0}).image castVec,
            F (castVec c + liftQ B d û) = n ∧ eval (Sum.elim û (castVec c)) g ≠ 0 := by
          intro û hû
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hû
          obtain ⟨_, hF, hgne⟩ := Finset.mem_filter.mp hu
          refine ⟨?_, hgne⟩
          rw [← castVec_liftZ, ← castVec_add]
          exact hF
        have h := hC₀ (castVec c) n _ hmem
        rwa [Finset.card_image_of_injective _ castVec_injective] at h
    rw [card_liftBox, card_box, ← hκ] at key
    have hbox : (2 * (Q ^ d + Λ * Q ^ d) + 1) ^ κ ≤ (2 * Λ + 3) ^ κ * (Q ^ d) ^ κ := by
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      nlinarith [hQd]
    calc #X * Q ^ D ≤ 2 * C₀ * (2 * (Q ^ d + Λ * Q ^ d) + 1) ^ κ := key
      _ ≤ 2 * C₀ * ((2 * Λ + 3) ^ κ * (Q ^ d) ^ κ) := Nat.mul_le_mul_left _ hbox
      _ = 2 * C₀ * (2 * Λ + 3) ^ κ * (Q ^ d) ^ κ := by ring
      _ ≤ (2 * C₀ * (2 * Λ + 3) ^ κ + 3 ^ κ * (2 * β) ^ D) * (Q ^ d) ^ κ :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · -- the remaining range of `Q` is bounded, and the trivial bound suffices
    have hQlt : Q ≤ 2 * β := by omega
    have h1 : #X ≤ (3 * Q ^ d) ^ κ := by
      calc #X ≤ #(box ι (Q ^ d)) := by
            rw [hXdef]
            exact Finset.card_filter_le _ _
        _ = (2 * Q ^ d + 1) ^ κ := by rw [card_box, ← hκ]
        _ ≤ (3 * Q ^ d) ^ κ := Nat.pow_le_pow_left (by omega) κ
    have h2 : Q ^ D ≤ (2 * β) ^ D := Nat.pow_le_pow_left hQlt D
    calc #X * Q ^ D ≤ (3 * Q ^ d) ^ κ * (2 * β) ^ D := Nat.mul_le_mul h1 h2
      _ = 3 ^ κ * (2 * β) ^ D * (Q ^ d) ^ κ := by
          rw [mul_pow]
          ring
      _ ≤ (2 * C₀ * (2 * Λ + 3) ^ κ + 3 ^ κ * (2 * β) ^ D) * (Q ^ d) ^ κ :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- **The block lemma with `D + e = d * #ι`.**  The solutions of `F x = n` in the box
`[-Q^d, Q^d]^ι` with `H x ≠ 0` number at most `C * Q^e`.  With `P = Q^d` this is the bound
`P^(e/d)`.  Lemma 4.1 of the paper is the case `e = 2`. -/
theorem block_bound_pow {R : Type*} [DecidableEq R] (F : (ι → ℚ) → R) (B : ι → Fin D → ℤ)
    (d e : ℕ) (hD : D + e = d * Fintype.card ι) (hUB : UniformBound F B d) :
    ∃ H : MvPolynomial ι ℚ, H ≠ 0 ∧ ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → ∀ n : R,
      #{x ∈ box ι (Q ^ d) | F (castVec x) = n ∧ eval (castVec x) H ≠ 0} ≤ C * Q ^ e := by
  obtain ⟨H, hH, C, hC⟩ := block_bound F B d hUB
  refine ⟨H, hH, C, fun Q hQ n => ?_⟩
  have h := hC Q hQ n
  have hpow : (Q ^ d) ^ Fintype.card ι = Q ^ e * Q ^ D := by
    rw [← pow_mul, ← hD, pow_add, mul_comm]
  rw [hpow, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hQ D)

end BLWaring

end UnitBlock

-- BLWaring.Critical
section UnitCritical
/-!
# From blocks to the critical moment (Theorem 4.3 of the paper)

The variables are indexed by a finite type `α`, and a family `𝒥` of blocks `J ⊆ α` is given.
Suppose that for each block the equation splits as `F z = F_J (z restricted to J) + (a function of
the other coordinates)`, and that each block equation `F_J x = m` has at most `N` solutions in the
box on which a polynomial `H_J` does not vanish.  Then the solutions of `F z = n` in the box are
at most `#𝒥 * N * (3P)^k`, apart from those on the exceptional set where every `H_J` vanishes.
Here `k` is the number of coordinates outside a block.
-/

open Finset MvPolynomial

namespace BLWaring

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Restriction of an integer vector to a block of coordinates. -/
def restr (J : Finset α) (z : α → ℤ) : J → ℤ := fun i => z i

/-- Restriction of an integer vector to the complement of a block. -/
def restrC (J : Finset α) (z : α → ℤ) : {i // i ∉ J} → ℤ := fun i => z i

omit [Fintype α] in
theorem eq_of_restr_eq (J : Finset α) {z z' : α → ℤ} (h1 : restr J z = restr J z')
    (h2 : restrC J z = restrC J z') : z = z' := by
  funext i
  by_cases hi : i ∈ J
  · exact congrFun h1 ⟨i, hi⟩
  · exact congrFun h2 ⟨i, hi⟩

theorem restr_mem_box (J : Finset α) {P : ℕ} {z : α → ℤ} (hz : z ∈ box α P) :
    restr J z ∈ box J P := by
  rw [mem_box] at hz ⊢
  intro i
  exact hz i

theorem restrC_mem_box (J : Finset α) {P : ℕ} {z : α → ℤ} (hz : z ∈ box α P) :
    restrC J z ∈ box {i // i ∉ J} P := by
  rw [mem_box] at hz ⊢
  intro i
  exact hz i

/-- **One block.**  The solutions of `F z = n` in the box at which the polynomial of the block `J`
does not vanish are at most `N` times the number of choices of the coordinates outside `J`. -/
theorem block_fibre_bound
    (F : (α → ℚ) → ℚ) (J : Finset α)
    (FJ : (J → ℚ) → ℚ) (Rst : ({i // i ∉ J} → ℤ) → ℚ)
    (hsplit : ∀ z : α → ℤ, F (castVec z) = FJ (castVec (restr J z)) + Rst (restrC J z))
    (H : MvPolynomial J ℚ) (P N : ℕ)
    (hblock : ∀ m : ℚ, #{x ∈ box J P | FJ (castVec x) = m ∧ eval (castVec x) H ≠ 0} ≤ N)
    (n : ℚ) :
    #{z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) H ≠ 0}
      ≤ N * (2 * P + 1) ^ Fintype.card {i // i ∉ J} := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (α → ℤ),
      S = {z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) H ≠ 0} := ⟨_, rfl⟩
  rw [← hS]
  have himg : #(S.image (restrC J)) ≤ (2 * P + 1) ^ Fintype.card {i // i ∉ J} := by
    rw [← card_box {i // i ∉ J} P]
    apply Finset.card_le_card
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
    rw [hS] at hz
    exact restrC_mem_box J (Finset.mem_filter.mp hz).1
  have hfib : ∀ b ∈ S.image (restrC J), #{z ∈ S | restrC J z = b} ≤ N := by
    intro b _
    refine le_trans ?_ (hblock (n - Rst b))
    refine Finset.card_le_card_of_injOn (restr J) ?_ ?_
    · intro z hz
      obtain ⟨hzS, hzb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      rw [hS] at hzS
      obtain ⟨hzbox, hFz, hHz⟩ := Finset.mem_filter.mp hzS
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨restr_mem_box J hzbox, ?_, hHz⟩)
      have h := hsplit z
      rw [hzb] at h
      linarith
    · intro z hz z' hz' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hz')).2
      exact eq_of_restr_eq J h (h1.trans h2.symm)
  calc #S ≤ N * #(S.image (restrC J)) := Finset.card_le_mul_card_image S N hfib
    _ ≤ N * (2 * P + 1) ^ Fintype.card {i // i ∉ J} := Nat.mul_le_mul_left N himg

/-- **All blocks** (Theorem 4.3 of the paper, in elementary form).  If each block equation has
at most `N` solutions off the zero set of `H_J`, and the exceptional set on which every `H_J`
vanishes has at most `E` points in the box, then `F z = n` has at most
`#𝒥 * (N * (3P)^k) + E` solutions in the box. -/
theorem critical_bound
    (F : (α → ℚ) → ℚ) (𝒥 : Finset (Finset α))
    (FJ : ∀ J : Finset α, (J → ℚ) → ℚ) (Rst : ∀ J : Finset α, ({i // i ∉ J} → ℤ) → ℚ)
    (hsplit : ∀ J ∈ 𝒥, ∀ z : α → ℤ,
      F (castVec z) = FJ J (castVec (restr J z)) + Rst J (restrC J z))
    (H : ∀ J : Finset α, MvPolynomial J ℚ) (k : ℕ)
    (hcompl : ∀ J ∈ 𝒥, Fintype.card {i // i ∉ J} = k)
    (P N E : ℕ) (hP : 1 ≤ P)
    (hblock : ∀ J ∈ 𝒥, ∀ m : ℚ,
      #{x ∈ box J P | FJ J (castVec x) = m ∧ eval (castVec x) (H J) ≠ 0} ≤ N)
    (hexc : #{z ∈ box α P | ∀ J ∈ 𝒥, eval (castVec (restr J z)) (H J) = 0} ≤ E)
    (n : ℚ) :
    #{z ∈ box α P | F (castVec z) = n} ≤ #𝒥 * (N * (3 * P) ^ k) + E := by
  classical
  have hsub : {z ∈ box α P | F (castVec z) = n} ⊆
      (𝒥.biUnion fun J =>
          {z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) (H J) ≠ 0})
        ∪ {z ∈ box α P | ∀ J ∈ 𝒥, eval (castVec (restr J z)) (H J) = 0} := by
    intro z hz
    obtain ⟨hzbox, hFz⟩ := Finset.mem_filter.mp hz
    by_cases hW : ∀ J ∈ 𝒥, eval (castVec (restr J z)) (H J) = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzbox, hW⟩)
    · push Not at hW
      obtain ⟨J, hJ, hne⟩ := hW
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨J, hJ, Finset.mem_filter.mpr ⟨hzbox, hFz, hne⟩⟩)
  calc #{z ∈ box α P | F (castVec z) = n}
      ≤ #((𝒥.biUnion fun J =>
            {z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) (H J) ≠ 0})
          ∪ {z ∈ box α P | ∀ J ∈ 𝒥, eval (castVec (restr J z)) (H J) = 0}) :=
        Finset.card_le_card hsub
    _ ≤ #(𝒥.biUnion fun J =>
            {z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) (H J) ≠ 0})
          + #{z ∈ box α P | ∀ J ∈ 𝒥, eval (castVec (restr J z)) (H J) = 0} :=
        Finset.card_union_le _ _
    _ ≤ (∑ J ∈ 𝒥, #{z ∈ box α P | F (castVec z) = n ∧ eval (castVec (restr J z)) (H J) ≠ 0})
          + E := Nat.add_le_add Finset.card_biUnion_le hexc
    _ ≤ (∑ _J ∈ 𝒥, N * (3 * P) ^ k) + E := by
        refine Nat.add_le_add_right (Finset.sum_le_sum fun J hJ => ?_) E
        have h := block_fibre_bound F J (FJ J) (Rst J) (hsplit J hJ) (H J) P N (hblock J hJ) n
        rw [hcompl J hJ] at h
        exact h.trans (Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) k))
    _ = #𝒥 * (N * (3 * P) ^ k) + E := by rw [Finset.sum_const, smul_eq_mul]

end BLWaring

end UnitCritical

-- BLWaring.Exceptional
section UnitExceptional
/-!
# Counting the common exceptional set of all coordinate blocks

Project away one coordinate. The small fibres cost at most the degree bound.
On a large fibre each relevant one-variable restriction vanishes identically.
Specializing the removed coordinate at a witness of nonvanishing then gives
a nonzero relation on every block of one fewer coordinates in the base.
-/

open Finset MvPolynomial

namespace BLWaring
namespace Exceptional

variable {ι : Type*} [DecidableEq ι]

/-- Polynomials witnessing dependence on a block can be specialized without
increasing the degrees of their one-variable sections. -/
private structure Relation (J : Finset ι) (b : ℕ) where
  val : (ι → ℚ) → ℚ
  depends : ∀ x y, (∀ j ∈ J, x j = y j) → val x = val y
  nonzero : ∃ x, val x ≠ 0
  sectionPoly : ∀ i ∈ J, ∀ x : ι → ℚ, ∃ p : Polynomial ℚ,
    p.natDegree ≤ b ∧ ∀ t, p.eval t = val (Function.update x i t)

/-- Every polynomial on a coordinate projection has uniformly bounded degrees
on lines parallel to a coordinate axis. -/
private theorem sections_of_polynomial {σ : Type*} (v : σ → ι) (H : MvPolynomial σ ℚ) :
    ∃ b : ℕ, ∀ (i : ι) (x : ι → ℚ), ∃ p : Polynomial ℚ,
      p.natDegree ≤ b ∧ ∀ t, p.eval t = eval ((Function.update x i t) ∘ v) H := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, fun _ _ => ⟨Polynomial.C a, by simp, fun _ => by simp⟩⟩
  | add H K ih ik =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := ik
    refine ⟨max b c, fun i x => ?_⟩
    obtain ⟨p, hp, ep⟩ := hb i x
    obtain ⟨q, hq, eq⟩ := hc i x
    exact ⟨p + q, (Polynomial.natDegree_add_le ..).trans (max_le_max hp hq),
      fun t => by simp [ep t, eq t]⟩
  | mul_X H j ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + 1, fun i x => ?_⟩
    obtain ⟨p, hp, ep⟩ := hb i x
    by_cases h : v j = i
    · refine ⟨p * Polynomial.X, (Polynomial.natDegree_mul_le ..).trans ?_, ?_⟩
      · simpa using Nat.add_le_add_right hp 1
      · intro t
        simp [ep t, Function.comp_apply, h]
    · refine ⟨p * Polynomial.C (x (v j)), (Polynomial.natDegree_mul_le ..).trans ?_, ?_⟩
      · simpa using hp.trans (Nat.le_succ _)
      · intro t
        simp [ep t, Function.comp_apply, Function.update_of_ne h]

private theorem relation_of_polynomial (J : Finset ι) (H : MvPolynomial J ℚ) (hne : H ≠ 0) :
    ∃ b, ∃ R : Relation J b, ∀ x, R.val x = eval (fun j : J => x j) H := by
  classical
  obtain ⟨b, hb⟩ := sections_of_polynomial (fun j : J => (j : ι)) H
  let : Infinite ℚ := Infinite.of_injective ((↑) : ℕ → ℚ) Nat.cast_injective
  have hw : ∃ w : J → ℚ, eval w H ≠ 0 := by
    by_contra! hall
    apply hne
    apply MvPolynomial.funext
    simpa using hall
  obtain ⟨w, hw⟩ := hw
  let x0 (i : ι) := if h : i ∈ J then w ⟨i,h⟩ else 0
  refine ⟨b, ⟨fun x => eval (fun j : J => x j) H, ?_, ⟨x0, ?_⟩,
    fun i _ x => hb i x⟩, fun _ => rfl⟩
  · intro x y h
    have he : (fun j : J => x j) = (fun j : J => y j) := funext fun j => h j j.2
    rw [he]
  · simpa [x0] using hw

private def Relation.weaken {J : Finset ι} {b c : ℕ} (R : Relation J b) (h : b ≤ c) :
    Relation J c where
  val := R.val
  depends := R.depends
  nonzero := R.nonzero
  sectionPoly := by
    intro i hi x
    obtain ⟨p, hp, he⟩ := R.sectionPoly i hi x
    exact ⟨p, hp.trans h, he⟩

/-- Specialize a block relation at a value chosen to preserve nonvanishing. -/
private theorem Relation.specialize {J : Finset ι} {i : ι} {b : ℕ} (hi : i ∉ J)
    (R : Relation (insert i J) b) :
    ∃ a : ℚ, ∃ T : Relation J b, ∀ x, T.val x = R.val (Function.update x i a) := by
  obtain ⟨w, hw⟩ := R.nonzero
  refine ⟨w i, ⟨fun x => R.val (Function.update x i (w i)), ?_, ⟨w, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro x y h
    apply R.depends
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [Function.update_of_ne hji] using h j hj
  · simpa using hw
  · intro j hj x
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    obtain ⟨p, hp, he⟩ := R.sectionPoly j (Finset.mem_insert_of_mem hj) (Function.update x i (w i))
    refine ⟨p, hp, fun t => ?_⟩
    rw [he t, Function.update_comm hji]

private def Captured (X : Finset (ι → ℚ)) (A : Finset ι) (k b : ℕ) : Prop :=
  ∀ J ⊆ A, J.card = k → ∃ R : Relation J b, ∀ x ∈ X, R.val x = 0

private theorem empty_of_captured_zero {X : Finset (ι → ℚ)} {A : Finset ι} {b : ℕ}
    (h : Captured X A 0 b) : X = ∅ := by
  obtain ⟨R, hR⟩ := h ∅ (Finset.empty_subset _) rfl
  obtain ⟨w, hw⟩ := R.nonzero
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hw ((R.depends w x (by simp)).trans (hR x hx))

/-- The zeroth-order dependence condition forces an empty set. At positive
order k there are at most k - 1 free coordinates. -/
private def freeChoices (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => q ^ k

private theorem freeChoices_succ (q k : ℕ) :
    q * freeChoices q k ≤ freeChoices q (k+1) := by
  cases k <;> simp [freeChoices, pow_succ, mul_comm]

private def OnGrid (A : Finset ι) (S : Finset ℚ) (x : ι → ℚ) : Prop :=
  (∀ i ∈ A, x i ∈ S) ∧ (∀ i ∉ A, x i = 0)

/-- Erasing one coordinate sends an occupied fibre bijectively to its possible
values in that coordinate. -/
private theorem eq_update_of_proj_eq {i : ι} {x y : ι → ℚ}
    (h : Function.update x i 0 = y) : Function.update y i (x i) = x := by
  subst y
  simp

private theorem count_captured (A : Finset ι) (S : Finset ℚ) (hS : S.Nonempty)
    (b k : ℕ) (X : Finset (ι → ℚ)) (grid : ∀ x ∈ X, OnGrid A S x)
    (dep : Captured X A k b) :
    #X ≤ (b+1) ^ #A * freeChoices #S k := by
  classical
  induction A using Finset.induction_on generalizing k X with
  | empty =>
    cases k with
    | zero => simp [empty_of_captured_zero dep, freeChoices]
    | succ k =>
      have h1 : #X ≤ 1 := Finset.card_le_one.mpr (by
        intro x hx y hy
        funext i
        exact ((grid x hx).2 i (by simp)).trans ((grid y hy).2 i (by simp)).symm)
      simpa [freeChoices] using h1.trans (Nat.one_le_pow k #S hS.card_pos)
  | @insert i A hi ih =>
    cases k with
    | zero => simp [empty_of_captured_zero dep, freeChoices]
    | succ k =>
      let proj (x : ι → ℚ) := Function.update x i 0
      let Y := X.image proj
      let fibre (y : ι → ℚ) := X.filter (fun x => proj x = y)
      let big := Y.filter (fun y => b < #(fibre y))
      have gridY : ∀ y ∈ Y, OnGrid A S y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        constructor
        · intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          simpa [proj, Function.update_of_ne hji] using (grid x hx).1 j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases e : j = i
          · simp [proj, e]
          · simpa [proj, Function.update_of_ne e] using (grid x hx).2 j (by simp [e,hj])
      have depY : Captured Y A (k+1) b := by
        intro J hJ hJk
        obtain ⟨R, hR⟩ := dep J (hJ.trans (Finset.subset_insert ..)) hJk
        refine ⟨R, fun y hy => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        apply Eq.trans _ (hR x hx)
        apply R.depends
        intro j hj
        have hji : j ≠ i := fun e => hi (e ▸ hJ hj)
        exact Function.update_of_ne hji ..
      have values_inj (y : ι → ℚ) :
          Set.InjOn (fun x : ι → ℚ => x i) (fibre y) := by
        intro x hx x' hx' he
        have h1 := eq_update_of_proj_eq (Finset.mem_filter.mp hx).2
        have h2 := eq_update_of_proj_eq (Finset.mem_filter.mp hx').2
        exact h1.symm.trans ((congrArg (Function.update y i) he).trans h2)
      have depBig : Captured big A k b := by
        intro J hJ hJk
        have hiJ : i ∉ J := fun hj => hi (hJ hj)
        obtain ⟨R, hR⟩ := dep (insert i J) (Finset.insert_subset_insert i hJ)
          (by rw [Finset.card_insert_of_notMem hiJ, hJk])
        obtain ⟨a, T, hT⟩ := R.specialize hiJ
        refine ⟨T, fun y hy => ?_⟩
        obtain ⟨p, hp, he⟩ := R.sectionPoly i (Finset.mem_insert_self ..) y
        have hz : p = 0 := by
          apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p
            ((fibre y).image (fun x => x i))
          · intro t ht
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
            obtain ⟨hxX, hxy⟩ := Finset.mem_filter.mp hx
            rw [he, eq_update_of_proj_eq hxy]
            exact hR x hxX
          · rw [Finset.card_image_of_injOn (values_inj y)]
            exact hp.trans_lt (Finset.mem_filter.mp hy).2
        rw [hT, ← he, hz, Polynomial.eval_zero]
      have hY := ih (k+1) Y gridY depY
      have hB := ih k big (fun x hx => gridY x (Finset.mem_filter.mp hx).1) depBig
      have cap (y : ι → ℚ) : #(fibre y) ≤ #S := by
        apply Finset.card_le_card_of_injOn (fun x : ι → ℚ => x i) _ (values_inj y)
        intro x hx
        exact (grid x (Finset.mem_filter.mp hx).1).1 i (Finset.mem_insert_self ..)
      have hs : #X = ∑ y ∈ Y, #(fibre y) :=
        Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem proj hx)
      have hcount : #X ≤ b * #Y + #S * #big := by
        rw [hs]
        calc ∑ y ∈ Y, #(fibre y) ≤ ∑ y ∈ Y, (b + if b < #(fibre y) then #S else 0) := by
               apply Finset.sum_le_sum
               intro y hy
               have hc := cap y
               split_ifs <;> omega
          _ = b * #Y + #S * #big := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
              Finset.sum_const_zero, add_zero]
            simp [big, mul_comm]
      calc #X ≤ b * #Y + #S * #big := hcount
        _ ≤ b * ((b+1)^#A * freeChoices #S (k+1)) + #S * ((b+1)^#A * freeChoices #S k) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_left _ hB)
        _ = b * ((b+1)^#A * freeChoices #S (k+1)) + (b+1)^#A * (#S * freeChoices #S k) := by ring
        _ ≤ b * ((b+1)^#A * freeChoices #S (k+1)) + (b+1)^#A * freeChoices #S (k+1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (freeChoices_succ _ _)) _
        _ = (b+1)^#(insert i A) * freeChoices #S (k+1) := by rw [Finset.card_insert_of_notMem hi, pow_succ]; ring

/-- The exceptional term in the proof of Theorem 4.3. The same polynomials work
at every height and the implied constant depends only on this fixed family.
There is no geometric hypothesis. -/
theorem common_zero_box_bound [Fintype ι] (k : ℕ)
    (H : (J : Finset ι) → MvPolynomial J ℚ) (hne : ∀ J, #J = k → H J ≠ 0) :
    ∃ E : ℕ, ∀ P : ℕ, 1 ≤ P →
      #{z ∈ box ι P | ∀ J ∈ powersetCard k (univ : Finset ι),
        eval (castVec (restr J z)) (H J) = 0} ≤ E * P ^ (k-1) := by
  classical
  have hex : ∀ J : Finset ι, ∃ b, #J = k → ∃ R : Relation J b,
      ∀ z, R.val z = eval (fun j : J => z j) (H J) := by
    intro J
    by_cases hJ : #J = k
    · obtain ⟨b, h⟩ := relation_of_polynomial J (H J) (hne J hJ)
      exact ⟨b, fun _ => h⟩
    · exact ⟨0, fun h => (hJ h).elim⟩
  choose b hb using hex
  let B := ∑ J : Finset ι, b J
  refine ⟨(B+1)^(Fintype.card ι) * 3^(k-1), fun P hP => ?_⟩
  let S := (Finset.Icc (-(P : ℤ)) P).image (Int.cast : ℤ → ℚ)
  let X := {z ∈ box ι P | ∀ J ∈ powersetCard k (univ : Finset ι),
    eval (castVec (restr J z)) (H J) = 0}
  let Y := X.image castVec
  have hS : S.Nonempty := by
    exact Finset.image_nonempty.mpr ⟨(0 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hgrid : ∀ y ∈ Y, OnGrid univ S y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨fun j _ => ?_, by simp⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr (mem_box.mp (Finset.mem_filter.mp hz).1 j))
  have hdep : Captured Y univ k B := by
    intro J hJ hJk
    obtain ⟨R, hr⟩ := hb J hJk
    have hle : b J ≤ B := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ J)
    refine ⟨R.weaken hle, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    change R.val (castVec z) = 0
    rw [hr]
    exact (Finset.mem_filter.mp hz).2 J (Finset.mem_powersetCard.mpr ⟨hJ,hJk⟩)
  have hsize := count_captured univ S hS B k Y hgrid hdep
  have hcard : #S = 2 * P + 1 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hf : freeChoices #S k ≤ #S ^ (k-1) := by cases k <;> simp [freeChoices]
  have hy : #Y = #X := Finset.card_image_of_injective _ castVec_injective
  rw [hy, Finset.card_univ] at hsize
  calc #X ≤ (B+1)^Fintype.card ι * freeChoices #S k := hsize
    _ ≤ (B+1)^Fintype.card ι * #S^(k-1) := Nat.mul_le_mul_left _ hf
    _ ≤ (B+1)^Fintype.card ι * (3 * P)^(k-1) := by
      rw [hcard]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((B+1)^Fintype.card ι * 3^(k-1)) * P^(k-1) := by rw [mul_pow, mul_assoc]

end Exceptional
end BLWaring

end UnitExceptional

-- BLWaring.Diagonal
section UnitDiagonal
/-!
# The signed diagonal equation at an arbitrary level

Theorem 4.3 at perfect-power heights. The assembly lemma also supplies the
original public theorem for the signed moment with its two explicit inputs.
-/

open Finset MvPolynomial

namespace BLWaring

variable {α : Type*} [Fintype α] [DecidableEq α]

def weightedForm (k : ℕ) (a : α → ℚ) (x : α → ℚ) : ℚ := ∑ i, a i * x i ^ k

def weightedBlock (k : ℕ) (a : α → ℚ) (J : Finset α) (x : J → ℚ) : ℚ :=
  ∑ i : J, a i * x i ^ k

def weightedRest (k : ℕ) (a : α → ℚ) (J : Finset α) (y : {i // i ∉ J} → ℤ) : ℚ :=
  ∑ i : {i // i ∉ J}, a i * (y i : ℚ) ^ k

theorem weightedForm_split (k : ℕ) (a : α → ℚ) (J : Finset α) (z : α → ℤ) :
    weightedForm k a (castVec z) =
      weightedBlock k a J (castVec (restr J z)) + weightedRest k a J (restrC J z) := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ J)
    (fun i => a i * (z i : ℚ) ^ k)
  unfold weightedForm weightedBlock weightedRest
  simp only [castVec, restr, restrC]
  convert h.symm

/-- The rational-point counting input on every k-coordinate block, at a fixed
choice of the auxiliary degree. The matrix can depend on the block. -/
def BlockUniformity (k d D : ℕ) (a : α → ℚ) : Prop :=
  ∀ J : Finset α, #J = k → ∃ B : J → Fin D → ℤ, UniformBound (weightedBlock k a J) B d

theorem diagonal_mesh_with_exception (k d D : ℕ) (a : α → ℚ)
    (hdim : Fintype.card α = 2*k) (hD : D + 2 = d * k)
    (hunif : BlockUniformity k d D a)
    (hexc : ∀ H : ∀ J : Finset α, MvPolynomial J ℚ,
      (∀ J, #J = k → H J ≠ 0) → ∃ E : ℕ, ∀ P : ℕ, 1 ≤ P →
        #{z ∈ box α P | ∀ J ∈ powersetCard k (univ : Finset α),
          eval (castVec (restr J z)) (H J) = 0} ≤ E * P ^ k) :
    ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → ∀ n : ℚ,
      #{z ∈ box α (Q ^ d) | weightedForm k a (castVec z) = n} ≤ C * Q ^ (d*k+2) := by
  classical
  -- the polynomial and the constant of each block
  have hb : ∀ J : Finset (α), ∃ H : MvPolynomial J ℚ, ∃ C : ℕ, #J = k →
      (H ≠ 0 ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ m : ℚ,
        #{x ∈ box J (Q ^ d) | weightedBlock k a J (castVec x) = m ∧ eval (castVec x) H ≠ 0}
          ≤ C * Q ^ 2) := by
    intro J
    by_cases hJ : #J = k
    · obtain ⟨B, hB⟩ := hunif J hJ
      have hcard : D + 2 = d * Fintype.card J := by
        rw [Fintype.card_coe, hJ]
        exact hD
      obtain ⟨H, hH, C, hC⟩ := block_bound_pow (weightedBlock k a J) B d 2 hcard hB
      exact ⟨H, C, fun _ => ⟨hH, hC⟩⟩
    · exact ⟨0, 0, fun h => absurd h hJ⟩
  choose H C hHC using hb
  obtain ⟨E, hE⟩ := hexc H (fun J hJ => (hHC J hJ).1)
  obtain ⟨𝒥, h𝒥⟩ : ∃ S : Finset (Finset (α)),
      S = powersetCard k (univ : Finset (α)) := ⟨_, rfl⟩
  rw [← h𝒥] at hE
  obtain ⟨N, hN⟩ : ∃ n : ℕ, n = ∑ J ∈ 𝒥, C J := ⟨_, rfl⟩
  refine ⟨#𝒥 * (N * 3 ^ k) + E, ?_⟩
  intro Q hQ n
  have hP : 1 ≤ Q ^ d := Nat.one_le_pow _ _ hQ
  -- the complement of a block has `k` elements
  have hcompl : ∀ J ∈ 𝒥, Fintype.card {i // i ∉ J} = k := by
    intro J hJ
    rw [h𝒥] at hJ
    have hJk : #J = k := (Finset.mem_powersetCard.mp hJ).2
    have h1 : Fintype.card {i // i ∉ J}
        = Fintype.card (α) - Fintype.card {i // i ∈ J} :=
      Fintype.card_subtype_compl _
    rw [h1, Fintype.card_coe, hJk, hdim]
    omega
  -- the block bounds, with a common constant
  have hblock : ∀ J ∈ 𝒥, ∀ m : ℚ,
      #{x ∈ box J (Q ^ d) | weightedBlock k a J (castVec x) = m ∧ eval (castVec x) (H J) ≠ 0}
        ≤ N * Q ^ 2 := by
    intro J hJ m
    have hJ' := hJ
    rw [h𝒥] at hJ'
    have hJk : #J = k := (Finset.mem_powersetCard.mp hJ').2
    refine le_trans ((hHC J hJk).2 Q hQ m) ?_
    rw [hN]
    exact Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) hJ)
  have hmain := critical_bound (weightedForm k a) 𝒥 (weightedBlock k a) (weightedRest k a)
    (fun J _ z => weightedForm_split k a J z) H k hcompl (Q ^ d) (N * Q ^ 2) (E * (Q ^ d) ^ k) hP
    hblock (hE (Q ^ d) hP) n
  have h1 : (3 * Q ^ d) ^ k = 3 ^ k * Q ^ (d * k) := by rw [mul_pow, ← pow_mul]
  have h2 : (Q ^ d) ^ k = Q ^ (d * k) := by rw [← pow_mul]
  have h3 : Q ^ (d * k + 2) = Q ^ (d * k) * Q ^ 2 := by rw [pow_add]
  have h5 : E * Q ^ (d * k) ≤ E * Q ^ (d * k) * Q ^ 2 :=
    Nat.le_mul_of_pos_right _ (pow_pos hQ 2)
  calc #{z ∈ box α (Q ^ d) | weightedForm k a (castVec z) = n}
        ≤ #𝒥 * (N * Q ^ 2 * (3 * Q ^ d) ^ k) + E * (Q ^ d) ^ k := hmain
    _ = #𝒥 * (N * 3 ^ k) * (Q ^ (d * k) * Q ^ 2) + E * Q ^ (d * k) := by
        rw [h1, h2]
        ring
    _ ≤ #𝒥 * (N * 3 ^ k) * (Q ^ (d * k) * Q ^ 2) + E * Q ^ (d * k) * Q ^ 2 :=
        Nat.add_le_add_left h5 _
    _ = (#𝒥 * (N * 3 ^ k) + E) * Q ^ (d * k + 2) := by
        rw [h3]
        ring

/-- The full exceptional-set contribution is unconditional. This leaves only
the geometric input in the mesh bound for Theorem 4.3. -/
theorem diagonal_mesh (k d D : ℕ) (a : α → ℚ)
    (hdim : Fintype.card α = 2*k) (hD : D + 2 = d * k) (hunif : BlockUniformity k d D a) :
    ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → ∀ n : ℚ,
      #{z ∈ box α (Q ^ d) | weightedForm k a (castVec z) = n} ≤ C * Q ^ (d*k+2) := by
  apply diagonal_mesh_with_exception k d D a hdim hD hunif
  intro H hH
  obtain ⟨E,hE⟩ := Exceptional.common_zero_box_bound k H hH
  refine ⟨E, fun P hP => (hE P hP).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP (Nat.sub_le ..))

end BLWaring

end UnitDiagonal

-- BLWaring.Kstar
section UnitKstar
/-!
# Hypothesis K* in integer form

`Mk k P` is the number of solutions of `x_1^k + ... + x_k^k = y_1^k + ... + y_k^k` in integers
between `1` and `P`.  The theorem `moment_mesh` bounds this count on perfect-power
heights from block uniformity. The earlier two-input `kstar_bound` remains
available. The exceptional-set estimate is proved in `Exceptional.lean`.
-/

open Finset MvPolynomial

namespace BLWaring

/-- The sign of a variable of the equation `x_1^k + ... + x_k^k = y_1^k + ... + y_k^k`. -/
def sgn (k : ℕ) : Fin k ⊕ Fin k → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The diagonal form `∑ sgn i * x_i ^ k` in the `2k` variables. -/
def diagForm (k : ℕ) (x : Fin k ⊕ Fin k → ℚ) : ℚ := ∑ i, sgn k i * x i ^ k

/-- The part of the form on a block `J` of variables. -/
def blockForm (k : ℕ) (J : Finset (Fin k ⊕ Fin k)) (x : J → ℚ) : ℚ :=
  ∑ i : J, sgn k i * x i ^ k

/-- The part of the form outside a block. -/
def restForm (k : ℕ) (J : Finset (Fin k ⊕ Fin k)) (y : {i // i ∉ J} → ℤ) : ℚ :=
  ∑ i : {i // i ∉ J}, sgn k i * (y i : ℚ) ^ k

theorem diagForm_split (k : ℕ) (J : Finset (Fin k ⊕ Fin k)) (z : Fin k ⊕ Fin k → ℤ) :
    diagForm k (castVec z) = blockForm k J (castVec (restr J z)) + restForm k J (restrC J z) := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ J)
    (fun i => sgn k i * (z i : ℚ) ^ k)
  unfold diagForm blockForm restForm
  simp only [castVec, restr, restrC]
  convert h.symm

/-- The number of solutions of `x_1^k + ... + x_k^k = y_1^k + ... + y_k^k` in integers between
`1` and `P`. -/
def Mk (k P : ℕ) : ℕ :=
  #{z ∈ Fintype.piFinset (fun _ : Fin k ⊕ Fin k => Finset.Icc (1 : ℤ) P) |
      ∑ i : Fin k, z (Sum.inl i) ^ k = ∑ i : Fin k, z (Sum.inr i) ^ k}

theorem Mk_le (k P : ℕ) :
    Mk k P ≤ #{z ∈ box (Fin k ⊕ Fin k) P | diagForm k (castVec z) = 0} := by
  unfold Mk
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzbox, heq⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [mem_box]
    intro i
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hzbox i)
    constructor <;> omega
  · have h : ((∑ i : Fin k, z (Sum.inl i) ^ k : ℤ) : ℚ)
        = ((∑ i : Fin k, z (Sum.inr i) ^ k : ℤ) : ℚ) := by rw [heq]
    push_cast at h
    unfold diagForm
    rw [Fintype.sum_sum_type]
    simp only [sgn, Sum.elim_inl, Sum.elim_inr, castVec, one_mul, neg_mul,
      Finset.sum_neg_distrib]
    linarith

/-- **Hypothesis K\* along `P = Q^d`, from the uniform bounds.**  See the header of this file for
the two hypotheses. -/
theorem kstar_bound (k d D : ℕ) (hD : D + 2 = d * k)
    (hunif : ∀ J : Finset (Fin k ⊕ Fin k), #J = k →
      ∃ B : J → Fin D → ℤ, UniformBound (blockForm k J) B d)
    (hexc : ∀ H : ∀ J : Finset (Fin k ⊕ Fin k), MvPolynomial J ℚ,
      (∀ J, #J = k → H J ≠ 0) → ∃ E : ℕ, ∀ P : ℕ, 1 ≤ P →
        #{z ∈ box (Fin k ⊕ Fin k) P |
            ∀ J ∈ powersetCard k (univ : Finset (Fin k ⊕ Fin k)),
              eval (castVec (restr J z)) (H J) = 0} ≤ E * P ^ k) :
    ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → Mk k (Q ^ d) ≤ C * Q ^ (d * k + 2) := by
  have hdim : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp; omega
  obtain ⟨C,hC⟩ := diagonal_mesh_with_exception k d D (sgn k) hdim hD hunif hexc
  exact ⟨C, fun Q hQ => (Mk_le k (Q^d)).trans (hC Q hQ 0)⟩

/-- The critical signed moment now needs only the uniformity input on its
blocks. The common exceptional-set bound is proved inside the project. -/
theorem moment_mesh (k d D : ℕ) (hD : D + 2 = d*k) (hu : BlockUniformity k d D (sgn k)) :
    ∃ C : ℕ, ∀ Q : ℕ, 1 ≤ Q → Mk k (Q^d) ≤ C * Q^(d*k+2) := by
  have hdim : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp; omega
  obtain ⟨C,hC⟩ := diagonal_mesh k d D (sgn k) hdim hD hu
  exact ⟨C, fun Q hQ => (Mk_le k (Q^d)).trans (hC Q hQ 0)⟩

end BLWaring

end UnitKstar

-- BLWaring.Heights
section UnitHeights
/-!
# Passing from integral powers to arbitrary real heights

The factor from rounding depends on the exponent and is uniform in the height.
The same argument applies to a moment or to the count on one fixed fibre.
-/

open Finset

namespace BLWaring

/-- A monotone count bounded on the mesh of perfect powers is bounded at every
real cutoff, with an explicit multiplicative rounding factor. -/
theorem bound_of_power_mesh (f : ℕ → ℕ) (hf : Monotone f) {d e C : ℕ} (hd : d ≠ 0)
    (hmesh : ∀ q : ℕ, 1 ≤ q → f (q ^ d) ≤ C * q ^ e) (P : ℝ) (hP : 1 ≤ P) :
    (f ⌊P⌋₊ : ℝ) ≤ (C * 2 ^ e : ℕ) * P ^ ((e : ℝ) / d) := by
  let r := P ^ (d⁻¹ : ℝ)
  let q := ⌈r⌉₊
  have hP0 : 0 ≤ P := by linarith
  have hr : 1 ≤ r := Real.one_le_rpow hP (by positivity)
  have hrq : r ≤ (q : ℝ) := Nat.le_ceil r
  have hq : 1 ≤ q := by exact_mod_cast hr.trans hrq
  have hqr : (q : ℝ) ≤ 2 * r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
    change (⌈r⌉₊ : ℝ) ≤ 2 * r
    linarith
  have hroot : r ^ d = P := Real.rpow_inv_natCast_pow hP0 hd
  have hheight : ⌊P⌋₊ ≤ q ^ d := by
    have h : P ≤ (q : ℝ) ^ d := hroot ▸ pow_le_pow_left₀ (by linarith : 0 ≤ r) hrq d
    exact_mod_cast (Nat.floor_le hP0).trans h
  have hsize : (f ⌊P⌋₊ : ℝ) ≤ (C : ℝ) * (q : ℝ) ^ e := by
    exact_mod_cast (hf hheight).trans (hmesh q hq)
  calc (f ⌊P⌋₊ : ℝ) ≤ (C : ℝ) * (q : ℝ) ^ e := hsize
    _ ≤ (C : ℝ) * (2 * r) ^ e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqr e) (by positivity)
    _ = (C * 2 ^ e : ℕ) * P ^ ((e : ℝ) / d) := by
      rw [mul_pow]
      push_cast
      have he : r ^ e = P ^ ((e : ℝ) / d) := by
        rw [div_eq_inv_mul, Real.rpow_mul_natCast hP0]
      rw [he, mul_assoc]

theorem Mk_mono (k : ℕ) : Monotone (Mk k) := by
  intro P Q h
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzbox, hzsum⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hzsum⟩
  intro i
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hzbox i)
  exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (by exact_mod_cast h)⟩

/-- The critical moment estimate on the mesh implies the exponent in Theorem 1.2
for every real height. -/
theorem moment_all_heights {k d C : ℕ} (hd : d ≠ 0)
    (hmesh : ∀ q : ℕ, 1 ≤ q → Mk k (q ^ d) ≤ C * q ^ (d * k + 2)) :
    ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → (Mk k ⌊P⌋₊ : ℝ) ≤ A * P ^ ((k : ℝ) + 2 / d) := by
  refine ⟨C * 2 ^ (d * k + 2), fun P hP => ?_⟩
  have h := bound_of_power_mesh (Mk k) (Mk_mono k) hd hmesh P hP
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have he : ((d * k + 2 : ℕ) : ℝ) / d = k + 2 / (d : ℝ) := by
    push_cast
    field_simp
  simpa only [he] using h

/-- The diagonal contributes exactly one distinct solution for every positive tuple. -/
theorem diagonal_le_Mk (k P : ℕ) : P ^ k ≤ Mk k P := by
  rw [← card_liftBox k P]
  apply Finset.card_le_card_of_injOn (fun x : Fin k → ℤ => Sum.elim x x)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, rfl⟩
    rintro (i | i) <;> exact Finset.mem_Icc.mpr (mem_liftBox.mp hx i)
  · intro x _ y _ h
    funext i
    exact congrFun h (Sum.inl i)

theorem box_count_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : (ι → ℤ) → Prop) [DecidablePred p] :
    Monotone (fun P => #{z ∈ box ι P | p z}) := by
  intro P Q hPQ
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨mem_box.mpr (fun i => ?_), hp⟩
  have h := mem_box.mp hb i
  constructor <;> omega

/-- Theorem 4.3 for every real height, with one constant for all rational levels
of the diagonal form. The hypothesis is the uniform rational-point input on
the blocks at this one auxiliary degree. -/
theorem diagonal_all_heights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k d D : ℕ) (a : ι → ℚ) (hd : d ≠ 0) (hdim : Fintype.card ι = 2*k)
    (hD : D + 2 = d*k) (hu : BlockUniformity k d D a) :
    ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → ∀ n : ℚ,
      (#{z ∈ box ι ⌊P⌋₊ | weightedForm k a (castVec z) = n} : ℝ) ≤
        A * P ^ ((k : ℝ) + 2/d) := by
  obtain ⟨C,hC⟩ := diagonal_mesh k d D a hdim hD hu
  refine ⟨C * 2^(d*k+2), fun P hP n => ?_⟩
  have h := bound_of_power_mesh _ (box_count_mono (fun z => weightedForm k a (castVec z) = n))
    hd (fun q hq => hC q hq n) P hP
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have he : ((d*k+2 : ℕ) : ℝ)/d = k + 2/(d:ℝ) := by push_cast; field_simp
  simpa only [he] using h

/-- Theorem 1.2 at every real height under its block-uniformity input. -/
theorem moment_from_uniform (k d D : ℕ) (hd : d ≠ 0) (hD : D + 2 = d*k)
    (hu : BlockUniformity k d D (sgn k)) :
    ∃ C : ℕ, ∀ P : ℝ, 1 ≤ P → (Mk k ⌊P⌋₊ : ℝ) ≤ C * P ^ ((k : ℝ) + 2/d) := by
  obtain ⟨C,hC⟩ := moment_mesh k d D hD hu
  exact moment_all_heights hd hC

end BLWaring

end UnitHeights

-- BLWaring.Energy
section UnitEnergy
/-!
# The representation function and Hypothesis K*

All tuples are ordered and all roots are strictly positive. We identify the
squared representation function with a product of two concrete fibres, and
prove both box comparisons of equation (1.2).
-/

open Finset

namespace BLWaring

def powerSum (k : ℕ) (x : Fin k → ℤ) : ℤ := ∑ i, x i ^ k

def representations (k n : ℕ) : Finset (Fin k → ℤ) :=
  {x ∈ liftBox k n | powerSum k x = (n : ℤ)}

def Ek (k X : ℕ) : ℕ := ∑ n ∈ Icc 1 X, #(representations k n) ^ 2

def HypothesisKstar (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ X : ℝ, 1 ≤ X →
    (Ek k ⌊X⌋₊ : ℝ) ≤ C * X ^ (1 + ε)

theorem Ek_mono (k : ℕ) : Monotone (Ek k) := by
  intro X Y h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (by intros; omega)

theorem power_le_sum {k : ℕ} {x : Fin k → ℤ}
    (hx : ∀ i, 1 ≤ x i) (i : Fin k) : x i ^ k ≤ powerSum k x :=
  Finset.single_le_sum (f := fun j => x j ^ k) (fun j _ => pow_nonneg (by linarith [hx j]) k)
    (Finset.mem_univ i)

theorem root_le_sum {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℤ} (hx : ∀ i, 1 ≤ x i) (i : Fin k) :
    x i ≤ powerSum k x := by
  calc x i = x i ^ 1 := (pow_one _).symm
    _ ≤ x i ^ k := pow_le_pow_right₀ (hx i) hk
    _ ≤ powerSum k x := power_le_sum hx i

theorem sum_le_height {k P : ℕ} {x : Fin k → ℤ} (hx : x ∈ liftBox k P) :
    powerSum k x ≤ (k : ℤ) * (P : ℤ)^k := by
  have h : ∀ i, x i ^ k ≤ (P : ℤ)^k := fun i =>
    pow_le_pow_left₀ (by linarith [(mem_liftBox.mp hx i).1]) (mem_liftBox.mp hx i).2 k
  calc powerSum k x ≤ ∑ _i : Fin k, (P : ℤ)^k := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

def momentPairs (k P : ℕ) :=
  {p ∈ liftBox k P ×ˢ liftBox k P | powerSum k p.1 = powerSum k p.2}

private def energyPairs (k X : ℕ) :=
  {p ∈ momentPairs k X | 1 ≤ powerSum k p.1 ∧ powerSum k p.1 ≤ (X : ℤ)}

private theorem parts_moment {k P : ℕ} {p : (Fin k → ℤ) × (Fin k → ℤ)} :
    p ∈ momentPairs k P ↔ p.1 ∈ liftBox k P ∧ p.2 ∈ liftBox k P ∧ powerSum k p.1 = powerSum k p.2 := by
  simp [momentPairs, and_assoc]

theorem card_momentPairs (k P : ℕ) : #(momentPairs k P) = Mk k P := by
  apply Nat.le_antisymm
  · apply Finset.card_le_card_of_injOn (fun p => Sum.elim p.1 p.2)
    · intro p hp
      obtain ⟨hx, hy, he⟩ := parts_moment.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, he⟩
      rintro (i | i)
      · exact Finset.mem_Icc.mpr (mem_liftBox.mp hx i)
      · exact Finset.mem_Icc.mpr (mem_liftBox.mp hy i)
    · intro p _ q _ he
      exact Prod.ext (funext fun i => congrFun he (Sum.inl i))
        (funext fun i => congrFun he (Sum.inr i))
  · apply Finset.card_le_card_of_injOn (fun z => (z ∘ Sum.inl, z ∘ Sum.inr))
    · intro z hz
      obtain ⟨hzbox, he⟩ := Finset.mem_filter.mp hz
      exact parts_moment.mpr ⟨mem_liftBox.mpr fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hzbox (Sum.inl i)),
        mem_liftBox.mpr fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hzbox (Sum.inr i)), he⟩
    · intro z _ w _ he
      funext i
      cases i with
      | inl j => exact congrFun (congrArg Prod.fst he) j
      | inr j => exact congrFun (congrArg Prod.snd he) j

private theorem liftBox_mono (k : ℕ) {P Q : ℕ} (h : P ≤ Q) : liftBox k P ⊆ liftBox k Q := by
  intro x hx
  exact mem_liftBox.mpr fun i =>
    ⟨(mem_liftBox.mp hx i).1, (mem_liftBox.mp hx i).2.trans (by exact_mod_cast h)⟩

private theorem card_energyPairs {k : ℕ} (hk : 1 ≤ k) (X : ℕ) :
    #(energyPairs k X) = Ek k X := by
  classical
  let level (p : (Fin k → ℤ) × (Fin k → ℤ)) := (powerSum k p.1).toNat
  have hmap : (energyPairs k X : Set _) |>.MapsTo level (Icc 1 X) := by
    intro p hp
    obtain ⟨_, hl, hu⟩ := Finset.mem_filter.mp hp
    change (powerSum k p.1).toNat ∈ Icc 1 X
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  have hnX' : (n : ℤ) ≤ X := by exact_mod_cast hnX
  have hset : {p ∈ energyPairs k X | level p = n} = representations k n ×ˢ representations k n := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpe, hlev⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm, hlo, _⟩ := Finset.mem_filter.mp hpe
      obtain ⟨hx,hy,he⟩ := parts_moment.mp hpm
      change (powerSum k p.1).toNat = n at hlev
      have h1 : powerSum k p.1 = (n : ℤ) := by omega
      have h2 := he.symm.trans h1
      have hrep (x : Fin k → ℤ) (hb : x ∈ liftBox k X) (hs : powerSum k x = n) :
          x ∈ representations k n := by
        refine Finset.mem_filter.mpr ⟨mem_liftBox.mpr (fun i => ⟨(mem_liftBox.mp hb i).1, ?_⟩), hs⟩
        exact (root_le_sum hk (fun j => (mem_liftBox.mp hb j).1) i).trans_eq hs
      exact Finset.mem_product.mpr ⟨hrep _ hx h1, hrep _ hy h2⟩
    · intro hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      obtain ⟨hxb,he1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyb,he2⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨parts_moment.mpr ⟨liftBox_mono k hnX hxb,
        liftBox_mono k hnX hyb, he1.trans he2.symm⟩, ?_, ?_⟩, ?_⟩
      · omega
      · exact he1.le.trans hnX'
      · simp [level, he1]
  rw [hset, Finset.card_product, pow_two]

/-- The two comparisons in (1.2), including the exact factor k on the upper cutoff. -/
theorem energy_moment_sandwich {k : ℕ} (hk : 1 ≤ k) (P : ℕ) (hP : 1 ≤ P) :
    Ek k (P^k) ≤ Mk k P ∧ Mk k P ≤ Ek k (k * P^k) := by
  rw [← card_momentPairs, ← card_energyPairs hk, ← card_energyPairs hk]
  constructor
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hpm, _, hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy,he⟩ := parts_moment.mp hpm
    have hb (x : Fin k → ℤ) (hb : x ∈ liftBox k (P^k)) (ht : powerSum k x ≤ (P^k : ℕ)) :
        x ∈ liftBox k P := by
      apply mem_liftBox.mpr
      intro i
      refine ⟨(mem_liftBox.mp hb i).1, ?_⟩
      by_contra! h
      have hlt := pow_lt_pow_left₀ h (by positivity : (0 : ℤ) ≤ P) (by omega : k ≠ 0)
      push_cast at ht
      exact hlt.not_ge ((power_le_sum (fun j => (mem_liftBox.mp hb j).1) i).trans ht)
    exact parts_moment.mpr ⟨hb _ hx hs, hb _ hy (he.symm.le.trans hs), he⟩
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hx,hy,he⟩ := parts_moment.mp hp
    have hh : P ≤ k * P^k := by
      calc P = P^1 := (pow_one _).symm
        _ ≤ P^k := Nat.pow_le_pow_right hP hk
        _ ≤ k * P^k := Nat.le_mul_of_pos_left _ hk
    have hpos : (1 : ℤ) ≤ powerSum k p.1 := by
      let i : Fin k := ⟨0, hk⟩
      exact (mem_liftBox.mp hx i).1.trans (root_le_sum hk (fun j => (mem_liftBox.mp hx j).1) i)
    exact Finset.mem_filter.mpr ⟨parts_moment.mpr ⟨liftBox_mono k hh hx, liftBox_mono k hh hy, he⟩,
      hpos, by exact_mod_cast sum_le_height hx⟩

/-- The fixed-degree energy exponent, including all real cutoffs. -/
theorem energy_from_uniform {k d D : ℕ} (hk : 1 ≤ k) (hd : d ≠ 0) (hD : D + 2 = d*k)
    (hu : BlockUniformity k d D (sgn k)) :
    ∃ A : ℕ, ∀ X : ℝ, 1 ≤ X → (Ek k ⌊X⌋₊ : ℝ) ≤ A * X ^ (1 + 2 / ((d : ℝ)*k)) := by
  obtain ⟨C,hC⟩ := moment_mesh k d D hD hu
  have hdk : d*k ≠ 0 := mul_ne_zero hd (by omega)
  have hmesh : ∀ q : ℕ, 1 ≤ q → Ek k (q^(d*k)) ≤ C*q^(d*k+2) := by
    intro q hq
    rw [pow_mul]
    exact (energy_moment_sandwich hk _ (Nat.one_le_pow _ _ hq)).1.trans (hC q hq)
  refine ⟨C*2^(d*k+2), fun X hX => ?_⟩
  have h := bound_of_power_mesh _ (Ek_mono k) hdk hmesh X hX
  have hden : ((d*k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdk
  have he : ((d*k+2 : ℕ) : ℝ) / ((d*k : ℕ) : ℝ) = 1 + 2 / ((d : ℝ)*k) := by
    rw [← Nat.cast_mul, Nat.cast_add]
    field_simp
    norm_num
  simpa only [he] using h

/-- Choose an integral degree that absorbs the fixed loss into a prescribed epsilon. -/
theorem exists_aux_degree {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ 2 / ((d : ℝ)*k) ≤ ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / ((k : ℝ)*ε))
  refine ⟨m+2, by omega, ?_⟩
  have hh := (div_lt_iff₀ (mul_pos hk' hε)).mp hm
  apply (div_le_iff₀ (by positivity)).mpr
  push_cast
  nlinarith [mul_pos hk' hε]

/-- Hypothesis K* in the paper's squared-representation formulation. -/
theorem hypothesisKstar_of_uniform {k : ℕ} (hk : 1 ≤ k)
    (hu : ∀ d : ℕ, 2 ≤ d → BlockUniformity k d (d*k-2) (sgn k)) : HypothesisKstar k := by
  intro ε hε
  obtain ⟨d,hd,he⟩ := exists_aux_degree hk hε
  have hdk : 2 ≤ d*k := hd.trans (Nat.le_mul_of_pos_right d hk)
  obtain ⟨C,hC⟩ := energy_from_uniform hk (by omega : d ≠ 0)
    (Nat.sub_add_cancel hdk) (hu d hd)
  refine ⟨C, fun X hX => (hC X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    (by positivity)

end BLWaring

end UnitEnergy

-- BLWaring.Pointwise
section UnitPointwise
/-!
# A single hypersurface for all levels

The last assertion of Lemma 4.1 is recovered by multiplying a block
polynomial by the defining form. Remark 4.2 then follows by taking the
height to be the kth root of the represented integer.
-/

open Finset MvPolynomial

namespace BLWaring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightedPolynomial (k : ℕ) (a : ι → ℚ) : MvPolynomial ι ℚ :=
  ∑ i, C (a i) * X i ^ k

omit [DecidableEq ι] in
theorem eval_weightedPolynomial (k : ℕ) (a : ι → ℚ) (x : ι → ℚ) :
    eval x (weightedPolynomial k a) = weightedForm k a x := by
  simp [weightedPolynomial, weightedForm]

/-- Lemma 4.1 with the exceptional polynomial vanishing on the zero level
and one constant for every rational level and real cutoff. -/
theorem block_all_heights (f : MvPolynomial ι ℚ) (hf : f ≠ 0) {D d : ℕ}
    (B : ι → Fin D → ℤ) (hd : d ≠ 0) (hD : D+2 = d*Fintype.card ι)
    (hu : UniformBound (fun x => eval x f) B d) :
    ∃ H : MvPolynomial ι ℚ, H ≠ 0 ∧ f ∣ H ∧ ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P → ∀ n : ℚ,
      (#{x ∈ box ι ⌊P⌋₊ | eval (castVec x) f = n ∧ eval (castVec x) H ≠ 0} : ℝ) ≤
        A * P ^ (2 / (d : ℝ)) := by
  classical
  obtain ⟨H, hH, C, hC⟩ := block_bound_pow (fun x => eval x f) B d 2 hD hu
  refine ⟨f * H, mul_ne_zero hf hH, dvd_mul_right _ _, C*2^2, fun P hP n => ?_⟩
  let good (x : ι → ℤ) := eval (castVec x) f = n ∧ eval (castVec x) (f*H) ≠ 0
  have hmesh (q : ℕ) (hq : 1 ≤ q) : #{x ∈ box ι (q^d) | good x} ≤ C * q^2 := by
    apply le_trans _ (hC q hq n)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hb,hn,hh⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hb,hn,fun hz => hh (by simp [hz])⟩
  simpa only [Nat.cast_ofNat] using
    (bound_of_power_mesh _ (box_count_mono good) hd hmesh P hP)

private theorem positivePolynomial_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    weightedPolynomial k (fun _ : Fin k => 1) ≠ 0 := by
  intro h
  have he := congrArg (eval (fun _ : Fin k => (1 : ℚ))) h
  simp [weightedPolynomial] at he
  omega

private theorem eval_positive_cast (k : ℕ) (x : Fin k → ℤ) :
    eval (castVec x) (weightedPolynomial k (fun _ : Fin k => 1)) = (powerSum k x : ℤ) := by
  simp [weightedPolynomial, powerSum, castVec]

/-- Every positive root of a represented integer is at most the real kth root of n. -/
theorem representation_in_root_box {k n : ℕ} (hk : 1 ≤ k) (x : Fin k → ℤ)
    (hx : x ∈ representations k n) : x ∈ box (Fin k) ⌊(n : ℝ) ^ (k⁻¹ : ℝ)⌋₊ := by
  obtain ⟨hb, he⟩ := Finset.mem_filter.mp hx
  apply mem_box.mpr
  intro i
  have hxi := (mem_liftBox.mp hb i).1
  have h0 : (0 : ℝ) ≤ x i := by exact_mod_cast (by omega : (0 : ℤ) ≤ x i)
  have hp : x i ^ k ≤ (n : ℤ) := (power_le_sum (fun j => (mem_liftBox.mp hb j).1) i).trans_eq he
  have hpr : (x i : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hp
  have hr := Real.rpow_le_rpow (pow_nonneg h0 k) hpr (by positivity : 0 ≤ (k⁻¹ : ℝ))
  rw [Real.pow_rpow_inv_natCast h0 (by omega)] at hr
  have hcast : ((x i).toNat : ℝ) = (x i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ x i)
  have hf := Nat.le_floor (hcast.trans_le hr)
  constructor <;> omega

/-- Remark 4.2 for a fixed degree d. Divisibility implements the zero-level
clause for the same exceptional polynomial. -/
theorem representations_off_fixed_degree {k d D : ℕ} (hk : 1 ≤ k) (hd : d ≠ 0)
    (hD : D+2 = d*k) (B : Fin k → Fin D → ℤ)
    (hu : UniformBound (weightedForm k (fun _ : Fin k => 1)) B d) :
    ∃ H : MvPolynomial (Fin k) ℚ, H ≠ 0 ∧ weightedPolynomial k (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations k n | eval (castVec x) H ≠ 0} : ℝ) ≤
          A * (n : ℝ) ^ (2 / ((d : ℝ)*k)) := by
  let f := weightedPolynomial k (fun _ : Fin k => 1)
  have hU : UniformBound (fun x => eval x f) B d := by
    simpa only [f, eval_weightedPolynomial] using hu
  obtain ⟨H, hH, hdvd, A, hA⟩ := block_all_heights f (positivePolynomial_ne_zero hk) B hd
    (by simpa using hD) hU
  refine ⟨H,hH,hdvd,A,fun n hn => ?_⟩
  let P := (n : ℝ) ^ (k⁻¹ : ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hsub : {x ∈ representations k n | eval (castVec x) H ≠ 0} ⊆
      {x ∈ box (Fin k) ⌊P⌋₊ | eval (castVec x) f = (n : ℚ) ∧ eval (castVec x) H ≠ 0} := by
    intro x hx
    obtain ⟨hr, hne⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨representation_in_root_box hk x hr, ?_, hne⟩
    rw [show eval (castVec x) f = (powerSum k x : ℤ) from eval_positive_cast k x]
    exact_mod_cast (Finset.mem_filter.mp hr).2
  have heq : P ^ (2 / (d : ℝ)) = (n : ℝ) ^ (2 / ((d : ℝ)*k)) := by
    rw [show P = (n : ℝ) ^ (k⁻¹ : ℝ) from rfl, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hh := hA P hP n
  rw [heq] at hh
  exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hh

/-- One exceptional hypersurface can be chosen after epsilon is fixed and
before the integer n is specified. -/
theorem representations_off_hypersurface {k : ℕ} (hk : 1 ≤ k)
    (hu : ∀ d : ℕ, 2 ≤ d → ∃ B : Fin k → Fin (d*k-2) → ℤ,
      UniformBound (weightedForm k (fun _ : Fin k => 1)) B d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : MvPolynomial (Fin k) ℚ, H ≠ 0 ∧ weightedPolynomial k (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations k n | eval (castVec x) H ≠ 0} : ℝ) ≤ A * (n : ℝ)^ε := by
  obtain ⟨d,hd,he⟩ := exists_aux_degree hk hε
  obtain ⟨B,hB⟩ := hu d hd
  obtain ⟨H,hH,hF,A,hA⟩ := representations_off_fixed_degree hk (by omega : d ≠ 0)
    (Nat.sub_add_cancel (hd.trans (Nat.le_mul_of_pos_right d hk))) B hB
  refine ⟨H,hH,hF,A,fun n hn => (hA n hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he)
    (by positivity)

end BLWaring

end UnitPointwise

-- BLWaring.AffineChart
section UnitAffineChart
/-!
# The affine chart of rational points

On the affine graph used in Section 4, an open subset given by the family
theorem contains a nonempty principal open. The chart-to-uniformity
deduction uses prime spectra and the actual evaluation ideals over ℚ.
-/

open Finset MvPolynomial PrimeSpectrum TopologicalSpace

namespace BLWaring

/-- The point in the prime spectrum corresponding to a rational coordinate tuple. -/
noncomputable def rationalAffinePoint {σ : Type*} (x : σ → ℚ) :
    PrimeSpectrum (MvPolynomial σ ℚ) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

@[simp] theorem rationalAffinePoint_mem_basicOpen {σ : Type*} (x : σ → ℚ)
    (g : MvPolynomial σ ℚ) :
    rationalAffinePoint x ∈ basicOpen g ↔ eval x g ≠ 0 := Iff.rfl

/-- A single nonzero equation cuts out the complement of a smaller principal
open, even when the supplied open is specified without equations. -/
theorem exists_basicOpen_in {R : Type*} [CommRing R] (U : Opens (PrimeSpectrum R))
    (hn : (U : Set (PrimeSpectrum R)).Nonempty) :
    ∃ g : R, g ≠ 0 ∧ basicOpen g ≤ U := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,⟨g,rfl⟩,hg,hU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen x hx
  refine ⟨g, fun he => ?_, hU⟩
  subst g
  simp at hg

variable {ι : Type*} {D : ℕ}

/-- Proposition 2.1 after restriction to the affine graph of the lifted
family: the rational points in one nonempty open have uniformly finite fibres. -/
def UniformChart {R : Type*} (F : (ι → ℚ) → R) (B : ι → Fin D → ℤ) (d : ℕ) : Prop :=
  ∃ U : Opens (PrimeSpectrum (MvPolynomial (Fin D ⊕ ι) ℚ)),
    (U : Set (PrimeSpectrum (MvPolynomial (Fin D ⊕ ι) ℚ))).Nonempty ∧ ∃ C : ℕ,
      ∀ (c : ι → ℚ) (n : R) (S : Finset (Fin D → ℚ)),
        (∀ u ∈ S, F (c + liftQ B d u) = n ∧ rationalAffinePoint (Sum.elim u c) ∈ U) →
          #S ≤ C

theorem UniformChart.toUniformBound {R : Type*} {F : (ι → ℚ) → R}
    {B : ι → Fin D → ℤ} {d : ℕ} (h : UniformChart F B d) : UniformBound F B d := by
  obtain ⟨U,hn,C,hC⟩ := h
  obtain ⟨g,hg,hU⟩ := exists_basicOpen_in U hn
  refine ⟨g,hg,C,fun c n S hS => hC c n S (fun u hu => ?_)⟩
  obtain ⟨hf,hv⟩ := hS u hu
  exact ⟨hf,hU (rationalAffinePoint_mem_basicOpen _ g |>.mpr hv)⟩

/-- Conversely, the polynomial witness itself supplies the required open. -/
theorem UniformBound.toUniformChart {R : Type*} {F : (ι → ℚ) → R}
    {B : ι → Fin D → ℤ} {d : ℕ} (h : UniformBound F B d) : UniformChart F B d := by
  obtain ⟨g,hg,C,hC⟩ := h
  refine ⟨basicOpen g, ?_,C,fun c n S hS => hC c n S (fun u hu => ?_)⟩
  · let : Infinite ℚ := Infinite.of_injective ((↑) : ℕ → ℚ) Nat.cast_injective
    have he : ∃ x, eval x g ≠ 0 := by
      by_contra! hz
      exact hg (MvPolynomial.funext (by simpa using hz))
    obtain ⟨x,hx⟩ := he
    exact ⟨rationalAffinePoint x, (rationalAffinePoint_mem_basicOpen _ _).mpr hx⟩
  · exact ⟨(hS u hu).1,(rationalAffinePoint_mem_basicOpen _ _).mp (hS u hu).2⟩

/-- Chart form of the geometric obligation, quantified over the diagonal
forms in Section 3. Nonzero coefficients are part of the statement. -/
def DiagonalChartInput (k d : ℕ) : Prop :=
  ∀ a : Fin k → ℚ, (∀ i, a i ≠ 0) → ∃ B : Fin k → Fin (d*k-2) → ℤ,
    UniformChart (weightedForm k a) B d

/-- Relabelling the coordinates transports the polynomial and all uniformity
quantifiers. No new matrix hypothesis is introduced by choosing a block. -/
theorem UniformBound.reindex {κ R : Type*} (e : ι ≃ κ) {F : (ι → ℚ) → R}
    {B : ι → Fin D → ℤ} {d : ℕ} (hu : UniformBound F B d) :
    UniformBound (fun x : κ → ℚ => F (x ∘ e)) (fun j => B (e.symm j)) d := by
  classical
  obtain ⟨g,hg,C,hC⟩ := hu
  let e' := Equiv.sumCongr (Equiv.refl (Fin D)) e
  refine ⟨rename e' g, (map_ne_zero_iff _ (rename_injective _ e'.injective)).mpr hg,
    C,fun c n S hs => hC (c ∘ e) n S (fun u hu => ?_)⟩
  obtain ⟨hf,hv⟩ := hs u hu
  constructor
  · have he : (c + liftQ (fun j => B (e.symm j)) d u) ∘ e = c ∘ e + liftQ B d u := by
      funext i
      simp [liftQ]
    exact (congrArg F he).symm.trans hf
  · rw [eval_rename] at hv
    have he : (Sum.elim u c) ∘ e' = Sum.elim u (c ∘ e) := by
      funext j
      cases j <;> rfl
    rwa [he] at hv

theorem DiagonalChartInput.blocks {α : Type*} [Fintype α] [DecidableEq α]
    {k d : ℕ} (h : DiagonalChartInput k d) (a : α → ℚ) (ha : ∀ i, a i ≠ 0) :
    BlockUniformity k d (d*k-2) a := by
  intro J hJ
  let e : Fin k ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ)).symm
  obtain ⟨B,hB⟩ := h (fun i => a (e i)) (fun i => ha _)
  have hr := hB.toUniformBound.reindex e
  have hF : (fun x : J → ℚ => weightedForm k (fun i => a (e i)) (x ∘ e)) = weightedBlock k a J := by
    funext x
    exact e.sum_comp (fun j : J => a j * x j ^ k)
  rw [hF] at hr
  exact ⟨_,hr⟩

theorem DiagonalChartInput.signed {k d : ℕ} (h : DiagonalChartInput k d) :
    BlockUniformity k d (d*k-2) (sgn k) := by
  apply h.blocks
  rintro (i | i) <;> simp [sgn]

theorem hypothesisKstar_of_charts {k : ℕ} (hk : 3 ≤ k)
    (h : ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) : HypothesisKstar k :=
  hypothesisKstar_of_uniform (by omega) (fun d hd => (h d hd).signed)

theorem pointwise_of_charts {k : ℕ} (hk : 3 ≤ k)
    (h : ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : MvPolynomial (Fin k) ℚ, H ≠ 0 ∧ weightedPolynomial k (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations k n | eval (castVec x) H ≠ 0} : ℝ) ≤ A * (n : ℝ)^ε := by
  apply representations_off_hypersurface (by omega) _ hε
  intro d hd
  obtain ⟨B,hB⟩ := h d hd (fun _ => 1) (fun _ => one_ne_zero)
  exact ⟨B,hB.toUniformBound⟩

end BLWaring

end UnitAffineChart

-- BLWaring.Fourier
section UnitFourier
/-!
# Orthogonality for the Weyl sum

The character is exp(2πimt) on the unit interval. Orthogonality identifies
the actual analytic critical moment with the finite count in Theorem 1.2.
The same argument extracts any coefficient of any positive integral power.
-/

open Finset MeasureTheory ComplexConjugate
open scoped Interval

namespace BLWaring

noncomputable def phase (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * t)

@[continuity, fun_prop] theorem continuous_phase (m : ℤ) : Continuous (phase m) := by
  unfold phase
  fun_prop

@[simp] theorem phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]

theorem phase_add (m n : ℤ) (t : ℝ) : phase (m+n) t = phase m t * phase n t := by
  simp [phase, add_mul, Complex.exp_add]

theorem conj_phase (m : ℤ) (t : ℝ) : conj (phase m t) = phase (-m) t := by
  simp [phase, ← Complex.exp_conj, map_ofNat]

theorem integral_phase (m : ℤ) :
    (∫ t : ℝ in 0..1, phase m t) = if m = 0 then (1 : ℂ) else 0 := by
  split_ifs with hm
  · simp [hm]
  · unfold phase
    rw [integral_exp_mul_complex]
    · simp [Complex.exp_int_mul_two_pi_mul_I]
    · exact mul_ne_zero (by exact_mod_cast hm) (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)

private theorem phase_sum {ι : Type*} (s : Finset ι) (m : ι → ℤ) (t : ℝ) :
    phase (∑ i ∈ s, m i) t = ∏ i ∈ s, phase (m i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, phase_add, ih]

private theorem integrate_character_sum {ι : Type*} (s : Finset ι) (m : ι → ℤ) :
    (∫ t : ℝ in 0..1, ∑ i ∈ s, phase (m i) t) = (#{i ∈ s | m i = 0} : ℂ) := by
  classical
  rw [intervalIntegral.integral_finsetSum (fun i _ => (continuous_phase (m i)).intervalIntegrable ..)]
  simp [integral_phase, Finset.sum_boole]

noncomputable def weylSum (k P : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc (1 : ℤ) P, phase (x^k) t

@[continuity, fun_prop] theorem continuous_weylSum (k P : ℕ) : Continuous (weylSum k P) := by
  unfold weylSum
  fun_prop

theorem weylSum_pow (k s P : ℕ) (t : ℝ) :
    (weylSum k P t)^s = ∑ x ∈ liftBox s P, phase (∑ i : Fin s, x i ^ k) t := by
  simp only [weylSum, Finset.sum_pow', liftBox, phase_sum]

/-- Fourier coefficient extraction on the unit interval. -/
theorem integral_weyl_coefficient (k s P : ℕ) (n : ℤ) :
    (∫ t : ℝ in 0..1, (weylSum k P t)^s * phase (-n) t) =
      (#{x ∈ liftBox s P | ∑ i : Fin s, x i ^ k = n} : ℂ) := by
  have h (t : ℝ) : (weylSum k P t)^s * phase (-n) t =
      ∑ x ∈ liftBox s P, phase ((∑ i : Fin s, x i ^ k) - n) t := by
    simp [weylSum_pow, Finset.sum_mul, sub_eq_add_neg, phase_add]
  simp only [h]
  simpa only [sub_eq_zero] using
    (integrate_character_sum (liftBox s P) (fun x => (∑ i : Fin s, x i ^ k) - n))

private theorem norm_pow_as_pair_sum (k P : ℕ) (t : ℝ) :
    ((‖weylSum k P t‖ ^ (2*k) : ℝ) : ℂ) =
      ∑ p ∈ liftBox k P ×ˢ liftBox k P, phase (powerSum k p.1 - powerSum k p.2) t := by
  have h : ((‖weylSum k P t‖ ^ (2*k) : ℝ) : ℂ) =
      (weylSum k P t)^k * conj ((weylSum k P t)^k) := by
    rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul, Nat.mul_comm k 2]
  rw [h, weylSum_pow, map_sum, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [conj_phase, ← phase_add]
  rfl

/-- The orthogonality identity in §1 with the same normalisation and positive
box as in (1.1). -/
theorem integral_critical_moment (k P : ℕ) :
    (∫ t : ℝ in 0..1, ‖weylSum k P t‖ ^ (2*k)) = (Mk k P : ℝ) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_pow_as_pair_sum]
  rw [integrate_character_sum]
  simp only [sub_eq_zero]
  exact_mod_cast card_momentPairs k P

/-- Analytic statement of Theorem 1.2 for an arbitrary real height under the
geometric block input. -/
theorem analytic_moment_from_uniform (k d D : ℕ) (hd : d ≠ 0) (hD : D+2 = d*k)
    (hu : BlockUniformity k d D (sgn k)) :
    ∃ C : ℕ, ∀ P : ℝ, 1 ≤ P →
      (∫ t : ℝ in 0..1, ‖weylSum k ⌊P⌋₊ t‖ ^ (2*k)) ≤ C * P^((k : ℝ)+2/d) := by
  simpa only [integral_critical_moment] using moment_from_uniform k d D hd hD hu

end BLWaring

end UnitFourier

-- BLWaring.LiftedEquation
section UnitLiftedEquation
/-!
# The lifted projective equation and its Jacobian

The last coordinate is `none`. The other coordinates are `some h`.
The partial derivatives are derivatives of the actual multivariate
polynomial of (3.1), over any characteristic-zero field.
-/

open Finset MvPolynomial

namespace BLWaring.Geometry

variable {K : Type*} [Field K] {k D : ℕ}

def liftValue (B : Fin k → Fin D → K) (d : ℕ) (u : Fin D → K) : Fin k → K :=
  fun i => ∑ h, B i h * u h ^ d

def formValue (a : Fin k → K) (z : Fin k → K) : K := ∑ i, a i * z i^k

noncomputable def liftPolynomial (B : Fin k → Fin D → K) (d : ℕ) (c : Fin k → K) (i : Fin k) :
    MvPolynomial (Option (Fin D)) K :=
  (∑ h, C (B i h)*X (some h)^d) + C (c i)*X none^d

noncomputable def liftedEquation (B : Fin k → Fin D → K) (d : ℕ) (a c : Fin k → K) (n : K) :
    MvPolynomial (Option (Fin D)) K :=
  (∑ i, C (a i) * liftPolynomial B d c i ^ k) - C n * X none^(d*k)

def coordinates (u : Fin D → K) (w : K) : Option (Fin D) → K
  | none => w
  | some h => u h

@[simp] theorem eval_liftPolynomial (B : Fin k → Fin D → K) (d : ℕ) (c : Fin k → K) (i : Fin k)
    (u : Fin D → K) (w : K) :
    eval (coordinates u w) (liftPolynomial B d c i) = liftValue B d u i+c i*w^d := by
  simp [coordinates,liftPolynomial,liftValue]

@[simp] theorem eval_liftedEquation (B : Fin k → Fin D → K) (d : ℕ) (a c : Fin k → K)
    (n : K) (u : Fin D → K) (w : K) :
    eval (coordinates u w) (liftedEquation B d a c n) =
      formValue a (fun i => liftValue B d u i+c i*w^d) - n*w^(d*k) := by
  simp [liftedEquation,formValue,coordinates]

theorem eval_affineChart (B : Fin k → Fin D → ℤ) (d : ℕ) (a c : Fin k → ℚ) (n : ℚ) (u : Fin D → ℚ) :
    eval (coordinates u 1) (liftedEquation (fun i h => (B i h : ℚ)) d a c n) = 0 ↔
      formValue a (c + liftQ B d u) = n := by
  simp [liftValue,liftQ,formValue,Pi.add_apply,add_comm,sub_eq_zero]

theorem homogeneous_lift (B : Fin k → Fin D → K) (d : ℕ) (c : Fin k → K) (i : Fin k) :
    (liftPolynomial B d c i).IsHomogeneous d := by
  apply IsHomogeneous.add
  · apply IsHomogeneous.sum
    intro h _
    simpa using (isHomogeneous_C (Option (Fin D)) (B i h)).mul ((isHomogeneous_X K (some h)).pow d)
  · simpa using (isHomogeneous_C (Option (Fin D)) (c i)).mul ((isHomogeneous_X K (none : Option (Fin D))).pow d)

theorem homogeneous_equation (B : Fin k → Fin D → K) (d : ℕ) (a c : Fin k → K) (n : K) :
    (liftedEquation B d a c n).IsHomogeneous (d*k) := by
  apply IsHomogeneous.sub
  · apply IsHomogeneous.sum
    intro i _
    simpa [Nat.mul_comm] using (isHomogeneous_C (Option (Fin D)) (a i)).mul ((homogeneous_lift B d c i).pow k)
  · simpa using (isHomogeneous_C (Option (Fin D)) n).mul ((isHomogeneous_X K (none : Option (Fin D))).pow (d*k))

theorem pderiv_lift_some (B : Fin k → Fin D → K) (d : ℕ) (c : Fin k → K) (i : Fin k) (h : Fin D) :
    pderiv (some h) (liftPolynomial B d c i) = C (B i h) * ((d : MvPolynomial (Option (Fin D)) K) * X (some h)^(d-1)) := by
  classical
  simp [liftPolynomial,map_sum,pderiv_C_mul,pderiv_pow,pderiv_X,Pi.single_apply]

theorem pderiv_lift_none (B : Fin k → Fin D → K) (d : ℕ) (c : Fin k → K) (i : Fin k) :
    pderiv none (liftPolynomial B d c i) = C (c i) * ((d : MvPolynomial (Option (Fin D)) K) * X none^(d-1)) := by
  simp [liftPolynomial,map_sum,pderiv_C_mul,pderiv_pow,pderiv_X,Pi.single_apply]

/-- The directional derivative of the diagonal form at z. -/
def diagonalDerivative (a z v : Fin k → K) : K := ∑ i, a i*((k:K)*z i^(k-1))*v i

theorem pderiv_at_infinity (B : Fin k → Fin D → K) (d : ℕ) (hd : 2 ≤ d)
    (a c : Fin k → K) (n : K) (u : Fin D → K) (h : Fin D) :
    eval (coordinates u 0) (pderiv (some h) (liftedEquation B d a c n)) =
      (d:K)*(u h)^(d-1)*diagonalDerivative a (liftValue B d u) (fun i => B i h) := by
  classical
  simp only [liftedEquation,map_sub,map_sum,pderiv_C_mul,pderiv_pow,pderiv_lift_some,
    map_mul,map_natCast,map_pow,eval_liftPolynomial,zero_pow (by omega : d ≠ 0),
    mul_zero,add_zero,pderiv_X_of_ne (by simp : (none : Option (Fin D)) ≠ some h),
    map_zero,sub_zero,eval_C,eval_X,coordinates,diagonalDerivative,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem pderiv_w_at_infinity (B : Fin k → Fin D → K) (d : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (a c : Fin k → K) (n : K) (u : Fin D → K) :
    eval (coordinates u 0) (pderiv none (liftedEquation B d a c n)) = 0 := by
  have hdk : 2 ≤ d*k := by nlinarith
  simp [liftedEquation,map_sum,pderiv_C_mul,pderiv_pow,pderiv_lift_none,
    coordinates,zero_pow (by omega : d-1 ≠ 0),zero_pow (by omega : d*k-1 ≠ 0)]

end BLWaring.Geometry

end UnitLiftedEquation

-- BLWaring.SmoothCertificate
section UnitSmoothCertificate
/-!
# A determinant certifying absence of projective common zeros

For r homogeneous equations of degree e in r variables, index a square
coefficient matrix by monomials of degree r e + 1. Multiply one equation
for each monomial by the complementary monomial. Invertibility forces all
degree-(r e + 1) monomials to vanish at a common zero. At a diagonal tuple
of pure powers this matrix is diagonal. Its determinant commutes with every
coefficient specialization.
-/

open Finset MvPolynomial Matrix

namespace BLWaring.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def certDegree (ι : Type*) [Fintype ι] (e : ℕ) : ℕ := Fintype.card ι*e+1

abbrev Exponents (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  ↥((univ : Finset ι).finsuppAntidiag m)

theorem exponents_degree {m : ℕ} (x : Exponents ι m) : x.val.degree = m := by
  rw [Finsupp.degree_eq_sum]
  exact (mem_finsuppAntidiag.mp x.property).1

private theorem exists_big (e : ℕ) (x : Exponents ι (certDegree ι e)) : ∃ i, e ≤ x.val i := by
  classical
  by_contra! h
  have he := (mem_finsuppAntidiag.mp x.property).1
  have hle := sum_le_sum (s := (univ : Finset ι)) (g := fun _ => e) (fun i _ => (h i).le)
  simp [certDegree] at he hle
  omega

noncomputable def pivot (e : ℕ) (x : Exponents ι (certDegree ι e)) : ι := (exists_big e x).choose

noncomputable def residual (e : ℕ) (x : Exponents ι (certDegree ι e)) : ι →₀ ℕ :=
  x.val - Finsupp.single (pivot e x) e

theorem residual_add (e : ℕ) (x : Exponents ι (certDegree ι e)) :
    residual e x + Finsupp.single (pivot e x) e = x.val := by
  apply tsub_add_cancel_of_le
  intro i
  by_cases h : i = pivot e x
  · subst i
    simpa [pivot] using (exists_big e x).choose_spec
  · simp [Ne.symm h]

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def certificateRow (e : ℕ) (g : ι → MvPolynomial ι R)
    (x : Exponents ι (certDegree ι e)) : MvPolynomial ι R :=
  monomial (residual e x) 1 * g (pivot e x)

noncomputable def certificateMatrix (e : ℕ) (g : ι → MvPolynomial ι R) :
    Matrix (Exponents ι (certDegree ι e)) (Exponents ι (certDegree ι e)) R :=
  Matrix.of fun x y => (certificateRow e g x).coeff y.val

theorem map_certificate (f : R →+* S) (e : ℕ) (g : ι → MvPolynomial ι R) :
    f (certificateMatrix e g).det = (certificateMatrix e (fun j => (g j).map f)).det := by
  rw [f.map_det]
  congr 1
  ext x y
  change f ((certificateRow e g x).coeff y.val) = _
  rw [← coeff_map]
  simp [certificateRow,certificateMatrix,Matrix.of_apply]

theorem homogeneous_row (e : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ j, (g j).IsHomogeneous e)
    (x : Exponents ι (certDegree ι e)) : (certificateRow e g x).IsHomogeneous (certDegree ι e) := by
  have h := congrArg Finsupp.degree (residual_add e x)
  simp only [map_add,Finsupp.degree_single,exponents_degree] at h
  rw [← h]
  exact (isHomogeneous_monomial (1:R) rfl).mul (hg _)

theorem eval_homogeneous_as_sum {m : ℕ} (p : MvPolynomial ι R) (hp : p.IsHomogeneous m)
    (y : ι → R) : eval y p = ∑ b : Exponents ι m, p.coeff b.val * eval y (monomial b.val 1) := by
  classical
  rw [← Finset.sum_subtype ((univ : Finset ι).finsuppAntidiag m) (fun _ => Iff.rfl)
    (fun b => p.coeff b * eval y (monomial b 1))]
  have hsub : p.support ⊆ (univ : Finset ι).finsuppAntidiag m := by
    intro b hb
    apply mem_finsuppAntidiag.mpr
    refine ⟨?_,subset_univ _⟩
    rw [← Finsupp.degree_eq_sum]
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hb)
  rw [← Finset.sum_subset hsub (fun i _ hi => by simp [notMem_support_iff.mp hi])]
  conv_lhs => rw [p.as_sum,map_sum]
  apply sum_congr rfl
  intro b _
  simp [eval_monomial]

/-- A nonzero determinant rules out every nonzero common zero over a field. -/
theorem zero_of_certificate {K : Type*} [Field K] (e : ℕ) (g : ι → MvPolynomial ι K)
    (hg : ∀ j, (g j).IsHomogeneous e) (hn : (certificateMatrix e g).det ≠ 0)
    (y : ι → K) (hy : ∀ j, eval y (g j) = 0) : y = 0 := by
  classical
  let v := fun b : Exponents ι (certDegree ι e) => eval y (monomial b.val 1)
  have he : (certificateMatrix e g).mulVec v = 0 := by
    funext x
    change (∑ b, (certificateRow e g x).coeff b.val * v b) = 0
    rw [show (∑ b, (certificateRow e g x).coeff b.val * v b) = eval y (certificateRow e g x)
      from (eval_homogeneous_as_sum _ (homogeneous_row _ _ hg x) y).symm]
    simp [certificateRow, hy]
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hn he
  ext i
  let bi : Exponents ι (certDegree ι e) := ⟨Finsupp.single i (certDegree ι e), by
    simp⟩
  have hi := congrFun hv bi
  change eval y (monomial (Finsupp.single i (certDegree ι e)) 1) = 0 at hi
  rw [← X_pow_eq_monomial,map_pow,eval_X] at hi
  exact eq_zero_of_pow_eq_zero hi

/-- At the coordinate diagonal, the determinant is a product of nonzero entries. -/
theorem certificate_pure_powers (e : ℕ) (b : ι → R) :
    certificateMatrix e (fun j => C (b j)*X j^e) = Matrix.diagonal (fun x => b (pivot e x)) := by
  classical
  ext x y
  change (monomial (residual e x) 1*(C (b (pivot e x))*X (pivot e x)^e)).coeff y.val = _
  rw [X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,residual_add]
  by_cases h : x = y
  · subst y
    simp
  · have h' : x.val ≠ y.val := fun he => h (Subtype.ext he)
    simp [coeff_monomial,h,h']

end BLWaring.Geometry

end UnitSmoothCertificate

-- BLWaring.Infinity
section UnitInfinity
/-!
# The locus at infinity in Proposition 3.1

The column conditions give both the precise Jacobian exceptional locus and
the submersion to the transverse equation. All rank assertions below are
about linear maps of finite-dimensional vector spaces.
-/

open Finset MvPolynomial Matrix
open scoped Matrix

namespace BLWaring.Geometry

variable {K : Type*} [Field K] {k D : ℕ}

abbrev col (B : Fin k → Fin D → K) (h : Fin D) : Fin k → K := fun i => B i h

def columnSpan (B : Fin k → Fin D → K) (S : Finset (Fin D)) : Submodule K (Fin k → K) :=
  Submodule.span K (col B '' (S : Set (Fin D)))

/-- (B1) on all subsets of at most k columns. When D≥k this is equivalent
to independence on the k-element subsets. -/
def IndependentColumns (B : Fin k → Fin D → K) : Prop :=
  ∀ S : Finset (Fin D), #S ≤ k → LinearIndependent K (fun h : S => col B h)

/-- (B2) in homogeneous affine coordinates, using the derivative of F on
the column span. The case of a single column is included. -/
def TransverseColumns (a : Fin k → K) (B : Fin k → Fin D → K) : Prop :=
  ∀ S : Finset (Fin D), #S < k → ∀ z ∈ columnSpan B S, z ≠ 0 → formValue a z = 0 →
    ∃ h ∈ S, diagonalDerivative a z (col B h) ≠ 0

theorem spans_of_card_ge {B : Fin k → Fin D → K} (hB : IndependentColumns B)
    (S : Finset (Fin D)) (hS : k ≤ #S) : columnSpan B S = ⊤ := by
  classical
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq hS
  have hli := hB T hT.le
  have hcard : Fintype.card T = Module.finrank K (Fin k → K) := by simpa using hT
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro x ⟨j,rfl⟩
  exact ⟨j,hTS j.property,rfl⟩

noncomputable def active (u : Fin D → K) : Finset (Fin D) := by
  classical
  exact univ.filter fun h => u h ≠ 0

@[simp] theorem mem_active (u : Fin D → K) (h : Fin D) : h ∈ active u ↔ u h ≠ 0 := by
  classical
  simp [active]

theorem lift_eq_sum_active (B : Fin k → Fin D → K) {d : ℕ} (hd : 0 < d) (u : Fin D → K) :
    liftValue B d u = ∑ h ∈ active u, u h ^ d • col B h := by
  classical
  ext i
  simp only [liftValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (active u)) (fun h _ hh => by
    have h0 : u h = 0 := by simpa using hh
    simp [h0,zero_pow hd.ne'])]
  simp [col,mul_comm]

theorem lift_mem_span (B : Fin k → Fin D → K) {d : ℕ} (hd : 0 < d) (u : Fin D → K) :
    liftValue B d u ∈ columnSpan B (active u) := by
  rw [lift_eq_sum_active B hd]
  apply Submodule.sum_mem
  intro h hh
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h,hh,rfl⟩)

noncomputable def gradient (a z : Fin k → K) : (Fin k → K) →ₗ[K] K :=
  ∑ i, (a i*((k:K)*z i^(k-1))) • LinearMap.proj i

@[simp] theorem gradient_apply (a z v : Fin k → K) : gradient a z v = diagonalDerivative a z v := by
  simp [gradient,diagonalDerivative,LinearMap.sum_apply]

theorem gradient_nonzero [CharZero K] (hk : 0 < k) (a z : Fin k → K)
    (ha : ∀ i, a i ≠ 0) (hz : z ≠ 0) : gradient a z ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by simpa [_root_.funext_iff] using hz
  intro he
  have h := DFunLike.congr_fun he (Pi.single i 1)
  simp [diagonalDerivative,Pi.single_apply,ha i,hi,Nat.cast_ne_zero.mpr hk.ne'] at h

theorem not_annihilate_spanning {B : Fin k → Fin D → K} {S : Finset (Fin D)}
    (hspan : columnSpan B S = ⊤) {g : (Fin k → K) →ₗ[K] K} (hg : g ≠ 0) :
    ∃ h ∈ S, g (col B h) ≠ 0 := by
  classical
  by_contra! zero
  have hle : columnSpan B S ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro x ⟨h,hh,rfl⟩
    exact zero h hh
  rw [hspan] at hle
  apply hg
  apply LinearMap.ext
  intro x
  exact hle (Submodule.mem_top : x ∈ (⊤ : Submodule K (Fin k → K)))

/-- Off Z, at least one partial derivative with respect to u is nonzero. -/
theorem nonsingular_at_infinity [CharZero K] {a : Fin k → K} {B : Fin k → Fin D → K}
    (hk : 1 ≤ k) {d : ℕ} (hd : 2 ≤ d) (ha : ∀ i, a i ≠ 0) (hB : IndependentColumns B)
    (hT : TransverseColumns a B) (c : Fin k → K) (n : K) (u : Fin D → K)
    (hF : formValue a (liftValue B d u) = 0) (hz : liftValue B d u ≠ 0) :
    ∃ h : Fin D, eval (coordinates u 0) (pderiv (some h) (liftedEquation B d a c n)) ≠ 0 := by
  let z := liftValue B d u
  have hit : ∃ h ∈ active u, diagonalDerivative a z (col B h) ≠ 0 := by
    rcases lt_or_ge #(active u) k with hs | hs
    · exact hT _ hs _ (lift_mem_span B (by omega) u) hz hF
    · simpa only [gradient_apply] using not_annihilate_spanning (spans_of_card_ge hB _ hs)
        (gradient_nonzero hk a z ha hz)
  obtain ⟨h,hh,hg⟩ := hit
  refine ⟨h, ?_⟩
  rw [pderiv_at_infinity _ _ hd]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ((mem_active u h).mp hh))) hg

/-- An affine cone point on Z has at least k+1 active coordinates. -/
theorem many_active_of_zero {B : Fin k → Fin D → K} (hB : IndependentColumns B) {d : ℕ}
    (hd : 0 < d) (u : Fin D → K) (hu : u ≠ 0) (hz : liftValue B d u = 0) :
    k < #(active u) := by
  classical
  by_contra! hs
  have hl := (Fintype.linearIndependent_iff.mp (hB _ hs)) (fun h : active u => u h ^ d)
  have he : (∑ h : active u, u h ^ d • col B h) = 0 := by
    rw [← hz,lift_eq_sum_active B hd u]
    exact (Finset.sum_subtype (active u) (fun x => (Iff.rfl : x ∈ active u ↔ x ∈ active u)) (fun j => u j ^ d • col B j)).symm
  obtain ⟨h,hh⟩ : ∃ h, u h ≠ 0 := by simpa [_root_.funext_iff] using hu
  exact (pow_ne_zero d hh) (hl he ⟨h,(mem_active u h).mpr hh⟩)

noncomputable def liftJacobian (B : Fin k → Fin D → K) (d : ℕ) (u : Fin D → K) :
    (Fin D → K) →ₗ[K] (Fin k → K) :=
  Matrix.mulVecLin (Matrix.of fun i h => B i h * ((d:K)*u h^(d-1)))

/-- At a point of Z, the differential of L has full row rank. -/
theorem liftJacobian_surjective [CharZero K] {B : Fin k → Fin D → K} (hB : IndependentColumns B)
    {d : ℕ} (hd : 0 < d) (u : Fin D → K) (hu : u ≠ 0) (hz : liftValue B d u = 0) :
    Function.Surjective (liftJacobian B d u) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← spans_of_card_ge hB _ (many_active_of_zero hB hd u hu hz).le]
  apply Submodule.span_le.mpr
  rintro x ⟨h,hh,rfl⟩
  let b := (d:K)*u h^(d-1)
  have hb : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ ((mem_active u h).mp hh))
  refine ⟨Pi.single h b⁻¹, ?_⟩
  ext i
  simp [liftJacobian,Matrix.mulVec, dotProduct,Pi.single_apply,col]
  change B i h * b * b⁻¹ = B i h
  field_simp

/-- The radial direction is in the kernel when L(u)=0. -/
theorem liftJacobian_radial (B : Fin k → Fin D → K) {d : ℕ} (hd : 0 < d) (u : Fin D → K) :
    liftJacobian B d u u = (d:K) • liftValue B d u := by
  ext i
  simp only [liftJacobian,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Pi.smul_apply,smul_eq_mul,liftValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have he : u h^(d-1) * u h = u h ^ d := by rw [← pow_succ]; congr 1; omega
  linear_combination (B i h * d) * he

end BLWaring.Geometry

end UnitInfinity

-- BLWaring.IntegralColumns
section UnitIntegralColumns
/-!
# Integral matrices satisfying (B1) and (B2)

For each column subset, a minor tests independence and a coefficient
determinant tests the gradient of the restricted form. Both determinants
are nonzero on a coordinate frame. The product of these polynomials
therefore admits a nonzero specialization on the integer grid. This
constructs one matrix that works over the chosen characteristic-zero
field, in particular over the complex numbers.
-/

open Finset MvPolynomial Matrix

namespace BLWaring.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k D : ℕ}
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def rowForm (B : Fin k → ι → R) (i : Fin k) : MvPolynomial ι R :=
  ∑ j, C (B i j)*X j

noncomputable def restrictedGradient (a : Fin k → R) (B : Fin k → ι → R) (j : ι) :
    MvPolynomial ι R :=
  ∑ i, C (a i*(k:R)*B i j)*rowForm B i ^ (k-1)

omit [DecidableEq ι] in
theorem map_restrictedGradient (f : R →+* S) (a : Fin k → R) (B : Fin k → ι → R) (j : ι) :
    (restrictedGradient a B j).map f =
      restrictedGradient (fun i => f (a i)) (fun i h => f (B i h)) j := by
  simp [restrictedGradient,rowForm]

omit [DecidableEq ι] in
theorem homogeneous_restrictedGradient (a : Fin k → R) (B : Fin k → ι → R) (j : ι) :
    (restrictedGradient a B j).IsHomogeneous (k-1) := by
  apply IsHomogeneous.sum
  intro i _
  have hr : (rowForm B i).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro h _
    simpa using (isHomogeneous_C ι (B i h)).mul (isHomogeneous_X R h)
  simpa using (isHomogeneous_C ι (a i*(k:R)*B i j)).mul (hr.pow (k-1))

noncomputable def columnTest (e : ι ↪ Fin k) (a : Fin k → R) (B : Fin k → ι → R) : R :=
  (Matrix.of (fun i j : ι => B (e i) j)).det * (certificateMatrix (k-1) (restrictedGradient a B)).det

theorem map_columnTest (f : R →+* S) (e : ι ↪ Fin k) (a : Fin k → R) (B : Fin k → ι → R) :
    f (columnTest e a B) = columnTest e (fun i => f (a i)) (fun i j => f (B i j)) := by
  simp only [columnTest,map_mul,f.map_det (Matrix.of _),map_certificate,map_restrictedGradient]
  rfl

def coordinateFrame (e : ι ↪ Fin k) (i : Fin k) (j : ι) : R := if e j = i then 1 else 0

theorem row_coordinateFrame (e : ι ↪ Fin k) (j : ι) :
    rowForm (coordinateFrame e : Fin k → ι → R) (e j) = X j := by
  classical
  simp [rowForm,coordinateFrame,apply_ite]

theorem restricted_coordinateFrame (e : ι ↪ Fin k) (a : Fin k → R) (j : ι) :
    restrictedGradient a (coordinateFrame e) j = C (a (e j)*(k:R))*X j^(k-1) := by
  classical
  rw [restrictedGradient,Finset.sum_eq_single (e j)]
  · simp [coordinateFrame,row_coordinateFrame]
  · intro i _ hi
    simp [coordinateFrame,Ne.symm hi]
  · simp

theorem test_coordinateFrame {K : Type*} [Field K] [CharZero K] (hk : 0 < k)
    (e : ι ↪ Fin k) (a : Fin k → K) (ha : ∀ i, a i ≠ 0) :
    columnTest e a (coordinateFrame e) ≠ 0 := by
  classical
  have h1 : Matrix.of (fun i j => (coordinateFrame e (e i) j : K)) = 1 := by
    ext i j
    simp [coordinateFrame, Matrix.one_apply,eq_comm]
  have hg : restrictedGradient a (coordinateFrame e) = fun j => C (a (e j)*(k:K))*X j^(k-1) :=
    funext (restricted_coordinateFrame e a)
  rw [columnTest,h1,Matrix.det_one,one_mul,hg,certificate_pure_powers,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun x _ => mul_ne_zero (ha _) (Nat.cast_ne_zero.mpr hk.ne')

/-- A column test has its advertised two consequences over the coefficient field. -/
theorem consequences_of_test {K : Type*} [Field K] (e : ι ↪ Fin k) (a : Fin k → K)
    (B : Fin k → ι → K) (htest : columnTest e a B ≠ 0) :
    LinearIndependent K (fun h => fun i => B i h) ∧
    (∀ z ∈ Submodule.span K (Set.range (fun h i => B i h)), z ≠ 0 →
      ∃ h, diagonalDerivative a z (fun i => B i h) ≠ 0) := by
  classical
  obtain ⟨hminor,hcert⟩ := mul_ne_zero_iff.mp htest
  refine ⟨?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro v hv
    have hM : (Matrix.of fun i j => B (e i) j).mulVec v = 0 := by
      funext i
      have h := congrFun hv (e i)
      simpa [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm] using h
    exact fun j => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hminor hM) j
  · intro z hz hne
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz
    by_contra! h
    have hg : ∀ j, eval v (restrictedGradient a B j) = 0 := by
      intro j
      rw [← hv] at h
      simpa [restrictedGradient,rowForm,diagonalDerivative,Finset.sum_apply,
        mul_comm,mul_left_comm,mul_assoc] using h j
    have h0 := zero_of_certificate (k-1) _ (homogeneous_restrictedGradient a B) hcert v hg
    subst v
    exact hne (by simpa using hv.symm)

noncomputable def embedRows (J : Finset (Fin D)) (h : #J ≤ k) : J ↪ Fin k :=
  (J.equivFinOfCardEq rfl).toEmbedding.trans (Fin.castLEEmb h)

private noncomputable def subsetTest {K : Type*} [Field K] (a : Fin k → K) (J : Finset (Fin D)) :
    MvPolynomial (Fin k × Fin D) K :=
  if h : #J ≤ k then columnTest (embedRows J h) (fun i => C (a i))
    (fun i j => X (i,j.val)) else 1

private theorem subsetTest_ne {K : Type*} [Field K] [CharZero K] (hk : 0 < k)
    (a : Fin k → K) (ha : ∀ i, a i ≠ 0) (J : Finset (Fin D)) : subsetTest a J ≠ 0 := by
  classical
  unfold subsetTest
  split_ifs with h
  · let e := embedRows J h
    let w : Fin k × Fin D → K := fun p => if hj : p.2 ∈ J then coordinateFrame e p.1 ⟨p.2,hj⟩ else 0
    intro he
    have H := congrArg (eval w) he
    rw [map_zero,map_columnTest] at H
    apply test_coordinateFrame hk e a ha
    simpa [w,e] using H
  · exact one_ne_zero

/-- A nonzero polynomial on affine space over a characteristic-zero field
has a nonvanishing specialization with every coordinate a natural integer. -/
theorem exists_natural_specialization {K σ : Type*} [Field K] [CharZero K] (p : MvPolynomial σ K)
    (hp : p ≠ 0) : ∃ t : σ → ℕ, eval (fun i => (t i:K)) p ≠ 0 := by
  classical
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℕ → K))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  choose t ht using fun i => hx i (Set.mem_univ i)
  have h : (fun i => (t i:K)) = x := funext ht
  simpa [h] using he t

/-- Integral specialization can also avoid a further prescribed nonzero
polynomial in all matrix entries. -/
theorem exists_good_matrix_avoiding {K : Type*} [Field K] [CharZero K] (hk : 0 < k)
    (a : Fin k → K) (ha : ∀ i, a i ≠ 0) (D : ℕ) (Q : MvPolynomial (Fin k × Fin D) K) (hQ : Q ≠ 0) :
    ∃ t : Fin k × Fin D → ℕ, eval (fun p => (t p:K)) Q ≠ 0 ∧
      ∀ (J : Finset (Fin D)) (h : #J ≤ k),
        columnTest (embedRows J h) a (fun i j => (t (i,j.val):K)) ≠ 0 := by
  classical
  let P := ∏ J : Finset (Fin D), subsetTest a J
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun J _ => subsetTest_ne hk a ha J
  obtain ⟨t,ht⟩ := exists_natural_specialization (Q*P) (mul_ne_zero hQ hP)
  rw [map_mul,mul_ne_zero_iff] at ht
  refine ⟨t,ht.1,?_⟩
  have hprod : ∀ J : Finset (Fin D), eval (fun i => (t i:K)) (subsetTest a J) ≠ 0 := by
    simpa [P,map_prod,Finset.prod_ne_zero_iff] using ht.2
  intro J h
  simpa [subsetTest,h,map_columnTest] using hprod J

/-- Nonvanishing of all the minors and gradient determinants implies both
column conditions over any field in which the determinants are nonzero. -/
theorem column_conditions_of_tests {K : Type*} [Field K] (a : Fin k → K) (B : Fin k → Fin D → K)
    (htest : ∀ (J : Finset (Fin D)) (h : #J ≤ k),
      columnTest (embedRows J h) a (fun i j => B i j) ≠ 0) : IndependentColumns B ∧ TransverseColumns a B := by
  classical
  constructor
  · exact fun J h => (consequences_of_test _ a _ (htest J h)).1
  · intro J h z hz hne _
    have he : col B '' (J : Set (Fin D)) = Set.range (fun (j : J) i => B i j) :=
      Set.image_eq_range ..
    change z ∈ Submodule.span K (col B '' (J : Set (Fin D))) at hz
    rw [he] at hz
    obtain ⟨j,hj⟩ := (consequences_of_test _ a _ (htest J h.le)).2 z hz hne
    exact ⟨j,j.property,hj⟩

/-- Existence of a single integral coefficient matrix satisfying both (B1)
and (B2), simultaneously on every subset, over the chosen field. -/
theorem exists_integral_columns {K : Type*} [Field K] [CharZero K] (hk : 0 < k)
    (a : Fin k → K) (ha : ∀ i, a i ≠ 0) (D : ℕ) :
    ∃ B : Fin k → Fin D → ℤ, let BK := fun i h => (B i h : K)
      IndependentColumns BK ∧ TransverseColumns a BK := by
  obtain ⟨t,_,ht⟩ := exists_good_matrix_avoiding hk a ha D 1 one_ne_zero
  exact ⟨fun i h => (t (i,h):ℤ), by simpa using column_conditions_of_tests a _ ht⟩

end BLWaring.Geometry

end UnitIntegralColumns
