import Consequences
import Statements.UniformBombieriLangProved

open BLWaring Filter Finset
open scoped Topology
namespace WaringCore

theorem statement_eq : UniformBombieriLang.Statement = WaringInput.Statement := rfl

theorem cover : WaringInput.UniformPoints.PointBounds.Lang :=
  (show WaringInput.Statement from w823025.w765667).2.1

theorem sixth : CubicUniform.CubicMoment :=
  CubicUniform.sixth cover

theorem sixth_explicit :
    ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ P : ℝ, 1 ≤ P →
      (∫ t : ℝ in 0..1, ‖∑ x ∈ Finset.Icc (1 : ℤ) (⌊P⌋₊ : ℤ),
        Complex.exp (((x^3 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * t)‖ ^ 6)
      ≤ A * P ^ (3 + ε) :=
  sixth

theorem all_degrees (k : ℕ) (hk : 3 ≤ k) :
    (∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) ∧
      HypothesisKstar k ∧ DiagonalUniform.Moment k :=
  DiagonalUniform.all_degrees cover k hk

theorem uniform_polynomial (k d : ℕ) (hk : 3 ≤ k) (hd : 2 ≤ d)
    (a : Fin k → ℚ) (ha : ∀ i, a i ≠ 0) :
    ∃ B : Fin k → Fin (d*k-2) → ℤ, UniformBound (weightedForm k a) B d := by
  obtain ⟨B,h⟩ := (all_degrees k hk).1 d hd a ha
  exact ⟨B,h.toUniformBound⟩

theorem Kstar (k : ℕ) (hk : 3 ≤ k) : HypothesisKstar k :=
  (all_degrees k hk).2.1

theorem moments (k : ℕ) (hk : 3 ≤ k) : DiagonalUniform.Moment k :=
  (all_degrees k hk).2.2

theorem sixth_via_all_degrees : CubicUniform.CubicMoment :=
  DiagonalUniform.another_sixth cover

theorem pointwise (k : ℕ) (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : MvPolynomial (Fin k) ℚ, H ≠ 0 ∧ weightedPolynomial k (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations k n | MvPolynomial.eval (castVec x) H ≠ 0} : ℝ) ≤
          A * (n : ℝ)^ε :=
  DiagonalUniform.pointwise cover k hk hε

theorem waring (k : ℕ) (hk : 3 ≤ k) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) :=
  waring_of_Kstar hk (Kstar k hk)

theorem small_powers : G 5 ≤ 11 ∧ G 6 ≤ 13 ∧ G 7 ≤ 15 ∧ G 8 = 32 :=
  DiagonalUniform.small_powers cover

theorem octic : G 8 = 32 :=
  (waring 8 (by decide)).2 ⟨3,by decide⟩

end WaringCore
