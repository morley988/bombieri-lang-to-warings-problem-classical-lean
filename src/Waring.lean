import Positive
import Statements.UniformBombieriLangProved

open BLWaring Filter Finset
open scoped Topology
namespace WaringClosed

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

theorem positive (k s : ℕ) (hk : 3 ≤ k) (hs : 2*k < s) (h : PrimitiveLocal k s) :
    ∃ N : ℕ, ∀ n ≥ N, PositivePowers k s n :=
  positive_of_arcs (by omega : 1 ≤ k) (classicalArcEstimates_proved (by omega))
    s hs (Kstar k hk) h

theorem positive_widths (k : ℕ) (hk : 3 ≤ k) :
    (¬ IsPowerOfTwo k → ∃ N : ℕ, ∀ n ≥ N, PositivePowers k (2*k+1) n) ∧
    (IsPowerOfTwo k → ∃ N : ℕ, ∀ n ≥ N, PositivePowers k (4*k) n) :=
  ⟨fun hn => positive k _ hk (by omega) ((localWidths_proved hk).2 hn),
   fun hp => positive k _ hk (by omega) ((localWidths_proved hk).1 hp)⟩

theorem octic_explicit :
    (∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin 32 → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i ^ 8) = n) ∧
    (∀ N : ℕ, ∃ n ≥ N, ∀ s : ℕ, s < 32 → ¬ ∃ x : Fin s → ℕ, (∑ i, x i ^ 8) = n) := by
  exact ⟨(positive_widths 8 (by decide)).2 ⟨3,by decide⟩,
    exists_large_not_isSumOfPowers 3 (by decide)⟩

theorem limit_superior : limsup (fun k : ℕ => (G k : ℝ) / k) atTop = 4 :=
  DiagonalUniform.limit_superior cover

theorem ordered_asymptotic {k s : ℕ} (hk : 3 ≤ k) (hs : 2*k < s) :
    Tendsto (fun n : ℕ => (representationCount k s n : ℂ) / (((n:ℝ)^((s:ℝ)/k-1):ℝ):ℂ)
      - singularSeries k s n * ((Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k):ℝ):ℂ))
      atTop (𝓝 0) :=
  DiagonalUniform.ordered_asymptotic cover hk hs

end WaringClosed
