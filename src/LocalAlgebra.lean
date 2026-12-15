import Determinants
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Smooth.RegularSmooth

-- Use the same upstream development as the Bombieri–Lang theorem.
section UnitProvider
open WaringInput WaringInput.UniformPoints.PointBounds
namespace CubicUniform
noncomputable section

theorem finite_normalization : FiniteNormalization := by
  intro k A E _ _ _ _ _ _ _ _ _
  let B := integralClosure A E
  have : Algebra.EssFiniteType A E :=
    .of_isLocalization _ (nonZeroDivisors A)
  refine (RingHom.finite_algebraMap (A := A) (B := B)).mp ?_
  exact RingHom.IsIntegral.finite_of_into_field (g := B.val.toRingHom) (u := algebraMap k A)
    (fun _ => Algebra.IsIntegral.isIntegral (R := A) _)
    (RingHom.finiteType_algebraMap.mpr inferInstance) Subtype.val_injective
    ((RingHom.essFiniteType_algebraMap.mpr (inferInstance : Algebra.EssFiniteType k A)).comp
      (RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType A E›))

theorem regular_implies_smooth : RegularSmooth := by
  intro k R _ _ _ _ _ _ _
  apply RingHom.formallySmooth_algebraMap.mp
  exact RingHom.FormallySmooth.of_regular (RingHom.essFiniteType_algebraMap.mpr inferInstance)

theorem lift_theorem : LiftTheorem :=
  normalized_lift finite_normalization regular_implies_smooth

/-- Only the exceptional-cover conjunct of the announced statement is needed. -/
theorem sixth (lang : Lang) : CubicMoment := sixth_of_lift lang lift_theorem

/-- Adapter for the full archived headline statement. -/
theorem sixth_from_announcement (h : Statement) : CubicMoment := sixth h.2.1

#print axioms finite_normalization
#print axioms regular_implies_smooth
#print axioms lift_theorem
#print axioms sixth
#print axioms sixth_from_announcement
#check @sixth
#check @sixth_from_announcement

end
end CubicUniform

end UnitProvider

-- GeneralProvider
section UnitGeneralProvider
/-! The conditional critical moment theorem, uniform in the degree.
The single imported hypothesis is the announced exceptional-cover assertion. -/
open BLWaring WaringInput WaringInput.UniformPoints.PointBounds Finset
namespace DiagonalUniform
noncomputable section

theorem all_degrees (h : Lang) :
    ∀ q : ℕ, 3 ≤ q → (∀ d : ℕ, 2 ≤ d → DiagonalChartInput q d) ∧ HypothesisKstar q ∧ Moment q :=
  all_from_algebra h CubicUniform.finite_normalization CubicUniform.regular_implies_smooth

theorem announced_all_degrees (h : Statement) :
    ∀ q : ℕ, 3 ≤ q → (∀ d : ℕ, 2 ≤ d → DiagonalChartInput q d) ∧ HypothesisKstar q ∧ Moment q :=
  all_degrees h.2.1

theorem pointwise (h : Lang) (q : ℕ) (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : MvPolynomial (Fin q) ℚ, H ≠ 0 ∧ weightedPolynomial q (fun _ => 1) ∣ H ∧
      ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
        (#{x ∈ representations q n | MvPolynomial.eval (castVec x) H ≠ 0} : ℝ) ≤
          A * (n : ℝ)^ε :=
  all_pointwise h CubicUniform.lift_theorem q hq hε

/-- An independent derivation of the cubic specialization from the arbitrary-weight proof. -/
theorem another_sixth (h : Lang) : CubicUniform.CubicMoment := by
  have hm := (all_degrees h 3 (by decide)).2.2
  simpa only [Moment,CubicUniform.CubicMoment, Nat.cast_ofNat,show 2 * (3 : ℕ) = 6 by decide] using hm

#print axioms all_degrees
#print axioms pointwise
#print axioms another_sixth
#check @all_degrees

end
end DiagonalUniform

end UnitGeneralProvider
