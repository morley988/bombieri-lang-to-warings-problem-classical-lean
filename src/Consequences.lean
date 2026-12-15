import ArcEstimates
import LocalAlgebra

-- WaringApplication
section UnitWaringApplication
/-! Reconnect the all-degree chart theorem to the earlier analytic and local deductions. -/
open BLWaring WaringInput.UniformPoints.PointBounds Filter
open scoped Topology
namespace DiagonalUniform
noncomputable section

theorem Kstar (h : Lang) (q : ℕ) (hq : 3 ≤ q) : HypothesisKstar q :=
  (all_degrees h q hq).2.1

theorem waring (h : Lang) (q : ℕ) (hq : 3 ≤ q) :
    (¬ IsPowerOfTwo q → G q ≤ 2*q+1) ∧ (IsPowerOfTwo q → G q = 4*q) :=
  waring_of_Kstar hq (Kstar h q hq)

theorem small_powers (h : Lang) :
    G 5 ≤ 11 ∧ G 6 ≤ 13 ∧ G 7 ≤ 15 ∧ G 8 = 32 :=
  waring_small_of_Kstar (Kstar h 5 (by decide)) (Kstar h 6 (by decide))
    (Kstar h 7 (by decide)) (Kstar h 8 (by decide))

theorem limit_superior (h : Lang) :
    limsup (fun q : ℕ => (G q:ℝ)/q) atTop = 4 :=
  waring_limsup_of_Kstar (Kstar h)

theorem ordered_asymptotic (h : Lang) {q s : ℕ} (hq : 3 ≤ q) (hs : 2*q < s) :
    Tendsto (fun n : ℕ => (representationCount q s n : ℂ) / (((n:ℝ)^((s:ℝ)/q-1):ℝ):ℂ)
      - singularSeries q s n * ((Real.Gamma (1+1/(q:ℝ))^s / Real.Gamma ((s:ℝ)/q):ℝ):ℂ))
      atTop (𝓝 0) :=
  representation_asymptotic_gamma (by omega) hs (Kstar h q hq)

#print axioms waring
#print axioms small_powers
#print axioms limit_superior
#print axioms ordered_asymptotic
#check @waring
#check @small_powers
#check @limit_superior
#check @ordered_asymptotic

end
end DiagonalUniform

end UnitWaringApplication

