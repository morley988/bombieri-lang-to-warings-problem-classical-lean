import Foundations
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- BLWaring.MinorArcs
section UnitMinorArcs
/-!
# A critical moment and a Weyl saving on the minor arcs

The loss in the critical mean is absorbed by the extra variables. The
unit-interval set integral is compared with the actual finite-count moment
using orthogonality, with no assumption on the sign of the Fourier integral.
-/

open Finset Filter MeasureTheory Set
open scoped Interval

namespace BLWaring

/-- The converse comparison in (1.2) converts Hypothesis K* to the analytic
moment with an arbitrarily small positive exponent loss. -/
theorem moment_epsilon_of_Kstar {k : ℕ} (hk : 1 ≤ k) (hK : HypothesisKstar k)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
    (Mk k ⌊P⌋₊ : ℝ) ≤ C * P^((k : ℝ)+ε) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let η := ε/(k:ℝ)
  have hη : 0 < η := div_pos hε hk'
  obtain ⟨A,hA⟩ := hK η hη
  refine ⟨(A+1 : ℝ)*(k : ℝ)^(1+η), by positivity, fun P hP => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  have hX : 1 ≤ (k : ℝ)*P^k := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ hP)
  have hfl : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
  have hheight : k*⌊P⌋₊^k ≤ ⌊(k : ℝ)*P^k⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le hP0) k) (by positivity)
  have hc : (Mk k ⌊P⌋₊ : ℝ) ≤ (Ek k ⌊(k : ℝ)*P^k⌋₊ : ℝ) := by
    exact_mod_cast (energy_moment_sandwich hk _ hfl).2.trans (Ek_mono k hheight)
  have he : (k:ℝ)*(1+η) = k+ε := by dsimp [η]; field_simp
  calc (Mk k ⌊P⌋₊ : ℝ) ≤ A*((k:ℝ)*P^k)^(1+η) := hc.trans (hA _ hX)
    _ ≤ (A+1 : ℝ)*((k:ℝ)*P^k)^(1+η) := by gcongr; linarith
    _ = ((A+1 : ℝ)*(k:ℝ)^(1+η))*P^((k:ℝ)+ε) := by
      rw [Real.mul_rpow hk'.le (pow_nonneg hP0 k), ← Real.rpow_natCast_mul hP0, he, mul_assoc]

@[simp] theorem norm_phase (m : ℤ) (α : ℝ) : ‖phase m α‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/-- A measurable set in the unit interval on which the Weyl sum has modulus
at most B contributes at most B^t times the critical moment. -/
theorem minor_arc_vs_moment (k t N : ℕ) (n : ℤ) (m : Set ℝ) (hm : MeasurableSet m)
    (hI : m ⊆ Ioc 0 1) (B : ℝ) (hB : 0 ≤ B)
    (hW : ∀ α ∈ m, ‖weylSum k N α‖ ≤ B) :
    ‖∫ α in m, weylSum k N α ^ (2*k+t) * phase (-n) α‖ ≤
      B^t * (Mk k N : ℝ) := by
  let f := weylSum k N
  have hf : Continuous f := continuous_weylSum k N
  have hgn : Continuous (fun α => ‖f α ^ (2*k+t) * phase (-n) α‖) := by fun_prop
  have hbase : Continuous (fun α => ‖f α‖^(2*k)) := by fun_prop
  have hwhole : IntegrableOn (fun α => ‖f α‖^(2*k)) (Ioc 0 1) := hbase.integrableOn_Ioc
  calc ‖∫ α in m, f α ^ (2*k+t) * phase (-n) α‖
      ≤ ∫ α in m, ‖f α ^ (2*k+t) * phase (-n) α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in m, B^t * ‖f α‖^(2*k) := by
      refine setIntegral_mono_on (hgn.integrableOn_Ioc.mono_set hI) ((hwhole.mono_set hI).const_mul _) hm ?_
      intro α hα
      rw [norm_mul, norm_pow, norm_phase, mul_one, pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hW α hα) t) (by positivity)
    _ = B^t * ∫ α in m, ‖f α‖^(2*k) := MeasureTheory.integral_const_mul ..
    _ ≤ B^t * ∫ α in Ioc 0 1, ‖f α‖^(2*k) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hwhole (ae_of_all _ fun _ => by positivity)
        (ae_of_all _ hI)) (pow_nonneg hB t)
    _ = B^t * (Mk k N : ℝ) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      rw [show (∫ α : ℝ in 0..1, ‖f α‖^(2*k)) = (Mk k N : ℝ) from integral_critical_moment k N]

/-- The exact exponent saving with t extra powers and a moment loss η.
All constants are explicit in this inequality. -/
theorem minor_arc_exponent (k t : ℕ) (n : ℤ) (P σ η A B : ℝ) (hP : 1 ≤ P)
    (hB : 0 ≤ B) (m : Set ℝ) (hm : MeasurableSet m) (hI : m ⊆ Ioc 0 1)
    (hW : ∀ α ∈ m, ‖weylSum k ⌊P⌋₊ α‖ ≤ B * P^(1-σ))
    (hM : (Mk k ⌊P⌋₊ : ℝ) ≤ A * P^((k : ℝ)+η)) :
    ‖∫ α in m, weylSum k ⌊P⌋₊ α ^ (2*k+t) * phase (-n) α‖ ≤
      (B^t*A)*P^((k:ℝ)+t-(t*σ-η)) := by
  have hP' : 0 < P := by linarith
  calc _ ≤ (B * P ^ (1-σ))^t * (Mk k ⌊P⌋₊ : ℝ) :=
      minor_arc_vs_moment k t _ n m hm hI _ (mul_nonneg hB (Real.rpow_nonneg hP'.le _)) hW
    _ ≤ (B * P ^ (1-σ))^t * (A * P^((k:ℝ)+η)) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hP'.le]
      calc _ = (B^t*A)*(P^((1-σ)*(t:ℝ)) * P^((k:ℝ)+η)) := by ring
        _ = _ := by rw [← Real.rpow_add hP']; congr 2; ring

end BLWaring

end UnitMinorArcs

-- BLWaring.Waring
section UnitWaring
/-!
# Congruence lower bounds at powers of two

Let `k = 2 ^ τ` with `τ ≥ 3`.  An integer congruent to `4 * k` modulo `2 ^ k` is not a sum of fewer
than `4 * k` `k`-th powers.  This is the lower bound `G(k) ≥ 4k` of Corollary 1.3 of the paper.
-/

open Finset

namespace BLWaring

/-- For odd `x` and `τ ≥ 1`, the number `2 ^ (τ + 2)` divides `x ^ (2 ^ τ) - 1`. -/
theorem two_pow_dvd_odd_pow_sub_one (x : ℤ) (hx : Odd x) (τ : ℕ) (hτ : 1 ≤ τ) :
    (2 : ℤ) ^ (τ + 2) ∣ x ^ 2 ^ τ - 1 := by
  induction τ, hτ using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨t, ht⟩ := (Int.even_mul_succ_self m).two_dvd
    refine ⟨t, ?_⟩
    have h : (2 * m + 1) ^ 2 ^ 1 - 1 = 4 * (m * (m + 1)) := by ring
    rw [h, ht]
    ring
  | succ τ hτ ih =>
    obtain ⟨s, hs⟩ := (hx.pow : Odd (x ^ 2 ^ τ))
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (s + 1), ?_⟩
    have h : x ^ 2 ^ (τ + 1) - 1 = (x ^ 2 ^ τ - 1) * (x ^ 2 ^ τ + 1) := by
      rw [pow_succ 2 τ, pow_mul]
      ring
    rw [h, ht, hs]
    ring

/-- `τ + 2 ≤ 2 ^ τ` for `τ ≥ 2`. -/
theorem add_two_le_two_pow (τ : ℕ) (hτ : 2 ≤ τ) : τ + 2 ≤ 2 ^ τ := by
  induction τ, hτ using Nat.le_induction with
  | base => norm_num
  | succ τ hτ ih =>
    rw [pow_succ]
    linarith

/-- A `2 ^ τ`-th power is `1` or `0` modulo `2 ^ (τ + 2)`, according as its root is odd or even. -/
theorem pow_two_pow_mod (m τ : ℕ) (hτ : 2 ≤ τ) :
    m ^ 2 ^ τ % 2 ^ (τ + 2) = if Odd m then 1 else 0 := by
  split_ifs with hm
  · have h := two_pow_dvd_odd_pow_sub_one (m : ℤ) (by exact_mod_cast hm) τ (by omega)
    have h1 : ((m ^ 2 ^ τ : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((2 ^ (τ + 2) : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      push_cast
      have h2 : (1 : ℤ) - (m : ℤ) ^ 2 ^ τ = -((m : ℤ) ^ 2 ^ τ - 1) := by ring
      rw [h2]
      exact (dvd_neg).mpr h
    have h3 : m ^ 2 ^ τ ≡ 1 [MOD 2 ^ (τ + 2)] := Int.natCast_modEq_iff.mp h1
    have hlt : 1 < 2 ^ (τ + 2) := Nat.one_lt_two_pow (by omega)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at h3
    exact h3
  · obtain ⟨r, hr⟩ := (Nat.not_odd_iff_even.mp hm).two_dvd
    have hle : τ + 2 ≤ 2 ^ τ := add_two_le_two_pow τ hτ
    have hd : 2 ^ (τ + 2) ∣ m ^ 2 ^ τ := by
      rw [hr, mul_pow]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 hle) _
    exact Nat.mod_eq_zero_of_dvd hd

/-- `n` is a sum of `s` `k`-th powers of natural numbers; zero is allowed as a root, so that this
is the same as being a sum of at most `s` positive `k`-th powers. -/
def IsSumOfPowers (k s n : ℕ) : Prop := ∃ x : Fin s → ℕ, ∑ i, x i ^ k = n

/-- **The congruence obstruction at powers of two.**  Let `k = 2 ^ τ` with `τ ≥ 3`.  If
`n ≡ 4 * k` modulo `2 ^ k`, then `n` is not a sum of fewer than `4 * k` `k`-th powers. -/
theorem not_isSumOfPowers_of_lt (τ : ℕ) (hτ : 3 ≤ τ) (n s : ℕ)
    (hn : n % 2 ^ 2 ^ τ = 4 * 2 ^ τ) (hs : s < 4 * 2 ^ τ) :
    ¬ IsSumOfPowers (2 ^ τ) s n := by
  rintro ⟨x, hx⟩
  have hM : 2 ^ (τ + 2) = 4 * 2 ^ τ := by
    rw [pow_add]
    ring
  have hle : τ + 2 ≤ 2 ^ τ := add_two_le_two_pow τ (by omega)
  have hdvd : 2 ^ (τ + 2) ∣ 2 ^ 2 ^ τ := pow_dvd_pow 2 hle
  -- `n` is divisible by `4 * k`
  have hn0 : n % 2 ^ (τ + 2) = 0 := by
    have h1 : 2 ^ (τ + 2) ∣ n % 2 ^ 2 ^ τ := by
      rw [hn, hM]
    have h2 : 2 ^ (τ + 2) ∣ 2 ^ 2 ^ τ * (n / 2 ^ 2 ^ τ) := Dvd.dvd.mul_right hdvd _
    have h3 : 2 ^ (τ + 2) ∣ n := by
      rw [← Nat.div_add_mod n (2 ^ 2 ^ τ)]
      exact Dvd.dvd.add h2 h1
    exact Nat.mod_eq_zero_of_dvd h3
  -- modulo `4 * k`, the sum counts the odd roots
  have hcount : n % 2 ^ (τ + 2) = #{i | Odd (x i)} % 2 ^ (τ + 2) := by
    rw [← hx, Finset.sum_nat_mod, Finset.card_filter]
    congr 1
    exact Finset.sum_congr rfl fun i _ => pow_two_pow_mod (x i) τ (by omega)
  -- there are fewer than `4 * k` roots, so none of them is odd
  have hodd : #{i | Odd (x i)} = 0 := by
    have hlt : #{i | Odd (x i)} < 2 ^ (τ + 2) := by
      calc #{i | Odd (x i)} ≤ #(Finset.univ : Finset (Fin s)) := Finset.card_filter_le _ _
        _ = s := by simp
        _ < 4 * 2 ^ τ := hs
        _ = 2 ^ (τ + 2) := hM.symm
    rw [hn0, Nat.mod_eq_of_lt hlt] at hcount
    exact hcount.symm
  -- so every root is even, and `2 ^ k` divides `n`
  have hall : ∀ i, 2 ^ 2 ^ τ ∣ x i ^ 2 ^ τ := by
    intro i
    have hev : Even (x i) := by
      by_contra h
      have hmem : i ∈ ({i | Odd (x i)} : Finset (Fin s)) := by
        simp [Nat.not_even_iff_odd.mp h]
      rw [Finset.card_eq_zero] at hodd
      rw [hodd] at hmem
      exact absurd hmem (Finset.notMem_empty i)
    obtain ⟨r, hr⟩ := hev.two_dvd
    rw [hr, mul_pow]
    exact Dvd.intro _ rfl
  have hdn : 2 ^ 2 ^ τ ∣ n := by
    rw [← hx]
    exact Finset.dvd_sum fun i _ => hall i
  have h0 : n % 2 ^ 2 ^ τ = 0 := Nat.mod_eq_zero_of_dvd hdn
  rw [h0] at hn
  have hpos : 0 < 4 * 2 ^ τ := by positivity
  omega

/-- Arbitrarily large integers are not sums of fewer than `4 * k` `k`-th powers when `k = 2 ^ τ`
and `τ ≥ 3`.  Hence `G(k) ≥ 4 * k` for these `k`. -/
theorem exists_large_not_isSumOfPowers (τ : ℕ) (hτ : 3 ≤ τ) (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ s, s < 4 * 2 ^ τ → ¬ IsSumOfPowers (2 ^ τ) s n := by
  have hle : τ + 2 ≤ 2 ^ τ := add_two_le_two_pow τ (by omega)
  have hlt : 4 * 2 ^ τ < 2 ^ 2 ^ τ := by
    have h1 : 2 ^ (τ + 2) = 4 * 2 ^ τ := by
      rw [pow_add]
      ring
    have h2 : 2 ^ (τ + 2) < 2 ^ 2 ^ τ := by
      apply Nat.pow_lt_pow_right (by norm_num)
      have : τ + 3 ≤ 2 ^ τ := by
        clear hle h1
        induction τ, hτ using Nat.le_induction with
        | base => norm_num
        | succ τ hτ ih =>
          rw [pow_succ]
          linarith
      omega
    omega
  refine ⟨2 ^ 2 ^ τ * N + 4 * 2 ^ τ, ?_, fun s hs => ?_⟩
  · have : 1 ≤ 2 ^ 2 ^ τ := Nat.one_le_two_pow
    nlinarith
  · apply not_isSumOfPowers_of_lt τ hτ _ s _ hs
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

end BLWaring

end UnitWaring

-- BLWaring.Quartic
section UnitQuartic
/-!
# The exceptional quartic lower bound

Every multiple of 16 represented by at most fifteen fourth powers has only
even roots. Division by 16 descends through the numbers 31 times 16 to a
power. At the base, the congruence modulo 16 would force fifteen odd roots.
-/

open Finset

namespace BLWaring

private theorem fourth_sum_mod {s : ℕ} (x : Fin s → ℕ) :
    (∑ i, x i ^ 4) % 16 = #{i | Odd (x i)} % 16 := by
  rw [Finset.sum_nat_mod, Finset.card_filter]
  congr 1
  exact Finset.sum_congr rfl fun i _ => pow_two_pow_mod (x i) 2 (by decide)

theorem quartic_descent {s n : ℕ} (hs : s < 16) (hn : IsSumOfPowers 4 s (16*n)) :
    IsSumOfPowers 4 s n := by
  obtain ⟨x,hx⟩ := hn
  have hcard : #{i | Odd (x i)} < 16 := (Finset.card_filter_le _ _).trans_lt (by simpa using hs)
  have hc := fourth_sum_mod x
  rw [hx, Nat.mul_mod_right, Nat.mod_eq_of_lt hcard] at hc
  have hev (i : Fin s) : Even (x i) := by
    by_contra h
    have hi : i ∈ ({i | Odd (x i)} : Finset (Fin s)) := by simp [Nat.not_even_iff_odd.mp h]
    rw [Finset.card_eq_zero.mp hc.symm] at hi
    exact Finset.notMem_empty i hi
  choose y hy using fun i => (hev i).two_dvd
  refine ⟨y, ?_⟩
  have hp : (∑ i, x i ^ 4) = 16 * ∑ i, y i ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hy i, mul_pow]; norm_num
  omega

theorem thirtyone_not_fifteen {s : ℕ} (hs : s < 16) : ¬ IsSumOfPowers 4 s 31 := by
  rintro ⟨x, hx⟩
  have hcount : #{i | Odd (x i)} ≤ s := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hc := fourth_sum_mod x
  rw [hx, Nat.mod_eq_of_lt (hcount.trans_lt hs)] at hc
  norm_num at hc
  have heq : #{i | Odd (x i)} = #(Finset.univ : Finset (Fin s)) := by simp; omega
  have hodd := Finset.card_filter_eq_iff.mp heq
  have hone (i : Fin s) : x i = 1 := by
    have hpow : x i ^ 4 ≤ 31 :=
      (Finset.single_le_sum (f := fun j => x j ^ 4) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hx
    have hlt : x i < 3 := by
      by_contra! h
      have hge := Nat.pow_le_pow_left h 4
      omega
    obtain ⟨t,ht⟩ := hodd i (mem_univ i)
    omega
  simp [hone] at hx
  omega

/-- Explicit cofinal obstructions for degree four, including all numbers of
the form 31 times a nonnegative power of 16. -/
theorem quartic_obstruction (b s : ℕ) (hs : s < 16) :
    ¬ IsSumOfPowers 4 s (16^b*31) := by
  induction b with
  | zero => simpa using thirtyone_not_fifteen hs
  | succ b ih =>
    intro h
    apply ih
    apply quartic_descent hs
    convert h using 1
    rw [pow_succ]
    ring

theorem exists_large_quartic_obstruction (N : ℕ) :
    ∃ n, N ≤ n ∧ ∀ s, s < 16 → ¬ IsSumOfPowers 4 s n := by
  refine ⟨16^N*31, ?_, quartic_obstruction N⟩
  have h : N < 16^N := Nat.lt_pow_self (by decide : 1 < 16)
  omega

end BLWaring

end UnitQuartic

-- BLWaring.Consequences
section UnitConsequences
/-!
# Waring numbers and Corollary 1.3

The circle-method implication and the local estimates used in the paper have
separate statements. The minimum, obstruction arguments, displayed numerical
consequences and the filter limit superior are proved here.
-/

open Filter Finset

namespace BLWaring

/-- The finite-width assertion defining G(k). Zero roots pad an expression
using fewer positive powers when the exponent is positive. -/
def WaringAtMost (k s : ℕ) : Prop := ∃ N : ℕ, ∀ n ≥ N, IsSumOfPowers k s n

/-- The least admissible width. Results about this minimum below supply an
admissible width, so the set defining the infimum is inhabited. -/
noncomputable def G (k : ℕ) : ℕ := sInf {s | WaringAtMost k s}

theorem G_le_of_width {k s : ℕ} (h : WaringAtMost k s) : G k ≤ s := Nat.sInf_le h

theorem G_attained {k : ℕ} (h : ∃ s, WaringAtMost k s) : WaringAtMost k (G k) :=
  Nat.sInf_mem (s := {s | WaringAtMost k s}) h

theorem width_lower_of_obstruction {k g s : ℕ}
    (h : ∀ N : ℕ, ∃ n ≥ N, ∀ s < g, ¬ IsSumOfPowers k s n)
    (hs : WaringAtMost k s) : g ≤ s := by
  obtain ⟨N,hN⟩ := hs
  obtain ⟨n,hn,ho⟩ := h N
  exact le_of_not_gt (fun hlt => ho s hlt (hN n hn))

theorem two_power_width_lower (τ : ℕ) (hτ : 2 ≤ τ) {s : ℕ}
    (hs : WaringAtMost (2^τ) s) : 4*2^τ ≤ s := by
  rcases eq_or_lt_of_le hτ with he | hgt
  · subst τ
    exact width_lower_of_obstruction exists_large_quartic_obstruction hs
  · exact width_lower_of_obstruction (exists_large_not_isSumOfPowers τ hgt) hs

/-- Primitive solubility of the local equation for one prime, over the actual
ring of p-adic integers. -/
def PrimitiveAt (p : ℕ) [Fact p.Prime] (k s : ℕ) : Prop :=
  ∀ n : ℤ_[p], ∃ x : Fin s → ℤ_[p], (∑ i, x i ^ k) = n ∧ ∃ i, IsUnit (x i)

/-- Primitive solubility with one width for all primes. -/
def PrimitiveLocal (k s : ℕ) : Prop := ∀ (p : ℕ) (hp : Fact p.Prime), @PrimitiveAt p hp k s

def IsPowerOfTwo (k : ℕ) : Prop := ∃ τ : ℕ, k = 2^τ

/-- The circle-method implication used in (5.1), with both inputs visible. -/
def CircleMethodImplication (k : ℕ) : Prop :=
  ∀ s : ℕ, 2*k < s → HypothesisKstar k → PrimitiveLocal k s → WaringAtMost k s

/-- The local input from Vaughan and Wooley §8, stated at the widths used by
Corollary 1.3. -/
def LocalWidths (k : ℕ) : Prop :=
  (IsPowerOfTwo k → PrimitiveLocal k (4*k)) ∧
  (¬ IsPowerOfTwo k → PrimitiveLocal k (2*k+1))

/-- The two branches of Corollary 1.3 from the analytic and local inputs. -/
theorem waring_bounds {k : ℕ} (hk : 3 ≤ k) (hK : HypothesisKstar k)
    (hcircle : CircleMethodImplication k) (hlocal : LocalWidths k) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) := by
  constructor
  · intro h
    exact G_le_of_width (hcircle _ (by omega) hK (hlocal.2 h))
  · intro h
    have hw := hcircle _ (by omega : 2*k < 4*k) hK (hlocal.1 h)
    apply le_antisymm (G_le_of_width hw)
    obtain ⟨τ,rfl⟩ := h
    have hτ : 2 ≤ τ := by
      by_contra! small
      interval_cases τ <;> norm_num at hk
    exact two_power_width_lower τ hτ (G_attained ⟨_,hw⟩)

theorem not_pow_two_between {k m : ℕ} (lo : 2^m < k) (hi : k < 2^(m+1)) :
    ¬ IsPowerOfTwo k := by
  rintro ⟨t,rfl⟩
  rcases le_or_gt t m with h | h
  · exact lo.not_ge (Nat.pow_le_pow_right (by decide) h)
  · exact hi.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem small_waring_bounds
    (h : ∀ k : ℕ, 3 ≤ k → (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧
      (IsPowerOfTwo k → G k = 4*k)) :
    G 5 ≤ 11 ∧ G 6 ≤ 13 ∧ G 7 ≤ 15 ∧ G 8 = 32 := by
  exact ⟨(h 5 (by decide)).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
    (h 6 (by decide)).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
    (h 7 (by decide)).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
    (h 8 (by decide)).2 ⟨3,rfl⟩⟩

/-- The limit superior is achieved on the cofinal sequence of powers of two. -/
theorem waring_limsup
    (h : ∀ k : ℕ, 3 ≤ k → (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧
      (IsPowerOfTwo k → G k = 4*k)) :
    Filter.limsup (fun k : ℕ => (G k : ℝ) / k) atTop = 4 := by
  have hub : ∀ᶠ k : ℕ in atTop, (G k : ℝ)/k ≤ 4 := by
    refine Filter.eventually_atTop.mpr ⟨3, fun k hk => ?_⟩
    have hg : G k ≤ 4*k := by
      by_cases hp : IsPowerOfTwo k
      · exact ((h k hk).2 hp).le
      · exact ((h k hk).1 hp).trans (by omega)
    exact (div_le_iff₀ (by exact_mod_cast (by omega : 0 < k))).mpr (by exact_mod_cast hg)
  have hlow : ∃ᶠ k : ℕ in atTop, (4 : ℝ) ≤ (G k : ℝ)/k := by
    apply Filter.frequently_atTop.mpr
    intro N
    let t := N+2
    have hN : N ≤ 2^t := le_trans (by omega : N ≤ t) (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hk : 3 ≤ 2^t := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
    refine ⟨2^t,hN,?_⟩
    rw [(h _ hk).2 ⟨t,rfl⟩]
    push_cast
    exact (le_div_iff₀ (by positivity)).mpr le_rfl
  apply le_antisymm (Filter.limsup_le_of_le _ hub) (Filter.le_limsup_of_frequently_le hlow ⟨4,hub⟩)
  exact Filter.isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by positivity)

end BLWaring

end UnitConsequences

-- BLWaring.PrincipalUnits
section UnitPrincipalUnits
/-!
# Lifting principal units for the local Waring bounds

For odd p use the subgroup 1 + p Z_p. At p = 2 use 1 + 4 Z_2.
The polynomial binomial expansion reduces the singular p-power equation
to a simple Hensel equation with derivative 1 modulo p.
-/

open Polynomial

namespace BLWaring
namespace Local

variable {p : ℕ} [hp : Fact p.Prime]

private theorem unit_one_add_prime_mul (a : ℤ_[p]) : IsUnit (1 + p*a) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  simp

theorem prime_dvd_of_equal_residue {x y : ℤ_[p]}
    (h : PadicInt.toZMod x = PadicInt.toZMod y) : (p : ℤ_[p]) ∣ x-y := by
  apply (PadicInt.norm_lt_one_iff_dvd _).mp
  apply PadicInt.not_isUnit_iff.mp
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, not_not, RingHom.mem_ker,
    map_sub, h, sub_self]

/-- Simple Hensel lifting for X + pY(X) = a at the approximate root a. -/
private theorem solve_normalized (Y : Polynomial ℤ_[p]) (a : ℤ_[p]) :
    ∃ z : ℤ_[p], z + p * Y.eval z = a := by
  let F := X + C (p : ℤ_[p]) * Y - C a
  have he (x : ℤ_[p]) : F.aeval x = x + p*Y.eval x - a := by simp [F, coe_aeval_eq_eval]
  have hd : F.derivative.aeval a = 1 + p*Y.derivative.eval a := by
    simp [F, coe_aeval_eq_eval]
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖^2 := by
    rw [he, hd, PadicInt.isUnit_iff.mp (unit_one_add_prime_mul _), one_pow]
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    exact ⟨Y.eval a, by ring⟩
  obtain ⟨z,hz,-⟩ := hensels_lemma hnorm
  exact ⟨z, sub_eq_zero.mp ((he z).symm.trans hz)⟩

/-- If p ∤ r, a unit congruent to one modulo p has a unit r-th root. -/
theorem coprime_unit_root (r : ℕ) (hr : ¬p ∣ r) (u : ℤ_[p])
    (hu : (p : ℤ_[p]) ∣ u-1) :
    ∃ x : ℤ_[p], IsUnit x ∧ x^r = u := by
  let F := X^r - C u
  have he (x : ℤ_[p]) : F.aeval x = x^r - u := by simp [F]
  have hd : F.derivative.aeval (1 : ℤ_[p]) = r := by simp [F, derivative_X_pow]
  have hder : ‖F.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [hd, PadicInt.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr hr
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [he, one_pow, hder, one_pow, PadicInt.norm_lt_one_iff_dvd]
    exact (dvd_neg.mp (by simpa using hu : (p : ℤ_[p]) ∣ -(1-u)))
  obtain ⟨x,hx,hclose,-⟩ := hensels_lemma hnorm
  rw [hder, PadicInt.norm_lt_one_iff_dvd] at hclose
  obtain ⟨z,hz⟩ := hclose
  have hx1 : x = 1+p*z := by linear_combination hz
  exact ⟨x,hx1 ▸ unit_one_add_prime_mul z, sub_eq_zero.mp ((he x).symm.trans hx)⟩

/-- The p^v-th power map on 1+p^t Z_p covers 1+p^(v+t) Z_p whenever
t+2 ≤ tp. This includes t=1 for odd p and t=2 for p=2. -/
theorem prime_power_root (v t : ℕ) (ht : 1 ≤ t) (htp : t+2 ≤ t*p) (a : ℤ_[p]) :
    ∃ x : ℤ_[p], (1 + (p : ℤ_[p])^t*x)^(p^v) = 1 + (p : ℤ_[p])^(v+t)*a := by
  let q : Polynomial ℤ_[p] := p
  have ht1 : q ∣ q^t := by simpa only [pow_one] using pow_dvd_pow q ht
  have hmain : (p : Polynomial ℤ_[p]) * q^t * q ∣ (q^t)^p := by
    have h := pow_dvd_pow q htp
    rw [pow_mul] at h
    convert h using 1
    dsimp [q]
    ring
  obtain ⟨Y,hY⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp.out ht1 hmain X v
  obtain ⟨x,hx⟩ := solve_normalized Y a
  refine ⟨x, ?_⟩
  have hEval := congrArg (Polynomial.eval x) hY
  simpa [q, hx, pow_add, Nat.cast_pow, mul_assoc] using hEval

/-- The adjustable summand in the local Waring problem, with the full
prime-to-p part of the exponent restored. -/
theorem principal_unit_power (v t r : ℕ) (hr : ¬p ∣ r) (ht : 1 ≤ t) (htp : t+2 ≤ t*p)
    (a : ℤ_[p]) : ∃ x : ℤ_[p], IsUnit x ∧ x^(p^v*r) = 1+(p : ℤ_[p])^(v+t)*a := by
  obtain ⟨y,hy⟩ := prime_power_root v t ht htp a
  have hpdiv : (p : ℤ_[p]) ∣ (1+(p : ℤ_[p])^t*y)-1 := by
    rw [add_sub_cancel_left]
    exact Dvd.dvd.mul_right (by simpa only [pow_one] using pow_dvd_pow (p : ℤ_[p]) ht) _
  obtain ⟨x,hx,hxy⟩ := coprime_unit_root r hr _ hpdiv
  refine ⟨x,hx,?_⟩
  rw [Nat.mul_comm (p^v) r, pow_mul, hxy, hy]

end Local
end BLWaring

end UnitPrincipalUnits

-- BLWaring.FiniteField
section UnitFiniteField
/-!
# One residue digit of the local Waring problem

Over the prime field the p-part of the exponent disappears. Counting roots
bounds the number of values of the remaining power. Iterated
Cauchy–Davenport then supplies every residue as a sum of r powers.
-/

open Finset Polynomial
open scoped Pointwise

namespace BLWaring.Local

def listPowerSum {R : Type*} [Semiring R] (k : ℕ) (xs : List R) : R :=
  (xs.map (fun x => x^k)).sum

@[simp] theorem listPowerSum_nil {R : Type*} [Semiring R] (k : ℕ) :
    listPowerSum k ([] : List R) = 0 := rfl

@[simp] theorem listPowerSum_cons {R : Type*} [Semiring R] (k : ℕ) (a : R) (xs : List R) :
    listPowerSum k (a::xs) = a^k + listPowerSum k xs := rfl

@[simp] theorem listPowerSum_append {R : Type*} [Semiring R] (k : ℕ) (xs ys : List R) :
    listPowerSum k (xs++ys) = listPowerSum k xs + listPowerSum k ys := by
  simp [listPowerSum]

private def sums {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | s+1 => sums A s + A

private theorem sums_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hn : A.Nonempty) (s : ℕ) : (sums A s).Nonempty := by
  induction s with
  | zero => exact ⟨0,by simp [sums]⟩
  | succ s ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := hn
    exact ⟨x+y, Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩⟩

private theorem cd_iterate {p : ℕ} [hp : Fact p.Prime] (A : Finset (ZMod p))
    (ha : A.Nonempty) (s : ℕ) :
    min p (s*(#A-1)+1) ≤ #(sums A s) := by
  induction s with
  | zero => simp [sums]
  | succ s ih =>
    have h := ZMod.cauchy_davenport hp.out (sums_nonempty A ha s) ha
    have ha' := ha.card_pos
    change min p ((s+1)*(#A-1)+1) ≤ #(sums A s + A)
    apply le_trans _ h
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem nonzero_power_values {p : ℕ} [Fact p.Prime] (r : ℕ) (hr : 0 < r) :
    let U := (univ : Finset (ZMod p)).erase 0
    p-1 ≤ r * #(U.image (fun x => x^r)) := by
  classical
  let U := (univ : Finset (ZMod p)).erase 0
  have hU : #U = p-1 := by simp [U]
  rw [← hU]
  apply Finset.card_le_mul_card_image
  intro t ht
  let F := (X : Polynomial (ZMod p))^r - C t
  have hF : F ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hr t
  have hdeg : F.natDegree = r := Polynomial.natDegree_X_pow_sub_C
  apply le_trans _ hdeg.le
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  apply (Polynomial.mem_roots hF).mpr
  exact (show F.eval x = 0 by simp [F, (Finset.mem_filter.mp hx).2])

/-- In F_p, r summands suffice for exponent p^v r. Roots may be zero and
the width is independent of the residue. -/
theorem finite_field_digit {p : ℕ} [hp : Fact p.Prime] (v r : ℕ) (hr : 0 < r) (n : ZMod p) :
    ∃ xs : List (ZMod p), xs.length = r ∧ listPowerSum (p^v*r) xs = n := by
  classical
  let U := (univ : Finset (ZMod p)).erase 0
  let B := U.image (fun x => x^r)
  let A := insert 0 B
  have h0 : (0 : ZMod p) ∉ B := by
    intro h
    obtain ⟨x,hx,hp0⟩ := Finset.mem_image.mp h
    exact pow_ne_zero r (Finset.mem_erase.mp hx).1 hp0
  have hc : #A-1 = #B := by simp [A,h0]
  have hcard := nonzero_power_values (p := p) r hr
  change p-1 ≤ r * #B at hcard
  have hcauchy := cd_iterate A (Finset.insert_nonempty ..) r
  rw [hc] at hcauchy
  have hp' := hp.out.pos
  have hfull : sums A r = univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    exact le_antisymm (by simpa using (sums A r).card_le_univ) (by omega)
  have witness (a : ZMod p) (ha : a ∈ A) : ∃ x : ZMod p, x^(p^v*r) = a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨0, by rw [pow_mul, ZMod.pow_card_pow, zero_pow (by omega)]⟩
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp ha
      exact ⟨x, by rw [pow_mul, ZMod.pow_card_pow, hx]⟩
  have liftSum (s : ℕ) (a : ZMod p) (ha : a ∈ sums A s) :
      ∃ xs : List (ZMod p), xs.length = s ∧ listPowerSum (p^v*r) xs = a := by
    induction s generalizing a with
    | zero => exact ⟨[], rfl, (Finset.mem_singleton.mp ha).symm⟩
    | succ s ih =>
      obtain ⟨z,hz,w,hw,rfl⟩ := Finset.mem_add.mp ha
      obtain ⟨xs,hlen,hsum⟩ := ih z hz
      obtain ⟨x,hx⟩ := witness w hw
      exact ⟨x::xs, by simp [hlen], by simp [hx,hsum,add_comm]⟩
  exact liftSum r n (hfull ▸ Finset.mem_univ _)

end BLWaring.Local

end UnitFiniteField

-- BLWaring.LocalWidths
section UnitLocalWidths
/-!
# Uniform primitive local widths over ℚ

For odd p, write k = p^v r. Solve one residue digit with r summands by
Cauchy–Davenport. Repeating each summand p times shifts its contribution
one digit. After v+1 digits, a reserved unit absorbs the error. At p=2,
use ones modulo 2^(v+2) and adjust the reserved unit there.
-/

open Finset

namespace BLWaring.Local

private def copies {R : Type*} (xs : List R) : ℕ → List R
  | 0 => []
  | n+1 => xs ++ copies xs n

private theorem length_copies {R : Type*} (xs : List R) (n : ℕ) :
    (copies xs n).length = n*xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.succ_mul,add_comm]

private theorem sum_copies {R : Type*} [CommSemiring R] (k : ℕ) (xs : List R) (n : ℕ) :
    listPowerSum k (copies xs n) = (n : R)*listPowerSum k xs := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,add_mul,add_comm]

private def digitCost (p r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => r + p*digitCost p r m

private theorem digitCost_le {p : ℕ} (hp : 2 ≤ p) (r v : ℕ) :
    r + digitCost p r (v+1) ≤ 2*(p^v*r) := by
  induction v with
  | zero => simp [digitCost, two_mul]
  | succ v ih =>
    calc r + digitCost p r (v+1+1) = 2*r + p*digitCost p r (v+1) := by rw [digitCost]; ring
      _ ≤ p*r + p*digitCost p r (v+1) := Nat.add_le_add_right (Nat.mul_le_mul_right r hp) _
      _ = p*(r+digitCost p r (v+1)) := (Nat.mul_add ..).symm
      _ ≤ p*(2*(p^v*r)) := Nat.mul_le_mul_left _ ih
      _ = 2*(p^(v+1)*r) := by rw [pow_succ]; ring

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reduce_list (k : ℕ) (xs : List (ZMod p)) :
    PadicInt.toZMod (listPowerSum k (xs.map (fun z => (z.val : ℤ_[p])))) = listPowerSum k xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listPowerSum_cons, map_add, map_pow, map_natCast, ZMod.natCast_zmod_val, ih]

private theorem digit_approximation (v r : ℕ) (hr : 0 < r) (m : ℕ) (a : ℤ_[p]) :
    ∃ xs : List ℤ_[p], xs.length = digitCost p r m ∧
      (p : ℤ_[p])^m ∣ a - listPowerSum (p^v*r) xs := by
  induction m generalizing a with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ m ih =>
    obtain ⟨ds,hlen,hsum⟩ := finite_field_digit v r hr (PadicInt.toZMod a)
    let first := ds.map fun z => (z.val : ℤ_[p])
    have hres : PadicInt.toZMod a = PadicInt.toZMod (listPowerSum (p^v*r) first) :=
      hsum.symm.trans (reduce_list _ ds).symm
    obtain ⟨b,hb⟩ := prime_dvd_of_equal_residue hres
    obtain ⟨tail,ht,hc⟩ := ih b
    obtain ⟨z,hz⟩ := hc
    refine ⟨first ++ copies tail p, by simp [first,length_copies,hlen,ht,digitCost], z, ?_⟩
    rw [listPowerSum_append, sum_copies, pow_succ]
    linear_combination hb + (p : ℤ_[p]) * hz

private theorem sum_get {R : Type*} [CommSemiring R] (k : ℕ) (xs : List R) :
    (∑ i : Fin xs.length, (xs.get i)^k) = listPowerSum k xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), (x::xs).get i ^ k) = _
    rw [Fin.sum_univ_succ]
    simpa using congrArg (fun z => x^k+z) ih

private theorem primitive_of_list {k s : ℕ} (hk : k ≠ 0) (x : ℤ_[p]) (hx : IsUnit x)
    (xs : List ℤ_[p]) (hs : xs.length+1 ≤ s) :
    ∃ z : Fin s → ℤ_[p], (∑ i, z i^k) = x^k + listPowerSum k xs ∧ ∃ i, IsUnit (z i) := by
  induction s,hs using Nat.le_induction with
  | base =>
    refine ⟨Fin.cons x xs.get, ?_, 0, by simpa using hx⟩
    rw [Fin.sum_univ_succ]
    simpa using congrArg (fun t => x^k+t) (sum_get k xs)
  | succ s hs ih =>
    obtain ⟨z,hz,i,hi⟩ := ih
    exact ⟨Fin.cons 0 z, by simpa [Fin.sum_univ_succ, zero_pow hk] using hz,
      i.succ, by simpa using hi⟩

/-- At each odd prime, 2k variables suffice with a unit summand. -/
theorem odd_prime_width (hodd : p ≠ 2) (v r s : ℕ) (hr : 0 < r) (hpr : ¬p ∣ r)
    (hs : 2*(p^v*r) ≤ s) : PrimitiveAt p (p^v*r) s := by
  intro n
  obtain ⟨xs,hlen,a,ha⟩ := digit_approximation v r hr (v+1) (n-1)
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨x,hx,hpow⟩ := principal_unit_power (p := p) v 1 r hpr (by decide)
    (by simpa using h3) a
  have hb : xs.length+1 ≤ s := by
    have h := digitCost_le hp.out.two_le r v
    omega
  obtain ⟨z,hz,hi⟩ := primitive_of_list (by positivity : p^v*r ≠ 0) x hx xs hb
  refine ⟨z, ?_, hi⟩
  rw [hz,hpow]
  linear_combination -ha

private theorem sum_ones {R : Type*} [CommSemiring R] (k b : ℕ) :
    listPowerSum k (List.replicate b (1:R)) = b := by
  simp [listPowerSum]

theorem pow_dvd_sub_of_equal_residue (m : ℕ) {x y : ℤ_[p]}
    (h : PadicInt.toZModPow m x = PadicInt.toZModPow m y) :
    (p : ℤ_[p])^m ∣ x-y := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow (p := p) m,
    RingHom.mem_ker, map_sub, h, sub_self]

/-- At 2 the required width is at most four times the 2-part of k. -/
theorem two_adic_width (v r s : ℕ) (hr : 0 < r) (hpr : ¬2 ∣ r)
    (hs : 2^(v+2) ≤ s) : PrimitiveAt 2 (2^v*r) s := by
  intro n
  let M := 2^(v+2)
  let z := PadicInt.toZModPow (v+2) (n-1)
  let b := z.val
  have hb : b < M := z.val_lt
  have hz : (2 : ℤ_[2])^(v+2) ∣ (n-1) - b := by
    have he : PadicInt.toZModPow (v+2) (n-1) = PadicInt.toZModPow (v+2) (b : ℤ_[2]) := by
      rw [map_natCast]
      exact (ZMod.natCast_zmod_val z).symm
    simpa only [Nat.cast_ofNat] using pow_dvd_sub_of_equal_residue (v+2) he
  obtain ⟨a, ha⟩ := hz
  obtain ⟨x,hx,hpow⟩ := principal_unit_power (p := 2) v 2 r hpr (by decide) (by decide) a
  obtain ⟨w,hw,hi⟩ := primitive_of_list (s := s) (by positivity : 2^v*r ≠ 0) x hx
    (List.replicate b 1) (by rw [List.length_replicate]; exact (Nat.succ_le_of_lt hb).trans hs)
  refine ⟨w, ?_, hi⟩
  rw [hw,hpow,sum_ones]
  linear_combination -ha

/-- Primitive solubility at every prime from the two explicit local sizes. -/
theorem all_prime_widths {k s : ℕ} (hk : 0 < k) (hs : 2*k ≤ s)
    (hs2 : 4*(2^(k.factorization 2)) ≤ s) : PrimitiveLocal k s := by
  intro p hp
  let v := k.factorization p
  let r := k / p^v
  have hsplit : p^v*r = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hr : 0 < r := Nat.ordCompl_pos p hk.ne'
  have hpr : ¬p ∣ r := Nat.not_dvd_ordCompl hp.out hk.ne'
  by_cases h2 : p = 2
  · subst p
    rw [← hsplit]
    apply two_adic_width v r s hr hpr
    simpa [v, pow_add, mul_comm] using hs2
  · rw [← hsplit]
    exact odd_prime_width h2 v r s hr hpr (hsplit ▸ hs)

end BLWaring.Local

namespace BLWaring

private theorem four_two_part_le {k : ℕ} (hk : 0 < k) (h : ¬ IsPowerOfTwo k) :
    4*2^(k.factorization 2) ≤ 2*k := by
  let v := k.factorization 2
  let r := k/2^v
  have he : 2^v*r = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have hr : 0 < r := Nat.ordCompl_pos 2 hk.ne'
  have hr1 : r ≠ 1 := fun e => h ⟨v,by simpa [e] using he.symm⟩
  have hr2 : 2 ≤ r := by omega
  change 4*2^v ≤ 2*k
  nlinarith [Nat.mul_le_mul_left (2^v) hr2]

/-- For a degree which is not a power of two the primitive local threshold
is at most 2k, as used in the proof of Corollary 1.3. -/
theorem primitiveLocal_nonpower {k : ℕ} (hk : 0 < k) (h : ¬ IsPowerOfTwo k) :
    PrimitiveLocal k (2*k) := Local.all_prime_widths hk le_rfl (four_two_part_le hk h)

/-- The two local upper bounds of §5, proved directly over the p-adic integers. -/
theorem localWidths_proved {k : ℕ} (hk : 3 ≤ k) : LocalWidths k := by
  have hpos : 0 < k := by omega
  have hpart : 2^(k.factorization 2) ≤ k := Nat.ordProj_le 2 hpos.ne'
  constructor
  · intro _
    exact Local.all_prime_widths hpos (by omega) (Nat.mul_le_mul_left _ hpart)
  · intro hn
    exact Local.all_prime_widths hpos (by omega) ((four_two_part_le hpos hn).trans (by omega))

end BLWaring

end UnitLocalWidths

-- BLWaring.Circle
section UnitCircle
/-!
# From classical arc estimates to Waring widths

The arcs, Fourier integrands, heights, and local-solubility condition are
specified here. A power saving for the Weyl sum and a lower bound for the
real major-arc integral imply positive representation numbers by the
critical mean-value estimate. Both analytic estimates are explicit inputs.
-/

open Finset Filter MeasureTheory Set

namespace BLWaring

/-- Major arcs of denominator at most P^δ, intersected with the integration interval. -/
noncomputable def majorArcs (k : ℕ) (δ P : ℝ) : Set ℝ :=
  Ioc 0 1 ∩ ⋃ (q : ℕ) (a : ℕ), {α | (0 < q ∧ a ≤ q ∧ a.Coprime q ∧ (q:ℝ) ≤ P^δ) ∧
    |(q:ℝ)*α-a| ≤ P^(δ-k)}

theorem measurable_majorArcs (k : ℕ) (δ P : ℝ) : MeasurableSet (majorArcs k δ P) := by
  refine measurableSet_Ioc.inter (MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun a => ?_)))
  exact (MeasurableSet.const _).inter (isClosed_le
    (show Continuous (fun α : ℝ => |(q:ℝ)*α-a|) by fun_prop) continuous_const).measurableSet

noncomputable def minorArcs (k : ℕ) (δ P : ℝ) : Set ℝ := Ioc 0 1 \ majorArcs k δ P

theorem measurable_minorArcs (k : ℕ) (δ P : ℝ) : MeasurableSet (minorArcs k δ P) :=
  measurableSet_Ioc.diff (measurable_majorArcs k δ P)

noncomputable def targetHeight (k n : ℕ) : ℝ := (n:ℝ)^(1/(k:ℝ))

theorem targetHeight_tendsto {k : ℕ} (hk : 0 < k) : Tendsto (targetHeight k) atTop atTop :=
  (tendsto_rpow_atTop (div_pos one_pos (by exact_mod_cast hk : (0:ℝ)<k))).comp
    tendsto_natCast_atTop_atTop

/-- The Weyl-sum supremum estimate on the stated minor arcs for one saving σ. -/
def WeylMinorEstimate (k : ℕ) (δ σ : ℝ) : Prop := ∃ B : ℝ, 0 ≤ B ∧
  ∀ᶠ P : ℝ in atTop, ∀ α ∈ minorArcs k δ P, ‖weylSum k ⌊P⌋₊ α‖ ≤ B*P^(1-σ)

/-- The major-arc lower estimate, uniform in all sufficiently large integer targets. -/
def MajorLowerEstimate (k s : ℕ) (δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, let P := targetHeight k n
    c*P^((s:ℝ)-k) ≤ (∫ α in majorArcs k δ P,
      weylSum k ⌊P⌋₊ α ^ s * phase (-(n:ℤ)) α).re

/-- Classical analytic estimates called for in §5 of the preprint. -/
def ClassicalArcEstimates (k : ℕ) : Prop := ∃ δ σ : ℝ,
  0 < δ ∧ δ < 1/3 ∧ 0 < σ ∧ WeylMinorEstimate k δ σ ∧ ∀ s : ℕ,
    2*k < s → PrimitiveLocal k s → MajorLowerEstimate k s δ

private theorem count_positive_of_arcs {k s n N : ℕ} (A : Set ℝ)
    (hA : MeasurableSet A) (hsub : A ⊆ Ioc 0 1)
    (h : ‖∫ α in Ioc 0 1 \ A, weylSum k N α ^ s * phase (-(n:ℤ)) α‖ <
       (∫ α in A, weylSum k N α ^ s * phase (-(n:ℤ)) α).re) : IsSumOfPowers k s n := by
  classical
  let f := fun α => weylSum k N α ^ s * phase (-(n:ℤ)) α
  have hi : IntegrableOn f (Ioc 0 1) := (show Continuous f by dsimp [f]; fun_prop).integrableOn_Ioc
  have hu : (∫ α in Ioc 0 1, f α) = (∫ α in A, f α) + ∫ α in Ioc 0 1 \ A, f α := by
    rw [setIntegral_sdiff hA hi hsub]
    abel
  have hc : (∫ α in Ioc 0 1, f α) = (#{x ∈ liftBox s N | ∑ i, x i ^ k = (n:ℤ)} : ℂ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact integral_weyl_coefficient k s N n
  have hpos : 0 < (∫ α in Ioc 0 1, f α).re := by
    have habs := Complex.abs_re_le_norm (∫ α in Ioc 0 1 \ A, f α)
    change ‖∫ α in Ioc 0 1 \ A, f α‖ < (∫ α in A, f α).re at h
    rw [hu,Complex.add_re]
    linarith [neg_le_abs (∫ α in Ioc 0 1 \ A, f α).re]
  rw [hc,Complex.natCast_re] at hpos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by exact_mod_cast hpos :
    0 < #{x ∈ liftBox s N | ∑ i, x i ^ k = (n:ℤ)})
  obtain ⟨hbox,hsum⟩ := Finset.mem_filter.mp hx
  refine ⟨fun i => (x i).toNat, ?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  convert hsum using 2 with i
  have hl := (mem_liftBox.mp hbox i).1
  simp [Int.toNat_of_nonneg (by omega : 0 ≤ x i)]

/-- At a single summand count it suffices to prove one moment estimate
whose exponent loss is strictly less than the available minor-arc saving. -/
theorem waring_of_fixed_moment {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k < s)
    {δ σ η A : ℝ} (hgap : η < ((s-2*k:ℕ):ℝ)*σ)
    (hWeyl : WeylMinorEstimate k δ σ) (hMaj : MajorLowerEstimate k s δ)
    (hM : ∀ P : ℝ, 1 ≤ P → (Mk k ⌊P⌋₊:ℝ) ≤ A*P^((k:ℝ)+η)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSumOfPowers k s n := by
  obtain ⟨B,hB,hW⟩ := hWeyl
  obtain ⟨c,hc,hmajor⟩ := hMaj
  let t := s-2*k
  have hst : 2*k+t = s := by dsimp [t]; omega
  have hHt := targetHeight_tendsto hk
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hgap) |>.comp hHt).eventually (eventually_gt_atTop (B^t*A/c))
  have hevent : ∀ᶠ n : ℕ in atTop, IsSumOfPowers k s n := by
    filter_upwards [hHt.eventually (eventually_ge_atTop 1), hHt.eventually hW, hlarge, hmajor]
      with n hP hw hsmall hmaj
    let P := targetHeight k n
    change 1 ≤ P at hP
    change B^t*A/c < P^((t:ℝ)*σ-η) at hsmall
    have hPpos : 0 < P := by linarith
    have hbnd := minor_arc_exponent k t n P σ η A B hP hB _ (measurable_minorArcs k δ P)
      (fun _ h => h.1) hw (hM P hP)
    rw [hst] at hbnd
    have hexp : (k:ℝ)+t-((t:ℝ)*σ-η) = (s:ℝ)-k-((t:ℝ)*σ-η) := by
      have H : (2:ℝ)*k+t = s := by exact_mod_cast hst
      linarith
    rw [hexp] at hbnd
    apply count_positive_of_arcs (majorArcs k δ P) (measurable_majorArcs k δ P) (fun _ h => h.1)
    apply lt_of_le_of_lt hbnd (lt_of_lt_of_le ?_ hmaj)
    have hmul := (div_lt_iff₀ hc).mp hsmall
    rw [Real.rpow_sub hPpos, mul_div_assoc', div_lt_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    nlinarith [mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hPpos ((s:ℝ)-k))]
  exact eventually_atTop.mp hevent

/-- The preprint's fixed auxiliary degree condition in §5, including the
floor of the real target height. -/
theorem waring_of_one_chart {k s d : ℕ} (hk : 3 ≤ k) (hs : 2*k < s) (hd : 2 ≤ d)
    {δ σ : ℝ} (hgap : 2/(d:ℝ) < ((s-2*k:ℕ):ℝ)*σ)
    (hgeo : DiagonalChartInput k d) (hW : WeylMinorEstimate k δ σ) (hMaj : MajorLowerEstimate k s δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSumOfPowers k s n := by
  have hdk : 2 ≤ d*k := le_trans hd (Nat.le_mul_of_pos_right d (by omega))
  obtain ⟨A,hA⟩ := moment_from_uniform k d (d*k-2) (by omega) (by omega) hgeo.signed
  exact waring_of_fixed_moment (by omega) hs hgap hW hMaj hA

/-- The minor-arc power saving absorbs an arbitrary critical moment loss. -/
theorem circleMethod_of_arcEstimates {k : ℕ} (hk : 1 ≤ k) (harcs : ClassicalArcEstimates k) :
    CircleMethodImplication k := by
  obtain ⟨δ,σ,_,_,hσ,hW,hMaj⟩ := harcs
  intro s hs hK hlocal
  let t := s-2*k
  have ht : (0:ℝ) < t := by exact_mod_cast (by dsimp [t]; omega : 0<t)
  let η := (t:ℝ)*σ/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A,hA,hM⟩ := moment_epsilon_of_Kstar hk hK η hη
  apply waring_of_fixed_moment hk hs (η := η) _ hW (hMaj s hs hlocal) hM
  change (t:ℝ)*σ/2 < t*σ
  linarith [mul_pos ht hσ]

/-- Corollary 1.3 with only the geometric chart and analytic estimates as inputs.
All primitive local bounds are discharged by the project. -/
theorem waring_from_charts_and_arcs {k : ℕ} (hk : 3 ≤ k)
    (hgeo : ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) (harcs : ClassicalArcEstimates k) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) :=
  waring_bounds hk (hypothesisKstar_of_charts hk hgeo)
    (circleMethod_of_arcEstimates (by omega) harcs) (localWidths_proved hk)

end BLWaring

end UnitCircle

-- BLWaring.Characters
section UnitCharacters
/-!
# Real-frequency characters and periodic sums

The normalization is e(t) = exp(2πit). The complete rational sum is the
mean over one period, with precisely the same convention as the Weyl sum.
-/

open Finset MeasureTheory

namespace BLWaring

noncomputable def character (t : ℝ) : ℂ := Complex.exp (Complex.I * (2*Real.pi*t : ℝ))

@[continuity,fun_prop] theorem continuous_character : Continuous character := by unfold character; fun_prop

@[simp] theorem character_zero : character 0 = 1 := by simp [character]

theorem character_add (x y : ℝ) : character (x+y) = character x*character y := by
  simp [character,mul_add,Complex.exp_add]

@[simp] theorem norm_character (t : ℝ) : ‖character t‖ = 1 := by
  simp [character,Complex.norm_exp,Complex.mul_re]

@[simp] theorem character_integer (z : ℤ) : character z = 1 := by
  unfold character
  convert Complex.exp_int_mul_two_pi_mul_I z using 2
  push_cast
  ring

theorem character_shift {x y : ℝ} {z : ℤ} (h : x = y+z) : character x = character y := by
  rw [h,character_add,character_integer,mul_one]

theorem character_lipschitz (x y : ℝ) : ‖character x-character y‖ ≤ 2*Real.pi*|x-y| := by
  have he := character_add (x-y) y
  rw [sub_add_cancel] at he
  rw [he,← sub_one_mul,norm_mul,norm_character,mul_one]
  simpa [character,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y)))

theorem phase_eq_character (m : ℤ) (t : ℝ) : phase m t = character (m*t) := by
  unfold phase character
  congr 1
  push_cast
  ring

/-- Positive roots indexed by the finite range 0,...,N−1. -/
theorem weylSum_range (k N : ℕ) (α : ℝ) :
    weylSum k N α = ∑ j ∈ range N, character (α*((j+1:ℕ):ℝ)^k) := by
  unfold weylSum
  refine Finset.sum_bij' (fun x _ => (x-1).toNat) (fun j _ => (j:ℤ)+1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    apply Finset.mem_range.mpr
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    apply Finset.mem_Icc.mpr
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro j _
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    rw [phase_eq_character]
    have he : (((x-1).toNat+1 : ℕ) : ℤ) = x := by omega
    have he' : (((x-1).toNat+1 : ℕ) : ℝ) = x := by exact_mod_cast he
    rw [he',Int.cast_pow,mul_comm]

noncomputable def rationalPhase (k q a j : ℕ) : ℂ :=
  character (((a:ℝ)/q)*((j+1:ℕ):ℝ)^k)

theorem rationalPhase_periodic (k q a : ℕ) (hq : 0 < q) : Function.Periodic (rationalPhase k q a) q := by
  intro j
  have hcon : (j+q+1)^k ≡ (j+1)^k [MOD q] := by
    apply Nat.ModEq.pow
    simp [Nat.ModEq,Nat.add_mod,add_assoc]
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hcon)
  unfold rationalPhase
  apply character_shift (z := -((a:ℤ)*z))
  have hq' : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast at hz ⊢
  have hr : ((j:ℝ)+1)^k - ((j:ℝ)+q+1)^k = q*z := by exact_mod_cast hz
  field_simp
  linear_combination -(a:ℝ)*hr

noncomputable def periodMean (A : ℕ → ℂ) (q : ℕ) : ℂ := (∑ j ∈ range q, A j)/(q:ℂ)

noncomputable def completeSum (k q a : ℕ) : ℂ := ∑ j ∈ range q, rationalPhase k q a j

theorem norm_periodMean_le {A : ℕ → ℂ} (hA : ∀ j, ‖A j‖ ≤ 1) {q : ℕ} (hq : 0 < q) :
    ‖periodMean A q‖ ≤ 1 := by
  rw [periodMean,norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  calc ‖∑ j ∈ range q, A j‖ ≤ ∑ j ∈ range q, ‖A j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ range q, (1:ℝ) := Finset.sum_le_sum fun j _ => hA j
    _ = _ := by simp

theorem norm_centered_partial_sum {A : ℕ → ℂ} {q : ℕ} (hq : 0 < q) (hper : Function.Periodic A q)
    (hA : ∀ j, ‖A j‖ ≤ 1) (N : ℕ) : ‖∑ j ∈ range N, (A j-periodMean A q)‖ ≤ 2*q := by
  let f := fun j => A j-periodMean A q
  have hf : Function.Periodic f q := fun j => by simp [f,hper j]
  have hz : ∑ j ∈ range q, f j = 0 := by
    simp [f,periodMean,Finset.sum_sub_distrib]
    field_simp [show (q:ℂ) ≠ 0 by exact_mod_cast hq.ne']
    simp
  have hblock (m r : ℕ) : (∑ j ∈ range (m*q+r), f j) = ∑ j ∈ range r, f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m+1)*q+r = q+(m*q+r) by ring, Finset.sum_range_add,hz,zero_add]
      have ht (x : ℕ) : f (q+x) = f x := by simpa only [add_comm q] using hf x
      simpa only [ht] using ih
  have hN : N/q*q+N%q = N := by simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  change ‖∑ j ∈ range N, f j‖ ≤ _
  rw [← hN, hblock]
  calc ‖∑ j ∈ range (N%q), f j‖ ≤ ∑ j ∈ range (N%q), ‖f j‖ := norm_sum_le ..
    _ ≤ ∑ _j ∈ range (N%q), (2:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (norm_sub_le ..).trans (by linarith [hA j,norm_periodMean_le hA hq])
    _ ≤ 2*(q:ℝ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      nlinarith [show (N%q:ℕ) < (q:ℝ) by exact_mod_cast Nat.mod_lt N hq]

end BLWaring

end UnitCharacters

-- BLWaring.MajorApprox
section UnitMajorApprox
/-!
# Approximation of the Weyl sum on a rational arc

Abel summation and a Riemann sum give a uniform elementary error of order
q(1 + |β| P^k). On the arcs of §5 it is O(P^δ). The proof treats the
fractional part of the real height explicitly.
-/

open Finset MeasureTheory Set
open scoped Interval

namespace BLWaring

noncomputable def oscillation (k : ℕ) (β x : ℝ) : ℂ := character (β*x^k)

noncomputable def oscillatoryIntegral (k : ℕ) (β P : ℝ) : ℂ :=
  ∫ x in 0..P, oscillation k β x

@[continuity,fun_prop] theorem continuous_oscillation (k : ℕ) (β : ℝ) : Continuous (oscillation k β) := by
  unfold oscillation
  fun_prop

@[simp] theorem norm_oscillation (k : ℕ) (β x : ℝ) : ‖oscillation k β x‖ = 1 := norm_character _

theorem oscillation_variation (k : ℕ) (β : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖oscillation k β y - oscillation k β x‖ ≤ (2*Real.pi*|β|)*(y^k-x^k) := by
  have h := character_lipschitz (β*y^k) (β*x^k)
  rwa [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)),← mul_assoc] at h

/-- The quantitative Abel-summation bound for finite weights. -/
theorem abel_error (f g : ℕ → ℂ) (N : ℕ) (B V : ℝ) (hB : 0 ≤ B)
    (hpartial : ∀ m, ‖∑ j ∈ range m, f j‖ ≤ B) (hg : ∀ j, ‖g j‖ ≤ 1)
    (hV : (∑ i ∈ range (N-1), ‖g (i+1)-g i‖) ≤ V) :
    ‖∑ i ∈ range N, f i*g i‖ ≤ B*(1+V) := by
  have he := Finset.sum_range_by_parts' f g N
  simp only [smul_eq_mul] at he
  rw [he]
  apply (norm_sub_le ..).trans
  calc _ ≤ B*1 + ∑ i ∈ range (N-1), ‖(∑ j ∈ range (i+1), f j)*(g (i+1)-g i)‖ := by
           apply add_le_add _ (norm_sum_le ..)
           rw [norm_mul]
           exact mul_le_mul (hpartial _) (hg _) (norm_nonneg _) hB
       _ ≤ B*1 + B*(∑ i ∈ range (N-1), ‖g (i+1)-g i‖) := by
           rw [Finset.mul_sum]
           apply add_le_add le_rfl
           apply Finset.sum_le_sum
           intro i _
           rw [norm_mul]
           exact mul_le_mul_of_nonneg_right (hpartial _) (norm_nonneg _)
       _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hB)

theorem sampled_variation (k N : ℕ) (β : ℝ) :
    (∑ j ∈ range (N-1), ‖oscillation k β ((j+2:ℕ):ℝ) - oscillation k β ((j+1:ℕ):ℝ)‖) ≤
      (2*Real.pi*|β|)*(N:ℝ)^k := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    simp only [Nat.add_one_sub_one]
    let b := fun j : ℕ => ((j+1:ℕ):ℝ)^k
    calc _ ≤ ∑ j ∈ range N, (2*Real.pi*|β|)*(b (j+1)-b j) := by
             apply sum_le_sum
             intro j _
             exact oscillation_variation k β (by positivity) (by exact_mod_cast (by omega : j+1 ≤ j+2))
         _ = (2*Real.pi*|β|)*(b N-b 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
         _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [b]; positivity)) (by positivity)

private theorem right_sum_step (k : ℕ) (β : ℝ) (j : ℕ) :
    ‖oscillation k β (j+1) - ∫ t in (j:ℝ)..(j+1), oscillation k β t‖ ≤
      (2*Real.pi*|β|)*(((j:ℝ)+1)^k - (j:ℝ)^k) := by
  let b := (j:ℝ)+1
  have hj : (j:ℝ) ≤ b := by dsimp [b]; linarith
  have he : oscillation k β b - (∫ t in (j:ℝ)..b, oscillation k β t) =
      ∫ t in (j:ℝ)..b, (oscillation k β b - oscillation k β t) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..) ((continuous_oscillation k β).intervalIntegrable ..)]
    simp [b,intervalIntegral.integral_const]
  rw [he]
  have hc := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j:ℝ)) (b := b)
    (C := (2*Real.pi*|β|)*(b^k-(j:ℝ)^k)) (f := fun x => oscillation k β b-oscillation k β x) (by
      intro t ht
      rw [uIoc_of_le hj] at ht
      have h0 : (0:ℝ) ≤ j := by positivity
      exact (oscillation_variation k β (h0.trans ht.1.le) ht.2).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ h0 ht.1.le k) _) (by positivity)))
  simpa [b] using hc

theorem right_sum_error (k N : ℕ) (β : ℝ) :
    ‖(∑ j ∈ range N, oscillation k β ((j+1:ℕ):ℝ)) - oscillatoryIntegral k β N‖ ≤
      (2*Real.pi*|β|)*(N:ℝ)^k := by
  let g := oscillation k β
  have hc := continuous_oscillation k β
  have he : oscillatoryIntegral k β N = ∑ j ∈ range N, ∫ t in (j:ℝ)..((j:ℝ)+1), g t := by
    simpa [oscillatoryIntegral,g] using
      (intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)) (n := N)
        (f := g) (fun _ _ => hc.intervalIntegrable ..)).symm
  rw [he,← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j ∈ range N, ‖oscillation k β ((j+1:ℕ):ℝ) - ∫ t in (j:ℝ)..((j:ℝ)+1), g t‖ := norm_sum_le ..
       _ ≤ ∑ j ∈ range N, (2*Real.pi*|β|)*(((j+1:ℕ):ℝ)^k-(j:ℝ)^k) := by
             apply sum_le_sum
             intro j _
             simpa [g] using right_sum_step k β j
       _ ≤ _ := by
             rw [← Finset.mul_sum,Finset.sum_range_sub (fun j : ℕ => (j:ℝ)^k)]
             exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem norm_integral_tail (k : ℕ) (β : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ‖oscillatoryIntegral k β ⌊P⌋₊ - oscillatoryIntegral k β P‖ ≤ 1 := by
  let N := ⌊P⌋₊
  have hN : (N:ℝ) ≤ P := Nat.floor_le hP
  have hi := (continuous_oscillation k β).intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 N) (hi N P)
  unfold oscillatoryIntegral
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (N:ℝ)) (b := P)
    (f := oscillation k β) (C := 1) (fun _ _ => (norm_oscillation ..).le)
  rw [← he, sub_add_cancel_left, norm_neg]
  rw [abs_of_nonneg (sub_nonneg.mpr hN)] at hb
  linarith [Nat.lt_floor_add_one P]

/-- The elementary major-arc approximation with an explicit absolute constant. -/
theorem major_arc_approx (k q a : ℕ) (hq : 0 < q) (β P : ℝ) (hP : 0 ≤ P) :
    ‖weylSum k ⌊P⌋₊ ((a:ℝ)/q+β) - periodMean (rationalPhase k q a) q * oscillatoryIntegral k β P‖ ≤
      (2*(q:ℝ)+1)*(1+(2*Real.pi*|β|)*P^k) := by
  let A := rationalPhase k q a
  let μ := periodMean A q
  let N := ⌊P⌋₊
  let g := fun j : ℕ => oscillation k β ((j+1:ℕ):ℝ)
  let L := 2*Real.pi*|β|
  have hA (j : ℕ) : ‖A j‖ ≤ 1 := (norm_character _).le
  have hμ : ‖μ‖ ≤ 1 := norm_periodMean_le hA hq
  have hw : weylSum k N ((a:ℝ)/q+β) = ∑ j ∈ range N, A j*g j := by
    simp only [weylSum_range,add_mul,character_add,g,oscillation,A,rationalPhase]
  have hab := abel_error (fun j => A j-μ) g N (2*q) (L*(N:ℝ)^k) (by positivity)
    (norm_centered_partial_sum hq (rationalPhase_periodic k q a hq) hA)
    (fun _ => (norm_oscillation ..).le) (sampled_variation k N β)
  have hid : weylSum k N ((a:ℝ)/q+β)-μ*oscillatoryIntegral k β P =
      (∑ j ∈ range N, (A j-μ)*g j)+μ*((∑ j ∈ range N, g j)-oscillatoryIntegral k β N)
        +μ*(oscillatoryIntegral k β N-oscillatoryIntegral k β P) := by
    simp only [hw,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [hid]
  have hreal : (N:ℝ)^k ≤ P^k := pow_le_pow_left₀ (by positivity) (Nat.floor_le hP) k
  have hr := right_sum_error k N β
  have htail := norm_integral_tail k β hP
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) le_rfl).trans
  rw [norm_mul,norm_mul]
  have hr' : ‖μ‖*‖(∑ j ∈ range N, g j)-oscillatoryIntegral k β N‖ ≤ L*(N:ℝ)^k :=
    (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by simpa [L,g] using hr)
  have ht' : ‖μ‖*‖oscillatoryIntegral k β N-oscillatoryIntegral k β P‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by simpa [N] using htail)
  change _ ≤ (2*(q:ℝ)+1)*(1+L*P^k)
  nlinarith [mul_le_mul_of_nonneg_left hreal hL,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal hL) hq0]

end BLWaring

end UnitMajorApprox

-- BLWaring.ArcMeasure
section UnitArcMeasure
/-!
# Rational major arcs: measure, disjointness, pointwise approximation
-/

open Finset MeasureTheory Set

namespace BLWaring

noncomputable def arcInterval (r : ℝ) (q a : ℕ) : Set ℝ := Set.Icc (((a:ℝ)-r)/q) (((a:ℝ)+r)/q)

theorem mem_arcInterval {r α : ℝ} {q a : ℕ} (hq : 0 < q) :
    α ∈ arcInterval r q a ↔ |(q:ℝ)*α-a| ≤ r := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  change _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [div_le_iff₀ hq',le_div_iff₀ hq',abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

noncomputable def arcIndices (Y : ℝ) : Finset (ℕ × ℕ) :=
  {p ∈ (Finset.Icc 1 ⌊Y⌋₊) ×ˢ (Finset.range (⌊Y⌋₊+1)) | p.2 ≤ p.1 ∧ p.2.Coprime p.1}

theorem mem_arcIndices {Y : ℝ} {q a : ℕ} (hY : 0 ≤ Y) :
    (q,a) ∈ arcIndices Y ↔ 0 < q ∧ a ≤ q ∧ a.Coprime q ∧ (q:ℝ) ≤ Y := by
  simp only [arcIndices,mem_filter,mem_product,Finset.mem_Icc,Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hq,hq'⟩,_⟩,ha,hc⟩
    exact ⟨hq,ha,hc,(Nat.le_floor_iff hY).mp hq'⟩
  · rintro ⟨hq,ha,hc,hy⟩
    have hq' := (Nat.le_floor_iff hY).mpr hy
    exact ⟨⟨⟨hq,hq'⟩,by omega⟩,ha,hc⟩

theorem majorArcs_finite {k : ℕ} {δ P : ℝ} (hP : 0 ≤ P) :
    majorArcs k δ P = Set.Ioc 0 1 ∩ ⋃ p ∈ arcIndices (P^δ), arcInterval (P^(δ-k)) p.1 p.2 := by
  ext α
  simp only [majorArcs,mem_inter_iff,mem_iUnion,mem_ofPred_eq,and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨q,a,h,ha⟩
    exact ⟨(q,a),(mem_arcIndices (Real.rpow_nonneg hP δ)).mpr h,(mem_arcInterval h.1).mpr ha⟩
  · rintro ⟨⟨q,a⟩,hj,hy⟩
    have h := (mem_arcIndices (Real.rpow_nonneg hP δ)).mp hj
    exact ⟨q,a,h,(mem_arcInterval h.1).mp hy⟩

set_option maxHeartbeats 500000 in
theorem majorArc_measure (k : ℕ) (δ P : ℝ) (hP : 0 < P) :
    volume.real (majorArcs k δ P) ≤ 4*P^(2*δ-k) := by
  let Q := ⌊P^δ⌋₊
  let r := P^(δ-k)
  let J := Finset.Icc 1 Q
  let A := fun q a => Set.Ioc (0:ℝ) 1 ∩ arcInterval r q a
  let U := ⋃ q ∈ J, ⋃ a ∈ Finset.range (q+1), A q a
  have hu : U ⊆ Set.Ioc 0 1 := by
    intro x hx
    obtain ⟨q,_,a,_,h⟩ := by simpa only [U,mem_iUnion] using hx
    exact h.1
  have hsub : majorArcs k δ P ⊆ U := by
    intro x hx
    obtain ⟨hI,q,a,h,hy⟩ := by
      simpa only [majorArcs,mem_inter_iff,mem_iUnion,mem_ofPred_eq] using hx
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨h.1,Nat.le_floor h.2.2.2⟩,
      mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.1),
        hI,(mem_arcInterval h.1).mpr hy⟩⟩⟩⟩
  have hr : 0 ≤ r := Real.rpow_nonneg hP.le _
  have hrow (q : ℕ) (hq : q ∈ J) : (∑ a ∈ Finset.range (q+1), volume.real (A q a)) ≤ 4*r := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hq' : (0:ℝ) < q := by exact_mod_cast hq0
    have hmeasure (a : ℕ) : volume.real (A q a) ≤ 2*r/q := by
      apply (measureReal_mono (s₁ := A q a) (s₂ := arcInterval r q a) inter_subset_right isCompact_Icc.measure_lt_top.ne).trans
      rw [arcInterval,Real.volume_real_Icc_of_le (by gcongr; linarith)]
      exact le_of_eq (by ring)
    calc _ ≤ ∑ _a ∈ Finset.range (q+1), 2*r/q := sum_le_sum fun a _ => hmeasure a
      _ = ((q:ℝ)+1)*(2*r/q) := by simp
      _ ≤ 4*r := by
        rw [← mul_div_assoc,div_le_iff₀ hq']
        nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hq0 : (1:ℝ) ≤ q) hr]
  calc volume.real (majorArcs k δ P) ≤ volume.real U :=
         measureReal_mono hsub (measure_ne_top_of_subset (hu.trans Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top.ne)
    _ ≤ ∑ q ∈ J, volume.real (⋃ a ∈ Finset.range (q+1), A q a) := measureReal_biUnion_finset_le .. 
    _ ≤ ∑ q ∈ J, 4*r := sum_le_sum fun q hq => (measureReal_biUnion_finset_le ..).trans (hrow q hq)
    _ = (Q:ℝ)*(4*r) := by simp [J,Nat.card_Icc]
    _ ≤ P^δ*(4*r) := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hP.le _)) (by positivity)
    _ = _ := by
      dsimp [r]
      rw [show P^δ*(4*P^(δ-k)) = 4*(P^δ*P^(δ-k)) by ring, ← Real.rpow_add hP]
      congr 2
      ring

/-- Uniqueness of a reduced rational arc when twice the product of its
denominator cutoff and its numerator tolerance is less than one. -/
theorem arc_unique {Y r α : ℝ} (hY : 0 ≤ Y) (hsmall : 2*Y*r < 1)
    {p p' : ℕ×ℕ} (hp : p ∈ arcIndices Y) (hp' : p' ∈ arcIndices Y)
    (hx : α ∈ arcInterval r p.1 p.2) (hx' : α ∈ arcInterval r p'.1 p'.2) : p = p' := by
  rcases p with ⟨q,a⟩
  rcases p' with ⟨Q,A⟩
  obtain ⟨hq,_,hc,hqY⟩ := (mem_arcIndices hY).mp hp
  obtain ⟨hQ,_,hC,hQY⟩ := (mem_arcIndices hY).mp hp'
  have he := (mem_arcInterval hq).mp hx
  have he' := (mem_arcInterval hQ).mp hx'
  have hr := (abs_nonneg _).trans he
  have hk : |(a:ℝ)*Q-A*q| < 1 := by
    calc |(a:ℝ)*Q-A*q| = |(q:ℝ)*(Q*α-A)-Q*(q*α-a)| := by congr 1; ring
      _ ≤ |(q:ℝ)*(Q*α-A)|+|(Q:ℝ)*(q*α-a)| := abs_sub _ _
      _ ≤ (q:ℝ)*r+Q*r := by
        simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
        gcongr
      _ ≤ 2*Y*r := by nlinarith [mul_le_mul_of_nonneg_right hqY hr,mul_le_mul_of_nonneg_right hQY hr]
      _ < 1 := hsmall
  have hint : |(a:ℤ)*Q-A*q| < 1 := by exact_mod_cast hk
  rw [abs_lt] at hint
  have hcross : a*Q = A*q := by exact_mod_cast (by omega : (a:ℤ)*Q = A*q)
  have hd : q ∣ Q := hc.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q A)
  have hd' : Q ∣ q := hC.symm.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left Q a)
  have hsame := Nat.dvd_antisymm hd hd'
  subst Q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq hcross)

/-- On a major arc the approximation error is at most a constant times P^δ. -/
theorem bound_on_arc (k q a : ℕ) (δ P α : ℝ) (hP : 1 ≤ P) (hq : 0 < q) (hqY : (q:ℝ) ≤ P^δ)
    (hx : α ∈ arcInterval (P^(δ-k)) q a) :
    ‖weylSum k ⌊P⌋₊ α - periodMean (rationalPhase k q a) q * oscillatoryIntegral k (α-a/q) P‖ ≤
      (3*(1+2*Real.pi))*P^δ := by
  have hP' : 0 < P := by linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hΔ : (q:ℝ)*|α-a/q| ≤ P^(δ-k) := by
    have he : (q:ℝ)*(α-a/q) = q*α-a := by field_simp
    calc (q:ℝ)*|α-a/q| = |(q:ℝ)*(α-a/q)| := by rw [abs_mul,abs_of_pos hq']
      _ ≤ _ := he ▸ (mem_arcInterval hq).mp hx
  have hscale : P^(δ-k)*P^k = P^δ := by rw [Real.rpow_sub hP',(Real.rpow_natCast P k)]; field_simp
  have hprod := mul_le_mul_of_nonneg_right hΔ (pow_nonneg hP'.le k)
  rw [hscale] at hprod
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hM := major_arc_approx k q a hq (α-a/q) P hP'.le
  rw [show (a:ℝ)/q+(α-a/q)=α by ring] at hM
  apply hM.trans
  calc _ ≤ (3*(q:ℝ))*(1+2*Real.pi*|α-a/q| * P^k) := by gcongr; linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hprod Real.pi_pos.le]

end BLWaring

end UnitArcMeasure

-- BLWaring.ArcReplacement
section UnitArcReplacement
/-!
# Replacement by the complete-sum model on the major arcs

The model is a measurable finite sum of interval indicators. On disjoint
arcs it takes exactly the complete-sum value times the oscillatory
integral of §5. An explicit bound for replacing the s-th power recovers
the exponent s−k−1+3δ.
-/

open Finset MeasureTheory Set Filter
open scoped Interval

namespace BLWaring

@[continuity,fun_prop] theorem continuous_oscillatoryIntegral (k : ℕ) (P : ℝ) :
    Continuous (fun β => oscillatoryIntegral k β P) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry oscillation
  fun_prop

theorem norm_oscillatoryIntegral_le (k : ℕ) (β : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ‖oscillatoryIntegral k β P‖ ≤ P := by
  simpa [oscillatoryIntegral,abs_of_nonneg hP] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := P) (C := 1)
      (f := oscillation k β) (fun _ _ => (norm_oscillation ..).le))

theorem norm_weylSum_le (k N : ℕ) (α : ℝ) : ‖weylSum k N α‖ ≤ N := by
  rw [weylSum_range]
  exact (norm_sum_le ..).trans (by simp)

noncomputable def arcTerm (k : ℕ) (P : ℝ) (p : ℕ×ℕ) (α : ℝ) : ℂ :=
  periodMean (rationalPhase k p.1 p.2) p.1 * oscillatoryIntegral k (α-p.2/p.1) P

noncomputable def majorModel (k : ℕ) (δ P α : ℝ) : ℂ :=
  ∑ p ∈ arcIndices (P^δ), (arcInterval (P^(δ-k)) p.1 p.2).indicator (arcTerm k P p) α

theorem measurable_majorModel (k : ℕ) (δ P : ℝ) : Measurable (majorModel k δ P) := by
  apply Finset.measurable_sum
  intro p _
  apply Measurable.indicator _ measurableSet_Icc
  apply Continuous.measurable
  unfold arcTerm
  fun_prop

theorem majorModel_eq_term {k : ℕ} {δ P α : ℝ} (hP : 0 ≤ P)
    (hsep : 2*P^δ*P^(δ-k) < 1) {p : ℕ×ℕ} (hp : p ∈ arcIndices (P^δ))
    (hα : α ∈ arcInterval (P^(δ-k)) p.1 p.2) : majorModel k δ P α = arcTerm k P p α := by
  classical
  rw [majorModel,Finset.sum_eq_single p,Set.indicator_of_mem hα]
  · intro q hq hne
    exact Set.indicator_of_notMem (fun h => hne (arc_unique (Real.rpow_nonneg hP _) hsep hq hp h hα)) _
  · exact fun hs => (hs hp).elim

theorem majorModel_bounds {k : ℕ} {δ P α : ℝ} (hP : 1 ≤ P) (hsep : 2*P^δ*P^(δ-k) < 1)
    (hm : α ∈ majorArcs k δ P) :
    ‖majorModel k δ P α‖ ≤ P ∧
      ‖weylSum k ⌊P⌋₊ α-majorModel k δ P α‖ ≤ (3*(1+2*Real.pi))*P^δ := by
  have hp : 0 ≤ P := zero_le_one.trans hP
  rw [majorArcs_finite hp] at hm
  obtain ⟨⟨q,a⟩,hq,hα⟩ := by simpa only [mem_iUnion] using hm.2
  obtain ⟨hq0,_,_,hqY⟩ := (mem_arcIndices (Real.rpow_nonneg hp _)).mp hq
  rw [majorModel_eq_term hp hsep hq hα]
  constructor
  · rw [arcTerm,norm_mul]
    exact (mul_le_mul (norm_periodMean_le (fun j => (norm_character _).le) hq0) (norm_oscillatoryIntegral_le k (α-a/q) hp)
      (norm_nonneg _) zero_le_one).trans (by simp)
  · exact bound_on_arc k q a δ P α hP hq0 hqY hα

private theorem norm_pow_diff (t : ℕ) (x y : ℂ) (P : ℝ) (hP : 0 ≤ P) (hx : ‖x‖ ≤ P) (hy : ‖y‖ ≤ P) :
    ‖x^(t+1)-y^(t+1)‖ ≤ ((t:ℝ)+1)*P^t*‖x-y‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : x^(t+1+1)-y^(t+1+1) = x*(x^(t+1)-y^(t+1))+(x-y)*y^(t+1) := by ring
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_pow]
    calc _ ≤ P*(((t:ℝ)+1)*P^t*‖x-y‖)+‖x-y‖*P^(t+1) := by gcongr
      _ = _ := by push_cast; ring

theorem majorArc_replacement (k t : ℕ) (n : ℤ) (δ P : ℝ) (hP : 1 ≤ P) (hsep : 2*P^δ*P^(δ-k) < 1) :
    ‖(∫ α in majorArcs k δ P, weylSum k ⌊P⌋₊ α^(t+1)*phase (-n) α) -
      (∫ α in majorArcs k δ P, majorModel k δ P α^(t+1)*phase (-n) α)‖ ≤
      (12*((t:ℝ)+1)*(1+2*Real.pi))*P^((t:ℝ)+3*δ-k) := by
  let M := majorArcs k δ P
  let f := fun α => weylSum k ⌊P⌋₊ α^(t+1)*phase (-n) α
  let g := fun α => majorModel k δ P α^(t+1)*phase (-n) α
  have hpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hI : M ⊆ Set.Ioc 0 1 := fun _ h => h.1
  have hm : volume M < ⊤ := measure_lt_top_of_subset (hI.trans Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top.ne
  have hf : IntegrableOn f M := (show Continuous f by dsimp [f]; fun_prop).integrableOn_Ioc.mono_set hI
  have hg : IntegrableOn g M := by
    apply IntegrableOn.of_bound hm (C := P^(t+1))
      (((measurable_majorModel k δ P).pow_const (t+1)).mul (continuous_phase _).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurable_majorArcs k δ P)] with α hα
    simpa [g,norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (majorModel_bounds hP hsep hα).1 (t+1)
  change ‖(∫ α in M, f α) - ∫ α in M, g α‖ ≤ _
  rw [← integral_sub hf hg]
  let C := ((t:ℝ)+1)*P^t*((3*(1+2*Real.pi))*P^δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply (norm_setIntegral_le_of_norm_le_const (C := C) hm ?_).trans
  · calc C*volume.real M ≤ C*(4*P^(2*δ-k)) := mul_le_mul_of_nonneg_left (majorArc_measure k δ P hpos) hC
      _ = _ := by
        dsimp [C]
        rw [← Real.rpow_natCast P t]
        calc _ = (12*((t:ℝ)+1)*(1+2*Real.pi))*((P^(t:ℝ)*P^δ)*P^(2*δ-k)) := by ring
          _ = _ := by rw [← Real.rpow_add hpos,← Real.rpow_add hpos]; congr 2; ring
  · intro α hα
    obtain ⟨hb,he⟩ := majorModel_bounds hP hsep hα
    dsimp only [f,g]
    rw [← sub_mul,norm_mul,norm_phase,mul_one]
    exact (norm_pow_diff t _ _ P hpos.le ((norm_weylSum_le ..).trans (Nat.floor_le hpos.le)) hb).trans
      (mul_le_mul_of_nonneg_left he (by positivity))

theorem arcs_eventually_separate (k : ℕ) (δ : ℝ) (hk : 2*δ < k) :
    ∀ᶠ P : ℝ in atTop, 2*P^δ*P^(δ-k) < 1 := by
  have ht := tendsto_rpow_neg_atTop (by linarith : 0 < (k:ℝ)-2*δ)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with P hP hs
  change P^(-((k:ℝ)-2*δ)) < 1/2 at hs
  rw [mul_assoc,← Real.rpow_add hP,show δ+(δ-k) = -((k:ℝ)-2*δ) by ring]
  linarith

end BLWaring

end UnitArcReplacement

-- BLWaring.OscillatoryDecay
section UnitOscillatoryDecay
/-!
# Decay at the real place

Integration by parts away from zero uses x^(1-k). The derivative of
this weight has one sign, so the endpoint at the upper limit cancels
from the estimate. Homogeneity gives the natural real-frequency scale.
-/

open MeasureTheory Set
namespace BLWaring

private noncomputable def oscFactor (r : ℕ) (β : ℝ) : ℂ :=
  Complex.I * ((2*Real.pi*β*((r:ℝ)+1):ℝ):ℂ)

private theorem osc_deriv (r : ℕ) (β x : ℝ) :
    HasDerivAt (oscillation (r+1) β)
      (oscFactor r β*(x:ℂ)^r*oscillation (r+1) β x) x := by
  let g := fun t : ℝ => 2*Real.pi*(β*t^(r+1))
  have h1 : HasDerivAt g (2*Real.pi*(β*(((r:ℝ)+1)*x^r))) x := by
    simpa [g] using ((((hasDerivAt_id x).pow (r+1)).const_mul β).const_mul (2*Real.pi))
  convert ((h1.ofReal_comp.const_mul Complex.I).cexp) using 1
  · rfl
  · dsimp [g,oscFactor,oscillation,character]
    push_cast
    ring

private noncomputable def inverseWeight (r : ℕ) (x : ℝ) : ℝ := (x^r)⁻¹
private noncomputable def weightLoss (r : ℕ) (x : ℝ) : ℝ := r*x^(r-1)/(x^r)^2

private theorem weight_deriv (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (inverseWeight r) (-weightLoss r x) x := by
  convert ((hasDerivAt_id x).pow r).inv (pow_ne_zero r hx.ne') using 1
  · ext y; simp [inverseWeight]
  · simp [weightLoss,neg_div]

set_option maxHeartbeats 900000 in
theorem osc_tail (r : ℕ) (β : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (2*Real.pi*|β| *((r:ℝ)+1))*‖∫ x in a..b, oscillation (r+1) β x‖ ≤ 2*(a^r)⁻¹ := by
  let f := oscillation (r+1) β
  let c := oscFactor r β
  let w := inverseWeight r
  let L := weightLoss r
  have hx (x : ℝ) (h : x ∈ uIcc a b) : 0 < x := ha.trans_le ((uIcc_of_le hab ▸ h).1)
  have hL (x : ℝ) (h : x ∈ uIcc a b) : 0 ≤ L x := by
    have := hx x h
    dsimp [L,weightLoss]; positivity
  have hcont : ContinuousOn L (uIcc a b) := by
    change ContinuousOn (fun x : ℝ => (r*x^(r-1))/(x^r)^2) _
    exact (continuous_const.mul (continuous_id.pow _)).continuousOn.div
      ((continuous_id.pow r).pow 2).continuousOn (fun x h => pow_ne_zero 2 (pow_ne_zero r (hx x h).ne'))
  have hI : IntervalIntegrable L volume a b := hcont.intervalIntegrable
  have hreal : (∫ x in a..b, L x) = w a-w b := by
    have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (f' := fun x => -L x)
      (fun x h => weight_deriv r (hx x h)) hI.neg
    rw [intervalIntegral.integral_neg] at hr
    change -(∫ x in a..b, L x) = w b-w a at hr
    linarith
  have hnegI : IntervalIntegrable (fun x => ((-L x:ℝ):ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hcont.neg).intervalIntegrable
  have hf : Continuous f := continuous_oscillation .. 
  have hder (x : ℝ) : HasDerivAt f (c*(x:ℂ)^r*f x) x := osc_deriv .. 
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x h => (weight_deriv r (hx x h)).ofReal_comp) (fun x _ => hder x) hnegI
    ((show Continuous (fun x : ℝ => c*(x:ℂ)^r*f x) by fun_prop).intervalIntegrable ..)
  have he (x : ℝ) (h : x ∈ uIcc a b) : (w x:ℂ)*(c*(x:ℂ)^r*f x) = c*f x := by
    dsimp [w,inverseWeight]
    push_cast
    field_simp [show (x:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (hx x h).ne']
  change (∫ x in a..b, (w x:ℂ)*(c*(x:ℂ)^r*f x)) =
    (w b:ℂ)*f b-(w a:ℂ)*f a-∫ x in a..b, ((-L x:ℝ):ℂ)*f x at hparts
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul] at hparts
  have hrem : ‖∫ x in a..b, ((-L x:ℝ):ℂ)*f x‖ ≤ w a-w b := by
    calc _ ≤ ∫ x in a..b, ‖((-L x:ℝ):ℂ)*f x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, L x := intervalIntegral.integral_congr (fun x h => by
        simp [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hL x h)])
      _ = _ := hreal
  have hnorm (x : ℝ) (h : 0 < x) : ‖(w x:ℂ)*f x‖ = w x := by
    simp [f,w,inverseWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  have hc : ‖c‖ = 2*Real.pi*|β| *((r:ℝ)+1) := by
    change ‖Complex.I*((2*Real.pi*β*((r:ℝ)+1):ℝ):ℂ)‖ = _
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    simp only [abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : (0:ℝ)<r+1)]
  rw [← hc,← norm_mul]
  change ‖c*∫ x in a..b, f x‖ ≤ _
  rw [hparts]
  apply (norm_sub_le ..).trans
  have he1 := norm_sub_le ((w b:ℂ)*f b) ((w a:ℂ)*f a)
  rw [hnorm _ (ha.trans_le hab),hnorm _ ha] at he1
  change _ ≤ 2*w a
  linarith

/-- Dilation with its Jacobian, valid for both signs of the frequency. -/
theorem oscillatory_scale (k : ℕ) (β : ℝ) {P : ℝ} (hP : 0 < P) :
    oscillatoryIntegral k β P = (P:ℂ)*oscillatoryIntegral k (β*P^k) 1 := by
  have hh := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1) (oscillation k β) hP.ne'
  have he (x : ℝ) : oscillation k β (P*x) = oscillation k (β*P^k) x := by
    simp only [oscillation,mul_pow,mul_assoc]
  simp_rw [he] at hh
  simp only [mul_zero,mul_one] at hh
  change oscillatoryIntegral k (β*P^k) 1 = P⁻¹ • oscillatoryIntegral k β P at hh
  rw [hh,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hP.ne'),one_mul]

theorem oscillatory_frequency_bound {k : ℕ} (hk : 1 ≤ k) {β P : ℝ} (hβ : β ≠ 0) (hP : 0 ≤ P) :
    ‖oscillatoryIntegral k β P‖ ≤ 2*|β| ^ (-(1/(k:ℝ))) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let a := |β| ^ (-(1/((r+1:ℕ):ℝ)))
  have hβp := abs_pos.mpr hβ
  have ha : 0 < a := Real.rpow_pos_of_pos hβp _
  by_cases hab : P ≤ a
  · exact (norm_oscillatoryIntegral_le _ _ hP).trans (by change P ≤ 2*a; linarith)
  have htail := osc_tail r β ha (le_of_not_ge hab)
  have he : a^(r+1) = |β|⁻¹ := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast hβp.le,show -(1/((r+1:ℕ):ℝ))*((r+1:ℕ):ℝ) = -1 by
      have h : ((r+1:ℕ):ℝ) ≠ 0 := by positivity
      field_simp,Real.rpow_neg_one]
  have hprod : |β| *a^r*a = 1 := by rw [mul_assoc,← pow_succ,he,mul_inv_cancel₀ hβp.ne']
  have hcoeff : 2 ≤ 2*Real.pi*((r:ℝ)+1) := by
    have hπ := Real.pi_gt_three
    nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have ht : ‖∫ x in a..P, oscillation (r+1) β x‖ ≤ a := by
    let V := ‖∫ x in a..P, oscillation (r+1) β x‖
    have hden : 0 < |β| *a^r := mul_pos hβp (pow_pos ha _)
    apply le_of_mul_le_mul_left (a := |β| *a^r) _ hden
    rw [hprod]
    have h1 : 2*|β| *V ≤ (2*Real.pi*|β| *((r:ℝ)+1))*V := by
      have hh := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hβp.le (norm_nonneg _ : 0 ≤ V))
      linarith only [show 2*|β| *V ≤ (2*Real.pi*|β| *((r:ℝ)+1))*V by convert hh using 1 <;> ring]
    have h2 := mul_le_mul_of_nonneg_right (h1.trans htail) (pow_pos ha r).le
    rw [show 2*(a^r)⁻¹*a^r = 2 by field_simp] at h2
    change _*V ≤ 1
    nlinarith
  have hs := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_oscillation (r+1) β).intervalIntegrable (μ := volume) 0 a)
    ((continuous_oscillation (r+1) β).intervalIntegrable (μ := volume) a P)
  unfold oscillatoryIntegral
  rw [← hs]
  apply (norm_add_le ..).trans
  have hfirst := norm_oscillatoryIntegral_le (r+1) β ha.le
  change ‖∫ x in (0:ℝ)..a, oscillation (r+1) β x‖ ≤ a at hfirst
  change _ ≤ 2*a
  linarith

end BLWaring

end UnitOscillatoryDecay

-- BLWaring.SingularIntegral
section UnitSingularIntegral
/-!
# Absolute convergence and truncation of the real singular integral

The normalized integrand is defined on the whole real line. In the
range s ≥ 2k it admits the integrable majorant 2^(s+1)/(1+β²).
-/

open Filter MeasureTheory Set
namespace BLWaring

noncomputable def realKernel (k s : ℕ) (β : ℝ) : ℂ :=
  oscillatoryIntegral k β 1^s*character (-β)

@[continuity,fun_prop] theorem continuous_realKernel (k s : ℕ) : Continuous (realKernel k s) := by
  unfold realKernel
  fun_prop

theorem realKernel_majorant {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) (β : ℝ) :
    ‖realKernel k s β‖ ≤ (2:ℝ)^(s+1)*(1+β^2)⁻¹ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hden : 0 < 1+β^2 := by positivity
  rw [realKernel,norm_mul,norm_pow,norm_character,mul_one,← div_eq_mul_inv,le_div_iff₀ hden]
  by_cases hβ : |β| ≤ 1
  · have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_oscillatoryIntegral_le k β (by norm_num : (0:ℝ) ≤ 1)) s
    rw [one_pow] at hh
    have hb := abs_le.mp hβ
    have h2 : 1+β^2 ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1+β by linarith [hb.1])]
    apply (mul_le_mul hh h2 hden.le zero_le_one).trans
    rw [one_mul,pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s)]
  · have hab : 1 ≤ |β| := (lt_of_not_ge hβ).le
    have hb : β ≠ 0 := by intro he; simp [he] at hβ
    have hf := pow_le_pow_left₀ (norm_nonneg _) (oscillatory_frequency_bound hk hb (by norm_num : (0:ℝ) ≤ 1)) s
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _)] at hf
    have he : -(1/(k:ℝ))*s ≤ -2 := by
      have hsr : 2*(k:ℝ) ≤ s := by exact_mod_cast hs
      field_simp
      linarith
    have hp := Real.rpow_le_rpow_of_exponent_le hab he
    rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg (abs_nonneg β),Real.rpow_natCast,sq_abs] at hp
    have h1 := hf.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    have hβsq : 1 ≤ β^2 := by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hab 2
    calc _ ≤ ((2:ℝ)^s*(β^2)⁻¹)*(1+β^2) := mul_le_mul_of_nonneg_right h1 hden.le
      _ ≤ (2:ℝ)^s*2 := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← div_eq_inv_mul,div_le_iff₀ (sq_pos_of_ne_zero hb)]; linarith
      _ = _ := (pow_succ ..).symm

theorem realKernel_integrable {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) : Integrable (realKernel k s) := by
  apply (integrable_inv_one_add_sq.const_mul ((2:ℝ)^(s+1))).mono'
    (continuous_realKernel k s).aestronglyMeasurable
  exact ae_of_all _ (realKernel_majorant hk hs)

noncomputable def singularIntegral (k s : ℕ) : ℂ := ∫ β : ℝ, realKernel k s β

noncomputable def truncatedIntegral (k s : ℕ) (R : ℝ) : ℂ := ∫ β in -R..R, realKernel k s β

theorem truncated_tendsto {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) :
    Tendsto (truncatedIntegral k s) atTop (nhds (singularIntegral k s)) := by
  exact MeasureTheory.intervalIntegral_tendsto_integral (realKernel_integrable hk hs)
    tendsto_neg_atTop_atBot tendsto_id

end BLWaring

end UnitSingularIntegral

-- BLWaring.PowerDensity
section UnitPowerDensity
/-! # Fourier transform of the distribution of a positive real kth power

The s-fold convolution of x ↦ (1/k)x^(1/k−1) on (0,1] has Fourier
transform v(−β)^s. On (0,1) its density is an explicit beta integral.
-/

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform Convolution
namespace BLWaring
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable def powerDensity (a : ℝ) : ℝ → ℂ := (Ioc 0 1).indicator fun x => (a*x^(a-1):ℝ)

theorem powerDensity_integrable {a : ℝ} (ha : 0 < a) : Integrable (powerDensity a) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < a-1)
  exact (hi.1.const_mul a).ofReal

theorem fourier_character (f : ℝ → ℂ) (v : ℝ) :
    𝓕 f v = ∫ x : ℝ, character (-(x*v)) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae <| ae_of_all _ fun x => ?_
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring

theorem powerDensity_fourier {k : ℕ} (hk : 0 < k) (v : ℝ) :
    𝓕 (powerDensity (1/k)) v = oscillatoryIntegral k (-v) 1 := by
  let a : ℝ := 1/k
  have ha : 0 < a := by dsimp [a]; positivity
  have hder (x : ℝ) (hx : x ∈ Ioo (min 0 1) (max 0 1)) :
      HasDerivAt (fun t : ℝ => t^a) (a*x^(a-1)) x := by
    have h0 : 0 < x := by simpa using hx.1
    exact Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have hc := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := oscillation k (-v)) (Real.continuous_rpow_const ha.le).continuousOn hder (fun x hx =>
      mul_nonneg ha.le (Real.rpow_nonneg (by simpa using hx.1.le) _))
  rw [fourier_character]
  unfold powerDensity
  rw [show (fun x : ℝ => character (-(x*v)) * (Ioc 0 1).indicator (fun t => ((a*t^(a-1):ℝ):ℂ)) x)
      = (Ioc 0 1).indicator (fun x : ℝ => character (-(x*v)) * (a*x^(a-1):ℝ)) from by
        funext x; by_cases h : x ∈ Ioc (0:ℝ) 1 <;> simp [h]]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [Real.zero_rpow ha.ne',Real.one_rpow] at hc
  change _ = ∫ x in (0:ℝ)..1, oscillation k (-v) x
  rw [← hc]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : 0 ≤ x := by simpa using hx.1
  have hpow : (x^a)^k = x := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx',show a*(k:ℝ) = 1 by dsimp [a]; field_simp,Real.rpow_one]
  simp [Function.comp_def,oscillation,hpow,Complex.real_smul,mul_comm]

noncomputable def convolutionDensity (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => powerDensity a
  | s+1 => powerDensity a ⋆[ContinuousLinearMap.mul ℂ ℂ] convolutionDensity a s

theorem convolutionDensity_integrable {a : ℝ} (ha : 0 < a) (s : ℕ) : Integrable (convolutionDensity a s) := by
  induction s with
  | zero => exact powerDensity_integrable ha
  | succ s ih => exact (powerDensity_integrable ha).integrable_convolution _ ih

theorem convolutionDensity_fourier {k : ℕ} (hk : 0 < k) (s : ℕ) (v : ℝ) :
    𝓕 (convolutionDensity (1/k) s) v = (oscillatoryIntegral k (-v) 1)^(s+1) := by
  induction s with
  | zero => simpa [convolutionDensity] using powerDensity_fourier hk v
  | succ s ih =>
    rw [convolutionDensity,Real.fourier_mul_convolution_eq (powerDensity_integrable (by positivity))
      (convolutionDensity_integrable (by positivity) _),powerDensity_fourier hk,ih]
    ring
end BLWaring

end UnitPowerDensity

-- BLWaring.PowerDensityBeta
section UnitPowerDensityBeta
/-! # Euler's beta integral and the local density on the positive simplex -/

open Set Filter MeasureTheory Complex
open scoped Topology FourierTransform Convolution
namespace BLWaring
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem beta_scaled {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ x in Ioo 0 t, ((x^(a-1)*(t-x)^(b-1):ℝ):ℂ)) =
      ((t^(a+b-1)*Real.Gamma a*Real.Gamma b/Real.Gamma (a+b):ℝ):ℂ) := by
  let f := fun x : ℝ => ((x^(a-1)*(t-x)^(b-1):ℝ):ℂ)
  let B := fun x : ℝ => (x:ℂ)^((a:ℂ)-1)*(1-(x:ℂ))^((b:ℂ)-1)
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      f (t*x) = (t^(a+b-2):ℝ) * B x := by
    dsimp only [f,B]
    have hsub : t-t*x = t*(1-x) := by ring
    rw [hsub,Real.mul_rpow ht.le hx.1,Real.mul_rpow ht.le (sub_nonneg.mpr hx.2),
      show a+b-2 = (a-1)+(b-1) by ring,Real.rpow_add ht]
    push_cast
    rw [Complex.ofReal_cpow hx.1,Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
    push_cast
    ring
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t
  change t • (∫ x in (0:ℝ)..1, f (t*x)) = _ at hs
  rw [mul_zero,mul_one] at hs
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht.le]
  change (∫ x in (0:ℝ)..t, f x) = _
  rw [← hs,intervalIntegral.integral_congr (fun x hx => he x (by simpa using hx)),
    intervalIntegral.integral_const_mul,Complex.real_smul]
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral (by simpa : 0 < (a:ℂ).re) (by simpa : 0 < (b:ℂ).re)
  change _ = _ * (∫ x in (0:ℝ)..1, B x) at hβ
  have hG : Complex.Gamma ((a:ℂ)+(b:ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add,Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have heβ := (eq_div_iff hG).mpr (by linear_combination -hβ :
    (∫ x in (0:ℝ)..1, B x)*Complex.Gamma ((a:ℂ)+(b:ℂ)) = Complex.Gamma (a:ℂ)*Complex.Gamma (b:ℂ))
  rw [heβ,← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal]
  rw [show a+b-1 = 1+(a+b-2) by ring,Real.rpow_add ht,Real.rpow_one]
  push_cast; ring

noncomputable def densityCoefficient (a : ℝ) (s : ℕ) : ℝ :=
  Real.Gamma (1+a)^(s+1) / Real.Gamma ((s+1:ℕ)*a)

theorem convolutionDensity_nonpos {a t : ℝ} (ht : t ≤ 0) (s : ℕ) : convolutionDensity a s t = 0 := by
  induction s generalizing t with
  | zero => simp [convolutionDensity,powerDensity,Set.indicator_of_notMem,not_lt.mpr ht]
  | succ s ih =>
    rw [convolutionDensity,convolution_def]
    apply integral_eq_zero_of_ae
    apply ae_of_all; intro x
    by_cases hx : 0 < x
    · simp [ih (t := t-x) (by linarith)]
    · simp [powerDensity,Set.indicator_of_notMem, hx]

theorem convolutionDensity_on_unit {a : ℝ} (ha : 0 < a) (s : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    convolutionDensity a s t = ((densityCoefficient a s*t^((s+1:ℕ)*a-1):ℝ):ℂ) := by
  induction s generalizing t with
  | zero =>
    have he : densityCoefficient a 0 = a := by
      simp [densityCoefficient,add_comm (1:ℝ) a,Real.Gamma_add_one ha.ne',(Real.Gamma_pos_of_pos ha).ne']
    simp [convolutionDensity,powerDensity,Set.indicator_of_mem (show t ∈ Ioc 0 1 from ⟨ht.1,ht.2.le⟩),he]
  | succ s ih =>
    let b : ℝ := (s+1:ℕ)*a
    have hb : 0 < b := by dsimp [b]; positivity
    let d := densityCoefficient a s
    let f := fun x : ℝ => ((x^(a-1)*(t-x)^(b-1):ℝ):ℂ)
    have he (x : ℝ) : powerDensity a x * convolutionDensity a s (t-x) =
        (Ioo 0 t).indicator (fun x => ((a*d:ℝ):ℂ)*f x) x := by
      by_cases hx : x ∈ Ioo 0 t
      · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,(hx.2.trans ht.2).le⟩
        have ht' : t-x ∈ Ioo 0 1 := ⟨sub_pos.mpr hx.2,by linarith [hx.1,ht.2]⟩
        rw [Set.indicator_of_mem hx,ih ht']
        simp only [powerDensity,Set.indicator_of_mem hx',f,b,d,Complex.ofReal_mul]
        ring
      · rw [Set.indicator_of_notMem hx]
        by_cases h : 0 < x
        · have h' : t-x ≤ 0 := by by_contra! hb; exact hx ⟨h,by linarith⟩
          rw [convolutionDensity_nonpos h',mul_zero]
        · simp [powerDensity,h]
    rw [convolutionDensity,convolution_def]
    simp_rw [ContinuousLinearMap.mul_apply',he]
    rw [integral_indicator measurableSet_Ioo,integral_const_mul]
    change _ * (∫ x in Ioo 0 t, ((x^(a-1)*(t-x)^(b-1):ℝ):ℂ)) = _
    rw [beta_scaled ha hb ht.1]
    have hba : ((s+1+1:ℕ):ℝ)*a = a+b := by dsimp [b]; push_cast; ring
    rw [hba]
    dsimp [d,densityCoefficient]
    rw [hba,show 1+a = a+1 by ring,Real.Gamma_add_one ha.ne',pow_succ]
    norm_cast
    change _ * (_ * _ * Real.Gamma b / _) = _ / _ * _
    field_simp [(Real.Gamma_pos_of_pos hb).ne',(Real.Gamma_pos_of_pos (add_pos ha hb)).ne']
    dsimp [b]
    push_cast
    ring_nf

end BLWaring

end UnitPowerDensityBeta

-- BLWaring.CompleteFourier
section UnitCompleteFourier
/-!
# Finite Fourier identities and the complete sum at a prime

Orthogonality gives the second moment over all numerators. Invariance
under a nonzero change of variable and the degree bound for the fibres of
the k-th power map give square-root cancellation at every prime.
-/

open Finset AddChar ComplexConjugate
namespace BLWaring.Complete

variable {q : ℕ} [NeZero q]

noncomputable def residueSum (k : ℕ) (a : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (a*x^k)

theorem sum_nat_residues {A : Type*} [AddCommMonoid A] (g : ZMod q → A) :
    (∑ j ∈ range q, g (j:ZMod q)) = ∑ x, g x := by
  classical
  refine sum_bij' (fun j _ => (j:ZMod q)) (fun x _ => x.val) (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _; exact mem_range.mpr x.val_lt
  · intro j hj; simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt (mem_range.mp hj)
  · intro x _; simp

theorem standard_nat (b : ℕ) : ZMod.stdAddChar (b:ZMod q) = character ((b:ℝ)/q) := by
  rw [← Int.cast_natCast (R := ZMod q) b,ZMod.stdAddChar_coe]
  unfold character
  congr 1
  push_cast
  ring

theorem completeSum_eq_residueSum (k q a : ℕ) [NeZero q] : completeSum k q a = residueSum k (a:ZMod q) := by
  unfold completeSum
  have he (j : ℕ) : rationalPhase k q a j =
      ZMod.stdAddChar ((a:ZMod q)*((j:ZMod q)+1)^k) := by
    rw [show (a:ZMod q)*((j:ZMod q)+1)^k = ((a*(j+1)^k:ℕ):ZMod q) by push_cast; rfl,standard_nat]
    unfold rationalPhase
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [sum_nat_residues (fun b : ZMod q => ZMod.stdAddChar ((a:ZMod q)*(b+1)^k))]
  exact Equiv.sum_comp (Equiv.addRight (1:ZMod q)) (fun x : ZMod q => ZMod.stdAddChar ((a:ZMod q)*x^k))

@[simp] theorem norm_standard (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem standard_conj (x : ZMod q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [map_neg_eq_inv,Complex.inv_eq_conj (norm_standard _)]

theorem orthogonality (b : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (a*b)) = if b = 0 then (q:ℂ) else 0 := by
  split_ifs with hb
  · simp [hb,ZMod.card]
  · simpa only [AddChar.mulShift_apply,mul_comm _ b] using (sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hb))

/-- The sum of squares for any function on the residue ring. -/
theorem residue_energy (f : ZMod q → ZMod q) :
    (∑ a : ZMod q, ‖∑ x : ZMod q, ZMod.stdAddChar (a*f x)‖^2) =
      q*∑ x : ZMod q, (#{y : ZMod q | f y = f x}:ℝ) := by
  classical
  have hh (a : ZMod q) : ((‖∑ x : ZMod q, ZMod.stdAddChar (a*f x)‖^2:ℝ):ℂ) =
      ∑ x : ZMod q, ∑ y : ZMod q, ZMod.stdAddChar (a*(f y-f x)) := by
    rw [Complex.ofReal_pow,← Complex.conj_mul',map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [standard_conj,← map_add_eq_mul]
    congr 1
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow,hh]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [orthogonality,sub_eq_zero]
  rw [Finset.sum_ite]; simp [mul_comm]

theorem power_fibre_card {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (b : ZMod p) :
    #{x : ZMod p | x^k = b} ≤ k := by
  classical
  let F := (Polynomial.X : Polynomial (ZMod p))^k-Polynomial.C b
  have hF : F ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk b
  apply le_trans (b := F.natDegree) _ (Polynomial.natDegree_X_pow_sub_C (n := k) (r := b)).le
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  apply (Polynomial.mem_roots hF).mpr
  simp [F,(mem_filter.mp hx).2]

theorem prime_energy {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (∑ a : ZMod p, ‖residueSum k a‖^2) ≤ (p:ℝ)^2*k := by
  unfold residueSum
  rw [residue_energy]
  calc _ ≤ (p:ℝ)*∑ _x : ZMod p, (k:ℝ) := by
          gcongr with x; exact_mod_cast power_fibre_card hk (x^k)
    _ = _ := by simp [ZMod.card]; ring

theorem prime_scale {p : ℕ} [Fact p.Prime] (k : ℕ) (a u : ZMod p) (hu : u ≠ 0) :
    residueSum k (a*u^k) = residueSum k a := by
  unfold residueSum
  simpa only [Equiv.mulRight₀_apply,mul_pow,mul_assoc,mul_comm,mul_left_comm] using
    Equiv.sum_comp (Equiv.mulRight₀ u hu) (fun x : ZMod p => ZMod.stdAddChar (a*x^k))

theorem prime_sum_sq {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) {a : ZMod p} (ha : a ≠ 0) :
    ‖residueSum k a‖^2 ≤ 2*(k:ℝ)^2*p := by
  classical
  let U := (univ : Finset (ZMod p)).erase 0
  let f := fun u : ZMod p => a*u^k
  let g := fun b : ZMod p => ‖residueSum k b‖^2
  have hcard (b : ZMod p) : #(U.filter (fun u => f u = b)) ≤ k := by
    apply (card_le_card (t := {u : ZMod p | u^k = b/a}) ?_).trans (power_fibre_card hk _)
    intro u hu
    apply mem_filter.mpr
    exact ⟨mem_univ _,(eq_div_iff ha).mpr ((mul_comm ..).trans (mem_filter.mp hu).2)⟩
  have hcalc : (∑ u ∈ U, g (f u)) ≤ (k:ℝ)*∑ b : ZMod p, g b := by
    rw [← sum_fiberwise U f,Finset.mul_sum]
    apply sum_le_sum
    intro b _
    rw [show (∑ u ∈ U with f u = b, g (f u)) = ∑ u ∈ U with f u = b, g b by
      exact sum_congr rfl fun _ h => congrArg g (mem_filter.mp h).2]
    simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard b : (#(U.filter (fun u => f u = b)):ℝ) ≤ k) (sq_nonneg _)
  have he (u : ZMod p) (hu : u ∈ U) : g (f u) = g a := by
    dsimp [f,g]; rw [prime_scale _ _ _ (mem_erase.mp hu).1]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hcalc
  have hpp : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hc : (#U:ℝ) = (p:ℝ)-1 := by
    have hh : #U = p-1 := by simp [U,ZMod.card]
    rw [hh,Nat.cast_sub hp.out.one_le]; norm_num
  rw [hc] at hcalc
  have hbound := hcalc.trans (mul_le_mul_of_nonneg_left (prime_energy hk) (Nat.cast_nonneg k))
  have hgf : 0 ≤ g a := sq_nonneg _
  have hh : (p:ℝ)*g a ≤ 2*((p:ℝ)-1)*g a := mul_le_mul_of_nonneg_right (by linarith) hgf
  apply (le_of_mul_le_mul_left (a := (p:ℝ)) (by nlinarith [hbound]) (by linarith : (0:ℝ)<p))

end BLWaring.Complete

end UnitCompleteFourier

-- BLWaring.PrimePowerUnits
section UnitPrimePowerUnits
/-!
# Complete sums over the units modulo a prime power

The p-adic principal-unit power theorem supplies a change of variables in
the unit sum. Averaging the changes over the last base-p digit annihilates
the sum by finite Fourier orthogonality.
-/

open Finset AddChar
namespace BLWaring.Complete

noncomputable def unitSum {q : ℕ} [NeZero q] (k : ℕ) (a : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a*(x:ZMod q)^k)

theorem unitSum_twist {q : ℕ} [NeZero q] (k : ℕ) (a : ZMod q) (u : (ZMod q)ˣ) :
    unitSum k a = ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a*(x:ZMod q)^k*(u:ZMod q)^k) := by
  symm
  unfold unitSum
  rw [← Equiv.sum_comp (Equiv.mulRight u) (fun x : (ZMod q)ˣ => ZMod.stdAddChar (a*(x:ZMod q)^k))]
  apply sum_congr rfl
  intro x _
  change _ = ZMod.stdAddChar (a*((x*u:(ZMod q)ˣ):ZMod q)^k)
  simp only [Units.val_mul,mul_pow,mul_assoc]

/-- The quotient character at the last digit, for arbitrary positive moduli. -/
theorem standard_scaled {q p M : ℕ} [NeZero q] [NeZero p] (hM : 0 < M) (hq : q = M*p)
    (z : ZMod q) :
    ZMod.stdAddChar ((M:ZMod q)*z) =
      ZMod.stdAddChar (ZMod.castHom (hq ▸ dvd_mul_left p M) (ZMod p) z) := by
  have hz : (z.val:ZMod q) = z := by simp
  conv_lhs => rw [← hz,← Nat.cast_mul,standard_nat]
  conv_rhs => rw [← hz,map_natCast,standard_nat]
  congr 1
  rw [show (q:ℝ) = M*p by exact_mod_cast hq]; push_cast; field_simp

theorem last_digit_root {p : ℕ} [hp : Fact p.Prime] (v t r e : ℕ)
    (hr : ¬p ∣ r) (ht : 1 ≤ t) (htp : t+2 ≤ t*p) (he : v+t ≤ e) (j : ℕ) :
    ∃ u : (ZMod (p^(e+1)))ˣ, (u:ZMod (p^(e+1)))^(p^v*r) = 1+(p:ZMod (p^(e+1)))^e*j := by
  let z : ℤ_[p] := (p:ℤ_[p])^(e-(v+t))*j
  obtain ⟨x,hx,hpow⟩ := Local.principal_unit_power v t r hr ht htp z
  let φ := PadicInt.toZModPow (p := p) (e+1)
  refine ⟨(hx.map φ).unit,?_⟩
  rw [IsUnit.unit_spec,← map_pow,hpow]
  simp only [z,map_add,map_one,map_mul,map_pow,map_natCast]
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le he]

theorem unit_sum_vanishes {p : ℕ} [hp : Fact p.Prime] (v t r e : ℕ)
    (hr : ¬p ∣ r) (ht : 1 ≤ t) (htp : t+2 ≤ t*p) (he : v+t ≤ e)
    (a : ZMod (p^(e+1))) (ha : IsUnit a) : unitSum (p^v*r) a = 0 := by
  classical
  let Q := p^(e+1)
  let k := p^v*r
  let M := p^e
  have hQ : Q = M*p := pow_succ .. 
  have hpQ : p ∣ Q := hQ ▸ dvd_mul_left _ _
  let π : ZMod Q →+* ZMod p := ZMod.castHom hpQ (ZMod p)
  let b := fun x : (ZMod Q)ˣ => a*(x:ZMod Q)^k
  have hb (x : (ZMod Q)ˣ) : π (b x) ≠ 0 := ((ha.mul (x.isUnit.pow k)).map π).ne_zero
  have hrow (j : ZMod p) : unitSum k a = ∑ x : (ZMod Q)ˣ,
      ZMod.stdAddChar (b x)*ZMod.stdAddChar (j*π (b x)) := by
    obtain ⟨u,hu⟩ := last_digit_root v t r e hr ht htp he j.val
    rw [unitSum_twist k a u]
    apply sum_congr rfl
    intro x _
    change ZMod.stdAddChar (b x*(u:ZMod Q)^k) = _
    rw [hu,show b x*(1+(p:ZMod Q)^e*j.val) = b x+(M:ZMod Q)*((j.val:ZMod Q)*b x) by
        dsimp [M]; push_cast; ring,map_add_eq_mul,standard_scaled (pow_pos hp.out.pos e) hQ]
    change _*ZMod.stdAddChar (π ((j.val:ZMod Q)*b x)) = _
    simp
  have htotal : (p:ℂ)*unitSum k a = 0 := by
    calc _ = ∑ _j : ZMod p, unitSum k a := by simp [ZMod.card]
      _ = ∑ j : ZMod p, ∑ x : (ZMod Q)ˣ, ZMod.stdAddChar (b x)*ZMod.stdAddChar (j*π (b x)) :=
          sum_congr rfl (fun j _ => hrow j)
      _ = 0 := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,orthogonality,if_neg (hb _)]; simp
  exact (mul_eq_zero.mp htotal).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)

end BLWaring.Complete

end UnitPrimePowerUnits

-- BLWaring.PrimePowerRecurrence
section UnitPrimePowerRecurrence
/-!
# The prime-power recurrence for normalized complete sums

The nonunit residue classes are indexed by the multiples of p. If the
modulus exponent exceeds k, the sum drops by k powers of p; at smaller
exponents every nonunit contributes one.
-/

open Finset AddChar
namespace BLWaring.Complete

noncomputable def meanSum (k q a : ℕ) : ℂ := completeSum k q a/(q:ℂ)

theorem complete_nat (k q a : ℕ) [NeZero q] :
    completeSum k q a = ∑ j ∈ range q, character (((a*j^k:ℕ):ℝ)/q) := by
  rw [completeSum_eq_residueSum]
  unfold residueSum
  rw [← sum_nat_residues]
  apply sum_congr rfl
  intro j _
  rw [← standard_nat (q := q)]
  congr 1
  push_cast
  rfl

theorem sum_blocks {A : Type*} [AddCommMonoid A] (M B : ℕ) (f : ℕ → A) :
    (∑ j ∈ range (M*B), f j) = ∑ b ∈ range B, ∑ j ∈ range M, f (M*b+j) := by
  induction B with
  | zero => simp
  | succ B ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem sum_repeated_residues {A : Type*} [AddCommMonoid A] {M : ℕ} [NeZero M] (B : ℕ) (g : ZMod M → A) :
    (∑ x ∈ range (M*B), g (x:ZMod M)) = B • ∑ x : ZMod M, g x := by
  rw [sum_blocks]
  simp [Nat.cast_add,Nat.cast_mul,sum_nat_residues]

theorem unit_part {q : ℕ} [NeZero q] (k a : ℕ) :
    unitSum k (a:ZMod q) =
      ∑ j ∈ range q with IsUnit ((j:ℕ):ZMod q), character (((a*j^k:ℕ):ℝ)/q) := by
  classical
  let g := fun b : ZMod q => ZMod.stdAddChar ((a:ZMod q)*b^k)
  have hh : unitSum k (a:ZMod q) = ∑ x : ZMod q with IsUnit x, g x := by
    unfold unitSum
    refine sum_bij' (fun (x : (ZMod q)ˣ) _ => (x:ZMod q)) (fun x hx => (mem_filter.mp hx).2.unit) ?_ ?_ ?_ ?_ ?_
    · intro x _; simp [x.isUnit]
    · intro x _; exact mem_univ _
    · intro x _; ext; simp
    · intro x _; simp
    · intro _ _; rfl
  rw [hh,sum_filter,← sum_nat_residues,← sum_filter]
  apply sum_congr rfl
  intro j _
  dsimp [g]
  rw [← standard_nat (q := q)]
  congr 1
  push_cast
  rfl

theorem sum_multiples {A : Type*} [AddCommMonoid A] {p : ℕ} (hp : 0 < p) (M : ℕ) (f : ℕ → A) :
    (∑ x ∈ range (p*M) with p ∣ x, f x) = ∑ j ∈ range M, f (p*j) := by
  classical
  symm
  apply sum_bij' (fun j _ => p*j) (fun x _ => x/p)
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp),dvd_mul_right ..⟩
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using mem_range.mp hx))
  · intro j _; simp [Nat.mul_div_cancel_left _ hp]
  · intro x hx; exact Nat.mul_div_cancel' (mem_filter.mp hx).2
  · intro _ _; rfl

theorem nonunit_sum {p : ℕ} [hp : Fact p.Prime] (k a e : ℕ) :
    completeSum k (p^(e+1)) a = unitSum k (a:ZMod (p^(e+1)))+
      ∑ y ∈ range (p^e), character (((a*(p*y)^k:ℕ):ℝ)/(p^(e+1):ℕ)) := by
  classical
  rw [complete_nat,unit_part]
  let f := fun j : ℕ => character (((a*j^k:ℕ):ℝ)/(p^(e+1):ℕ))
  have hh := Finset.sum_filter_add_sum_filter_not (range (p^(e+1)))
    (fun j : ℕ => IsUnit (j:ZMod (p^(e+1)))) f
  change (∑ j ∈ range (p^(e+1)), f j) = _ + ∑ y ∈ range (p^e), f (p*y)
  rw [← hh]
  congr 1
  simp_rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (Nat.succ_pos _),not_not]
  rw [pow_succ' p e]
  exact sum_multiples hp.out.pos _ f

/-- Deep exponents drop by k, including the endpoint h=k. -/
theorem nonunit_deep {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 0 < k) (a e : ℕ) (hke : k ≤ e+1) :
    completeSum k (p^(e+1)) a = unitSum k (a:ZMod (p^(e+1)))+
      (p:ℂ)^(k-1)*completeSum k (p^(e+1-k)) a := by
  rw [nonunit_sum]; congr 1
  let d := e+1-k
  have hd : d+k = e+1 := by dsimp [d]; omega
  have he : d+(k-1) = e := by omega
  have hP : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hF (j : ℕ) : character (((a*(p*j)^k:ℕ):ℝ)/(p^(e+1):ℕ)) =
      ZMod.stdAddChar ((a:ZMod (p^d))*(j:ZMod (p^d))^k) := by
    rw [show (a:ZMod (p^d))*(j:ZMod (p^d))^k = ((a*j^k:ℕ):ZMod (p^d)) by push_cast; rfl,standard_nat]
    congr 1
    push_cast
    rw [← hd,pow_add,mul_pow]
    field_simp
  simp_rw [hF]
  rw [show p^e = p^d*p^(k-1) by rw [← pow_add,he],
    sum_repeated_residues (M := p^d) (p^(k-1)) (fun j : ZMod (p^d) => ZMod.stdAddChar ((a:ZMod (p^d))*j^k)),
    completeSum_eq_residueSum]
  simp only [nsmul_eq_mul,Nat.cast_pow]
  rfl

theorem nonunit_shallow {p : ℕ} [hp : Fact p.Prime] (k a e : ℕ) (he : e+1 ≤ k) :
    completeSum k (p^(e+1)) a = unitSum k (a:ZMod (p^(e+1)))+(p:ℂ)^e := by
  rw [nonunit_sum]
  have hF (j : ℕ) : character (((a*(p*j)^k:ℕ):ℝ)/(p^(e+1):ℕ)) = 1 := by
    have hd : p^(e+1) ∣ a*(p*j)^k := by
      rw [mul_pow]
      exact (pow_dvd_pow p he).trans ((dvd_mul_right ..).trans (dvd_mul_left ..))
    obtain ⟨z,hz⟩ := hd
    rw [hz,Nat.cast_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))]
    exact_mod_cast character_integer (z:ℤ)
  rw [Finset.sum_congr rfl (fun j _ => hF j)]; simp

end BLWaring.Complete

end UnitPrimePowerRecurrence

-- BLWaring.PrimePowerBound
section UnitPrimePowerBound
/-!
# Uniform complete-sum bound at all prime powers

The stationary unit sum vanishes at sufficiently deep levels. The finitely
many shallow bad levels are controlled uniformly in p by p^v dividing k.
The integer-power form avoids rounding in the exponent 1/k.
-/

open Finset
namespace BLWaring.Complete

@[simp] theorem mean_one (k a : ℕ) : meanSum k 1 a = 1 := by
  rw [meanSum,completeSum_eq_residueSum,residueSum]
  have he (x : ZMod 1) : ZMod.stdAddChar x = 1 := by rw [show x = 0 from Subsingleton.elim _ _,AddChar.map_zero_eq_one]
  simp [he]

theorem mean_le_one (k q a : ℕ) (hq : 0 < q) : ‖meanSum k q a‖ ≤ 1 :=
  norm_periodMean_le (A := rationalPhase k q a) (fun _ => (norm_character _).le) hq

theorem prime_mean {p k : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k) (a : ℕ) (hc : a.Coprime p) :
    ‖meanSum k p a‖^k*p ≤ 2*(k:ℝ)^2 := by
  have ha : (a:ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr hc).ne_zero
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 := mean_le_one k p a hp.out.pos
  have h2 : ‖meanSum k p a‖^2*p ≤ 2*(k:ℝ)^2 := by
    rw [meanSum,norm_div,Complex.norm_natCast,completeSum_eq_residueSum,div_pow]
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp' _)]
    nlinarith [mul_le_mul_of_nonneg_right (prime_sum_sq (by omega : 0 < k) ha) hp'.le]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) h1 hk) hp'.le).trans h2

private theorem small_level {p k e : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k) (he : 1 ≤ e)
    (h : e < k.factorization p+(if p = 2 then 2 else 1)) : p^(e+1) ≤ 4*(k+1)^3 := by
  let v := k.factorization p
  let t := if p=2 then 2 else 1
  have hkp : p^v ≤ k := Nat.ordProj_le p (by omega : k ≠ 0)
  have hp₀ := hp.out.pos
  have hpp : p ≤ 2*k := by
    by_cases h2 : p = 2
    · omega
    · have hv : 1 ≤ v := by dsimp [v]; simp [h2] at h; omega
      have hpk : p ≤ k := (by simpa using Nat.pow_le_pow_right hp₀ hv : p ≤ p^v).trans hkp
      omega
  have ht : t ≤ 2 := by dsimp [t]; split <;> omega
  calc p^(e+1) ≤ p^(v+t) := Nat.pow_le_pow_right hp₀ h
    _ = p^v*p^t := pow_add .. 
    _ ≤ k*(2*k)^2 := Nat.mul_le_mul hkp ((Nat.pow_le_pow_right hp₀ ht).trans (Nat.pow_le_pow_left hpp _))
    _ ≤ _ := by nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]

theorem prime_power_bound {p k : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k) (a : ℕ) (hc : a.Coprime p) (h : ℕ) :
    ‖meanSum k (p^h) a‖^k*(p:ℝ)^h ≤ 4*((k:ℝ)+1)^3 := by
  have hkp : 0 < k := by omega
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hC : 1 ≤ 4*((k:ℝ)+1)^3 := by
    have h1 := one_le_pow₀ (by linarith [Nat.cast_nonneg k (α := ℝ)] : 1 ≤ (k:ℝ)+1) (n := 3)
    linarith
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => simpa using hC
    | succ e =>
      by_cases he0 : e = 0
      · subst e
        simp only [zero_add,pow_one]
        exact (prime_mean hk a hc).trans (by nlinarith [Nat.cast_nonneg k (α := ℝ)])
      let v := k.factorization p
      let r := k/p^v
      let t := if p=2 then 2 else 1
      by_cases hlarge : v+t ≤ e
      · have ht : 1 ≤ t := by dsimp [t]; split <;> omega
        have htp : t+2 ≤ t*p := by dsimp [t]; split <;> have := hp.out.two_le <;> omega
        have hkr : p^v*r = k := Nat.ordProj_mul_ordCompl_eq_self k p
        have hunit : IsUnit (a:ZMod (p^(e+1))) := (ZMod.isUnit_iff_coprime ..).mpr (hc.pow_right _)
        have hz := unit_sum_vanishes v t r e (Nat.not_dvd_ordCompl hp.out hkp.ne') ht htp hlarge a hunit
        rw [hkr] at hz
        by_cases hke : k ≤ e+1
        · let d := e+1-k
          have hd : d+k = e+1 := by dsimp [d]; omega
          have hkd : k-1+1 = k := Nat.sub_add_cancel hkp
          have hden : ‖meanSum k (p^(e+1)) a‖ = ‖meanSum k (p^d) a‖/p := by
            rw [meanSum,nonunit_deep hkp _ _ hke,hz,zero_add,meanSum,norm_div,norm_div,norm_mul,norm_pow]
            simp only [Complex.norm_natCast,Nat.cast_pow,norm_pow]
            rw [show (p:ℝ)^(e+1) = p^d*(p^(k-1)*p) by rw [← pow_succ, hkd,← pow_add,hd]]
            field_simp
            rfl
          rw [hden,div_pow,show (p:ℝ)^(e+1) = p^d*p^k by rw [← pow_add,hd]]
          have hE : ‖meanSum k (p^d) a‖^k/(p:ℝ)^k*(p^d*p^k) = ‖meanSum k (p^d) a‖^k*p^d := by field_simp
          rw [hE]
          exact ih d (by dsimp [d]; omega)
        · have hden : ‖meanSum k (p^(e+1)) a‖ = (p:ℝ)⁻¹ := by
            rw [meanSum,nonunit_shallow _ _ _ (by omega),hz,zero_add,norm_div,norm_pow,Complex.norm_natCast,
              Complex.norm_natCast,Nat.cast_pow,pow_succ]; field_simp
          rw [hden,inv_pow,← div_eq_inv_mul]
          have hppow : (p:ℝ)^(e+1) ≤ (p:ℝ)^k := pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)
          apply ((div_le_one (pow_pos hp' _)).mpr hppow).trans
          exact hC
      · have hsm := small_level hk (by omega : 1 ≤ e) (lt_of_not_ge hlarge)
        have hle := mean_le_one k (p^(e+1)) a (pow_pos hp.out.pos _)
        apply (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hle) (pow_nonneg hp'.le (e+1))).trans
        rw [one_mul]; exact_mod_cast hsm

end BLWaring.Complete

end UnitPrimePowerBound

-- BLWaring.CompleteCRT
section UnitCompleteCRT
/-!
# Chinese remainder factorization of the complete sum

A Bézout relation supplies the two inverse numerators. Both are units.
The finite additive characters split with these factors, so that the sum
over all roots factors under the actual ring form of the Chinese
remainder theorem.
-/

open Finset AddChar
namespace BLWaring.Complete

variable {m n : ℕ} [NeZero m] [NeZero n]

def crtLeft (m n : ℕ) : ZMod m := (n.gcdA m:ℤ)
def crtRight (m n : ℕ) : ZMod n := (n.gcdB m:ℤ)

theorem crt_bezout (h : m.Coprime n) :
    (n:ℤ)*n.gcdA m+(m:ℤ)*n.gcdB m = 1 := by
  rw [← Nat.gcd_eq_gcd_ab,h.symm.gcd_eq_one]; norm_num

theorem crt_units (h : m.Coprime n) : IsUnit (crtLeft m n) ∧ IsUnit (crtRight m n) := by
  have H := crt_bezout h
  have hl := congrArg (fun z : ℤ => (z:ZMod m)) H
  have hr := congrArg (fun z : ℤ => (z:ZMod n)) H
  have hl' : (n:ZMod m)*crtLeft m n = 1 := by simpa [crtLeft] using hl
  have hr' : (m:ZMod n)*crtRight m n = 1 := by simpa [crtRight] using hr
  exact ⟨IsUnit.of_mul_eq_one_right _ hl',IsUnit.of_mul_eq_one_right _ hr'⟩

theorem standard_crt (h : m.Coprime n) (z : ZMod (m*n)) :
    let x := ZMod.chineseRemainder h z
    ZMod.stdAddChar z =
      ZMod.stdAddChar (crtLeft m n*x.1)*ZMod.stdAddChar (crtRight m n*x.2) := by
  let E := ZMod.chineseRemainder h
  have H := congrArg (fun z : ℤ => (z:ZMod (m*n))) (crt_bezout h)
  have he : (n:ZMod (m*n))*(n.gcdA m:ℤ)+(m:ZMod (m*n))*(n.gcdB m:ℤ) = 1 := by simpa using H
  dsimp only
  conv_lhs => rw [show z = (n:ZMod (m*n))*((n.gcdA m:ℤ)*z)+(m:ZMod (m*n))*((n.gcdB m:ℤ)*z)
      by linear_combination -z*he]
  rw [map_add_eq_mul,standard_scaled (NeZero.pos n) (Nat.mul_comm m n),
    standard_scaled (NeZero.pos m) (rfl : m*n=m*n)]
  have hz : (z.val:ZMod (m*n)) = z := by simp
  rw [← hz]
  simp only [map_mul,map_natCast,map_intCast,crtLeft,crtRight,Prod.fst_natCast,Prod.snd_natCast]

theorem residue_crt (h : m.Coprime n) (k : ℕ) (a : ZMod (m*n)) :
    let b := ZMod.chineseRemainder h a
    residueSum k a = residueSum k (crtLeft m n*b.1)*residueSum k (crtRight m n*b.2) := by
  let E := ZMod.chineseRemainder h
  let A := fun x : ZMod m => ZMod.stdAddChar ((crtLeft m n*(E a).1)*x^k)
  let B := fun x : ZMod n => ZMod.stdAddChar ((crtRight m n*(E a).2)*x^k)
  have he (x : ZMod (m*n)) : ZMod.stdAddChar (a*x^k) = A (E x).1*B (E x).2 := by
    rw [standard_crt h]
    simp [E,A,B,map_mul,map_pow,Prod.fst_mul,Prod.snd_mul,mul_assoc]
  change (∑ x : ZMod (m*n), ZMod.stdAddChar (a*x^k)) = (∑ x, A x)*∑ x, B x
  simp_rw [he]
  calc _ = ∑ z : ZMod m × ZMod n, A z.1*B z.2 := Equiv.sum_comp E.toEquiv (fun z => A z.1*B z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]

end BLWaring.Complete

end UnitCompleteCRT

-- BLWaring.DivisorBound
section UnitDivisorBound
/-!
# The divisor loss in Weyl differencing

For every m the m-th power of the divisor function is bounded by a constant
times n. The proof splits the Euler factors at 2^m. An ordered r-tuple
with product n is determined by r divisor choices, so the same arbitrary
small power loss applies to the multiplicities of nonzero differences.
-/

open Finset Filter

namespace BLWaring

private theorem exponential_dominates (m : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ e : ℕ, (e+1)^m ≤ C*2^e := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ)<2)
  have he := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  refine ⟨2+(M+1)^m,by omega,?_⟩
  intro e
  by_cases h : M ≤ e+1
  · have hx : (((e+1:ℕ):ℝ)^m) < (2:ℝ)^(e+1) := by
      have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(e+1))).mp (hM _ h)
      simpa using hh
    have hi : (e+1)^m < (2:ℕ)^(e+1) := by exact_mod_cast hx
    rw [pow_succ] at hi
    exact hi.le.trans (by rw [Nat.mul_comm (2^e)]; apply Nat.mul_le_mul_right; omega)
  · have hsmall := Nat.pow_le_pow_left (by omega : e+1 ≤ M+1) m
    have hpow := Nat.one_le_two_pow (n := e)
    exact hsmall.trans (by simpa using Nat.mul_le_mul (by omega : (M+1)^m ≤ 2+(M+1)^m) hpow)

/-- A bound strong enough to choose the divisor-exponent loss after all
other exponents in the argument have been fixed. -/
theorem divisor_power_bound (m : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → (#n.divisors)^m ≤ C*n := by
  classical
  obtain ⟨A,hA,hsmall⟩ := exponential_dominates m
  refine ⟨A^(2^m),by positivity,?_⟩
  intro n hn
  let E := n.factorization
  let s := n.primeFactors
  have hfactor (p : ℕ) (hp : p ∈ s) : (E p+1)^m ≤ (if p < 2^m then A else 1)*p^(E p) := by
    by_cases h : p < 2^m
    · rw [if_pos h]
      exact (hsmall _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rw [if_neg h,one_mul]
      calc (E p+1)^m ≤ (2^(E p))^m := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := E p)) m
        _ = (2^m)^(E p) := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hcard : #(s.filter (fun p => p < 2^m)) ≤ 2^m := by
    calc _ ≤ #(range (2^m)) := Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  have hprod : ∏ p ∈ s, p^(E p) = n := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Nat.card_divisors hn.ne',← Finset.prod_pow]
  calc _ ≤ ∏ p ∈ s, ((if p < 2^m then A else 1)*p^(E p)) := Finset.prod_le_prod hfactor
    _ = A^(#(s.filter (fun p => p < 2^m))) * n := by rw [Finset.prod_mul_distrib,hprod]; simp [Finset.prod_ite]
    _ ≤ _ := Nat.mul_le_mul_right n (Nat.pow_le_pow_right hA hcard)

theorem divisor_epsilon_bound (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ((#n.divisors : ℝ)^r) ≤ C*(n:ℝ)^ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 0 < (m:ℝ) := (div_pos one_pos hε).trans hm
  have hm0 : m ≠ 0 := by exact_mod_cast hm'.ne'
  obtain ⟨A,hA,ha⟩ := divisor_power_bound (r*m)
  refine ⟨(A:ℝ)^(1/(m:ℝ)),Real.rpow_pos_of_pos (by exact_mod_cast hA) _,?_⟩
  intro n hn
  have h : ((#n.divisors:ℝ)^r)^m ≤ (A:ℝ)*n := by
    rw [← pow_mul]
    exact_mod_cast ha n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := Real.rpow_le_rpow (by positivity) h (div_nonneg zero_le_one hm'.le)
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (#n.divisors:ℝ)^r),
    show (m:ℝ)*(1/m)=1 by field_simp,Real.rpow_one,Real.mul_rpow (by positivity) (by positivity)] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hn'
  exact (div_le_iff₀ hm').mpr (by have := (div_lt_iff₀ hε).mp hm; linarith)

noncomputable def productTuples (r n : ℕ) : Finset (Fin r → ℕ) :=
  {v ∈ Fintype.piFinset (fun _ => n.divisors) | ∏ j, v j = n}

theorem productTuples_card (r n : ℕ) : #(productTuples r n) ≤ (#n.divisors)^r := by
  apply (Finset.card_filter_le ..).trans
  simp [Fintype.card_piFinset]

theorem mem_productTuples {r n : ℕ} (hn : 0 < n) {v : Fin r → ℕ} :
    v ∈ productTuples r n ↔ ∏ j, v j = n := by
  classical
  refine ⟨fun hv => (Finset.mem_filter.mp hv).2,fun he => ?_⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_),he⟩
  apply Nat.mem_divisors.mpr
  exact ⟨he ▸ Finset.dvd_prod_of_mem (f := v) (Finset.mem_univ j),hn.ne'⟩

end BLWaring

end UnitDivisorBound

-- BLWaring.CompleteBound
section UnitCompleteBound
/-!
# Complete sums at arbitrary coprime numerators

The prime-power constant occurs once per distinct prime. The divisor
bound absorbs that multiplicity, giving the exponent −1/k+ε.
-/

open Finset
namespace BLWaring.Complete

theorem mean_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (k a : ℕ) :
    let b := crtLeft m n*(a:ZMod m)
    let c := crtRight m n*(a:ZMod n)
    meanSum k (m*n) a = meanSum k m b.val*meanSum k n c.val := by
  dsimp only
  unfold meanSum
  rw [completeSum_eq_residueSum,completeSum_eq_residueSum,completeSum_eq_residueSum,residue_crt h]
  simp only [map_natCast,Prod.fst_natCast,Prod.snd_natCast,ZMod.natCast_zmod_val,Nat.cast_mul]
  ring

theorem bound_by_prime_factors {k : ℕ} (hk : 2 ≤ k) (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    ‖meanSum k q a‖^k*q ≤ (4*((k:ℝ)+1)^3)^(#q.primeFactors) := by
  induction q using Nat.recOnPosPrimePosCoprime generalizing a with
  | zero => omega
  | one => simp
  | prime_pow p e hp he =>
    letI : Fact p.Prime := ⟨hp⟩
    have hac : a.Coprime p := (Nat.coprime_pow_right_iff he _ _).mp ha
    simpa [Nat.primeFactors_prime_pow he.ne' hp] using prime_power_bound hk a hac e
  | coprime m n hm hn hc ihm ihn =>
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    let b := crtLeft m n*(a:ZMod m)
    let c := crtRight m n*(a:ZMod n)
    obtain ⟨hl,hr⟩ := crt_units hc
    have hb : IsUnit b := hl.mul ((ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_mul_iff_right.mp ha).1)
    have hd : IsUnit c := hr.mul ((ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_mul_iff_right.mp ha).2)
    have hb' : b.val.Coprime m := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hb)
    have hc' : c.val.Coprime n := (ZMod.isUnit_iff_coprime ..).mp (by simpa using hd)
    rw [mean_crt hc,norm_mul,mul_pow,Nat.cast_mul,Nat.primeFactors_mul (NeZero.ne _) (NeZero.ne _),
      Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]
    change (‖meanSum k m b.val‖^k*‖meanSum k n c.val‖^k)*((m:ℝ)*n) ≤ _
    calc _ = (‖meanSum k m b.val‖^k*m)*(‖meanSum k n c.val‖^k*n) := by ring
      _ ≤ _ := mul_le_mul (ihm _ (by omega) hb') (ihn _ (by omega) hc') (by positivity) (by positivity)

private theorem distinct_prime_loss (A : ℕ) (q : ℕ) (hq : 0 < q) :
    A^(#q.primeFactors) ≤ (#q.divisors)^A := by
  have hx : 2^(#q.primeFactors) ≤ #q.divisors := by
    rw [Nat.card_divisors hq.ne',← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => by
      have h := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hq.ne' (Nat.mem_primeFactors.mp hp).2.1
      omega
  calc A^(#q.primeFactors) ≤ (2^A)^(#q.primeFactors) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = (2^(#q.primeFactors))^A := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hx _

/-- The classical complete-sum bound used after the major-arc replacement. -/
theorem mean_epsilon {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a : ℕ), 0 < q → a.Coprime q → ‖meanSum k q a‖ ≤ C*(q:ℝ)^(-1/(k:ℝ)+ε) := by
  let D := 4*(k+1)^3
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨A,hA,hdiv⟩ := divisor_epsilon_bound D (mul_pos hk' hε)
  let θ := 1/(k:ℝ)
  have hθ : 0 < θ := div_pos one_pos hk'
  refine ⟨A^θ,Real.rpow_pos_of_pos hA _,?_⟩
  intro q a hq ha
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hD : 4*((k:ℝ)+1)^3 = (D:ℝ) := by dsimp [D]; push_cast; rfl
  have h := bound_by_prime_factors hk q a hq ha
  rw [hD] at h
  have h' := h.trans ((by exact_mod_cast distinct_prime_loss D q hq :
    (D:ℝ)^(#q.primeFactors) ≤ (#q.divisors:ℝ)^D).trans (hdiv q hq))
  have hbase : ‖meanSum k q a‖^k ≤ A*(q:ℝ)^((k:ℝ)*ε-1) := by
    apply (le_div_iff₀ hq').mpr at h'
    rw [Real.rpow_sub hq',Real.rpow_one,← mul_div_assoc]
    exact h'
  have hr := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) k) hbase hθ.le
  have hθk : (k:ℝ)*θ = 1 := by dsimp [θ]; field_simp
  have he : ((k:ℝ)*ε-1)*θ = -1/(k:ℝ)+ε := by dsimp [θ]; field_simp; ring
  rwa [← Real.rpow_natCast_mul (norm_nonneg _),hθk,Real.rpow_one,
    Real.mul_rpow hA.le (by positivity),← Real.rpow_mul hq'.le,he] at hr

end BLWaring.Complete

end UnitCompleteBound

-- BLWaring.SingularSeries
section UnitSingularSeries
/-!
# Absolute convergence uniform in the target

The summable majorant is independent of the integer n. This uniformity is
essential when the major arcs are evaluated along the moving target height.
-/

open Finset Filter
namespace BLWaring

noncomputable def arithmeticTerm (k s q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ range q with a.Coprime q, (Complete.meanSum k q a)^s*character (-(n:ℝ)*a/q)

@[simp] theorem arithmeticTerm_zero (k s : ℕ) (n : ℤ) : arithmeticTerm k s 0 n = 0 := by simp [arithmeticTerm]

@[simp] theorem arithmeticTerm_one (k s : ℕ) (n : ℤ) : arithmeticTerm k s 1 n = 1 := by
  simp [arithmeticTerm]

theorem arithmetic_majorant {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) :
    ∃ C γ : ℝ, 0 < C ∧ γ < -1 ∧ ∀ q : ℕ, ∀ n : ℤ, ‖arithmeticTerm k s q n‖ ≤ C*(q:ℝ)^γ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hs' : 2*(k:ℝ) < s := by exact_mod_cast hs
  let ε := ((s:ℝ)-2*k)/(2*k*s)
  have hspos : (0:ℝ) < s := by linarith
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨A,hA,hb⟩ := Complete.mean_epsilon hk hε
  let γ := 1+(-1/(k:ℝ)+ε)*s
  have he : γ < -1 := by
    dsimp [γ,ε]
    field_simp
    nlinarith [mul_pos hspos (sub_pos.mpr hs')]
  refine ⟨A^s,γ,by positivity,he,?_⟩
  intro q n
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [arithmeticTerm_zero,norm_zero]; positivity
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  let B := A*(q:ℝ)^(-1/(k:ℝ)+ε)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx (a : ℕ) (ha : a ∈ (range q).filter (fun a => a.Coprime q)) :
      ‖Complete.meanSum k q a^s*character (-(n:ℝ)*a/q)‖ ≤ B^s := by
    rw [norm_mul,norm_pow,norm_character,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb q a hq (mem_filter.mp ha).2) _
  unfold arithmeticTerm
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hx).trans
  rw [sum_const,nsmul_eq_mul]
  have hcard : (#((range q).filter (fun a => a.Coprime q)):ℝ) ≤ q := by
    exact_mod_cast (card_filter_le ..).trans_eq (card_range q)
  apply (mul_le_mul_of_nonneg_right hcard (pow_nonneg hB _)).trans_eq
  dsimp only [B,γ]
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,Real.rpow_add hp,Real.rpow_one]; ring

/-- A single summable comparison sequence handles every target and denominator. -/
theorem arithmetic_uniform_summable {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) :
    ∃ B : ℕ → ℝ, Summable B ∧ (∀ q, 0 ≤ B q) ∧ ∀ q n, ‖arithmeticTerm k s q n‖ ≤ B q := by
  obtain ⟨C,γ,hC,hγ,h⟩ := arithmetic_majorant hk hs
  exact ⟨_,(Real.summable_nat_rpow.mpr hγ).mul_left C,fun q => mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg q) _),h⟩

theorem arithmetic_summable {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (n : ℤ) :
    Summable (fun q => arithmeticTerm k s q n) := by
  obtain ⟨B,hB,_,h⟩ := arithmetic_uniform_summable hk hs
  exact Summable.of_norm_bounded hB (fun q => h q n)

noncomputable def singularSeries (k s : ℕ) (n : ℤ) : ℂ := ∑' q : ℕ, arithmeticTerm k s q n

end BLWaring

end UnitSingularSeries

-- BLWaring.SeriesTruncation
section UnitSeriesTruncation
/-!
# Uniform error after truncating the singular series and integral

The target may change arbitrarily with the truncation height. The summable
majorant and the integrable real kernel handle the coupled cutoff Y/q.
-/

open Filter MeasureTheory Set
namespace BLWaring

noncomputable def truncatedFactor (k s q : ℕ) (Y : ℝ) : ℂ :=
  if 0 < q ∧ (q:ℝ) ≤ Y then truncatedIntegral k s (Y/q) else 0

noncomputable def separatedModel (k s : ℕ) (n : ℤ) (Y : ℝ) : ℂ :=
  ∑' q : ℕ, arithmeticTerm k s q n*truncatedFactor k s q Y

theorem factor_norm_le {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) (q : ℕ) (Y : ℝ) :
    ‖truncatedFactor k s q Y‖ ≤ ∫ β : ℝ, ‖realKernel k s β‖ := by
  unfold truncatedFactor
  split_ifs with h
  · have hq : (0:ℝ) < q := by exact_mod_cast h.1
    have hy : 0 ≤ Y/q := div_nonneg (hq.le.trans h.2) hq.le
    have hr : -(Y/q) ≤ Y/q := by linarith
    apply (intervalIntegral.norm_integral_le_integral_norm hr).trans
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_le_integral (realKernel_integrable hk hs).norm (ae_of_all _ fun _ => norm_nonneg _)
  · rw [norm_zero]; exact integral_nonneg fun _ => norm_nonneg _

theorem separatedModel_error {α : Type*} {l : Filter α} {k s : ℕ}
    (hk : 2 ≤ k) (hs : 2*k < s) (n : α → ℤ) (Y : α → ℝ) (hY : Tendsto Y l atTop) :
    Tendsto (fun x => separatedModel k s (n x) (Y x)-singularSeries k s (n x)*singularIntegral k s) l (nhds 0) := by
  obtain ⟨B,hB,hB0,hb⟩ := arithmetic_uniform_summable hk hs
  let C := ∫ β : ℝ, ‖realKernel k s β‖
  let J := singularIntegral k s
  let E := fun x q => arithmeticTerm k s q (n x)*(truncatedFactor k s q (Y x)-J)
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hJ : ‖J‖ ≤ C := norm_integral_le_integral_norm _
  have hbound (x : α) (q : ℕ) : ‖E x q‖ ≤ B q*(C+‖J‖) := by
    rw [show ‖E x q‖ = ‖arithmeticTerm k s q (n x)‖*‖truncatedFactor k s q (Y x)-J‖ from norm_mul ..]
    exact mul_le_mul (hb ..) ((norm_sub_le ..).trans (add_le_add_left (factor_norm_le (by omega) hs.le ..) _))
      (norm_nonneg _) (hB0 q)
  have hpoint (q : ℕ) : Tendsto (fun x => E x q) l (nhds 0) := by
    rcases q.eq_zero_or_pos with rfl | hq
    · simp only [E,arithmeticTerm_zero,zero_mul]
      exact tendsto_const_nhds
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hf : Tendsto (fun x => truncatedFactor k s q (Y x)) l (nhds J) := by
      apply Tendsto.congr' _ ((truncated_tendsto (by omega) hs.le).comp (hY.atTop_div_const hq'))
      filter_upwards [hY.eventually (eventually_ge_atTop (q:ℝ))] with x hx
      simp [truncatedFactor,hq,hx]
    have hconst : Tendsto (fun _ : α => J) l (nhds J) := tendsto_const_nhds
    have hz := ((hf.sub hconst).norm).const_mul (B q)
    apply squeeze_zero_norm (fun x => ?_) (by simpa using hz)
    exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (hb ..) (norm_nonneg _))
  have ht := tendsto_tsum_of_dominated_convergence (hB.mul_right (C+‖J‖)) hpoint
    (Eventually.of_forall hbound)
  simp only [tsum_zero] at ht
  apply Tendsto.congr _ ht
  intro x
  have hsm := arithmetic_summable hk hs (n x)
  have hf : Summable (fun q => arithmeticTerm k s q (n x)*truncatedFactor k s q (Y x)) :=
    Summable.of_norm_bounded (hB.mul_right C) (fun q => by
      rw [norm_mul]; exact mul_le_mul (hb ..) (factor_norm_le (by omega) hs.le ..) (norm_nonneg _) (hB0 q))
  change (∑' q, arithmeticTerm k s q (n x)*(truncatedFactor k s q (Y x)-J)) = _
  simp_rw [mul_sub]
  rw [hf.tsum_sub (hsm.mul_right J),tsum_mul_right]
  rfl

end BLWaring

end UnitSeriesTruncation

-- BLWaring.ArcChangeOfVariables
section UnitArcChangeOfVariables
/-! # Integration of the model on a single rational arc

The endpoints at zero and one are clipped to a half arc. The normalized
frequency is P^k(α−a/q) and its endpoints are 0 or ±Y/q. The factor
P^(s−k) and the target character use the same normalization as the series.
-/

open MeasureTheory Set Finset
namespace BLWaring

noncomputable def arcCoefficient (k s q a : ℕ) (n : ℤ) : ℂ :=
  Complete.meanSum k q a^s*character (-(n:ℝ)*a/q)

noncomputable def clippedLeft (q a : ℕ) (Y : ℝ) : ℝ := if a = 0 then 0 else -(Y/q)
noncomputable def clippedRight (q a : ℕ) (Y : ℝ) : ℝ := if a = q then 0 else Y/q

theorem clipped_endpoints {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    max 0 (((a:ℝ)-r)/q) = a/q + clippedLeft q a r ∧
      min 1 (((a:ℝ)+r)/q) = a/q + clippedRight q a r := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · by_cases h : a = 0
    · simp [h,clippedLeft,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hq'.le]
    · have ha' : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      rw [max_eq_right (div_nonneg (by linarith) hq'.le)]; simp [clippedLeft,h]; ring
  · by_cases h : a = q
    · subst a
      rw [min_eq_left ((le_div_iff₀ hq').mpr (by linarith))]
      simp [clippedRight,hq'.ne']
    · have hlt : a+1 ≤ q := by omega
      have hae : (a:ℝ)+1 ≤ q := by exact_mod_cast hlt
      rw [min_eq_right ((div_le_iff₀ hq').mpr (by linarith))]
      simp [clippedRight,h]; ring

theorem clipped_integral {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (f : ℝ → ℂ) :
    (∫ x in Ioc 0 1 ∩ arcInterval r q a, f x) =
      ∫ x in (a/q+clippedLeft q a r)..(a/q+clippedRight q a r), f x := by
  have he : Ioc (0:ℝ) 1 ∩ arcInterval r q a =ᵐ[volume] Icc 0 1 ∩ arcInterval r q a := by
    filter_upwards [Ioc_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume)] with x hx
    exact propext (and_congr_left' (Iff.of_eq hx))
  obtain ⟨hL,hR⟩ := clipped_endpoints hq ha hr hr1
  have hq' : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hle : (a:ℝ)/q+clippedLeft q a r ≤ a/q+clippedRight q a r := by
    unfold clippedLeft clippedRight
    split_ifs <;> linarith [div_nonneg hr hq']
  rw [setIntegral_congr_set he,arcInterval,Icc_inter_Icc,hL,hR,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle]

theorem arc_term_phase (k s q a : ℕ) (n : ℤ) {P : ℝ} (hP : 0 < P) (ht : P^k = (n:ℝ)) (α : ℝ) :
    arcTerm k P (q,a) α^s*phase (-n) α =
      (P:ℂ)^s*arcCoefficient k s q a n*realKernel k s ((α-a/q)*P^k) := by
  have hs : character (-(n:ℝ)*α) = character (-(n:ℝ)*a/q)*character (-((α-a/q)*P^k)) := by
    rw [← character_add,ht]; congr 1; ring
  rw [phase_eq_character,Int.cast_neg,hs]
  change (Complete.meanSum k q a*oscillatoryIntegral k (α-a/q) P)^s*_ = _
  rw [oscillatory_scale k _ hP,arcCoefficient,realKernel,mul_pow,mul_pow]; ring

theorem arc_integral_scaled (k s q a : ℕ) (hq : 0 < q) (ha : a ≤ q) (n : ℤ)
    {P r Y : ℝ} (hP : 0 < P) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : P^k = (n:ℝ)) (hY : r*P^k = Y) :
    (∫ α in Ioc 0 1 ∩ arcInterval r q a, arcTerm k P (q,a) α^s*phase (-n) α) =
      ((P^s/P^k:ℝ):ℂ)*arcCoefficient k s q a n*
        ∫ u in (clippedLeft q a Y)..(clippedRight q a Y), realKernel k s u := by
  have hp : 0 < P^k := pow_pos hP _
  rw [clipped_integral hq ha hr hr1]
  simp_rw [arc_term_phase k s q a n hP ht]
  rw [intervalIntegral.integral_const_mul]
  let B := (a:ℝ)/q
  let f := realKernel k s
  have hi := intervalIntegral.integral_comp_sub_right (fun x : ℝ => f (x*P^k))
    (a := B+clippedLeft q a r) (b := B+clippedRight q a r) B
  simp only [add_sub_cancel_left] at hi
  change (P:ℂ)^s*arcCoefficient k s q a n*
    (∫ x in (B+clippedLeft q a r)..(B+clippedRight q a r), f ((x-B)*P^k)) = _
  rw [hi,intervalIntegral.integral_comp_mul_right f hp.ne']
  have hl : clippedLeft q a r*P^k = clippedLeft q a Y := by
    rw [← hY]; unfold clippedLeft; split_ifs <;> ring
  have hh : clippedRight q a r*P^k = clippedRight q a Y := by
    rw [← hY]; unfold clippedRight; split_ifs <;> ring
  rw [hl,hh,Complex.real_smul]
  push_cast; ring

end BLWaring

end UnitArcChangeOfVariables

-- BLWaring.MajorModelEvaluation
section UnitMajorModelEvaluation
/-! # Exact finite evaluation of the major-arc model

Disjoint rational arcs give a finite sum of normalized real integrals.
For q=1 the endpoints 0 and 1 give the two halves of a single integral.
-/

open Finset Set MeasureTheory
namespace BLWaring

theorem sum_arcIndices {A : Type*} [AddCommMonoid A] (Y : ℝ) (f : ℕ → ℕ → A) :
    (∑ p ∈ arcIndices Y, f p.1 p.2) =
      ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ a ∈ range (q+1) with a.Coprime q, f q a := by
  classical
  rw [arcIndices,Finset.sum_filter,Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  dsimp only
  let g := fun a : ℕ => if a ≤ q ∧ a.Coprime q then f q a else 0
  have hcut : (∑ a ∈ range (q+1), g a) = ∑ a ∈ range (⌊Y⌋₊+1), g a := by
    apply sum_subset (Finset.range_mono (by have := (Finset.mem_Icc.mp hq).2; omega))
    intro a _ ha
    have hn : ¬a ≤ q := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using ha
    simp [g,hn]
  change (∑ a ∈ range (⌊Y⌋₊+1), g a) = _
  rw [← hcut,Finset.sum_filter]
  exact sum_congr rfl (fun a ha => by simp [g,Nat.le_of_lt_succ (mem_range.mp ha)])

theorem majorModel_pieces {k : ℕ} (s : ℕ) (n : ℤ) {P δ : ℝ} (hP : 0 ≤ P)
    (hsep : 2*P^δ*P^(δ-k) < 1) :
    (∫ α in majorArcs k δ P, majorModel k δ P α^s*phase (-n) α) =
      ∑ p ∈ arcIndices (P^δ), ∫ α in Ioc 0 1 ∩ arcInterval (P^(δ-k)) p.1 p.2,
        arcTerm k P p α^s*phase (-n) α := by
  classical
  let T := arcIndices (P^δ)
  let A := fun p : ℕ × ℕ => Ioc (0:ℝ) 1 ∩ arcInterval (P^(δ-k)) p.1 p.2
  let f := fun α => majorModel k δ P α^s*phase (-n) α
  let g := fun p α => arcTerm k P p α^s*phase (-n) α
  have hm (p) : MeasurableSet (A p) := measurableSet_Ioc.inter measurableSet_Icc
  have hg (p) : IntegrableOn (g p) (A p) := by
    apply IntegrableOn.mono_set _ inter_subset_left
    apply Continuous.integrableOn_Ioc
    unfold g arcTerm; fun_prop
  have he (p) (hp : p ∈ T) : EqOn f (g p) (A p) := fun α hα => by
    dsimp [f,g]; rw [majorModel_eq_term hP hsep hp hα.2]
  have hdis : Set.Pairwise (↑T) (fun p j => Disjoint (A p) (A j)) := by
    intro p hp j hj hne
    exact Set.disjoint_left.mpr (fun _ h h' => hne (arc_unique (Real.rpow_nonneg hP _) hsep hp hj h.2 h'.2))
  have hu : majorArcs k δ P = ⋃ p ∈ T, A p := by
    rw [majorArcs_finite hP]
    simp only [A,T,inter_iUnion]
  change (∫ α in majorArcs k δ P, f α) = ∑ p ∈ T, ∫ α in A p, g p α
  rw [hu,integral_biUnion_finset T (fun p _ => hm p) hdis (fun p hp => (hg p).congr_fun (he p hp).symm (hm p))]
  exact sum_congr rfl (fun p hp => setIntegral_congr_fun (hm p) (he p hp))

noncomputable def normalizedArc (k s q a : ℕ) (n : ℤ) (Y : ℝ) : ℂ :=
  arcCoefficient k s q a n*∫ u in (clippedLeft q a Y)..(clippedRight q a Y), realKernel k s u

private theorem arcCoefficient_one (k s a : ℕ) (n : ℤ) : arcCoefficient k s 1 a n = 1 := by
  rw [arcCoefficient]
  have ha : character (a:ℝ) = 1 := character_integer (a:ℤ)
  have hmean : Complete.meanSum k 1 a = 1 := by simp [Complete.meanSum,completeSum,rationalPhase,ha]
  simp only [hmean,one_pow,one_mul,Nat.cast_one,div_one]
  convert character_integer (-n*a) using 2
  push_cast; ring

theorem normalizedArc_row (k s q : ℕ) (hq : 0 < q) (n : ℤ) (Y : ℝ) :
    (∑ a ∈ range (q+1) with a.Coprime q, normalizedArc k s q a n Y) =
      arithmeticTerm k s q n*truncatedIntegral k s (Y/q) := by
  by_cases hq1 : q = 1
  · subst q
    simp [Finset.sum_filter,Finset.sum_range_succ,normalizedArc,clippedLeft,clippedRight,arcCoefficient_one,
      truncatedIntegral]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals
      ((continuous_realKernel k s).intervalIntegrable ..) ((continuous_realKernel k s).intervalIntegrable ..)]
  · rw [Finset.sum_filter,Finset.sum_range_succ,if_neg (by simpa using hq1),add_zero,
      arithmeticTerm,Finset.sum_mul]
    rw [← Finset.sum_filter]
    apply sum_congr rfl
    intro a ha
    have hal := mem_range.mp (mem_filter.mp ha).1
    have han : a ≠ 0 := by
      rintro rfl
      have hh := (mem_filter.mp ha).2
      exact hq1 (by simpa using hh)
    simp [normalizedArc,arcCoefficient,truncatedIntegral,clippedLeft,clippedRight,han,ne_of_lt hal]

theorem separatedModel_finite (k s : ℕ) (n : ℤ) {Y : ℝ} (hY : 0 ≤ Y) :
    separatedModel k s n Y =
      ∑ q ∈ Finset.Icc 1 ⌊Y⌋₊, arithmeticTerm k s q n*truncatedIntegral k s (Y/q) := by
  rw [separatedModel,tsum_eq_sum (s := Finset.Icc 1 ⌊Y⌋₊)]
  · apply sum_congr rfl
    intro q hq
    obtain ⟨hq,hqy⟩ := Finset.mem_Icc.mp hq
    rw [truncatedFactor,if_pos ⟨hq,(Nat.le_floor_iff hY).mp hqy⟩]
  · intro q hq
    have hn : ¬(0 < q ∧ (q:ℝ) ≤ Y) := by
      rintro ⟨h,h'⟩; exact hq (Finset.mem_Icc.mpr ⟨h,Nat.le_floor h'⟩)
    simp [truncatedFactor,hn]

theorem majorModel_exact {k s : ℕ} (n : ℤ) {δ P : ℝ} (hP : 0 < P) (ht : P^k = (n:ℝ))
    (hsep : 2*P^δ*P^(δ-k) < 1) (hr : P^(δ-k) ≤ 1) :
    (∫ α in majorArcs k δ P, majorModel k δ P α^s*phase (-n) α) =
      ((P^((s:ℝ)-k):ℝ):ℂ)*separatedModel k s n (P^δ) := by
  let Y := P^δ
  let r := P^(δ-k)
  have hy : 0 ≤ Y := Real.rpow_nonneg hP.le _
  have hrs : r*P^k = Y := by dsimp [r,Y]; rw [Real.rpow_sub hP,Real.rpow_natCast]; field_simp
  have hj (p : ℕ×ℕ) (hp : p ∈ arcIndices Y) :
      (∫ α in Ioc 0 1 ∩ arcInterval r p.1 p.2, arcTerm k P p α^s*phase (-n) α) =
        ((P^s/P^k:ℝ):ℂ)*normalizedArc k s p.1 p.2 n Y := by
    rcases p with ⟨q,a⟩
    obtain ⟨hq,ha,_,_⟩ := (mem_arcIndices hy).mp hp
    rw [arc_integral_scaled k s q a hq ha n hP (Real.rpow_nonneg hP.le _) hr ht hrs,normalizedArc,mul_assoc]
  rw [majorModel_pieces s n hP.le hsep,Finset.sum_congr rfl hj,← Finset.mul_sum,sum_arcIndices Y (fun q a => normalizedArc k s q a n Y),
    Real.rpow_sub hP,Real.rpow_natCast,Real.rpow_natCast]
  congr 1
  rw [separatedModel_finite k s n hy]
  exact sum_congr rfl (fun q hq => normalizedArc_row k s q (Finset.mem_Icc.mp hq).1 n Y)

end BLWaring

end UnitMajorModelEvaluation

-- BLWaring.LocalFourier
section UnitLocalFourier
/-!
# Local Fourier inversion and the finite singular series

The partial sum at p through level h equals the normalized number of
representations modulo p^h. This identity includes the trivial character.
-/

open Finset AddChar
namespace BLWaring.Complete

noncomputable def congruenceCount (k s q : ℕ) [NeZero q] (n : ℤ) : ℕ :=
  #{x : Fin s → ZMod q | ∑ i, x i^k = (n:ZMod q)}

noncomputable def allTerm (k s q : ℕ) (n : ℤ) : ℂ :=
  ∑ a ∈ range q, meanSum k q a^s*character (-(n:ℝ)*a/q)

theorem standard_int {q : ℕ} [NeZero q] (b : ℤ) :
    ZMod.stdAddChar (b:ZMod q) = character ((b:ℝ)/q) := by
  rw [ZMod.stdAddChar_coe]
  unfold character; congr 1; push_cast; ring

theorem standard_sum {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] (f : ι → ZMod q) :
    ZMod.stdAddChar (∑ i, f i) = ∏ i, ZMod.stdAddChar (f i) := by
  classical
  suffices ∀ S : Finset ι, ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) by exact this univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih => simp [hi,ih,map_add_eq_mul]

theorem finite_coefficient (k s q : ℕ) [NeZero q] (n : ℤ) :
    (∑ a : ZMod q, residueSum k a^s*ZMod.stdAddChar (-(a*(n:ZMod q)))) = q*(congruenceCount k s q n:ℂ) := by
  classical
  have hs (a : ZMod q) : residueSum k a^s =
      ∑ x : Fin s → ZMod q, ZMod.stdAddChar (a*∑ i, x i^k) := by
    simp [residueSum,Finset.sum_pow',Finset.mul_sum,standard_sum]
  have he (a : ZMod q) : residueSum k a^s*ZMod.stdAddChar (-(a*(n:ZMod q))) =
      ∑ x : Fin s → ZMod q, ZMod.stdAddChar (a*((∑ i, x i^k)-(n:ZMod q))) := by
    rw [hs,Finset.sum_mul]; apply sum_congr rfl
    intro x _; rw [← map_add_eq_mul]; congr 1; ring
  simp_rw [he]
  rw [sum_comm]
  simp_rw [orthogonality,sub_eq_zero]
  rw [Finset.sum_ite]
  simp [congruenceCount,mul_comm]

theorem allTerm_count (k s q : ℕ) [NeZero q] (n : ℤ) :
    allTerm k s q n = (q:ℂ)*congruenceCount k s q n/(q:ℂ)^s := by
  have he (a : ℕ) : meanSum k q a^s*character (-(n:ℝ)*a/q) =
      (residueSum k (a:ZMod q)^s*ZMod.stdAddChar (-((a:ZMod q)*(n:ZMod q))))/(q:ℂ)^s := by
    rw [meanSum,completeSum_eq_residueSum,div_pow,
      show -((a:ZMod q)*(n:ZMod q)) = ((-(a:ℤ)*n:ℤ):ZMod q) by push_cast; ring,standard_int]
    push_cast
    ring_nf
  unfold allTerm
  simp_rw [he]
  rw [sum_nat_residues (fun a : ZMod q => (residueSum k a^s*ZMod.stdAddChar (-(a*(n:ZMod q))))/(q:ℂ)^s),
    ← Finset.sum_div,finite_coefficient]

set_option maxHeartbeats 900000 in
theorem mean_cancel (k a p q : ℕ) [NeZero p] [NeZero q] : meanSum k (p*q) (p*a) = meanSum k q a := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he (j : ℕ) : character (((p*a*j^k:ℕ):ℝ)/(p*q:ℕ)) = ZMod.stdAddChar ((a:ZMod q)*(j:ZMod q)^k) := by
    rw [show (a:ZMod q)*(j:ZMod q)^k = ((a*j^k:ℕ):ZMod q) by push_cast; rfl,standard_nat]
    congr 1; push_cast; field_simp
  rw [meanSum,complete_nat,meanSum,completeSum_eq_residueSum]
  simp_rw [he]
  rw [Nat.mul_comm p q,sum_repeated_residues p (fun x : ZMod q => ZMod.stdAddChar ((a:ZMod q)*x^k))]
  simp only [nsmul_eq_mul,Nat.cast_mul,residueSum]
  have hpC : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hqC : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp [hpC,hqC]

@[simp] theorem allTerm_one (k s : ℕ) (n : ℤ) : allTerm k s 1 n = 1 := by simp [allTerm]

set_option maxHeartbeats 900000 in
theorem allTerm_succ {p : ℕ} [hp : Fact p.Prime] (k s e : ℕ) (n : ℤ) :
    allTerm k s (p^(e+1)) n = arithmeticTerm k s (p^(e+1)) n+allTerm k s (p^e) n := by
  classical
  let f := fun a : ℕ => meanSum k (p^(e+1)) a^s*character (-(n:ℝ)*a/(p^(e+1):ℕ))
  change (∑ a ∈ range (p^(e+1)), f a) = (∑ a ∈ range (p^(e+1)) with a.Coprime (p^(e+1)), f a) + _
  rw [← Finset.sum_filter_add_sum_filter_not (range (p^(e+1))) (fun a : ℕ => a.Coprime (p^(e+1))) f]
  apply congrArg (fun z : ℂ => (∑ a ∈ range (p^(e+1)) with a.Coprime (p^(e+1)), f a)+z)
  have hpred (a : ℕ) : (¬a.Coprime (p^(e+1))) ↔ p ∣ a := by
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos e),Nat.coprime_comm,hp.out.coprime_iff_not_dvd,not_not]
  simp_rw [hpred]
  rw [pow_succ' p e,sum_multiples hp.out.pos]
  apply sum_congr rfl
  intro j _
  dsimp [f,allTerm]
  rw [pow_succ' p e,mean_cancel]
  congr 2
  push_cast; field_simp [show (p:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero] <;> ring

theorem local_partial_count {p : ℕ} [Fact p.Prime] (k s h : ℕ) (n : ℤ) :
    (∑ e ∈ range (h+1), arithmeticTerm k s (p^e) n) =
      (p^(h):ℕ)*(congruenceCount k s (p^h) n:ℂ)/((p^h:ℕ):ℂ)^s := by
  rw [← allTerm_count]
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,allTerm_succ,add_comm]

end BLWaring.Complete

end UnitLocalFourier

-- BLWaring.LocalDensity
section UnitLocalDensity
/-!
# Positive local density from a primitive p-adic solution

All but one coordinate may vary independently in a fixed residue class.
The principal-unit power theorem adjusts the remaining unit coordinate
to recover the exact p-adic equation. Distinct free digits remain distinct
modulo p^h.
-/

open Finset
namespace BLWaring.Complete

private theorem adjustable_centre {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (hk : 0 < k)
    (u z : ℤ_[p]) (hu : IsUnit u) :
    ∃ x : ℤ_[p], x^k = u^k+(p:ℤ_[p])^(k.factorization p+2)*z := by
  let v := k.factorization p
  let r := k/p^v
  let U := hu.unit
  have hsplit : p^v*r = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have ht : 2+2 ≤ 2*p := by have := hp.out.two_le; omega
  obtain ⟨y,_,hy⟩ := Local.principal_unit_power v 2 r (Nat.not_dvd_ordCompl hp.out hk.ne') (by omega) ht
    (z*(↑(U⁻¹):ℤ_[p])^k)
  rw [hsplit] at hy
  refine ⟨u*y,?_⟩
  rw [mul_pow,hy]
  have hU : u^k*(↑(U⁻¹):ℤ_[p])^k = 1 := by rw [← mul_pow,← hu.unit_spec]; simp [U]
  dsimp only [v] at *
  calc u^k*(1+(p:ℤ_[p])^(k.factorization p+2)*(z*(↑(U⁻¹):ℤ_[p])^k)) =
        u^k+(p:ℤ_[p])^(k.factorization p+2)*z*(u^k*(↑(U⁻¹):ℤ_[p])^k) := by ring
    _ = _ := by rw [hU,mul_one]

private theorem perturb_dvd {R : Type*} [CommRing R] (k : ℕ) (u d t : R) :
    d ∣ u^k-(u+d*t)^k := by
  exact (show d ∣ u-(u+d*t) from ⟨-t,by ring⟩).trans (sub_dvd_pow_sub_pow ..)

theorem lift_free_digits {p : ℕ} [hp : Fact p.Prime] {k l : ℕ} (hk : 0 < k)
    (i : Fin (l+1)) (u : Fin (l+1) → ℤ_[p]) (hu : IsUnit (u i)) (v : Fin l → ℕ) :
    ∃ x : Fin (l+1) → ℤ_[p], (∑ j, x j^k) = ∑ j, u j^k ∧
      ∀ j, x (i.succAbove j) = u (i.succAbove j)+(p:ℤ_[p])^(k.factorization p+2)*(v j:ℤ_[p]) := by
  let d := (p:ℤ_[p])^(k.factorization p+2)
  let y := fun j : Fin l => u (i.succAbove j)+d*v j
  have hd : d ∣ ∑ j, (u (i.succAbove j)^k-y j^k) :=
    dvd_sum fun j _ => perturb_dvd k _ _ _
  obtain ⟨z,hz⟩ := hd
  obtain ⟨t,ht⟩ := adjustable_centre k hk (u i) z hu
  refine ⟨i.insertNth t y,?_,fun j => by simp [y,d]⟩
  rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove (fun j => u j^k) i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [ht,Finset.sum_sub_distrib] at *
  change u i^k+d*z+∑ j, y j^k = _
  linear_combination -hz

/-- The number of distinct solutions furnished by a single primitive centre. -/
theorem congruenceCount_lower {p : ℕ} [hp : Fact p.Prime] {k l H : ℕ} (hk : 0 < k)
    (hH : k.factorization p+2 ≤ H) (n : ℤ)
    (u : Fin (l+1) → ℤ_[p]) (hs : (∑ j, u j^k) = n) (hu : ∃ i, IsUnit (u i)) :
    (p^(H-(k.factorization p+2)))^l ≤ congruenceCount k (l+1) (p^H) n := by
  classical
  obtain ⟨i,hi⟩ := hu
  let b := k.factorization p+2
  let N := p^(H-b)
  let T := Fin l → Fin N
  let φ := PadicInt.toZModPow (p := p) H
  have he (v : T) := lift_free_digits hk i u hi (fun j => (v j).val)
  let f := fun v : T => fun j => φ (Classical.choose (he v) j)
  have hsol (v : T) : (∑ j, f v j ^ k) = (n:ZMod (p^H)) := by
    dsimp only [f]
    simp only [← map_pow,← map_sum,(Classical.choose_spec (he v)).1,hs,map_intCast]
  have hcoord (v : T) (j : Fin l) : f v (i.succAbove j) =
      φ (u (i.succAbove j))+((p^b*(v j).val:ℕ):ZMod (p^H)) := by
    dsimp only [f]
    rw [(Classical.choose_spec (he v)).2]
    simp [b]
  have hinj : Function.Injective f := by
    intro x y h
    funext j
    have hc := congrFun h (i.succAbove j)
    rw [hcoord,hcoord,add_right_inj] at hc
    have hx (v : T) : p^b*(v j).val < p^H := by
      rw [show p^H = p^b*N by dsimp [N]; rw [← pow_add,Nat.add_sub_of_le hH]]
      exact Nat.mul_lt_mul_of_pos_left (v j).isLt (pow_pos hp.out.pos _)
    have hval := congrArg ZMod.val hc
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hx x),Nat.mod_eq_of_lt (hx y)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) hval)
  have hh := Finset.card_le_card_of_injOn (s := (univ : Finset T))
    (t := {x : Fin (l+1) → ZMod (p^H) | ∑ j, x j^k = n}) f
    (fun v _ => mem_filter.mpr ⟨mem_univ _,hsol v⟩) hinj.injOn
  simpa [congruenceCount,T,N,b,Fintype.card_fun] using hh

end BLWaring.Complete

end UnitLocalDensity

-- BLWaring.EulerFactors
section UnitEulerFactors
/-!
# Positive local factors uniformly in the target

The limit of the finite local counts is the sum over prime powers in the
singular series. A primitive solution supplies a positive lower bound
depending on the prime and summand count, uniformly in the target.
-/

open Finset Filter
namespace BLWaring.Complete

noncomputable def localFactor (k s p : ℕ) (n : ℤ) : ℂ :=
  ∑' e : ℕ, arithmeticTerm k s (p^e) n

theorem localFactor_summable {k s p : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hp : p.Prime) (n : ℤ) :
    Summable (fun e : ℕ => arithmeticTerm k s (p^e) n) :=
  (arithmetic_summable hk hs n).comp_injective (Nat.pow_right_injective hp.one_lt)

theorem localFactor_positive {p k l : ℕ} [hp : Fact p.Prime] (hk : 2 ≤ k) (hs : 2*k < l+1)
    (hlocal : PrimitiveAt p k (l+1)) (n : ℤ) :
    ((p:ℝ)^((k.factorization p+2)*l))⁻¹ ≤ (localFactor k (l+1) p n).re ∧
      (localFactor k (l+1) p n).im = 0 := by
  let b := k.factorization p+2
  have hsum := localFactor_summable hk hs hp.out n
  let F := fun h : ℕ => ∑ e ∈ range (h+1), arithmeticTerm k (l+1) (p^e) n
  have ht : Tendsto F atTop (nhds (localFactor k (l+1) p n)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hF (h : ℕ) : F h = (((p:ℝ)^h*(congruenceCount k (l+1) (p^h) n:ℝ)/((p:ℝ)^h)^(l+1):ℝ):ℂ) := by
    rw [show F h = _ from local_partial_count k (l+1) h n]
    push_cast; rfl
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    filter_upwards [eventually_ge_atTop b] with h hh
    rw [Function.comp_apply,hF,Complex.ofReal_re]
    obtain ⟨u,hU,hi⟩ := hlocal (n:ℤ_[p])
    have hc := congruenceCount_lower (by omega : 0 < k) hh n u hU hi
    have hcount : ((p:ℝ)^(h-b))^l ≤ congruenceCount k (l+1) (p^h) n := by exact_mod_cast hc
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
    change ((p:ℝ)^(b*l))⁻¹ ≤ _
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
    have he : (p:ℝ)^h = p^b*p^(h-b) := by rw [← pow_add,Nat.add_sub_of_le hh]
    rw [pow_succ,mul_comm _ ((p:ℝ)^h),← mul_assoc,mul_comm ((p:ℝ)^(b*l))] 
    calc _ = ((p:ℝ)^(h-b))^l*((p:ℝ)^h*(p:ℝ)^(b*l)) := by rw [pow_mul,he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := mul_comm ..
  · have hi : ∀ h, (F h).im = 0 := by intro h; rw [hF,Complex.ofReal_im]
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
      (by change Tendsto (fun h => (F h).im) atTop (nhds 0); simp_rw [hi]; exact tendsto_const_nhds)

end BLWaring.Complete

end UnitEulerFactors

-- BLWaring.EulerMultiplicativity
section UnitEulerMultiplicativity
/-! # Euler product for the arithmetic terms
The inverse CRT numerators act by permutations on the residue rings. The standard
character of the target splits with the same two inverse numerators as the complete sum.
-/

open Finset
namespace BLWaring.Complete

noncomputable def primitiveWeight {q : ℕ} [NeZero q] (k s : ℕ) (n : ℤ) (a : ZMod q) : ℂ :=
  if IsUnit a then (residueSum k a/(q:ℂ))^s*ZMod.stdAddChar (-(a*(n:ZMod q))) else 0

theorem arithmetic_eq_residues (k s q : ℕ) [NeZero q] (n : ℤ) :
    arithmeticTerm k s q n = ∑ a : ZMod q, primitiveWeight k s n a := by
  classical
  rw [← sum_nat_residues,arithmeticTerm,Finset.sum_filter]
  apply sum_congr rfl
  intro a _
  unfold primitiveWeight
  simp only [ZMod.isUnit_iff_coprime]
  split_ifs
  · rw [meanSum,completeSum_eq_residueSum,
      show -((a:ZMod q)*(n:ZMod q)) = ((-(a:ℤ)*n:ℤ):ZMod q) by push_cast; ring,standard_int]
    push_cast
    congr 2 <;> ring
  · rfl

set_option maxHeartbeats 1000000 in
theorem primitiveWeight_crt {m d : ℕ} [NeZero m] [NeZero d]
    (h : m.Coprime d) (k s : ℕ) (n : ℤ) (a : ZMod (m*d)) :
    let t := ZMod.chineseRemainder h a
    primitiveWeight k s n a =
      primitiveWeight k s n (crtLeft m d*t.1)*primitiveWeight k s n (crtRight m d*t.2) := by
  classical
  let E := ZMod.chineseRemainder h
  obtain ⟨hl,hr⟩ := crt_units h
  let x := crtLeft m d*(E a).1
  let y := crtRight m d*(E a).2
  have hu : IsUnit a ↔ IsUnit x ∧ IsUnit y := by
    have eqv : IsUnit (E a) ↔ IsUnit a := ⟨fun H => by simpa using H.map E.symm,fun H => H.map E⟩
    rw [← eqv,Prod.isUnit_iff]
    simp [x,y,hl,hr]
  have he := standard_crt h (-(a*(n:ZMod (m*d))))
  change ZMod.stdAddChar (-(a*(n:ZMod (m*d)))) = _ at he
  have he' : ZMod.stdAddChar (-(a*(n:ZMod (m*d)))) =
      ZMod.stdAddChar (-(x*(n:ZMod m)))*ZMod.stdAddChar (-(y*(n:ZMod d))) := by
    simpa [E,x,y,map_mul,mul_assoc] using he
  change primitiveWeight k s n a = primitiveWeight k s n x*primitiveWeight k s n y
  by_cases hx : IsUnit x <;> by_cases hy : IsUnit y <;>
    simp [primitiveWeight,hu,hx,hy]
  rw [residue_crt h,he']
  change (residueSum k x*residueSum k y/((m:ℂ)*(d:ℂ)))^s*_ = _
  rw [mul_div_mul_comm,mul_pow]
  ring

theorem arithmetic_multiplicative {m d : ℕ} (h : m.Coprime d) (k s : ℕ) (n : ℤ) :
    arithmeticTerm k s (m*d) n = arithmeticTerm k s m n*arithmeticTerm k s d n := by
  classical
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero d := ⟨hd.ne'⟩
  let E := ZMod.chineseRemainder h
  obtain ⟨hl,hr⟩ := crt_units h
  let g := primitiveWeight (q := m) k s n
  let j := primitiveWeight (q := d) k s n
  rw [arithmetic_eq_residues,arithmetic_eq_residues,arithmetic_eq_residues]
  simp_rw [primitiveWeight_crt h]
  let L := hl.unit.mulLeft
  let R := hr.unit.mulLeft
  change (∑ a, g (L (E a).1)*j (R (E a).2)) = (∑ a, g a)*∑ b, j b
  calc _ = ∑ z : ZMod m × ZMod d, g (L z.1)*j (R z.2) := Equiv.sum_comp E.toEquiv _
       _ = _ := by
         rw [Fintype.sum_prod_type]
         simp_rw [← Finset.mul_sum,Equiv.sum_comp R j]
         rw [← Finset.sum_mul,Equiv.sum_comp L g]

theorem arithmetic_euler_product {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (n : ℤ) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, arithmeticTerm k s (p.val^e) n) (singularSeries k s n) := by
  apply EulerProduct.eulerProduct_hasProd (f := fun q => arithmeticTerm k s q n)
    (arithmeticTerm_one ..) (fun h => arithmetic_multiplicative h ..) _ (arithmeticTerm_zero ..)
  exact (arithmetic_summable hk hs n).norm

end BLWaring.Complete

end UnitEulerMultiplicativity

-- BLWaring.SeriesPositivity
section UnitSeriesPositivity
/-! # A target-independent positive lower bound for the singular series
Each positive prime power has a unique prime base. Thus the uniform majorant
for the arithmetic coefficients also bounds the sum of the defects of the
local factors, uniformly in the integer target.
-/

open Finset Filter
namespace BLWaring.Complete

theorem local_defects_summable {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) :
    ∃ D : Nat.Primes → ℝ, Summable D ∧ (∀ p, 0 ≤ D p) ∧
      ∀ p n, ‖localFactor k s p.val n-1‖ ≤ D p := by
  obtain ⟨B,hB,hB0,hb⟩ := arithmetic_uniform_summable hk hs
  let g := fun j : Nat.Primes × ℕ => j.1.val^(j.2+1)
  have hinj : Function.Injective g := by
    rintro ⟨p,e⟩ ⟨q,f⟩ h
    obtain ⟨hp,he⟩ := p.property.pow_inj q.property h
    exact Prod.ext (Subtype.ext hp) he
  have hG := hB.comp_injective hinj
  refine ⟨fun p => ∑' e, B (g (p,e)),hG.prod,fun p => tsum_nonneg (fun _ => hB0 _),?_⟩
  intro p n
  have hsum := localFactor_summable hk hs p.property n
  have he : localFactor k s p.val n-1 = ∑' e : ℕ, arithmeticTerm k s (p.val^(e+1)) n := by
    rw [localFactor,hsum.tsum_eq_zero_add]; simp
  rw [he]
  have hnon : Summable (fun e : ℕ => ‖arithmeticTerm k s (p.val^(e+1)) n‖) :=
    hsum.norm.comp_injective (fun _ _ h => Nat.succ.inj h)
  exact (norm_tsum_le_tsum_norm hnon).trans (hnon.tsum_le_tsum (fun e => hb _ n) (hG.prod_factor p))

/-- The elementary product inequality remains valid when some factors exceed one. -/
private theorem finite_product_lower {ι : Type*} (T : Finset ι) (f D : ι → ℝ)
    (hD : ∀ i, 0 ≤ D i) (hf : ∀ i, 0 ≤ f i) (hdef : ∀ i, 1-D i ≤ f i) :
    1-∑ i ∈ T, D i ≤ ∏ i ∈ T, f i := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi,prod_insert hi]
    by_cases h : 1 ≤ D i
    · have hp := Finset.prod_nonneg (fun j (_ : j ∈ T) => hf j)
      have hd := Finset.sum_nonneg (fun j (_ : j ∈ T) => hD j)
      linarith [mul_nonneg (hf i) hp]
    · have h1 : 0 ≤ 1-D i := by linarith
      have hp := Finset.prod_nonneg (fun j (_ : j ∈ T) => hf j)
      have hd := Finset.sum_nonneg (fun j (_ : j ∈ T) => hD j)
      calc
        1-(D i+∑ j ∈ T, D j) ≤ (1-D i)*(1-∑ j ∈ T, D j) := by nlinarith [mul_nonneg (hD i) hd]
        _ ≤ (1-D i)*∏ j ∈ T, f j := mul_le_mul_of_nonneg_left ih h1
        _ ≤ f i*∏ j ∈ T, f j := mul_le_mul_of_nonneg_right (hdef i) hp

theorem singularSeries_positive {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hloc : PrimitiveLocal k s) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, c ≤ (singularSeries k s n).re ∧ (singularSeries k s n).im = 0 := by
  classical
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨D,hD,hD0,hdef⟩ := local_defects_summable hk hs
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hD (1/2) (by norm_num)
  let L := fun p : Nat.Primes => ((p.val:ℝ)^((k.factorization p.val+2)*l))⁻¹
  have hpL (p : Nat.Primes) : 0 < L p := by
    have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    dsimp [L]; positivity
  refine ⟨(∏ p ∈ S, L p)/2,div_pos (Finset.prod_pos (fun p _ => hpL p)) (by norm_num),?_⟩
  intro n
  let F := fun p : Nat.Primes => localFactor k (l+1) p.val n
  have hloc (p : Nat.Primes) : L p ≤ (F p).re ∧ (F p).im = 0 := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact localFactor_positive hk hs (hloc p.val inferInstance) n
  have hre (p : Nat.Primes) : 0 ≤ (F p).re := (hpL p).le.trans (hloc p).1
  have he (p : Nat.Primes) : F p = ((F p).re:ℂ) := Complex.ext rfl (by simp [(hloc p).2])
  have hprod (T : Finset Nat.Primes) : (∏ p ∈ T, F p) = ((∏ p ∈ T, (F p).re:ℝ):ℂ) := by
    push_cast
    exact prod_congr rfl (fun p _ => he p)
  have hDF (p : Nat.Primes) : 1-D p ≤ (F p).re := by
    have h := (Complex.abs_re_le_norm (F p-1)).trans (hdef p n)
    rw [Complex.sub_re,Complex.one_re,abs_le] at h
    linarith [h.1]
  have ht : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, F p) atTop (nhds (singularSeries k (l+1) n)) :=
    arithmetic_euler_product hk hs n
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    filter_upwards [eventually_ge_atTop S] with T hT
    rw [Function.comp_apply,hprod,Complex.ofReal_re,← Finset.prod_sdiff hT]
    have htail := hS (T \ S) Finset.sdiff_disjoint
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _ => hD0 i))] at htail
    have htail' := finite_product_lower (T \ S) (fun p => (F p).re) D hD0 hre hDF
    have hsmall := Finset.prod_le_prod₀ (s := S) (fun i _ => (hpL i).le) (fun i _ => (hloc i).1)
    have hhalf : (1/2:ℝ) ≤ ∏ p ∈ T \ S, (F p).re := by linarith
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul hhalf hsmall
      (Finset.prod_nonneg fun i (_ : i ∈ S) => (hpL i).le) (Finset.prod_nonneg (fun i (_ : i ∈ T \ S) => hre i))
  · apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
    change Tendsto (fun T : Finset Nat.Primes => (∏ p ∈ T, F p).im) atTop (nhds 0)
    simp_rw [hprod,Complex.ofReal_im]
    exact tendsto_const_nhds

end BLWaring.Complete

end UnitSeriesPositivity

-- BLWaring.GaussianAverages
section UnitGaussianAverages
/-!
# Gaussian regularization of the real density

The full complex Fourier integral with a Gaussian cutoff is an ordinary real,
nonnegative iterated integral. The Fourier convention is the same as in the
finite Weyl sum. Dominated convergence removes the cutoff for s ≥ 2k.
-/

open Filter MeasureTheory Set
namespace BLWaring

noncomputable def gaussianCutoff (U β : ℝ) : ℝ := Real.exp (-(Real.pi/U^2)*β^2)

noncomputable def gaussianAverage (k : ℕ) (U : ℝ) : ℕ → ℝ → ℝ
  | 0,t => U*Real.exp (-Real.pi*(U*t)^2)
  | l+1,t => ∫ x in (0:ℝ)..1, gaussianAverage k U l (t-x^k)

@[continuity,fun_prop] theorem continuous_gaussianAverage (k l : ℕ) (U : ℝ) :
    Continuous (gaussianAverage k U l) := by
  induction l with
  | zero => change Continuous (fun t : ℝ => U*Real.exp (-Real.pi*(U*t)^2)); fun_prop
  | succ l ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun p : ℝ × ℝ => gaussianAverage k U l (p.1-p.2^k))
    exact ih.comp (continuous_fst.sub (continuous_snd.pow k))

theorem gaussianAverage_nonneg (k l : ℕ) {U : ℝ} (hU : 0 ≤ U) (t : ℝ) :
    0 ≤ gaussianAverage k U l t := by
  induction l generalizing t with
  | zero => exact mul_nonneg hU (Real.exp_pos _).le
  | succ l ih => exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun x => ih _)

theorem gaussian_base (t : ℝ) :
    (∫ β : ℝ, (Real.exp (-Real.pi*β^2):ℂ)*character (-t*β)) = (Real.exp (-Real.pi*t^2):ℂ) := by
  have hp : (0:ℝ) < ((Real.pi:ℝ):ℂ).re := Real.pi_pos
  have h := fourierIntegral_gaussian hp (((-2*Real.pi*t:ℝ):ℂ))
  rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),Complex.one_cpow,one_mul] at h
  have HE (β : ℝ) : (Real.exp (-Real.pi*β^2):ℂ)*character (-t*β) =
      Complex.exp (Complex.I*((-2*Real.pi*t:ℝ):ℂ)*β)*Complex.exp (-(Real.pi:ℂ)*(β:ℂ)^2) := by
    unfold character
    rw [Complex.ofReal_exp,mul_comm]
    congr 2 <;> push_cast <;> ring
  simp_rw [HE]
  rw [h,Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem gaussian_transform {U : ℝ} (hU : 0 < U) (t : ℝ) :
    (∫ β : ℝ, (gaussianCutoff U β:ℂ)*character (-t*β)) = (gaussianAverage 1 U 0 t:ℂ) := by
  let g := fun β : ℝ => (Real.exp (-Real.pi*β^2):ℂ)*character (-(U*t)*β)
  have he (β : ℝ) : (gaussianCutoff U β:ℂ)*character (-t*β) = g (U⁻¹*β) := by
    unfold gaussianCutoff g
    rw [show -(U*t)*(U⁻¹*β) = -t*β by field_simp]
    congr 3 <;> field_simp <;> ring
  simp_rw [he]
  rw [Measure.integral_comp_inv_mul_left,abs_of_pos hU]
  change U • (∫ β : ℝ, (Real.exp (-Real.pi*β^2):ℂ)*character (-(U*t)*β)) = _
  rw [gaussian_base]
  simp [gaussianAverage,Complex.real_smul]

noncomputable def dampedKernel (k s : ℕ) (U t β : ℝ) : ℂ :=
  (gaussianCutoff U β:ℂ)*(oscillatoryIntegral k β 1)^s*character (-t*β)

theorem norm_dampedKernel (k s : ℕ) (U t β : ℝ) :
    ‖dampedKernel k s U t β‖ ≤ gaussianCutoff U β := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_oscillatoryIntegral_le k β (by norm_num : (0:ℝ) ≤ 1)) s
  rw [one_pow] at h
  have hg : 0 < gaussianCutoff U β := Real.exp_pos _
  unfold dampedKernel
  simp only [norm_mul,norm_pow,norm_character,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hg]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

theorem gaussian_fourier_average (k s : ℕ) {U : ℝ} (hU : 0 < U) (t : ℝ) :
    (∫ β : ℝ, dampedKernel k s U t β) = (gaussianAverage k U s t:ℂ) := by
  induction s generalizing t with
  | zero => simpa [dampedKernel,gaussianAverage] using gaussian_transform hU t
  | succ s ih =>
    let f := fun (x β : ℝ) => dampedKernel k s U (t-x^k) β
    have hG : Integrable (gaussianCutoff U) := integrable_exp_neg_mul_sq (div_pos Real.pi_pos (sq_pos_of_pos hU))
    have hmeas : Continuous (Function.uncurry f) := by
      unfold Function.uncurry f dampedKernel gaussianCutoff
      fun_prop
    have hprod : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 1)).prod volume) :=
      (hG.comp_snd _).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ (fun z => norm_dampedKernel k s U (t-z.1^k) z.2))
    have hi (β : ℝ) : (∫ x in (0:ℝ)..1, f x β) = dampedKernel k (s+1) U t β := by
      have hx (x : ℝ) : f x β = dampedKernel k s U t β*oscillation k β x := by
        dsimp [f,dampedKernel,oscillation]
        rw [show -(t-x^k)*β = -t*β+β*x^k by ring,character_add]
        ring
      simp_rw [hx]
      rw [intervalIntegral.integral_const_mul]
      change dampedKernel k s U t β*oscillatoryIntegral k β 1 = _
      rw [dampedKernel,dampedKernel,pow_succ]; ring
    have hswap := intervalIntegral_integral_swap (a := (0:ℝ)) (b := 1) (f := f)
      (by simpa only [Set.uIoc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hprod)
    calc _ = ∫ β : ℝ, ∫ x in (0:ℝ)..1, f x β := by simp_rw [hi]
         _ = ∫ x in (0:ℝ)..1, ∫ β : ℝ, f x β := hswap.symm
         _ = _ := by dsimp only [f,gaussianAverage]; simp_rw [ih]; exact RCLike.intervalIntegral_ofReal

theorem gaussianAverage_tendsto {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) :
    Tendsto (fun j : ℕ => (gaussianAverage k (j+1:ℝ) s 1:ℂ)) atTop (nhds (singularIntegral k s)) := by
  let F := fun (j : ℕ) (β : ℝ) => (gaussianCutoff (j+1:ℝ) β:ℂ)*realKernel k s β
  have he (j : ℕ) : (∫ β : ℝ, F j β) = (gaussianAverage k (j+1:ℝ) s 1:ℂ) := by
    rw [← gaussian_fourier_average k s (by positivity)]
    apply integral_congr_ae
    exact ae_of_all _ (fun β => by simp [F,dampedKernel,realKernel,mul_assoc])
  apply Tendsto.congr (fun j => he j)
  apply tendsto_integral_of_dominated_convergence (fun β => ‖realKernel k s β‖)
    (fun j => (show Continuous (F j) by dsimp [F,gaussianCutoff]; fun_prop).aestronglyMeasurable)
    (realKernel_integrable hk hs).norm
  · intro n; apply ae_of_all; intro β
    have hp : 0 < gaussianCutoff (n+1:ℝ) β := Real.exp_pos _
    have hg : gaussianCutoff (n+1:ℝ) β ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    simpa [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp] using
      mul_le_of_le_one_left (norm_nonneg (realKernel k s β)) hg
  · apply ae_of_all; intro β
    have hu : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hga : Tendsto (fun j : ℕ => gaussianCutoff (j+1:ℝ) β) atTop (nhds 1) := by
      have hz := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp hu)
      have ht := Real.continuous_exp.continuousAt.tendsto.comp ((hz.const_mul (-Real.pi)).mul_const (β^2))
      simpa [Function.comp_def,gaussianCutoff,div_eq_mul_inv] using ht
    simpa [F] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hga).mul_const (realKernel k s β)

end BLWaring

end UnitGaussianAverages

-- BLWaring.RealPositivity
section UnitRealPositivity
/-!
# Positivity of the Archimedean factor
For a target in [1/2,1], the final root ranges over an interval of length
1/(2kU) just below the positive kth root of the target. The Gaussian has
height at least U exp(−π) on this interval. Each earlier root can range over
a fixed interval without losing this lower bound. This gives a constant
independent of the smoothing parameter before passing to the Fourier limit.
-/

open Filter MeasureTheory Set
namespace BLWaring

private theorem integrate_subinterval {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {a b m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hm : ∀ x ∈ Icc a b, m ≤ f x) :
    (b-a)*m ≤ ∫ x in (0:ℝ)..1, f x := by
  calc (b-a)*m = ∫ _x in a..b, m := by simp
       _ ≤ ∫ x in a..b, f x := intervalIntegral.integral_mono_on hab intervalIntegrable_const
         (hf.intervalIntegrable ..) hm
       _ ≤ _ := intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ hn) (hf.intervalIntegrable ..)

set_option maxHeartbeats 800000 in
theorem gaussian_one_root {k : ℕ} (hk : 1 ≤ k) {U t : ℝ} (hU : 1 ≤ U) (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    Real.exp (-Real.pi)/(2*k) ≤ gaussianAverage k U 1 t := by
  let b := t^((k:ℝ)⁻¹)
  let w := 1/(2*(k:ℝ)*U)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hUp : 0 < U := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hb : 0 ≤ b := Real.rpow_nonneg ht0 _
  have hb1 : b ≤ 1 := Real.rpow_le_one ht0 ht' (inv_nonneg.mpr hkp.le)
  have hbk : b^k = t := Real.rpow_inv_natCast_pow ht0 (by omega)
  have htb : t ≤ b := by rw [← hbk]; simpa using (pow_le_pow_of_le_one hb hb1 hk)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1/2 := by
    dsimp [w]; apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [mul_le_mul hk' hU zero_le_one hkp.le]
  have hf : Continuous (fun x : ℝ => gaussianAverage k U 0 (t-x^k)) := by fun_prop
  change _ ≤ ∫ x in (0:ℝ)..1, gaussianAverage k U 0 (t-x^k)
  have hz : (b-(b-w))*(U*Real.exp (-Real.pi)) = Real.exp (-Real.pi)/(2*k) := by
    dsimp [w]; field_simp <;> ring
  rw [← hz]
  apply integrate_subinterval hf (fun x => gaussianAverage_nonneg k 0 hUp.le _) (by linarith)
    (by linarith) hb1
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : x ≤ 1 := hx.2.trans hb1
  have hd0 : 0 ≤ t-x^k := by rw [← hbk]; exact sub_nonneg.mpr (pow_le_pow_left₀ hx0 hx.2 _)
  have hd : t-x^k ≤ (b-x)*k := by
    have H := abs_pow_sub_pow_le (a := b) (b := x) (n := k)
    rw [hbk,abs_of_nonneg hd0,abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonneg hb,abs_of_nonneg hx0,
      max_eq_left hx.2] at H
    exact H.trans (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hx.2) hkp.le) (pow_le_one₀ hb hb1))
  have hkw : U*(w*k) = 1/2 := by dsimp [w]; field_simp <;> ring
  have harg : U*(t-x^k) ≤ 1 := by
    have hwx : b-x ≤ w := by linarith [hx.1]
    have H := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right hwx hkp.le)) hUp.le
    linarith [hkw]
  have hs : (U*(t-x^k))^2 ≤ 1 := by
    calc _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (mul_nonneg hUp.le hd0) harg 2
         _ = _ := one_pow _
  apply mul_le_mul_of_nonneg_left _ hUp.le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

theorem gaussian_root_box {k : ℕ} (hk : 1 ≤ k) {U c : ℝ} (hU : 1 ≤ U) (hc : 0 < c) (hc1 : c ≤ 1)
    (l : ℕ) (t : ℝ) (ht : 1/2+l*c ≤ t) (ht' : t ≤ 1) :
    c^l*(Real.exp (-Real.pi)/(2*k)) ≤ gaussianAverage k U (l+1) t := by
  induction l generalizing t with
  | zero => simpa using gaussian_one_root hk hU (by simpa using ht) ht'
  | succ l ih =>
    have hUp : 0 ≤ U := zero_le_one.trans hU
    have hf : Continuous (fun x : ℝ => gaussianAverage k U (l+1) (t-x^k)) := by fun_prop
    have hbox (x : ℝ) (hx : x ∈ Icc 0 c) :
        c^l*(Real.exp (-Real.pi)/(2*k)) ≤ gaussianAverage k U (l+1) (t-x^k) := by
      have hpow : x^k ≤ x := by simpa using pow_le_pow_of_le_one hx.1 (hx.2.trans hc1) hk
      apply ih
      · push_cast at ht; nlinarith [hx.2]
      · linarith [pow_nonneg hx.1 k]
    have h := integrate_subinterval hf (fun x => gaussianAverage_nonneg k _ hUp _) (a := 0)
      le_rfl hc.le hc1 hbox
    simpa [gaussianAverage,pow_succ,mul_assoc,mul_left_comm,mul_comm] using h

theorem singularIntegral_positive {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) :
    0 < (singularIntegral k s).re ∧ (singularIntegral k s).im = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  let c := 1/(2*((l:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) l]
  have ht : 1/2+l*c ≤ 1 := by dsimp [c]; field_simp; linarith
  have hj := gaussianAverage_tendsto hk hs
  have hh : 0 < c^l*(Real.exp (-Real.pi)/(2*k)) := by
    have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  constructor
  · apply hh.trans_le
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hj)
    exact Eventually.of_forall (fun j => gaussian_root_box hk (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ (j:ℝ)+1) hc hc1 l 1 ht le_rfl)
  · apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hj)
    exact tendsto_const_nhds

end BLWaring

end UnitRealPositivity

-- BLWaring.PolynomialDifferences
section UnitPolynomialDifferences
/-!
# Finite differences of an integral phase polynomial

The top coefficient after r forward differences is computed even when a
step is zero. After k−1 steps the linear coefficient of (X+1)^k is
k! times the product of the steps.
-/

open Finset Polynomial

namespace BLWaring.Weyl

noncomputable def difference (h : ℕ) (p : ℤ[X]) : ℤ[X] := taylor (h:ℤ) p-p

theorem eval_difference (h : ℕ) (p : ℤ[X]) (x : ℤ) :
    (difference h p).eval x = p.eval (x+h)-p.eval x := by
  simp [difference,taylor_apply]

theorem degree_difference {d : ℕ} (h : ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ d+1) :
    (difference h p).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [difference,coeff_sub,sub_eq_zero]
  by_cases hdeg : j = p.natDegree
  · subst j
    rw [coeff_taylor_natDegree,coeff_natDegree]
  · have hlt : p.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hlt),coeff_eq_zero_of_natDegree_lt hlt]

theorem coeff_difference {d : ℕ} (h : ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ d+1) :
    (difference h p).coeff d = (d+1:ℕ)*(h:ℤ)*p.coeff (d+1) := by
  rw [difference,coeff_sub,taylor_coeff]
  have hh : (hasseDeriv d p).natDegree < 2 :=
    (Polynomial.natDegree_hasseDeriv_le ..).trans_lt (by omega)
  rw [(hasseDeriv d p).eval_eq_sum_range' (n := 2) hh (h:ℤ),Finset.sum_range_succ,Finset.sum_range_succ]
  simp [hasseDeriv_coeff,Nat.choose_succ_self_right,add_comm]
  ring

noncomputable def iteratedDifference : (r : ℕ) → (Fin r → ℕ) → ℤ[X] → ℤ[X]
  | 0, _, p => p
  | r+1, v, p => iteratedDifference r (Fin.tail v) (difference (v 0) p)

theorem iterated_degree_coeff (d r : ℕ) (v : Fin r → ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ d+r) :
    (iteratedDifference r v p).natDegree ≤ d ∧
      (d.factorial:ℤ)*(iteratedDifference r v p).coeff d =
        ((d+r).factorial:ℤ)*(∏ j, (v j:ℤ))*p.coeff (d+r) := by
  induction r generalizing p with
  | zero => simp [iteratedDifference] at *; exact hp
  | succ r ih =>
    have hp' : p.natDegree ≤ (d+r)+1 := by omega
    obtain ⟨hb,he⟩ := ih (Fin.tail v) (difference (v 0) p) (degree_difference _ _ hp')
    refine ⟨hb,?_⟩
    change (d.factorial:ℤ)*(iteratedDifference r (Fin.tail v) (difference (v 0) p)).coeff d = _
    rw [he,coeff_difference _ _ hp',Fin.prod_univ_succ]
    simp only [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Fin.tail]
    ring

noncomputable def powerPolynomial (k : ℕ) : ℤ[X] := taylor 1 (X^k)

@[simp] theorem eval_powerPolynomial (k : ℕ) (x : ℤ) : (powerPolynomial k).eval x = (x+1)^k := by
  simp [powerPolynomial,taylor_apply]

theorem power_iterated_linear (r : ℕ) (v : Fin r → ℕ) :
    let p := iteratedDifference r v (powerPolynomial (r+1))
    p.natDegree ≤ 1 ∧ p.coeff 1 = ((r+1).factorial:ℤ)*∏ j, (v j:ℤ) := by
  have h := iterated_degree_coeff 1 r v (powerPolynomial (r+1)) (by simp [powerPolynomial,add_comm])
  have hc : (powerPolynomial (r+1)).coeff (1+r) = 1 := by
    rw [add_comm 1 r]
    unfold powerPolynomial
    convert coeff_taylor_natDegree (r := (1:ℤ)) (f := (X : ℤ[X])^(r+1)) using 1 <;> simp
  rw [hc] at h
  simpa only [mul_one,Nat.factorial_one,Nat.cast_one,one_mul,add_comm 1 r] using h

noncomputable def phaseSum (p : ℤ[X]) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ j ∈ range N, character (α*((p.eval (j:ℤ) : ℤ):ℝ))

theorem power_phaseSum (k N : ℕ) (α : ℝ) : phaseSum (powerPolynomial k) N α = weylSum k N α := by
  simp [weylSum_range,phaseSum]

theorem eval_linear (p : ℤ[X]) (hp : p.natDegree ≤ 1) (j : ℤ) :
    p.eval j = p.coeff 0+p.coeff 1*j := by
  rw [p.eval_eq_sum_range' (n := 2) (by omega) j,Finset.sum_range_succ,Finset.sum_range_succ]
  simp

end BLWaring.Weyl

end UnitPolynomialDifferences

-- BLWaring.WeylDifferencing
section UnitWeylDifferencing
/-!
# Repeated Weyl differencing of the actual Weyl sum

Positive shifts preserve an initial interval. Squaring splits the double
sum into diagonal and conjugate triangular sums. Jensen's inequality
iterates the estimate, retaining the original box length as a common
upper bound at every step.
-/

open Finset Polynomial ComplexConjugate

namespace BLWaring.Weyl

private theorem triangle_reindex {A : Type*} [AddCommMonoid A] (f : ℕ → ℕ → A) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range (i+1), f i j) =
      ∑ h ∈ range n, ∑ j ∈ range (n-h), f (j+h) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun h => ∑ j ∈ range (n+1-h), f (j+h) j)]
    have hshift (h : ℕ) (hh : h ∈ range n) :
        (∑ j ∈ range (n+1-h), f (j+h) j) =
          (∑ j ∈ range (n-h), f (j+h) j) + f n (n-h) := by
      have hle : h ≤ n := (mem_range.mp hh).le
      rw [show n+1-h = n-h+1 by omega,Finset.sum_range_succ,Nat.sub_add_cancel hle]
    simp only [Nat.add_sub_cancel_left,Finset.sum_range_one,zero_add]
    rw [Finset.sum_congr rfl hshift,Finset.sum_add_distrib,← ih,add_assoc]
    congr 1
    have hr := Finset.sum_range_reflect (f := f n) (n := n+1)
    rw [Finset.sum_range_succ] at hr
    simpa using hr.symm

private theorem triangle_identity (f : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, f j) * conj (∑ j ∈ range n, f j) + (∑ j ∈ range n, f j * conj (f j)) =
      (∑ i ∈ range n, ∑ j ∈ range (i+1), f i*conj (f j)) +
        conj (∑ i ∈ range n, ∑ j ∈ range (i+1), f i*conj (f j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (f := f), Finset.sum_range_succ (f := fun j => f j*conj (f j)),
      Finset.sum_range_succ (f := fun i => ∑ j ∈ range (i+1), f i*conj (f j))]
    rw [Finset.sum_range_succ,← Finset.mul_sum,← map_sum]
    simp only [map_add,map_mul,starRingEnd_self_apply] at *
    linear_combination ih

private theorem correlation_bound (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ j ∈ range n, f j‖^2 ≤ 2*∑ h ∈ range n, ‖∑ j ∈ range (n-h), f (j+h)*conj (f j)‖ := by
  have he := congrArg Complex.re (triangle_identity f n)
  rw [triangle_reindex] at he
  simp only [Complex.add_re,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re,Complex.re_sum,Complex.conj_re] at he
  have hs := Finset.sum_le_sum (s := range n) (fun h _ =>
    Complex.re_le_norm (∑ j ∈ range (n-h), f (j+h)*conj (f j)))
  simp only [Complex.re_sum] at hs
  have hn : 0 ≤ ∑ j ∈ range n, ‖f j‖^2 := by positivity
  linarith

private theorem character_conj_product (x y : ℝ) : character x*conj (character y) = character (x-y) := by
  rw [sub_eq_add_neg,character_add]
  congr 1
  simp [character,← Complex.exp_conj,map_ofNat]

/-- One differencing step over a shorter interval L inside an original box N. -/
theorem first_difference (p : ℤ[X]) (α : ℝ) {L N : ℕ} (hL : L ≤ N) :
    ‖phaseSum p L α‖^2 ≤ 2*∑ h ∈ range N, ‖phaseSum (difference h p) (L-h) α‖ := by
  let f := fun j : ℕ => character (α*((p.eval (j:ℤ):ℤ):ℝ))
  have he (h : ℕ) : (∑ j ∈ range (L-h), f (j+h)*conj (f j)) = phaseSum (difference h p) (L-h) α := by
    unfold phaseSum
    apply sum_congr rfl
    intro j _
    rw [eval_difference]
    dsimp [f]
    rw [character_conj_product]
    congr 1
    push_cast
    ring
  apply (correlation_bound f L).trans
  simp_rw [he]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
    (fun _ _ _ => norm_nonneg _)) (by norm_num)

noncomputable def diffTotal (N : ℕ) (α : ℝ) : (r L : ℕ) → ℤ[X] → ℝ
  | 0, L, p => ‖phaseSum p L α‖
  | r+1, L, p => ∑ h ∈ range N, diffTotal N α r (L-h) (difference h p)

private theorem diffTotal_nonneg (N : ℕ) (α : ℝ) (r L : ℕ) (p : ℤ[X]) : 0 ≤ diffTotal N α r L p := by
  induction r generalizing L p with
  | zero => exact norm_nonneg _
  | succ r ih => exact Finset.sum_nonneg fun _ _ => ih .. 

def diffConstant : ℕ → ℕ
  | 0 => 1
  | r+1 => 2^(2^r)*diffConstant r

/-- The repeated differencing inequality with the exponent and all box factors explicit. -/
theorem repeated_difference (N : ℕ) (α : ℝ) (r L : ℕ) (p : ℤ[X]) (hL : L ≤ N) :
    ‖phaseSum p L α‖^(2^r) ≤
      (diffConstant r:ℝ)*(N:ℝ)^(2^r-r-1)*diffTotal N α r L p := by
  induction r generalizing p L with
  | zero => simp [diffConstant,diffTotal]
  | succ r ih =>
    let u := 2^r
    let f := fun h : ℕ => ‖phaseSum (difference h p) (L-h) α‖
    have hu : 1 ≤ u := Nat.one_le_two_pow
    have hJ : (∑ j ∈ range N, f j)^u ≤ (N:ℝ)^(u-1)*∑ h ∈ range N, (f h)^u := by
      simpa [Nat.sub_add_cancel hu] using
        (pow_sum_le_card_mul_sum_pow (s := range N) (f := f) (fun _ _ => norm_nonneg _) (u-1))
    have hsum : (∑ h ∈ range N, (f h)^u) ≤ (diffConstant r:ℝ)*(N:ℝ)^(u-r-1)*diffTotal N α (r+1) L p := by
      simp only [diffTotal,Finset.mul_sum]
      exact Finset.sum_le_sum (fun h _ => ih (L-h) (difference h p) ((Nat.sub_le ..).trans hL))
    have hru : r+1 ≤ u := Nat.lt_two_pow_self
    have hexp : (u-1)+(u-r-1) = 2^(r+1)-(r+1)-1 := by rw [pow_succ]; dsimp [u] at *; omega
    calc ‖phaseSum p L α‖^(2^(r+1)) = (‖phaseSum p L α‖^2)^u := by rw [← pow_mul,pow_succ']
      _ ≤ (2*(∑ h ∈ range N, f h))^u := pow_le_pow_left₀ (by positivity) (first_difference p α hL) _
      _ ≤ (2:ℝ)^u*((N:ℝ)^(u-1)*∑ h ∈ range N, (f h)^u) := by rw [mul_pow]; gcongr
      _ ≤ (2:ℝ)^u*((N:ℝ)^(u-1)*((diffConstant r:ℝ)*(N:ℝ)^(u-r-1)*diffTotal N α (r+1) L p)) := by gcongr
      _ = _ := by
        rw [show (2:ℝ)^u*((N:ℝ)^(u-1)*((diffConstant r:ℝ)*(N:ℝ)^(u-r-1)*diffTotal N α (r+1) L p)) =
          (2^u*(diffConstant r:ℝ))*((N:ℝ)^(u-1)*N^(u-r-1))*diffTotal N α (r+1) L p by ring,
          ← pow_add,hexp]
        simp [diffConstant,u]

end BLWaring.Weyl

end UnitWeylDifferencing

-- BLWaring.LinearSums
section UnitLinearSums
/-!
# Linear exponential sums and distance to the nearest integer
-/

open Finset Polynomial

namespace BLWaring.Weyl

noncomputable def integerDistance (x : ℝ) : ℝ := |x-round x|

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1/2 := abs_sub_round x

theorem integerDistance_add_int (x : ℝ) (z : ℤ) : integerDistance (x+z) = integerDistance x := by
  simp [integerDistance,round_add_intCast]

theorem integerDistance_le (x : ℝ) (z : ℤ) : integerDistance x ≤ |x-z| := round_le x z

theorem integerDistance_lipschitz (x y : ℝ) : integerDistance x ≤ integerDistance y+|x-y| := by
  calc integerDistance x ≤ |x-round y| := integerDistance_le _ _
    _ ≤ |x-y|+|y-round y| := abs_sub_le _ _ _
    _ = _ := add_comm ..

theorem character_nat_mul (x : ℝ) (m : ℕ) : character (m*x) = (character x)^m := by
  induction m with
  | zero => simp
  | succ m ih => simp [add_mul,character_add,ih,pow_succ]

theorem character_lower (x : ℝ) : 4*integerDistance x ≤ ‖character x-1‖ := by
  let z := x-round x
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : |Real.pi*z| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hpi]
    have h := integerDistance_le_half x
    change |z| ≤ 1/2 at h
    nlinarith [mul_le_mul_of_nonneg_left h hpi.le]
  have hs := Real.mul_abs_le_abs_sin hhalf
  rw [abs_mul,abs_of_pos hpi] at hs
  have hz : character x = character z := character_shift (z := round x) (by dsimp [z]; ring)
  rw [hz,character,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*Real.pi*z/2 = Real.pi*z by ring]
  change 4*|z| ≤ _
  rw [← mul_assoc,div_mul_cancel₀ _ hpi.ne'] at hs
  linarith

/-- Integer frequencies receive the full trivial bound. -/
noncomputable def kernelWeight (N : ℕ) (x : ℝ) : ℝ :=
  if integerDistance x = 0 then N else min N (1/integerDistance x)

theorem kernelWeight_nonneg (N : ℕ) (x : ℝ) : 0 ≤ kernelWeight N x := by
  unfold kernelWeight
  split <;> simp [integerDistance_nonneg]

theorem kernelWeight_le_height (N : ℕ) (x : ℝ) : kernelWeight N x ≤ N := by
  unfold kernelWeight
  split <;> simp

theorem kernelWeight_le_inv {N : ℕ} {x b : ℝ} (hb : 0 < b) (h : b ≤ integerDistance x) :
    kernelWeight N x ≤ 1/b := by
  have hp := hb.trans_le h
  exact (by simp [kernelWeight,hp.ne'] : kernelWeight N x ≤ 1/integerDistance x).trans
    (one_div_le_one_div_of_le hb h)

theorem geometric_sum_bound (x : ℝ) {L N : ℕ} (hL : L ≤ N) :
    ‖∑ j ∈ range L, (character x)^j‖ ≤ kernelWeight N x := by
  let S := ∑ j ∈ range L, (character x)^j
  have htriv : ‖S‖ ≤ N :=
    (norm_sum_le ..).trans (by simpa [norm_pow] using (show (L:ℝ) ≤ N by exact_mod_cast hL))
  unfold kernelWeight
  split_ifs with h
  · exact htriv
  · refine le_min htriv ?_
    have hpos := lt_of_le_of_ne (integerDistance_nonneg x) (Ne.symm h)
    have he := congrArg norm (geom_sum_mul (character x) L)
    change ‖S*(character x-1)‖ = _ at he
    rw [norm_mul] at he
    have hb : ‖S‖*‖character x-1‖ ≤ 2 := he.le.trans ((norm_sub_le ..).trans (by simp [norm_pow] <;> norm_num))
    apply (le_div_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (character_lower x) (norm_nonneg S)]

theorem linear_phase_bound (p : ℤ[X]) (hp : p.natDegree ≤ 1) (α : ℝ) {L N : ℕ} (hL : L ≤ N) :
    ‖phaseSum p L α‖ ≤ kernelWeight N (α*p.coeff 1) := by
  have he : phaseSum p L α =
      character (α*p.coeff 0) * ∑ j ∈ range L, (character (α*p.coeff 1))^j := by
    rw [phaseSum,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [eval_linear p hp,← character_nat_mul,← character_add]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,norm_character,one_mul]
  exact geometric_sum_bound _ hL

end BLWaring.Weyl

end UnitLinearSums

-- BLWaring.RationalSpacing
section UnitRationalSpacing
/-!
# Spacing of near-integer multiples of a rational approximant

On a block of q consecutive indices, a near-integer multiple is assigned
a short integer numerator. Coprimality makes this numerator injective.
The bound remains uniform in the starting phase of the block.
-/

open Finset
namespace BLWaring.Weyl

noncomputable def spacingNumerator (a q : ℕ) (α β : ℝ) (v : ℕ) : ℤ :=
  round (q*β)+(a:ℤ)*v-(q:ℤ)*round (β+α*v)

theorem spacing_injective {a q : ℕ} (hcop : a.Coprime q) (α β : ℝ) :
    Set.InjOn (spacingNumerator a q α β) ↑(range q) := by
  intro v hv w hw he
  have hcong : a*v ≡ a*w [MOD q] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨round (β+α*w)-round (β+α*v),?_⟩
    change spacingNumerator a q α β v = spacingNumerator a q α β w at he
    unfold spacingNumerator at he
    push_cast
    linear_combination -he
  exact (hcong.cancel_left_of_coprime hcop.symm).eq_of_lt_of_lt (mem_range.mp hv) (mem_range.mp hw)

theorem numerator_bound {a q v : ℕ} (hq : 0 < q) (hv : v < q) {α β ρ : ℝ}
    (ha : |(q:ℝ)*α-a| ≤ 1/q) (hρ : integerDistance (β+α*v) ≤ ρ) :
    |(spacingNumerator a q α β v:ℝ)| ≤ q*ρ+2 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hv' : (v:ℝ) ≤ q := by exact_mod_cast hv.le
  have hround := abs_sub_round ((q:ℝ)*β)
  have he : (spacingNumerator a q α β v:ℝ) =
      -((q:ℝ)*β-round (q*β))-((q:ℝ)*α-a)*v+
        q*((β+α*v)-round (β+α*v)) := by simp only [spacingNumerator,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]; ring
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_sub ..) (le_refl _)).trans
  simp only [abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg v : (0:ℝ) ≤ v),abs_of_pos hq']
  change |(q:ℝ)*β-↑(round (q*β))| + |(q:ℝ)*α-a| *v + q*integerDistance (β+α*v) ≤ _
  have hx : |(q:ℝ)*α-a| *v ≤ 1 := (mul_le_mul ha hv' (by positivity) (by positivity)).trans_eq (by field_simp)
  linarith [mul_le_mul_of_nonneg_left hρ hq'.le]

theorem near_count {a q : ℕ} (hq : 0 < q) (hcop : a.Coprime q) {α ρ : ℝ}
    (ha : |(q:ℝ)*α-a| ≤ 1/q) (hρ : 0 ≤ ρ) (R : ℕ) :
    ((#{x ∈ range R | integerDistance (α*(x:ℕ)) ≤ ρ}:ℕ):ℝ) ≤
      ((R:ℝ)/q+1)*(2*q*ρ+7) := by
  classical
  let β := fun b : ℕ => α*(q*b:ℕ)
  let F := fun x : ℕ => (x/q,spacingNumerator a q α (β (x/q)) (x%q))
  let K := ⌈(q:ℝ)*ρ+2⌉₊
  have hf (x : ℕ) : β (x/q)+α*(x%q:ℕ) = α*x := by
    change α*↑(q*(x/q))+α*↑(x%q) = α*↑x
    rw [← mul_add,← Nat.cast_add,Nat.div_add_mod]
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hk : (K:ℝ) < (q:ℝ)*ρ+2+1 := Nat.ceil_lt_add_one (by positivity)
  let target := (range (R/q+1)) ×ˢ (Icc (-(K:ℤ)) (K:ℤ))
  have hcard : #{x ∈ range R | integerDistance (α*(x:ℕ)) ≤ ρ} ≤ #target := by
    apply card_le_card_of_injOn F
    · intro x hx
      obtain ⟨hx,hs⟩ := mem_filter.mp hx
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hx).le)),?_⟩
      rw [← hf x] at hs
      have hb := (numerator_bound hq (Nat.mod_lt x hq) ha hs).trans (Nat.le_ceil _)
      have hi : |(F x).2| ≤ (K:ℤ) := by exact_mod_cast hb
      exact mem_Icc.mpr (abs_le.mp hi)
    · intro x hx y hy he
      have hd : x/q = y/q := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      change spacingNumerator a q α (β (x/q)) (x%q) = spacingNumerator a q α (β (y/q)) (y%q) at ht
      rw [← hd] at ht
      have hm := spacing_injective hcop α (β (x/q)) (mem_range.mpr (Nat.mod_lt x hq)) (mem_range.mpr (Nat.mod_lt y hq)) ht
      calc x = q*(x/q)+x%q := (Nat.div_add_mod x q).symm
        _ = y := by rw [hd,hm,Nat.div_add_mod]
  have ht : #target = (R/q+1)*(2*K+1) := by
    rw [show #target = #(range (R/q+1))*#(Icc (-(K:ℤ)) (K:ℤ)) from card_product ..,
      card_range,Int.card_Icc,show (K:ℤ)+1-(-K) = ((2*K+1:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast]
  rw [ht] at hcard
  have hdiv : ((R/q:ℕ):ℝ) ≤ (R:ℝ)/q := by
    apply (le_div_iff₀ hq').mpr
    exact_mod_cast Nat.div_mul_le_self R q
  apply (show ((#{x ∈ range R | integerDistance (α*(x:ℕ)) ≤ ρ}:ℕ):ℝ) ≤
      (((R/q:ℕ):ℝ)+1)*(2*(K:ℝ)+1) by exact_mod_cast hcard).trans
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end BLWaring.Weyl

end UnitRationalSpacing

-- BLWaring.KernelSum
section UnitKernelSum
/-!
# The one-dimensional reciprocal-distance sum

Dyadic layers of the truncated reciprocal are counted by rational spacing.
Thus the logarithmic factor occurs only with the denominator term.
-/

open Finset
namespace BLWaring.Weyl

private theorem dyadic_weight (N : ℕ) (x : ℝ) (J : ℕ) :
    min (kernelWeight N x) ((2:ℝ)^J) ≤
      1+∑ j ∈ range J, if integerDistance x ≤ 1/(2:ℝ)^j then (2:ℝ)^j else 0 := by
  induction J with
  | zero => simpa using min_le_right (kernelWeight N x) (1:ℝ)
  | succ j ih =>
    let T := (2:ℝ)^j
    have hT : 0 < T := by dsimp [T]; positivity
    rw [sum_range_succ,pow_succ]
    by_cases h : integerDistance x ≤ 1/T
    · rw [if_pos h]
      have hstep : min (kernelWeight N x) (T*2) ≤ min (kernelWeight N x) T+T := by
        rcases le_total (kernelWeight N x) T with hl | hl
        · rw [min_eq_left hl]; linarith [min_le_left (kernelWeight N x) (T*2)]
        · rw [min_eq_right hl]; linarith [min_le_right (kernelWeight N x) (T*2)]
      exact hstep.trans (by change min (kernelWeight N x) T+T ≤ _; linarith)
    · rw [if_neg h,add_zero]
      have hb := kernelWeight_le_inv (N := N) (by positivity : 0 < 1/T) (le_of_lt (lt_of_not_ge h))
      rw [one_div_one_div] at hb
      have h2 : kernelWeight N x ≤ T*2 := by linarith
      change min (kernelWeight N x) (T*2) ≤ _
      rw [min_eq_left h2]
      change min (kernelWeight N x) T ≤ _ at ih
      rwa [min_eq_left hb] at ih

theorem kernel_sum {a q N : ℕ} (hq : 0 < q) (hN : 0 < N) (hcop : a.Coprime q) {α : ℝ}
    (ha : |(q:ℝ)*α-a| ≤ 1/q) (R : ℕ) :
    (∑ x ∈ range R, kernelWeight N (α*(x:ℕ))) ≤
      R+((R:ℝ)/q+1)*(2*q*((N.log2:ℝ)+1)+14*N) := by
  classical
  let J := N.log2+1
  let T := fun j : ℕ => (2:ℝ)^j
  let E := fun (j x : ℕ) => if integerDistance (α*x) ≤ 1/T j then T j else 0
  have hp : (N:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_log2_self (n := N)).le
  have htwo : (2:ℝ)^J ≤ 2*N := by
    rw [show J = N.log2+1 from rfl,pow_succ']
    gcongr
    exact_mod_cast Nat.log2_self_le hN.ne'
  have h0 (x : ℕ) : kernelWeight N (α*x) ≤ 1+∑ j ∈ range J, E j x := by
    simpa only [min_eq_left ((kernelWeight_le_height N _).trans hp)] using dyadic_weight N (α*x) J
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hC : 0 ≤ (R:ℝ)/q+1 := by positivity
  have hs (j : ℕ) : (∑ x ∈ range R, E j x) ≤ ((R:ℝ)/q+1)*(2*q+7*T j) := by
    have hT : 0 < T j := by dsimp [T]; positivity
    have hcount := near_count hq hcop ha (by positivity : 0 ≤ 1/T j) R
    have he : (∑ x ∈ range R, E j x) =
        ((#{x ∈ range R | integerDistance (α*(x:ℕ)) ≤ 1/T j}:ℕ):ℝ)*T j := by
      simp [E,Finset.sum_ite]
    rw [he]
    calc _ ≤ (((R:ℝ)/q+1)*(2*q*(1/T j)+7))*T j := mul_le_mul_of_nonneg_right hcount hT.le
      _ = _ := by field_simp
  have hgeom : (∑ j ∈ range J, T j) = (2:ℝ)^J-1 := by
    simpa only [T,show (2:ℝ)-1 = 1 by norm_num,mul_one] using geom_sum_mul (2:ℝ) J
  calc _ ≤ ∑ x ∈ range R, (1+∑ j ∈ range J, E j x) := sum_le_sum fun x _ => h0 x
    _ = R+∑ j ∈ range J, ∑ x ∈ range R, E j x := by rw [sum_add_distrib,Finset.sum_comm]; simp
    _ ≤ R+∑ j ∈ range J, (((R:ℝ)/q+1)*(2*q+7*T j)) := by gcongr with j; exact hs j
    _ = R+((R:ℝ)/q+1)*(2*q*J+7*((2:ℝ)^J-1)) := by
      rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum (range J) T 7,hgeom]; simp; ring <;> simp
    _ ≤ _ := by
      dsimp only [J]
      push_cast
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp only [J] at htwo
      linarith

theorem log2_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : ℝ), 1 ≤ P → (N:ℝ) ≤ P → (N.log2:ℝ)+1 ≤ C*P^ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+1/(ε*Real.log 2),by positivity,?_⟩
  intro N P hP hNP
  have hx := Real.log2_le_logb N
  rw [Real.logb] at hx
  have h1 := Real.log_le_rpow_div (Nat.cast_nonneg N) hε
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg N) hNP hε.le
  have h3 := Real.one_le_rpow hP hε.le
  have h4 : Real.log N/Real.log 2 ≤ P^ε/(ε*Real.log 2) := by
    rw [← div_div]
    gcongr
    exact h1.trans (div_le_div_of_nonneg_right h2 hε.le)
  calc _ ≤ P^ε/(ε*Real.log 2)+P^ε := by linarith
    _ = _ := by ring

end BLWaring.Weyl

end UnitKernelSum

-- BLWaring.ProductReduction
section UnitProductReduction
/-!
# Grouping the differencing box by the product of its shifts

Zero coordinates are counted separately. For each positive product the
divisor estimate supplies an arbitrarily small power loss. The remaining
one-dimensional sum has frequencies indexed by ordinary integers.
-/

open Finset Polynomial

namespace BLWaring.Weyl

def shiftBox (r N : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ => range N)

theorem unfold_diffTotal (N : ℕ) (α : ℝ) (r L : ℕ) (p : ℤ[X]) :
    diffTotal N α r L p = ∑ v ∈ shiftBox r N,
      ‖phaseSum (iteratedDifference r v p) (L-∑ i, v i) α‖ := by
  classical
  induction r generalizing L p with
  | zero => simp [diffTotal, shiftBox, iteratedDifference]
  | succ r ih =>
    have hs : shiftBox (r+1) N =
        ((range N) ×ˢ shiftBox r N).map (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).toEmbedding := by
      ext v
      constructor
      · intro hv
        exact mem_map.mpr ⟨(v 0,Fin.tail v),mem_product.mpr
          ⟨Fintype.mem_piFinset.mp hv 0,Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp hv j.succ)⟩,
          Fin.cons_self_tail v⟩
      · intro hv
        obtain ⟨⟨h,w⟩,hm,rfl⟩ := mem_map.mp hv
        obtain ⟨hh,hw⟩ := mem_product.mp hm
        apply Fintype.mem_piFinset.mpr
        exact Fin.forall_fin_succ.mpr ⟨hh,fun j => Fintype.mem_piFinset.mp hw j⟩
    rw [hs,sum_map,sum_product,diffTotal]
    apply sum_congr rfl
    intro h _
    rw [ih]
    apply sum_congr rfl
    intro v _
    simp [Fin.consEquiv_apply,iteratedDifference,Fin.sum_univ_succ,Nat.sub_sub]
    rfl

theorem differenced_linear_bound (r N : ℕ) (α : ℝ) :
    diffTotal N α r N (powerPolynomial (r+1)) ≤
      ∑ v ∈ shiftBox r N, kernelWeight N (α*(((r+1).factorial*(∏ i, v i):ℕ):ℝ)) := by
  rw [unfold_diffTotal]
  apply sum_le_sum
  intro v _
  obtain ⟨hd,hc⟩ := power_iterated_linear r v
  have h := linear_phase_bound _ hd α (Nat.sub_le N (∑ i, v i))
  rw [hc] at h
  simpa using h

theorem zero_product_card (r N : ℕ) (hN : 0 < N) :
    #{v ∈ shiftBox r N | ∏ i, v i = 0} ≤ r*N^(r-1) := by
  classical
  let S := fun i : Fin r => {v ∈ shiftBox r N | v i = 0}
  have hsub : {v ∈ shiftBox r N | ∏ i, v i = 0} ⊆ univ.biUnion S := by
    intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hv,hj⟩⟩
  have hc (i : Fin r) : #(S i) = N^(r-1) := by
    simpa [S,shiftBox] using Fintype.card_filter_piFinset_const_eq_of_mem (range N) i (mem_range.mpr hN)
  exact (card_le_card hsub).trans ((card_biUnion_le).trans (by simp [hc]))

theorem product_le_of_mem {r N : ℕ} {v : Fin r → ℕ} (hv : v ∈ shiftBox r N) :
    (∏ i, v i) ≤ N^r := by
  have hs : ∀ i, v i ≤ N := fun i => (mem_range.mp (Fintype.mem_piFinset.mp hv i)).le
  simpa using (Finset.prod_le_prod (s := (univ : Finset (Fin r))) (fun i _ => hs i))

theorem positive_product_card (r N m : ℕ) (hm : 0 < m) :
    #{v ∈ shiftBox r N | ∏ i, v i = m} ≤ (#m.divisors)^r := by
  apply (card_le_card (t := productTuples r m) ?_).trans (productTuples_card r m)
  exact fun v hv => (mem_productTuples hm).mpr (mem_filter.mp hv).2

/-- The bound before absorbing the divisor loss or estimating the kernel sum. -/
theorem sum_by_product (r N : ℕ) (hN : 0 < N) (w : ℕ → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hw0 : w 0 ≤ N) :
    (∑ v ∈ shiftBox r N, w (∏ i, v i)) ≤
      ((r*N^(r-1):ℕ):ℝ)*N + ∑ m ∈ Icc 1 (N^r), ((#m.divisors:ℝ)^r)*w m := by
  classical
  let s := shiftBox r N
  let f := fun v : Fin r → ℕ => ∏ i, v i
  have hsum := Finset.sum_fiberwise_of_maps_to (s := s) (t := Icc 0 (N^r))
    (g := f) (fun _ hv => mem_Icc.mpr ⟨Nat.zero_le _,product_le_of_mem hv⟩) (fun v => w (f v))
  have hgroup (m : ℕ) : (∑ v ∈ s with f v = m, w (f v)) = (#(s.filter (fun v => f v = m)):ℝ)*w m := by
    rw [show (∑ v ∈ s with f v = m, w (f v)) = ∑ _v ∈ s with f _v = m, w m by
      exact sum_congr rfl (fun _ hv => congrArg w (mem_filter.mp hv).2)]
    simp
  rw [← hsum]
  simp_rw [hgroup]
  rw [show Icc 0 (N^r) = insert 0 (Icc 1 (N^r)) by ext m; simp; omega,sum_insert (by simp)]
  apply add_le_add
  · exact mul_le_mul (by exact_mod_cast zero_product_card r N hN) hw0 (hw _) (by positivity)
  · apply sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_right _ (hw _)
    exact_mod_cast positive_product_card r N m (mem_Icc.mp hm).1

end BLWaring.Weyl

end UnitProductReduction

-- BLWaring.DirichletArcs
section UnitDirichletArcs
/-!
# Dirichlet approximation on the minor arcs

Using the floor of P^(k−δ) preserves the exact arc width because
Dirichlet supplies the denominator N+1 in the error. The rational
approximant is reduced and its numerator lies between zero and q.
-/

open Finset Filter Set

namespace BLWaring

theorem minor_rational_approximation {k : ℕ} {δ P α : ℝ} (hP : 1 ≤ P) (hd : δ ≤ k)
    (hm : α ∈ minorArcs k δ P) :
    ∃ q a : ℕ, 0 < q ∧ a ≤ q ∧ a.Coprime q ∧ P^δ < q ∧ (q:ℝ) ≤ P^(k-δ) ∧
      |(q:ℝ)*α-a| ≤ P^(δ-k) ∧ |(q:ℝ)*α-a| ≤ 1/q := by
  have hP0 : 0 < P := by linarith
  let Y := P^((k:ℝ)-δ)
  have hY : 1 ≤ Y := Real.one_le_rpow hP (sub_nonneg.mpr hd)
  let N := ⌊Y⌋₊
  have hN : 0 < N := Nat.le_floor (by simpa using hY)
  obtain ⟨z,hz,hqN⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hq : 0 < (z.den:ℝ) := by exact_mod_cast z.den_pos
  have hz' : |(z.den:ℝ)*α-z.num| ≤ 1/((N:ℝ)+1) := by
    have he : (z.den:ℝ)*α-z.num = (α-z)*z.den := by rw [Rat.cast_def]; field_simp
    rw [he,abs_mul,abs_of_pos hq]
    exact (le_div_iff₀ hq).mp (by simpa only [div_div] using hz)
  have htol : 1/((N:ℝ)+1) ≤ P^(δ-k) := by
    rw [show δ-(k:ℝ) = -((k:ℝ)-δ) by ring,Real.rpow_neg hP0.le,← one_div]
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le hY) (Nat.lt_floor_add_one Y).le
  have htol' : 1/((N:ℝ)+1) < 1 := by rw [div_lt_one (by positivity)]; exact lt_add_of_pos_left _ (by positivity)
  have hnum : 0 ≤ z.num ∧ z.num ≤ z.den := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (hz'.trans_lt htol')
    have hα := hm.1
    have h1 := mul_nonneg hq.le hα.1.le
    have h2 := mul_le_mul_of_nonneg_left hα.2 hq.le
    constructor
    · by_contra! h
      have hi : (z.num:ℝ) ≤ -1 := by exact_mod_cast (by omega : z.num ≤ -1)
      linarith
    · by_contra! h
      have hi : (z.den:ℝ)+1 ≤ z.num := by exact_mod_cast (by omega : (z.den:ℤ)+1 ≤ z.num)
      linarith
  let a := z.num.natAbs
  have heq : (a:ℤ) = z.num := by dsimp [a]; exact Int.natAbs_of_nonneg hnum.1
  have heq' : (a:ℝ) = z.num := by exact_mod_cast heq
  have hac : a.Coprime z.den := z.reduced
  have ha : a ≤ z.den := by exact_mod_cast (heq ▸ hnum.2)
  rw [← heq'] at hz'
  have hwidth := hz'.trans htol
  have hminor : P^δ < z.den := by
    by_contra! hs
    exact hm.2 ⟨hm.1,mem_iUnion.mpr ⟨z.den,mem_iUnion.mpr ⟨a,⟨z.den_pos,ha,hac,hs⟩,hwidth⟩⟩⟩
  have hden : (z.den:ℝ) ≤ N := by exact_mod_cast hqN
  exact ⟨z.den,a,z.den_pos,ha,hac,hminor,hden.trans (Nat.floor_le (zero_le_one.trans hY)),
    hwidth,hz'.trans (one_div_le_one_div_of_le hq (by linarith))⟩

/-- The standard rational-approximation form of Weyl's inequality used in
§5. The exponent is 2^(1−k). -/
def RationalWeylBound (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ (α : ℝ) (q a : ℕ), 0 < q → a ≤ q → a.Coprime q → |(q:ℝ)*α-a| ≤ 1/q →
      ‖weylSum k ⌊P⌋₊ α‖ ≤ C * P^(1+ε) * (1/q+1/P+(q:ℝ)/P^k)^(1/(2:ℝ)^(k-1))

theorem weylMinor_of_rationalBound {k : ℕ} (hk : 1 ≤ k) (hW : RationalWeylBound k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : WeylMinorEstimate k δ (δ/(2:ℝ)^k) := by
  let θ := 1/(2:ℝ)^(k-1)
  let σ := δ/(2:ℝ)^k
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have he : δ*θ = 2*σ := by
    dsimp [θ,σ]
    rw [show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ]; congr 1; omega]
    field_simp
  obtain ⟨C,hC,hW⟩ := hW σ hσ
  refine ⟨C*3^θ,by positivity,?_⟩
  filter_upwards [hW,eventually_ge_atTop 1] with P hW hP
  intro α hm
  have hP0 : 0 < P := by linarith
  obtain ⟨q,a,hq,ha,hcop,hl,hu,_,herr⟩ :=
    minor_rational_approximation hP (hδ1.trans (by exact_mod_cast hk)) hm
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : 1/(q:ℝ) ≤ P^(-δ) := by
    rw [Real.rpow_neg hP0.le,← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hP0 _) hl.le
  have h₂ : 1/P ≤ P^(-δ) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have h₃ : (q:ℝ)/P^k ≤ P^(-δ) := by
    rw [div_le_iff₀ (pow_pos hP0 _)]
    apply hu.trans
    rw [← Real.rpow_natCast,← Real.rpow_add hP0]
    exact le_of_eq (by congr 1; ring)
  have hb : 1/(q:ℝ)+1/P+(q:ℝ)/P^k ≤ 3*P^(-δ) := by linarith
  calc _ ≤ C * P^(1+σ) * (1/(q:ℝ)+1/P+(q:ℝ)/P^k)^θ := hW _ _ _ hq ha hcop herr
    _ ≤ C*P^(1+σ)*(3*P^(-δ))^θ := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hP0.le _) ,← Real.rpow_mul hP0.le]
      calc _ = (C*3^θ)*(P^(1+σ)*P^(-δ*θ)) := by ring
        _ = _ := by rw [← Real.rpow_add hP0]; congr 2; dsimp [σ] at *; linarith

end BLWaring

end UnitDirichletArcs

-- BLWaring.WeylBound
section UnitWeylBound
/-!
# Weyl's inequality for the polynomial in the preprint

The proof combines finite differencing, the divisor estimate and rational
spacing. It applies to the complete rational-approximation range and to
the actual minor arcs at every sufficiently large real height.
-/

open Finset Filter
namespace BLWaring.Weyl

theorem multiples_sum {N F : ℕ} (hF : 0 < F) (U : ℕ) (α : ℝ) :
    (∑ m ∈ Icc 1 U, kernelWeight N (α*((F*m:ℕ):ℝ))) ≤
      ∑ x ∈ range (F*U+1), kernelWeight N (α*(x:ℕ)) := by
  classical
  let f := fun m : ℕ => F*m
  have hinj : Set.InjOn f ↑(Icc 1 U) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hF h
  rw [← Finset.sum_image (f := fun x : ℕ => kernelWeight N (α*x)) hinj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernelWeight_nonneg ..)
  intro x hx
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (mem_Icc.mp hm).2))

private theorem rational_sum {r F : ℕ} (hr : 1 ≤ r) (hF : 0 < F) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N q a : ℕ} {P α : ℝ}, 0 < N → 1 ≤ P → (N:ℝ) ≤ P →
      0 < q → a.Coprime q → |(q:ℝ)*α-a| ≤ 1/q →
      (∑ m ∈ Icc 1 (N^r), kernelWeight N (α*((F*m:ℕ):ℝ))) ≤
        C*P^η*(P^r+q+P^(r+1)/q) := by
  obtain ⟨A,hA,hlog⟩ := log2_loss hη
  let D := (F:ℝ)+1
  refine ⟨D+2*(D+1)*A+14*(D+1),by dsimp [D]; positivity,?_⟩
  intro N q a P α hN hP hNP hq hcop ha
  let R := F*N^r+1
  let X := P^r
  let Z := X+(q:ℝ)+P^(r+1)/q
  let T := P^η
  have hp := zero_lt_one.trans_le hP
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hX : 1 ≤ X := one_le_pow₀ hP
  have hXP : P ≤ X := by simpa [X] using pow_le_pow_right₀ hP hr
  have hT : 1 ≤ T := Real.one_le_rpow hP hη.le
  have hR : (R:ℝ) ≤ D*X := by
    dsimp [R,D,X]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hNP r) (Nat.cast_nonneg F : (0:ℝ) ≤ F)]
  have hposfrac : 0 ≤ P^(r+1)/(q:ℝ) := by positivity
  have hXZ : X ≤ Z := by dsimp [Z]; linarith
  have hqZ : (q:ℝ) ≤ Z := by dsimp [Z]; linarith
  have hfrac : P^(r+1)/q ≤ Z := by dsimp [Z]; linarith
  have hZ : 0 ≤ Z := zero_le_one.trans (hX.trans hXZ)
  have hZT : Z ≤ T*Z := by simpa using mul_le_mul_of_nonneg_right hT hZ
  have hRZ := hR.trans (mul_le_mul_of_nonneg_left hXZ hD)
  have hRq : (R:ℝ)*N/q ≤ D*Z := by
    calc _ ≤ D*X*P/q := by gcongr
      _ = D*(P^(r+1)/q) := by dsimp [X]; rw [pow_succ]; ring
      _ ≤ D*Z := mul_le_mul_of_nonneg_left hfrac hD
  have hNZ := hNP.trans (hXP.trans hXZ)
  have hx := kernel_sum hq hN hcop ha R
  apply ((multiples_sum hF (N^r) α).trans hx).trans
  calc (R:ℝ)+(R/q+1)*(2*q*((N.log2:ℝ)+1)+14*N) =
        R+2*(R+q)*((N.log2:ℝ)+1)+14*((R:ℝ)*N/q+N) := by field_simp; ring
    _ ≤ D*(T*Z)+2*((D+1)*Z)*(A*T)+14*((D+1)*(T*Z)) := by
      have hb : (R:ℝ)+q ≤ (D+1)*Z := by nlinarith
      have hc : (R:ℝ)*N/q+N ≤ (D+1)*Z := by nlinarith
      have hD1 : 0 ≤ D+1 := by linarith
      have hA1 := hlog N P hP hNP
      gcongr
      · exact hRZ.trans (mul_le_mul_of_nonneg_left hZT hD)
      · exact hc.trans (mul_le_mul_of_nonneg_left hZT hD1)
    _ = _ := by dsimp only [T,Z,X]; ring

/-- All zero-shift and divisor multiplicities have been absorbed. -/
theorem diffTotal_rational {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N q a : ℕ} {P α : ℝ}, 0 < N → 1 ≤ P → (N:ℝ) ≤ P →
      0 < q → a.Coprime q → |(q:ℝ)*α-a| ≤ 1/q →
      diffTotal N α r N (powerPolynomial (r+1)) ≤ C*P^ε*(P^r+q+P^(r+1)/q) := by
  let θ := ε/((r:ℝ)+1)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨A,hA,hdiv⟩ := divisor_epsilon_bound r hθ
  obtain ⟨B,hB,hsum⟩ := rational_sum hr (Nat.factorial_pos (r+1)) hθ
  refine ⟨(r:ℝ)+A*B,by positivity,?_⟩
  intro N q a P α hN hP hNP hq hcop ha
  let w := fun m : ℕ => kernelWeight N (α*(((r+1).factorial*m:ℕ):ℝ))
  let Z := P^r+(q:ℝ)+P^(r+1)/q
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hXZ : P^r ≤ Z := by dsimp [Z]; linarith [show 0 ≤ P^(r+1)/(q:ℝ) by positivity]
  have hE : 1 ≤ P^ε := Real.one_le_rpow hP hε.le
  let D := A*P^((r:ℝ)*θ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmul (m : ℕ) (hm : m ∈ Icc 1 (N^r)) : (#m.divisors:ℝ)^r ≤ D := by
    have hmp : (m:ℝ) ≤ P^r :=
      (by exact_mod_cast (mem_Icc.mp hm).2 : (m:ℝ) ≤ (N:ℝ)^r).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg N) hNP r)
    apply (hdiv m (mem_Icc.mp hm).1).trans
    dsimp [D]
    rw [Real.rpow_natCast_mul hp.le]
    gcongr
  have hb : (∑ m ∈ Icc 1 (N^r), ((#m.divisors:ℝ)^r)*w m) ≤ D*(B*P^θ*Z) := by
    calc _ ≤ ∑ m ∈ Icc 1 (N^r), D*w m := sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (hmul m hm) (kernelWeight_nonneg ..)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum hN hP hNP hq hcop ha) hD
  have hz : ((r*N^(r-1):ℕ):ℝ)*N ≤ (r:ℝ)*Z := by
    push_cast
    rw [mul_assoc,← pow_succ, Nat.sub_add_cancel hr]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg N) hNP r).trans hXZ) (Nat.cast_nonneg _)
  have he : (r:ℝ)*θ+θ = ε := by dsimp [θ]; field_simp
  have hDprod : D*(B*P^θ*Z) = (A*B)*(P^ε*Z) := by
    dsimp [D]
    rw [← he,Real.rpow_add hp]
    ring
  apply (differenced_linear_bound r N α).trans
  apply (sum_by_product r N hN w (fun _ => kernelWeight_nonneg ..) (kernelWeight_le_height ..)).trans
  rw [hDprod] at hb
  have h0 : (r:ℝ)*Z ≤ r*(P^ε*Z) := by gcongr; simpa using mul_le_mul_of_nonneg_right hE hZ
  calc _ ≤ (r:ℝ)*(P^ε*Z)+(A*B)*(P^ε*Z) := add_le_add (hz.trans h0) hb
    _ = _ := by dsimp only [Z]; ring

theorem differenced_weyl_bound {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N q a : ℕ} {P α : ℝ}, 0 < N → 1 ≤ P → (N:ℝ) ≤ P →
      0 < q → a.Coprime q → |(q:ℝ)*α-a| ≤ 1/q →
      ‖weylSum (r+1) N α‖^(2^r) ≤ C*P^(((2^r:ℕ):ℝ)+ε)*(1/q+1/P+(q:ℝ)/P^(r+1)) := by
  obtain ⟨B,hB,hs⟩ := diffTotal_rational hr hε
  let A := (diffConstant r:ℝ)+1
  refine ⟨A*B,by dsimp [A]; positivity,?_⟩
  intro N q a P α hN hP hNP hq hcop ha
  let u := 2^r
  let v := u-r-1
  let Z := P^r+(q:ℝ)+P^(r+1)/q
  have hp := zero_lt_one.trans_le hP
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have huv : v+(r+1) = u := by
    have hru : r+1 ≤ u := Nat.lt_two_pow_self
    dsimp [v]; omega
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have halg : P^v*Z = P^u*(1/q+1/P+(q:ℝ)/P^(r+1)) := by
    dsimp only [Z]
    rw [show P^u = P^v*P^(r+1) by rw [← pow_add,huv],pow_succ P r]
    field_simp
    <;> ring
  have hw := repeated_difference N α r N (powerPolynomial (r+1)) (le_refl _)
  rw [power_phaseSum] at hw
  apply hw.trans
  have hbase : (diffConstant r:ℝ)*(N:ℝ)^v ≤ A*P^v :=
    mul_le_mul (by dsimp [A]; linarith) (pow_le_pow_left₀ (Nat.cast_nonneg N) hNP v) (by positivity) hA
  calc _ ≤ (A*P^v)*(B*P^ε*Z) := mul_le_mul_of_nonneg_left (hs hN hP hNP hq hcop ha) (by positivity)
            |> fun h => h.trans (mul_le_mul_of_nonneg_right hbase (by positivity))
    _ = (A*B)*(P^v*Z)*P^ε := by ring
    _ = _ := by
      rw [halg,Real.rpow_add hp,Real.rpow_natCast]
      dsimp only [u]; ring

end BLWaring.Weyl

namespace BLWaring

/-- The classical rational form of Weyl's inequality derived from the
finite polynomial sum, uniformly in numerator, denominator and real height. -/
theorem rationalWeylBound_proved {k : ℕ} (hk : 2 ≤ k) : RationalWeylBound k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr : 1 ≤ r := by omega
  let u := 2^r
  let θ := 1/(u:ℝ)
  have hu : (0:ℝ) < u := by dsimp [u]; positivity
  have hθ : 0 < θ := div_pos one_pos hu
  intro ε hε
  obtain ⟨A,hA,hb⟩ := Weyl.differenced_weyl_bound hr (mul_pos hε hu)
  refine ⟨A^θ,(Real.rpow_pos_of_pos hA _).le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with P hP
  intro α q a hq _ hcop ha
  have hN : 0 < ⌊P⌋₊ := Nat.le_floor (by simpa using hP)
  have hp := zero_lt_one.trans_le hP
  let Z := 1/(q:ℝ)+1/P+(q:ℝ)/P^(r+1)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have h := hb hN hP (Nat.floor_le hp.le) hq hcop ha
  have h' := Real.rpow_le_rpow (by positivity : 0 ≤ ‖weylSum (r+1) ⌊P⌋₊ α‖^u) h hθ.le
  have huθ : (u:ℝ)*θ = 1 := by dsimp [θ]; field_simp
  have he : ((u:ℝ)+ε*u)*θ = 1+ε := by dsimp [θ]; field_simp
  change ‖weylSum (r+1) ⌊P⌋₊ α‖ ≤ A^θ*P^(1+ε)*Z^(1/(2:ℝ)^(r+1-1))
  have haθ : 1/(2:ℝ)^(r+1-1) = θ := by simp [θ,u]
  rw [haθ]
  change (‖weylSum (r+1) ⌊P⌋₊ α‖^u)^θ ≤ (A*P^((u:ℝ)+ε*u)*Z)^θ at h'
  rwa [← Real.rpow_natCast_mul (norm_nonneg _),huθ,Real.rpow_one,
      Real.mul_rpow (by positivity) hZ,Real.mul_rpow hA.le (by positivity),← Real.rpow_mul hp.le,he] at h'

/-- The minor-arc exponent appearing in the paper, with no analytic hypothesis. -/
theorem weylMinor_proved {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    WeylMinorEstimate k δ (δ/(2:ℝ)^k) :=
  weylMinor_of_rationalBound (by omega) (rationalWeylBound_proved hk) δ hδ hδ1

end BLWaring

end UnitWeylBound

-- BLWaring.ModelLower
section UnitModelLower
/-!
# Positivity after the major-arc replacement

A uniform lower bound for the explicit finite complete-sum model transfers
to the exact major-arc integral whenever 3δ < 1.
-/

open Filter MeasureTheory
namespace BLWaring

def ModelLowerEstimate (k s : ℕ) (δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, let P := targetHeight k n
    c*P^((s:ℝ)-k) ≤ (∫ α in majorArcs k δ P, majorModel k δ P α^s*phase (-(n:ℤ)) α).re

theorem majorLower_of_model {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) {δ : ℝ} (hδ : δ < 1/3)
    (h : ModelLowerEstimate k s δ) : MajorLowerEstimate k s δ := by
  obtain ⟨c,hc,hm⟩ := h
  let t := s-1
  have ht : t+1 = s := by dsimp [t]; omega
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hexp : 0 < 1-3*δ := by linarith
  let A := 12*((t:ℝ)+1)*(1+2*Real.pi)
  have hH := targetHeight_tendsto hk
  have hsep := arcs_eventually_separate k δ (by linarith)
  have hsmall := (tendsto_rpow_atTop hexp |>.comp hH).eventually (eventually_ge_atTop (A/(c/2)))
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hm,hsmall,hH.eventually (eventually_ge_atTop 1),hH.eventually hsep] with n hm hsml hP hsep
  let P := targetHeight k n
  change 1 ≤ P at hP
  change A/(c/2) ≤ P^(1-3*δ) at hsml
  have hp : 0 < P := by linarith
  let f := ∫ α in majorArcs k δ P, weylSum k ⌊P⌋₊ α^s*phase (-(n:ℤ)) α
  let g := ∫ α in majorArcs k δ P, majorModel k δ P α^s*phase (-(n:ℤ)) α
  have hmaj := majorArc_replacement k t n δ P hP hsep
  rw [ht] at hmaj
  change ‖f-g‖ ≤ A*P^((t:ℝ)+3*δ-k) at hmaj
  have ht' : (t:ℝ)+1 = s := by exact_mod_cast ht
  have hpow : (t:ℝ)+3*δ-k = ((s:ℝ)-k)-(1-3*δ) := by linarith
  rw [hpow, Real.rpow_sub hp] at hmaj
  have herr : A*(P^((s:ℝ)-k)/P^(1-3*δ)) ≤ c/2*P^((s:ℝ)-k) := by
    rw [← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    have hm1 := (div_le_iff₀ (half_pos hc)).mp hsml
    nlinarith [mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hp.le ((s:ℝ)-k))]
  have hre := (Complex.abs_re_le_norm (f-g)).trans (hmaj.trans herr)
  change c*P^((s:ℝ)-k) ≤ g.re at hm
  change c/2*P^((s:ℝ)-k) ≤ f.re
  rw [Complex.sub_re,abs_le] at hre
  linarith [hre.1]

end BLWaring

end UnitModelLower

-- BLWaring.PrimitiveThreshold
section UnitPrimitiveThreshold
/-!
# The primitive threshold Γ₀(k) and formula (5.1)

Primitive solubility is monotone under padding by zero. At powers of two
the matching local lower bound follows by reducing a primitive
representation of zero modulo four times the exponent.
-/

open Finset

namespace BLWaring

/-- Least width of primitive solubility for all p-adic targets and primes. -/
noncomputable def primitiveWidth (k : ℕ) : ℕ := sInf {s | PrimitiveLocal k s}

theorem primitiveLocal_mono {k r s : ℕ} (hk : 0 < k) (hrs : r ≤ s) (hr : PrimitiveLocal k r) :
    PrimitiveLocal k s := by
  induction s,hrs using Nat.le_induction with
  | base => exact hr
  | succ s _ ih =>
    intro p hp n
    obtain ⟨x,hx,j,hj⟩ := ih p hp n
    refine ⟨Fin.cons 0 x,by simpa [Fin.sum_univ_succ,zero_pow hk.ne'] using hx,j.succ,by simpa using hj⟩

theorem primitiveLocal_four_mul {k : ℕ} (hk : 0 < k) : PrimitiveLocal k (4*k) :=
  Local.all_prime_widths hk (by omega) (Nat.mul_le_mul_left _ (Nat.ordProj_le 2 hk.ne'))

theorem primitiveWidth_attained {k : ℕ} (hk : 0 < k) : PrimitiveLocal k (primitiveWidth k) :=
  Nat.sInf_mem (s := {s | PrimitiveLocal k s}) ⟨_,primitiveLocal_four_mul hk⟩

theorem primitiveWidth_nonpower {k : ℕ} (hk : 0 < k) (hn : ¬ IsPowerOfTwo k) :
    primitiveWidth k ≤ 2*k := Nat.sInf_le (s := {s | PrimitiveLocal k s}) (primitiveLocal_nonpower hk hn)

theorem primitive_two_power_lower {τ s : ℕ} (hτ : 2 ≤ τ) (h : PrimitiveAt 2 (2^τ) s) :
    4*2^τ ≤ s := by
  classical
  let m := 2^(τ+2)
  have hm : m = 4*2^τ := by dsimp [m]; rw [pow_add]; ring
  let ρ := PadicInt.toZModPow (p := 2) (τ+2)
  obtain ⟨x,hx,j,hj⟩ := h 0
  let z := fun i => ρ (x i)
  have hu : IsUnit (((z j).val:ℕ) : ZMod m) := by
    simpa only [ZMod.natCast_zmod_val] using (hj.map ρ : IsUnit (z j))
  have hjodd : Odd (z j).val := Nat.coprime_two_right.mp
    ((Nat.coprime_pow_right_iff (by omega : 0 < τ+2) _ 2).mp ((ZMod.isUnit_iff_coprime _ _).mp hu))
  let S := (univ : Finset (Fin s)).filter fun i => Odd (z i).val
  have hSpos : 0 < #S := Finset.card_pos.mpr ⟨j,by simpa [S] using hjodd⟩
  have hmod (i : Fin s) : z i ^ 2^τ = if Odd (z i).val then 1 else 0 := by
    calc z i ^ 2^τ = ((((z i).val^2^τ : ℕ) : ZMod m)) := by simp
      _ = (((z i).val^2^τ % m : ℕ) : ZMod m) := (ZMod.natCast_mod ..).symm
      _ = _ := by dsimp only [m]; rw [pow_two_pow_mod _ _ hτ]; split_ifs <;> simp
  have he := congrArg ρ hx
  change ρ (∑ i, x i ^ 2^τ) = ρ 0 at he
  rw [map_sum,map_zero] at he
  simp only [map_pow] at he
  have hs : (#S : ZMod m) = 0 := by
    change (∑ i, z i ^ 2^τ) = 0 at he
    simpa only [hmod,Finset.sum_boole,S] using he
  rw [ZMod.natCast_eq_zero_iff] at hs
  have hle : #S ≤ s := by simpa [S] using (Finset.card_filter_le univ (fun i => Odd (z i).val))
  exact hm ▸ (Nat.le_of_dvd hSpos hs).trans hle

theorem primitiveWidth_two_power {τ : ℕ} (hτ : 2 ≤ τ) : primitiveWidth (2^τ) = 4*2^τ := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {s | PrimitiveLocal (2^τ) s}) (primitiveLocal_four_mul (by positivity))
  · exact primitive_two_power_lower hτ (primitiveWidth_attained (by positivity : 0 < 2^τ) 2 inferInstance)

/-- The exact max bound (5.1) from the critical mean and the classical estimates. -/
theorem G_le_max_primitiveWidth {k : ℕ} (hk : 0 < k) (hK : HypothesisKstar k) (harcs : ClassicalArcEstimates k) :
    G k ≤ max (2*k+1) (primitiveWidth k) := by
  apply G_le_of_width
  apply circleMethod_of_arcEstimates hk harcs _ (by omega) hK
  exact primitiveLocal_mono hk (le_max_right ..) (primitiveWidth_attained hk)

end BLWaring

end UnitPrimitiveThreshold

-- BLWaring.AnalyticReduction
section UnitAnalyticReduction
/-!
# The remaining major-arc model input in §5

Dirichlet approximation and Weyl's inequality supply the minor-arc saving.
The primitive local widths and the replacement of the major-arc integrand
are also available to the final conditional deduction.
-/

namespace BLWaring

theorem arcEstimates_of_model {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/3)
    (hm : ∀ s : ℕ, 2*k < s → PrimitiveLocal k s → ModelLowerEstimate k s δ) :
    ClassicalArcEstimates k :=
  ⟨δ,δ/(2:ℝ)^k,hδ,hδ',by positivity,weylMinor_proved hk hδ (by linarith),
    fun s hs hl => majorLower_of_model (by omega) (by omega) hδ' (hm s hs hl)⟩

theorem waring_from_charts_and_model {k : ℕ} (hk : 3 ≤ k)
    (hgeo : ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/3)
    (hm : ∀ s : ℕ, 2*k < s → PrimitiveLocal k s → ModelLowerEstimate k s δ) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) :=
  waring_from_charts_and_arcs hk hgeo (arcEstimates_of_model (by omega) hδ hδ' hm)

/-- For an individual summand count the geometric input is needed only
at the displayed auxiliary degree. -/
theorem waring_from_fixed_chart_and_model {k s d : ℕ} (hk : 3 ≤ k) (hs : 2*k < s) (hd : 2 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/3)
    (hgap : 2/(d:ℝ) < ((s-2*k:ℕ):ℝ)*(δ/(2:ℝ)^k))
    (hgeo : DiagonalChartInput k d) (hm : ModelLowerEstimate k s δ) : WaringAtMost k s :=
  waring_of_one_chart hk hs hd hgap hgeo (weylMinor_proved (by omega) hδ (by linarith))
    (majorLower_of_model (by omega) (by omega) hδ' hm)

end BLWaring

end UnitAnalyticReduction

-- BLWaring.ClassicalWaring
section UnitClassicalWaring
/-!
# The classical consequences of the critical moment

All local, major-arc and minor-arc estimates in the deduction of (5.1) are
proved. The upper bounds follow from Hypothesis K* alone. The geometric chart
premise is the remaining project input in the route from weak Bombieri–Lang.
-/

open Filter MeasureTheory
namespace BLWaring

theorem targetHeight_identity {k : ℕ} (hk : 0 < k) (n : ℕ) : targetHeight k n ^ k = (n:ℝ) := by
  simpa [targetHeight,one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n) hk.ne'

theorem majorModel_at_height {k s : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ' : δ < 1/3) :
    ∀ᶠ n : ℕ in atTop, let P := targetHeight k n
      (∫ α in majorArcs k δ P, majorModel k δ P α^s*phase (-(n:ℤ)) α) =
        ((P^((s:ℝ)-k):ℝ):ℂ)*separatedModel k s n (P^δ) := by
  have hH := targetHeight_tendsto (show 0 < k by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  filter_upwards [hH.eventually (eventually_ge_atTop 1),
    hH.eventually (arcs_eventually_separate k δ (by linarith))] with n hP hsep
  exact majorModel_exact (n:ℤ) (lt_of_lt_of_le zero_lt_one hP)
    (by simpa using targetHeight_identity (by omega : 0 < k) n) hsep
    (Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith))

theorem modelLower_proved {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hloc : PrimitiveLocal k s)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/3) : ModelLowerEstimate k s δ := by
  obtain ⟨C,hC,hS⟩ := Complete.singularSeries_positive hk hs hloc
  obtain ⟨hJ,hJi⟩ := singularIntegral_positive (by omega : 1 ≤ k) hs.le
  let c := C*(singularIntegral k s).re
  have hc : 0 < c := mul_pos hC hJ
  let Y := fun n : ℕ => targetHeight k n ^ δ
  have hy : Tendsto Y atTop atTop := (tendsto_rpow_atTop hδ).comp (targetHeight_tendsto (by omega))
  have herr := separatedModel_error hk hs (fun n : ℕ => (n:ℤ)) Y hy
  have hre := (Complex.continuous_re.continuousAt.tendsto.comp herr).eventually
    (lt_mem_nhds (show -(c/2) < (0:ℂ).re by change -(c/2) < 0; linarith))
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hre,majorModel_at_height (s := s) hk hδ'] with n hn he
  let P := targetHeight k n
  change c/2*P^((s:ℝ)-k) ≤ _
  rw [he,Complex.re_ofReal_mul]
  have hS' := (hS n).1
  change -(c/2) < (separatedModel k s n (Y n)-singularSeries k s n*singularIntegral k s).re at hn
  rw [Complex.sub_re,Complex.mul_re,hJi,mul_zero,sub_zero] at hn
  have hmdl : c/2 ≤ (separatedModel k s n (Y n)).re := by
    have hb : c ≤ (singularSeries k s n).re*(singularIntegral k s).re :=
      mul_le_mul_of_nonneg_right hS' hJ.le
    linarith
  rw [mul_comm (c/2)]
  exact mul_le_mul_of_nonneg_left hmdl (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) _)

/-- The analytic implication in §5, with no extra analytic assumption. -/
theorem classicalArcEstimates_proved {k : ℕ} (hk : 2 ≤ k) : ClassicalArcEstimates k :=
  arcEstimates_of_model hk (δ := 1/4) (by norm_num) (by norm_num)
    (fun _ hs hl => modelLower_proved hk hs hl (by norm_num) (by norm_num))

theorem classical_5_1 {k : ℕ} (hk : 2 ≤ k) (hK : HypothesisKstar k) :
    G k ≤ max (2*k+1) (primitiveWidth k) :=
  G_le_max_primitiveWidth (by omega) hK (classicalArcEstimates_proved hk)

theorem waring_of_Kstar {k : ℕ} (hk : 3 ≤ k) (hK : HypothesisKstar k) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) :=
  waring_bounds hk hK (circleMethod_of_arcEstimates (by omega) (classicalArcEstimates_proved (by omega)))
    (localWidths_proved hk)

theorem waring_of_charts {k : ℕ} (hk : 3 ≤ k) (hgeom : ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) :
    (¬ IsPowerOfTwo k → G k ≤ 2*k+1) ∧ (IsPowerOfTwo k → G k = 4*k) :=
  waring_of_Kstar hk (hypothesisKstar_of_charts hk hgeom)

theorem waring_fixed_chart {k s d : ℕ} (hk : 3 ≤ k) (hs : 2*k < s) (hd : 2 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/3) (hgap : 2/(d:ℝ) < ((s-2*k:ℕ):ℝ)*(δ/(2:ℝ)^k))
    (hgeom : DiagonalChartInput k d) (hloc : PrimitiveLocal k s) : WaringAtMost k s :=
  waring_from_fixed_chart_and_model hk hs hd hδ hδ' hgap hgeom (modelLower_proved (by omega) hs hloc hδ hδ')

theorem waring_small_of_charts (hgeom : ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) :
    G 5 ≤ 11 ∧ G 6 ≤ 13 ∧ G 7 ≤ 15 ∧ G 8 = 32 :=
  small_waring_bounds fun k hk => waring_of_charts hk (hgeom k hk)

theorem waring_limsup_of_charts (hgeom : ∀ k : ℕ, 3 ≤ k → ∀ d : ℕ, 2 ≤ d → DiagonalChartInput k d) :
    limsup (fun k : ℕ => (G k:ℝ)/k) atTop = 4 :=
  waring_limsup fun k hk => waring_of_charts hk (hgeom k hk)

end BLWaring

end UnitClassicalWaring

-- BLWaring.RepresentationAsymptotic
section UnitRepresentationAsymptotic
/-! # The full circle-method main term under Hypothesis K*

Both arc errors tend to zero after division by the main scale. The result
allows an arbitrary sequence of integer targets, with its varying singular
series. No primitive-solubility assumption is required for this asymptotic
identity.
-/

open Filter MeasureTheory Set Finset
open scoped Topology
namespace BLWaring

noncomputable def representationCount (k s n : ℕ) : ℕ :=
  #{x ∈ liftBox s ⌊targetHeight k n⌋₊ | ∑ i, x i^k = (n:ℤ)}

private theorem negligible_saving {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {C m e : ℝ} (he : 0 < e)
    (f : ℕ → ℂ) (h : ∀ᶠ n in atTop, ‖f n‖ ≤ C * (P n)^(m-e)) :
    Tendsto (fun n => f n/((P n ^ m : ℝ):ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hub : Tendsto (fun n => C / (P n)^e) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop he).comp hP)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hub
  filter_upwards [h,hP.eventually (eventually_gt_atTop 0)] with n hn hp
  have hm := Real.rpow_pos_of_pos hp m
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  rw [Real.rpow_sub hp] at hn
  apply (div_le_iff₀ hm).mpr
  exact hn.trans_eq (by ring)

private noncomputable def majorExact (k s : ℕ) (δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in majorArcs k δ (targetHeight k n), weylSum k ⌊targetHeight k n⌋₊ α ^ s * phase (-(n:ℤ)) α

private noncomputable def minorExact (k s : ℕ) (δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in minorArcs k δ (targetHeight k n), weylSum k ⌊targetHeight k n⌋₊ α ^ s * phase (-(n:ℤ)) α

private noncomputable def majorApproximation (k s : ℕ) (δ : ℝ) (n : ℕ) : ℂ :=
  ∫ α in majorArcs k δ (targetHeight k n), majorModel k δ (targetHeight k n) α^s * phase (-(n:ℤ)) α

private theorem representation_split (k s : ℕ) (δ : ℝ) (n : ℕ) :
    (representationCount k s n : ℂ) = majorExact k s δ n + minorExact k s δ n := by
  let P := targetHeight k n
  let f := fun α => weylSum k ⌊P⌋₊ α^s * phase (-(n:ℤ)) α
  have hi : IntegrableOn f (Ioc 0 1) := (show Continuous f by dsimp [f]; fun_prop).integrableOn_Ioc
  calc _ = ∫ α in Ioc 0 1, f α := by
          rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
          exact (integral_weyl_coefficient ..).symm
       _ = _ := by
          change _ = (∫ α in majorArcs k δ P, f α) + (∫ α in Ioc 0 1 \ majorArcs k δ P, f α)
          rw [setIntegral_sdiff (measurable_majorArcs k δ P) hi (fun _ h => h.1)]
          abel

theorem minor_normalized_tendsto {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hK : HypothesisKstar k)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun n => minorExact k s δ n / ((targetHeight k n ^ ((s:ℝ)-k) : ℝ):ℂ)) atTop (𝓝 0) := by
  let σ := δ/(2:ℝ)^k
  let t := s-2*k
  have ht : 0 < (t:ℝ) := by exact_mod_cast (by dsimp [t]; omega : 0<t)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let η := (t:ℝ)*σ/2
  have hη : 0 < η := half_pos (mul_pos ht hσ)
  obtain ⟨A,_,hM⟩ := moment_epsilon_of_Kstar (by omega) hK η hη
  obtain ⟨B,hB,hW⟩ := weylMinor_proved hk hδ hδ1
  have hHt := targetHeight_tendsto (by omega : 0 < k)
  apply negligible_saving hHt (C := B^t*A) (e := (t:ℝ)*σ-η) (by dsimp [η]; linarith [mul_pos ht hσ])
  filter_upwards [hHt.eventually (eventually_ge_atTop 1),hHt.eventually hW] with n hP hw
  let P := targetHeight k n
  have H := minor_arc_exponent k t n P σ η A B hP hB _ (measurable_minorArcs k δ P)
    (fun _ h => h.1) hw (hM P hP)
  have ht' : 2*k+t = s := by dsimp [t]; omega
  have hc : (2:ℝ)*k+t = s := by exact_mod_cast ht'
  simpa only [P,minorExact,ht',show (k:ℝ)+t = s-k by linarith] using H

theorem major_error_normalized {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    {δ : ℝ} (hδ : δ < 1/3) :
    Tendsto (fun n => (majorExact k s δ n-majorApproximation k s δ n) /
      ((targetHeight k n ^ ((s:ℝ)-k) : ℝ):ℂ)) atTop (𝓝 0) := by
  let t := s-1
  have ht : t+1 = s := by dsimp [t]; omega
  have ht' : (t:ℝ)+1 = s := by exact_mod_cast ht
  have hHt := targetHeight_tendsto (by omega : 0 < k)
  apply negligible_saving hHt (C := 12*((t:ℝ)+1)*(1+2*Real.pi)) (e := 1-3*δ) (by linarith)
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  filter_upwards [hHt.eventually (eventually_ge_atTop 1),
    hHt.eventually (arcs_eventually_separate k δ (by linarith))] with n hP hsep
  simpa only [majorExact,majorApproximation,ht,show (t:ℝ)+3*δ-k = (s:ℝ)-k-(1-3*δ) by linarith] using
    majorArc_replacement k t n δ (targetHeight k n) hP hsep

theorem representation_asymptotic {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hK : HypothesisKstar k) :
    Tendsto (fun n : ℕ => (representationCount k s n : ℂ) / (((n:ℝ)^((s:ℝ)/k-1):ℝ):ℂ)
      - singularSeries k s n * singularIntegral k s) atTop (𝓝 0) := by
  let δ : ℝ := 1/4
  let hHt := targetHeight_tendsto (by omega : 0 < k)
  let Y := fun n : ℕ => targetHeight k n ^ δ
  have hy : Tendsto Y atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp hHt
  have hmaj := major_error_normalized (k := k) (s := s) (δ := δ) (by omega) (by omega) (by norm_num [δ])
  have hmin := minor_normalized_tendsto hk hs hK (δ := δ) (by norm_num [δ]) (by norm_num [δ])
  have hsep := separatedModel_error hk hs (fun n : ℕ => (n:ℤ)) Y hy
  have hsum := (hmaj.add hmin).add hsep
  rw [zero_add,zero_add] at hsum
  apply hsum.congr'
  filter_upwards [majorModel_at_height (k := k) (s := s) (δ := δ) hk (by norm_num [δ]),
    hHt.eventually (eventually_gt_atTop 0)] with n he hp
  let T := targetHeight k n ^ ((s:ℝ)-k)
  have hT : (T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne'
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hscale : T = (n:ℝ)^((s:ℝ)/k-1) := by
    dsimp [T,targetHeight]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  change (majorExact k s δ n-majorApproximation k s δ n)/(T:ℂ) + minorExact k s δ n/(T:ℂ) +
    (separatedModel k s n (Y n)-singularSeries k s n*singularIntegral k s) = _
  change majorApproximation k s δ n = (T:ℂ)*separatedModel k s n (Y n) at he
  rw [← hscale,representation_split k s δ,he]
  field_simp
  <;> ring

theorem moment_of_one_chart {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) (h : DiagonalChartInput k d) :
    ∃ C : ℕ, ∀ P : ℝ, 1 ≤ P → (Mk k ⌊P⌋₊ : ℝ) ≤ C * P^((k:ℝ)+2/d) := by
  have hdk := hd.trans (Nat.le_mul_of_pos_right d (by omega : 0 < k))
  exact moment_from_uniform k d (d*k-2) (by omega) (Nat.sub_add_cancel hdk) h.signed

theorem eighth_energies (h₂ : DiagonalChartInput 8 2) (h₃ : DiagonalChartInput 8 3) :
    (∃ C : ℕ, ∀ X : ℝ, 1 ≤ X → (Ek 8 ⌊X⌋₊ : ℝ) ≤ C * X^(9/8:ℝ)) ∧
    (∃ C : ℕ, ∀ X : ℝ, 1 ≤ X → (Ek 8 ⌊X⌋₊ : ℝ) ≤ C * X^(13/12:ℝ)) := by
  constructor
  · convert energy_from_uniform (k := 8) (d := 2) (D := 14) (by decide) (by decide) (by decide) h₂.signed using 6 <;> norm_num
  · convert energy_from_uniform (k := 8) (d := 3) (D := 22) (by decide) (by decide) (by decide) h₃.signed using 6 <;> norm_num

theorem waring_small_of_Kstar (h₅ : HypothesisKstar 5) (h₆ : HypothesisKstar 6)
    (h₇ : HypothesisKstar 7) (h₈ : HypothesisKstar 8) :
    G 5 ≤ 11 ∧ G 6 ≤ 13 ∧ G 7 ≤ 15 ∧ G 8 = 32 :=
  ⟨(waring_of_Kstar (by decide) h₅).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
   (waring_of_Kstar (by decide) h₆).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
   (waring_of_Kstar (by decide) h₇).1 (not_pow_two_between (m := 2) (by decide) (by decide)),
   (waring_of_Kstar (by decide) h₈).2 ⟨3,by decide⟩⟩

theorem waring_limsup_of_Kstar (h : ∀ k : ℕ, 3 ≤ k → HypothesisKstar k) :
    limsup (fun k : ℕ => (G k:ℝ)/k) atTop = 4 :=
  waring_limsup fun k hk => waring_of_Kstar hk (h k hk)

end BLWaring

end UnitRepresentationAsymptotic

-- BLWaring.GammaAsymptotic
section UnitGammaAsymptotic
/-! # The Gamma normalization of the archimedean factor in §5

Fourier inversion identifies the continuous inverse transform with the
convolution density on (0,1). Its left limit at 1 gives the value at the
boundary, even when an individual one-variable density has a jump.
-/

open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace BLWaring
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

theorem singularIntegral_gamma {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k ≤ s) :
    singularIntegral k s = ((Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k):ℝ):ℂ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let a : ℝ := 1/k
  have ha : 0 < a := by dsimp [a]; positivity
  let f := convolutionDensity a l
  let v := fun β : ℝ => oscillatoryIntegral k β 1 ^ (l+1)
  have hV : Integrable v := by
    apply ((realKernel_integrable hk hs).norm).mono' (by dsimp [v]; fun_prop)
    exact ae_of_all _ fun β => by simp [v,realKernel]
  have hF (β : ℝ) : 𝓕 f β = v (-β) := convolutionDensity_fourier (by omega) l β
  have hF' : (fun β : ℝ => 𝓕 f (-β)) = v := by funext x; rw [hF,neg_neg]
  have hI : Integrable (𝓕 f) := by
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hV).congr
      (ae_of_all _ fun β => (hF β).symm)
  have hInv : 𝓕⁻ (𝓕 f) = 𝓕 v := by rw [Real.fourierInv_eq_fourier_comp_neg,hF']
  let g := fun t : ℝ => ((densityCoefficient a l*t^((l+1:ℕ)*a-1):ℝ):ℂ)
  have hnon : 0 ≤ ((l+1:ℕ):ℝ)*a - 1 := by
    have hk' : 0 < (k:ℝ) := by positivity
    have hsk : (k:ℝ) ≤ ((l+1:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ l+1)
    dsimp [a]; rw [← div_eq_mul_one_div]; linarith [(one_le_div hk').mpr hsk]
  have hg : Continuous g := by
    dsimp [g]; exact Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hnon))
  have hv : Continuous (𝓕 v) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hV
  have hei : EqOn f g (Ioo 0 1) := fun t ht => convolutionDensity_on_unit ha l ht
  have he : EqOn (𝓕 v) g (Ioo 0 1) := by
    intro t ht
    have hfg : f =ᶠ[𝓝 t] g := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hei
    rw [← hInv,(convolutionDensity_integrable ha l).fourierInv_fourier_eq hI
      (hg.continuousAt.congr_of_eventuallyEq hfg)]
    exact hei ht
  have e := he.closure hv hg
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at e
  have h1 := e (show (1:ℝ) ∈ Icc 0 1 by simp)
  rw [fourier_character] at h1
  have hre : (∫ x : ℝ, character (-(x*1))*v x) = singularIntegral k (l+1) := by
    apply integral_congr_ae (ae_of_all _ fun x => by simp [v,realKernel,mul_comm])
  rw [hre] at h1
  convert h1 using 1
  simp [g,densityCoefficient,a,div_eq_mul_inv]

theorem representation_asymptotic_gamma {k s : ℕ} (hk : 2 ≤ k) (hs : 2*k < s) (hK : HypothesisKstar k) :
    Tendsto (fun n : ℕ => (representationCount k s n : ℂ) / (((n:ℝ)^((s:ℝ)/k-1):ℝ):ℂ)
      - singularSeries k s n * ((Real.Gamma (1+1/(k:ℝ))^s / Real.Gamma ((s:ℝ)/k):ℝ):ℂ)) atTop (𝓝 0) := by
  simpa only [singularIntegral_gamma (by omega : 1 ≤ k) hs.le] using representation_asymptotic hk hs hK

end BLWaring

end UnitGammaAsymptotic
