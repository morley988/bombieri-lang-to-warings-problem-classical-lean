import Consequences
open Finset Filter MeasureTheory Set
open scoped Interval
namespace BLWaring
def PositivePowers (k s n : ℕ) : Prop :=
  ∃ x : Fin s → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i ^ k = n
private theorem positive_roots_of_arcs {k s n N : ℕ} (A : Set ℝ)
    (hA : MeasurableSet A) (hsub : A ⊆ Ioc 0 1)
    (h : ‖∫ α in Ioc 0 1 \ A, weylSum k N α ^ s * phase (-(n:ℤ)) α‖ <
       (∫ α in A, weylSum k N α ^ s * phase (-(n:ℤ)) α).re) : PositivePowers k s n := by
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
  refine ⟨fun i => (x i).toNat, ?_, ?_⟩
  · intro i
    have hl := (mem_liftBox.mp hbox i).1
    change 0 < (x i).toNat
    omega
  apply Int.ofNat_inj.mp
  push_cast
  convert hsum using 2 with i
  have hl := (mem_liftBox.mp hbox i).1
  simp [Int.toNat_of_nonneg (by omega : 0 ≤ x i)]

/-- At a single summand count it suffices to prove one moment estimate
whose exponent loss is strictly less than the available minor-arc saving. -/
theorem positive_of_fixed_moment {k s : ℕ} (hk : 1 ≤ k) (hs : 2*k < s)
    {δ σ η A : ℝ} (hgap : η < ((s-2*k:ℕ):ℝ)*σ)
    (hWeyl : WeylMinorEstimate k δ σ) (hMaj : MajorLowerEstimate k s δ)
    (hM : ∀ P : ℝ, 1 ≤ P → (Mk k ⌊P⌋₊:ℝ) ≤ A*P^((k:ℝ)+η)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, PositivePowers k s n := by
  obtain ⟨B,hB,hW⟩ := hWeyl
  obtain ⟨c,hc,hmajor⟩ := hMaj
  let t := s-2*k
  have hst : 2*k+t = s := by dsimp [t]; omega
  have hHt := targetHeight_tendsto hk
  have hlarge := (tendsto_rpow_atTop (sub_pos.mpr hgap) |>.comp hHt).eventually (eventually_gt_atTop (B^t*A/c))
  have hevent : ∀ᶠ n : ℕ in atTop, PositivePowers k s n := by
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
    apply positive_roots_of_arcs (majorArcs k δ P) (measurable_majorArcs k δ P) (fun _ h => h.1)
    apply lt_of_le_of_lt hbnd (lt_of_lt_of_le ?_ hmaj)
    have hmul := (div_lt_iff₀ hc).mp hsmall
    rw [Real.rpow_sub hPpos, mul_div_assoc', div_lt_iff₀ (Real.rpow_pos_of_pos hPpos _)]
    nlinarith [mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hPpos ((s:ℝ)-k))]
  exact eventually_atTop.mp hevent

theorem positive_of_arcs {k : ℕ} (hk : 1 ≤ k) (harcs : ClassicalArcEstimates k) :
    ∀ s : ℕ, 2*k < s → HypothesisKstar k → PrimitiveLocal k s →
      ∃ N : ℕ, ∀ n ≥ N, PositivePowers k s n := by
  obtain ⟨δ,σ,_,_,hσ,hW,hMaj⟩ := harcs
  intro s hs hK hlocal
  let t := s-2*k
  have ht : (0:ℝ) < t := by exact_mod_cast (by dsimp [t]; omega : 0<t)
  let η := (t:ℝ)*σ/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A,hA,hM⟩ := moment_epsilon_of_Kstar hk hK η hη
  apply positive_of_fixed_moment hk hs (η := η) _ hW (hMaj s hs hlocal) hM
  change (t:ℝ)*σ/2 < t*σ
  linarith [mul_pos ht hσ]

end BLWaring
