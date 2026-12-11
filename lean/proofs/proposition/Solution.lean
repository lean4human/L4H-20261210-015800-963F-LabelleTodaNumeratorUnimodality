import Target

/-!
Disproof of Labelle's unimodality conjecture for the Toda numerators.

Take type `C₂`: Cartan matrix `[[2, -2], [-1, 2]]`, Gram matrix `[[2, -2], [-2, 4]]`, `d = (1, 2)`,
and `α = 2α₁ + 2α₂`. Unwinding the recursion for `J` over the nine `β ≤ α` gives
`qFactor(α)^2 · J(α) = 1 + X + 3X^2 + 2X^3 + 5X^4 + 2X^5 + 3X^6 + X^7 + X^8`.
The coefficients `1, 1, 3, 2, 5, …` rise, fall, then rise again, so this polynomial is not unimodal.

The datum, the computation and the Lean proof are adapted from
`D5.S0.Certificates.Combinatorics.TodaSpecializationUnimodalityRefutation` at
127a4c4469f9961df7d842b65d95551a569210a7 (the-omega-institute/trureturing, Apache License 2.0).
Changes: stated against this topic's frozen `LabelleToda` definitions, and the datum is renamed
`lt_c2`.
-/

open scoped BigOperators Polynomial
open LabelleToda

def lt_c2 : CartanDatum 2 where
  cartan := !![2, -2; -1, 2]
  gram := !![2, -2; -2, 4]
  d := ![1, 2]
  cartan_diagonal := by intro i; fin_cases i <;> norm_num
  cartan_off_diagonal := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  cartan_zero := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  gram_symmetric := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  d_positive := by intro i; fin_cases i <;> norm_num
  short_normalization := by
    intro i
    fin_cases i
    · exact ⟨0, SimpleGraph.Reachable.refl _, by rfl⟩
    · refine ⟨0, ?_, by rfl⟩
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.fromRel_adj]
      constructor
      · norm_num
      · left
        norm_num
  finite_type := by
    intro x hx
    have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hx
      funext i
      fin_cases i <;> simp_all
    norm_num [Fin.sum_univ_two]
    rcases h with hx | hy
    · by_cases hy0 : x 1 = 0
      · have hxy : x 0 - x 1 ≠ 0 := by simpa [hy0] using hx
        nlinarith [sq_pos_of_ne_zero hxy, sq_nonneg (x 1)]
      · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hy0]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero hy]
  normalized := by
    intro i
    fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  symmetrizes := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  gram_even := by
    intro β
    refine ⟨β 0 ^ 2 - 2 * β 0 * β 1 + 2 * β 1 ^ 2, ?_⟩
    norm_num [Fin.sum_univ_two]
    ring


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  have quad_c2 : ∀ α : Fin 2 → ℕ,
      quad lt_c2 α = (α 0 : ℤ) ^ 2 - 2 * (α 0 : ℤ) * (α 1 : ℤ) +
        2 * (α 1 : ℤ) ^ 2 := by
    intro α
    apply Int.ediv_eq_of_eq_mul_right (by norm_num : (2 : ℤ) ≠ 0)
    simp only [Fin.sum_univ_two]
    norm_num [lt_c2]
    ring
  have box_sum : ∀ (α : Fin 2 → ℕ) (f : (Fin 2 → ℕ) → RatFunc ℚ),
      (∑ β ∈ Fintype.piFinset (fun i => Finset.range (α i + 1)), f β) =
      ∑ a ∈ Finset.range (α 0 + 1), ∑ b ∈ Finset.range (α 1 + 1), f ![a, b] := by
    intro α f
    trans ∑ ab ∈ (Finset.range (α 0 + 1)).product (Finset.range (α 1 + 1)),
      f ![ab.1, ab.2]
    swap
    · exact Finset.sum_product _ _ (fun ab : ℕ × ℕ => f ![ab.1, ab.2])
    apply Finset.sum_bij (fun β _ => (β 0, β 1))
    · intro β hβ
      apply Finset.mem_product.mpr
      exact ⟨Fintype.mem_piFinset.mp hβ 0, Fintype.mem_piFinset.mp hβ 1⟩
    · intro β hβ γ hγ he
      funext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    · intro ab hab
      refine ⟨![ab.1, ab.2], ?_, ?_⟩
      · apply Fintype.mem_piFinset.mpr
        intro i
        fin_cases i
        · simpa using (Finset.mem_product.mp hab).1
        · simpa using (Finset.mem_product.mp hab).2
      · simp
    · intro β hβ
      congr 1
      funext i
      fin_cases i <;> simp
  have nz : ∀ k : ℕ, 0 < k → (1 - RatFunc.X ^ k : RatFunc ℚ) ≠ 0 := by
    intro k hk he
    have hp : (1 - Polynomial.X ^ k : ℚ[X]) = 0 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X, map_zero] using he
    have hx : (Polynomial.X : ℚ[X]) ^ k = 1 := (sub_eq_zero.mp hp).symm
    exact Polynomial.X_pow_sub_C_ne_zero hk (1 : ℚ)
      (by simp only [hx, Polynomial.C_1, sub_self])
  have nz1 : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
    simpa only [pow_one] using nz 1 (by decide)
  have factor_nz : ∀ α : Fin 2 → ℕ, qFactor lt_c2 α ≠ 0 := by
    intro α
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply nz
    exact Nat.mul_pos (lt_c2.d_positive i) (Nat.succ_pos j)
  have h00 : J lt_c2 ![0, 0] = 1 / qFactor lt_c2 ![0, 0] ^ 2 := by
    rw [J]
    have hz : (![0, 0] : Fin 2 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
    norm_num [qFactor, Fin.prod_univ_two, hz]
  have h10 : J lt_c2 ![1, 0] =
      (1) / qFactor lt_c2 ![1, 0] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ, h00]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
  have h01 : J lt_c2 ![0, 1] =
      (1) / qFactor lt_c2 ![0, 1] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ, h00, h10]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
  have h20 : J lt_c2 ![2, 0] =
      (1) / qFactor lt_c2 ![2, 0] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ, h00, h10, h01]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  have h11 : J lt_c2 ![1, 1] =
      (1 + RatFunc.X + RatFunc.X ^ 2) / qFactor lt_c2 ![1, 1] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ, h00, h10, h01, h20]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  have h02 : J lt_c2 ![0, 2] =
      (1) / qFactor lt_c2 ![0, 2] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ, h00, h10, h01, h20, h11]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  have h21 : J lt_c2 ![2, 1] =
      (1 + RatFunc.X + 3 * RatFunc.X ^ 2 + RatFunc.X ^ 3 + RatFunc.X ^ 4) / qFactor lt_c2 ![2, 1] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ,
      h00, h10, h01, h20, h11, h02]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  have h12 : J lt_c2 ![1, 2] =
      (1 + RatFunc.X + RatFunc.X ^ 2 + RatFunc.X ^ 3 + RatFunc.X ^ 4) / qFactor lt_c2 ![1, 2] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ,
      h00, h10, h01, h20, h11, h02, h21]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  have h22 : J lt_c2 ![2, 2] =
      (1 + RatFunc.X + 3 * RatFunc.X ^ 2 + 2 * RatFunc.X ^ 3 +
      5 * RatFunc.X ^ 4 + 2 * RatFunc.X ^ 5 + 3 * RatFunc.X ^ 6 +
      RatFunc.X ^ 7 + RatFunc.X ^ 8) / qFactor lt_c2 ![2, 2] ^ 2 := by
    rw [J]
    norm_num [box_sum, dite_eq_ite, Pi.le_def, Fin.forall_fin_two, Pi.sub_apply, Finset.sum_range_succ,
      h00, h10, h01, h20, h11, h02, h21, h12]
    simp only [quad_c2]
    norm_num [Finset.prod_range_succ, lt_c2, qFactor, Fin.prod_univ_two]
    field_simp [nz1, nz 2 (by decide), nz 4 (by decide),
      nz 5 (by decide), nz 8 (by decide)]
    ring
  let P : ℚ[X] :=
    1 + Polynomial.X + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      5 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 +
      Polynomial.X ^ 7 + Polynomial.X ^ 8
  have map_P : algebraMap ℚ[X] (RatFunc ℚ) P =
      1 + RatFunc.X + 3 * RatFunc.X ^ 2 + 2 * RatFunc.X ^ 3 +
      5 * RatFunc.X ^ 4 + 2 * RatFunc.X ^ 5 + 3 * RatFunc.X ^ 6 +
      RatFunc.X ^ 7 + RatFunc.X ^ 8 := by
    norm_num [P, RatFunc.algebraMap_X, map_ofNat]
  intro h
  obtain ⟨p, hp, m, hmdeg, hinc, hdec⟩ := h 2 lt_c2 ![2, 2]
  have hp_eq : p = P := by
    apply RatFunc.algebraMap_injective ℚ
    rw [hp, h22, ← map_P]
    field_simp [factor_nz ![2, 2]]
  rw [hp_eq] at hinc hdec
  have hdegree : 4 ≤ P.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    norm_num [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
  by_cases hm : m ≤ 2
  · have := hdec 3 (by omega) (by omega)
    norm_num [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow] at this
  · have := hinc 2 (by omega)
    norm_num [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow] at this

