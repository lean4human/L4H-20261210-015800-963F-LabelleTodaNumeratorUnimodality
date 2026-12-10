-- trureturing-ref: 127a4c4469f9961df7d842b65d95551a569210a7
import Target
import D5.S0.Certificates.Combinatorics.TodaSpecializationUnimodalityRefutation

open scoped BigOperators
open D5.S0.Certificates.Combinatorics.TodaSpecializationUnimodalityRefutation

private def labelleTodaDatum {r : ℕ} (D : CartanDatum r) : LabelleToda.CartanDatum r where
  cartan := D.cartan
  gram := D.gram
  d := D.d
  cartan_diagonal := D.cartan_diagonal
  cartan_off_diagonal := D.cartan_off_diagonal
  cartan_zero := D.cartan_zero
  gram_symmetric := D.gram_symmetric
  d_positive := D.d_positive
  short_normalization := D.short_normalization
  finite_type := D.finite_type
  normalized := D.normalized
  symmetrizes := D.symmetrizes
  gram_even := D.gram_even

/-- Both recursions use the same height, Gram form and Pochhammer factors. -/
private theorem labelleTodaJ_eq {r : ℕ} (D : CartanDatum r) (α : Fin r → ℕ) :
    LabelleToda.J (labelleTodaDatum D) α = J D α := by
  classical
  refine (measure (fun γ : Fin r → ℕ => ∑ i, γ i)).wf.induction α ?_
  intro γ ih
  by_cases hγ : γ = 0
  · rw [LabelleToda.J, J] <;> simp only [if_pos hγ]
  · rw [LabelleToda.J, J] <;> simp only [if_neg hγ]
    all_goals
      refine congrArg₂ (fun x y : RatFunc ℚ => x * y) rfl ?_
      refine Finset.sum_congr rfl ?_
      intro β _
      by_cases hβ : β ≤ γ ∧ β ≠ γ
      · have hlt : (∑ i, β i) < ∑ i, γ i := by
          apply Finset.sum_lt_sum
          · intro i _
            exact hβ.1 i
          · obtain ⟨i, hi⟩ : ∃ i, β i ≠ γ i := by
              by_contra heq
              push Not at heq
              exact hβ.2 (funext heq)
            exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hβ.1 i) hi⟩
        simp only [dif_pos hβ, ih β hlt] <;> rfl
      · simp only [dif_neg hβ]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.Combinatorics.TodaSpecializationUnimodalityRefutation.result
  intro r D α
  obtain ⟨p, hp, hunimodal⟩ := h r (labelleTodaDatum D) α
  rw [labelleTodaJ_eq D α] at hp
  exact ⟨p, hp, hunimodal⟩
