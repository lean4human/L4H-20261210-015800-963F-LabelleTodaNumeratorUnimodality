import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators Polynomial

structure LabelleToda.CartanDatum (r : ℕ) where
  cartan : Matrix (Fin r) (Fin r) ℤ
  gram : Matrix (Fin r) (Fin r) ℤ
  d : Fin r → ℕ
  cartan_diagonal : ∀ i, cartan i i = 2
  cartan_off_diagonal : ∀ i j, i ≠ j → cartan i j ≤ 0
  cartan_zero : ∀ i j, cartan i j = 0 ↔ cartan j i = 0
  gram_symmetric : ∀ i j, gram i j = gram j i
  d_positive : ∀ i, 0 < d i
  short_normalization : ∀ i, ∃ j,
    (SimpleGraph.fromRel (fun i j => cartan i j ≠ 0)).Reachable i j ∧ d j = 1
  finite_type : ∀ x : Fin r → ℚ, x ≠ 0 →
    0 < ∑ i, ∑ j, x i * (gram i j : ℚ) * x j
  normalized : ∀ i, gram i i = 2 * (d i : ℤ)
  symmetrizes : ∀ i j, gram i j = (d i : ℤ) * cartan i j
  gram_even : ∀ β : Fin r → ℤ, Even (∑ i, ∑ j, β i * gram i j * β j)

private def LabelleToda.height {r : ℕ} (α : Fin r → ℕ) : ℕ := ∑ i, α i

noncomputable def LabelleToda.qFactor {r : ℕ} (D : LabelleToda.CartanDatum r) (α : Fin r → ℕ) : RatFunc ℚ :=
  ∏ i, ∏ j ∈ Finset.range (α i), (1 - RatFunc.X ^ (D.d i * (j + 1)))

/-- The integer half supplied by evenness of the integral Gram quadratic form. -/
noncomputable def LabelleToda.quad {r : ℕ} (D : LabelleToda.CartanDatum r) (α : Fin r → ℕ) : ℤ :=
  (∑ i, ∑ j, (α i : ℤ) * (α j : ℤ) * D.gram i j) / 2

/-- Definition 1.1, with the self-term moved to the left for nonzero α. -/
noncomputable def LabelleToda.J {r : ℕ} (D : LabelleToda.CartanDatum r) (α : Fin r → ℕ) : RatFunc ℚ :=
  by
    classical
    exact if α = 0 then 1 else
      (1 - RatFunc.X ^ LabelleToda.quad D α)⁻¹ *
      ∑ β ∈ Fintype.piFinset (fun i => Finset.range (α i + 1)),
        if h : β ≤ α ∧ β ≠ α then
          RatFunc.X ^ LabelleToda.quad D β / LabelleToda.qFactor D (α - β) * LabelleToda.J D β
        else 0
termination_by LabelleToda.height α
decreasing_by
  unfold LabelleToda.height
  apply Finset.sum_lt_sum
  · intro i _hi
    exact h.1 i
  · have hn : ∃ i, β i ≠ α i := by
      by_contra hn
      push Not at hn
      exact h.2 (funext hn)
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h.1 i) hi⟩

def LabelleToda.Unimodal (p : ℚ[X]) : Prop :=
  ∃ m : ℕ, m ≤ p.natDegree ∧
    (∀ i, i < m → p.coeff i ≤ p.coeff (i + 1)) ∧
    ∀ i, m ≤ i → i < p.natDegree → p.coeff (i + 1) ≤ p.coeff i

/-- Labelle, arXiv:2502.10655v3, Conjecture 7.3, p. 21. -/
def wishpool_target_prop : Prop :=
  ∀ (r : ℕ) (D : LabelleToda.CartanDatum r) (α : Fin r → ℕ),
    ∃ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p = LabelleToda.qFactor D α ^ 2 * LabelleToda.J D α ∧
      LabelleToda.Unimodal p
