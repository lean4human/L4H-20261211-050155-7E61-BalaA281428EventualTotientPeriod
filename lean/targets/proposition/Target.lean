import Mathlib

def wishpool_target_prop : Prop :=
  let IsSourceSeries : PowerSeries ℚ → Prop := fun C =>
    let F : PowerSeries ℚ := PowerSeries.mk fun j =>
      match j with
      | 0 => 0
      | k + 1 => PowerSeries.coeff k (C ^ 4) / (k + 1 : ℚ)
    PowerSeries.constantCoeff C = 1 ∧
      C = PowerSeries.C (1 / 2 : ℚ) *
        ((PowerSeries.exp ℚ).subst F + (PowerSeries.exp ℚ).subst (-F))
  (∃ C : PowerSeries ℚ, IsSourceSeries C) ∧
    ∀ C : PowerSeries ℚ, IsSourceSeries C →
      ∃ a : ℕ → ℤ,
        (∀ n : ℕ, (a n : ℚ) = ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) C) ∧
        ∀ N : ℕ, 0 < N → (2 ∣ N ∨ 3 ∣ N) →
          ∃ n₀ T : ℕ, 0 < T ∧ T ∣ Nat.totient N ∧
            ∀ n : ℕ, n₀ ≤ n → (N : ℤ) ∣ (a (n + T) - a n)
