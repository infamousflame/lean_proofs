def IsPrime (n : Nat) : Prop :=
  1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem dvd_factorial {p : Nat} (hp : 0 < p) : ∀ {n : Nat}, p ≤ n → p ∣ factorial n
  | 0, hle => by omega
  | n + 1, hle => by
    rw [factorial]
    if h : p = n + 1 then
      rw [h]
      exact ⟨factorial n, rfl⟩
    else
      have h_le' : p ≤ n := by omega
      have h_prev : p ∣ factorial n := dvd_factorial hp h_le'
      exact Nat.dvd_trans h_prev ⟨n + 1, Nat.mul_comm (n + 1) (factorial n)⟩

theorem le_one_of_mul_eq_mul_succ {p : Nat} : ∀ {a b : Nat}, p * a = p * b + 1 → p ≤ 1
  | 0, _, h => by
    rw [Nat.mul_zero] at h
    omega
  | a + 1, 0, h => by
    rw [Nat.mul_succ, Nat.mul_zero] at h
    omega
  | a + 1, b + 1, h => by
    rw [Nat.mul_succ, Nat.mul_succ] at h
    have h' : p * a = p * b + 1 := by omega
    exact le_one_of_mul_eq_mul_succ h'

theorem exists_prime_factor (n : Nat) (h1 : 1 < n) : ∃ k, IsPrime k ∧ k ∣ n := by
  cases Classical.em (IsPrime n) with
  | inl hprime =>
    exact ⟨n, hprime, Nat.dvd_refl n⟩
  | inr hnotprime =>
    have h_exists : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by
      apply Classical.byContradiction
      intro h_none
      apply hnotprime
      refine ⟨h1, ?_⟩
      intro k hk1 hkn hk_dvd
      exact h_none ⟨k, hk1, hkn, hk_dvd⟩
    have ⟨k, hk1, hkn, hk_dvd⟩ := h_exists
    have ⟨p, hp_prime, hp_dvd_k⟩ := exists_prime_factor k hk1
    exact ⟨p, hp_prime, Nat.dvd_trans hp_dvd_k hk_dvd⟩
termination_by n

theorem infinitude_of_primes : ∀ n, ∃ p > n, IsPrime p := by
  intro n
  have h : 1 < factorial n + 1 := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [factorial, Nat.succ_mul]
      omega
  have ⟨p, hp_prime, hp_dvd⟩ := exists_prime_factor (factorial n + 1) h
  refine ⟨p, ?_, hp_prime⟩
  have h_not_le : ¬ p ≤ n := by
    intro h_le
    have hp_gt_one : 1 < p := hp_prime.1
    have hp_pos : 0 < p := by omega
    have hp_dvd_fact : p ∣ factorial n := dvd_factorial hp_pos h_le
    have ⟨x, hx⟩ := hp_dvd_fact
    have ⟨y, hy⟩ := hp_dvd
    have h_eq : p * y = p * x + 1 := by rw [← hy, hx]
    have hp_le_one : p ≤ 1 := le_one_of_mul_eq_mul_succ h_eq
    omega
  omega
