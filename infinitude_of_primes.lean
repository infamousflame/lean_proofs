import Mathlib

def IsPrime (n : Nat) := 1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

theorem exists_prime_factor : ∀ n, 1 < n → ∃ k, IsPrime k ∧ k ∣ n := by
  intro n h1
  by_cases hprime : IsPrime n
  · exact ⟨n, hprime, Nat.dvd_refl n⟩
  · unfold IsPrime at hprime
    push Not at hprime
    obtain ⟨k, hk1, hkn, hk_dvd⟩ := hprime h1
    obtain ⟨p, hp_prime, hp_dvd_k⟩ := exists_prime_factor k hk1
    exact ⟨p, hp_prime, Nat.dvd_trans hp_dvd_k hk_dvd⟩

theorem infinitude_of_primes: ∀ n, ∃ p > n, IsPrime p := by
  intro n
  have h : 1 < n.factorial + 1
  induction n with
    | zero => decide
    | succ k ih =>
      rw [Nat.factorial, Nat.succ_mul]
      omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := exists_prime_factor (n.factorial + 1) h
  refine ⟨p, ?_, hp_prime⟩
  by_contra h_le
  push Not at h_le
  have hp_gt_one : 1 < p := hp_prime.1
  have hp_dvd_fact : p ∣ n.factorial := Nat.dvd_factorial (by omega) h_le
  rw [Nat.dvd_add_right hp_dvd_fact] at hp_dvd
  have hp_le_one : p ≤ 1 := Nat.le_of_dvd (by omega) hp_dvd
  omega
