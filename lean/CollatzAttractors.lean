-- Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
-- SPDX-License-Identifier: MIT
import Mathlib.Data.Nat.GCD.Basic

/-
  CollatzAttractors.lean
  Machine-checked verification of the Odd-Integer Attractor Fiber Generator
  A(n, m + 1) = (4^(m + 1) * (3n - 1) - 2) / 6 = (2^(2m + 1) * (3n - 1) - 1) / 3.
-/

/-- The odd-integer attractor fiber generator A(n, m) for n ≥ 1, m ≥ 1. -/
def attractor (n m : Nat) : Nat :=
  (4 ^ m * (3 * n - 1) - 2) / 6

/-- Helper: 4^m % 3 = 1 for all m : Nat. -/
theorem four_pow_mod_three (m : Nat) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- Helper: 2 divides 4^(m + 1) for all m : Nat. -/
theorem two_dvd_four_pow_succ (m : Nat) : 2 ∣ 4 ^ (m + 1) := by
  rw [Nat.pow_succ]
  exact ⟨4 ^ m * 2, by omega⟩

/-- Divisibility: 6 divides 4^(m + 1) * (3n - 1) - 2 for all n ≥ 1, m : Nat. -/
theorem attractor_six_dvd {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    6 ∣ (4 ^ (m + 1) * (3 * n - 1) - 2) := by
  have h4mod : 4 ^ (m + 1) % 3 = 1 := four_pow_mod_three (m + 1)
  let q3 := 4 ^ (m + 1) / 3
  have h4eq : 4 ^ (m + 1) = 3 * q3 + 1 := by
    change 4 ^ (m + 1) = 3 * (4 ^ (m + 1) / 3) + 1
    omega
  obtain ⟨q2, hq2⟩ := two_dvd_four_pow_succ m
  have hq2pos : 1 ≤ q2 := by
    have : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have h3dvd : 3 ∣ (4 ^ (m + 1) * (3 * n - 1) - 2) := by
    refine ⟨q3 * (3 * n - 1) + (n - 1), ?_⟩
    rw [h4eq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have h2dvd : 2 ∣ (4 ^ (m + 1) * (3 * n - 1) - 2) := by
    refine ⟨q2 * (3 * n - 1) - 1, ?_⟩
    rw [hq2, Nat.mul_assoc]
    have hprod : 1 ≤ q2 * (3 * n - 1) := Nat.mul_pos hq2pos (by omega)
    omega
  have hcop : Nat.Coprime 2 3 := by decide
  simpa using hcop.mul_dvd_of_dvd_of_dvd h2dvd h3dvd

/-- Single-step algebraic identity: 3 * A(n, m + 1) + 1 = 2^(2m + 1) * (3n - 1). -/
theorem attractor_step_identity {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    3 * attractor n (m + 1) + 1 = 2 ^ (2 * m + 1) * (3 * n - 1) := by
  unfold attractor
  obtain ⟨k, hk⟩ := attractor_six_dvd hn m
  have hdiv : (4 ^ (m + 1) * (3 * n - 1) - 2) / 6 = k := by
    rw [hk, Nat.mul_div_cancel_left k (by omega)]
  have h4 : (4 : Nat) = 2 ^ 2 := by decide
  have hexp : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hpow : 4 ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
    calc 4 ^ (m + 1) = (2 ^ 2) ^ (m + 1) := by rw [← h4]
      _ = 2 ^ (2 * (m + 1)) := (Nat.pow_mul 2 2 (m + 1)).symm
      _ = 2 ^ ((2 * m + 1) + 1) := by rw [hexp]
      _ = 2 ^ (2 * m + 1) * 2 := Nat.pow_succ 2 (2 * m + 1)
      _ = 2 * 2 ^ (2 * m + 1) := Nat.mul_comm _ 2
  rw [hpow, Nat.mul_assoc] at hk
  rw [hdiv]
  have hpos : 1 ≤ 2 ^ (2 * m + 1) * (3 * n - 1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  omega

/-- Every attractor A(n, m + 1) is odd for n ≥ 1, m : Nat. -/
theorem attractor_odd {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    attractor n (m + 1) % 2 = 1 := by
  have hid := attractor_step_identity hn m
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_assoc] at hid
  omega

/-- Column recurrence: A(n, m + 2) = 4 * A(n, m + 1) + 1 for n ≥ 1, m : Nat. -/
theorem attractor_recurrence {n : Nat} (hn : 1 ≤ n) (m : Nat) :
    attractor n (m + 2) = 4 * attractor n (m + 1) + 1 := by
  have hid1 := attractor_step_identity hn m
  have hid2 := attractor_step_identity hn (m + 1)
  have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  have h4 : 2 ^ 2 = 4 := by decide
  rw [hexp, Nat.pow_add, h4] at hid2
  have hid2' : 3 * attractor n (m + 2) + 1 = 4 * (2 ^ (2 * m + 1) * (3 * n - 1)) := by
    calc 3 * attractor n (m + 2) + 1
      _ = (2 ^ (2 * m + 1) * 4) * (3 * n - 1) := hid2
      _ = (4 * 2 ^ (2 * m + 1)) * (3 * n - 1) := by rw [Nat.mul_comm (2 ^ (2 * m + 1)) 4]
      _ = 4 * (2 ^ (2 * m + 1) * (3 * n - 1)) := Nat.mul_assoc 4 _ _
  rw [← hid1] at hid2'
  omega

/-- Duplicate fiber law: A(4q + 3, m) = A(q + 1, m + 1), explaining why n % 4 ≠ 3. -/
theorem attractor_duplicate_law (q m : Nat) :
    attractor (4 * q + 3) m = attractor (q + 1) (m + 1) := by
  unfold attractor
  have h1 : 3 * (4 * q + 3) - 1 = 4 * (3 * (q + 1) - 1) := by omega
  rw [h1, ← Nat.mul_assoc, ← Nat.pow_succ]

