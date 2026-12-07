-- Copyright (c) 2026 Matthew Schuster (research@MatthewSchuster.com)
-- SPDX-License-Identifier: MIT
-- CollatzAffine.lean
-- Formalization of Lemma 2.1 and Affine Parity Invariance (Schuster)

/-- Single Collatz step C(n) using propositional equality for omega -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- s-th iterate C^s(n) -/
def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | s + 1, n => collatzIter s (collatzStep n)

/-- Section 2 (1): Every positive even integer drops in 1 step -/
theorem even_drops_in_one (n : Nat) (hn : 0 < n) (heven : n % 2 = 0) :
    collatzIter 1 n < n := by
  simp only [collatzIter, collatzStep]
  split <;> omega

/-- Section 2 (2): Every n ≡ 1 (mod 4) with n > 1 drops in 3 steps -/
theorem one_mod_four_drops_in_three (q : Nat) (hq : 0 < q) :
    collatzIter 3 (4 * q + 1) < 4 * q + 1 := by
  have h1 : collatzStep (4 * q + 1) = 12 * q + 4 := by
    simp only [collatzStep]; split <;> omega
  have h2 : collatzStep (12 * q + 4) = 6 * q + 2 := by
    simp only [collatzStep]; split <;> omega
  have h3 : collatzStep (6 * q + 2) = 3 * q + 1 := by
    simp only [collatzStep]; split <;> omega
  simp only [collatzIter, h1, h2, h3]
  omega

/-- Lemma 2.1 (Part 1): Any positive integer w > 1 that does not drop
    within 3 steps must satisfy w ≡ 3 (mod 4) -/
theorem minimal_root_mod_four (w : Nat) (hw : 1 < w)
    (h1 : ¬ collatzIter 1 w < w)
    (h3 : ¬ collatzIter 3 w < w) :
    w % 4 = 3 := by
  have hmod : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  rcases hmod with h0 | h1_mod | h2 | h3_mod
  · exfalso; apply h1; exact even_drops_in_one w (by omega) (by omega)
  · exfalso; apply h3
    have hw_eq : w = 4 * (w / 4) + 1 := by omega
    rw [hw_eq]
    exact one_mod_four_drops_in_three (w / 4) (by omega)
  · exfalso; apply h1; exact even_drops_in_one w (by omega) (by omega)
  · exact h3_mod

/-- Lemma 2.1 (Part 2): Every w = 4q + 3 opens with parity vector (1, 0, 1, 0)
    and reaches 9q + 8 after 4 steps -/
theorem three_mod_four_prefix (q : Nat) :
    collatzIter 4 (4 * q + 3) = 9 * q + 8 := by
  have s1 : collatzStep (4 * q + 3) = 12 * q + 10 := by
    simp only [collatzStep]; split <;> omega
  have s2 : collatzStep (12 * q + 10) = 6 * q + 5 := by
    simp only [collatzStep]; split <;> omega
  have s3 : collatzStep (6 * q + 5) = 18 * q + 16 := by
    simp only [collatzStep]; split <;> omega
  have s4 : collatzStep (18 * q + 16) = 9 * q + 8 := by
    simp only [collatzStep]; split <;> omega
  simp only [collatzIter, s1, s2, s3, s4]

/-- Inductive characterization of a trajectory from w using j odd steps and k even steps -/
inductive ParityPath : Nat → Nat → Nat → Prop where
  | nil (w : Nat) : ParityPath w 0 0
  | even {w j k : Nat} (heven : w % 2 = 0) (rest : ParityPath (collatzStep w) j k) :
      ParityPath w j (k + 1)
  | odd {w j k : Nat} (hodd : w % 2 = 1) (hk : 1 ≤ k) (rest : ParityPath (collatzStep w) j k) :
      ParityPath w (j + 1) k

/-- Helper: iterate shifting C^(s+1)(n) = C^s(C(n)) -/
theorem collatzIter_succ (s n : Nat) :
    collatzIter (s + 1) n = collatzIter s (collatzStep n) := rfl

/-- Core inductive invariance: if z = w + 3^a * 2^k * δ along a ParityPath w j k,
    then C^(j+k)(z) = C^(j+k)(w) + 3^(a+j) * δ -/
theorem affine_shift_invariance {w j k : Nat} (hpath : ParityPath w j k) :
    ∀ (a delta : Nat),
      collatzIter (j + k) (w + (3 ^ a) * (2 ^ k) * delta) =
      collatzIter (j + k) w + (3 ^ (a + j)) * delta := by
  induction hpath with
  | nil w =>
    intro a delta
    simp [collatzIter, Nat.add_zero, Nat.pow_zero]
  | @even w j k heven rest ih =>
    intro a delta
    have h_eq : w + 3 ^ a * 2 ^ (k + 1) * delta = w + 2 * (3 ^ a * 2 ^ k * delta) := by
      rw [Nat.pow_succ]
      congr 1
      ac_rfl
    have h_step : collatzStep (w + 3 ^ a * 2 ^ (k + 1) * delta) =
                  collatzStep w + 3 ^ a * 2 ^ k * delta := by
      rw [h_eq]
      simp only [collatzStep]
      split <;> omega
    have h_idx : j + (k + 1) = (j + k) + 1 := by omega
    rw [h_idx, collatzIter_succ, collatzIter_succ, h_step]
    exact ih a delta
  | @odd w j k hodd hk rest ih =>
    intro a delta
    have h_even_diff : (3 ^ a * 2 ^ k * delta) % 2 = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        have h_mul : 3 ^ a * 2 ^ (k' + 1) * delta = 2 * (3 ^ a * 2 ^ k' * delta) := by
          rw [Nat.pow_succ]; ac_rfl
        omega
    have h_step : collatzStep (w + 3 ^ a * 2 ^ k * delta) =
                  collatzStep w + 3 ^ (a + 1) * 2 ^ k * delta := by
      have h_pow : 3 ^ (a + 1) * 2 ^ k * delta = 3 * (3 ^ a * 2 ^ k * delta) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [h_pow]
      simp only [collatzStep]
      split <;> split <;> omega
    have h_idx : (j + 1) + k = (j + k) + 1 := by omega
    have h_exp : a + (j + 1) = (a + 1) + j := by omega
    rw [h_idx, collatzIter_succ, collatzIter_succ, h_step, h_exp]
    exact ih (a + 1) delta

/-- Theorem 2.2 (Linear Glide Reduction):
    For w < 2^k, b = 2^k - w, d = 3^j - C^(j+k)(w), and x ≥ 1,
    C^(j+k)(2^k * x - b) = 3^j * x - d -/
theorem linear_glide_reduction {w j k : Nat} (hpath : ParityPath w j k)
    (hw : w < 2 ^ k) (hdrop : collatzIter (j + k) w ≤ 3 ^ j)
    (x : Nat) (hx : 1 ≤ x) :
    collatzIter (j + k) (2 ^ k * x - (2 ^ k - w)) =
    3 ^ j * x - (3 ^ j - collatzIter (j + k) w) := by
  have h1 : 2 ^ k * x = 2 ^ k * (x - 1) + 2 ^ k := by
    calc 2 ^ k * x = 2 ^ k * ((x - 1) + 1) := by congr 1; omega
      _ = 2 ^ k * (x - 1) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
  have hz : 2 ^ k * x - (2 ^ k - w) = w + (3 ^ 0) * (2 ^ k) * (x - 1) := by
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  rw [hz, affine_shift_invariance hpath 0 (x - 1)]
  simp only [Nat.zero_add]
  have h3 : 3 ^ j * x = 3 ^ j * (x - 1) + 3 ^ j := by
    calc 3 ^ j * x = 3 ^ j * ((x - 1) + 1) := by congr 1; omega
      _ = 3 ^ j * (x - 1) + 3 ^ j := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- General Drop Theorem (Theorem 3.1, Part 3):
    If 3^j < 2^k and w drops at step j + k (collatzIter (j + k) w < w)
    with f = collatzIter (j + k) w ≤ 3^j (so d = 3^j - f ≥ 0),
    then z = 2^k * x - (2^k - w) drops at step j + k for EVERY x ≥ 1 -/
theorem linear_glide_drops {w j k : Nat} (hpath : ParityPath w j k)
    (hw : w < 2 ^ k) (hslope : 3 ^ j < 2 ^ k)
    (hdrop_w : collatzIter (j + k) w < w)
    (hle : collatzIter (j + k) w ≤ 3 ^ j)
    (x : Nat) (hx : 1 ≤ x) :
    collatzIter (j + k) (2 ^ k * x - (2 ^ k - w)) < 2 ^ k * x - (2 ^ k - w) := by
  rw [linear_glide_reduction hpath hw hle x hx]
  have h1 : 2 ^ k * x = 2 ^ k * (x - 1) + 2 ^ k := by
    calc 2 ^ k * x = 2 ^ k * ((x - 1) + 1) := by congr 1; omega
      _ = 2 ^ k * (x - 1) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : 3 ^ j * x = 3 ^ j * (x - 1) + 3 ^ j := by
    calc 3 ^ j * x = 3 ^ j * ((x - 1) + 1) := by congr 1; omega
      _ = 3 ^ j * (x - 1) + 3 ^ j := by rw [Nat.mul_add, Nat.mul_one]
  have hmul : 3 ^ j * (x - 1) ≤ 2 ^ k * (x - 1) :=
    Nat.mul_le_mul_right (x - 1) (by omega)
  omega

/-- General Certificate for w = 79 (all x ≥ 1, not just x = 17):
    Proves C^13(256*x - 177) < 256*x - 177 for every x ≥ 1 -/
theorem cert_w79_all_x (hpath : ParityPath 79 5 8) (x : Nat) (hx : 1 ≤ x) :
    collatzIter 13 (2 ^ 8 * x - (2 ^ 8 - 79)) < 2 ^ 8 * x - (2 ^ 8 - 79) := by
  exact linear_glide_drops hpath (by decide) (by decide) (by decide) (by decide) x hx

/-- Concrete Certificate 1 (Corollary 1.1, j = 5):
    Cyclic first-order differences of W_5 = {39, 79, 95, 123, 175, 199, 219} sum to 2^8 = 256 -/
theorem cert_j5_first_order_diff :
    (79 - 39) + (95 - 79) + (123 - 95) + (175 - 123) +
    (199 - 175) + (219 - 199) + ((39 + 256) - 219) = 2 ^ 8 := by
  decide

/-- Concrete Certificate 2 (Theorem 2.2, j = 5, k = 8, w = 79):
    Root w = 79 drops to 76 < 79 in 13 steps, and z = 256(17) - 177 = 4175
    maps linearly to 243(17) - 167 = 3964 < 4175 in 13 steps -/
theorem cert_w79_root : collatzIter 13 79 = 76 := by decide

theorem cert_z4175_affine :
    collatzIter 13 (2 ^ 8 * 17 - (2 ^ 8 - 79)) =
    3 ^ 5 * 17 - (3 ^ 5 - collatzIter 13 79) := by
  decide

