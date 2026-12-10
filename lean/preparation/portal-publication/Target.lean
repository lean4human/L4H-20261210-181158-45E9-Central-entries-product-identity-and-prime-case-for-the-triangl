import Mathlib

-- note.tex, Corollary (product): X(n,k) = (n+1-k)^2 k / gcd(n+1-k,k)^3
-- for 1 <= k <= n (natural subtraction exact there; quotient exact).
def X322550 (n k : ℕ) : ℕ := (n + 1 - k) ^ 2 * k / (Nat.gcd (n + 1 - k) k) ^ 3

-- A119619: B(N) = prod_{k=1}^{N} k / gcd(k,N), as a real number.
noncomputable def B119619 (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 N, ((k : ℝ) / (Nat.gcd k N : ℝ))

def wishpool_target_prop : Prop :=
  (∀ m : ℕ, 1 ≤ m → X322550 (2 * m - 1) m = 1) ∧
  (∀ n : ℕ, 1 ≤ n →
    ∏ k ∈ Finset.Icc 1 n, ((X322550 n k : ℝ) ^ ((1 : ℝ) / 3)) = B119619 (n + 1)) ∧
  (∀ p : ℕ, p.Prime → B119619 p = ((p - 1).factorial : ℝ))
