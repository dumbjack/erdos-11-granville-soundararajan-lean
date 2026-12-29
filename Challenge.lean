module

public import Mathlib

/-!
# Erdős Problem 11: Granville–Soundararajan Theorem on Non-Wieferich Primes

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/2f51450d7bfe7d2ba47bfe75ca6436bc1f14fd51/FormalConjectures/ErdosProblems/11.lean

*Reference:*
- [erdosproblems.com/11](https://www.erdosproblems.com/11)
- [GrSo98] Granville, A. and Soundararajan, K., *A Binary Additive Problem of Erdős and
  the Order of $2$ mod $p^2$*. The Ramanujan Journal (1998), 283-298.
-/

@[expose] public section

namespace Erdos11

/--
Suppose that every odd $n > 1$ is the sum of a squarefree number and a power of 2. Then the set of
primes $p$ such that $2^p \not\equiv 2 \pmod{p^2}$ (the non-Wieferich primes) is infinite.
This follows from Theorem 1 in [GrSo98].
-/
theorem erdos_11.variants.granville_soundararajan
    (H : ∀ (n : ℕ), Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite := by
  sorry

end Erdos11
