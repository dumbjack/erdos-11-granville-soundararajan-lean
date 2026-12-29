# Erdős Problem 11: Granville–Soundararajan Theorem on Non-Wieferich Primes

## Overview & Original Problem
Erdős Problem 11 asks whether every odd integer $n > 1$ can be written as $n = k + 2^l$ where $k$ is squarefree and $l \ge 0$. In 1998, Granville and Soundararajan [GrSo98, Theorem 1] proved that an affirmative answer to this conjecture implies there are infinitely many non-Wieferich primes, i.e., primes $p$ satisfying $2^p \not\equiv 2 \pmod{p^2}$.

## Formalized Statement(s)
Target declaration adapted from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/2f51450d7bfe7d2ba47bfe75ca6436bc1f14fd51/FormalConjectures/ErdosProblems/11.lean) (commit `2f51450d7bfe7d2ba47bfe75ca6436bc1f14fd51`), with the `FormalConjecturesUtil` macro `type_of% erdos_11.variants.all_odd` expanded to its exact definitional type `∀ (n : ℕ), Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l`:
- `Erdos11.erdos_11.variants.granville_soundararajan`

- **Scope**: Complete formal proof of the Granville–Soundararajan implication (`0 sorry` in `Solution.lean`, using only `propext`, `Classical.choice`, and `Quot.sound`; `Challenge.lean` intentionally retains the `sorry` placeholder for Palomar Comparator statement verification).
- **Conditionality**: Unconditional proof of the conditional implication (`erdos_11.variants.all_odd → {p | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite`).

## Mathematical Sources & Existing Formalizations
- **Original Proof**: Andrew Granville and Kannan Soundararajan, *A Binary Additive Problem of Erdős and the Order of $2$ mod $p^2$*, The Ramanujan Journal **2** (1998), 283–298, DOI: `10.1023/A:1009798718358`, Theorem 1.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/11.lean` (commit `2f51450d7bfe7d2ba47bfe75ca6436bc1f14fd51`).
- **Existing Lean Formalizations**: None known for `Erdos11.erdos_11.variants.granville_soundararajan` at upstream commit `2f51450d7bfe7d2ba47bfe75ca6436bc1f14fd51`.

## Proof Strategy
The proof in `Solution.lean` is completely self-contained and elementary (requiring no Prime Number Theorem or complex analysis):
1. **Wieferich periods (`Section 1`)**: Assuming only finitely many non-Wieferich primes exist, every prime $p > P$ satisfies $2^{p-1} \equiv 1 \pmod{p^2}$. When $p \equiv \pm 1 \pmod 8$, quadratic reciprocity (`ZMod.exists_sq_eq_two_iff`) gives $2^{(p-1)/2} \equiv 1 \pmod p$, which lifts modulo $p^2$ to $2^{(p-1)/2} \equiv 1 \pmod{p^2}$. Thus $2^l \bmod p^2$ has period dividing $d(p) = (p-1)/2$ for $p \equiv \pm 1 \pmod 8$ and $d(p) = p - 1$ otherwise.
2. **Greedy pigeonhole sieve (`Section 2`)**: Over exponents $l \in [0, L)$ ($L = 8X$), iteratively choosing the heaviest residue class $a_p \bmod d(p)$ for each prime $p \in (P, X]$ leaves at most $R \le L \prod_{P < p \le X} (1 - 1/d(p))$ uncovered exponents.
3. **Elementary Chebyshev bounds (`Section 3`)**: Proves $\prod_{p \le X} p \le 4^X$ via $\binom{2m+1}{m} \le 4^m$ and $\pi(2X^2) \ge 2X$ for $X \ge 64$ via $\binom{2X^2}{X^2} \ge 4^{X^2}/(2X^2+1)$ and `Nat.pow_factorization_choose_le`.
4. **Elementary divergence of $\sum_{p \equiv \pm 1 (8)} 1/p$ (`Section 4`)**: Using the real quadratic character $\chi_8$ modulo 8, block positivity ($L(s, \chi_8) \ge 7/15$ for all $s > 1$ via the Mean Value Theorem), and finite Euler products over smooth numbers, proves $\sum_{p \equiv \pm 1 (8)} 1/p = \infty$. Combined with $\prod_{p \le X}(1 - 1/p) \le (\ln X)^{-1}$, this yields $\prod_{P < p \le X} (1 - 1/d(p)) < \frac{\ln 2}{24 \ln X}$ for large $X$.
5. **Two-stage CRT contradiction (`Section 5`)**: Pairs the $R$ remaining uncovered exponents bijectively with $R$ distinct primes $q \in (X, 2X^2]$ and solves the CRT system ($n \equiv 1 \pmod 2$, $n \equiv 2^{a_p} \pmod{p^2}$ for $p \in S_1$, $n \equiv 2^{l_q} \pmod{q^2}$ for $q \in S_2$) with $1 < n < 2^L$. Every $n - 2^l$ ($0 \le l < L$) is divisible by the square of some prime in $S_1 \cup S_2$, contradicting the hypothesis.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
