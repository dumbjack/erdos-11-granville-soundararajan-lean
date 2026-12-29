module

public import Mathlib

/-!
# Erdős Problem 11: Granville–Soundararajan Theorem on Non-Wieferich Primes

Formalization of Theorem 1 of Granville and Soundararajan [GrSo98]:
if every odd integer $n > 1$ is the sum of a squarefree number and a power of $2$,
then there are infinitely many non-Wieferich primes, i.e., primes $p$ such that
$2^p \not\equiv 2 \pmod{p^2}$.

*Reference:*
- [erdosproblems.com/11](https://www.erdosproblems.com/11)
- [GrSo98] Granville, A. and Soundararajan, K., *A Binary Additive Problem of Erdős and
  the Order of $2$ mod $p^2$*. The Ramanujan Journal (1998), 283-298.
-/

@[expose] public section

namespace Erdos11

namespace GranvilleSoundararajanProof

open Filter Finset BigOperators

/-! ### Section 1: Period of `2 ^ l mod p ^ 2` for Wieferich primes -/

/-- Upper bound on the multiplicative order of `2` modulo `p ^ 2` for a Wieferich prime `p ≥ 3`. -/
def periodMod (p : ℕ) : ℕ :=
  if p % 8 = 1 ∨ p % 8 = 7 then (p - 1) / 2 else p - 1

lemma periodMod_pos {p : ℕ} (hp3 : 3 ≤ p) : 0 < periodMod p := by
  unfold periodMod
  split_ifs with h
  · omega
  · omega

lemma two_pow_pred_modEq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have hcop : Nat.Coprime 2 (p ^ 2) := (hp.coprime_iff_not_dvd.mpr (by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    exact hp2 this)).symm.pow_right 2
  have h1 : 2 * 2 ^ (p - 1) ≡ 2 * 1 [MOD p ^ 2] := by
    have hpow : 2 * 2 ^ (p - 1) = 2 ^ p := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    simpa [hpow] using hw
  exact h1.cancel_left_of_coprime hcop.symm

lemma two_pow_half_pred_modEq_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1 ∨ p % 8 = 7)
    (hw : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]) : 2 ^ ((p - 1) / 2) ≡ 1 [MOD p ^ 2] := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr hp8
  rcases hsq with ⟨x, hx⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    exact hp2 this
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx
    exact h2ne hx
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
  have heven : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hmodp_zmod : ((2 ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    rw [hx, ← sq, ← pow_mul, heven, hfermat]
  have hmodp : 2 ^ ((p - 1) / 2) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmodp_zmod
  have hge1 : 1 ≤ 2 ^ ((p - 1) / 2) := Nat.one_le_pow _ _ (by omega)
  have hdvd : p ∣ 2 ^ ((p - 1) / 2) - 1 := (Nat.modEq_iff_dvd' hge1).mp hmodp.symm
  rcases hdvd with ⟨c, hc⟩
  have hval : 2 ^ ((p - 1) / 2) = 1 + p * c := by omega
  have hsq_eq : 2 ^ (p - 1) = (2 ^ ((p - 1) / 2)) ^ 2 := by
    rw [← pow_mul, mul_comm, heven]
  have hge1' : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd2 : p ^ 2 ∣ 2 ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hge1').mp hw.symm
  have hexp : 2 ^ (p - 1) - 1 = p * (2 * c) + p ^ 2 * c ^ 2 := by
    rw [hsq_eq, hval]
    ring_nf
    omega
  rw [hexp] at hdvd2
  have hdvd_lin : p ^ 2 ∣ p * (2 * c) := (Nat.dvd_add_left (dvd_mul_right (p ^ 2) (c ^ 2))).mp hdvd2
  have hdvd_2c : p ∣ 2 * c := by
    rw [sq] at hdvd_lin
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd_lin
  have hpc : p ∣ c := by
    rcases hp.dvd_mul.mp hdvd_2c with h2 | hc'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2) hp2
    · exact hc'
  rcases hpc with ⟨k, rfl⟩
  symm
  rw [Nat.modEq_iff_dvd' hge1, hc]
  exact ⟨k, by ring⟩

lemma two_pow_periodMod_modEq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hw : 2 ^ p ≡ 2 [MOD p ^ 2]) : 2 ^ periodMod p ≡ 1 [MOD p ^ 2] := by
  have hp2 : p ≠ 2 := by omega
  have hpred := two_pow_pred_modEq_one hp hp2 hw
  unfold periodMod
  split_ifs with h8
  · exact two_pow_half_pred_modEq_one hp h8 hpred
  · exact hpred

lemma two_pow_modEq_of_mod_eq {p a l : ℕ} (h1 : 2 ^ periodMod p ≡ 1 [MOD p ^ 2])
    (hmod : l % periodMod p = a) : 2 ^ l ≡ 2 ^ a [MOD p ^ 2] := by
  have hl : l = periodMod p * (l / periodMod p) + a := by
    rw [← hmod, Nat.div_add_mod]
  conv_lhs => rw [hl, pow_add, pow_mul]
  have hpow : (2 ^ periodMod p) ^ (l / periodMod p) ≡ 1 ^ (l / periodMod p) [MOD p ^ 2] :=
    h1.pow _
  simpa using hpow.mul_right (2 ^ a)

/-! ### Section 2: Greedy pigeonhole sieve -/

lemma exists_residue_sieve_step (U : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ a < d, ((U.filter (fun l => l % d ≠ a)).card : ℝ) ≤
      (U.card : ℝ) * (1 - 1 / (d : ℝ)) := by
  have hsum : ∑ a ∈ Finset.range d, (U.filter (fun l => l % d = a)).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext l
      simp [Nat.mod_lt l hd]
    · intro x _ y _ hxy
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hlx hly
      simp only [Finset.mem_filter] at hlx hly
      exact hxy (hlx.2.symm.trans hly.2)
  have hex : ∃ a ∈ Finset.range d, U.card ≤ d * (U.filter (fun l => l % d = a)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ a ∈ Finset.range d, d * (U.filter (fun l => l % d = a)).card <
        ∑ _a ∈ Finset.range d, U.card := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne')
      exact fun a ha => h a ha
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  rcases hex with ⟨a, ha_mem, ha_ge⟩
  refine ⟨a, Finset.mem_range.mp ha_mem, ?_⟩
  have hpart : (U.filter (fun l => l % d ≠ a)).card +
      (U.filter (fun l => l % d = a)).card = U.card := by
    have := Finset.card_filter_add_card_filter_not (s := U) (p := fun l => l % d = a)
    simpa only [ne_eq, add_comm] using this
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hle_real : (U.card : ℝ) ≤ (d : ℝ) * ((U.filter (fun l => l % d = a)).card : ℝ) := by
    exact_mod_cast ha_ge
  have hpart_real : ((U.filter (fun l => l % d ≠ a)).card : ℝ) +
      ((U.filter (fun l => l % d = a)).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hpart
  have h1 : (U.card : ℝ) / (d : ℝ) ≤ ((U.filter (fun l => l % d = a)).card : ℝ) :=
    (div_le_iff₀ hd_pos).mpr (by linarith)
  have h2 : ((U.filter (fun l => l % d ≠ a)).card : ℝ) ≤ (U.card : ℝ) - (U.card : ℝ) / (d : ℝ) := by
    linarith
  calc ((U.filter (fun l => l % d ≠ a)).card : ℝ)
      ≤ (U.card : ℝ) - (U.card : ℝ) / (d : ℝ) := h2
    _ = (U.card : ℝ) * (1 - 1 / (d : ℝ)) := by ring

lemma exists_sieve_residues (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < periodMod p) (L : ℕ) :
    ∃ a : ℕ → ℕ, (∀ p ∈ S, a p < periodMod p) ∧
      (((Finset.range L).filter (fun l => ∀ p ∈ S, l % periodMod p ≠ a p)).card : ℝ) ≤
        (L : ℝ) * ∏ p ∈ S, (1 - 1 / (periodMod p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp
  | @insert q S hq ih =>
    have hS' : ∀ p ∈ S, 0 < periodMod p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hq_pos : 0 < periodMod q := hS q (Finset.mem_insert_self q S)
    rcases ih hS' with ⟨a, ha_lt, ha_card⟩
    set U := (Finset.range L).filter (fun l => ∀ p ∈ S, l % periodMod p ≠ a p)
    rcases exists_residue_sieve_step U (periodMod q) hq_pos with ⟨aq, haq_lt, haq_card⟩
    refine ⟨Function.update a q aq, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · simpa using haq_lt
      · have hpq : p ≠ q := fun h => hq (h ▸ hpS)
        simpa [Function.update_of_ne hpq] using ha_lt p hpS
    · have hfilt : (Finset.range L).filter
          (fun l => ∀ p ∈ insert q S, l % periodMod p ≠ Function.update a q aq p) =
          U.filter (fun l => l % periodMod q ≠ aq) := by
        ext l
        simp only [U, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hl, hall⟩
          refine ⟨⟨hl, fun p hpS => ?_⟩, ?_⟩
          · have hpq : p ≠ q := fun h => hq (h ▸ hpS)
            simpa [Function.update_of_ne hpq] using hall p (Or.inr hpS)
          · simpa using hall q (Or.inl rfl)
        · rintro ⟨⟨hl, hall⟩, hlq⟩
          refine ⟨hl, fun p hp => ?_⟩
          rcases hp with rfl | hpS
          · simpa using hlq
          · have hpq : p ≠ q := fun h => hq (h ▸ hpS)
            simpa [Function.update_of_ne hpq] using hall p hpS
      rw [hfilt, Finset.prod_insert hq]
      have hfac_nonneg : 0 ≤ 1 - 1 / (periodMod q : ℝ) := by
        have h1 : (1 : ℝ) ≤ (periodMod q : ℝ) := by exact_mod_cast hq_pos
        rw [sub_nonneg, div_le_one (by linarith)]
        exact h1
      calc ((U.filter (fun l => l % periodMod q ≠ aq)).card : ℝ)
          ≤ (U.card : ℝ) * (1 - 1 / (periodMod q : ℝ)) := haq_card
        _ ≤ ((L : ℝ) * ∏ p ∈ S, (1 - 1 / (periodMod p : ℝ))) *
              (1 - 1 / (periodMod q : ℝ)) :=
            mul_le_mul_of_nonneg_right ha_card hfac_nonneg
        _ = (L : ℝ) * ((1 - 1 / (periodMod q : ℝ)) *
              ∏ p ∈ S, (1 - 1 / (periodMod p : ℝ))) := by ring

/-! ### Section 3: Elementary Chebyshev upper & lower bounds -/

lemma choose_middle_le_four_pow (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1; omega
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hle : (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) ≤ 2 ^ (2 * m + 1) := by
    rw [← hsum]
    calc (2 * m + 1).choose m + (2 * m + 1).choose (m + 1)
        = ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k := by
          rw [Finset.sum_pair (by omega)]
      _ ≤ ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
          Finset.sum_le_sum_of_subset hsub
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

lemma prod_primes_le_four_pow (n : ℕ) :
    ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n ≤ 2
    · interval_cases n <;> decide
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hnotp : ¬ (2 * m).Prime := by
          intro hp
          rcases hp.eq_two_or_odd with h2 | hodd <;> omega
        have hfilt : (Finset.range (2 * m + 1)).filter Nat.Prime =
            (Finset.range (2 * m)).filter Nat.Prime := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp [hnotp]
        rw [hfilt]
        have hsub_eq : 2 * m = (2 * m - 1) + 1 := by omega
        rw [hsub_eq]
        calc ∏ p ∈ (Finset.range ((2 * m - 1) + 1)).filter Nat.Prime, p
            ≤ 4 ^ (2 * m - 1) := ih (2 * m - 1) (by omega)
          _ ≤ 4 ^ ((2 * m - 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      · set P_lo := (Finset.range (m + 2)).filter Nat.Prime
        set P_hi := ((Finset.range (2 * m + 2)).filter Nat.Prime).filter (fun p => m + 1 < p)
        have hdisj : Disjoint P_lo P_hi := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [P_lo, P_hi, Finset.mem_filter, Finset.mem_range] at hp1 hp2
          omega
        have hunion : (Finset.range (2 * m + 2)).filter Nat.Prime = P_lo ∪ P_hi := by
          ext p
          simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hlt, hp⟩
            rcases le_or_gt p (m + 1) with hle | hgt
            · exact Or.inl ⟨by omega, hp⟩
            · exact Or.inr ⟨⟨hlt, hp⟩, hgt⟩
          · rintro (⟨hlt, hp⟩ | ⟨⟨hlt, hp⟩, _⟩)
            · exact ⟨by omega, hp⟩
            · exact ⟨hlt, hp⟩
        have hdvd_hi : ∏ p ∈ P_hi, p ∣ (2 * m + 1).choose m := by
          apply Finset.prod_primes_dvd
          · intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.prime
          · intro p hp
            have hp_mem := Finset.mem_filter.mp hp
            have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem.1).2
            have hp_le : p ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem.1).1)
            have hp_gt : m + 1 < p := hp_mem.2
            have hfac_eq := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
            have hsub : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub] at hfac_eq
            have hdvd_num : p ∣ (2 * m + 1).factorial := hp_prime.dvd_factorial.mpr hp_le
            rw [← hfac_eq] at hdvd_num
            have hndvd1 : ¬ p ∣ m.factorial := by
              rw [hp_prime.dvd_factorial]; omega
            have hndvd2 : ¬ p ∣ (m + 1).factorial := by
              rw [hp_prime.dvd_factorial]; omega
            rcases hp_prime.dvd_mul.mp hdvd_num with h1 | h2
            · rcases hp_prime.dvd_mul.mp h1 with h3 | h4
              · exact h3
              · exact absurd h4 hndvd1
            · exact absurd h2 hndvd2
        have hhi_le : ∏ p ∈ P_hi, p ≤ 4 ^ m := by
          have hpos : 0 < (2 * m + 1).choose m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hpos hdvd_hi).trans (choose_middle_le_four_pow m)
        have hlo_le : ∏ p ∈ P_lo, p ≤ 4 ^ (m + 1) := ih (m + 1) (by omega)
        rw [hunion, Finset.prod_union hdisj]
        calc (∏ p ∈ P_lo, p) * (∏ p ∈ P_hi, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlo_le hhi_le
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

lemma four_pow_le_centralBinom (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hmid : 2 * m / 2 = m := by omega
  have hle : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k ≤
      ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
    apply Finset.sum_le_sum
    intro k _
    have hc := Nat.choose_le_middle k (2 * m)
    rwa [hmid] at hc
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hpow : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  omega

lemma centralBinom_le_pow_pi (m : ℕ) (hm : 0 < m) :
    (2 * m).choose m ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by
  set c := (2 * m).choose m
  have hc_ne : c ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hsupp : c.factorization.support ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp.1⟩
    have h1 : p ≤ 2 * m := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
      have hd : p ∣ (2 * m).factorial := by
        rw [← hfac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp.2.1 _) _
      exact hp.1.dvd_factorial.mp hd
    omega
  calc c = ∏ p ∈ c.factorization.support, p ^ (c.factorization p) := by
        simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hc_ne).symm
    _ ≤ ∏ _p ∈ c.factorization.support, (2 * m) := by
        apply Finset.prod_le_prod
        intro p _
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * m) ^ c.factorization.support.card := by
        rw [Finset.prod_const]
    _ ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsupp)

lemma sq_bound_for_pi (X : ℕ) (hX : 64 ≤ X) :
    2 * X ^ 2 + 1 ≤ 2 ^ (X / 2) := by
  have hmain : ∀ m : ℕ, 32 ≤ m → 2 * (2 * m + 1) ^ 2 + 1 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      calc 2 * (2 * (k + 1) + 1) ^ 2 + 1
          ≤ 2 * (2 * (2 * k + 1) ^ 2 + 1) := by nlinarith
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  have hm : 32 ≤ X / 2 := by omega
  have hXle : X ≤ 2 * (X / 2) + 1 := by omega
  calc 2 * X ^ 2 + 1
      ≤ 2 * (2 * (X / 2) + 1) ^ 2 + 1 := by nlinarith
    _ ≤ 2 ^ (X / 2) := hmain (X / 2) hm

lemma card_primes_two_sq_ge (X : ℕ) (hX : 64 ≤ X) :
    2 * X ≤ ((Finset.range (2 * X ^ 2 + 1)).filter Nat.Prime).card := by
  by_contra hlt
  push Not at hlt
  have h1 := four_pow_le_centralBinom (X ^ 2)
  have h2 := centralBinom_le_pow_pi (X ^ 2) (by nlinarith)
  have hpi : ((Finset.range (2 * X ^ 2 + 1)).filter Nat.Prime).card ≤ 2 * X := by omega
  have h3 : 4 ^ (X ^ 2) ≤ (2 * X ^ 2 + 1) * (2 * X ^ 2) ^ (2 * X) :=
    h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.pow_le_pow_right (by nlinarith) hpi)))
  have hbase : 2 * X ^ 2 + 1 ≤ 2 ^ (X / 2) := sq_bound_for_pi X hX
  have h4 : (2 * X ^ 2 + 1) * (2 * X ^ 2) ^ (2 * X) ≤
      (2 ^ (X / 2)) ^ (2 * X + 1) := by
    calc (2 * X ^ 2 + 1) * (2 * X ^ 2) ^ (2 * X)
        ≤ (2 * X ^ 2 + 1) * (2 * X ^ 2 + 1) ^ (2 * X) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (2 * X ^ 2 + 1) ^ (2 * X + 1) := by rw [← pow_succ']
      _ ≤ (2 ^ (X / 2)) ^ (2 * X + 1) := Nat.pow_le_pow_left hbase _
  have h5 : 2 ^ (2 * X ^ 2) ≤ 2 ^ ((X / 2) * (2 * X + 1)) := by
    have h4pow : 4 ^ (X ^ 2) = 2 ^ (2 * X ^ 2) := by rw [pow_mul]; norm_num
    rw [← h4pow]
    exact (h3.trans h4).trans_eq (pow_mul _ _ _).symm
  have h6 : 2 * X ^ 2 ≤ (X / 2) * (2 * X + 1) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h5
  have h7 : (X / 2) * (2 * X + 1) ≤ X * X + X := by
    have hdiv : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    nlinarith
  nlinarith

/-! ### Section 4: Divergence of `∑_{p ≡ ±1 (8)} 1/p` via elementary finite Euler products -/

/-- The real Dirichlet character modulo 8 associated to `(2 / ·)`. -/
def chi8 (n : ℕ) : ℝ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1
  else if n % 8 = 3 ∨ n % 8 = 5 then -1
  else 0

lemma chi8_abs_le_one (n : ℕ) : |chi8 n| ≤ 1 := by
  unfold chi8
  split_ifs <;> norm_num

lemma chi8_zero : chi8 0 = 0 := by unfold chi8; norm_num
lemma chi8_one : chi8 1 = 1 := by unfold chi8; norm_num
lemma chi8_two : chi8 2 = 0 := by unfold chi8; norm_num

lemma chi8_mod (n : ℕ) : chi8 n = chi8 (n % 8) := by
  unfold chi8
  simp

lemma chi8_mul (a b : ℕ) : chi8 (a * b) = chi8 a * chi8 b := by
  rw [chi8_mod (a * b), chi8_mod a, chi8_mod b, Nat.mul_mod]
  have ha : a % 8 < 8 := Nat.mod_lt a (by omega)
  have hb : b % 8 < 8 := Nat.mod_lt b (by omega)
  generalize a % 8 = x at ha ⊢
  generalize b % 8 = y at hb ⊢
  interval_cases x <;> interval_cases y <;> unfold chi8 <;> norm_num

lemma rpow_block_pos (s : ℝ) (hs : 1 < s) (k : ℕ) :
    0 ≤ ((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s) -
        ((8 * k + 5 : ℕ) : ℝ) ^ (-s) + ((8 * k + 7 : ℕ) : ℝ) ^ (-s) := by
  have hf : ∀ a : ℝ, 0 < a → ∃ c ∈ Set.Ioo a (a + 2),
      -s * c ^ (-s - 1) = ((a + 2) ^ (-s) - a ^ (-s)) / ((a + 2) - a) := by
    intro a ha
    apply exists_hasDerivAt_eq_slope (fun x => x ^ (-s)) (fun x => -s * x ^ (-s - 1))
    · linarith
    · intro x hx
      exact (Real.continuousAt_rpow_const x (-s) (Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1)))).continuousWithinAt
    · intro x hx
      simpa using Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ne_of_gt (lt_trans ha hx.1)))
  have ha1 : (0 : ℝ) < (8 * k + 1 : ℕ) := by positivity
  have ha5 : (0 : ℝ) < (8 * k + 5 : ℕ) := by positivity
  rcases hf ((8 * k + 1 : ℕ) : ℝ) ha1 with ⟨c1, hc1, hslope1⟩
  rcases hf ((8 * k + 5 : ℕ) : ℝ) ha5 with ⟨c2, hc2, hslope2⟩
  have h13 : ((8 * k + 1 : ℕ) : ℝ) + 2 = ((8 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  have h57 : ((8 * k + 5 : ℕ) : ℝ) + 2 = ((8 * k + 7 : ℕ) : ℝ) := by push_cast; ring
  rw [h13] at hslope1 hc1
  rw [h57] at hslope2 hc2
  have hc1_pos : 0 < c1 := lt_trans ha1 hc1.1
  have hc12 : c1 < c2 := by
    have h35 : ((8 * k + 3 : ℕ) : ℝ) < ((8 * k + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 * k + 3 < 8 * k + 5)
    linarith [hc1.2, hc2.1]
  have hrpow : c2 ^ (-s - 1) ≤ c1 ^ (-s - 1) := by
    have hpos : 0 < s + 1 := by linarith
    rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg (lt_trans hc1_pos hc12).le,
      Real.rpow_neg hc1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc1_pos _) (Real.rpow_le_rpow hc1_pos.le hc12.le hpos.le)
  have hd1 : ((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s) = 2 * s * c1 ^ (-s - 1) := by
    have hden : ((8 * k + 3 : ℕ) : ℝ) - ((8 * k + 1 : ℕ) : ℝ) = 2 := by push_cast; ring
    rw [hden] at hslope1
    linarith
  have hd2 : ((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s) = 2 * s * c2 ^ (-s - 1) := by
    have hden : ((8 * k + 7 : ℕ) : ℝ) - ((8 * k + 5 : ℕ) : ℝ) = 2 := by push_cast; ring
    rw [hden] at hslope2
    linarith
  have hmul : 2 * s * c2 ^ (-s - 1) ≤ 2 * s * c1 ^ (-s - 1) :=
    mul_le_mul_of_nonneg_left hrpow (by linarith)
  linarith

lemma sum_chi8_ge (s : ℝ) (hs : 1 < s) (K : ℕ) (hK : 1 ≤ K) :
    (7 / 15 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (8 * K), chi8 n * (n : ℝ) ^ (-s) := by
  have hblock : ∀ k : ℕ,
      ∑ j ∈ Finset.range 8, chi8 (8 * k + j + 1) * ((8 * k + j + 1 : ℕ) : ℝ) ^ (-s) =
      ((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s) -
      ((8 * k + 5 : ℕ) : ℝ) ^ (-s) + ((8 * k + 7 : ℕ) : ℝ) ^ (-s) := by
    intro k
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h1 : chi8 (8 * k + 0 + 1) = 1 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h2 : chi8 (8 * k + 1 + 1) = 0 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h3 : chi8 (8 * k + 2 + 1) = -1 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h4 : chi8 (8 * k + 3 + 1) = 0 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h5 : chi8 (8 * k + 4 + 1) = -1 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h6 : chi8 (8 * k + 5 + 1) = 0 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h7 : chi8 (8 * k + 6 + 1) = 1 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    have h8 : chi8 (8 * k + 7 + 1) = 0 := by rw [chi8_mod]; simp [Nat.add_mod, chi8]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    have e1 : 8 * k + 0 + 1 = 8 * k + 1 := by omega
    have e3 : 8 * k + 2 + 1 = 8 * k + 3 := by omega
    have e5 : 8 * k + 4 + 1 = 8 * k + 5 := by omega
    have e7 : 8 * k + 6 + 1 = 8 * k + 7 := by omega
    rw [e1, e3, e5, e7]
    ring
  have hsplit : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 (8 * K), chi8 n * (n : ℝ) ^ (-s) =
      ∑ k ∈ Finset.range K,
        ∑ j ∈ Finset.range 8, chi8 (8 * k + j + 1) * ((8 * k + j + 1 : ℕ) : ℝ) ^ (-s) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc : Finset.Icc 1 (8 * (K + 1)) =
          Finset.Icc 1 (8 * K) ∪ (Finset.range 8).image (fun j => 8 * K + j + 1) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : n ≤ 8 * K
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨n - 8 * K - 1, by omega, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨j, hj, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.Icc 1 (8 * K))
          ((Finset.range 8).image (fun j => 8 * K + j + 1)) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hn1 hn2
        rcases hn2 with ⟨j, hj, rfl⟩
        omega
      rw [hIcc, Finset.sum_union hdisj, ih, Finset.sum_range_succ, Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
  rw [hsplit K]
  have h0 : (7 / 15 : ℝ) ≤
      ∑ j ∈ Finset.range 8, chi8 (8 * 0 + j + 1) * ((8 * 0 + j + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [hblock 0]
    simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (1 : ℝ) ^ (-s) = 1 := by simp
    have h3 : (3 : ℝ) ^ (-s) ≤ 1 / 3 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by norm_num) (by
        calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 3).symm
          _ ≤ (3 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le)
    have h5 : (5 : ℝ) ^ (-s) ≤ 1 / 5 := by
      rw [Real.rpow_neg (by norm_num), one_div]
      exact inv_anti₀ (by norm_num) (by
        calc (5 : ℝ) = (5 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 5).symm
          _ ≤ (5 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le)
    have h7 : (0 : ℝ) ≤ (7 : ℝ) ^ (-s) := by positivity
    rw [h1]
    linarith
  calc (7 / 15 : ℝ)
      ≤ ∑ j ∈ Finset.range 8, chi8 (8 * 0 + j + 1) * ((8 * 0 + j + 1 : ℕ) : ℝ) ^ (-s) := h0
    _ ≤ ∑ k ∈ Finset.range K,
          ∑ j ∈ Finset.range 8, chi8 (8 * k + j + 1) * ((8 * k + j + 1 : ℕ) : ℝ) ^ (-s) := by
        apply Finset.single_le_sum (f := fun k => ∑ j ∈ Finset.range 8,
          chi8 (8 * k + j + 1) * ((8 * k + j + 1 : ℕ) : ℝ) ^ (-s))
        · intro k _
          rw [hblock k]
          exact rpow_block_pos s hs k
        · exact Finset.mem_range.mpr (by omega)

/-- Smooth-number map from exponent vectors on a finite set of primes `S` to `ℕ`. -/
def smoothVal (S : Finset ℕ) (E : ℕ) (f : S → Fin (E + 1)) : ℕ :=
  ∏ p : S, (p : ℕ) ^ (f p : ℕ)

lemma smoothVal_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (E : ℕ) (f : S → Fin (E + 1)) :
    0 < smoothVal S E f := by
  apply Finset.prod_pos
  intro p _
  exact pow_pos (hS p.1 p.2).pos _

lemma smoothVal_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (E : ℕ)
    (f : S → Fin (E + 1)) (q : ℕ) :
    (smoothVal S E f).factorization q =
      if hq : q ∈ S then (f ⟨q, hq⟩ : ℕ) else 0 := by
  classical
  unfold smoothVal
  rw [Nat.factorization_prod (fun p _ => (pow_pos (hS p.1 p.2).pos _).ne')]
  have hsum_app : ∀ (t : Finset S) (g : S → ℕ →₀ ℕ), (∑ x ∈ t, g x) q = ∑ x ∈ t, g x q := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => simp [Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [hsum_app]
  have hterm : ∀ p : S, ((p : ℕ) ^ (f p : ℕ)).factorization q =
      if (p : ℕ) = q then (f p : ℕ) else 0 := by
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS p.1 p.2).factorization,
      Finsupp.single_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hq : q ∈ S
  · rw [dite_eq_left hq]
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro p _ hne
      have hne' : (p : ℕ) ≠ q := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hq]
    apply Finset.sum_eq_zero
    intro p _
    have hne : (p : ℕ) ≠ q := fun h => hq (h ▸ p.2)
    simp [hne]

lemma smoothVal_injective (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (E : ℕ) :
    Function.Injective (smoothVal S E) := by
  intro f g hfg
  funext ⟨q, hq⟩
  apply Fin.ext
  have h1 := smoothVal_factorization S hS E f q
  have h2 := smoothVal_factorization S hS E g q
  rw [hfg] at h1
  rw [dite_eq_left hq] at h1 h2
  omega

lemma Icc_subset_image_smoothVal (N E : ℕ) (hNE : N ≤ E) :
    Finset.Icc 1 N ⊆
      Finset.univ.image (smoothVal ((Finset.range (N + 1)).filter Nat.Prime) E) := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  have hfac_le : ∀ p : S, n.factorization p < E + 1 := by
    intro p
    have hp : (p : ℕ).Prime := hS p.1 p.2
    have hpow_le : (p : ℕ) ^ n.factorization p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < (p : ℕ) ^ n.factorization p :=
      Nat.lt_pow_self hp.one_lt
    omega
  refine Finset.mem_image.mpr ⟨fun p => ⟨n.factorization p, hfac_le p⟩, Finset.mem_univ _, ?_⟩
  apply Nat.eq_of_factorization_eq (smoothVal_pos S hS E _).ne' hn0
  intro q
  rw [smoothVal_factorization S hS E]
  by_cases hq : q ∈ S
  · simp [hq]
  · rw [dite_eq_right hq]
    symm
    by_contra hne
    have hmem : q ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hmem
    have hq_le : q ≤ n := Nat.le_of_dvd (by omega) hmem.2.1
    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem.1⟩)

/-- Finite Euler product expansion for any completely multiplicative `g : ℕ → ℝ`. -/
lemma prod_geom_eq_sum_smoothVal (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (E : ℕ)
    (g : ℕ → ℝ) (hg1 : g 1 = 1) (hgmul : ∀ a b, g (a * b) = g a * g b) :
    ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), (g p) ^ e =
      ∑ n ∈ Finset.univ.image (smoothVal S E), g n := by
  have hgpow : ∀ a k : ℕ, g (a ^ k) = (g a) ^ k := by
    intro a k
    induction k with
    | zero => simp [hg1]
    | succ k ih => rw [pow_succ, pow_succ, hgmul, ih]
  have hgprod : ∀ (s : Finset S) (f : S → ℕ), g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [hg1]
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, hgmul, ih]
  rw [Finset.sum_image (fun x _ y _ h => smoothVal_injective S hS E h)]
  calc ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), (g p) ^ e
      = ∏ p : S, ∑ e : Fin (E + 1), (g p) ^ (e : ℕ) := by
        rw [← Finset.prod_coe_sort S]
        congr 1; funext p
        rw [Fin.sum_univ_eq_sum_range]
    _ = ∑ f : S → Fin (E + 1), ∏ p : S, (g p) ^ (f p : ℕ) := by
        rw [Fintype.prod_sum]
    _ = ∑ f ∈ (Finset.univ : Finset (S → Fin (E + 1))), g (smoothVal S E f) := by
        congr 1; funext f
        unfold smoothVal
        rw [hgprod]
        congr 1; funext p
        rw [hgpow]

lemma prod_inv_one_sub_ge_harmonic (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ ≤
      ∏ p ∈ (Finset.range (X + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  set S := (Finset.range (X + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hprod_eq := prod_geom_eq_sum_smoothVal S hS X (fun n => (n : ℝ)⁻¹)
    (by norm_num) (fun a b => by push_cast; rw [mul_inv])
  have hsub := Icc_subset_image_smoothVal X X le_rfl
  calc ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹
      ≤ ∑ n ∈ Finset.univ.image (smoothVal S X), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∏ p ∈ S, ∑ e ∈ Finset.range (X + 1), ((p : ℝ)⁻¹) ^ e := hprod_eq.symm
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
          have hr_lt : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one₀ (by linarith)]; linarith
          rw [geom_sum_eq hr_lt.ne]
          have hnum : 1 - ((p : ℝ)⁻¹) ^ (X + 1) ≤ 1 := by
            have : 0 ≤ ((p : ℝ)⁻¹) ^ (X + 1) := by positivity
            linarith
          have hden : 0 < 1 - (p : ℝ)⁻¹ := by linarith
          have hrew : (((p : ℝ)⁻¹) ^ (X + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
              (1 - ((p : ℝ)⁻¹) ^ (X + 1)) / (1 - (p : ℝ)⁻¹) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hrew, inv_eq_one_div (1 - (p : ℝ)⁻¹)]
          exact div_le_div_of_nonneg_right hnum hden.le

lemma log_le_harmonic (X : ℕ) (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_div (by positivity) hk_pos.ne']
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + (k : ℝ)⁻¹ := by
      push_cast; field_simp
    rw [hdiv]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (k : ℝ)⁻¹ by positivity)
    linarith
  have htele : Real.log ((X + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := by
    induction X, hX using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one]
      have := hstep 1 le_rfl
      simpa using this
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hs := hstep (k + 1) (by omega)
      linarith
  have hlog : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : X ≤ X + 1))
  linarith

lemma neg_log_one_sub_le_two (t : ℝ) (ht : |t| ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have hle : t ≤ 1 / 2 := (abs_le.mp ht).2
  have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hlog : -Real.log (1 - t) = Real.log ((1 - t)⁻¹) := (Real.log_inv (1 - t)).symm
  rw [hlog]
  have h1 : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
  have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  have h3 : t / (1 - t) - t = t ^ 2 / (1 - t) := by field_simp; ring
  have h4 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ h1t_pos]
    have : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  linarith

lemma sum_inv_sq_le_two (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have hsub : S ⊆ Finset.Icc 2 (S.sup id + 2) := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨hS p hp, (Finset.le_sup (f := id) hp).trans (by omega)⟩
  calc ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹
      ≤ ∑ n ∈ Finset.Icc 2 (S.sup id + 2), ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 2 (S.sup id + 2), (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hn1 : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have heq : ((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹ = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
          field_simp [hn0.ne', hn1_pos.ne']
          ring
        rw [heq]
        apply inv_anti₀ (mul_pos hn0 hn1_pos)
        nlinarith
    _ ≤ 1 := by
        have hM : 2 ≤ S.sup id + 2 := by omega
        generalize S.sup id + 2 = M at hM ⊢
        have htele : ∑ n ∈ Finset.Icc 2 M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
            1 - (M : ℝ)⁻¹ := by
          induction M, hM using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]
            ring
        rw [htele]
        have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
        linarith

lemma tendsto_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma euler_prod_chi8_ge (s : ℝ) (hs : 1 < s) (K : ℕ) (hK : 1 ≤ K)
    (htail : ∑' k : ℕ, ((8 * K + 1 + k : ℕ) : ℝ) ^ (-s) ≤ 1 / 15) :
    (2 / 5 : ℝ) ≤ ∏ p ∈ (Finset.range (8 * K + 1)).filter Nat.Prime,
      (1 - chi8 p * (p : ℝ) ^ (-s))⁻¹ := by
  set N := 8 * K
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hsum_ge : (7 / 15 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, chi8 n * (n : ℝ) ^ (-s) :=
    sum_chi8_ge s hs K hK
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  have hsumm_shift : Summable (fun k : ℕ => ((N + 1 + k : ℕ) : ℝ) ^ (-s)) := by
    have := hsumm.comp_injective (add_left_injective (N + 1))
    refine this.congr (fun k => ?_)
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), add_comm]
  have hE_ge : ∀ E : ℕ, N ≤ E →
      (2 / 5 : ℝ) ≤ ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), (chi8 p * (p : ℝ) ^ (-s)) ^ e := by
    intro E hNE
    have hg1 : chi8 1 * ((1 : ℕ) : ℝ) ^ (-s) = 1 := by simp [chi8_one]
    have hgmul : ∀ a b : ℕ, chi8 (a * b) * ((a * b : ℕ) : ℝ) ^ (-s) =
        (chi8 a * (a : ℝ) ^ (-s)) * (chi8 b * (b : ℝ) ^ (-s)) := by
      intro a b
      rw [chi8_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      ring
    rw [prod_geom_eq_sum_smoothVal S hS E (fun n => chi8 n * (n : ℝ) ^ (-s)) hg1 hgmul]
    set Im := Finset.univ.image (smoothVal S E)
    have hsub : Finset.Icc 1 N ⊆ Im := Icc_subset_image_smoothVal N E hNE
    have hsplit : ∑ n ∈ Im, chi8 n * (n : ℝ) ^ (-s) =
        (∑ n ∈ Finset.Icc 1 N, chi8 n * (n : ℝ) ^ (-s)) +
        (∑ n ∈ Im \ Finset.Icc 1 N, chi8 n * (n : ℝ) ^ (-s)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hdiff_le : |∑ n ∈ Im \ Finset.Icc 1 N, chi8 n * (n : ℝ) ^ (-s)| ≤ 1 / 15 := by
      calc |∑ n ∈ Im \ Finset.Icc 1 N, chi8 n * (n : ℝ) ^ (-s)|
          ≤ ∑ n ∈ Im \ Finset.Icc 1 N, |chi8 n * (n : ℝ) ^ (-s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Im \ Finset.Icc 1 N, (n : ℝ) ^ (-s) := by
            apply Finset.sum_le_sum
            intro n _
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))]
            calc |chi8 n| * (n : ℝ) ^ (-s) ≤ 1 * (n : ℝ) ^ (-s) :=
                  mul_le_mul_of_nonneg_right (chi8_abs_le_one n) (by positivity)
              _ = (n : ℝ) ^ (-s) := one_mul _
        _ = ∑ k ∈ (Im \ Finset.Icc 1 N).image (fun n => n - (N + 1)),
              ((N + 1 + k : ℕ) : ℝ) ^ (-s) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro n hn
              have hmem := Finset.mem_sdiff.mp hn
              rcases Finset.mem_image.mp hmem.1 with ⟨f, _, rfl⟩
              have hpos := smoothVal_pos S hS E f
              have hgt : N < smoothVal S E f := by
                by_contra hle
                exact hmem.2 (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)
              congr 1; exact_mod_cast (by omega : smoothVal S E f = N + 1 + (smoothVal S E f - (N + 1)))
            · intro a ha b hb hab
              dsimp only at hab
              have ha' := Finset.mem_sdiff.mp ha
              have hb' := Finset.mem_sdiff.mp hb
              rcases Finset.mem_image.mp ha'.1 with ⟨fa, _, rfl⟩
              rcases Finset.mem_image.mp hb'.1 with ⟨fb, _, rfl⟩
              have hpa := smoothVal_pos S hS E fa
              have hpb := smoothVal_pos S hS E fb
              have hga : N < smoothVal S E fa := by
                by_contra h; exact ha'.2 (Finset.mem_Icc.mpr ⟨hpa, by omega⟩)
              have hgb : N < smoothVal S E fb := by
                by_contra h; exact hb'.2 (Finset.mem_Icc.mpr ⟨hpb, by omega⟩)
              omega
        _ ≤ ∑' k : ℕ, ((N + 1 + k : ℕ) : ℝ) ^ (-s) :=
            hsumm_shift.sum_le_tsum _ (fun _ _ => by positivity)
        _ ≤ 1 / 15 := htail
    have hge := (abs_le.mp hdiff_le).1
    linarith
  have htend : Tendsto
      (fun E : ℕ => ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), (chi8 p * (p : ℝ) ^ (-s)) ^ e)
      atTop
      (nhds (∏ p ∈ S, (1 - chi8 p * (p : ℝ) ^ (-s))⁻¹)) := by
    apply tendsto_finset_prod_real
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hr_norm : ‖chi8 p * (p : ℝ) ^ (-s)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))]
      have hp_inv : (p : ℝ) ^ (-s) ≤ (2 : ℝ)⁻¹ := by
        rw [Real.rpow_neg (by linarith)]
        apply inv_anti₀ (by norm_num)
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
          _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      calc |chi8 p| * (p : ℝ) ^ (-s) ≤ 1 * (2 : ℝ)⁻¹ :=
            mul_le_mul (chi8_abs_le_one p) hp_inv (by positivity) zero_le_one
        _ < 1 := by norm_num
    have htsum := (hasSum_geometric_of_norm_lt_one hr_norm).tendsto_sum_nat
    exact htsum.comp (tendsto_add_atTop_nat 1)
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨N, hE_ge⟩)

lemma euler_prod_zeta_ge (s : ℝ) (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) ≤
      ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hg1 : ((1 : ℕ) : ℝ) ^ (-s) = 1 := by simp
  have hgmul : ∀ a b : ℕ, ((a * b : ℕ) : ℝ) ^ (-s) = (a : ℝ) ^ (-s) * (b : ℝ) ^ (-s) := by
    intro a b
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hprod_eq := prod_geom_eq_sum_smoothVal S hS N (fun n => (n : ℝ) ^ (-s)) hg1 hgmul
  have hsub := Icc_subset_image_smoothVal N N le_rfl
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s)
      ≤ ∑ n ∈ Finset.univ.image (smoothVal S N), (n : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∏ p ∈ S, ∑ e ∈ Finset.range (N + 1), ((p : ℝ) ^ (-s)) ^ e := hprod_eq.symm
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro p _; positivity
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
          have hr_lt : (p : ℝ) ^ (-s) < 1 := by
            rw [Real.rpow_neg (by linarith), inv_lt_one₀ (by positivity)]
            calc (1 : ℝ) < 2 := by norm_num
              _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
              _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
          rw [geom_sum_eq hr_lt.ne]
          have hnum : 1 - ((p : ℝ) ^ (-s)) ^ (N + 1) ≤ 1 := by
            have : 0 ≤ ((p : ℝ) ^ (-s)) ^ (N + 1) := by positivity
            linarith
          have hden : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
          have hrew : (((p : ℝ) ^ (-s)) ^ (N + 1) - 1) / ((p : ℝ) ^ (-s) - 1) =
              (1 - ((p : ℝ) ^ (-s)) ^ (N + 1)) / (1 - (p : ℝ) ^ (-s)) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hrew, inv_eq_one_div]
          exact div_le_div_of_nonneg_right hnum hden.le

lemma sum_primes_pm1_mod8_unbounded (M : ℝ) :
    ∃ N : ℕ, M < ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ := by
  set target : ℝ := 2 * Real.exp (2 * |M| + 10)
  obtain ⟨K0, hK0_ge, hK0_harm⟩ : ∃ K0 : ℕ, 2 ≤ K0 ∧ target < ∑ n ∈ Finset.Icc 1 K0, (n : ℝ)⁻¹ := by
    refine ⟨Nat.ceil (Real.exp (target + 1)) + 2, by omega, ?_⟩
    have hlog := log_le_harmonic (Nat.ceil (Real.exp (target + 1)) + 2) (by omega)
    have h1 : Real.exp (target + 1) ≤ ((Nat.ceil (Real.exp (target + 1)) + 2 : ℕ) : ℝ) := by
      have := Nat.le_ceil (Real.exp (target + 1))
      push_cast; linarith
    have h2 : target + 1 ≤ Real.log ((Nat.ceil (Real.exp (target + 1)) + 2 : ℕ) : ℝ) := by
      calc target + 1 = Real.log (Real.exp (target + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log ((Nat.ceil (Real.exp (target + 1)) + 2 : ℕ) : ℝ) :=
            Real.log_le_log (Real.exp_pos _) h1
    linarith
  set ε : ℝ := Real.log 2 / Real.log (K0 : ℝ)
  have hlogK0 : 0 < Real.log (K0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K0))
  have hε_pos : 0 < ε := div_pos (Real.log_pos (by norm_num)) hlogK0
  set s : ℝ := 1 + ε
  have hs : 1 < s := by linarith
  have hK0_rpow : (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 K0, (n : ℝ)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 K0, (n : ℝ) ^ (-s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_le : (n : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hn.2
    have h1 : (n : ℝ) ^ (-s) = (n : ℝ)⁻¹ * (n : ℝ) ^ (-ε) := by
      rw [show -s = -1 + (-ε) by ring, Real.rpow_add hn_pos, Real.rpow_neg_one]
    rw [h1, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : (K0 : ℝ) ^ (-ε) ≤ (n : ℝ) ^ (-ε) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le hn_le hε_pos.le)
    have h3 : (K0 : ℝ) ^ (-ε) = 1 / 2 := by
      rw [Real.rpow_def_of_pos (by positivity), show Real.log (K0 : ℝ) * -ε = -Real.log 2 by
        dsimp [ε]; field_simp, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    linarith
  have htend_tail : Tendsto (fun m : ℕ => ∑' k : ℕ, (((m + k : ℕ) : ℝ) ^ s)⁻¹) atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun n : ℕ => ((n : ℝ) ^ s)⁻¹)
    refine h1.congr (fun m => ?_)
    congr 1; funext k; rw [add_comm]
  have hev := (tendsto_order.mp htend_tail).2 (1 / 15 : ℝ) (by norm_num)
  rcases eventually_atTop.mp hev with ⟨M0, hM0⟩
  set K : ℕ := max K0 M0 + 1
  have hK1 : 1 ≤ K := by omega
  set N : ℕ := 8 * K
  have htail : ∑' k : ℕ, ((N + 1 + k : ℕ) : ℝ) ^ (-s) ≤ 1 / 15 := by
    have hlt := hM0 (N + 1) (by omega)
    have heq : (fun k : ℕ => ((N + 1 + k : ℕ) : ℝ) ^ (-s)) =
        (fun k : ℕ => (((N + 1 + k : ℕ) : ℝ) ^ s)⁻¹) := by
      funext k; rw [Real.rpow_neg (by positivity)]
    rw [heq]
    exact hlt.le
  set S := (Finset.range (N + 1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hchi_prod := euler_prod_chi8_ge s hs K hK1 htail
  have hzeta_prod := euler_prod_zeta_ge s hs N
  have hzeta_ge : Real.exp (2 * |M| + 10) < ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) := by
    have hsub : Finset.Icc 1 K0 ⊆ Finset.Icc 1 N := by
      intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    have hle : ∑ n ∈ Finset.Icc 1 K0, (n : ℝ) ^ (-s) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have : Real.exp (2 * |M| + 10) = (1 / 2 : ℝ) * target := by dsimp [target]; ring
    linarith
  have hlog_chi : Real.log (2 / 5 : ℝ) ≤
      ∑ p ∈ S, (chi8 p * (p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    have hpos_fac : ∀ p ∈ S, 0 < (1 - chi8 p * (p : ℝ) ^ (-s))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hps : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]
        have : (2 : ℝ) ≤ (p : ℝ) ^ s := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
            _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        have := inv_anti₀ (by norm_num) this
        linarith
      have habs : |chi8 p * (p : ℝ) ^ (-s)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))]
        calc |chi8 p| * (p : ℝ) ^ (-s) ≤ 1 * (1 / 2) :=
              mul_le_mul (chi8_abs_le_one p) hps (by positivity) zero_le_one
          _ = 1 / 2 := one_mul _
      have := (abs_le.mp habs).2
      exact inv_pos.mpr (by linarith)
    calc Real.log (2 / 5 : ℝ)
        ≤ Real.log (∏ p ∈ S, (1 - chi8 p * (p : ℝ) ^ (-s))⁻¹) :=
          Real.log_le_log (by norm_num) hchi_prod
      _ = ∑ p ∈ S, Real.log ((1 - chi8 p * (p : ℝ) ^ (-s))⁻¹) :=
          Real.log_prod (fun p hp => (hpos_fac p hp).ne')
      _ ≤ ∑ p ∈ S, (chi8 p * (p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Real.log_inv]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
          have hps : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
            rw [Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by linarith) (by
              calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le)
          have hps_half : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
            have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            linarith
          have habs : |chi8 p * (p : ℝ) ^ (-s)| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))]
            calc |chi8 p| * (p : ℝ) ^ (-s) ≤ 1 * (1 / 2) :=
                  mul_le_mul (chi8_abs_le_one p) hps_half (by positivity) zero_le_one
              _ = 1 / 2 := one_mul _
          have hstep := neg_log_one_sub_le_two (chi8 p * (p : ℝ) ^ (-s)) habs
          have hsq : (chi8 p * (p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
            rw [mul_pow, ← inv_pow]
            have hchi_sq : (chi8 p) ^ 2 ≤ 1 := by
              unfold chi8; split_ifs <;> norm_num
            have hps_sq : ((p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hps 2
            calc (chi8 p) ^ 2 * ((p : ℝ) ^ (-s)) ^ 2
                ≤ 1 * ((p : ℝ)⁻¹) ^ 2 :=
                  mul_le_mul hchi_sq hps_sq (by positivity) zero_le_one
              _ = ((p : ℝ)⁻¹) ^ 2 := one_mul _
          linarith
  have hlog_zeta : 2 * |M| + 10 ≤
      ∑ p ∈ S, ((p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) := by
    have hpos_fac : ∀ p ∈ S, 0 < (1 - (p : ℝ) ^ (-s))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
      have hps : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]
        have : (2 : ℝ) ≤ (p : ℝ) ^ s := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)
            _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        have := inv_anti₀ (by norm_num) this
        linarith
      exact inv_pos.mpr (by linarith)
    calc 2 * |M| + 10
        = Real.log (Real.exp (2 * |M| + 10)) := (Real.log_exp _).symm
      _ ≤ Real.log (∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹) :=
          Real.log_le_log (Real.exp_pos _) (hzeta_ge.le.trans hzeta_prod)
      _ = ∑ p ∈ S, Real.log ((1 - (p : ℝ) ^ (-s))⁻¹) :=
          Real.log_prod (fun p hp => (hpos_fac p hp).ne')
      _ ≤ ∑ p ∈ S, ((p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Real.log_inv]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
          have hps : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
            rw [Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by linarith) (by
              calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le)
          have hps_half : (p : ℝ) ^ (-s) ≤ 1 / 2 := by
            have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            linarith
          have habs : |(p : ℝ) ^ (-s)| ≤ 1 / 2 := by
            rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) (-s))]; exact hps_half
          have hstep := neg_log_one_sub_le_two ((p : ℝ) ^ (-s)) habs
          have hsq : ((p : ℝ) ^ (-s)) ^ 2 ≤ ((p : ℝ) ^ 2)⁻¹ := by
            rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hps 2
          linarith
  have hsq_sum : ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 1 :=
    sum_inv_sq_le_two S (fun p hp => (hS p hp).two_le)
  have hlog25 : (-1 : ℝ) ≤ Real.log (2 / 5 : ℝ) := by
    rw [← Real.log_exp (-1)]
    apply Real.log_le_log (Real.exp_pos _)
    rw [Real.exp_neg]
    have he : Real.exp 1 ≥ 2.5 := by
      have := Real.exp_one_gt_d9
      linarith
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2.5) he
    linarith
  have hsum_add : 2 * |M| + 5 ≤ ∑ p ∈ S, (1 + chi8 p) * (p : ℝ) ^ (-s) := by
    have h1 : ∑ p ∈ S, (chi8 p * (p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) =
        (∑ p ∈ S, chi8 p * (p : ℝ) ^ (-s)) + 2 * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ p ∈ S, ((p : ℝ) ^ (-s) + 2 * ((p : ℝ) ^ 2)⁻¹) =
        (∑ p ∈ S, (p : ℝ) ^ (-s)) + 2 * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h3 : ∑ p ∈ S, (1 + chi8 p) * (p : ℝ) ^ (-s) =
        (∑ p ∈ S, (p : ℝ) ^ (-s)) + ∑ p ∈ S, chi8 p * (p : ℝ) ^ (-s) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _; ring
    linarith
  have hupper : ∑ p ∈ S, (1 + chi8 p) * (p : ℝ) ^ (-s) ≤
      1 + 2 * ∑ p ∈ S.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ := by
    have hterm : ∀ p ∈ S, (1 + chi8 p) * (p : ℝ) ^ (-s) ≤
        (if p = 2 then 1 else 0) +
        (if p % 8 = 1 ∨ p % 8 = 7 then 2 * (p : ℝ)⁻¹ else 0) := by
      intro p hp
      have hp_prime := hS p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hps : (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_anti₀ (by linarith) (by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le)
      by_cases hp_eq2 : p = 2
      · subst hp_eq2
        simp only [ite_true, chi8_two, add_zero, one_mul, show ¬(2 % 8 = 1 ∨ 2 % 8 = 7) by omega,
          ite_false]
        have hps' : ((2 : ℕ) : ℝ) ^ (-s) ≤ 1 := hps.trans (by norm_num)
        linarith
      · have hodd : p % 2 = 1 := Nat.Prime.eq_two_or_odd hp_prime |>.resolve_left hp_eq2
        have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        simp only [hp_eq2, ite_false, zero_add]
        rcases hmod8 with h1 | h3 | h5 | h7
        · have hchi : chi8 p = 1 := by unfold chi8; simp [h1]
          rw [ite_eq_left (Or.inl h1), hchi]; linarith
        · have hchi : chi8 p = -1 := by unfold chi8; simp [h3]
          rw [ite_eq_right (by omega), hchi]; norm_num
        · have hchi : chi8 p = -1 := by unfold chi8; simp [h5]
          rw [ite_eq_right (by omega), hchi]; norm_num
        · have hchi : chi8 p = 1 := by unfold chi8; simp [h7]
          rw [ite_eq_left (Or.inr h7), hchi]; linarith
    have h2sum : ∑ p ∈ S, (if p = 2 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h2 : 2 ∈ S
      · rw [Finset.sum_ite_eq' S 2 (fun _ => (1 : ℝ)), ite_eq_left h2]
      · rw [Finset.sum_ite_eq' S 2 (fun _ => (1 : ℝ)), ite_eq_right h2]; norm_num
    have hpm1sum : ∑ p ∈ S, (if p % 8 = 1 ∨ p % 8 = 7 then 2 * (p : ℝ)⁻¹ else 0) =
        2 * ∑ p ∈ S.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact (Finset.sum_filter (s := S) (p := fun p => p % 8 = 1 ∨ p % 8 = 7)
        (f := fun p => 2 * (p : ℝ)⁻¹)).symm
    calc ∑ p ∈ S, (1 + chi8 p) * (p : ℝ) ^ (-s)
        ≤ ∑ p ∈ S, ((if p = 2 then (1 : ℝ) else 0) +
            (if p % 8 = 1 ∨ p % 8 = 7 then 2 * (p : ℝ)⁻¹ else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ p ∈ S, if p = 2 then (1 : ℝ) else 0) +
          (∑ p ∈ S, if p % 8 = 1 ∨ p % 8 = 7 then 2 * (p : ℝ)⁻¹ else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 2 * ∑ p ∈ S.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ := by
          rw [hpm1sum]; linarith
  refine ⟨N, ?_⟩
  have hMle : M ≤ |M| := le_abs_self M
  linarith

/-! ### Section 5: Main Theorem -/

lemma prod_sieve_small (P : ℕ) (hP : 3 ≤ P) :
    ∃ X : ℕ, max P 64 < X ∧
      ∏ p ∈ ((Finset.range (X + 1)).filter Nat.Prime).filter (fun p => P < p),
        (1 - 1 / (periodMod p : ℝ)) < Real.log 2 / (24 * Real.log (X : ℝ)) := by
  set S0 := (Finset.range (P + 1)).filter Nat.Prime
  set cP : ℝ := ∏ p ∈ S0, (1 - (p : ℝ)⁻¹)⁻¹
  have hcP_pos : 0 < cP := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    exact inv_pos.mpr (by have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2; linarith)
  set tail0 : ℝ := ∑ p ∈ S0.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹
  set M : ℝ := tail0 + Real.log (24 * cP / Real.log 2 + 1) + 1
  obtain ⟨N, hN⟩ := sum_primes_pm1_mod8_unbounded M
  set X : ℕ := max N (max P 64 + 1)
  have hN_le_X : N ≤ X := le_max_left _ _
  have hP_lt_X : P < X := lt_of_le_of_lt (le_max_left P 64) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have h64_lt_X : 64 < X := lt_of_le_of_lt (le_max_right P 64) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  refine ⟨X, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), ?_⟩
  set S_all := (Finset.range (X + 1)).filter Nat.Prime
  set S1 := S_all.filter (fun p => P < p)
  have hS1_prime : ∀ p ∈ S1, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hfactor : ∀ p ∈ S1,
      1 - 1 / (periodMod p : ℝ) ≤
        (1 - (p : ℝ)⁻¹) * (if p % 8 = 1 ∨ p % 8 = 7 then Real.exp (-(p : ℝ)⁻¹) else 1) := by
    intro p hp
    have hp_prime := hS1_prime p hp
    have hp_gt : P < p := (Finset.mem_filter.mp hp).2
    have hp3 : 3 ≤ p := by omega
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    unfold periodMod
    split_ifs with h8
    · have hp7 : 7 ≤ p := by omega
      have hhalf : ((p - 1) / 2 : ℕ) * 2 = p - 1 := by omega
      have hhalf_r : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
        have h1 : (((p - 1) / 2 : ℕ) : ℝ) * 2 = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hhalf
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        linarith
      have h1 : 1 - 1 / (((p - 1) / 2 : ℕ) : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ 2 := by
        rw [hhalf_r]
        have hp7r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h2 : 1 - 1 / (((p : ℝ) - 1) / 2) = ((p : ℝ) - 3) / ((p : ℝ) - 1) := by
          field_simp [hpm1.ne']; ring
        have h3 : (1 - (p : ℝ)⁻¹) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
          field_simp [hp_pos.ne']
        rw [h2, h3, div_le_div_iff₀ hpm1 (by positivity)]
        nlinarith
      have h2 : 1 - (p : ℝ)⁻¹ ≤ Real.exp (-(p : ℝ)⁻¹) := by
        have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
        linarith
      have h1p_nonneg : 0 ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hp_pos]; exact_mod_cast hp_prime.one_lt.le
        linarith
      calc 1 - 1 / (((p - 1) / 2 : ℕ) : ℝ)
          ≤ (1 - (p : ℝ)⁻¹) ^ 2 := h1
        _ = (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹) := sq _
        _ ≤ (1 - (p : ℝ)⁻¹) * Real.exp (-(p : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 h1p_nonneg
    · rw [mul_one, one_div]
      have hle : (p - 1 : ℕ) ≤ p := Nat.sub_le p 1
      have hpos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hinv : (p : ℝ)⁻¹ ≤ ((p - 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ hpos (by exact_mod_cast hle)
      linarith
  have hprod_le : ∏ p ∈ S1, (1 - 1 / (periodMod p : ℝ)) ≤
      (∏ p ∈ S1, (1 - (p : ℝ)⁻¹)) *
      Real.exp (-∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) := by
    calc ∏ p ∈ S1, (1 - 1 / (periodMod p : ℝ))
        ≤ ∏ p ∈ S1, ((1 - (p : ℝ)⁻¹) *
            (if p % 8 = 1 ∨ p % 8 = 7 then Real.exp (-(p : ℝ)⁻¹) else 1)) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have hp_gt : P < p := (Finset.mem_filter.mp hp).2
            have hpm : 1 ≤ periodMod p := periodMod_pos (by omega)
            have h1 : (1 : ℝ) ≤ (periodMod p : ℝ) := by exact_mod_cast hpm
            rw [sub_nonneg, div_le_one (by linarith)]
            exact h1
          · exact hfactor
      _ = (∏ p ∈ S1, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ S1, (if p % 8 = 1 ∨ p % 8 = 7 then Real.exp (-(p : ℝ)⁻¹) else 1) :=
          Finset.prod_mul_distrib
      _ = (∏ p ∈ S1, (1 - (p : ℝ)⁻¹)) *
          Real.exp (-∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) := by
          congr 1
          rw [← Finset.prod_filter, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hS_split : S_all = S0 ∪ S1 := by
    ext p
    simp only [S_all, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩
      rcases le_or_gt p P with hle | hgt
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨hlt, hp⟩, hgt⟩
    · rintro (⟨hlt, hp⟩ | ⟨⟨hlt, hp⟩, _⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hlt, hp⟩
  have hS_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_range] at hp0 hp1
    omega
  have hprod_S1 : ∏ p ∈ S1, (1 - (p : ℝ)⁻¹) ≤ cP / Real.log (X : ℝ) := by
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hharm := (log_le_harmonic X (by omega)).trans (prod_inv_one_sub_ge_harmonic X)
    have hprod_all : ∏ p ∈ S_all, (1 - (p : ℝ)⁻¹)⁻¹ =
        cP * ∏ p ∈ S1, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [hS_split, Finset.prod_union hS_disj]
    have hpos_S1 : 0 < ∏ p ∈ S1, (1 - (p : ℝ)⁻¹) := by
      apply Finset.prod_pos
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS1_prime p hp).two_le
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    rw [hprod_all, Finset.prod_inv_distrib] at hharm
    rw [le_div_iff₀ hlogX]
    have hmul := mul_le_mul_of_nonneg_left hharm hpos_S1.le
    have hcancel : (∏ p ∈ S1, (1 - (p : ℝ)⁻¹)) * (cP * (∏ p ∈ S1, (1 - (p : ℝ)⁻¹))⁻¹) = cP := by
      field_simp [hpos_S1.ne']
    linarith
  have hsum_pm1 : Real.log (24 * cP / Real.log 2 + 1) <
      ∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ := by
    have hsubN : ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => p % 8 = 1 ∨ p % 8 = 7) ⊆
        S_all.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) := by
      intro p hp
      simp only [S_all, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hle_all : M < ∑ p ∈ S_all.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹ :=
      lt_of_lt_of_le hN (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun _ _ _ => by positivity))
    have hsplit_pm : S_all.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) =
        S0.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) ∪ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7) := by
      rw [hS_split, Finset.filter_union]
    have hdisj_pm : Disjoint (S0.filter (fun p => p % 8 = 1 ∨ p % 8 = 7))
        (S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7)) :=
      hS_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hsplit_pm, Finset.sum_union hdisj_pm] at hle_all
    dsimp [M, tail0] at hle_all
    linarith
  have hexp_lt : Real.exp (-∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) <
      Real.log 2 / (24 * cP) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos_arg : 0 < 24 * cP / Real.log 2 + 1 := by positivity
    have h1 : 24 * cP / Real.log 2 + 1 <
        Real.exp (∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) := by
      rw [← Real.exp_log hpos_arg]
      exact Real.exp_lt_exp.mpr hsum_pm1
    rw [Real.exp_neg]
    have h2 : 24 * cP / Real.log 2 <
        Real.exp (∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) := by linarith
    have hinv := inv_strictAnti₀ (by positivity) h2
    simpa [inv_div] using hinv
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  calc ∏ p ∈ S1, (1 - 1 / (periodMod p : ℝ))
      ≤ (∏ p ∈ S1, (1 - (p : ℝ)⁻¹)) *
        Real.exp (-∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) := hprod_le
    _ ≤ (cP / Real.log (X : ℝ)) *
        Real.exp (-∑ p ∈ S1.filter (fun p => p % 8 = 1 ∨ p % 8 = 7), (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hprod_S1 (Real.exp_pos _).le
    _ < (cP / Real.log (X : ℝ)) * (Real.log 2 / (24 * cP)) :=
        mul_lt_mul_of_pos_left hexp_lt (div_pos hcP_pos hlogX)
    _ = Real.log 2 / (24 * Real.log (X : ℝ)) := by field_simp [hcP_pos.ne']

end GranvilleSoundararajanProof

/--
Suppose that every odd $n > 1$ is the sum of a squarefree number and a power of 2. Then the set of
primes $p$ such that $2^p \not\equiv 2 \pmod{p^2}$ (the non-Wieferich primes) is infinite.
This follows from Theorem 1 in [GrSo98].
-/
theorem erdos_11.variants.granville_soundararajan
    (H : ∀ (n : ℕ), Odd n → 1 < n → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l) :
    {p : ℕ | p.Prime ∧ ¬ 2 ^ p ≡ 2 [MOD p ^ 2]}.Infinite := by
  classical
  open GranvilleSoundararajanProof in
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨P, hP3, hP_wief⟩ : ∃ P : ℕ, 3 ≤ P ∧
      ∀ p : ℕ, p.Prime → P < p → 2 ^ p ≡ 2 [MOD p ^ 2] := by
    refine ⟨hfin.toFinset.sup id + 3, by omega, fun p hp hpgt => ?_⟩
    by_contra hnw
    have hmem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hp, hnw⟩
    have hle : p ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  obtain ⟨X, hX_gt, hprod_small⟩ := prod_sieve_small P hP3
  have hP_lt_X : P < X := lt_of_le_of_lt (le_max_left P 64) hX_gt
  have h64_lt_X : 64 < X := lt_of_le_of_lt (le_max_right P 64) hX_gt
  set L : ℕ := 8 * X
  set S1 : Finset ℕ := ((Finset.range (X + 1)).filter Nat.Prime).filter (fun p => P < p)
  have hS1_prime : ∀ p ∈ S1, p.Prime := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hS1_gtP : ∀ p ∈ S1, P < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hS1_pos : ∀ p ∈ S1, 0 < periodMod p := fun p hp => periodMod_pos (by have := hS1_gtP p hp; omega)
  obtain ⟨a, _, hU_card⟩ := exists_sieve_residues S1 hS1_pos L
  set U : Finset ℕ := (Finset.range L).filter (fun l => ∀ p ∈ S1, l % periodMod p ≠ a p)
  set R : ℕ := U.card
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by dsimp [L]; omega)
  have h2X2_pos : (0 : ℝ) < ((2 * X ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * X ^ 2)
  have hR_bound : (R : ℝ) * Real.log ((2 * X ^ 2 : ℕ) : ℝ) < (X : ℝ) * Real.log 2 := by
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hR_lt : (R : ℝ) < (L : ℝ) * (Real.log 2 / (24 * Real.log (X : ℝ))) :=
      lt_of_le_of_lt hU_card (mul_lt_mul_of_pos_left hprod_small hL_pos)
    have hlog_le : Real.log ((2 * X ^ 2 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have h1 : ((2 * X ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 3 := by
        push_cast
        have hX64 : (64 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 64 ≤ X)
        nlinarith
      calc Real.log ((2 * X ^ 2 : ℕ) : ℝ)
          ≤ Real.log ((X : ℝ) ^ 3) := Real.log_le_log h2X2_pos h1
        _ = 3 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    have hL_cast : (L : ℝ) = 8 * (X : ℝ) := by dsimp [L]; push_cast; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (R : ℝ) * Real.log ((2 * X ^ 2 : ℕ) : ℝ)
        ≤ (R : ℝ) * (3 * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg R)
      _ < ((8 * (X : ℝ)) * (Real.log 2 / (24 * Real.log (X : ℝ)))) * (3 * Real.log (X : ℝ)) := by
          rw [← hL_cast]
          exact mul_lt_mul_of_pos_right hR_lt (by positivity)
      _ = (X : ℝ) * Real.log 2 := by field_simp [hlogX_pos.ne']; ring
  have hR_le_X : R ≤ X := by
    have h2X2_ge : 2 ≤ 2 * X ^ 2 := by nlinarith
    have hlog_ge : Real.log 2 ≤ Real.log ((2 * X ^ 2 : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h2X2_ge)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : (R : ℝ) * Real.log 2 < (X : ℝ) * Real.log 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg R)) hR_bound
    have : (R : ℝ) < (X : ℝ) := lt_of_mul_lt_mul_right this hlog2_pos.le
    exact_mod_cast this.le
  set P_all2 : Finset ℕ := (Finset.range (2 * X ^ 2 + 1)).filter Nat.Prime
  set P_lo : Finset ℕ := P_all2.filter (fun q => q ≤ X)
  set P_hi : Finset ℕ := P_all2.filter (fun q => X < q)
  have hP_hi_card : R ≤ P_hi.card := by
    have hpi : 2 * X ≤ P_all2.card := card_primes_two_sq_ge X (by omega)
    have hsplit : P_all2 = P_lo ∪ P_hi := by
      ext q
      simp only [P_all2, P_lo, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hq⟩
        rcases le_or_gt q X with hle | hgt
        · exact Or.inl ⟨⟨hlt, hq⟩, hle⟩
        · exact Or.inr ⟨⟨hlt, hq⟩, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hlo_card : P_lo.card ≤ X := by
      have hsub : P_lo ⊆ Finset.Icc 1 X := by
        intro q hq
        simp only [P_lo, P_all2, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨hq.1.2.one_lt.le, hq.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcard_le : P_all2.card ≤ P_lo.card + P_hi.card := by
      rw [hsplit]; exact Finset.card_union_le P_lo P_hi
    omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hP_hi_card
  have hS2_prime : ∀ q ∈ S2, q.Prime := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hS2_sub hq)).1).2
  have hS2_gtX : ∀ q ∈ S2, X < q := fun q hq => (Finset.mem_filter.mp (hS2_sub hq)).2
  have hS2_le : ∀ q ∈ S2, q ≤ 2 * X ^ 2 := fun q hq =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hS2_sub hq)).1).1)
  have hS1_S2_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hle : q ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1)
    have hgt := hS2_gtX q hq2
    omega
  have hcard_eq : Fintype.card U = Fintype.card S2 := by
    simp only [Fintype.card_coe]; exact hS2_card.symm
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
  set T : Finset ℕ := insert 2 (S1 ∪ S2)
  have h2_notin : 2 ∉ S1 ∪ S2 := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · have hgt : P < 2 := hS1_gtP 2 h1; omega
    · have hgt : X < 2 := hS2_gtX 2 h2; omega
  let modFn : ℕ → ℕ := fun p => if p = 2 then 2 else p ^ 2
  let remFn : ℕ → ℕ := fun p =>
    if p = 2 then 1
    else if p ∈ S1 then 2 ^ (a p)
    else if hp2 : p ∈ S2 then 2 ^ ((e.symm ⟨p, hp2⟩ : U) : ℕ)
    else 0
  have hmod_ne : ∀ p ∈ T, modFn p ≠ 0 := by
    intro p hp
    dsimp [modFn]
    split_ifs with h2
    · decide
    · rcases Finset.mem_insert.mp hp with rfl | h12
      · exact absurd rfl h2
      · rcases Finset.mem_union.mp h12 with h1 | h2'
        · exact (pow_pos (hS1_prime p h1).pos 2).ne'
        · exact (pow_pos (hS2_prime p h2').pos 2).ne'
  have hmod_cop : (T : Set ℕ).Pairwise (Function.onFun Nat.Coprime modFn) := by
    intro p hp q hq hpq
    have hp_prime : p.Prime := by
      rcases Finset.mem_insert.mp hp with rfl | h12
      · exact Nat.prime_two
      · rcases Finset.mem_union.mp h12 with h1 | h2'
        · exact hS1_prime p h1
        · exact hS2_prime p h2'
    have hq_prime : q.Prime := by
      rcases Finset.mem_insert.mp hq with rfl | h12
      · exact Nat.prime_two
      · rcases Finset.mem_union.mp h12 with h1 | h2'
        · exact hS1_prime q h1
        · exact hS2_prime q h2'
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
    dsimp [Function.onFun, modFn]
    by_cases hp2 : p = 2 <;> by_cases hq2 : q = 2
    · exact absurd (hp2.trans hq2.symm) hpq
    · subst hp2
      simp only [ite_true, hq2, ite_false]
      exact hcop_pq.pow_right 2
    · subst hq2
      simp only [hp2, ite_false, ite_true]
      exact hcop_pq.pow_left 2
    · simp only [hp2, ite_false, hq2, ite_false]
      exact (hcop_pq.pow_left 2).pow_right 2
  obtain ⟨n0, hn0⟩ := Nat.chineseRemainderOfFinset remFn modFn T hmod_ne hmod_cop
  set Q : ℕ := ∏ p ∈ T, modFn p
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (hmod_ne p hp))
  set n : ℕ := n0 % Q + Q
  have hn_gt1 : 1 < n := by
    have h2Q : 2 ∣ Q := Finset.dvd_prod_of_mem modFn (Finset.mem_insert_self 2 _)
    have hQ2 : 2 ≤ Q := Nat.le_of_dvd hQ_pos h2Q
    omega
  have hn_modEq : ∀ p ∈ T, n ≡ remFn p [MOD modFn p] := by
    intro p hp
    have hdvd : modFn p ∣ Q := Finset.dvd_prod_of_mem modFn hp
    have h1 : n ≡ n0 % Q [MOD Q] := by
      dsimp [n]; rw [Nat.ModEq, Nat.add_mod_right]
    have h2 : n0 % Q ≡ n0 [MOD Q] := Nat.mod_modEq n0 Q
    exact ((h1.trans h2).of_dvd hdvd).trans (hn0 p hp)
  have hn_odd : Odd n := by
    have h2 := hn_modEq 2 (Finset.mem_insert_self 2 _)
    have hm2 : modFn 2 = 2 := rfl
    have hr2 : remFn 2 = 1 := rfl
    rw [hm2, hr2] at h2
    exact Nat.odd_iff.mpr h2
  have hn_lt : n < 2 ^ L := by
    have hQ1 : ∏ p ∈ S1, p ^ 2 ≤ 4 ^ (2 * X) := by
      have hsub : S1 ⊆ (Finset.range (X + 1)).filter Nat.Prime := Finset.filter_subset _ _
      calc ∏ p ∈ S1, p ^ 2
          = (∏ p ∈ S1, p) ^ 2 := Finset.prod_pow S1 2 (fun p => p)
        _ ≤ (∏ p ∈ (Finset.range (X + 1)).filter Nat.Prime, p) ^ 2 :=
            Nat.pow_le_pow_left (Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)) 2
        _ ≤ (4 ^ X) ^ 2 := Nat.pow_le_pow_left (prod_primes_le_four_pow X) 2
        _ = 4 ^ (2 * X) := by rw [← pow_mul, mul_comm]
    have hQ2 : ∏ q ∈ S2, q ^ 2 < 2 ^ (2 * X) := by
      have h1 : ∏ q ∈ S2, q ^ 2 ≤ (2 * X ^ 2) ^ (2 * R) := by
        calc ∏ q ∈ S2, q ^ 2
            = (∏ q ∈ S2, q) ^ 2 := Finset.prod_pow S2 2 (fun q => q)
          _ ≤ (∏ _q ∈ S2, (2 * X ^ 2)) ^ 2 :=
              Nat.pow_le_pow_left (Finset.prod_le_prod fun q hq => hS2_le q hq) 2
          _ = ((2 * X ^ 2) ^ R) ^ 2 := by rw [Finset.prod_const, hS2_card]
          _ = (2 * X ^ 2) ^ (2 * R) := by rw [← pow_mul, mul_comm R 2]
      have h2 : (((2 * X ^ 2) ^ (2 * R) : ℕ) : ℝ) < ((2 ^ (2 * X) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Real.log_lt_log_iff (pow_pos h2X2_pos (2 * R)) (by positivity),
          Real.log_pow, Real.log_pow]
        have hcastR : ((2 * R : ℕ) : ℝ) = 2 * (R : ℝ) := by push_cast; ring
        have hcastX : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
        rw [hcastR, hcastX]
        linarith
      have hlt_real : ((∏ q ∈ S2, q ^ 2 : ℕ) : ℝ) < ((2 ^ (2 * X) : ℕ) : ℝ) :=
        lt_of_le_of_lt (Nat.cast_le.mpr h1) h2
      exact Nat.cast_lt.mp hlt_real
    have hQ_eq : Q = 2 * (∏ p ∈ S1, p ^ 2) * (∏ q ∈ S2, q ^ 2) := by
      dsimp [Q, T]
      rw [Finset.prod_insert h2_notin, Finset.prod_union hS1_S2_disj]
      have hmod2 : modFn 2 = 2 := by simp [modFn]
      have hmodS1 : ∏ p ∈ S1, modFn p = ∏ p ∈ S1, p ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        have hne : p ≠ 2 := by have := hS1_gtP p hp; omega
        simp [modFn, hne]
      have hmodS2 : ∏ q ∈ S2, modFn q = ∏ q ∈ S2, q ^ 2 := by
        apply Finset.prod_congr rfl
        intro q hq
        have hne : q ≠ 2 := by have := hS2_gtX q hq; omega
        simp [modFn, hne]
      rw [hmod2, hmodS1, hmodS2, mul_assoc]
    have hQ_lt : Q < 2 ^ (6 * X + 1) := by
      rw [hQ_eq]
      have h4pow : 4 ^ (2 * X) = 2 ^ (4 * X) := by
        calc 4 ^ (2 * X) = (2 ^ 2) ^ (2 * X) := by norm_num
          _ = 2 ^ (4 * X) := by rw [← pow_mul]; ring_nf
      calc 2 * (∏ p ∈ S1, p ^ 2) * (∏ q ∈ S2, q ^ 2)
          < 2 * 4 ^ (2 * X) * 2 ^ (2 * X) := by
            have hpos : 0 < 2 * (∏ p ∈ S1, p ^ 2) := by
              have : 0 < ∏ p ∈ S1, p ^ 2 :=
                Finset.prod_pos (fun p hp => pow_pos (hS1_prime p hp).pos 2)
              omega
            exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hQ1))
              (Nat.mul_lt_mul_of_pos_left hQ2 (by positivity))
        _ = 2 ^ (6 * X + 1) := by rw [h4pow]; ring
    have hn_le : n < 2 * Q := by
      dsimp [n]
      have := Nat.mod_lt n0 hQ_pos
      omega
    calc n < 2 * Q := hn_le
      _ < 2 * 2 ^ (6 * X + 1) := Nat.mul_lt_mul_of_pos_left hQ_lt (by omega)
      _ = 2 ^ (6 * X + 2) := by rw [← pow_succ']
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by dsimp [L]; omega)
  obtain ⟨k, l, hk_sqf, hn_eq⟩ := H n hn_odd hn_gt1
  have hk_ne : k ≠ 0 := hk_sqf.ne_zero
  have hl_lt : l < L := by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ L ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hge
    omega
  by_cases hcov : ∃ p ∈ S1, l % periodMod p = a p
  · rcases hcov with ⟨p, hpS1, hmod⟩
    have hp_prime := hS1_prime p hpS1
    have hp_gtP := hS1_gtP p hpS1
    have hw := hP_wief p hp_prime hp_gtP
    have hper1 := two_pow_periodMod_modEq_one hp_prime (by omega) hw
    have h2l := two_pow_modEq_of_mod_eq hper1 hmod
    have hn_p := hn_modEq p (Finset.mem_insert_of_mem (Finset.mem_union_left S2 hpS1))
    have hp_ne2 : p ≠ 2 := by omega
    dsimp [modFn, remFn] at hn_p
    simp only [hp_ne2, ite_false, hpS1, ite_true] at hn_p
    have hcong : n ≡ 2 ^ l [MOD p ^ 2] := hn_p.trans h2l.symm
    have hdvd : p ^ 2 ∣ k := by
      have hge : 2 ^ l ≤ n := by omega
      have hsub := (Nat.modEq_iff_dvd' hge).mp hcong.symm
      have : n - 2 ^ l = k := by omega
      rwa [this] at hsub
    exact hp_prime.not_isUnit (hk_sqf p (by simpa [sq] using hdvd))
  · push Not at hcov
    have hlU : l ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_lt, hcov⟩
    set q : ℕ := (e ⟨l, hlU⟩ : ℕ)
    have hqS2 : q ∈ S2 := (e ⟨l, hlU⟩).2
    have hq_prime := hS2_prime q hqS2
    have hq_ne2 : q ≠ 2 := by have := hS2_gtX q hqS2; omega
    have hq_notin_S1 : q ∉ S1 := Finset.disjoint_right.mp hS1_S2_disj hqS2
    have hn_q := hn_modEq q (Finset.mem_insert_of_mem (Finset.mem_union_right S1 hqS2))
    dsimp [modFn, remFn] at hn_q
    simp only [hq_ne2, ite_false, hq_notin_S1, dite_eq_left hqS2] at hn_q
    have he_symm : ((e.symm ⟨q, hqS2⟩ : U) : ℕ) = l := by
      have : e.symm ⟨q, hqS2⟩ = ⟨l, hlU⟩ := by
        dsimp [q]; exact e.symm_apply_apply ⟨l, hlU⟩
      rw [this]
    rw [he_symm] at hn_q
    have hdvd : q ^ 2 ∣ k := by
      have hge : 2 ^ l ≤ n := by omega
      have hsub := (Nat.modEq_iff_dvd' hge).mp hn_q.symm
      have : n - 2 ^ l = k := by omega
      rwa [this] at hsub
    exact hq_prime.not_isUnit (hk_sqf q (by simpa [sq] using hdvd))

end Erdos11
