# Refactorable numbers recur in every progression that holds one

```lean explains
decl: RefactorableNumber.zelinsky_refactorable_progression_conjecture
commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
proof: 0bae6de1ea2c321641a35aef531ec9c8bcd1754db5697481887f8b77433a229e
open: Nat
```

A number n is refactorable when it is positive and its number of divisors, d(n), divides it. Zelinsky asked in 2002
whether every arithmetic progression that contains one refactorable number contains infinitely many. The proof
merged on Left to Solve answers yes in 23 lines, with one idea: multiply the refactorable number by a well-chosen
prime power.

## What is proved

For every modulus m of at least 1 and every refactorable n₀, there is a larger refactorable n with the same
remainder as n₀ modulo m. Repeating it gives infinitely many.

```lean step
cites: OMA.solution
claim: ∀ (m n₀ : ℕ), 1 ≤ m → n₀.IsRefactorable → ∃ n, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]
```

## Choose a prime

Take a prime p larger than n₀ that leaves remainder 1 when divided by m. Such primes always exist: this is the
special case of Dirichlet's theorem that Mathlib proves with cyclotomic polynomials. The candidate is
n = n₀ · p^(p−1).

```lean step
cites: Nat.exists_prime_gt_modEq_one
claim: ∀ {k : ℕ} (n : ℕ), k ≠ 0 → ∃ p, Nat.Prime p ∧ n < p ∧ p ≡ 1 [MOD k]
```

## The two factors share no prime

A power of a prime shares no factor with any positive number, so n₀ and p^(p−1) are coprime for every prime p.

```lean step
cites: OMA.solution/hcop
claim: ∀ (n₀ : ℕ), 0 < n₀ → ∀ (p : ℕ), Nat.Prime p → Nat.Coprime n₀ (p ^ (p - 1))
```

## Count the divisors of the prime power

The divisors of p^(p−1) are 1, p, p², …, p^(p−1): exactly p of them. This is where the exponent p − 1 comes from.

```lean step
cites: OMA.solution/hcard
claim: ∀ (p : ℕ), Nat.Prime p → 2 ≤ p → (p ^ (p - 1)).divisors.card = p
```

## Divisor counts multiply

For coprime numbers the divisor count is multiplicative, so d(n) = d(n₀) · d(p^(p−1)) = d(n₀) · p.

```lean step
cites: Nat.Coprime.card_divisors_mul
claim: ∀ {m n : ℕ}, Nat.Coprime m n → (m * n).divisors.card = m.divisors.card * n.divisors.card
```

## So d(n) divides n

d(n₀) divides n₀ because n₀ is refactorable, and p divides p^(p−1) because the exponent is at least 1. Multiplying
the two divisibilities gives d(n₀) · p dividing n₀ · p^(p−1), which is d(n) dividing n.

```lean step
cites: Nat.mul_dvd_mul
claim: ∀ {a b c d : ℕ}, a ∣ b → c ∣ d → a * c ∣ b * d
```

## n is larger than n₀

p^(p−1) is at least 2, since p is at least 2 and the exponent is at least 1. Multiplying n₀ by it gives a larger
number.

```lean step
cites: OMA.solution/hpow
claim: ∀ (p : ℕ), 2 ≤ p → (p ^ (p - 1)).divisors.card = p → 2 ≤ p ^ (p - 1)
```

## Same remainder modulo m

Because p ≡ 1 modulo m, every power of p is ≡ 1 as well; in particular p^(p−1) ≡ 1. Multiplying both sides by n₀
gives n ≡ n₀.

```lean step
cites: OMA.solution/h1
claim: ∀ (m p : ℕ), p ≡ 1 [MOD m] → p ^ (p - 1) ≡ 1 [MOD m]
```

```lean step
cites: Nat.ModEq.mul_left
claim: ∀ {n a b : ℕ} (c : ℕ), a ≡ b [MOD n] → c * a ≡ c * b [MOD n]
```

## Lemmas left out

```lean skip
OMA.solution/hp2: a prime is at least 2
Nat.Prime.two_le: a prime is at least 2
Nat.one_le_iff_ne_zero: 1 ≤ m says m is not 0
Nat.Coprime.pow_right: coprime to p means coprime to every power of p
Nat.coprime_comm: coprimality is symmetric
Nat.Prime.coprime_iff_not_dvd: a prime is coprime to exactly the numbers it does not divide
Nat.le_of_dvd: a divisor of a positive number is at most that number
not_le: not at most means greater
Nat.divisors_prime_pow: the divisors of a prime power are its smaller powers
Finset.card_map: relabelling a finite set keeps its size
Finset.card_range: the numbers below k are k in all
pow_one: p to the first power is p
Eq.symm: read pow_one right to left
Nat.pow_le_pow_right: a larger exponent gives a larger power
Nat.mul_pos: a product of positive numbers is positive
dvd_pow_self: p divides each of its positive powers
Nat.ModEq.pow: congruences can be raised to powers
```
