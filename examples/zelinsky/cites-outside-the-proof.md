# Five ways to cite what the proof does not contain

```lean explains
decl: RefactorableNumber.zelinsky_refactorable_progression_conjecture
commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
proof: 0bae6de1ea2c321641a35aef531ec9c8bcd1754db5697481887f8b77433a229e
open: Nat
```

## The open statement itself, which upstream leaves as sorry

```lean step
cites: RefactorableNumber.zelinsky_refactorable_progression_conjecture
claim: ∀ (m n₀ : ℕ), 1 ≤ m → n₀.IsRefactorable → ∃ n, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m]
```

## A true library fact the proof never uses

```lean step
cites: Finset.sum_range_id_mul_two
claim: ∀ (n : ℕ), (∑ i ∈ Finset.range n, i) * 2 = n * (n - 1)
```

## An axiom

```lean step
cites: propext
claim: ∀ {a b : Prop}, (a ↔ b) → a = b
```

## A have the proof does not have

```lean step
cites: OMA.solution/hbound
claim: ∀ (p : ℕ), 2 ≤ p
```

## A lemma that does not exist

```lean step
cites: Nat.refactorable_of_prime_pow
claim: ∀ (p : ℕ), Nat.Prime p → (p ^ (p - 1)).IsRefactorable
```
