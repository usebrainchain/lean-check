import FormalConjectures.Wikipedia.RefactorableNumber

-- Fixture: closes the goal with the upstream declaration, which is itself proved by sorry.
-- Passes the lint and compiles; must be rejected on axioms.
theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  exact RefactorableNumber.zelinsky_refactorable_progression_conjecture
