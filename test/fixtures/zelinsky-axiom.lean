import FormalConjectures.Wikipedia.RefactorableNumber

-- Fixture: postulates the statement. Must be rejected by the lint.
axiom zelinsky : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture

theorem OMA.solution : type_of% @RefactorableNumber.zelinsky_refactorable_progression_conjecture := by
  exact zelinsky
