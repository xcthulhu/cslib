/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import Cslib.Logics.Propositional.SAT.CNF

/-! # Tseitin transformation

The Tseitin transformation converts a propositional formula into an equisatisfiable CNF.
-/

@[expose] public section

universe u

namespace Cslib.Logic.PL.SAT

variable {Atom : Type u} [Bot Atom] [DecidableEq Atom]

namespace Tseitin

/-- CNF clauses enforcing `ϕ ↔ ψ ∧ χ`. -/
def andClauses (ϕ ψ χ : Proposition Atom) : CNF (Proposition Atom) :=
  [[.neg ϕ, .pos ψ], [.neg ϕ, .pos χ], [.neg ψ, .neg χ, .pos ϕ]]

/-- CNF clauses enforcing `ϕ ↔ ψ ∨ χ`. -/
def orClauses (ϕ ψ χ : Proposition Atom) : CNF (Proposition Atom) :=
  [[.neg ϕ, .pos ψ, .pos χ], [.neg ψ, .pos ϕ], [.neg χ, .pos ϕ]]

/-- CNF clauses enforcing `ϕ ↔ ψ → χ`. -/
def implClauses (ϕ ψ χ : Proposition Atom) : CNF (Proposition Atom) :=
  [[.neg ϕ, .neg ψ, .pos χ], [.pos ψ, .pos ϕ], [.neg χ, .pos ϕ]]

/-- Definition clauses for all compound subformulas of a formula. -/
def definitions : Proposition Atom → CNF (Proposition Atom)
  | .atom _ => []
  | .and ϕ ψ => andClauses (ϕ ∧ ψ) ϕ ψ ++ (definitions ϕ ++ definitions ψ)
  | .or ϕ ψ => orClauses (ϕ ∨ ψ) ϕ ψ ++ (definitions ϕ ++ definitions ψ)
  | .impl ϕ ψ => implClauses (ϕ → ψ) ϕ ψ ++ (definitions ϕ ++ definitions ψ)

/-- Tseitin CNF for a formula. -/
def transform (ϕ : Proposition Atom) : CNF (Proposition Atom) :=
  [[.pos ϕ]] ++ definitions ϕ

/-- Restrict a valuation of definitional atoms to the original atoms. -/
def restrictModel (𝔐 : Model (Proposition Atom)) : Model Atom :=
  fun x => 𝔐 (pure x)

/-- Extend a valuation of original atoms by giving each definitional atom its semantic value. -/
def definitionalModel (𝔐 : Model Atom) : Model (Proposition Atom) :=
  fun ϕ => eval 𝔐 ϕ

@[simp]
theorem evalAtom_definitionalModel (𝔐 : Model Atom) (ϕ : Proposition Atom) :
    Literal.evalAtom (definitionalModel 𝔐) ϕ = eval 𝔐 ϕ := by
  by_cases h : ϕ = ⊥
  · subst h
    simp [Literal.evalAtom]
  · simp [Literal.evalAtom, definitionalModel, h]

@[simp]
theorem evalAtom_restrictModel_atom (𝔐 : Model (Proposition Atom)) (x : Atom) :
    Literal.evalAtom 𝔐 (pure x) = eval (restrictModel 𝔐) (pure x) := by
  change Literal.evalAtom 𝔐 (.atom x) = eval (restrictModel 𝔐) (.atom x)
  by_cases h : x = ⊥
  · subst h
    change Literal.evalAtom 𝔐 (⊥ : Proposition Atom) =
      eval (restrictModel 𝔐) (⊥ : Proposition Atom)
    simp [Literal.evalAtom, eval]
  · have hx : (Proposition.atom x : Proposition Atom) ≠ ⊥ := by
      intro hx
      apply h
      change Proposition.atom x = Proposition.atom (⊥ : Atom) at hx
      injection hx
    simp [Literal.evalAtom, restrictModel, eval, h, hx]
    rfl

@[simp]
theorem eval_andClauses_definitionalModel (𝔐 : Model Atom) (ϕ ψ : Proposition Atom) :
    CNF.eval (definitionalModel 𝔐) (andClauses (ϕ ∧ ψ) ϕ ψ) = true := by
  cases hϕ : eval 𝔐 ϕ <;> cases hψ : eval 𝔐 ψ <;>
    simp [andClauses, CNF.eval, Clause.eval, Literal.eval, eval, hϕ, hψ]

@[simp]
theorem eval_orClauses_definitionalModel (𝔐 : Model Atom) (ϕ ψ : Proposition Atom) :
    CNF.eval (definitionalModel 𝔐) (orClauses (ϕ ∨ ψ) ϕ ψ) = true := by
  cases hϕ : eval 𝔐 ϕ <;> cases hψ : eval 𝔐 ψ <;>
    simp [orClauses, CNF.eval, Clause.eval, Literal.eval, eval, hϕ, hψ]

@[simp]
theorem eval_implClauses_definitionalModel (𝔐 : Model Atom) (ϕ ψ : Proposition Atom) :
    CNF.eval (definitionalModel 𝔐) (implClauses (ϕ → ψ) ϕ ψ) = true := by
  cases hϕ : eval 𝔐 ϕ <;> cases hψ : eval 𝔐 ψ <;>
    simp [implClauses, CNF.eval, Clause.eval, Literal.eval, eval, hϕ, hψ]

private theorem and_of_clause_conditions {root left right : Bool}
    (h : (root = false ∨ left = true) ∧
      (root = false ∨ right = true) ∧
      (left = false ∨ right = false ∨ root = true)) :
    root = (left && right) := by
  revert h
  cases root <;> cases left <;> cases right <;> decide

private theorem or_of_clause_conditions {root left right : Bool}
    (h : (root = false ∨ left = true ∨ right = true) ∧
      (left = false ∨ root = true) ∧
      (right = false ∨ root = true)) :
    root = (left || right) := by
  revert h
  cases root <;> cases left <;> cases right <;> decide

private theorem impl_of_clause_conditions {root left right : Bool}
    (h : (root = false ∨ left = false ∨ right = true) ∧
      (left = true ∨ root = true) ∧
      (right = false ∨ root = true)) :
    root = (!left || right) := by
  revert h
  cases root <;> cases left <;> cases right <;> decide

private theorem evalAtom_and_of_eval_andClauses {𝔐 : Model (Proposition Atom)}
    {ϕ ψ : Proposition Atom}
    (h : CNF.eval 𝔐 (andClauses (ϕ ∧ ψ) ϕ ψ) = true) :
    Literal.evalAtom 𝔐 (ϕ ∧ ψ) = (Literal.evalAtom 𝔐 ϕ && Literal.evalAtom 𝔐 ψ) := by
  apply and_of_clause_conditions
  simpa [andClauses, CNF.eval, Clause.eval, Literal.eval] using h

private theorem evalAtom_or_of_eval_orClauses {𝔐 : Model (Proposition Atom)}
    {ϕ ψ : Proposition Atom}
    (h : CNF.eval 𝔐 (orClauses (ϕ ∨ ψ) ϕ ψ) = true) :
    Literal.evalAtom 𝔐 (ϕ ∨ ψ) = (Literal.evalAtom 𝔐 ϕ || Literal.evalAtom 𝔐 ψ) := by
  apply or_of_clause_conditions
  simpa [orClauses, CNF.eval, Clause.eval, Literal.eval] using h

private theorem evalAtom_impl_of_eval_implClauses {𝔐 : Model (Proposition Atom)}
    {ϕ ψ : Proposition Atom}
    (h : CNF.eval 𝔐 (implClauses (ϕ → ψ) ϕ ψ) = true) :
    Literal.evalAtom 𝔐 (ϕ → ψ) = (!(Literal.evalAtom 𝔐 ϕ) || Literal.evalAtom 𝔐 ψ) := by
  apply impl_of_clause_conditions
  simpa [implClauses, CNF.eval, Clause.eval, Literal.eval] using h

theorem eval_definitions_definitionalModel (𝔐 : Model Atom) (ϕ : Proposition Atom) :
    CNF.eval (definitionalModel 𝔐) (definitions ϕ) = true := by
  induction ϕ with
  | atom _ => simp [definitions, CNF.eval]
  | and ϕ ψ ihϕ ihψ =>
      simp [definitions, CNF.eval_append, ihϕ, ihψ]
  | or ϕ ψ ihϕ ihψ =>
      simp [definitions, CNF.eval_append, ihϕ, ihψ]
  | impl ϕ ψ ihϕ ihψ =>
      simp [definitions, CNF.eval_append, ihϕ, ihψ]

theorem evalAtom_eq_eval_restrict_of_definitions {𝔐 : Model (Proposition Atom)}
    {ϕ : Proposition Atom} (h : CNF.eval 𝔐 (definitions ϕ) = true) :
    Literal.evalAtom 𝔐 ϕ = eval (restrictModel 𝔐) ϕ := by
  induction ϕ with
  | atom x => exact evalAtom_restrictModel_atom 𝔐 x
  | and ϕ ψ ihϕ ihψ =>
      have h' : CNF.eval 𝔐 (andClauses (ϕ ∧ ψ) ϕ ψ) = true ∧
          CNF.eval 𝔐 (definitions ϕ) = true ∧
          CNF.eval 𝔐 (definitions ψ) = true := by
        simpa [definitions, CNF.eval_append] using h
      rcases h' with ⟨hClauses, hϕ, hψ⟩
      rw [evalAtom_and_of_eval_andClauses hClauses, ihϕ hϕ, ihψ hψ]
      simp [eval]
  | or ϕ ψ ihϕ ihψ =>
      have h' : CNF.eval 𝔐 (orClauses (ϕ ∨ ψ) ϕ ψ) = true ∧
          CNF.eval 𝔐 (definitions ϕ) = true ∧
          CNF.eval 𝔐 (definitions ψ) = true := by
        simpa [definitions, CNF.eval_append] using h
      rcases h' with ⟨hClauses, hϕ, hψ⟩
      rw [evalAtom_or_of_eval_orClauses hClauses, ihϕ hϕ, ihψ hψ]
      simp [eval]
  | impl ϕ ψ ihϕ ihψ =>
      have h' : CNF.eval 𝔐 (implClauses (ϕ → ψ) ϕ ψ) = true ∧
          CNF.eval 𝔐 (definitions ϕ) = true ∧
          CNF.eval 𝔐 (definitions ψ) = true := by
        simpa [definitions, CNF.eval_append] using h
      rcases h' with ⟨hClauses, hϕ, hψ⟩
      rw [evalAtom_impl_of_eval_implClauses hClauses, ihϕ hϕ, ihψ hψ]
      simp [eval]

theorem eval_transform_definitionalModel {𝔐 : Model Atom} {ϕ : Proposition Atom}
    (h : eval 𝔐 ϕ = true) :
    CNF.eval (definitionalModel 𝔐) (transform ϕ) = true := by
  simp [transform, CNF.eval, Clause.eval, Literal.eval, eval_definitions_definitionalModel, h]

theorem eval_of_eval_transform {𝔐 : Model (Proposition Atom)} {ϕ : Proposition Atom}
    (h : CNF.eval 𝔐 (transform ϕ) = true) :
    eval (restrictModel 𝔐) ϕ = true := by
  have h' : Literal.evalAtom 𝔐 ϕ = true ∧ CNF.eval 𝔐 (definitions ϕ) = true := by
    simpa [transform, CNF.eval, Clause.eval, Literal.eval] using h
  rcases h' with ⟨hroot, hdefs⟩
  rw [← evalAtom_eq_eval_restrict_of_definitions hdefs]
  exact hroot

theorem satisfiable_transform_of_satisfiable {ϕ : Proposition Atom}
    (h : ∃ 𝔐 : Model Atom, eval 𝔐 ϕ = true) :
    CNF.Satisfiable (transform ϕ) := by
  rcases h with ⟨𝔐, h𝔐⟩
  exact ⟨definitionalModel 𝔐, eval_transform_definitionalModel h𝔐⟩

theorem satisfiable_of_satisfiable_transform {ϕ : Proposition Atom}
    (h : CNF.Satisfiable (transform ϕ)) :
    ∃ 𝔐 : Model Atom, eval 𝔐 ϕ = true := by
  rcases h with ⟨𝔐, h𝔐⟩
  exact ⟨restrictModel 𝔐, eval_of_eval_transform h𝔐⟩

/-- The Tseitin transformation is equisatisfiable with the original formula. -/
theorem satisfiable_transform_iff (ϕ : Proposition Atom) :
    (∃ 𝔐 : Model Atom, eval 𝔐 ϕ = true) ↔ CNF.Satisfiable (transform ϕ) := by
  constructor
  · exact satisfiable_transform_of_satisfiable
  · exact satisfiable_of_satisfiable_transform

end Tseitin

end Cslib.Logic.PL.SAT
