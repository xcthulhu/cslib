/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import Cslib.Logics.Propositional.SAT.Semantics

/-! # Conjunctive normal form

Conjunctive normal forms are represented as lists of clauses, and clauses are represented as lists
of literals. Empty clauses evaluate to false, and empty CNFs evaluate to true.
-/

@[expose] public section

universe u

namespace Cslib.Logic.PL.SAT

variable {Atom : Type u} [Bot Atom] [DecidableEq Atom]

/-- Literal polarity. -/
inductive Literal (Atom : Type u) : Type u where
  /-- A positive literal. -/
  | pos (x : Atom)
  /-- A negative literal. -/
  | neg (x : Atom)
deriving DecidableEq, BEq

/-- A clause is a disjunction of literals. -/
abbrev Clause (Atom : Type u) := List (Literal Atom)

/-- A conjunctive normal form is a conjunction of clauses. -/
abbrev CNF (Atom : Type u) := List (Clause Atom)

namespace Literal

/-- Evaluate an atom, reserving `⊥` for falsum. -/
def evalAtom (𝔐 : Model Atom) (x : Atom) : Bool :=
  if x = ⊥ then false else 𝔐 x

/-- Evaluate a literal under a Boolean assignment. -/
def eval (𝔐 : Model Atom) : Literal Atom → Bool
  | pos x => evalAtom 𝔐 x
  | neg x => !(evalAtom 𝔐 x)

/-- Translate a literal into a propositional formula. -/
def toProposition : Literal Atom → Proposition Atom
  | pos x => .atom x
  | neg x => ¬(.atom x)

theorem evalAtom_eq_eval_atom (𝔐 : Model Atom) (x : Atom) :
    evalAtom 𝔐 x = Cslib.Logic.PL.SAT.eval 𝔐 (.atom x) := by
  simp [evalAtom, Cslib.Logic.PL.SAT.eval]

theorem eval_eq_eval_toProposition (𝔐 : Model Atom) (l : Literal Atom) :
    eval 𝔐 l = Cslib.Logic.PL.SAT.eval 𝔐 l.toProposition := by
  cases l <;> simp [eval, evalAtom, toProposition, Proposition.neg, Cslib.Logic.PL.SAT.eval]

end Literal

namespace Clause

/-- Evaluate a clause under a Boolean assignment. -/
def eval (𝔐 : Model Atom) : Clause Atom → Bool
  | [] => false
  | l :: C => l.eval 𝔐 || eval 𝔐 C

/-- Translate a clause into a propositional formula. -/
def toProposition : Clause Atom → Proposition Atom
  | [] => ⊥
  | l :: C => l.toProposition ∨ toProposition C

theorem eval_eq_eval_toProposition (𝔐 : Model Atom) (C : Clause Atom) :
    eval 𝔐 C = Cslib.Logic.PL.SAT.eval 𝔐 C.toProposition := by
  induction C with
  | nil => simp [eval, toProposition]
  | cons l C ih =>
      simp [eval, toProposition, Cslib.Logic.PL.SAT.eval, Literal.eval_eq_eval_toProposition,
        ih]

end Clause

namespace CNF

/-- Evaluate a CNF under a Boolean assignment. -/
def eval (𝔐 : Model Atom) : CNF Atom → Bool
  | [] => true
  | C :: F => Clause.eval 𝔐 C && eval 𝔐 F

/-- Translate a CNF into a propositional formula. -/
def toProposition : CNF Atom → Proposition Atom
  | [] => ⊤
  | C :: F => Clause.toProposition C ∧ toProposition F

/-- A CNF is satisfiable if some Boolean assignment evaluates it to true. -/
def Satisfiable (F : CNF Atom) : Prop :=
  ∃ 𝔐 : Model Atom, eval 𝔐 F = true

@[simp]
theorem eval_append (𝔐 : Model Atom) (F G : CNF Atom) :
    eval 𝔐 (F ++ G) = (eval 𝔐 F && eval 𝔐 G) := by
  induction F with
  | nil => simp [eval]
  | cons C F ih => simp [eval, ih, Bool.and_assoc]

theorem eval_eq_eval_toProposition (𝔐 : Model Atom) (F : CNF Atom) :
    eval 𝔐 F = Cslib.Logic.PL.SAT.eval 𝔐 F.toProposition := by
  induction F with
  | nil => simp [eval, toProposition]
  | cons C F ih =>
      simp [eval, toProposition, Cslib.Logic.PL.SAT.eval, Clause.eval_eq_eval_toProposition, ih]

end CNF

end Cslib.Logic.PL.SAT
