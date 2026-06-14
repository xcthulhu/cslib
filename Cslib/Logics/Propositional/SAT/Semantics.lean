/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import Cslib.Logics.Propositional.Defs

/-! # SAT semantics for propositional logic

Boolean valuation semantics for the propositional logic syntax in `Cslib.Logic.PL`.
-/

@[expose] public section

universe u

namespace Cslib.Logic.PL.SAT

variable {Atom : Type u} [Bot Atom] [DecidableEq Atom]

/-- A propositional model is a Boolean valuation of atoms. -/
abbrev Model (Atom : Type u) := Atom → Bool

/-- Evaluate a proposition in a Boolean model.

The atom `⊥` is reserved for falsum and therefore evaluates to `false` regardless of the model.
-/
def eval (𝔐 : Model Atom) : Proposition Atom → Bool
  | .atom x => if x = ⊥ then false else 𝔐 x
  | .and ϕ ψ => eval 𝔐 ϕ && eval 𝔐 ψ
  | .or ϕ ψ => eval 𝔐 ϕ || eval 𝔐 ψ
  | .impl ϕ ψ => !(eval 𝔐 ϕ) || eval 𝔐 ψ

/-- Tarskian satisfaction for the Boolean semantics. -/
def Satisfies (𝔐 : Model Atom) (ϕ : Proposition Atom) : Prop :=
  eval 𝔐 ϕ = true

@[inherit_doc] scoped infix:50 " ⊨ " => Satisfies

@[simp]
theorem eval_falsum (𝔐 : Model Atom) : eval 𝔐 (⊥ : Proposition Atom) = false := by
  simp [eval]

@[simp]
theorem not_satisfies_falsum (𝔐 : Model Atom) : ¬𝔐 ⊨ (⊥ : Proposition Atom) := by
  simp [Satisfies]

@[simp]
theorem eval_top (𝔐 : Model Atom) : eval 𝔐 (⊤ : Proposition Atom) = true := by
  by_cases h : (default : Atom) = ⊥
  · simp [eval, h]
  · cases h𝔐 : 𝔐 default <;> simp [eval, h, h𝔐]

end Cslib.Logic.PL.SAT
