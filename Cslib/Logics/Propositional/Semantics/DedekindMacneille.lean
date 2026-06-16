/-
Copyright (c) 2026 Yijun Yuan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yijun Yuan
-/
module

public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Closure
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

/-!
This file provides a small amount of order-theoretic infrastructure around the Dedekind–MacNeille
completion.

The Dedekind–MacNeille completion of a poset `α` is the complete lattice obtained by closing sets
under the Galois connection between lower and upper bounds. In this project it is used as a
convenient ambient complete lattice in which certain “quotient” constructions can safely take the
value `⊤` (e.g. to model division by zero).

Main contents:
- A `CompleteLattice` instance for the type of closed sets of a closure operator.
- Definitions of the Dedekind–MacNeille Galois connection, the induced closure operator, and the
  completion.
- A Heyting algebra instance for the completion of a generalized Heyting algebra.
- Order structure instances for the completion when `α` is linearly ordered.
- An order embedding `coe' : α ↪o DedekindMacNeilleCompletion α` and a coercion `Coe`.
- A universal property statement `univ_prop_DedekindMacNeilleCompletion` for extending order
  embeddings.

This file lives in the `OrderTheory` namespace because it provides general tools independent of the
  specific Harder–Narasimhan game development.
-/

namespace OrderTheory

/--
The closed sets of a closure operator form a complete lattice.

Mathematically, if `T` is a closure operator on `Set α`, then its fixed points (closed sets) are
closed under bitrary intersections and under closure of unions, which yields `sInf`/`sSup`.

API note: we provide the full `CompleteLattice` instance for `ClosureOperator.Closeds T`, with order
given by subset inclusion on underlying sets.
-/
instance {α : Type*} [PartialOrder α] (T : ClosureOperator (Set α)) :
CompleteLattice (ClosureOperator.Closeds T) where
  top :=⟨Set.univ,ClosureOperator.isClosed_iff_closure_le.mpr fun ⦃a⦄ a ↦ trivial⟩
  le_top A := fun ⦃a⦄ a ↦ trivial
  bot := ⟨T ∅, ClosureOperator.isClosed_closure T ∅⟩
  bot_le A := by
    intro a ha
    simp only at *
    exact (ClosureOperator.IsClosed.closure_eq A.property) ▸
      (T.monotone <| Set.empty_subset A.val) ha
  inf A B := ⟨A.val ∩ B.val,ClosureOperator.isClosed_iff_closure_le.mpr fun x hx ↦
    (ClosureOperator.IsClosed.closure_eq A.property) ▸
    (ClosureOperator.IsClosed.closure_eq B.property) ▸
    ⟨(T.monotone <| Set.inter_subset_left) hx,(T.monotone <| Set.inter_subset_right) hx⟩⟩
  le_inf A B C h1 h2 := fun a ha ↦ ⟨h1 ha,h2 ha⟩
  inf_le_left A B := fun ⦃a⦄ b ↦ b.1
  inf_le_right A B := fun ⦃a⦄ b ↦ b.right
  sup A B := ⟨T (A.val ∪ B.val), ClosureOperator.isClosed_closure T (A.val ∪ B.val)⟩
  sup_le A B C h1 h2 := by
    intro a ha
    simp only at *
    exact (ClosureOperator.IsClosed.closure_eq C.property) ▸
      (T.monotone <| Set.union_subset h1 h2) ha
  le_sup_left := by
    intro A B
    nth_rw 1 [Subtype.coe_eq_of_eq_mk (ClosureOperator.IsClosed.closure_eq A.property).symm]
    exact ClosureOperator.monotone T Set.subset_union_left
  le_sup_right := by
    intro A B
    nth_rw 1 [Subtype.coe_eq_of_eq_mk (ClosureOperator.IsClosed.closure_eq B.property).symm]
    exact ClosureOperator.monotone T Set.subset_union_right
  sInf 𝒮 := by
    refine ⟨⋂ a ∈ 𝒮, a.val,ClosureOperator.isClosed_iff_closure_le.mpr fun x hx ↦ ?_⟩
    simp only [Set.mem_iInter, Subtype.forall] at *
    refine fun S hS hSb ↦ (ClosureOperator.IsClosed.closure_eq hS) ▸ T.monotone (fun x hx ↦ ?_) hx
    simp only [Set.mem_iInter, Subtype.forall] at hx
    exact hx S hS hSb
  isGLB_sInf 𝒮 := by
    refine ⟨?_, ?_⟩
    · intro A hA x hx
      simp only [Set.mem_iInter, Subtype.forall] at hx
      exact hx A.val A.property hA
    · intro B hB x hx
      simp only [Set.mem_iInter, Subtype.forall]
      intro S hS memS
      exact (hB memS) hx
  sSup 𝒮 := ⟨T (⋃ a ∈ 𝒮, a.val),ClosureOperator.isClosed_closure T (⋃ a ∈ 𝒮, a.val)⟩
  isLUB_sSup 𝒮 := by
    refine ⟨?_, ?_⟩
    · intro A hA x hx
      exact ClosureOperator.monotone T (Set.subset_biUnion_of_mem hA)
        ((ClosureOperator.IsClosed.closure_eq A.property).symm ▸ hx)
    · intro B hB x hx
      have hsub : (⋃ a ∈ 𝒮, a.val) ⊆ B.val := by
        intro y hy
        rw [Set.mem_iUnion₂] at hy
        rcases hy with ⟨S, hS_mem, hy_mem⟩
        exact (hB hS_mem) hy_mem
      have hclosed : T (⋃ a ∈ 𝒮, a.val) ⊆ B.val :=
        (ClosureOperator.IsClosed.closure_eq B.property) ▸ ClosureOperator.monotone T hsub
      exact hclosed hx


section DedekindMacNeille

/--
The Dedekind–MacNeille Galois connection.

The left adjoint sends a set `A` to its set of upper bounds (viewed in the order dual), and the
right adjoint sends a set of upper bounds back to the set of lower bounds.

This Galois connection is the standard starting point for defining the Dedekind–MacNeille closure.
-/
lemma DedekindMacNeilleConnection (α : Type*) [PartialOrder α] :
    GaloisConnection (fun A ↦ (OrderDual.toDual (upperBounds A)))
      (fun A : (Set α)ᵒᵈ ↦ lowerBounds A.ofDual) :=
  fun _ _ ↦ ⟨fun h _ ha ⦃_⦄ a_3 ↦ h a_3 ha, fun h _ ha ⦃_⦄ a_2 ↦ h a_2 ha⟩


/--
The Dedekind–MacNeille closure operator on `Set α`.

It is obtained from the Galois connection by the standard `GaloisConnection.closureOperator`
construction.
-/
def DedekindMacNeilleClosureOperator (α : Type*) [PartialOrder α] :
ClosureOperator (Set α) := GaloisConnection.closureOperator <| DedekindMacNeilleConnection α


/--
The Dedekind–MacNeille completion of `α`.

This is defined as the type of closed sets for the Dedekind–MacNeille closure operator.
It carries a complete lattice structure by the general instance above.
-/
abbrev DedekindMacNeilleCompletion (α : Type*) [PartialOrder α] :=
(DedekindMacNeilleClosureOperator α).Closeds


/--
The Dedekind–MacNeille completion is a complete lattice.

This is obtained by typeclass inference from the `Closeds` complete lattice instance.
-/
instance {α : Type*} [PartialOrder α] : CompleteLattice (DedekindMacNeilleCompletion α) :=
inferInstance

/--
If `α` is a linear order, then the completion is totally ordered.

API note: we provide `Std.Total` for `≤`, which is then used to build a `LinearOrder` instance.
-/
instance {α : Type*} [LinearOrder α] :
@Std.Total (DedekindMacNeilleCompletion α) instCompleteLatticeDedekindMacNeilleCompletion.le := by
  refine { total := fun ⟨A, hA⟩ ⟨B, hB⟩ ↦ ?_ }
  simp only [Subtype.mk_le_mk, Set.le_eq_subset]
  apply or_iff_not_imp_left.2
  intro h1
  rcases Set.not_subset_iff_exists_mem_notMem.1 h1 with ⟨a₀,ha₀⟩
  intro b hb
  rw [← hB] at hb
  simp only [GaloisConnection.lowerAdjoint_toFun, OrderDual.ofDual_toDual] at hb
  by_contra hc
  rw [← hA] at hc
  simp only [GaloisConnection.lowerAdjoint_toFun, OrderDual.ofDual_toDual] at hc
  unfold lowerBounds at hc
  simp only [Set.mem_setOf_eq, not_forall,  not_le] at hc
  rcases hc with ⟨a',ha'1,ha'2⟩
  have hhb : b ∈ upperBounds A := upperBounds_mono (fun ⦃a⦄ a ↦ a) (le_of_lt ha'2) ha'1
  have hB : B = lowerBounds (upperBounds B) := by
    nth_rw 1 [← hB]
    simp only [GaloisConnection.lowerAdjoint_toFun, OrderDual.ofDual_toDual]
  exact ha₀.2 <| hB ▸ lowerBounds_mono (fun ⦃a⦄ a ↦ a) (hhb ha₀.1) hb

--open Classical

/--
If `α` is linearly ordered, then the completion is linearly ordered.

This instance is noncomputable because we use classical decidability for `≤`.
The order is the inherited one from the complete lattice structure.
-/
noncomputable instance {α : Type*} [LinearOrder α] :
LinearOrder (DedekindMacNeilleCompletion α) := {
  instCompleteLatticeDedekindMacNeilleCompletion with
  le_total := by exact fun a b ↦ Std.le_total
  toDecidableLE := Classical.decRel LE.le
  min_def a b := by
    by_cases h : a ≤ b
    · simp only [h, inf_of_le_left, ↓reduceIte]
    · simp only [h, ↓reduceIte, inf_eq_right]
      simpa [h] using (Std.le_of_not_ge h)
  max_def a b := by
    by_cases h : a ≤ b
    · simp only [h, sup_of_le_right, ↓reduceIte]
    · simp only [h, ↓reduceIte, sup_eq_left]
      simpa only [h, false_or] using (Std.le_of_not_ge h)
  }

/--
If `α` is linearly ordered, the completion is a complete linear order.

API note: this bundles `CompleteLattice` with `LinearOrder`.
-/
noncomputable instance {α : Type*} [LinearOrder α] :
CompleteLinearOrder (DedekindMacNeilleCompletion α) :=
  {instLinearOrderDedekindMacNeilleCompletion, LinearOrder.toBiheytingAlgebra
    (DedekindMacNeilleCompletion α), instCompleteLatticeDedekindMacNeilleCompletion with}


/--
Order embedding of `α` into its Dedekind–MacNeille completion.

The map sends `x : α` to the principal down-set `Set.Iic x`, which is closed under the
Dedekind–MacNeille closure. Order preservation is `Set.Iic_subset_Iic`.

API note: this is provided as an `OrderEmbedding` so that monotonicity is built in.
-/
def coe' {α : Type*} [PartialOrder α] : α ↪o DedekindMacNeilleCompletion α := by
  have inj: ∀ x : α, (DedekindMacNeilleClosureOperator α).IsClosed (Set.Iic x) :=
    fun x ↦ Set.ext fun y ↦ ⟨fun hy ↦ hy (by simp only [upperBounds,
    GaloisConnection.lowerAdjoint_toFun, Set.mem_Iic, OrderDual.ofDual_toDual, Set.mem_setOf_eq,
    imp_self, implies_true]),fun hy x_1 ha ↦ ha hy⟩
  have : Function.Injective fun x ↦ (⟨Set.Iic x,inj x⟩ : DedekindMacNeilleCompletion α) := by
    intro a b hab
    simp only [Subtype.mk.injEq] at hab
    exact le_antisymm (hab ▸ Set.self_mem_Iic).out (hab.symm ▸ Set.self_mem_Iic).out
  use ⟨fun x ↦ ⟨Set.Iic x, inj x⟩,this⟩
  simp only [Function.Embedding.coeFn_mk, Subtype.mk_le_mk, Set.le_eq_subset, Set.Iic_subset_Iic,
    implies_true]


/--
Coercion from `α` to its Dedekind–MacNeille completion.

This allows writing `((x : α) : DedekindMacNeilleCompletion α)`.
-/
instance {α : Type*} [PartialOrder α] : Coe α (DedekindMacNeilleCompletion α) := ⟨coe'.toFun⟩

/--
Closed sets in the Dedekind-MacNeille completion are lower sets.
-/
lemma DedekindMacNeilleCompletion.mem_of_le {α : Type*} [PartialOrder α]
    {A : DedekindMacNeilleCompletion α} {x y : α} (hy : y ∈ A.val) (hxy : x ≤ y) :
    x ∈ A.val := by
  rw [← A.property]
  simp only [DedekindMacNeilleClosureOperator, GaloisConnection.lowerAdjoint_toFun,
    OrderDual.ofDual_toDual, lowerBounds, upperBounds, Set.mem_setOf_eq]
  intro z hz
  exact hxy.trans (hz hy)

@[simp]
lemma DedekindMacNeilleCompletion.coe_val {α : Type*} [PartialOrder α] (x : α) :
    (((x : α) : DedekindMacNeilleCompletion α).val) = Set.Iic x := rfl

@[simp]
lemma DedekindMacNeilleCompletion.coe_top {α : Type*} [PartialOrder α] [OrderTop α] :
    (((⊤ : α) : DedekindMacNeilleCompletion α)) = ⊤ := by
  apply Subtype.ext
  change Set.Iic (⊤ : α) = Set.univ
  simp

/--
Heyting implication on the Dedekind-MacNeille completion of a generalized Heyting algebra.

For closed sets `A` and `B`, `A ⇨ B` consists of the elements whose meet with every element of
`A` lies in `B`.
-/
noncomputable def DedekindMacNeilleCompletion.himp {α : Type*} [GeneralizedHeytingAlgebra α]
    (A B : DedekindMacNeilleCompletion α) : DedekindMacNeilleCompletion α where
  val := {x | ∀ y ∈ A.val, x ⊓ y ∈ B.val}
  property := by
    apply Set.ext
    intro x
    constructor
    · intro hx y hy
      rw [← B.property]
      simp only [DedekindMacNeilleClosureOperator, GaloisConnection.lowerAdjoint_toFun,
        OrderDual.ofDual_toDual, lowerBounds, upperBounds, Set.mem_setOf_eq]
      intro u hu
      have hupper : y ⇨ u ∈ upperBounds {z | ∀ y ∈ A.val, z ⊓ y ∈ B.val} := by
        intro z hz
        exact le_himp_iff.mpr (hu (hz y hy))
      have hx_le : x ≤ y ⇨ u := by
        simpa only [DedekindMacNeilleClosureOperator, GaloisConnection.lowerAdjoint_toFun,
          OrderDual.ofDual_toDual, lowerBounds, upperBounds, Set.mem_setOf_eq] using hx hupper
      exact le_himp_iff.mp hx_le
    · intro hx
      simp only [DedekindMacNeilleClosureOperator, GaloisConnection.lowerAdjoint_toFun,
        OrderDual.ofDual_toDual, lowerBounds, upperBounds, Set.mem_setOf_eq]
      intro u hu
      exact hu hx

noncomputable instance {α : Type*} [GeneralizedHeytingAlgebra α] :
    HeytingAlgebra (DedekindMacNeilleCompletion α) where
  __ := instCompleteLatticeDedekindMacNeilleCompletion
  himp := DedekindMacNeilleCompletion.himp
  le_himp_iff A B C := by
    constructor
    · intro h x hx
      change x ∈ A.val ∩ B.val at hx
      have hxC : x ⊓ x ∈ C.val := h hx.1 x hx.2
      simpa only [inf_idem] using hxC
    · intro h x hx y hy
      apply h
      change x ⊓ y ∈ A.val ∩ B.val
      exact ⟨DedekindMacNeilleCompletion.mem_of_le hx (show x ⊓ y ≤ x from inf_le_left),
        DedekindMacNeilleCompletion.mem_of_le hy (show x ⊓ y ≤ y from inf_le_right)⟩
  compl := fun A => DedekindMacNeilleCompletion.himp A ⊥
  himp_bot A := rfl

@[simp]
lemma DedekindMacNeilleCompletion.coe_inf {α : Type*} [GeneralizedHeytingAlgebra α]
    (x y : α) :
    (((x ⊓ y : α) : DedekindMacNeilleCompletion α)) =
      ((x : DedekindMacNeilleCompletion α) ⊓ (y : DedekindMacNeilleCompletion α)) := by
  apply Subtype.ext
  change Set.Iic (x ⊓ y) = Set.Iic x ∩ Set.Iic y
  rw [Set.Iic_inter_Iic]

@[simp]
lemma DedekindMacNeilleCompletion.coe_sup {α : Type*} [GeneralizedHeytingAlgebra α]
    (x y : α) :
    (((x ⊔ y : α) : DedekindMacNeilleCompletion α)) =
      ((x : DedekindMacNeilleCompletion α) ⊔ (y : DedekindMacNeilleCompletion α)) := by
  apply Subtype.ext
  apply Set.ext
  intro z
  constructor
  · intro hz
    have hxy : x ⊔ y ∈ ((x : DedekindMacNeilleCompletion α) ⊔
        (y : DedekindMacNeilleCompletion α)).val := by
      change x ⊔ y ∈ (DedekindMacNeilleClosureOperator α) (Set.Iic x ∪ Set.Iic y)
      simp only [DedekindMacNeilleClosureOperator, lowerBounds, upperBounds]
      intro u hu
      exact sup_le (hu (Or.inl le_rfl)) (hu (Or.inr le_rfl))
    exact DedekindMacNeilleCompletion.mem_of_le hxy hz
  · intro hz
    change z ∈ (DedekindMacNeilleClosureOperator α) (Set.Iic x ∪ Set.Iic y) at hz
    simp only [DedekindMacNeilleClosureOperator, lowerBounds, upperBounds] at hz
    exact hz (by
      intro w hw
      rcases hw with hw | hw
      · exact hw.trans le_sup_left
      · exact hw.trans le_sup_right)

@[simp]
lemma DedekindMacNeilleCompletion.coe_himp {α : Type*} [GeneralizedHeytingAlgebra α]
    (x y : α) :
    (((x ⇨ y : α) : DedekindMacNeilleCompletion α)) =
      ((x : DedekindMacNeilleCompletion α) ⇨ (y : DedekindMacNeilleCompletion α)) := by
  apply Subtype.ext
  apply Set.ext
  intro z
  change z ≤ x ⇨ y ↔ ∀ w ∈ Set.Iic x, z ⊓ w ∈ Set.Iic y
  constructor
  · intro hz w hw
    exact (inf_le_inf le_rfl hw).trans (le_himp_iff.mp hz)
  · intro hz
    exact le_himp_iff.mpr (hz x le_rfl)


/--
Universal property (extension) for the Dedekind–MacNeille completion.

Given an order embedding `f : α ↪o β` into a complete lattice `β`, this theorem produces an order
embedding `f' : DedekindMacNeilleCompletion α ↪o β` such that `f = f' ∘ coe'`.

API note: the constructed `f'` is defined by a `sSup` over lower bounds of upper bounds of the image
of `x`. The statement is used in the project to justify viewing the completion as a canonical
completion object.
-/
theorem univ_prop_DedekindMacNeilleCompletion
{α : Type*} [PartialOrder α] {β : Type*} [CompleteLattice β] (f : α ↪o β) :
∃ f' : DedekindMacNeilleCompletion α ↪o β, f = f' ∘ coe' := by
  let g := fun x : DedekindMacNeilleCompletion α ↦ sSup <| lowerBounds <| upperBounds <| f '' x.val
  have : ∀ (A B : DedekindMacNeilleCompletion α), g A ≤ g B ↔ A ≤ B := by
    refine fun A B ↦ ⟨?_,?_⟩
    · intro h
      by_contra!
      rcases (Set.not_subset.1 this) with ⟨a, haA, haB⟩
      have : ∃ u ∈ upperBounds B, ¬ a ≤ u := by
        by_contra!
        exact haB ((ClosureOperator.IsClosed.closure_eq B.property) ▸ this)
      refine (fun w ↦ this.choose_spec.2 (f.map_rel_iff'.1 w)) ?_
      have h₁ : f a ≤ g A := le_sSup fun u hu ↦ hu (Exists.intro a ⟨haA, rfl⟩)
      have h₂ : g B ≤ f (this.choose) := by
        refine sSup_le fun y hy ↦ hy ?_
        simp only [upperBounds, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Set.mem_setOf_eq, OrderEmbedding.le_iff_le]
        exact this.choose_spec.1.out
      exact le_trans h₁ <| le_trans h h₂
    · intro h
      simp only [upperBounds, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        sSup_le_iff, g]
      exact fun y hy ↦ hy.out fun w hw ↦ le_sSup fun ⦃a⦄ a ↦ a w (h hw)
  refine ⟨⟨⟨g,fun x y h ↦ le_antisymm ((this x y).1 <| (le_antisymm_iff.1 h).1)
    ((this y x).1 <| (le_antisymm_iff.1 h).2)⟩,?_⟩,?_⟩
  · simp only [Function.Embedding.coeFn_mk, Subtype.forall, Subtype.mk_le_mk, Set.le_eq_subset, g]
    exact fun x hx y hy ↦ this ⟨x, hx⟩ ⟨y, hy⟩
  · refine funext fun x ↦ ?_
    simp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, coe', Function.comp_apply, g]
    refine le_antisymm (le_sSup fun a ha ↦ ha.out <|
      Set.mem_image_of_mem f Set.self_mem_Iic) <| sSup_le fun _ hb ↦ hb ?_
    simp only [upperBounds, Set.mem_image, Set.mem_Iic, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_setOf_eq, OrderEmbedding.le_iff_le, imp_self, implies_true]

--TODO: joint-dense, meet-dense
end DedekindMacNeille

end OrderTheory
