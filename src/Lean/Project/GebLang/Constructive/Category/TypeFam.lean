/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.CategoryTheory.Category.Basic

/-! # Type families

Families of {lean}`Type`s indexed by individual {lean}`Type`s, as a category.
-/

open CategoryTheory

universe u

namespace GebLang.Constructive.Category.TypeFam.FamSl

/-- A slice object of {lean}`Type u` as a type family. -/
@[expose]
public def Obj (X : Type u) : Type (u + 1) := X → Type u

/-- A slice morphism of {lean}`Type u` as a type family. -/
@[expose]
public def Hom {X : Type u} (A B : Obj X) : Type u := (x : X) → A x → B x

/-- The identity of a {lean}`FamSl.Obj`. -/
@[expose]
public def id {X : Type u} (A : Obj X) : Hom A A := fun x ↦ _root_.id (α := A x)

/-- The composition of a {lean}`FamSl.Obj`. -/
@[expose]
public def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Underlying quiver for {lit}`FamSl`. -/
public instance famSlQuiv (X : Type u) : Quiver (Obj X) where
  Hom := Hom

/-- Category data for {lit}`FamSl`. -/
public instance famSlCStr (X : Type u) : CategoryStruct.{u, u + 1} (Obj X) where
  id := id
  comp := comp

/-- Left-identity for {lit}`FamSl`. -/
public theorem id_comp {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp (𝟙 A) f = f :=
  funext <| fun _ ↦ rfl

/-- Right-identity for {lit}`FamSl`. -/
public theorem comp_id {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp f (𝟙 B) = f :=
  funext <| fun _ ↦ rfl

/-- Associativity for {lit}`FamSl`. -/
public theorem assoc {X : Type u} {A B C D : Obj X} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
  (f ≫ g) ≫ h = f ≫ g ≫ h :=
    funext <| fun _ ↦ rfl

/-- Category instance for {lit}`FamSl`. -/
public instance famSlCat (X : Type u) : LargeCategory.{u} (Obj X) where
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end GebLang.Constructive.Category.TypeFam.FamSl
