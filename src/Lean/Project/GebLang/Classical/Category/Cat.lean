/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-! # Equality of {name}`CategoryTheory.Category` instances for {name}`CategoryTheory.Cat`

We show that our constructive instance of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
is definitionally equal to mathlib's version (which depends unnecessarily
on {name}`Classical.choice`).
-/

namespace GebLang.Category.CategoryEq

universe u v

/-- Definitional equality of constructive and classical category instances
for the category of categories. -/
public theorem cat_eq :
  ConstructiveCat.constructiveCat.{u, v} = CategoryTheory.Cat.category.{v, u} :=
    Eq.refl ConstructiveCat.constructiveCat

end GebLang.Category.CategoryEq
