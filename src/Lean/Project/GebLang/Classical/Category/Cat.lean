/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-! # Equality of {lean}`CategoryTheory.Category` instances for {lean}`CategoryTheory.Cat`

We show that our constructive instance of {lean}`CategoryTheory.Category` for
{lean}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
is definitionally equal to mathlib's version (which depends unnecessarily
on {lean}`Classical.choice`).
-/

namespace GebLang.Classical.Category.Cat

open GebLang.Constructive.Category

/-- Definitional equality of constructive and classical category instances
for the category of categories. -/
public theorem cat_eq :
  ConstructiveCat.constructiveCategory.{u, v} = CategoryTheory.Cat.category.{v, u} :=
    Eq.refl ConstructiveCat.constructiveCategory

end GebLang.Classical.Category.Cat
