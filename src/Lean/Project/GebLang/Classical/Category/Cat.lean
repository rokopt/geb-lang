/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-!
# Equality of {name}`CategoryTheory.Category` instantiations for {name}`CategoryTheory.Cat`

We show that our constructive definition of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
is definitionally equal to mathlib's instance (which depends unnecessarily
on {name}`Classical.choice`).
-/

namespace GebLang.Category.ConstructiveCat

universe u v

/--
Definitional equality of constructive and classical category instantiations
for the category of categories.
-/
public theorem constructiveCatCategory_eq_catCategory :
    ConstructiveCat.category.{u, v} = CategoryTheory.Cat.category.{v, u} :=
  rfl

end GebLang.Category.ConstructiveCat
