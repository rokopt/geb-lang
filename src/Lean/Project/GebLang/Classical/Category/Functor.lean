/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Functor
public import Mathlib.CategoryTheory.Functor.Category

/-!
# Equality of {name}`CategoryTheory.Category` instantiations for functor categories

We show that our constructive definition of {name}`CategoryTheory.Category` for
functor categories is definitionally equal to mathlib's instance (which depends
unnecessarily on {name}`Classical.choice`).
-/

namespace GebLang.Category

open CategoryTheory (Category)

namespace ConstructiveFunctorCat

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} {D : Type u₂}
variable [CCat : Category.{v₁, u₁} C] [DCat : Category.{v₂, u₂} D]

/--
Definitional equality of constructive and classical category instantiations
for functor categories.
-/
public theorem constructiveFunctorCatCategory_eq_functorCategory :
    @ConstructiveFunctorCat.category.{u₁, u₂, v₁, v₂} C D CCat DCat =
    @CategoryTheory.Functor.category.{v₁, v₂, u₁, u₂} C CCat D DCat :=
  rfl

end ConstructiveFunctorCat

end GebLang.Category
