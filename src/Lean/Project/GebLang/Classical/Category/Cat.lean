/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

/-!
# Equality of {name}`CategoryTheory.Category` instantiations for {name}`CategoryTheory.Cat`

We show that our constructive instantiation of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
is definitionally equal to mathlib's instance (which depends unnecessarily
on {name}`Classical.choice`). This builds on a constructive implementation of
functor composition, which we also show to be definitionally equal to mathlib's
choice-dependent version.
-/

namespace GebLang.Category.FunctorCompEq

open scoped CategoryTheory
open CategoryTheory (Category)

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁, u₁} C]
variable {D : Type u₂} [Category.{v₂, u₂} D]
variable {E : Type u₃} [Category.{v₃, u₃} E]

/-- Definitional equality of constructive and classical functor composition. -/
public theorem comp_eq_functorComp (F : C ⥤ D) (G : D ⥤ E) :
    ConstructiveFunctor.comp F G = CategoryTheory.Functor.comp F G :=
  rfl

end GebLang.Category.FunctorCompEq

namespace GebLang.Category.CatEq

universe v u

/--
Definitional equality of constructive and classical category instantiations
for the category of categories.
-/
public theorem category_eq_catCategory :
    ConstructiveCat.category.{v, u} = CategoryTheory.Cat.category.{v, u} :=
  rfl

end GebLang.Category.CatEq
