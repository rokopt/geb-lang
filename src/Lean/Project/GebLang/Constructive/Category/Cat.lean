/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.Category.Cat

/-!
# Constructive {name}`CategoryTheory.Category` instantiation for {name}`CategoryTheory.Cat`

Since mathlib's {name}`CategoryTheory.Cat.category` instance of {name}`CategoryTheory.Category` for
{name}`CategoryTheory.Cat` -- exhibiting the category of categories as a category --
depends (unnecessarily) on {name}`Classical.choice`, we implement a
definitionally-equal constructive version.
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (Category Cat Functor.id LargeCategory)

namespace ConstructiveFunctor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁, u₁} C]
variable {D : Type u₂} [Category.{v₂, u₂} D]
variable {E : Type u₃} [Category.{v₃, u₃} E]
variable {E' : Type u₄} [Category.{v₄, u₄} E']

/-- Functor composition without {name}`Classical.choice`. -/
@[expose]
public protected def comp (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj A := G.obj (F.obj A)
  map m := G.map (F.map m)
  map_id _ := by simp
  map_comp _ _ := by simp

/-- Left-identity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem id_comp (F : C ⥤ D) :
    ConstructiveFunctor.comp (Functor.id C) F = F :=
  rfl

/-- Right-identity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem comp_id (F : C ⥤ D) :
    ConstructiveFunctor.comp F (Functor.id D) = F :=
  rfl

/-- Associativity law of functor composition, without {name}`Classical.choice`. -/
public protected theorem assoc (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ E') :
    ConstructiveFunctor.comp (ConstructiveFunctor.comp F G) H =
    ConstructiveFunctor.comp F (ConstructiveFunctor.comp G H) :=
  rfl

end ConstructiveFunctor

namespace ConstructiveCat

universe v u

/--
Abbreviation for mathlib's type of morphisms in the category of
categories, which we reuse.
-/
public abbrev Hom : Cat.{v, u} → Cat.{v, u} → Type (max v u) := Cat.Hom.{v, u}

/-- Identity in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public protected def id (X : Cat.{v, u}) : Hom X X where
  toFunctor := Functor.id X

/-- Composition in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public protected def comp {X Y Z : Cat.{v, u}} (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  toFunctor :=
    ConstructiveFunctor.comp
      (Cat.Hom.toFunctor F)
      (Cat.Hom.toFunctor G)

/--
{name}`CategoryTheory.LargeCategory` instantiation for the category of categories,
without {name}`Classical.choice`.
-/
@[expose, instance_reducible]
public protected def category : LargeCategory.{max v u} Cat.{v, u} where
  Hom := Hom
  id := ConstructiveCat.id
  comp := ConstructiveCat.comp

end ConstructiveCat

end GebLang.Category
