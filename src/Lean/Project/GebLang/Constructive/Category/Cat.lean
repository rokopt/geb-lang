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

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁, u₁} C] [Category.{v₂, u₂} D] [Category.{v₃, u₃} E] [Category.{v₄, u₄} F]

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
public protected theorem assoc (G : C ⥤ D) (H : D ⥤ E) (J : E ⥤ F) :
    ConstructiveFunctor.comp (ConstructiveFunctor.comp G H) J =
    ConstructiveFunctor.comp G (ConstructiveFunctor.comp H J) :=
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
public protected def id (X : Cat.{v, u}) : Hom X X := { toFunctor := Functor.id X }

/-- Composition in the category of categories, without {name}`Classical.choice`. -/
@[expose]
public protected def comp {X Y Z : Cat.{v, u}} (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  toFunctor :=
    ConstructiveFunctor.comp
      (Cat.Hom.toFunctor F)
      (Cat.Hom.toFunctor G)

/--
{name}`LargeCategory` instantiation for the category of categories,
without {name}`Classical.choice`.
-/
@[expose, instance_reducible]
public protected def category : LargeCategory.{max v u} Cat.{v, u} where
  Hom := Hom
  id := ConstructiveCat.id
  comp := ConstructiveCat.comp

end ConstructiveCat

end GebLang.Category
