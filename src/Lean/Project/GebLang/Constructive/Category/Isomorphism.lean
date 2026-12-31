/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.Iso

import Aesop.Main

/-!
# Constructive utilities related to {name}`CategoryTheory.Iso`

Since some of mathlib's operations on isomorphisms depend (unnecessarily) on
{name}`Classical.choice`, we implement definitionally-equal constructive versions.
-/

namespace GebLang.Category.ConstructiveIso

open scoped CategoryTheory
open CategoryTheory (Category Iso)

universe v u u₂ v₂

variable {C : Type u} [CCat : Category.{v, u} C] {D : Type u₂} [DCat : Category.{v₂, u₂} D]

/-- The identity isomorphism, without {name}`Classical.choice`. -/
@[expose]
public protected def refl (X : C) : X ≅ X where
  hom := 𝟙 X
  inv := 𝟙 X

/-- The inverse of an isomorphism, without {name}`Classical.choice`. -/
@[expose]
public protected def symm {X Y : C} (I : X ≅ Y) : Y ≅ X where
  hom := I.inv
  inv := I.hom

/-- Composition of isomorphisms, without {name}`Classical.choice`. -/
@[expose]
public protected def trans {X Y Z : C} (α : X ≅ Y) (β : Y ≅ Z) : X ≅ Z where
  hom := α.hom ≫ β.hom
  inv := β.inv ≫ α.inv

/-- Map an isomorphism by a functor, without {name}`Classical.choice`. -/
@[expose]
public protected def mapIso (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.obj X ≅ F.obj Y where
  hom := F.map i.hom
  inv := F.map i.inv

end GebLang.Category.ConstructiveIso
