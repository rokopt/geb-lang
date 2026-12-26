/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Grothendieck
public import Mathlib.CategoryTheory.Grothendieck

/-!
# Isomorphisms of {name}`CategoryTheory.Grothendieck` definitions

We show that our constructive definition of {name}`CategoryTheory.Grothendieck`
is isomorphic to mathlib's version (which depends unnecessarily
on {name}`Classical.choice`).
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (Category Cat)

namespace GrothendieckIso

universe u v u₂ v₂

variable {C : Type u} [CCat : Category.{v, u} C]
variable
  (F :
    @CategoryTheory.Functor.{v, max u₂ v₂, u, max u₂ v₂ + 1} C CCat Cat.{v₂, u₂}
      ConstructiveCat.category.{v₂, u₂})

/--
Isomorphism (in {lean}`Type (max u u₂)`) of constructive and classical definitions
of objects of Grothendieck constructions.
-/
@[expose]
public def objIso :
    ConstructiveGrothendieck.Obj.{u, v, u₂, v₂} F ≅
    CategoryTheory.Grothendieck.{u, v, u₂, v₂} F where
  hom := ↾(fun X ↦ ⟨X.base, X.fiber⟩)
  inv := ↾(fun X ↦ ⟨X.base, X.fiber⟩)

/--
Isomorphism (in {lean}`Type (max v v₂)`) of constructive and classical definitions
of morphisms of Grothendieck constructions, with objects transferred along
{lean}`(objIso F).hom` (i.e. with the objects of the constructive
type).
-/
@[expose]
public def homIsoConstructiveObj
    (X Y : ConstructiveGrothendieck.Obj.{u, v, u₂, v₂} F) :
    ConstructiveGrothendieck.Hom.{u, v, u₂, v₂} F X Y ≅
    CategoryTheory.Grothendieck.Hom.{u, v, u₂, v₂} (F := F)
      ((objIso F).hom X) ((objIso F).hom Y) where
  hom := ↾(fun f ↦ ⟨f.base, f.fiber⟩)
  inv := ↾(fun f ↦ ⟨f.base, f.fiber⟩)

/--
Isomorphism (in {lean}`Type (max v v₂)`) of constructive and classical definitions
of morphisms of Grothendieck constructions, with objects transferred along
{lean}`(objIso F).inv` (i.e. with the objects of the classical
type).
-/
@[expose]
public def homIsoClassicalObj
    (X Y : CategoryTheory.Grothendieck.{u, v, u₂, v₂} F) :
    ConstructiveGrothendieck.Hom.{u, v, u₂, v₂} F
      ((objIso F).inv X) ((objIso F).inv Y) ≅
    CategoryTheory.Grothendieck.Hom.{u, v, u₂, v₂} (F := F) X Y where
  hom := ↾(fun f ↦ ⟨f.base, f.fiber⟩)
  inv := ↾(fun f ↦ ⟨f.base, f.fiber⟩)

end GrothendieckIso

end GebLang.Category
