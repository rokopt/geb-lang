/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Grothendieck
public import Mathlib.CategoryTheory.Grothendieck

/-! # Isomorphisms of {name}`CategoryTheory.Grothendieck` definitions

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
      ConstructiveCat.constructiveCat.{u₂, v₂})

/-- Isomorphism (in {lean}`Type`) of constructive and classical definitions
of objects of Grothendieck constructions.
-/
public def grothendieckObjIso :
    ConstructiveGrothendieck.Obj.{u, v, u₂, v₂} F ≅
    CategoryTheory.Grothendieck.{u, v, u₂, v₂} F :=
  {
    hom := ↾ (fun X ↦ ⟨ X.base, X.fiber ⟩)
    inv := ↾ (fun X ↦ ⟨ X.base, X.fiber ⟩)
  }

/-- Isomorphism (in {lean}`Type`) of constructive and classical definitions
of morphisms of Grothendieck constructions, with objects transferred along
{lean}`(grothendieckObjIso F).hom` (i.e. with the objects of the constructive
type).
-/
public def grothendieckHomIsoConstructiveObj
        (X Y : ConstructiveGrothendieck.Obj.{u, v, u₂, v₂} F) :
    ConstructiveGrothendieck.Hom.{u, v, u₂, v₂} F X Y ≅
    CategoryTheory.Grothendieck.Hom.{u, v, u₂, v₂} (F := F)
        ((grothendieckObjIso F).hom X) ((grothendieckObjIso F).hom Y) :=
  {
    hom := ↾ (fun f ↦ ⟨ f.base, f.fiber ⟩)
    inv := ↾ (fun f ↦ ⟨ f.base, f.fiber ⟩)
  }

/-- Isomorphism (in {lean}`Type`) of constructive and classical definitions
of morphisms of Grothendieck constructions, with objects transferred along
{lean}`(grothendieckObjIso F).inv` (i.e. with the objects of the classical
type).
-/
public def grothendieckHomIsoClassicalObj
        (X Y : CategoryTheory.Grothendieck.{u, v, u₂, v₂} F) :
    ConstructiveGrothendieck.Hom.{u, v, u₂, v₂} F
        ((grothendieckObjIso F).inv X) ((grothendieckObjIso F).inv Y) ≅
    CategoryTheory.Grothendieck.Hom.{u, v, u₂, v₂} (F := F) X Y :=
  {
    hom := ↾ (fun f ↦ ⟨ f.base, f.fiber ⟩)
    inv := ↾ (fun f ↦ ⟨ f.base, f.fiber ⟩)
  }

end GrothendieckIso

end GebLang.Category
