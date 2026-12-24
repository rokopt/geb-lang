/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.TypeFam
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Categories internal to {name}`FintypeCat` (finite categories)
-/

/-!
## Inclusion of {lean}`FintypeCat.Skeleton.{0}` into {lean}`Type 0`
-/

namespace GebLang.Category

open scoped CategoryTheory

namespace SkelType

open CategoryTheory (LargeCategory)
open FintypeCat (Skeleton)
open TypeFam (FamSl.Obj FamSl.instFamSlCat)

/--
{name}`Fin` type of the cardinality of a {name}`FintypeCat.Skeleton` object.
This is the object-map component of an inclusion of {lean}`FintypeCat.Skeleton.{0}`
into {lean}`Type 0`.
-/
@[expose]
public protected def Obj (S : Skeleton.{0}) : Type 0 := Fin S.len

/-- Morphism-map component which makes {name}`SkelType.Obj` into a functor. -/
@[expose]
public protected def map {S S' : Skeleton.{0}} (f : S ⟶ S') : SkelType.Obj S ⟶ SkelType.Obj S' :=
  ↾(ULift.down ∘ f ∘ ULift.up)

/-- Inclusion of {name}`FintypeCat.Skeleton` into {lean}`Type 0`. -/
@[expose]
public def incl : Skeleton.{0} ⥤ Type 0 where
  obj := SkelType.Obj
  map := SkelType.map

/-- Object of a slice of {lean}`Type` over a {name}`Fin` type. -/
@[expose]
public def SlObj (X : Skeleton) : Type 1 := FamSl.Obj (SkelType.Obj X)

/-- Category instance for {name}`SlObj`. -/
public instance instSlObjCat (X : Skeleton) : LargeCategory.{0} (SlObj X) :=
  FamSl.instFamSlCat (SkelType.Obj X)

end SkelType

end GebLang.Category
