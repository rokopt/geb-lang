/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.FintypeCat
public import GebLang.Constructive.Category.TypeFam

/-! # Categories internal to {name}`FintypeCat` (finite categories) -/

/-! ## Inclusion of {lean}`FintypeCat.Skeleton.{0}` into {lean}`Type 0` -/

namespace GebLang.Category

open scoped CategoryTheory

namespace SkelType

open FintypeCat (Skeleton)
open TypeFam (FamSl.Obj)

/-- {name}`Fin` type of the cardinality of a {name}`FintypeCat.Skeleton` object.
This is the object-map component of an inclusion of {lean}`FintypeCat.Skeleton.{0}`
into {lean}`Type 0`. -/
@[expose]
public def Obj (S : Skeleton.{0}) : Type 0 := Fin S.len

/-- Morphism-map component which makes {name}`Obj` into a functor. -/
@[expose]
public def map {S S' : Skeleton.{0}} (f : S ⟶ S') : Obj S ⟶ Obj S' :=
  ↾ (ULift.down ∘ f ∘ ULift.up)

/-- Identity law for {name}`SkelType.Obj` inclusion. -/
public theorem map_id (S : Skeleton.{0}) : map (S := S) (S' := S) (𝟙 S) = 𝟙 (Obj S) :=
  Eq.refl (↾(ULift.down ∘ 𝟙 S ∘ ULift.up))

/-- Composition law for {name}`SkelType.Obj` inclusion. -/
public theorem map_comp {S T U : Skeleton.{0}} (f : S ⟶ T) (g : T ⟶ U) :
  map (f ≫ g) = map f ≫ map g :=
    Eq.refl (map (f ≫ g))

/-- Inclusion of {name}`FintypeCat.Skeleton` into {lean}`Type 0`. -/
@[expose]
public def incl : Skeleton.{0} ⥤ Type 0 where
  obj := Obj
  map := map

/-- Object of a slice of {lean}`Type` over a {name}`Fin` type. -/
@[expose]
public def SlObj (X : Skeleton) : Type 1 := FamSl.Obj (SkelType.Obj X)

end SkelType

end GebLang.Category
