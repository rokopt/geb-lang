/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.FintypeCat
public import GebLang.Constructive.Category.TypeFam

/-! # Categories internal to {lit}`FinSet` (finite categories) -/

open CategoryTheory

/-! ## Inclusion of {lean}`FintypeCat.Skeleton.{0}` into {lean}`Type 0` -/

namespace SkelType

open FintypeCat

/-- {lean}`Fin` type of the cardinality of a {lean}`FintypeCat.Skeleton` object.
This is the object-map component of an inclusion of {lean}`FintypeCat.Skeleton.{0}`
into {lean}`Type 0`. -/
@[expose]
public def obj (S : Skeleton.{0}) : Type 0 := Fin S.len

/-- Morphism-map component which makes {lean}`obj` into a functor. -/
@[expose]
public def map {S S' : Skeleton.{0}} (f : S ⟶ S') : obj S ⟶ obj S' :=
  ↾ (ULift.down ∘ f ∘ ULift.up)

/-- Identity law for {lit}`SkelType` inclusion. -/
public theorem map_id (S : Skeleton.{0}) : map (S := S) (S' := S) (𝟙 S) = 𝟙 (obj S) :=
  Eq.refl (↾(ULift.down ∘ 𝟙 S ∘ ULift.up))

/-- Composition law for {lit}`SkelType` inclusion. -/
public theorem map_comp {S T U : Skeleton.{0}} (f : S ⟶ T) (g : T ⟶ U) :
  map (f ≫ g) = map f ≫ map g :=
    Eq.refl (map (f ≫ g))

/-- Inclusion of {lean}`FintypeCat.Skeleton` into {lean}`Type 0`. -/
@[expose]
public def incl : Skeleton.{0} ⥤ Type 0 where
  obj := obj
  map := map

/-- Object of a slice of {lean}`Type` over a {lean}`Fin` type. -/
@[expose]
public def Obj (X : Skeleton) : Type 1 := FamSl.Obj (SkelType.obj X)

end SkelType
