/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Isomorphism

/-!
# Equalities of isomorphism operations

We show that our constructive isomorphism operations are definitionally equal to
mathlib's (which depend unnecessarily on {name}`Classical.choice`).
-/

namespace GebLang.Category

open scoped CategoryTheory
open CategoryTheory (Category)

namespace IsoOpEq

universe v u u₂ v₂

variable {C : Type u} [CCat : Category.{v, u} C] {D : Type u₂} [DCat : Category.{v₂, u₂} D]

/-- Definitional equality of constructive and classical identity isomorphisms. -/
public theorem refl_eq_isoRefl (X : C) :
    ConstructiveIso.refl X = CategoryTheory.Iso.refl X :=
  rfl

/-- Definitional equality of constructive and classical inverse isomorphisms. -/
public theorem symm_eq_isoSymm {X Y : C} (I : X ≅ Y) :
    ConstructiveIso.symm I = CategoryTheory.Iso.symm I :=
  rfl

/-- Definitional equality of constructive and classical isomorphism composition. -/
public theorem trans_eq_isoTrans {X Y Z : C} (α : X ≅ Y) (β : Y ≅ Z) :
    ConstructiveIso.trans α β = CategoryTheory.Iso.trans α β :=
  rfl

/--
Definitional equality of constructive and classical mapping of
isomorphisms by functors.
-/
public theorem mapIso_eq_functorMapIso (F : C ⥤ D) {X Y : C} (i : X ≅ Y) :
    ConstructiveIso.mapIso.{v, u, u₂, v₂} F i =
    CategoryTheory.Functor.mapIso.{v, u, u₂, v₂} F i :=
  rfl

end IsoOpEq

end GebLang.Category
