/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Cat

import Aesop.Main

/-!
# Constructive {module -checked}`Mathlib.CategoryTheory.Grothendieck` definitions

Since mathlib's {name (scope := "Mathlib.CategoryTheory.Grothendieck")}`CategoryTheory.Grothendieck`
depends (unnecessarily) on {name}`Classical.choice`, we implement a definitionally-equal
constructive version.
-/

namespace GebLang.Category.ConstructiveGrothendieck

open scoped CategoryTheory
open CategoryTheory (Category Cat eqToHom)

universe u v u₂ v₂

variable {C : Type u} [CCat : Category.{v, u} C]
variable
  (F :
    @CategoryTheory.Functor.{v, max u₂ v₂, u, max u₂ v₂ + 1} C CCat Cat.{v₂, u₂}
      ConstructiveCat.category.{v₂, u₂})

/--
Constructive version of mathlib's
{name (scope := "Mathlib.CategoryTheory.Grothendieck")}`CategoryTheory.Grothendieck`.
-/
public structure Obj : Type (max u u₂) where
  /-- The underlying object in {name}`C`. -/
  base : C
  /-- The object in the fiber of the base object. -/
  fiber : F.obj base

/-- Lift an equality of base morphisms to an equality of their maps. -/
public theorem congr_map {X Y : Obj F} (f g : X.base ⟶ Y.base) (eq_base : f = g) :
    (F.map f).toFunctor.obj X.fiber = (F.map g).toFunctor.obj X.fiber :=
  congrFun
    (congrArg CategoryTheory.Functor.obj <| congrArg Cat.Hom.toFunctor <| congrArg F.map eq_base)
    X.fiber

/-- Transport between the maps of equal base morphisms. -/
@[expose]
public def transportMap {X Y : Obj F} (f g : X.base ⟶ Y.base) (eq_base : f = g) :
    (F.map f).toFunctor.obj X.fiber ⟶ (F.map g).toFunctor.obj X.fiber :=
  eqToHom (congr_map F f g eq_base)

/--
Constructive version of mathlib's
{name (scope := "Mathlib.CategoryTheory.Grothendieck")}`CategoryTheory.Grothendieck.Hom`.
-/
public structure Hom (X Y : Obj F) : Type (max v v₂) where
  /-- A morphism between the base objects. -/
  base : X.base ⟶ Y.base
  /--
  A morphism from the {lean}`F.map` of the domain fiber object to
  the codomain fiber object.
  -/
  fiber : (F.map base).toFunctor.obj X.fiber ⟶ Y.fiber

/-- Lift an equality of base morphisms to an equality of their maps. -/
public theorem congr_hom_map {X Y : Obj F} (f g : Hom F X Y) (eq_base : f.base = g.base) :
    (F.map f.base).toFunctor.obj X.fiber = (F.map g.base).toFunctor.obj X.fiber :=
  congr_map F f.base g.base eq_base

/-- Extensional equality for morphisms of constructive Grothendieck construction. -/
@[ext (iff := false)]
public theorem ext {X Y : Obj F} (f g : Hom F X Y) (eq_base : f.base = g.base)
    (eq_fiber : transportMap F g.base f.base eq_base.symm ≫ f.fiber = g.fiber) : f = g := by
  unfold transportMap at eq_fiber
  cases f
  cases g
  congr
  dsimp at eq_base
  cat_disch

end GebLang.Category.ConstructiveGrothendieck
