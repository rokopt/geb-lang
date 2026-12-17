/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.FintypeCat
public import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors

/-! # Finitary slice polynomial functors

Structures ("containers") representing a finitary sub-category of slice
polynomial functors.
-/

open CategoryTheory
open ConstructiveCat

universe u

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

/-! ## Finitary slice polynomial functors as containers -/

namespace HomSPF

open FintypeCat

/-- Container for a polynomial functor internal to {lean}`FintypeCat.Skeleton`,
in category-theoretic style with two objects (directions and shapes)
between the domain and codomain, and morphisms from directions to domain,
directions to shapes, and shapes to codomain. -/
public structure Cont (W Z : Skeleton.{0}) : Type 0 where
  /-- Number of directions -/
  dir : Skeleton.{0}
  /-- Number of shapes -/
  shape : Skeleton.{0}
  /-- Base change: map directions to domain -/
  bc : dir ⟶ W
  /-- Dependent product : map directions to shapes -/
  dprod : dir ⟶ shape
  /-- Dependent sum : map shapes to codomain -/
  dsum : shape ⟶ Z

/-- The object-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
@[expose]
public def obj {W Z : Skeleton} (C : Cont W Z) : SkelType.Obj W → SkelType.Obj Z :=
  HomAdj.PF.obj
    (W := SkelType.obj W) (X := SkelType.obj C.dir)
    (Y := SkelType.obj C.shape) (Z := SkelType.obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- Explicit form of {lean}`obj`, for documentation and rewriting. -/
public theorem obj_eq {W Z : Skeleton} (C : Cont W Z) (A : SkelType.Obj W) (z : Fin Z.len) :
  obj C A z =
  Σ s : { s' : Fin C.shape.len // ULift.down (C.dsum (ULift.up s')) = z },
    ((d : SkelType.obj C.dir) → ULift.down (C.dprod (ULift.up d)) = s →
      A (ULift.down <| C.bc (ULift.up d)))
        :=
  HomAdj.PF.obj_eq
    (W := SkelType.obj W) (X := SkelType.obj C.dir)
    (Y := SkelType.obj C.shape) (Z := SkelType.obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)
    A z

/-- Curried form of {lean}`obj`. -/
public def cobj {W Z : Skeleton} (C : Cont W Z) : SkelType.Obj W → SkelType.Obj Z :=
  HomAdj.PF.cobj
    (W := SkelType.obj W) (X := SkelType.obj C.dir)
    (Y := SkelType.obj C.shape) (Z := SkelType.obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
public def hom {W Z : Skeleton} (C : Cont W Z)
  {A B : SkelType.Obj W} : FamSl.Hom A B → FamSl.Hom (obj C A) (obj C B) :=
    HomAdj.PF.hom
      (W := SkelType.obj W) (X := SkelType.obj C.dir)
      (Y := SkelType.obj C.shape) (Z := SkelType.obj Z)
    ( SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. -/
public inductive Fix (W : Skeleton.{0}) (C : Cont W W) : SkelType.Obj W where
  | mk (w : SkelType.obj W)
    (s : SkelType.obj C.shape)
    (shape_prop : ULift.down (C.dsum (ULift.up s)) = w)
    (cf :
      (d : SkelType.obj C.dir) → (ULift.down (C.dprod (ULift.up d)) = s) →
      Fix W C (ULift.down <| C.bc (ULift.up d))) :
    Fix W C w

/-- The morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fIn {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.obj W) (obj C (Fix W C)) (Fix W C) :=
    fun w el ↦ Fix.mk w el.1.val el.1.property el.2

/-- The inverse of the morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fOut {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.obj W) (Fix W C) (obj C (Fix W C)) :=
    fun w el ↦ match el with
      | Fix.mk w s shape_prop cf => ⟨ ⟨ s , shape_prop ⟩ , cf ⟩

end HomSPF

namespace FamSPF

open FintypeCat

/-- Container for a polynomial functor internal to {lean}`FintypeCat.Skeleton`,
in discrete-presheaf style with a (finite) slice of the codomain (the
type of shapes) and a mapping from its sigma type to a (finite) slice of the
domain (the type of directions). -/
public structure Cont (W Z : Skeleton.{0}) : Type 0 where
  /-- Number of shapes per codomain element -/
  shape : SkelType.obj Z → Skeleton.{0}
  /-- Number of directions per shape and codomain element -/
  dir : (z : SkelType.obj Z) → SkelType.obj (shape z) → SkelType.obj W → Skeleton.{0}

/-- The object-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
@[expose]
public def obj {W Z : Skeleton} (C : Cont W Z) : SkelType.Obj W → SkelType.Obj Z :=
  FamAdj.PF.obj
    (W := SkelType.obj W) (Z := SkelType.obj Z)
    (SkelType.obj ∘ C.shape) (fun s ↦ SkelType.obj ∘ C.dir s.1 s.2)

/-- Explicit form of {lean}`obj`, for documentation and rewriting. -/
public theorem obj_eq {W Z : Skeleton} (C : Cont W Z) (A : SkelType.Obj W) (z : SkelType.obj Z) :
  obj C A z =
    Σ s : SkelType.obj (C.shape z), (w : SkelType.obj W) → SkelType.obj (C.dir z s w) → A w :=
  FamAdj.PF.obj_eq
    (W := SkelType.obj W) (Z := SkelType.obj Z)
    (SkelType.obj ∘ C.shape) (fun s ↦ SkelType.obj ∘ C.dir s.1 s.2)
    A z

/-- The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
public def hom {W Z : Skeleton} (C : Cont W Z)
  {A B : SkelType.Obj W} : FamSl.Hom A B → FamSl.Hom (obj C A) (obj C B) :=
    FamAdj.PF.hom
      (W := SkelType.obj W) (Z := SkelType.obj Z)
      (SkelType.obj ∘ C.shape) (fun s ↦ SkelType.obj ∘ C.dir s.1 s.2)

/-- The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. -/
public inductive Fix (W : Skeleton.{0}) (C : Cont W W) : SkelType.Obj W where
  | mk (w : SkelType.obj W)
    (s : SkelType.obj <| C.shape w)
    (cf : (d : SkelType.obj W) → (SkelType.obj <| C.dir w s d) → Fix W C d) :
    Fix W C w

/-- The morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fIn {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.obj W) (obj C (Fix W C)) (Fix W C) :=
    fun w el ↦ Fix.mk w el.1 el.2

/-- The inverse of the morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fOut {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.obj W) (Fix W C) (obj C (Fix W C)) :=
    fun w el ↦ match el with | Fix.mk w s cf => ⟨ s, cf ⟩

end FamSPF
