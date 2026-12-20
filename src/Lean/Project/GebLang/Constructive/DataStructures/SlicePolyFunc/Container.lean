/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Fintype
public import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors

/-! # Finitary slice polynomial functors

Structures ("containers") representing a finitary sub-category of slice
polynomial functors.
-/

open CategoryTheory
open GebLang.Constructive.Category.ConstructiveCat

universe u

/-! ## Finitary slice polynomial functors as containers -/

namespace GebLang.Constructive.DataStructures.SlicePolyFunc.HomSPF

open GebLang.Constructive.Category
open GebLang.Constructive.Category.TypeFam
open GebLang.Constructive.Category.SkelType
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
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  HomAdj.PF.Obj
    (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
    (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- Explicit form of {lean}`Obj`, for documentation and rewriting. -/
public theorem obj_eq {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : Fin Z.len) :
  Obj C A z =
  Σ s : { s' : Fin C.shape.len // ULift.down (C.dsum (ULift.up s')) = z },
    ((d : SkelType.Obj C.dir) → ULift.down (C.dprod (ULift.up d)) = s →
      A (ULift.down <| C.bc (ULift.up d)))
        :=
  HomAdj.PF.obj_eq
    (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
    (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)
    A z

/-- Curried form of {lean}`Obj`. -/
public def Cobj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  HomAdj.PF.Cobj
    (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
    (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    (SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
public def hom {W Z : Skeleton} (C : Cont W Z)
  {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
    HomAdj.PF.map
      (W := SkelType.Obj W) (X := SkelType.Obj C.dir)
      (Y := SkelType.Obj C.shape) (Z := SkelType.Obj Z)
    ( SkelType.map C.bc) (SkelType.map C.dprod) (SkelType.map C.dsum)

/-- The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. -/
public inductive Fix (W : Skeleton.{0}) (C : Cont W W) : SkelType.SlObj W where
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj C.shape)
    (shape_prop : ULift.down (C.dsum (ULift.up s)) = w)
    (cf :
      (d : SkelType.Obj C.dir) → (ULift.down (C.dprod (ULift.up d)) = s) →
      Fix W C (ULift.down <| C.bc (ULift.up d))) :
    Fix W C w

/-- The morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fIn {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.Obj W) (Obj C (Fix W C)) (Fix W C) :=
    fun w el ↦ Fix.mk w el.1.val el.1.property el.2

/-- The inverse of the morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fOut {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.Obj W) (Fix W C) (Obj C (Fix W C)) :=
    fun w el ↦ match el with
      | Fix.mk w s shape_prop cf => ⟨ ⟨ s , shape_prop ⟩ , cf ⟩

end GebLang.Constructive.DataStructures.SlicePolyFunc.HomSPF

namespace GebLang.Constructive.DataStructures.SlicePolyFunc.FamSPF

open GebLang.Constructive.Category
open GebLang.Constructive.Category.TypeFam
open FintypeCat

/-- Container for a polynomial functor internal to {lean}`FintypeCat.Skeleton`,
in discrete-presheaf style with a (finite) slice of the codomain (the
type of shapes) and a mapping from its sigma type to a (finite) slice of the
domain (the type of directions). -/
public structure Cont (W Z : Skeleton.{0}) : Type 0 where
  /-- Number of shapes per codomain element -/
  shape : SkelType.Obj Z → Skeleton.{0}
  /-- Number of directions per shape and codomain element -/
  dir : (z : SkelType.Obj Z) → SkelType.Obj (shape z) → SkelType.Obj W → Skeleton.{0}

/-- The object-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  FamAdj.PF.Obj
    (W := SkelType.Obj W) (Z := SkelType.Obj Z)
    (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)

/-- Explicit form of {lean}`Obj`, for documentation and rewriting. -/
public theorem obj_eq {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
  Obj C A z =
    Σ s : SkelType.Obj (C.shape z), (w : SkelType.Obj W) → SkelType.Obj (C.dir z s w) → A w :=
  FamAdj.PF.obj_eq
    (W := SkelType.Obj W) (Z := SkelType.Obj Z)
    (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)
    A z

/-- The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
public def hom {W Z : Skeleton} (C : Cont W Z)
  {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
    FamAdj.PF.map
      (W := SkelType.Obj W) (Z := SkelType.Obj Z)
      (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)

/-- The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. -/
public inductive Fix (W : Skeleton.{0}) (C : Cont W W) : SkelType.SlObj W where
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj <| C.shape w)
    (cf : (d : SkelType.Obj W) → (SkelType.Obj <| C.dir w s d) → Fix W C d) :
    Fix W C w

/-- The morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fIn {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.Obj W) (Obj C (Fix W C)) (Fix W C) :=
    fun w el ↦ Fix.mk w el.1 el.2

/-- The inverse of the morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fOut {W : Skeleton.{0}} {C : Cont W W} :
  FamSl.Hom (X := SkelType.Obj W) (Fix W C) (Obj C (Fix W C)) :=
    fun w el ↦ match el with | Fix.mk w s cf => ⟨ s, cf ⟩

end GebLang.Constructive.DataStructures.SlicePolyFunc.FamSPF
