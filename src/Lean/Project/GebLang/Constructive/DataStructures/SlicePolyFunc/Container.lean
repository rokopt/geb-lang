/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.FintypeCat

/-! # Finitary slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

open FintypeCat
open CategoryTheory

namespace FinSl

/-- A slice object of {lean}`Type 0` over a finite type. -/
@[expose]
public def Obj (X : Skeleton.{0}) : Type 1 := Fin X.len → Type 0

/-- A slice morphism of {lean}`Type 0` over a finite type. -/
@[expose]
public def Hom {X : Skeleton.{0}} (A B : Obj X) : Type 0 := (x : Fin X.len) → A x → B x

/-- The identity of a {lean}`FinSl.Obj`. -/
public def id {X : Skeleton} (A : Obj X) : Hom A A := fun x ↦ _root_.id (α := A x)

/-- The composition of a {lean}`FinSl.Obj`. -/
public def comp {X : Skeleton} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Underlying quiver for {lit}`FinSl`. -/
public instance FinSlQuiv (X : Skeleton) : Quiver (Obj X) where
  Hom := Hom

/-- Category data for {lit}`FinSl`. -/
public instance FinSlCStr (X : Skeleton) : CategoryStruct.{0, 1} (Obj X) where
  id := id
  comp := comp

/-- Right-identity for {lit}`FinSl`. -/
public theorem id_comp {X : Skeleton} {A B : Obj X} (f : A ⟶ B) : comp (𝟙 A) f = f :=
  funext <| fun _ ↦ rfl

/-- Left-identity for {lit}`FinSl`. -/
public theorem comp_id {X : Skeleton} {A B : Obj X} (f : A ⟶ B) : comp f (𝟙 B) = f :=
  funext <| fun _ ↦ rfl

/-- Associativity for {lit}`FinSl`. -/
public theorem assoc {X : Skeleton} {A B C D : Obj X} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
  (f ≫ g) ≫ h = f ≫ g ≫ h :=
    funext <| fun _ ↦ rfl

/-- Category instance for {lit}`FinSl`. -/
public instance FinSlCat (X : Skeleton) : LargeCategory.{0} (Obj X) where
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end FinSl

/-! ## Base change and adjoints induced by {lean}`FintypeCat.Skeleton` morphisms -/

namespace Adj

open CategoryTheory
open FinSl

/-- The object-map component of the base-change functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
@[expose]
public def BC.obj {X Y : Skeleton} (f : Y ⟶ X) : FinSl.Obj X → FinSl.Obj Y :=
  fun A y ↦ A (ULift.down <| f (ULift.up y))

/-- The morphism-map component of the base-change functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
public def BC.hom {X Y : Skeleton} (f : Y ⟶ X) {A B : FinSl.Obj X} :
  (A ⟶ B) → (BC.obj f A ⟶ BC.obj f B) :=
    fun g q ↦ g (ULift.down <| (f <| ULift.up q))

/-- The object-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
@[expose]
public def DS.obj {X Y : Skeleton} (f : X ⟶ Y) : FinSl.Obj X → FinSl.Obj Y :=
  fun A y ↦ Σ (x : { x' : Fin X.len // f (ULift.up x') = ULift.up y }), A x

/-- The morphism-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
public def DS.hom {X Y : Skeleton} (f : X ⟶ Y) {A B : FinSl.Obj X} :
  (A ⟶ B) → (DS.obj f A ⟶ DS.obj f B) :=
    fun g _ a ↦ ⟨ ⟨ a.1.val , a.1.property ⟩ , g a.1.val a.2 ⟩

/-- The object-map component of the dependent-product functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
@[expose]
public def DP.obj {X Y : Skeleton} (f : X ⟶ Y) : FinSl.Obj X → FinSl.Obj Y :=
  fun A y ↦ (x : Fin X.len) → f (ULift.up x) = ULift.up y → A x

/-- The morphism-map component of the dependent-product functor across
slices of {lean}`Type` induced by a finitary morphism.
-/
public def DP.hom {X Y : Skeleton} (f : X ⟶ Y) {A B : FinSl.Obj X} :
  (A ⟶ B) → (DP.obj f A ⟶ DP.obj f B) :=
    fun g _ a x in_image ↦ g x <| a x in_image

/-- Dependent product following base change -- the object-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by finitary morphisms. -/
@[expose]
public def RA.obj {X Y Z : Skeleton} (f : Y ⟶ X) (g : Y ⟶ Z) :
  FinSl.Obj X → FinSl.Obj Z :=
    DP.obj g ∘ BC.obj f

/-- Dependent product following base change -- the morphism-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by finitary morphisms. -/
public def RA.hom {X Y Z : Skeleton} (f : Y ⟶ X) (g : Y ⟶ Z) {A B : FinSl.Obj X} :
  (A ⟶ B) → (RA.obj f g A ⟶ RA.obj f g B) :=
    fun h ↦
      DP.hom (X := Y) (Y := Z) (A := BC.obj f A) (B := BC.obj f B) g <|
      BC.hom (X := X) (Y := Y) (A := A) (B := B) f h

/-- Dependent sum following dependent product following base change --
the object-map component of the polynomial functor across slices of {lean}`Type`
induced by finitary morphisms. -/
@[expose]
public def PF.obj {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  FinSl.Obj W → FinSl.Obj Z :=
    DS.obj h ∘ RA.obj f g

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by finitary morphisms. -/
public def PF.hom {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  {A B : FinSl.Obj W} : (A ⟶ B) → (PF.obj f g h A ⟶ PF.obj f g h B) :=
    fun j ↦
      DS.hom (X := Y) (Y := Z) (A := RA.obj f g A) (B := RA.obj f g B) h <|
      RA.hom (X := W) (Y := X) (Z := Y) f g j

/-- Explicit form of {lean}`PF.obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FinSl.Obj W) (z : Fin Z.len) :
    PF.obj (W := W) (X := X) (Y := Y) (Z := Z) f g h A z =
    Σ s : { s' : Fin Y.len // h (ULift.up s') = ULift.up z },
      ((d : Fin X.len) → g (ULift.up d) = ULift.up s → A (ULift.down <| f (ULift.up d)))
        :=
    rfl

/-- Curried form of {lean}`PF.obj`. -/
public structure PF.cobj {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FinSl.Obj W) (z : Fin Z.len) : Type 0 where
    /-- A choice of shape. -/
    pfs : Fin Y.len
    /-- A proof that {lean}`cobj.pfs` has the expected codomain. -/
    pfs_prop : h (ULift.up pfs) = ULift.up z
    /-- An assignment of a domain element to each direction at the chosen shape. -/
    pfd :
      (d : Fin X.len) → (dir_prop : g (ULift.up d) = ULift.up pfs) →
      A (ULift.down <| f (ULift.up d))

/-- Curry {lean}`PF.obj`. -/
public def PF.curryObj {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FinSl.Obj W) : FinSl.Hom (PF.obj f g h A) (PF.cobj f g h A) :=
    fun _ el ↦ { pfs := el.1.val , pfs_prop := el.1.property , pfd := el.2 }

/-- Uncurry {lean}`PF.obj`. -/
public def PF.uncurryObj {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FinSl.Obj W) : FinSl.Hom (X := Z) (PF.cobj f g h A) (PF.obj f g h A) :=
    fun _ el ↦ ⟨ ⟨ el.pfs, el.pfs_prop ⟩ , el.pfd ⟩

/-- {lean}`PF.obj` and {lean}`PF.cobj` are isomorphic. -/
public def PF.curryObjIso {W X Y Z : Skeleton} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FinSl.Obj W) : Iso (C := FinSl.Obj Z) (PF.obj f g h A) (PF.cobj f g h A) :=
    {
      hom := PF.curryObj f g h A
      inv := PF.uncurryObj f g h A
    }

end Adj

/-! ## Finitary slice polynomial functors as containers -/

namespace SPF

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
public def obj {W Z : Skeleton} (C : Cont W Z) : FinSl.Obj W → FinSl.Obj Z :=
  Adj.PF.obj (W := W) (X := C.dir) (Y := C.shape) (Z := Z) C.bc C.dprod C.dsum

/-- Explicit form of {lean}`obj`, for documentation and rewriting. -/
public theorem obj_eq {W Z : Skeleton} (C : Cont W Z) (A : FinSl.Obj W) (z : Fin Z.len) :
  obj C A z =
  Σ s : { s' : Fin C.shape.len // C.dsum (ULift.up s') = ULift.up z },
    ((d : Fin C.dir.len) → C.dprod (ULift.up d) = ULift.up s →
      A (ULift.down <| C.bc (ULift.up d)))
        :=
    Adj.PF.obj_eq (W := W) (X := C.dir) (Y := C.shape) (Z := Z) C.bc C.dprod C.dsum A z

/-- Curried form of {lean}`obj`. -/
public def cobj {W Z : Skeleton} (C : Cont W Z) : FinSl.Obj W → FinSl.Obj Z :=
  Adj.PF.cobj (W := W) (X := C.dir) (Y := C.shape) (Z := Z) C.bc C.dprod C.dsum

/-- The morphism-map component of the induced polynomial functor across
slices of {lean}`Type` over {lean}`Fin` types. -/
public def hom {W Z : Skeleton} (C : Cont W Z)
  {A B : FinSl.Obj W} : (A ⟶ B) → (obj C A ⟶ obj C B) :=
    Adj.PF.hom (W := W) (X := C.dir) (Y := C.shape) (Z := Z) C.bc C.dprod C.dsum

/-- The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. -/
public inductive Fix (W : Skeleton.{0}) (C : Cont W W) : FinSl.Obj W where
  | mk (w : Fin W.len)
    (s : Fin C.shape.len)
    (shape_prop : C.dsum (ULift.up s) = ULift.up w)
    (cf :
      (d : Fin C.dir.len) → (dir_prop : C.dprod (ULift.up d) = ULift.up s) →
      Fix W C (ULift.down <| C.bc (ULift.up d))) :
    Fix W C w

/-- The morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fIn {W : Skeleton.{0}} {C : Cont W W} :
  FinSl.Hom (X := W) (obj C (Fix W C)) (Fix W C) :=
    fun w el ↦ Fix.mk w el.1.val el.1.property el.2

/-- The inverse of the morphism component of the initial algebra of the functor induced
by a {lean}`Cont`. -/
public def fOut {W : Skeleton.{0}} {C : Cont W W} :
  FinSl.Hom (X := W) (Fix W C) (obj C (Fix W C)) :=
    fun w el ↦ match el with
      | Fix.mk w s shape_prop cf => ⟨ ⟨ s , shape_prop ⟩ , cf ⟩

end SPF
