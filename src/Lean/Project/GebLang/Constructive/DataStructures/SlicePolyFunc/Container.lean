/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebLang.Constructive.Category.Fintype
public import GebLang.Constructive.DataStructures.SlicePolyFunc.Functors
public import Mathlib.Basic.Unique
public import Mathlib.CategoryTheory.Endofunctor.Algebra

import Batteries.Linter.Basic
import GebLang.Constructive.Category.Isomorphism

/-!
# Slice polynomial functors from finite containers

Structures ("containers") representing a sub-category of slice
polynomial functors between slices of {lean}`Type` over finite types,
with finite shape-types and direction-types.

The carriers of the initial algebras of the induced functors are the only recursive
types in Geb, and they wrap their recursive ({kw}`inductive`) implementations
in private definitions so that other modules can interact with them -- and
therefore with induction itself -- only through their universal properties.

We define two equivalent formulations of these containers: one ({lit}`HomSPF.Cont`)
using diagrams (whose morphisms are treated as fibrations), and one ({lit}`FamSPF.Cont`)
using dependent type families.

See {module -checked}`GebLang.Manual.DataStructures` for more detailed documentation.
-/

namespace GebLang.DataStructures.SlicePolyFunc

/-!
## Slice polynomial functors as finite containers (diagram formulation)
-/

namespace HomSPF

open GebLang.Category (ConstructiveIso.symm ConstructiveIso.trans ConstructiveIso.mapIso
    SkelType.Obj SkelType.SlObj SkelType.map FamSl.Hom FamSl.id FamSl.comp)
open scoped CategoryTheory
open CategoryTheory.Endofunctor (Algebra Coalgebra)
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the diagram formulation with two objects ({name}`HomSPF.Cont.dir` and {name}`HomSPF.Cont.shape`)
between the domain ({name}`W`) and codomain ({name}`Z`), and morphisms from directions to domain,
directions to shapes, and shapes to codomain.
-/
public structure Cont (W Z : Skeleton) : Type 0 where
  /-- Number of directions. -/
  dir : Skeleton
  /-- Number of shapes. -/
  shape : Skeleton
  /-- Base change: map directions to domain. -/
  bc : dir ⟶ W
  /-- Dependent product: map directions to shapes. -/
  dp : dir ⟶ shape
  /-- Dependent sum: map shapes to codomain. -/
  ds : shape ⟶ Z

/--
The induced polynomial functor across slices of {lean}`Type 0` over
{name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  HomAdj.pf (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`HomSPF.Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : { s' : SkelType.Obj C.shape // SkelType.map C.ds s' = z },
    (d : SkelType.Obj C.dir) → SkelType.map C.dp d = s → A (SkelType.map C.bc d)

/-- Proof that the "explicit form" {name}`HomSPF.ObjExplicit` does equal {name}`HomSPF.Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  HomAdj.pf_obj_eq_pfExplicit (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds) A z

/-- Curried form of {name}`HomSPF.Obj`. -/
@[expose]
public def ObjCurried {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  HomAdj.PFCurried (SkelType.map C.bc) (SkelType.map C.dp) (SkelType.map C.ds)

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {kw}`def` below, and use that in turn to hide that
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Fix`
uses this type, which is exported because all {kw}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`HomSPF.FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj C.shape)
    (s_prop : SkelType.map C.ds s = w)
    (m :
      (d : SkelType.Obj C.dir) → SkelType.map C.dp d = s →
      FixPriv W C (SkelType.map C.bc d)) :
    FixPriv W C w

/--
The private version of the action of the initial algebra of the functor
induced by a {name}`HomSPF.Cont`.
-/
private def FixPriv.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1.val pfel.1.property pfel.2

/--
The inverse of the private version of the action of the initial algebra of
the functor induced by a {name}`HomSPF.Cont`.
-/
private def FixPriv.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with
    | FixPriv.mk w s s_prop m => ⟨⟨s, s_prop⟩, m⟩

/-- {name}`HomSPF.FixPriv.in` and {name}`HomSPF.FixPriv.out` are inverses. -/
private def FixPriv.inOutIso {W : Skeleton} {C : Cont W W} :
    Obj C (FixPriv W C) ≅ FixPriv W C where
  hom := FixPriv.in
  inv := FixPriv.out
  inv_hom_id := funext <| fun w ↦ funext <| fun e ↦ match e with | mk _ _ _ _ => rfl

/--
A private {kw}`def` wrapper for {name}`HomSPF.FixPriv` which we use below in
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`HomSPF.Fix`
because even a private {kw}`inductive` is exported, whereas
a private {kw}`def` is not.
-/
private def FixInternal (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
  FixPriv W C w

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We give it only a
private field of a private type to ensure that external uses can only be
through its exported universal properties.

This structure cannot be in {lean}`Prop`, but as of this writing a linter bug
causes an internal error when {lit}`lint` is run on it, so we skip linting
that aspect of it.
-/
@[nolint structureInType]
public structure Fix (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {kw}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`HomSPF.Fix` from a {name}`HomSPF.FixPriv`. -/
private def fixMk {W : Skeleton} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`HomSPF.FixPriv` from a {name}`HomSPF.Fix`. -/
private def fixInternal {W : Skeleton} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/-- {name}`HomSPF.fixMk` and {name}`HomSPF.fixInternal` are inverses. -/
private def fixMkInternalIso {W : Skeleton} {C : Cont W W} :
    FixPriv W C ≅ Fix W C where
  hom := fixMk
  inv := fixInternal

/-- Mapping {name}`HomSPF.fixMk` and {name}`HomSPF.fixInternal` yields inverses. -/
private def mapFixMkInternalIso {W : Skeleton} {C : Cont W W} :
    Obj C (FixPriv W C) ≅ Obj C (Fix W C) :=
  ConstructiveIso.mapIso (pf C) fixMkInternalIso

/--
The first part of the action of the initial algebra of the functor
induced by a {name}`HomSPF.Cont` -- taking a public (opaque) representation
({name}`HomSPF.Fix`), but returning a private (transparent) one ({name}`HomSPF.FixPriv`).
-/
private def Fix.inPriv {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (FixPriv W C) :=
  FamSl.comp (map C fixInternal) FixPriv.in

/-- {name}`HomSPF.FixPriv`/{name}`HomSPF.FixPriv.in` as an algebra. -/
private def FixPriv.alg {W : Skeleton} {C : Cont W W} :
    Algebra (pf C) where
  a := FixPriv W C
  str := FixPriv.in (C := C)

/--
The action of the initial algebra of the functor induced
by a {name}`HomSPF.Cont`.
-/
public protected def Fix.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp Fix.inPriv fixMk

/-- {name}`HomSPF.Fix`/{name}`HomSPF.Fix.in` as an algebra. -/
@[expose]
public protected def Fix.alg {W : Skeleton} {C : Cont W W} :
    Algebra (pf C) where
  a := Fix W C
  str := Fix.in (C := C)

/--
The second part of the inverse of the action of the initial algebra of the functor
induced by a {name}`HomSPF.Cont` -- taking a private (transparent) representation
({name}`HomSPF.FixPriv`), but returning a public (opaque) one ({name}`HomSPF.Fix`).
This is the inverse of {name}`HomSPF.Fix.inPriv`.
-/
private def Fix.outPriv {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (Fix W C)) :=
  FamSl.comp FixPriv.out (map C fixMk)

/-- {name}`HomSPF.Fix.inPriv` and {name}`HomSPF.Fix.outPriv` are inverses. -/
private def Fix.inOutPrivIso {W : Skeleton} {C : Cont W W} :
    Obj C (Fix W C) ≅ FixPriv W C :=
  ConstructiveIso.trans (ConstructiveIso.symm mapFixMkInternalIso) FixPriv.inOutIso

/--
The inverse of the action of the initial algebra of the functor induced
by a {name}`HomSPF.Cont`.
-/
public protected def Fix.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp fixInternal Fix.outPriv

/-- {name}`HomSPF.Fix`/{name}`HomSPF.Fix.out` as an algebra. -/
@[expose]
public protected def Fix.coalg {W : Skeleton} {C : Cont W W} :
    Coalgebra (pf C) where
  V := Fix W C
  str := Fix.out (C := C)

/-- {name}`HomSPF.Fix.in` followed by {name}`HomSPF.Fix.out` is the identity. -/
public protected theorem Fix.in_out_id {W : Skeleton} {C : Cont W W} :
    FamSl.comp Fix.in Fix.out = FamSl.id (Obj C (Fix W C)) :=
  funext <| fun _ ↦ rfl

/-- {name}`HomSPF.Fix.out` followed by {name}`HomSPF.Fix.in` is the identity. -/
public protected theorem Fix.out_in_id {W : Skeleton} {C : Cont W W} :
    FamSl.comp Fix.out Fix.in = FamSl.id (Fix W C) :=
  (ConstructiveIso.trans Fix.inOutPrivIso fixMkInternalIso).inv_hom_id

/-- {name}`HomSPF.Fix.in` and {name}`HomSPF.Fix.out` are inverses. -/
@[expose]
public protected def Fix.inOutIso {W : Skeleton} {C : Cont W W} :
    Obj C (Fix W C) ≅ Fix W C where
  hom := Fix.in
  inv := Fix.out
  hom_inv_id := Fix.in_out_id
  inv_hom_id := Fix.out_in_id

/--
The private version of the catamorphism of {name}`HomSPF.pf` -- the slice-morphism
(between the carriers) component of the unique algebra morphism from the initial
algebra ({name}`HomSPF.FixPriv`/{name}`HomSPF.FixPriv.in`) to an arbitrary algebra
of it. (The other component is the commutativity condition for algebra morphisms.)
-/
private def FixPriv.cata {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) (w : SkelType.Obj W) (e : FixPriv W C w) : A w :=
  match e with
    | FixPriv.mk w s s_prop m =>
      a w ⟨⟨s, s_prop⟩, fun d d_prop ↦ FixPriv.cata a (SkelType.map C.bc d) (m d d_prop)⟩

/--
The commutativity-condition component of {name}`HomSPF.FixPriv.cata`,
the private version of the catamorphism, as an algebra morphism.
-/
private theorem FixPriv.cata_commutes
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A) :
    FamSl.comp FixPriv.in (FixPriv.cata a) = FamSl.comp (map C (FixPriv.cata a)) a :=
  rfl

/--
A pointwise formula for {name}`FixPriv.cata` which can be seen as precomposing
{name}`FixPriv.out` to both sides of {name}`FixPriv.cata_commutes`, then
canceling the {name}`FixPriv.out`/{name}`FixPriv.in` composition on the left side.
-/
private theorem FixPriv.cata_eq_out_map_cata_pointwise
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A)
    (w : SkelType.Obj W) (e : FixPriv W C w) :
    FixPriv.cata a w e = a w (map C (FixPriv.cata a) w (FixPriv.out w e)) :=
  match e with | mk _ _ _ _ => rfl

/--
Extensional form of {name}`FixPriv.cata_eq_out_map_cata_pointwise`, as an
equality of {name}`FamSl.Hom`s.
-/
private theorem FixPriv.cata_eq_out_map_cata
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A) :
    FixPriv.cata a = FamSl.comp FixPriv.out (FamSl.comp (map C (FixPriv.cata a)) a) :=
  funext <| fun w ↦ funext <| FixPriv.cata_eq_out_map_cata_pointwise a w

/-- {name}`HomSPF.FixPriv.cata` as an algebra morphism. -/
private def FixPriv.cataAlg {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Algebra.Hom (FixPriv.alg (C := C)) ⟨A, a⟩ where
  f := FixPriv.cata (C := C) (A := A) a

/--
{name}`HomSPF.FixPriv.cataAlg` as an inhabitant of the type of algebra morphisms
from the catamorphism into a given algebra.
-/
@[instance_reducible]
private instance FixPriv.instInhabited {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Inhabited (Algebra.Hom (FixPriv.alg (C := C)) ⟨A, a⟩) where
  default := FixPriv.cataAlg (C := C) a

/--
Pointwise uniqueness of {name}`HomSPF.FixPriv.cataAlg` among inhabitants of the type of
algebra morphisms from the catamorphism into a given algebra.
-/
private theorem FixPriv.cataUniquePointwise {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) (α : Algebra.Hom (FixPriv.alg (C := C)) ⟨A, a⟩)
    (w : SkelType.Obj W) (e : FixPriv W C w) :
    α.f w e = FixPriv.cata a w e :=
  match e with
    | FixPriv.mk w s s_prop m =>
      Eq.trans
        (congrFun (congrFun α.h w) ⟨⟨s, s_prop⟩, m⟩).symm
        (congrArg
          (a w)
            (Sigma.ext
              rfl
              (heq_of_eq <| funext <| fun d ↦ funext <| fun d_prop ↦
                FixPriv.cataUniquePointwise a α (SkelType.map C.bc d) (m d d_prop))))

/--
Uniqueness of {name}`HomSPF.FixPriv.cata` among morphism components of inhabitants
of the type of algebra morphisms from the catamorphism into a given algebra.
-/
private theorem FixPriv.cataUnique {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) (α : Algebra.Hom (FixPriv.alg (C := C)) ⟨A, a⟩) :
    α.f = FixPriv.cata a :=
  funext <| fun w ↦ funext <| fun e ↦ FixPriv.cataUniquePointwise a α w e

/--
Uniqueness of {name}`HomSPF.FixPriv.cataAlg` among inhabitants of the type of
algebra morphisms from the catamorphism into a given algebra.
-/
@[instance_reducible]
private instance FixPriv.instUnique {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Unique (Algebra.Hom (FixPriv.alg (C := C)) ⟨A, a⟩) where
  uniq := fun m ↦ by ext ; exact FixPriv.cataUnique a m

/--
The catamorphism of {name}`HomSPF.pf` -- the slice-morphism (between the carriers)
component of the unique algebra morphism from the initial algebra
({name}`HomSPF.Fix`/{name}`HomSPF.Fix.in`) to an arbitrary algebra of it.
(The other component is the commutativity condition for algebra morphisms.)
-/
public protected def Fix.cata {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : FamSl.Hom (Fix W C) A :=
  FamSl.comp fixInternal (FixPriv.cata (C := C) (A := A) a)

/--
The commutativity-condition component of {name}`HomSPF.Fix.cata`,
the catamorphism, as an algebra morphism.
-/
private theorem Fix.cata_commutes
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A) :
    FamSl.comp Fix.in (Fix.cata a) = FamSl.comp (map C (Fix.cata a)) a :=
  rfl

/-- {name}`HomSPF.Fix.cata` as an algebra morphism. -/
@[expose]
public protected def Fix.cataAlg {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Algebra.Hom (Fix.alg (C := C)) ⟨A, a⟩ where
  f := Fix.cata (C := C) (A := A) a

/--
{name}`HomSPF.Fix.cataAlg` as an inhabitant of the type of algebra morphisms
from the catamorphism into a given algebra.
-/
@[instance_reducible]
public protected instance Fix.instInhabited {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Inhabited (Algebra.Hom (Fix.alg (C := C)) ⟨A, a⟩) where
  default := Fix.cataAlg (C := C) a

end HomSPF

/-!
## Slice polynomial functors as finite containers (type-family formulation)
-/

namespace FamSPF

open GebLang.Category (ConstructiveIso.symm ConstructiveIso.trans ConstructiveIso.mapIso
    SkelType.Obj SkelType.SlObj FamSl.Hom FamSl.id FamSl.comp)
open scoped CategoryTheory
open CategoryTheory.Endofunctor (Algebra Coalgebra)
open FintypeCat (Skeleton)

/--
Container for a polynomial functor internal to {name}`FintypeCat.Skeleton`,
in the type-family formulation with a (finite) slice of the codomain {name}`Z` (the
type of shapes, {name}`FamSPF.Cont.shape`) and a mapping from its sigma type to a (finite)
slice of the domain {name}`W` (the type of directions, {name}`FamSPF.Cont.dir`).
-/
public structure Cont (W Z : Skeleton) : Type 0 where
  /-- Number of shapes per codomain element. -/
  shape : SkelType.Obj Z → Skeleton
  /--
  Number of directions per codomain element, shape at that element,
  and domain element.
  -/
  dir : (z : SkelType.Obj Z) → SkelType.Obj (shape z) → SkelType.Obj W → Skeleton

/--
The induced polynomial functor across slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def pf {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W ⥤ SkelType.SlObj Z :=
  FamAdj.pf (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2)

/--
The object-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def Obj {W Z : Skeleton} (C : Cont W Z) : SkelType.SlObj W → SkelType.SlObj Z :=
  (pf C).obj

/-- Explicit form of {name}`FamSPF.Obj`, for documentation and rewriting. -/
@[expose]
public def ObjExplicit {W Z : Skeleton} (C : Cont W Z) (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Type 0 :=
  Σ s : SkelType.Obj (C.shape z), (w : SkelType.Obj W) → SkelType.Obj (C.dir z s w) → A w

/-- Proof that the "explicit form" {name}`FamSPF.ObjExplicit` does equal {name}`FamSPF.Obj`. -/
public theorem obj_eq_objExplicit {W Z : Skeleton} (C : Cont W Z)
    (A : SkelType.SlObj W) (z : SkelType.Obj Z) :
    Obj C A z = ObjExplicit C A z :=
  FamAdj.pf_obj_eq_pfExplicit (SkelType.Obj ∘ C.shape) (fun s ↦ SkelType.Obj ∘ C.dir s.1 s.2) A z

/--
The morphism-map component of the induced polynomial functor across
slices of {lean}`Type 0` over {name}`Fin` types.
-/
@[expose]
public def map {W Z : Skeleton} (C : Cont W Z)
    {A B : SkelType.SlObj W} : FamSl.Hom A B → FamSl.Hom (Obj C A) (Obj C B) :=
  (pf C).map

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We make it private
and use it in a private {kw}`def` below, and use that in turn to hide that
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Fix`
uses this type, which is exported because all {kw}`inductive`s are.
-/
private inductive FixPriv (W : Skeleton) (C : Cont W W) : SkelType.SlObj W where
  /-- Provides every constructor (differentiated via shape) of {name}`FamSPF.FixPriv`. -/
  | mk (w : SkelType.Obj W)
    (s : SkelType.Obj (C.shape w))
    (m : (d : SkelType.Obj W) → SkelType.Obj (C.dir w s d) → FixPriv W C d) :
    FixPriv W C w

/--
The private version of the action of the initial algebra of the functor
induced by a {name}`FamSPF.Cont`.
-/
private def FixPriv.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (FixPriv W C)) (FixPriv W C) :=
  fun w pfel ↦ FixPriv.mk w pfel.1 pfel.2

/--
The inverse of the private version of the action of the initial algebra of
the functor induced by a {name}`FamSPF.Cont`.
-/
private def FixPriv.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (FixPriv W C)) :=
  fun w fel ↦ match fel with | FixPriv.mk w s m => ⟨s, m⟩

/-- {name}`FamSPF.FixPriv.in` and {name}`FamSPF.FixPriv.out` are inverses. -/
private def FixPriv.inOutIso {W : Skeleton} {C : Cont W W} :
    Obj C (FixPriv W C) ≅ FixPriv W C where
  hom := FixPriv.in
  inv := FixPriv.out
  inv_hom_id := funext <| fun w ↦ funext <| fun e ↦ match e with | mk _ _ _ => rfl

/--
A private {kw}`def` wrapper for {name}`FamSPF.FixPriv` which we use below in
{name (scope := "GebLang.Constructive.DataStructures.SlicePolyFunc.Container")}`FamSPF.Fix`
because even a private {kw}`inductive` is exported, whereas
a private {kw}`def` is not.
-/
private def FixInternal (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 :=
  FixPriv W C w

/--
The least fixpoint, or object component of the initial algebra, of a polynomial
endofunctor on a slice of {lean}`Type 0` over a finite type. We give it only a
private field of a private type to ensure that external uses can only be
through its exported universal properties.

This structure cannot be in {lean}`Prop`, but as of this writing a linter bug
causes an internal error when {lit}`lint` is run on it, so we skip linting
that aspect of it.
-/
@[nolint structureInType]
public structure Fix (W : Skeleton) (C : Cont W W) (w : SkelType.Obj W) : Type 0 where
  /-- The private definition which in turn wraps the {kw}`inductive`. -/
  private internal : FixInternal W C w

/-- Make a {name}`FamSPF.Fix` from a {name}`FamSPF.FixPriv`. -/
private def fixMk {W : Skeleton} {C : Cont W W} : FamSl.Hom (FixPriv W C) (Fix W C) :=
  fun _ ↦ Fix.mk

/-- Extract the {name}`FamSPF.FixPriv` from a {name}`FamSPF.Fix`. -/
private def fixInternal {W : Skeleton} {C : Cont W W} : FamSl.Hom (Fix W C) (FixPriv W C) :=
  fun _ ↦ Fix.internal

/-- {name}`FamSPF.fixMk` and {name}`FamSPF.fixInternal` are inverses. -/
private def fixMkInternalIso {W : Skeleton} {C : Cont W W} :
    FixPriv W C ≅ Fix W C where
  hom := fixMk
  inv := fixInternal

/-- Mapping {name}`FamSPF.fixMk` and {name}`FamSPF.fixInternal` yields inverses. -/
private def mapFixMkInternalIso {W : Skeleton} {C : Cont W W} :
    Obj C (FixPriv W C) ≅ Obj C (Fix W C) :=
  ConstructiveIso.mapIso (pf C) fixMkInternalIso

/--
The first part of the action of the initial algebra of the functor
induced by a {name}`FamSPF.Cont` -- taking a public (opaque) representation
({name}`FamSPF.Fix`), but returning a private (transparent) one ({name}`FamSPF.FixPriv`).
-/
private def Fix.inPriv {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (FixPriv W C) :=
  FamSl.comp (map C fixInternal) FixPriv.in

/--
The action of the initial algebra of the functor induced
by a {name}`FamSPF.Cont`.
-/
public protected def Fix.in {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Obj C (Fix W C)) (Fix W C) :=
  FamSl.comp Fix.inPriv fixMk

/-- {name}`FamSPF.Fix`/{name}`FamSPF.Fix.in` as an algebra. -/
@[expose]
public protected def Fix.alg {W : Skeleton} {C : Cont W W} :
    Algebra (pf C) where
  a := Fix W C
  str := Fix.in (C := C)

/--
The second part of the inverse of the action of the initial algebra of the functor
induced by a {name}`FamSPF.Cont` -- taking a private (transparent) representation
({name}`FamSPF.FixPriv`), but returning a public (opaque) one ({name}`FamSPF.Fix`).
This is the inverse of {name}`FamSPF.Fix.inPriv`.
-/
private def Fix.outPriv {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (FixPriv W C) (Obj C (Fix W C)) :=
  FamSl.comp FixPriv.out (map C fixMk)

/-- {name}`FamSPF.Fix.inPriv` and {name}`FamSPF.Fix.outPriv` are inverses. -/
private def Fix.inOutPrivIso {W : Skeleton} {C : Cont W W} :
    Obj C (Fix W C) ≅ FixPriv W C :=
  ConstructiveIso.trans (ConstructiveIso.symm mapFixMkInternalIso) FixPriv.inOutIso

/--
The inverse of the action of the initial algebra of the functor induced
by a {name}`FamSPF.Cont`.
-/
public protected def Fix.out {W : Skeleton} {C : Cont W W} :
    FamSl.Hom (Fix W C) (Obj C (Fix W C)) :=
  FamSl.comp fixInternal Fix.outPriv

/-- {name}`FamSPF.Fix`/{name}`FamSPF.Fix.out` as an algebra. -/
@[expose]
public protected def Fix.coalg {W : Skeleton} {C : Cont W W} :
    Coalgebra (pf C) where
  V := Fix W C
  str := Fix.out (C := C)

/-- {name}`FamSPF.Fix.in` followed by {name}`FamSPF.Fix.out` is the identity. -/
public protected theorem Fix.in_out_id {W : Skeleton} {C : Cont W W} :
    FamSl.comp Fix.in Fix.out = FamSl.id (Obj C (Fix W C)) :=
  funext <| fun _ ↦ rfl

/-- {name}`FamSPF.Fix.out` followed by {name}`FamSPF.Fix.in` is the identity. -/
public protected theorem Fix.out_in_id {W : Skeleton} {C : Cont W W} :
    FamSl.comp Fix.out Fix.in = FamSl.id (Fix W C) :=
  (ConstructiveIso.trans Fix.inOutPrivIso fixMkInternalIso).inv_hom_id

/-- {name}`FamSPF.Fix.in` and {name}`FamSPF.Fix.out` are inverses. -/
@[expose]
public protected def Fix.inOutIso {W : Skeleton} {C : Cont W W} :
    Obj C (Fix W C) ≅ Fix W C where
  hom := Fix.in
  inv := Fix.out
  hom_inv_id := Fix.in_out_id
  inv_hom_id := Fix.out_in_id

/--
The private version of the catamorphism of {name}`FamSPF.pf` -- the slice-morphism
(between the carriers) component of the unique algebra morphism from the initial
algebra ({name}`FamSPF.FixPriv`/{name}`FamSPF.FixPriv.in`) to an arbitrary algebra
of it. (The other component is the commutativity condition for algebra morphisms.)
-/
private def FixPriv.cata {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) (w : SkelType.Obj W) (e : FixPriv W C w) : A w :=
  match e with | FixPriv.mk w s m => a w ⟨s, fun w' d ↦ FixPriv.cata a w' (m w' d)⟩

/--
The commutativity-condition component of {name}`FamSPF.FixPriv.cata`,
the private version of the catamorphism, as an algebra morphism.
-/
private theorem FixPriv.cata_commutes
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A) :
    FamSl.comp FixPriv.in (FixPriv.cata a) = FamSl.comp (map C (FixPriv.cata a)) a :=
  rfl

/--
The catamorphism of {name}`FamSPF.pf` -- the slice-morphism (between the carriers)
component of the unique algebra morphism from the initial algebra
({name}`FamSPF.Fix`/{name}`FamSPF.Fix.in`) to an arbitrary algebra of it.
(The other component is the commutativity condition for algebra morphisms.)
-/
public protected def Fix.cata {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : FamSl.Hom (Fix W C) A :=
  FamSl.comp fixInternal (FixPriv.cata (C := C) (A := A) a)

/--
The commutativity-condition component of {name}`FamSPF.Fix.cata`,
the catamorphism, as an algebra morphism.
-/
private theorem Fix.cata_commutes
    {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W} (a : FamSl.Hom (Obj C A) A) :
    FamSl.comp Fix.in (Fix.cata a) = FamSl.comp (map C (Fix.cata a)) a :=
  rfl

/-- {name}`FamSPF.Fix.cata` as an algebra morphism. -/
@[expose]
public protected def Fix.cataAlg {W : Skeleton} {C : Cont W W} {A : SkelType.SlObj W}
    (a : FamSl.Hom (Obj C A) A) : Algebra.Hom (Fix.alg (C := C)) ⟨A, a⟩ where
  f := Fix.cata (C := C) (A := A) a

end FamSPF

end GebLang.DataStructures.SlicePolyFunc
