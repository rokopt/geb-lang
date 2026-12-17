/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Mathlib.CategoryTheory.FintypeCat
public import GebLang.Constructive.Category.Cat
public import GebLang.Constructive.Category.Functor

/-! # Finitary slice polynomial functors

For an extensive reference on polynomial functors, see
[Polynomial Functors: A Mathematical Theory of Interaction][niu2023polynomial].

[niu2023polynomial]: https://arxiv.org/abs/2312.00990
-/

open CategoryTheory
open ConstructiveCat

universe u

/-! ## Families of {lean}`Type u` -/

namespace FamSl

/-- A slice object of {lean}`Type u` as a type family. -/
@[expose]
public def Obj (X : Type u) : Type (u + 1) := X → Type u

/-- A slice morphism of {lean}`Type u` as a type family. -/
@[expose]
public def Hom {X : Type u} (A B : Obj X) : Type u := (x : X) → A x → B x

/-- The identity of a {lean}`FamSl.Obj`. -/
public def id {X : Type u} (A : Obj X) : Hom A A := fun x ↦ _root_.id (α := A x)

/-- The composition of a {lean}`FamSl.Obj`. -/
public def comp {X : Type u} {A B C : Obj X} (f : Hom A B) (g : Hom B C) : Hom A C :=
  fun x ↦ g x ∘ f x

/-- Underlying quiver for {lit}`FamSl`. -/
public instance FamSlQuiv (X : Type u) : Quiver (Obj X) where
  Hom := Hom

/-- Category data for {lit}`FamSl`. -/
public instance FamSlCStr (X : Type u) : CategoryStruct.{u, u + 1} (Obj X) where
  id := id
  comp := comp

/-- Right-identity for {lit}`FamSl`. -/
public theorem id_comp {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp (𝟙 A) f = f :=
  funext <| fun _ ↦ rfl

/-- Left-identity for {lit}`FamSl`. -/
public theorem comp_id {X : Type u} {A B : Obj X} (f : A ⟶ B) : comp f (𝟙 B) = f :=
  funext <| fun _ ↦ rfl

/-- Associativity for {lit}`FamSl`. -/
public theorem assoc {X : Type u} {A B C D : Obj X} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
  (f ≫ g) ≫ h = f ≫ g ≫ h :=
    funext <| fun _ ↦ rfl

/-- Category instance for {lit}`FamSl`. -/
public instance FamSlCat (X : Type u) : LargeCategory.{u} (Obj X) where
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

end FamSl

/-! ## Base change and adjoints induced by {lean}`Type` morphisms -/

namespace HomAdj

open CategoryTheory
open FamSl

/-- The object-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def BC.obj {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ A (f y)

/-- The morphism-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
public def BC.hom {X Y : Type u} (f : Y ⟶ X) {A B : FamSl.Obj X} :
  (A ⟶ B) → (BC.obj f A ⟶ BC.obj f B) :=
    fun g q ↦ g (f q)

/-- Functoriality of {lean}`BC.hom`. -/
public def BCFunc {X Y : Type u} (f : Y ⟶ X) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := BC.obj f
  map := BC.hom f

/-- Identity law for {lean}`BC.hom`. -/
public theorem BC.map_id {X Y : Type u} (f : Y ⟶ X) :
  ∀ (A : FamSl.Obj X), BC.hom f (𝟙 A) = 𝟙 (BC.obj f A) :=
    CategoryTheory.Functor.map_id (BCFunc f)

/-- Composition law for {lean}`BC.hom`. -/
public theorem BC.map_comp {X Y : Type u} (f : Y ⟶ X) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), BC.hom f (g ≫ h) = BC.hom f g ≫ BC.hom f h :=
    CategoryTheory.Functor.map_comp (BCFunc f)

/-- The object-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DS.obj {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ Σ (x : { x' : X // f x' = y }), A x

/-- The morphism-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DS.hom {X Y : Type u} (f : X ⟶ Y) {A B : FamSl.Obj X} :
  (A ⟶ B) → (DS.obj f A ⟶ DS.obj f B) :=
    fun g _ a ↦ ⟨ ⟨ a.1.val , a.1.property ⟩ , g a.1.val a.2 ⟩

/-- Functoriality of {lean}`DS.hom`. -/
public def DSFunc {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := DS.obj f
  map := DS.hom f

/-- Identity law for {lean}`DS.hom`. -/
public theorem DS.map_id {X Y : Type u} (f : X ⟶ Y) :
  ∀ (A : FamSl.Obj X), DS.hom f (𝟙 A) = 𝟙 (DS.obj f A) :=
    CategoryTheory.Functor.map_id (DSFunc f)

/-- Composition law for {lean}`DS.hom`. -/
public theorem DS.map_comp {X Y : Type u} (f : X ⟶ Y) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), DS.hom f (g ≫ h) = DS.hom f g ≫ DS.hom f h :=
    CategoryTheory.Functor.map_comp (DSFunc f)

/-- The object-map component of the dependent-product functor across
slices of {lean}`Type u` induced by a morphism.
-/
@[expose]
public def DP.obj {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X → FamSl.Obj Y :=
  fun A y ↦ (x : X) → f x = y → A x

/-- The morphism-map component of the dependent-product functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DP.hom {X Y : Type u} (f : X ⟶ Y) {A B : FamSl.Obj X} :
  (A ⟶ B) → (DP.obj f A ⟶ DP.obj f B) :=
    fun g _ a x in_image ↦ g x <| a x in_image

/-- Functoriality of {lean}`DP.hom`. -/
public def DPFunc {X Y : Type u} (f : X ⟶ Y) : FamSl.Obj X ⥤ FamSl.Obj Y where
  obj := DP.obj f
  map := DP.hom f

/-- Identity law for {lean}`DP.hom`. -/
public theorem DP.map_id {X Y : Type u} (f : X ⟶ Y) :
  ∀ (A : FamSl.Obj X), DP.hom f (𝟙 A) = 𝟙 (DP.obj f A) :=
    CategoryTheory.Functor.map_id (DPFunc f)

/-- Composition law for {lean}`DP.hom`. -/
public theorem DP.map_comp {X Y : Type u} (f : X ⟶ Y) {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C), DP.hom f (g ≫ h) = DP.hom f g ≫ DP.hom f h :=
    CategoryTheory.Functor.map_comp (DPFunc f)

/-- Dependent product following base change -- the object-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by morphisms. -/
@[expose]
public def RA.obj {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) :
  FamSl.Obj X → FamSl.Obj Z :=
    DP.obj g ∘ BC.obj f

/-- Dependent product following base change -- the morphism-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by morphisms. -/
public def RA.hom {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) {A B : FamSl.Obj X} :
  (A ⟶ B) → (RA.obj f g A ⟶ RA.obj f g B) :=
    DP.hom (X := Y) (Y := Z) (A := BC.obj f A) (B := BC.obj f B) g ∘
    BC.hom (X := X) (Y := Y) (A := A) (B := B) f

/-- Functoriality of {lean}`RA.hom`. -/
public def RAFunc {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj := RA.obj f g
  map := RA.hom f g

/-- Identity law for {lean}`RA.hom`. -/
public theorem RA.map_id {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) :
  ∀ (A : FamSl.Obj X), RA.hom f g (𝟙 A) = 𝟙 (RA.obj f g A) :=
    CategoryTheory.Functor.map_id (RAFunc f g)

/-- Composition law for {lean}`RA.hom`. -/
public theorem RA.map_comp {X Y Z : Type u} (f : Y ⟶ X) (g : Y ⟶ Z) {A B C : FamSl.Obj X} :
  ∀ (h : A ⟶ B) (j : B ⟶ C), RA.hom f g (h ≫ j) = RA.hom f g h ≫ RA.hom f g j :=
    CategoryTheory.Functor.map_comp (RAFunc f g)

/-- Dependent sum following dependent product following base change --
the object-map component of the polynomial functor across slices of {lean}`Type`
induced by morphisms. -/
@[expose]
public def PF.obj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  FamSl.Obj W → FamSl.Obj Z :=
    DS.obj h ∘ RA.obj f g

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by morphisms. -/
public def PF.hom {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  {A B : FamSl.Obj W} : (A ⟶ B) → (PF.obj f g h A ⟶ PF.obj f g h B) :=
    DS.hom (X := Y) (Y := Z) (A := RA.obj f g A) (B := RA.obj f g B) h ∘
    RA.hom (X := W) (Y := X) (Z := Y) f g

/-- Functoriality of {lean}`PF.hom`. -/
public def PFFunc {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  FamSl.Obj W ⥤ FamSl.Obj Z where
    obj := PF.obj f g h
    map := PF.hom f g h

/-- Identity law for {lean}`PF.hom`. -/
public theorem PF.map_id {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z) :
  ∀ (A : FamSl.Obj W), PF.hom f g h (𝟙 A) = 𝟙 (PF.obj f g h A) :=
    CategoryTheory.Functor.map_id (PFFunc f g h)

/-- Composition law for {lean}`PF.hom`. -/
public theorem PF.map_comp {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  {A B C : FamSl.Obj W} :
    ∀ (j : A ⟶ B) (k : B ⟶ C), PF.hom f g h (j ≫ k) = PF.hom f g h j ≫ PF.hom f g h k :=
      CategoryTheory.Functor.map_comp (PFFunc f g h)

/-- Explicit form of {lean}`PF.obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) (z : Z) :
    PF.obj (W := W) (X := X) (Y := Y) (Z := Z) f g h A z =
    Σ s : { s' : Y // h s' = z },
      ((d : X) → g d = s → A (f d))
        :=
    rfl

/-- Curried form of {lean}`PF.obj`. -/
public structure PF.cobj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) (z : Z) : Type u where
    /-- A choice of shape. -/
    pfs : Y
    /-- A proof that {lean}`cobj.pfs` has the expected codomain. -/
    pfs_prop : h pfs = z
    /-- An assignment of a domain element to each direction at the chosen shape. -/
    pfd :
      (d : X) → (dir_prop : g d = pfs) →
      A (f d)

/-- Curry {lean}`PF.obj`. -/
public def PF.curryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : FamSl.Hom (PF.obj f g h A) (PF.cobj f g h A) :=
    fun _ el ↦ { pfs := el.1.val , pfs_prop := el.1.property , pfd := el.2 }

/-- Uncurry {lean}`PF.obj`. -/
public def PF.uncurryObj {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : FamSl.Hom (X := Z) (PF.cobj f g h A) (PF.obj f g h A) :=
    fun _ el ↦ ⟨ ⟨ el.pfs, el.pfs_prop ⟩ , el.pfd ⟩

/-- {lean}`PF.obj` and {lean}`PF.cobj` are isomorphic. -/
public def PF.curryObjIso {W X Y Z : Type u} (f : X ⟶ W) (g : X ⟶ Y) (h : Y ⟶ Z)
  (A : FamSl.Obj W) : Iso (C := FamSl.Obj Z) (PF.obj f g h A) (PF.cobj f g h A) :=
    {
      hom := PF.curryObj f g h A
      inv := PF.uncurryObj f g h A
    }

end HomAdj

/-! ## Base change and adjoints induced by {lean}`Type` families -/

namespace FamAdj

open CategoryTheory
open FamSl
open Sigma

/-- Shorthand for spelled-out {lit}`Σ` -- the category of elements of
a type family viewed as a presheaf over the underlying type viewed as
a discrete category. -/
@[expose]
public def FamEl {X : Type u} : FamSl.Obj.{u} X → Type u := Sigma

/-- First projection of {lean}`FamEl`. -/
public def FE1 {X : Type u} {Y : FamSl.Obj.{u} X} : FamEl Y ⟶ X := TypeCat.ofHom fst

/-- Swap between representations of a parameterized {lean}`FamSl.Obj` as
a {lean}`FamSl.Obj` of a dependent-sum type. -/
@[expose]
public def FamElSwap {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) ⥤
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- Invert {lean}`FamElSwap`. -/
@[expose]
public def FamElSwapInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)) ⥤
  FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x)) :=
    {
      obj := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
      map := fun e f ↦ e ⟨ f.2.1 , f.1 , f.2.2 ⟩
    }

/-- {lean}`FamElSwap` as a morphis in the category of categories. -/
public def FamElSwapIsoHom {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) :=
    Functor.toCatHom <| FamElSwap E

/-- {lean}`FamElSwapInv` as a morphis in the category of categories. -/
public def FamElSwapIsoInv {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x))) ⟶
  Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))) :=
    Functor.toCatHom <| FamElSwapInv E

/-- {lean}`FamElSwap` and {lean}`FamElSwapInv` form an isomorphism in {lean}`Cat`. -/
public def FamElSwapIso {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  @CategoryTheory.Iso Cat ConstructiveCat.constructiveCategory
    (Cat.of (FamSl.Obj (FamEl (fun x : X ↦ Σ z : Z, E z x))))
    (Cat.of (FamSl.Obj (FamEl (fun z : Z ↦ Σ x : X, E z x)))) :=
    {
      hom := FamElSwapIsoHom E
      inv := FamElSwapIsoInv E
    }

/-- The object-map component of the base-change functor across
slices of {lean}`Type` induced by a type family.
-/
@[expose]
public def BC.obj (X : Type u) (Y : FamSl.Obj.{u} X) :
  FamSl.Obj.{u} X → FamSl.Obj.{u} (FamEl Y) :=
    HomAdj.BC.obj (X := X) (Y := FamEl Y) FE1

/-- The morphism-map component of the base-change functor across
slices of {lean}`Type` induced by a morphism.
-/
public def BC.hom {X : Type u} {Y : FamSl.Obj X} {A B : FamSl.Obj X} :
  (A ⟶ B) → (BC.obj X Y A ⟶ BC.obj X Y B) :=
    HomAdj.BC.hom (X := X) (Y := FamEl Y) FE1

/-- Functoriality of {lean}`BC.hom`. -/
@[expose]
public def BCFunc (X : Type u) (Y : FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj (FamEl Y) where
  obj := BC.obj X Y
  map := BC.hom (X := X) (Y := Y)

/-- Identity law for {lean}`BC.hom`. -/
public theorem BC.map_id (X : Type u) (Y : FamSl.Obj.{u} X) :
  ∀ (A : FamSl.Obj X), BC.hom (X := X) (Y := Y) (𝟙 A) = 𝟙 (BC.obj X Y A) :=
    CategoryTheory.Functor.map_id (BCFunc X Y)

/-- Composition law for {lean}`BC.hom`. -/
public theorem BC.map_comp {X : Type u} {Y : FamSl.Obj.{u} X} {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    BC.hom (X := X) (Y := Y) (g ≫ h) = BC.hom g ≫ BC.hom h :=
      CategoryTheory.Functor.map_comp (BCFunc X Y)

/-- The object-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DS.obj (Y : Type u) (X : FamSl.Obj.{u} Y) : FamSl.Obj (FamEl X) → FamSl.Obj Y :=
  fun A y ↦ Σ x : X y, A ⟨ y , x ⟩

/-- The morphism-map component of the dependent-sum functor across
slices of {lean}`Type` induced by a morphism.
-/
public def DS.hom {Y : Type u} {X : FamSl.Obj.{u} Y} {A B : FamSl.Obj (FamEl X)} :
  (A ⟶ B) → (DS.obj Y X A ⟶ DS.obj Y X B) :=
    fun g y a ↦ ⟨ a.1 , g ⟨ y, a.1 ⟩ a.2 ⟩

/-- Functoriality of {lean}`DS.hom`. -/
public def DSFunc (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj := DS.obj Y X
  map := DS.hom (Y := Y) (X := X)

/-- Identity law for {lean}`DS.hom`. -/
public theorem DS.map_id (Y : Type u) (X : FamSl.Obj.{u} Y) :
  ∀ (A : FamSl.Obj (FamEl X)), DS.hom (X := X) (Y := Y) (𝟙 A) = 𝟙 (DS.obj Y X A) :=
    CategoryTheory.Functor.map_id (DSFunc Y X)

/-- Composition law for {lean}`DS.hom`. -/
public theorem DS.map_comp {Y : Type u} {X : FamSl.Obj.{u} Y} {A B C : FamSl.Obj (FamEl X)} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    DS.hom (X := X) (Y := Y) (g ≫ h) = DS.hom g ≫ DS.hom h :=
      CategoryTheory.Functor.map_comp (DSFunc Y X)

/-- The object-map component of the dependent-product functor across
slices of {lean}`Type u` induced by a morphism.
-/
@[expose]
public def DP.obj (Y : Type u) (X : FamSl.Obj.{u} Y) : FamSl.Obj (FamEl X) → FamSl.Obj Y :=
  fun A y ↦ (x : X y) → A ⟨ y, x ⟩

/-- The morphism-map component of the dependent-product functor across
slices of {lean}`Type` induced by a morphism.
-/
@[expose]
public def DP.hom {Y : Type u} {X : FamSl.Obj.{u} Y} {A B : FamSl.Obj (FamEl X)} :
  (A ⟶ B) → (DP.obj Y X A ⟶ DP.obj Y X B) :=
    fun g y a x ↦ g ⟨ y, x ⟩ (a x)

/-- Functoriality of {lean}`DP.hom`. -/
@[expose]
public def DPFunc (Y : Type u) (X : FamSl.Obj Y) : FamSl.Obj (FamEl X) ⥤ FamSl.Obj Y where
  obj := DP.obj Y X
  map := DP.hom (Y := Y) (X := X)

/-- Identity law for {lean}`DP.hom`. -/
public theorem DP.map_id (Y : Type u) (X : FamSl.Obj.{u} Y) :
  ∀ (A : FamSl.Obj (FamEl X)), DP.hom (X := X) (Y := Y) (𝟙 A) = 𝟙 (DP.obj Y X A) :=
    CategoryTheory.Functor.map_id (DPFunc Y X)

/-- Composition law for {lean}`DP.hom`. -/
public theorem DP.map_comp {Y : Type u} {X : FamSl.Obj.{u} Y} {A B C : FamSl.Obj (FamEl X)} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    DP.hom (X := X) (Y := Y) (g ≫ h) = DP.hom g ≫ DP.hom h :=
      CategoryTheory.Functor.map_comp (DPFunc Y X)

/-- Dependent product following base change -- the object-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by type families. -/
@[expose]
public def RA.obj {X Z : Type u} (E : Z → FamSl.Obj X) :
  FamSl.Obj X → FamSl.Obj Z :=
    fun A z ↦ (x : X) → E z x → A x

/-- Dependent product following base change -- the morphism-map
component of the right-adjoint component of a polynomial functor across
slices of {lean}`Type` induced by type families. -/
@[expose]
public def RA.hom {X Z : Type u} (E : Z → FamSl.Obj X)
  {A B : FamSl.Obj X} :
    (A ⟶ B) → (RA.obj E A ⟶ RA.obj E B) :=
      fun f _ a x ↦ f x ∘ a x

/-- Functoriality of {lean}`RA.hom`. -/
@[expose]
public def RAFunc {X Z : Type u} (E : Z → FamSl.Obj X) : FamSl.Obj X ⥤ FamSl.Obj Z where
  obj := RA.obj E
  map := RA.hom E

/-- Identity law for {lean}`RA.hom`. -/
public theorem RA.map_id {X Z : Type u} (E : Z → FamSl.Obj.{u} X) :
  ∀ (A : FamSl.Obj X), RA.hom E (𝟙 A) = 𝟙 (RA.obj E A) :=
    CategoryTheory.Functor.map_id (RAFunc E)

/-- Composition law for {lean}`RA.hom`. -/
public theorem RA.map_comp {X Z : Type u} {E : Z → FamSl.Obj.{u} X} {A B C : FamSl.Obj X} :
  ∀ (g : A ⟶ B) (h : B ⟶ C),
    RA.hom E (g ≫ h) = RA.hom E g ≫ RA.hom E h :=
      CategoryTheory.Functor.map_comp (RAFunc E)

/-- Compose {lean}`DPFunc` and {lean}`BCFunc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`FamElSwap`). -/
@[expose]
public def DPcompBC {X Z : Type u} (E : Z → FamSl.Obj X) : Obj X ⥤ Obj Z :=
  fcomp
    (C := Cat.of (Obj X))
    (D := Cat.of (Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (E := Cat.of (Obj Z))
    (BCFunc X (fun x ↦ Σ z : Z, E z x))
  <| fcomp
    (C := Cat.of (Obj (FamEl fun x ↦ (z : Z) × E z x)))
    (D := Cat.of (Obj (FamEl fun z ↦ (x : X) × E z x)))
    (FamElSwap E)
    (DPFunc Z (fun z ↦ Σ x : X, E z x))

/-- {lean}`RAFunc` is (naturally isomorphic to) a composite of
{lean}`DPFunc` and {lean}`BCFunc` (connected by an isomorphism of
{lean}`FamSl.Obj` categories given by {lean}`FamElSwap`). -/
public def RAisoDPcompBC {X Z : Type u} (E : Z → FamSl.Obj X) :
  @CategoryTheory.Iso (Obj X ⥤ Obj Z) ConstructiveFunctorCat.constructiveCategory
    (RAFunc (X := X) (Z := Z) E) (DPcompBC (X := X) (Z := Z) E) :=
    {
      hom := {
        app A z f e := f e.1 e.2
        naturality A B f := rfl
      }
      inv := {
        app A z f x e := f ⟨ x , e ⟩
        naturality A B f := rfl
      }
    }

/-- Dependent sum following dependent product following base change --
the object-map component of the polynomial functor across slices of {lean}`Type`
induced by type families. -/
@[expose]
public def PF.obj {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W) :
  FamSl.Obj W → FamSl.Obj Z :=
    DS.obj Z T1 ∘ RA.obj E_T

/-- Dependent sum following dependent product following base change --
the morphism-map component of the polynomial functor across slices of {lean}`Type`
induced by type families. -/
public def PF.hom {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W)
  {A B : FamSl.Obj W} : (A ⟶ B) → (PF.obj T1 E_T A ⟶ PF.obj T1 E_T B) :=
    DS.hom (Y := Z) (X := T1) ∘ RA.hom (X := W) (Z := FamEl T1) E_T

/-- Functoriality of {lean}`PF.hom`. -/
public def PFFunc {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W) :
  FamSl.Obj W ⥤ FamSl.Obj Z where
    obj := PF.obj T1 E_T
    map := PF.hom T1 E_T

/-- Identity law for {lean}`PF.hom`. -/
public theorem PF.map_id {W Z : Type u} {T1 : FamSl.Obj Z} (E_T : FamEl T1 → FamSl.Obj.{u} W) :
  ∀ (A : FamSl.Obj W), PF.hom T1 E_T (𝟙 A) = 𝟙 (PF.obj T1 E_T A) :=
    CategoryTheory.Functor.map_id (PFFunc T1 E_T)

/-- Composition law for {lean}`PF.hom`. -/
public theorem PF.map_comp {W Z : Type u} {T1 : FamSl.Obj Z} {E_T : FamEl T1 → FamSl.Obj.{u} W}
  {A B C : FamSl.Obj W} :
    ∀ (g : A ⟶ B) (h : B ⟶ C),
      PF.hom T1 E_T (g ≫ h) = PF.hom T1 E_T g ≫ PF.hom T1 E_T h :=
        CategoryTheory.Functor.map_comp (PFFunc T1 E_T)

/-- Explicit form of {lean}`PF.obj`, for documentation and rewriting. -/
public theorem PF.obj_eq {W Z : Type u} (T1 : FamSl.Obj Z) (E_T : FamEl T1 → FamSl.Obj W)
  (A : FamSl.Obj W) (z : Z) :
    PF.obj (W := W) (Z := Z) T1 E_T A z =
    Σ s : T1 z, (w : W) → E_T ⟨ z, s ⟩ w → A w :=
      rfl

end FamAdj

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
