/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

import GebLang.Manual.Constructive
import GebLang.Manual.DataStructures
import GebLang.Manual.Fintype
import GebLang.Manual.Index
import GebLang.Manual.PolynomialFunctors
import GebLang.Manual.TypeFam
import Mathlib.Tactic.TypeStar

/-!
# Reference manual

A bottom-up guide to the core concepts of Geb, with links to the detailed
documentation.

See the [Geb documentation hub](https://rokopt.github.io/geb-lang/) for
a blog, and links to other documentation formats.

## Constructive library analogues

{module}`GebLang.Manual.Constructive`

Constructive analogues for a number of concepts for which {lit}`mathlib` has
implementations that depend unnecessarily on {name}`Classical.choice`.

## Type families

{module}`GebLang.Manual.TypeFam`

Utilities related to the dependent-type-family formulation of slice categories.

## Finite types

{module}`GebLang.Manual.Fintype`

Utilities related to the category of finite types.

## Polynomial-functor components

{module}`GebLang.Manual.PolynomialFunctors`

The base change functor and its adjoints -- dependent sum and dependent
product -- between type-family (equivalently, slice or discrete-presheaf)
categories, in two different forms: via diagrams in {lean}`Type*`,
and via dependent-type families.

## Data structures

{module}`GebLang.Manual.DataStructures`

Initial algebras of polynomial functors, yielding dependent inductive types.

## Index

{module}`GebLang.Manual.Index`

## Next

{module}`GebLang.Manual.Constructive`
-/
