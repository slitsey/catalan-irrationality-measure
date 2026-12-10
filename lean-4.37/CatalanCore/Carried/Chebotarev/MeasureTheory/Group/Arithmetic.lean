/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit true

public section

@[to_additive]
instance MulMemClass.measurableMul {M S : Type*} [Mul M] [MeasurableSpace M] [MeasurableMul M]
    [SetLike S M] [MulMemClass S M] (s : S) : MeasurableMul s where
  measurable_const_mul c := (measurable_subtypeVal.const_mul (c : M)).subtype_mk
  measurable_mul_const c := (measurable_subtypeVal.mul_const (c : M)).subtype_mk
