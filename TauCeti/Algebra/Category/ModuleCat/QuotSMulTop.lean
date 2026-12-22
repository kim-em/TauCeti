/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Regular.SMul

import Mathlib.RingTheory.Regular.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotient-by-$`\pi` endofunctor on {name}`ModuleCat`

For a commutative ring $`W` and an element $`\pi : W`, this file packages Mathlib's
$`\operatorname{QuotSMulTop}(\pi)` and {name}`QuotSMulTop.map` $`\pi` as an endofunctor
{forward}`TauCeti.ModuleCat.quotSMulTopFunctor` $`W` $`\pi` of {name}`ModuleCat` $`W`, together
with the canonical projection {forward}`TauCeti.ModuleCat.quotSMulTopNatTrans` $`W` $`\pi` from
the identity functor $`\mathbb{1}_{\mathrm{ModuleCat}(W)}` to
{forward}`TauCeti.ModuleCat.quotSMulTopFunctor` $`W` $`\pi`, and its defining
$`\operatorname{IsSMulReductionMod}(\pi)` property
({forward}`TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app`).

## Main definitions

* {forward}`TauCeti.ModuleCat.quotSMulTopFunctor`: the endofunctor
  $`M \mapsto \operatorname{QuotSMulTop}(\pi, M)` on {name}`ModuleCat` $`W`.
* {forward}`TauCeti.ModuleCat.quotSMulTopNatTrans`: the canonical quotient projection from the
  identity functor on {name}`ModuleCat` $`W` to {forward}`TauCeti.ModuleCat.quotSMulTopFunctor` $`W`
  $`\pi`.

## Main results

* {forward}`TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app`: each component of
  {forward}`TauCeti.ModuleCat.quotSMulTopNatTrans` $`W` $`\pi` is a reduction modulo $`\pi`.
-/

public section

open CategoryTheory
open scoped Pointwise

universe w

namespace TauCeti.ModuleCat

variable (W : Type w) [CommRing W] (π : W)

/-- The functor {lean}`ModuleCat W ⥤ ModuleCat W` sending $`M` to
$`\operatorname{QuotSMulTop}(\pi, M) = M ⧸ (\pi \cdot \top)`.
-/
@[expose] noncomputable def quotSMulTopFunctor :
    _root_.ModuleCat.{w} W ⥤ _root_.ModuleCat.{w} W where
  obj M := _root_.ModuleCat.of W (QuotSMulTop π M)
  map f := _root_.ModuleCat.ofHom (QuotSMulTop.map π f.hom)
  map_id M := _root_.ModuleCat.hom_ext (QuotSMulTop.map_id π M)
  map_comp f g := _root_.ModuleCat.hom_ext (QuotSMulTop.map_comp π g.hom f.hom)

/-- The canonical projection {lean}`𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`. -/
noncomputable def quotSMulTopNatTrans :
    𝟭 (_root_.ModuleCat.{w} W) ⟶ quotSMulTopFunctor W π where
  app M := _root_.ModuleCat.ofHom (π • (⊤ : Submodule W M)).mkQ
  naturality _ _ _ := _root_.ModuleCat.hom_ext <| by ext x; rfl

@[simp]
theorem quotSMulTopFunctor_obj (M : _root_.ModuleCat.{w} W) :
    (quotSMulTopFunctor W π).obj M = _root_.ModuleCat.of W (QuotSMulTop π M) := (rfl)

@[simp]
theorem quotSMulTopFunctor_map_hom {M N : _root_.ModuleCat.{w} W} (f : M ⟶ N) :
    ((quotSMulTopFunctor W π).map f).hom = QuotSMulTop.map π f.hom := (rfl)

@[simp]
theorem quotSMulTopNatTrans_app_hom (M : _root_.ModuleCat.{w} W) :
    ((quotSMulTopNatTrans W π).app M).hom = (π • (⊤ : Submodule W M)).mkQ := (rfl)

/-- Pointwise evaluation of {lean}`quotSMulTopNatTrans W π` is the canonical quotient projection. -/
theorem quotSMulTopNatTrans_app_apply (M : _root_.ModuleCat.{w} W) (x : M) :
    (quotSMulTopNatTrans W π).app M x = (π • (⊤ : Submodule W M)).mkQ x := (rfl)

/-- Each component of {lean}`quotSMulTopNatTrans W π` is a reduction modulo {lean}`π` (surjective
with kernel $`\pi \cdot M`). -/
theorem isSMulReductionMod_quotSMulTopNatTrans_app (M : _root_.ModuleCat.{w} W) :
    TauCeti.IsSMulReductionMod π ((quotSMulTopNatTrans W π).app M) :=
  (TauCeti.isSMulReductionMod_iff π _).mpr
    ⟨Submodule.mkQ_surjective _, LinearMap.exact_lsmul_mkQ_smul_top M π⟩

end TauCeti.ModuleCat
