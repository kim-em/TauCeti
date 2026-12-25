/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients by products of submodules

The quotient by a product submodule is the product of the two quotients:

the linear equivalence $`(M \times N) / (p \times q) \simeq_{\ell} (M / p) \times (N / q)`.

Mathlib has the additive-group form of this statement, {name}`QuotientAddGroup.prodAddEquiv`;
{forward (full := Submodule.quotientProdEquiv)}`quotientProdEquiv` below records the analogous
scalar-compatible equivalence, which is the form module-theoretic consumers need. There is no
submodule form upstream.

## Main declarations

* {forward}`Submodule.quotientProdEquiv`: a linear equivalence
  $`(M \times N) / \operatorname{prod}(p, q) \simeq (M / p) \times (N / q)`.
* {forward}`Submodule.finrank_quotient_prod`: the ranks of the quotients add.
* {forward}`LinearMap.cokerProdMapEquiv`: the cokernel of $`\operatorname{prodMap}(f, g)` is the
  product of the cokernels of $`f` and $`g`.
* {forward}`LinearMap.cokerProdMapEquivOfSurjective`: for surjective $`f`, the cokernel of
  $`\operatorname{prodMap}(f, g)` is the cokernel of $`g`.
* {forward}`LinearMap.finite_quotient_range_prodMap`,
  {forward}`LinearMap.finrank_quotient_range_prodMap`: the cokernel of
  $`\operatorname{prodMap}(f, g)` is finite when those of $`f` and $`g` are, with the summed rank.

## Implementation notes

{forward (full := Submodule.quotientProdEquiv)}`quotientProdEquiv` is assembled from
{name}`Submodule.liftQ`, {name}`Submodule.mapQ` and {name}`LinearMap.coprod`, so its computation
rules are stated in the {name}`Submodule.Quotient.mk` API rather than through {name}`AddEquiv`
wrappers.
-/

public section

namespace Submodule

section Quotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]

/-- The quotient by a product of submodules is the product of the quotients.

This is the module analogue of {name}`QuotientAddGroup.prodAddEquiv`. Its action and inverse action
on quotient representatives are recorded by {forward}`quotientProdEquiv_apply_mk` and
{forward}`quotientProdEquiv_symm_apply_mk`. -/
def quotientProdEquiv (p : Submodule R M) (q : Submodule R N) :
    ((M × N) ⧸ p.prod q) ≃ₗ[R] (M ⧸ p) × (N ⧸ q) :=
  .ofLinearMap ((p.prod q).liftQ (p.mkQ.prodMap q.mkQ) (by simp))
    ((p.mapQ _ (.inl R M N) (prod_comap_inl p q).ge).coprod
      (q.mapQ _ (.inr R M N) (prod_comap_inr p q).ge))
    (by ext <;> simp) (by ext <;> simp)

@[simp]
theorem quotientProdEquiv_apply_mk (p : Submodule R M) (q : Submodule R N) (x : M × N) :
    quotientProdEquiv p q (Quotient.mk x) = (Quotient.mk x.1, Quotient.mk x.2) := by
  simp [quotientProdEquiv]

@[simp]
theorem quotientProdEquiv_symm_apply_mk
    (p : Submodule R M) (q : Submodule R N) (x : M) (y : N) :
    (quotientProdEquiv p q).symm (Quotient.mk x, Quotient.mk y) = Quotient.mk (x, y) := by
  simp [quotientProdEquiv, ← Quotient.mk_add]

/-- The quotient by a product of submodules has rank the sum of the two quotients' ranks. -/
@[simp]
theorem finrank_quotient_prod [StrongRankCondition R] (p : Submodule R M) (q : Submodule R N)
    [Module.Free R (M ⧸ p)] [Module.Free R (N ⧸ q)]
    [Module.Finite R (M ⧸ p)] [Module.Finite R (N ⧸ q)] :
    Module.finrank R ((M × N) ⧸ p.prod q)
      = Module.finrank R (M ⧸ p) + Module.finrank R (N ⧸ q) := by
  rw [(quotientProdEquiv p q).finrank_eq, Module.finrank_prod]

end Quotient

end Submodule

namespace LinearMap

variable {R M N M' N' : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  (f : M →ₗ[R] N) (g : M' →ₗ[R] N')

/-- The cokernel of {lean}`f.prodMap g` is the product of the cokernels of {lean}`f` and {lean}`g`.
-/
def cokerProdMapEquiv :
    ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[R] (N ⧸ range f) × (N' ⧸ range g) :=
  (Submodule.quotEquivOfEq _ _ (range_prodMap f g)).trans (Submodule.quotientProdEquiv _ _)

@[simp]
theorem cokerProdMapEquiv_mk (x : N × N') :
    cokerProdMapEquiv f g (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2) := by
  simp [cokerProdMapEquiv]

@[simp]
theorem cokerProdMapEquiv_symm_mk (y : N) (y' : N') :
    (cokerProdMapEquiv f g).symm (Submodule.Quotient.mk y, Submodule.Quotient.mk y') =
      Submodule.Quotient.mk (y, y') := by
  simp [cokerProdMapEquiv, LinearEquiv.symm_apply_eq]

variable {f} in
/-- When {lean}`f` is surjective, the cokernel of {lean}`f.prodMap g` is the cokernel of {lean}`g`,
through the second component, with inverse $`[y] \mapsto [(0, y)]`. -/
def cokerProdMapEquivOfSurjective (hf : Function.Surjective f) :
    ((N × N') ⧸ range (f.prodMap g)) ≃ₗ[R] N' ⧸ range g :=
  haveI : Subsingleton (N ⧸ range f) := Submodule.Quotient.subsingleton_iff.2 (range_eq_top.2 hf)
  letI : Unique (N ⧸ range f) := uniqueOfSubsingleton 0
  (cokerProdMapEquiv f g).trans LinearEquiv.uniqueProd

variable {f} in
@[simp]
theorem cokerProdMapEquivOfSurjective_mk (hf : Function.Surjective f) (y : N × N') :
    cokerProdMapEquivOfSurjective g hf (Submodule.Quotient.mk y) = Submodule.Quotient.mk y.2 := by
  simp [cokerProdMapEquivOfSurjective]

variable {f} in
@[simp]
theorem cokerProdMapEquivOfSurjective_symm_mk (hf : Function.Surjective f) (y : N') :
    (cokerProdMapEquivOfSurjective g hf).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (0, y) := by
  rw [LinearEquiv.symm_apply_eq, cokerProdMapEquivOfSurjective_mk]

variable {f g} in
/-- The cokernel of {lean}`f.prodMap g` is the product of the cokernels of {lean}`f` and {lean}`g`,
so it is finite when they are. -/
instance finite_quotient_range_prodMap [Module.Finite R (N ⧸ range f)]
    [Module.Finite R (N' ⧸ range g)] : Module.Finite R ((N × N') ⧸ range (f.prodMap g)) :=
  .equiv (cokerProdMapEquiv f g).symm

/-- The cokernel of {lean}`f.prodMap g` has rank the sum of the ranks of the cokernels of {lean}`f`
and {lean}`g`. -/
@[simp]
theorem finrank_quotient_range_prodMap [StrongRankCondition R] [Module.Free R (N ⧸ range f)]
    [Module.Free R (N' ⧸ range g)] [Module.Finite R (N ⧸ range f)]
    [Module.Finite R (N' ⧸ range g)] :
    Module.finrank R ((N × N') ⧸ range (f.prodMap g)) =
      Module.finrank R (N ⧸ range f) + Module.finrank R (N' ⧸ range g) := by
  rw [(cokerProdMapEquiv f g).finrank_eq, Module.finrank_prod]

end LinearMap
