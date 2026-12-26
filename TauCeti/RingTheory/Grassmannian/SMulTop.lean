/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian
import scripts.DocRoles

set_option doc.verso true

/-!
# Grassmannian points of a reduction $`M / I \cdot M`

Let $`A` be a commutative ring with an ideal $`I` and let $`M` be an $`A`-module. A point $`x` of
the Grassmannian $`G(k, M / I \cdot M; A / I)` is an $`(A / I)`-submodule of the reduction
$`M / I \cdot M`. Pulling it back along the quotient map gives a submodule
{forward}`Module.Grassmannian.comapMkQ` of $`x` in $`M`, the kernel of
$`M \to (M / I \cdot M) / x`, which contains $`I \cdot M` and maps onto $`x`.

## Main definitions

* {forward}`Module.Grassmannian.comapMkQ` $`x`: the kernel of $`M \to (M / I \cdot M) / x`.

## Main results

* {forward}`Module.Grassmannian.smul_top_le_comapMkQ`: $`I \cdot M` is contained in
  {forward}`Module.Grassmannian.comapMkQ` of $`x`.
* {forward}`Module.Grassmannian.map_mkQ_comapMkQ`: the image of
  {forward}`Module.Grassmannian.comapMkQ` of $`x` in $`M / I \cdot M` is $`x`.
* {forward}`Module.Grassmannian.comapMkQ_injective`: $`x` is determined by
  {name}`Module.Grassmannian.comapMkQ` of $`x`.
-/

public section

namespace Module.Grassmannian

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {k : ℕ}

/-- For a point {lean}`x` of the Grassmannian of quotients of $`M / I \cdot M` over $`A / I`, the
submodule of the vectors of {lean}`M` whose class lies in {lean}`x`: the kernel of
$`M \to (M / I \cdot M) / x`. -/
def comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) : Submodule A M :=
  (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ

/-- Unfolds {name}`Module.Grassmannian.comapMkQ`. -/
theorem comapMkQ_def (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ = (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ :=
  (rfl)

/-- A vector lies in {lean}`x.comapMkQ` exactly when its class modulo $`I \cdot M` lies in
{lean}`x`. -/
@[simp]
theorem mem_comapMkQ {x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} {m : M} :
    m ∈ x.comapMkQ ↔ Submodule.Quotient.mk m ∈ x.toSubmodule :=
  Iff.rfl

/-- The kernel {name}`Module.Grassmannian.comapMkQ` of $`x` contains $`I \cdot M`. -/
theorem smul_top_le_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    I • ⊤ ≤ x.comapMkQ := fun m hm ↦ by
  rw [mem_comapMkQ, (Submodule.Quotient.mk_eq_zero _).2 hm]
  exact x.toSubmodule.zero_mem

/-- The image of {lean}`x.comapMkQ` in $`M / I \cdot M` is {lean}`x`, viewed as an
{lean}`A`-submodule. -/
theorem map_mkQ_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ.map (I • ⊤ : Submodule A M).mkQ = x.toSubmodule.restrictScalars A :=
  Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _

/-- A point of the Grassmannian is determined by its kernel {name}`Module.Grassmannian.comapMkQ` of
$`x`. -/
theorem comapMkQ_injective :
    Function.Injective
      (comapMkQ : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k → Submodule A M) :=
  fun x y h ↦ Grassmannian.ext <| Submodule.restrictScalars_injective A _ _ <| by
    rw [← map_mkQ_comapMkQ x, h, map_mkQ_comapMkQ]

/-- Two points of the Grassmannian have the same kernel exactly when they are equal. -/
@[simp]
theorem comapMkQ_inj {x y : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} :
    x.comapMkQ = y.comapMkQ ↔ x = y :=
  comapMkQ_injective.eq_iff

end Module.Grassmannian
