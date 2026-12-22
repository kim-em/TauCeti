/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Additive
import TauCeti.Algebra.DirectSum.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension and descent of gradings

A right comodule over the additive monoid algebra $`k[X]` is an $`X`-grading of a $`k`-module $`V`
({name}`TauCeti.Comodule.addMonoidAlgebraEquiv`); for $`X = \mathbb{Z}` it is a representation of
the multiplicative group $`\mathbb{G}_m` on $`V`. Extending scalars along $`k \to K` turns it into a
$`K[X]`-comodule on $`K \otimes_{k} V` ({forward}`TauCeti.Comodule.addMonoidAlgebraBaseChange`),
whose weight submodules are the scalar extensions of those of $`V`.

Conversely, along any ring map $`k \to K`, a $`K[X]`-comodule on $`K \otimes_{k} V` is the scalar
extension of a $`k[X]`-comodule on $`V` exactly when its weight decomposition is the scalar
extension of an internal direct sum decomposition of $`V`. For $`X = \mathbb{Z}`: a representation
of $`\mathbb{G}_m` over $`K` on $`K \otimes_{k} V` descends to $`k`, that is, comes from a
cocharacter of $`\operatorname{GL}(V)` defined over $`k`, exactly when its weight decomposition is
the scalar extension of a $`k`-grading of $`V`. Along a faithfully flat extension, for instance a
field extension, it suffices that each weight submodule is the scalar extension of a $`k`-submodule
of $`V`, and the descended comodule is unique.

## Main definitions

* {forward}`TauCeti.Comodule.addMonoidAlgebraBaseChange`: the scalar extension of a $`k[X]`-comodule
  structure on $`V` to a $`K[X]`-comodule structure on $`K \otimes_{k} V`.

## Main results

* {forward}`TauCeti.Comodule.addWeightSpace_addMonoidAlgebraBaseChange`: the weight submodules of
  the scalar extension are the scalar extensions of the weight submodules.
* {forward}`TauCeti.Comodule.addMonoidAlgebraBaseChange_injective`: along a faithfully flat
  extension, a comodule is determined by its scalar extension.
* {forward}`TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff`: *descent of gradings*; a
  $`K[X]`-comodule on $`K \otimes_{k} V` is the scalar extension of a $`k[X]`-comodule on $`V`
  exactly when its weight decomposition is the scalar extension of an internal direct sum
  decomposition of $`V`.
* {forward}`TauCeti.Comodule.exists_eq_addMonoidAlgebraBaseChange_iff_forall`: along a faithfully
  flat extension, the same, exactly when each weight submodule is the scalar extension of a
  $`k`-submodule.

## References

* J. S. Milne, _Introduction to Shimura varieties_, §2, _Homomorphisms
  $`S \to \operatorname{GL}(V)`_, p. 26, for the criterion that a real weight cocharacter is defined
  over $`\mathbb{Q}` exactly when the weight decomposition is.
* J. C. Jantzen, _Representations of Algebraic Groups_, I.2.11 (representations of
  diagonalizable groups as graded modules).
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section BaseChange

variable {k : Type*} (K : Type*) {X V : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [AddCommMonoid X] [AddCommMonoid V] [Module k V]

/-- *The scalar extension of a grading.* A $`k[X]`-comodule structure on {lean}`V` induces a
$`K[X]`-comodule structure on $`K \otimes_{k} V`: the base-changed comodule over
$`K \otimes_{k} k[X]`, read over $`K[X]` through $`K \otimes_{k} k[X] \simeq K[X]`. For
$`X = \mathbb{Z}`, it is the scalar extension of a representation of $`\mathbb{G}_m`. -/
@[instance_reducible]
noncomputable def addMonoidAlgebraBaseChange (c : Comodule k (AddMonoidAlgebra k X) V) :
    Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V) :=
  letI := c
  letI := baseChange (R := k) (H := AddMonoidAlgebra k X) (M := V) K
  Corestrict (AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := X)).toCoalgEquiv.toCoalgHom

variable {K}

/-- If {lean}`v` has weight {lean}`x`, then $`a \otimes v` has weight {lean}`x` in the scalar
extension of the grading: its coaction is
{lean}`(a ⊗ₜ[k] v) ⊗ₜ[K] AddMonoidAlgebra.single x (1 : K)`. -/
theorem coact_addMonoidAlgebraBaseChange_tmul (c : Comodule k (AddMonoidAlgebra k X) V)
    (a : K) {x : X} {v : V} (hv : letI := c; v ∈ addWeightSpace k X V x) :
    letI := addMonoidAlgebraBaseChange K c
    coact (R := K) (C := AddMonoidAlgebra K X) (a ⊗ₜ[k] v) =
      (a ⊗ₜ[k] v) ⊗ₜ[K] AddMonoidAlgebra.single x (1 : K) := by
  let := c
  rw [mem_addWeightSpace] at hv
  simp [hv]

end BaseChange

section Ring

variable {k K X V : Type*} [CommRing k] [CommRing K] [Algebra k K] [AddCommMonoid X]
  [AddCommGroup V] [Module k V]

/-- *Weight spaces commute with scalar extension*: the {lean}`x`-weight submodule of the scalar
extension of a grading of {lean}`V` is the scalar extension of the {lean}`x`-weight submodule of
{lean}`V`. -/
theorem addWeightSpace_addMonoidAlgebraBaseChange (c : Comodule k (AddMonoidAlgebra k X) V)
    (x : X) :
    letI := addMonoidAlgebraBaseChange K c
    addWeightSpace K X (K ⊗[k] V) x = (letI := c; addWeightSpace k X V x).baseChange K := by
  classical
  let := c
  let := addMonoidAlgebraBaseChange K c
  -- the scalar extensions of the weight submodules lie in the weight submodules, exhaust
  -- `K ⊗[k] V`, and the weight submodules are independent, so they agree
  refine ((isInternal_addWeightSpace K X (K ⊗[k] V)).submodule_iSupIndep.baseChange_eq_of_le
    (iSup_addWeightSpace_eq_top k X V) (fun x ↦ ?_) x).symm
  rw [Submodule.baseChange_le_iff_le_comap]
  intro v hv
  simpa only [Submodule.mem_comap, Submodule.restrictScalars_mem, TensorProduct.mk_apply,
    mem_addWeightSpace] using coact_addMonoidAlgebraBaseChange_tmul c (1 : K) hv

/-- *Descent of gradings.* A $`K[X]`-comodule structure on $`K \otimes_{k} V` is the scalar
extension of a $`k[X]`-comodule structure on {lean}`V` exactly when its weight decomposition is the
scalar extension of an internal direct sum decomposition of {lean}`V`. For $`X = \mathbb{Z}`: a
representation of $`\mathbb{G}_m` over {lean}`K` on $`K \otimes_{k} V` comes from one over {lean}`k`
exactly when its weight decomposition is the scalar extension of a {lean}`k`-grading. -/
theorem exists_eq_addMonoidAlgebraBaseChange_iff [DecidableEq X]
    (c : Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V)) :
    (∃ c₀ : Comodule k (AddMonoidAlgebra k X) V, c = addMonoidAlgebraBaseChange K c₀) ↔
      ∃ U : X → Submodule k V, DirectSum.IsInternal U ∧
        ∀ x, (U x).baseChange K = letI := c; addWeightSpace K X (K ⊗[k] V) x := by
  refine ⟨fun ⟨c₀, hc⟩ ↦ ⟨fun x ↦ letI := c₀; addWeightSpace k X V x,
    letI := c₀; isInternal_addWeightSpace k X V, fun x ↦ ?_⟩, fun ⟨U, hU, hUW⟩ ↦ ?_⟩
  · subst hc
    exact (addWeightSpace_addMonoidAlgebraBaseChange c₀ x).symm
  · refine ⟨hU.addMonoidAlgebraComodule, ?_⟩
    apply (addMonoidAlgebraEquiv K X (K ⊗[k] V)).injective
    refine Subtype.ext (funext fun x ↦ ?_)
    rw [coe_addMonoidAlgebraEquiv_apply, coe_addMonoidAlgebraEquiv_apply,
      addWeightSpace_addMonoidAlgebraBaseChange, hU.addWeightSpace_addMonoidAlgebraComodule,
      hUW]

variable [Module.FaithfullyFlat k K]

/-- *A grading is determined by its scalar extension* along a faithfully flat extension, for
instance a field extension. -/
theorem addMonoidAlgebraBaseChange_injective :
    Function.Injective
      (addMonoidAlgebraBaseChange K : Comodule k (AddMonoidAlgebra k X) V → _) := by
  classical
  intro c₁ c₂ h
  apply (addMonoidAlgebraEquiv k X V).injective
  refine Subtype.ext (funext fun x ↦ Submodule.baseChange_injective (A := K) ?_)
  rw [coe_addMonoidAlgebraEquiv_apply, coe_addMonoidAlgebraEquiv_apply,
    ← addWeightSpace_addMonoidAlgebraBaseChange, ← addWeightSpace_addMonoidAlgebraBaseChange, h]

/-- *Descent of gradings, one weight at a time.* Along a faithfully flat extension, for instance a
field extension, a $`K[X]`-comodule structure on $`K \otimes_{k} V` is the scalar extension of a
$`k[X]`-comodule structure on {lean}`V` exactly when each of its weight submodules is the scalar
extension of a submodule of {lean}`V`. -/
theorem exists_eq_addMonoidAlgebraBaseChange_iff_forall
    (c : Comodule K (AddMonoidAlgebra K X) (K ⊗[k] V)) :
    (∃ c₀ : Comodule k (AddMonoidAlgebra k X) V, c = addMonoidAlgebraBaseChange K c₀) ↔
      ∀ x, ∃ U : Submodule k V, U.baseChange K = letI := c; addWeightSpace K X (K ⊗[k] V) x := by
  classical
  rw [exists_eq_addMonoidAlgebraBaseChange_iff]
  refine ⟨fun ⟨U, _, hU⟩ x ↦ ⟨U x, hU x⟩, fun h ↦ ?_⟩
  choose U hU using h
  refine ⟨U, DirectSum.IsInternal.of_baseChange (S := K) ?_, hU⟩
  let := c
  simpa only [hU] using isInternal_addWeightSpace K X (K ⊗[k] V)

end Ring

end TauCeti.Comodule
