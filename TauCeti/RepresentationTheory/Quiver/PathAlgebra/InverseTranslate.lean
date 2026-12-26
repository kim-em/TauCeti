/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.InverseTranslate.Tensor
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
import TauCeti.RingTheory.MatlisDuality.Semilocal
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse Auslander–Reiten translate of a path algebra

Let $`Q` be a quiver with finitely many paths, that is a finite quiver without oriented cycles, and
$`k` a field, so that the path algebra $`kQ` is a finite-dimensional hereditary algebra
({name}`TauCeti.hasProjectiveDimensionLT_two_pathAlgebra`). With the duality
$`D = \operatorname{Hom}_k(-, k)`, the dual $`D(kQ)` of the regular module has a projective
resolution $`0 \to P_1 \to P_0 \to D(kQ) \to 0` by finitely generated projective modules, and the
inverse Auslander–Reiten translate of every finitely generated $`kQ`-module $`M` is

$`\tau^- M \simeq \operatorname{Ext}^1_{kQ}(D(kQ), M) \simeq \operatorname{Tr}(D(kQ)) \otimes_{kQ} M`,

where $`\operatorname{Tr}(D(kQ))` is the Auslander–Reiten transpose of the resolution
({forward}`TauCeti.PathAlgebra.exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct`).
Without a choice of resolution,
$`\tau^- M \simeq \operatorname{Ext}^1_{kQ}(D(kQ), kQ) \otimes_{kQ} M`, where $`kQ` acts on the
right of $`\operatorname{Ext}^1_{kQ}(D(kQ), kQ)` through right multiplication on the regular module
({forward}`TauCeti.PathAlgebra.nonempty_linearEquiv_arInverseTranslate_regularExtTensor`). These are
$`k`-linear equivalences constructed for each $`M` separately. They are a step towards the
hereditary description $`\tau^- \cong \operatorname{Ext}^1_{kQ}(D(kQ), kQ) \otimes_{kQ} -` of the
inverse translate as a functor, through which the preprojective algebra of $`Q` is the tensor
algebra of the bimodule $`\operatorname{Ext}^1_{kQ}(D(kQ), kQ)`.

## References

* J. Grant, _The Nakayama automorphism of a self-injective preprojective algebra_,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
* C. M. Ringel, _The preprojective algebra of a quiver_, in _Algebras and modules II_, CMS Conf.
  Proc. 24 (1998), 467--480.
-/

public section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian ModuleCat
open scoped ModuleCat.Algebra

universe u v w t

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite (Quiver.TotalPath Q)]

/-- *The inverse Auslander–Reiten translate of a path algebra is a tensor product.* For a quiver
{lean}`Q` with finitely many paths and a field {lean}`k`, the dual $`D(kQ)` of the regular module
has a finite projective resolution $`0 \to P_1 \to P_0 \to D(kQ) \to 0`, and for every finitely
generated $`kQ`-module $`M` the inverse translate $`\tau^- M` is {lean}`k`-linearly equivalent to
the tensor product with $`M` of the Auslander–Reiten transpose $`\operatorname{Tr}(D(kQ))` of this
resolution. -/
theorem exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct :
    ∃ P : FiniteProjectivePresentation (ModuleCat.matlisDualOpObj k k
        (ModuleCat.of (pathAlgebra k Q)ᵐᵒᵖ (ULift.{max u v w t} (pathAlgebra k Q)))),
      Function.Injective P.p ∧ ∀ (M : ModuleCat.{max u v w t} (pathAlgebra k Q))
        [Module.Finite (pathAlgebra k Q) M],
        Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≃ₗ[k]
          BalancedTensorProduct k (pathAlgebra k Q) (AuslanderReitenTranspose P.p) M) := by
  have (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  exact exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct_of_hereditary
    k k (length_quotient_linearMap_self_eq_one k)

open scoped ModuleCat.LeftRegularExt in
/-- *The inverse Auslander–Reiten translate of a path algebra is tensoring with
$`\operatorname{Ext}^1_{kQ}(D(kQ), kQ)`.* For a quiver {lean}`Q` with finitely many paths and a
field {lean}`k`, the inverse translate $`\tau^- M` of every finitely generated $`kQ`-module
{lean}`M` is {lean}`k`-linearly equivalent to
$`\operatorname{Ext}^1_{kQ}(D(kQ), kQ) \otimes_{kQ} M`, where $`kQ` acts on the right of
$`\operatorname{Ext}^1_{kQ}(D(kQ), kQ)` through right multiplication on the regular module. -/
theorem nonempty_linearEquiv_arInverseTranslate_regularExtTensor
    (M : ModuleCat.{max u v w t} (pathAlgebra k Q)) [Module.Finite (pathAlgebra k Q) M] :
    Nonempty (ModuleCat.arInverseTranslate.{u, max u v w, max u v w t} k k M ≃ₗ[k]
      BalancedTensorProduct k (pathAlgebra k Q)
        (Ext (ModuleCat.matlisDualOpObj k k
            (ModuleCat.of (pathAlgebra k Q)ᵐᵒᵖ (ULift.{max u v w t} (pathAlgebra k Q))))
          (ModuleCat.of (pathAlgebra k Q) (ULift.{max u v w t} (pathAlgebra k Q))) 1) M) := by
  have (N : ModuleCat.{max u v w t} (pathAlgebra k Q)) : HasProjectiveDimensionLE N 1 :=
    hasProjectiveDimensionLT_two_pathAlgebra N
  exact ModuleCat.nonempty_linearEquiv_arInverseTranslate_regularExtTensor_of_hereditary k k M
    (length_quotient_linearMap_self_eq_one k)

end TauCeti.PathAlgebra
