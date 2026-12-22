/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import TauCeti.LinearAlgebra.Basis.OfSMulTower
import scripts.DocRoles

set_option doc.verso true

/-!
# The enveloping algebra is free over that of a Lie subalgebra

Let $`B` be a Lie subalgebra of a Lie algebra $`L` over a commutative ring $`R`. If $`B` has a
complement in $`L` and both are free $`R`-modules, then $`U(L)` is a free right $`U(B)`-module. Over
a field, this holds for every Lie subalgebra. So extension of scalars along $`U(B) \to U(L)`, which
sends a $`U(B)`-module $`E` to the induced module $`U(L) \otimes_{U(B)} E`, is exact.

The right action of $`U(B)` on $`U(L)` is the one defining this extension of scalars, so the results
are stated for the type synonym {name}`TauCeti.BalancedExtension.Scalars` of $`U(L)` carrying it. In
the proof, the ordered monomials in a basis of the complement are a basis of $`U(L)` over $`U(B)`.

## Main results

* {forward}`LieSubalgebra.free_scalars_of_isCompl`: $`U(L)` is a free right $`U(B)`-module if $`B`
  and some complement of $`B` in $`L` are free $`R`-modules.
* {forward}`LieSubalgebra.free_scalars`: over a field, $`U(L)` is a free right $`U(B)`-module.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §17.3,
  Corollary D (for left modules over a field).
-/

public section

namespace LieSubalgebra

open Module TauCeti TauCeti.UniversalEnvelopingAlgebra

universe u v

/-- Let {lean}`B` be a Lie subalgebra of {lean}`L` with a complement {lean}`A`. If {lean}`A` and
{lean}`B` are free over the commutative ring {lean}`R`, then $`U(L)` is a free right $`U(B)`-module.
-/
theorem free_scalars_of_isCompl {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (B : LieSubalgebra R L) {A : Submodule R L}
    (hA : IsCompl A (B : Submodule R L)) [Module.Free R A] [Module.Free R B] :
    Module.Free (_root_.UniversalEnvelopingAlgebra R B)ᵐᵒᵖ
      (BalancedExtension.Scalars
        (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R B.incl))) := by
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R A) := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R B) := IsWellOrder.linearOrder WellOrderingRel
  let bA := Module.Free.chooseBasis R A
  let bB := Module.Free.chooseBasis R B
  let f := RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map R B.incl)
  -- `R` acts on `U(L)` through the right action of `U(B)`.
  let _ : Module R (BalancedExtension.Scalars f) :=
    .compHom _ (algebraMap R (_root_.UniversalEnvelopingAlgebra R B)ᵐᵒᵖ)
  have : IsScalarTower R (_root_.UniversalEnvelopingAlgebra R B)ᵐᵒᵖ (BalancedExtension.Scalars f) :=
    .of_compHom _ _ _
  let e : _root_.UniversalEnvelopingAlgebra R L ≃ₗ[R] BalancedExtension.Scalars f :=
    (BalancedExtension.Scalars.of f).toLinearEquiv fun r x ↦ by
      have hr : f (algebraMap R _ r) = algebraMap R _ r :=
        AlgHomClass.commutes (UniversalEnvelopingAlgebra.map R B.incl) r
      rw [← algebraMap_smul (_root_.UniversalEnvelopingAlgebra R B)ᵐᵒᵖ r
        (BalancedExtension.Scalars.of f x)]
      simp [hr, Algebra.smul_def, Algebra.commutes]
  exact .of_basis <| (bB.pbwBasis.map (MulOpposite.opLinearEquiv R)).ofSMulTower'
    ((relativePBWBasis B hA bA bB).map e)
    (fun α ↦ .of f (pbwMonomial R L (fun i ↦ (bA i : L)) (α.toMultiset.sort (· ≤ ·))))
    fun α β ↦ by simp [e, f, relativePBWBasis_apply]

/-- *The enveloping algebra is free over that of a Lie subalgebra.* Over a field, $`U(L)` is a
free right $`U(B)`-module for every Lie subalgebra {lean}`B` of {lean}`L`. -/
instance free_scalars {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
    (B : LieSubalgebra K L) :
    Module.Free (_root_.UniversalEnvelopingAlgebra K B)ᵐᵒᵖ
      (BalancedExtension.Scalars
        (RingHomClass.toRingHom (UniversalEnvelopingAlgebra.map K B.incl))) :=
  let ⟨_, hA⟩ := Submodule.exists_isCompl (B : Submodule K L)
  free_scalars_of_isCompl B hA.symm

end LieSubalgebra
