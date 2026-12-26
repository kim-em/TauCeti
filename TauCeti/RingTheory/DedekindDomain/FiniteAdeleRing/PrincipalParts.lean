/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal parts of finite adeles

Let $`R` be a Dedekind domain with fraction field $`K`. At a height one prime $`v` of $`R`, the
_principal part_ of an element $`x` of the completion $`K_v` is its class in $`K_v / \mathcal{O}_v`,
where $`\mathcal{O}_v` is the ring of local integers. A finite adele $`a = (a_v)_v` is integral at
all but finitely many places, so all but finitely many of its principal parts vanish, and reading
them off gives an $`R`-linear map

$`\operatorname{principalParts} : \mathbb{A}^f \to \bigoplus_v K_v / \mathcal{O}_v`

to the direct sum of the local quotients. Its kernel is the subalgebra $`\prod_v \mathcal{O}_v` of
integral finite adeles, and it is surjective, since a finite family of principal parts is realized
by a sum of finite adeles supported at single places. This is the restricted-product condition read
modulo the integral finite adeles:

$`\mathbb{A}^f / \prod_v \mathcal{O}_v \simeq \bigoplus_v K_v / \mathcal{O}_v`.

Composed with the isomorphism $`K / R \simeq \mathbb{A}^f / \prod_v \mathcal{O}_v` given by strong
approximation ({name}`IsDedekindDomain.FiniteAdeleRing.quotientEquivQuotientIntegralAdeles`), it
gives the decomposition of $`K / R` into its local components

$`K / R \simeq \bigoplus_v K_v / \mathcal{O}_v`,

which sends the class of $`x \in K` to the family of its principal parts at the finite places. For
$`R = \mathbb{Z}` this is the decomposition
$`\mathbb{Q} / \mathbb{Z} \simeq \bigoplus_p \mathbb{Q}_p / \mathbb{Z}_p`, and for $`R = k[t]` it is
the partial fraction decomposition of a rational function modulo polynomials.

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.principalParts`: the $`R`-linear map
  $`\mathbb{A}^f \to \bigoplus_v K_v / \mathcal{O}_v` taking a finite adele to its principal parts.
* {forward}`IsDedekindDomain.FiniteAdeleRing.quotientIntegralAdelesEquivDirectSum`: the isomorphism
  $`\mathbb{A}^f / \prod_v \mathcal{O}_v \simeq \bigoplus_v K_v / \mathcal{O}_v`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.quotientEquivDirectSum`: the isomorphism
  $`K / R \simeq \bigoplus_v K_v / \mathcal{O}_v`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.ker_principalParts`: the kernel of
  {forward (full := IsDedekindDomain.FiniteAdeleRing.principalParts)}`principalParts` is the
  subalgebra of integral finite adeles.
* {forward}`IsDedekindDomain.FiniteAdeleRing.principalParts_single`: a finite adele supported at
  $`v` has a single principal part, at $`v`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.principalParts_surjective`: every finitely supported
  family of principal parts comes from a finite adele.

## References

* J. W. S. Cassels and A. Fröhlich, eds., _Algebraic Number Theory_, Chapter II, §14.
* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter II, §5.
-/

public section

namespace IsDedekindDomain

open HeightOneSpectrum
open scoped DirectSum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace FiniteAdeleRing

variable (R) in
/-- The *principal parts* of a finite adele $`a`: the family of classes of its components $`a(v)` in
$`K_v / \mathcal{O}_v`. All but finitely many of them vanish, because $`a` is integral at all but
finitely many places, so this is an {lean}`R`-linear map to the direct sum of the local quotients.
-/
noncomputable def principalParts :
    FiniteAdeleRing R K →ₗ[R]
      ⨁ v : HeightOneSpectrum R, v.adicCompletion K ⧸ v.adicCompletionIntegersSubmodule K where
  toFun a :=
    { toFun v := Submodule.Quotient.mk (a v)
      -- the principal part vanishes outside the finitely many non-integral places of `a`
      support' := Trunc.mk ⟨(finite_valued_one_lt a).toFinset.val, fun v ↦ by
        rw [or_iff_not_imp_left, Finset.mem_val, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          not_lt]
        exact fun hv ↦
          (Submodule.Quotient.mk_eq_zero _).mpr ((mem_adicCompletionIntegersSubmodule K).mpr hv)⟩ }
  map_add' a b := DirectSum.ext fun v ↦ by
    rw [DirectSum.add_apply]
    exact Submodule.Quotient.mk_add _
  map_smul' r a := DirectSum.ext fun v ↦ by
    rw [DirectSum.smul_apply, RingHom.id_apply]
    refine (congrArg Submodule.Quotient.mk ?_).trans (Submodule.Quotient.mk_smul _ r (a v))
    -- `R` acts on the finite adeles through `K`, hence place by place
    rw [Algebra.smul_def, Algebra.smul_def, mul_apply, IsScalarTower.algebraMap_apply R K,
      algebraMap_apply]
    rfl

/-- The principal part of a finite adele at {lean}`v` is the class of its {lean}`v`-component. -/
@[simp]
theorem principalParts_apply (a : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    principalParts R K a v = Submodule.Quotient.mk (a v) :=
  (rfl)

/-- A finite adele has no principal parts exactly when it is integral at every finite place. -/
@[simp]
theorem principalParts_eq_zero_iff {a : FiniteAdeleRing R K} :
    principalParts R K a = 0 ↔ a ∈ integralAdeles R K := by
  simp [DirectSum.ext_iff]

variable (R) in
/-- The kernel of {name}`principalParts` is the subalgebra of integral finite adeles. -/
theorem ker_principalParts :
    LinearMap.ker (principalParts R K) = Subalgebra.toSubmodule (integralAdeles R K) := by
  ext a
  simp

/-- The finite adele supported at {lean}`v` with {lean}`v`-component {lean}`x` has a single
principal part: the class of {lean}`x` at {lean}`v`. -/
@[simp]
theorem principalParts_single [DecidableEq (HeightOneSpectrum R)] (v : HeightOneSpectrum R)
    (x : v.adicCompletion K) :
    principalParts R K (single K v x) = DirectSum.of _ v (Submodule.Quotient.mk x) := by
  ext w
  rcases eq_or_ne w v with rfl | hw
  · simp
  · simp [single_apply_of_ne hw, DirectSum.of_eq_of_ne _ _ _ hw]

variable (R) in
/-- Every finitely supported family of principal parts is the family of principal parts of a
finite adele, namely of a sum of finite adeles supported at single places. -/
theorem principalParts_surjective : Function.Surjective (principalParts R K) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro d -
  induction d using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of v x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨single K v x, principalParts_single K v x⟩
  | add d e hd he => exact add_mem hd he

variable (R) in
/-- *The finite adeles modulo the integral finite adeles are the direct sum of the local
quotients*: {name}`principalParts` induces an isomorphism of {lean}`R`-modules
$`\mathbb{A}^f / \prod_v \mathcal{O}_v \simeq \bigoplus_v K_v / \mathcal{O}_v`. -/
noncomputable def quotientIntegralAdelesEquivDirectSum :
    (FiniteAdeleRing R K ⧸ Subalgebra.toSubmodule (integralAdeles R K)) ≃ₗ[R]
      ⨁ v : HeightOneSpectrum R, v.adicCompletion K ⧸ v.adicCompletionIntegersSubmodule K :=
  (Submodule.quotEquivOfEq _ _ (ker_principalParts R K).symm).trans
    -- `quotKerEquivOfSurjective` asks for an additive group structure on the target, whereas the
    -- type of `principalParts` carries the additive monoid structure of the direct sum. Naming
    -- the target and elaborating without the expected type (`(e :)`) lets the two be unified
    -- once both are known; propagating the expected type first unfolds the quotients instead.
    (LinearMap.quotKerEquivOfSurjective
      (M₂ := ⨁ v : HeightOneSpectrum R, v.adicCompletion K ⧸ v.adicCompletionIntegersSubmodule K)
      (principalParts R K) (principalParts_surjective R K) :)

/-- The isomorphism $`\mathbb{A}^f / \prod_v \mathcal{O}_v \simeq \bigoplus_v K_v / \mathcal{O}_v`
sends the class of a finite adele to its principal parts. -/
@[simp]
theorem quotientIntegralAdelesEquivDirectSum_mk (a : FiniteAdeleRing R K) :
    quotientIntegralAdelesEquivDirectSum R K (Submodule.Quotient.mk a) = principalParts R K a := by
  simp only [quotientIntegralAdelesEquivDirectSum, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ a

variable (R) in
/-- *The decomposition of $`K / R` into local components.* The class of $`x \in K` modulo {lean}`R`
is determined by its principal parts at the finite places, and every finitely supported family of
local principal parts occurs: $`K / R \simeq \bigoplus_v K_v / \mathcal{O}_v` as {lean}`R`-modules.
-/
noncomputable def quotientEquivDirectSum :
    (K ⧸ (1 : Submodule R K)) ≃ₗ[R]
      ⨁ v : HeightOneSpectrum R, v.adicCompletion K ⧸ v.adicCompletionIntegersSubmodule K :=
  (quotientEquivQuotientIntegralAdeles R K).trans (quotientIntegralAdelesEquivDirectSum R K)

/-- The isomorphism $`K / R \simeq \bigoplus_v K_v / \mathcal{O}_v` sends the class of {lean}`x` to
the principal parts of its diagonal image, so its component at $`v` is the class of {lean}`x` in
$`K_v / \mathcal{O}_v`. -/
@[simp]
theorem quotientEquivDirectSum_mk (x : K) :
    quotientEquivDirectSum R K (Submodule.Quotient.mk x) =
      principalParts R K (algebraMap K (FiniteAdeleRing R K) x) := by
  simp [quotientEquivDirectSum]

end FiniteAdeleRing

end IsDedekindDomain
