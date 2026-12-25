/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Ray-class reciprocity

Let $`L/K` be a finite abelian extension of number fields and $`\mathfrak{m}` a modulus of $`K`
admissible for $`L/K`. The ray class group $`\operatorname{Cl}_{\mathfrak{m}}` is the quotient of
the idele class group $`C_K` by the ray subgroup of $`\mathfrak{m}`
({name (full := TauCeti.GlobalNumberFields.rayClassQuotient)}`GlobalNumberFields.rayClassQuotient`,
with kernel
{name (full := TauCeti.GlobalNumberFields.ker_rayClassQuotient)}`GlobalNumberFields.ker_rayClassQuotient`),
and admissibility says that the ray subgroup lies in the norm group $`N_{L/K}(C_L)`, the kernel of
the global Artin map. So the global Artin map factors through $`\operatorname{Cl}_{\mathfrak{m}}`:
this is the *ray-class Artin map*

the group homomorphism $`\operatorname{rayClassArtinMap}(\mathfrak{m}, h)` from
$`\mathrm{Cl}_{\mathfrak{m}}` to $`\operatorname{Gal}(L/K)`,

read in $`\operatorname{Gal}(L/K)` itself, which is its own abelianization: composed with the ray
class map it is the global Artin map $`\operatorname{ideleClassArtinMap}(K, L)`
({forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap_comp_rayClassQuotient)}`rayClassArtinMap_comp_rayClassQuotient`),
or, in $`\operatorname{Gal}(L/K)^{\mathrm{ab}}`,
{forward_lean (ns := TauCeti.ClassFieldTheory)}`globalArtinMap`
({forward (full := TauCeti.ClassFieldTheory.of_rayClassArtinMap_rayClassQuotient)}`of_rayClassArtinMap_rayClassQuotient`).
The admissibility proof $`h` is an argument of the definition: for an inadmissible modulus the
global Artin map need not factor, as for $`\mathbb{Q}(i)/\mathbb{Q}` and the trivial modulus
({name (full := TauCeti.ClassFieldTheory.not_isAdmissibleModulus_one_Qi)}`not_isAdmissibleModulus_one_Qi`).

The map is surjective
({forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap_surjective)}`rayClassArtinMap_surjective`),
because the global Artin map is, and its kernel is the image of the norm group in
$`\operatorname{Cl}_{\mathfrak{m}}`
({forward (full := TauCeti.ClassFieldTheory.ker_rayClassArtinMap)}`ker_rayClassArtinMap`).

On ideals it is the ideal-theoretic Artin map. The prime idele class at a finite place $`v` outside
the support of $`\mathfrak{m}` is congruent to one modulo $`\mathfrak{m}`, and its ray class is the
ray class of the prime $`v`
({forward (full := TauCeti.ClassFieldTheory.rayClassQuotient_primeIdeleClass)}`rayClassQuotient_primeIdeleClass`,
an instance of
{name (full := TauCeti.GlobalNumberFields.rayClassQuotient_ofAdicCompletion_of_isUniformizer)}`GlobalNumberFields.rayClassQuotient_ofAdicCompletion_of_isUniformizer`).
An admissible modulus contains every ramified prime in its support
({name (full := TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramifiedAway)}`IsAdmissibleModulus.isUnramifiedAway`),
and the global Artin symbol of the prime idele class at an unramified place is the Frobenius there
({name (full := TauCeti.ClassFieldTheory.globalArtinMap_ideal)}`globalArtinMap_ideal`). Since the
ideal-theoretic Artin map is determined by its values on primes, the ray-class Artin map, composed
with the ray class of an ideal prime to $`\mathfrak{m}`, is
{name (full := TauCeti.NumberFieldArithmetic.artinHomAway)}`NumberFieldArithmetic.artinHomAway` for
the excluded set $`\operatorname{support}(\mathfrak{m})`
({forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap_comp_rayClassMk)}`rayClassArtinMap_comp_rayClassMk`).
This is the *splitting law*: the ray-class Artin symbol of a prime ideal $`\mathfrak{p}` prime to
$`\mathfrak{m}` is an arithmetic Frobenius at every prime of $`L` above $`\mathfrak{p}`
({forward (full := TauCeti.ClassFieldTheory.isArithFrobAt_rayClassArtinMap_idealClass)}`isArithFrobAt_rayClassArtinMap_idealClass`),
and its conjugacy class is the Artin symbol of $`\mathfrak{p}`
({forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass)}`rayClassArtinMap_idealClass`).
Since $`\mathfrak{p}` is unramified in $`L`
({name (full := TauCeti.ClassFieldTheory.IsAdmissibleModulus.isUnramifiedAt_of_integralIdealsPrimeTo)}`IsAdmissibleModulus.isUnramifiedAt_of_integralIdealsPrimeTo`),
the order of this Frobenius is the residue degree $`f` of $`\mathfrak{p}` in $`L`
({forward (full := TauCeti.ClassFieldTheory.orderOf_rayClassArtinMap_idealClass)}`orderOf_rayClassArtinMap_idealClass`),
so $`\mathfrak{p}` has $`[L : K] / f` primes above it
({forward (full := TauCeti.ClassFieldTheory.ncard_primesOver_mul_orderOf_rayClassArtinMap_idealClass)}`ncard_primesOver_mul_orderOf_rayClassArtinMap_idealClass`).
In particular $`\mathfrak{p}` splits completely in $`L` exactly when its ray-class Artin symbol is
trivial
({forward (full := TauCeti.ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one)}`ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap`: the ray-class Artin map
  from $`\mathrm{Cl}_{\mathfrak{m}}` to $`\operatorname{Gal}(L/K)` of an admissible modulus.

## Main results

* {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_comp_rayClassQuotient`,
  {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_rayClassQuotient`,
  {forward}`TauCeti.ClassFieldTheory.of_rayClassArtinMap_rayClassQuotient`: the ray-class Artin map
  is the factorization of the global Artin map through the ray class group.
* {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_surjective`: the ray-class Artin map is
  surjective.
* {forward}`TauCeti.ClassFieldTheory.ker_rayClassArtinMap`: its kernel is the image of the norm
  group.
* {forward}`TauCeti.ClassFieldTheory.rayClassQuotient_primeIdeleClass`: the ray class of the prime
  idele class at a place outside the support of $`\mathfrak{m}` is the ray class of the prime.
* {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_comp_rayClassMk`,
  {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_rayClassMk`: on the ideals prime to
  $`\mathfrak{m}` the ray-class Artin map is the ideal-theoretic Artin map.
* {forward}`TauCeti.ClassFieldTheory.isArithFrobAt_rayClassArtinMap_idealClass`,
  {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass`: the splitting law.
* {forward}`TauCeti.ClassFieldTheory.orderOf_rayClassArtinMap_idealClass`,
  {forward}`TauCeti.ClassFieldTheory.ncard_primesOver_mul_orderOf_rayClassArtinMap_idealClass`: the
  decomposition law of a prime ideal prime to $`\mathfrak{m}`.
* {forward}`TauCeti.ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one`:
  a prime ideal prime to $`\mathfrak{m}` splits completely exactly when its ray-class Artin symbol
  is trivial.
* {forward}`TauCeti.ClassFieldTheory.algHom_restrictNormalHom_rayClassArtinMap`,
  {forward}`TauCeti.ClassFieldTheory.restrictNormalHom_rayClassArtinMap`: tower compatibility of
  {forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap)}`rayClassArtinMap` with
  {name (full := TauCeti.GlobalNumberFields.classMap)}`classMap`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §7 (the Artin reciprocity law for ray class
  groups, Theorem 7.1).
* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §3 and Chapter VII, §5.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

/-! ### The ray class of a prime idele class -/

section PrimeIdeleClass

variable {K : Type} [Field K] [NumberField K]

/-- *The ray class of a prime idele class is the ray class of the prime.* For a finite place
{lean}`v` of {lean}`K` outside the support of a modulus {lean}`𝔪`, the prime idele class at
{lean}`v` has the ray class of the prime {lean}`v`, as does the class of any uniformizer at
{lean}`v` ({name}`GlobalNumberFields.rayClassQuotient_ofAdicCompletion_of_isUniformizer`). -/
theorem rayClassQuotient_primeIdeleClass {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (I : idealsPrimeTo 𝔪)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    rayClassQuotient 𝔪 (primeIdeleClass K v) = rayClassMk 𝔪 I := by
  obtain ⟨π, hπ, h⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  rw [h]
  exact rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ I hI

end PrimeIdeleClass

/-! ### The ray-class Artin map -/

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

/-- *The ray-class Artin map* from $`\mathrm{Cl}_{\mathfrak{m}}` to $`\operatorname{Gal}(L/K)` of a
finite abelian extension $`L/K` of number fields and a modulus {lean}`𝔪` admissible for $`L/K`: the
factorization of the global Artin map through the ray class group of {lean}`𝔪`, which exists because
admissibility puts the ray subgroup inside the norm group, the kernel of the global Artin map. It is
characterized by {forward}`rayClassArtinMap_rayClassQuotient`, and on ideals it is the
ideal-theoretic Artin map ({forward}`rayClassArtinMap_comp_rayClassMk`). -/
def rayClassArtinMap (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪) :
    RayClassGroup 𝔪 →* Gal(L/K) :=
  (rayClassQuotient 𝔪).liftOfSurjective (rayClassQuotient_surjective 𝔪)
    ⟨ideleClassArtinMap K L, by
      rw [ker_rayClassQuotient, ker_ideleClassArtinMap]
      exact isAdmissibleModulus_iff.1 h⟩

variable {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)

/-- *The ray-class Artin map factors the global Artin map*: composed with the ray class map
$`C_K \to \operatorname{Cl}_{\mathfrak{m}}`, it is the global Artin map
{lean}`ideleClassArtinMap K L` of $`L/K`. -/
theorem rayClassArtinMap_comp_rayClassQuotient :
    (rayClassArtinMap 𝔪 h).comp (rayClassQuotient 𝔪) = ideleClassArtinMap K L :=
  MonoidHom.liftOfRightInverse_comp _ _ _ _

/-- *The ray-class Artin map factors the global Artin map*, pointwise: the ray-class Artin
symbol of the ray class of $`c \in C_K` is the global Artin symbol of {lean}`c`. -/
@[simp]
theorem rayClassArtinMap_rayClassQuotient (c : IdeleClassGroup (𝓞 K) K) :
    rayClassArtinMap 𝔪 h (rayClassQuotient 𝔪 c) = ideleClassArtinMap K L c :=
  DFunLike.congr_fun (rayClassArtinMap_comp_rayClassQuotient h) c

/-- *The ray-class Artin map factors the global Artin map*: the class in
$`\operatorname{Gal}(L/K)^{\mathrm{ab}}` of the ray-class Artin symbol of the ray class of
$`c \in C_K` is the global Artin symbol of {lean}`c`, for every embedding {lean}`ι` of {lean}`L`
into the separable closure. -/
theorem of_rayClassArtinMap_rayClassQuotient (ι : L →ₐ[K] SeparableClosure K)
    (c : IdeleClassGroup (𝓞 K) K) :
    Group.Abelianization.of (rayClassArtinMap 𝔪 h (rayClassQuotient 𝔪 c)) =
      (globalArtinMap K L ι (.ofMul c)).toMul := by
  rw [rayClassArtinMap_rayClassQuotient, of_ideleClassArtinMap K L ι]

/-- *Ray-class reciprocity is surjective*: every automorphism of $`L/K` is the ray-class Artin
symbol of a ray class of {lean}`𝔪`. -/
theorem rayClassArtinMap_surjective : Function.Surjective (rayClassArtinMap 𝔪 h) := by
  intro σ
  obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective K L σ
  exact ⟨rayClassQuotient 𝔪 c, rayClassArtinMap_rayClassQuotient h c⟩

/-- *The kernel of ray-class reciprocity* is the image in the ray class group of {lean}`𝔪` of the
idele-class norm group $`N_{L/K}(C_L)`. -/
theorem ker_rayClassArtinMap :
    (rayClassArtinMap 𝔪 h).ker =
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.map
        (rayClassQuotient 𝔪) := by
  rw [← ker_ideleClassArtinMap, ← rayClassArtinMap_comp_rayClassQuotient h, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective (rayClassQuotient_surjective 𝔪)]

/-! ### The splitting law -/

/-- *On ideals, ray-class reciprocity is the ideal-theoretic Artin map*: the ray-class Artin symbol
of the ray class of an invertible fractional ideal prime to {lean}`𝔪` is the value of
{name}`NumberFieldArithmetic.artinHomAway` at that ideal, for the excluded set {lean}`𝔪.support`,
outside which $`L/K` is unramified ({name}`IsAdmissibleModulus.isUnramifiedAway`). -/
theorem rayClassArtinMap_comp_rayClassMk :
    (rayClassArtinMap 𝔪 h).comp (rayClassMk 𝔪) =
      NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois 𝔪.support
        h.isUnramifiedAway := by
  refine eq_artinHomAway_of_globalArtinMap L IsSepClosed.lift 𝔪.support h.isUnramifiedAway _
    fun I v _ hI ↦ ?_
  rw [MonoidHom.comp_apply, ← rayClassQuotient_primeIdeleClass I hI,
    of_rayClassArtinMap_rayClassQuotient h IsSepClosed.lift, ofMul_toMul]

/-- *On ideals, ray-class reciprocity is the ideal-theoretic Artin map*, pointwise. -/
@[simp]
theorem rayClassArtinMap_rayClassMk (I : idealsPrimeTo 𝔪) :
    rayClassArtinMap 𝔪 h (rayClassMk 𝔪 I) =
      NumberFieldArithmetic.artinHomAway algEquiv_commute_of_isAbelianGalois 𝔪.support
        h.isUnramifiedAway I := by
  rw [← MonoidHom.comp_apply, rayClassArtinMap_comp_rayClassMk]

/-- *The splitting law*: the ray-class Artin symbol of the ray class of a prime ideal
$`\mathfrak{p}` of {lean}`K` prime to {lean}`𝔪` is an arithmetic Frobenius at every prime of
{lean}`L` above $`\mathfrak{p}`. -/
theorem isArithFrobAt_rayClassArtinMap_idealClass (I : integralIdealsPrimeTo 𝔪)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    IsArithFrobAt (𝓞 K) (rayClassArtinMap 𝔪 h (idealClass 𝔪 I)) Q := by
  have hI : (I : Ideal (𝓞 K)) ≠ ⊥ := (Modulus.isCoprimeTo_iff.mp
    (Modulus.mem_integralIdealsPrimeTo.mp I.property)).1
  have : (I : Ideal (𝓞 K)).IsPrime := Ideal.isPrime_of_liesOver Q _
  let v : HeightOneSpectrum (𝓞 K) := ⟨I, inferInstance, hI⟩
  have hv : v ∉ 𝔪.support := fun hv ↦
    (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.property)).2 v hv dvd_rfl
  have : Q.LiesOver v.asIdeal := ‹Q.LiesOver (I : Ideal (𝓞 K))›
  rw [idealClass_apply, rayClassArtinMap_rayClassMk,
    NumberFieldArithmetic.artinHomAway_apply_eq_artinElementAway _ _ _ _ v
      (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support I)]
  exact NumberFieldArithmetic.isArithFrobAt_artinElementAway _ _ _ hv Q

/-- *The splitting law, through the Artin symbol*: the conjugacy class of the ray-class Artin symbol
of the ray class of a prime ideal $`\mathfrak{p}` of {lean}`K` prime to {lean}`𝔪` is the Artin
symbol of $`\mathfrak{p}`. -/
theorem rayClassArtinMap_idealClass (I : integralIdealsPrimeTo 𝔪) [(I : Ideal (𝓞 K)).IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    ConjClasses.mk (rayClassArtinMap 𝔪 h (idealClass 𝔪 I)) =
      artinSymbol (L := L) (I : Ideal (𝓞 K)) hur := by
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty ((I : Ideal (𝓞 K)).primesOver (𝓞 L)))
  exact (artinSymbol_eq_mk_of_isArithFrobAt _ hur Q _
    (isArithFrobAt_rayClassArtinMap_idealClass h I Q)).symm

/-! ### The decomposition law -/

/-- *The order of the ray-class Artin symbol is the residue degree*: for a prime ideal
$`\mathfrak{p}` of {lean}`K` prime to {lean}`𝔪` and a prime {lean}`Q` of {lean}`L` above it, the
ray-class Artin symbol of the ray class of $`\mathfrak{p}` has order the inertia degree
$`f(Q / \mathfrak{p})`. -/
theorem orderOf_rayClassArtinMap_idealClass (I : integralIdealsPrimeTo 𝔪)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    orderOf (rayClassArtinMap 𝔪 h (idealClass 𝔪 I)) = Q.inertiaDeg (𝓞 K) := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := h.isUnramifiedAt_of_integralIdealsPrimeTo I Q
  exact Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q
    (isArithFrobAt_rayClassArtinMap_idealClass h I Q)

/-- *The decomposition law for an admissible modulus*: a prime ideal $`\mathfrak{p}` of {lean}`K`
prime to {lean}`𝔪` has $`[L : K] / f` primes above it in {lean}`L`, where $`f` is the order of the
ray-class Artin symbol of its ray class. -/
theorem ncard_primesOver_mul_orderOf_rayClassArtinMap_idealClass (I : integralIdealsPrimeTo 𝔪)
    [(I : Ideal (𝓞 K)).IsMaximal] :
    ((I : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard * orderOf (rayClassArtinMap 𝔪 h (idealClass 𝔪 I)) =
      Module.finrank K L := by
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty ((I : Ideal (𝓞 K)).primesOver (𝓞 L)))
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := h.isUnramifiedAt_of_integralIdealsPrimeTo I Q
  rw [orderOf_rayClassArtinMap_idealClass h I Q, ← IsGaloisGroup.card_eq_finrank Gal(L/K) K L,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (I : Ideal (𝓞 K)) (𝓞 L)
      Gal(L/K), Ideal.ramificationIdxIn_eq_ramificationIdx (I : Ideal (𝓞 K)) Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg (I : Ideal (𝓞 K)) Q Gal(L/K),
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul]

/-- *The splitting criterion for an admissible modulus*: a prime ideal $`\mathfrak{p}` of {lean}`K`
prime to {lean}`𝔪` splits completely in {lean}`L`, that is, has $`[L : K]` primes above it, exactly
when the ray-class Artin symbol of its ray class is trivial. -/
theorem ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
    (I : integralIdealsPrimeTo 𝔪) [(I : Ideal (𝓞 K)).IsMaximal] :
    ((I : Ideal (𝓞 K)).primesOver (𝓞 L)).ncard = Module.finrank K L ↔
      rayClassArtinMap 𝔪 h (idealClass 𝔪 I) = 1 := by
  have hur := h.isUnramifiedAt_of_integralIdealsPrimeTo I
  rw [← artinSymbol_eq_one_iff_ncard_primesOver_eq_finrank _ hur,
    ← rayClassArtinMap_idealClass h I hur, ConjClasses.one_eq_mk_one,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]

/-! ### Compatibility in towers -/

/-- *Tower compatibility of ray-class Artin maps*: for $`h : \mathfrak{m} \mid \mathfrak{n}` and
admissible extensions {lean}`f : M →ₐ[K] L`, restriction along {lean}`f` intertwines
{name}`rayClassArtinMap` with {lean}`classMap h`. -/
theorem algHom_restrictNormalHom_rayClassArtinMap
    {M : Type} [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (hM : IsAdmissibleModulus K M 𝔪)
    (hL : IsAdmissibleModulus K L 𝔫) (f : M →ₐ[K] L) (x : RayClassGroup 𝔫) :
    f.restrictNormalHom (rayClassArtinMap 𝔫 hL x) = rayClassArtinMap 𝔪 hM (classMap h x) := by
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔫 x
  rw [rayClassArtinMap_rayClassQuotient, classMap_rayClassQuotient,
    rayClassArtinMap_rayClassQuotient, restrictNormalHom_ideleClassArtinMap]

/-- Scalar-tower form of {name}`algHom_restrictNormalHom_rayClassArtinMap`. -/
theorem restrictNormalHom_rayClassArtinMap
    (M : Type) [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    [Algebra M L] [IsScalarTower K M L] {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (hM : IsAdmissibleModulus K M 𝔪) (hL : IsAdmissibleModulus K L 𝔫) (x : RayClassGroup 𝔫) :
    AlgEquiv.restrictNormalHom M (rayClassArtinMap 𝔫 hL x) =
      rayClassArtinMap 𝔪 hM (classMap h x) := by
  rw [← AlgHom.restrictNormalHom_toAlgHom (F := K),
    algHom_restrictNormalHom_rayClassArtinMap h hM hL]

end TauCeti.ClassFieldTheory
