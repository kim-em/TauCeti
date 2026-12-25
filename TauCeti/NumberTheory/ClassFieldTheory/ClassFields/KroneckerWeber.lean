/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.Global.Cyclotomic.RayClass

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.PrimePowerLevel
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Kernel
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm group of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` and the Kronecker–Weber theorem

Let $`F = \mathbb{Q}(\zeta_n)` be the $`n`-th cyclotomic field. Its global Artin map is explicit: it
is the ray class map $`C_{\mathbb{Q}} \to \operatorname{Cl}_{(n)\cdot\infty}` followed by the
identification
{name (full := TauCeti.GlobalNumberFields.ratModulusEquivGal)}`GlobalNumberFields.ratModulusEquivGal`,
a multiplicative isomorphism
$`\operatorname{ratModulusEquivGal}(n, F) : \operatorname{Cl}_{(n)\cdot\infty} \simeq_{*} \operatorname{Gal}(F/\mathbb{Q})`
({forward (full := TauCeti.ClassFieldTheory.ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient)}`ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient`),
which sends the ray class of a prime $`p \nmid n` to the automorphism $`\zeta_n \mapsto \zeta_n^p`.
Consequently the idele-class norm group $`N_{F/\mathbb{Q}}(C_F)` is the ray subgroup of
$`(n)\cdot\infty`
({forward (full := TauCeti.ClassFieldTheory.range_ideleClassNormMap_eq_raySubgroup_ratModulus)}`range_ideleClassNormMap_eq_raySubgroup_ratModulus`),
the modulus $`(n)\cdot\infty` is admissible for $`F/\mathbb{Q}`
({forward (full := TauCeti.ClassFieldTheory.isAdmissibleModulus_ratModulus)}`isAdmissibleModulus_ratModulus`),
and the ray-class Artin map of $`F/\mathbb{Q}` at $`(n)\cdot\infty` is
$`\operatorname{ratModulusEquivGal}(n, F)`
({forward (full := TauCeti.ClassFieldTheory.rayClassArtinMap_ratModulus)}`rayClassArtinMap_ratModulus`).

The comparison is made through the conductor: the global Artin map of $`F/\mathbb{Q}` factors
through the ray class group of some admissible modulus $`(N)\cdot\infty` with $`n \mid N`, and on
the ray classes of primes $`p \nmid N` both maps are arithmetic Frobenius at $`p`, so they agree,
because the ideal-theoretic Artin map is determined by its values on primes.

The *Kronecker–Weber theorem*
({forward (full := TauCeti.ClassFieldTheory.kroneckerWeber)}`kroneckerWeber`) follows from the
uniqueness half of the global class-field correspondence. Norm groups detect embeddings of abelian
extensions
({name (full := TauCeti.ClassFieldTheory.range_ideleClassNormMap_le_iff_nonempty_algHom)}`range_ideleClassNormMap_le_iff_nonempty_algHom`),
so a finite abelian extension $`E/\mathbb{Q}` embeds in $`\mathbb{Q}(\zeta_n)` exactly when the ray
subgroup of $`(n)\cdot\infty` lies in the norm group of $`E`, that is, when the conductor of
$`E/\mathbb{Q}` divides $`(n)\cdot\infty`
({forward (full := TauCeti.ClassFieldTheory.nonempty_algHom_iff_abelianConductor_dvd_ratModulus)}`nonempty_algHom_iff_abelianConductor_dvd_ratModulus`).
The real place imposes no condition, so this happens exactly when the absolute norm of the finite
part of the conductor divides $`n`
({forward (full := TauCeti.ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd)}`nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd`),
and in particular $`E` embeds in the cyclotomic field of that level.

For characters of $`G_{\mathbb{Q}}` this says that a homomorphism $`\psi` with open kernel and
abelian values is trivial on the kernel of the cyclotomic character mod the norm $`n` of the finite
conductor of the field $`E` it cuts out
({forward (full := TauCeti.ClassFieldTheory.ker_localModularCyclotomicCharacter_le_fixingSubgroup)}`ker_localModularCyclotomicCharacter_le_fixingSubgroup`).
The places dividing $`n` are exactly those ramified in $`E`
({name (full := TauCeti.ClassFieldTheory.notMem_support_abelianConductor_iff)}`notMem_support_abelianConductor_iff`),
and a place is unramified in $`E` exactly when its inertia groups lie in the kernel of $`\psi`. So
if the kernel of $`\psi` contains the inertia groups at every place outside $`S`, the level $`n` can
be chosen with all prime factors in $`S`
({forward (full := TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le)}`exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le`).

For a prime $`l` and $`\psi` unramified outside $`l`, the level is a power of $`l`
({forward (full := TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le)}`exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le`).
For $`\psi : G_{\mathbb{Q}} \to (\mathbb{Z}/l)^x` the values of $`\psi` have order dividing
$`l - 1`, prime to $`l`, so the level can be lowered to $`l`
({name}`TauCeti.ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent`), and $`\psi`
factors through the cyclotomic character $`\chi_l : G_{\mathbb{Q}} \to (\mathbb{Z}/l)^x`. As
$`(\mathbb{Z}/l)^x` is cyclic, $`\psi` is a power of $`\chi_l`
({forward (full := TauCeti.ClassFieldTheory.exists_eq_localModularCyclotomicCharacter_pow)}`exists_eq_localModularCyclotomicCharacter_pow`).
This is the statement of class field theory used in Faltings' proof of the Shafarevich conjecture to
control the determinant of a Galois-stable subgroup of $`A[l]`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient`: the
  global Artin map of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the ray class map modulo
  $`(n)\cdot\infty` followed by
  {name (full := TauCeti.GlobalNumberFields.ratModulusEquivGal)}`ratModulusEquivGal`.
* {forward}`TauCeti.ClassFieldTheory.range_ideleClassNormMap_eq_raySubgroup_ratModulus`: the
  idele-class norm group of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the ray subgroup of
  $`(n)\cdot\infty`.
* {forward}`TauCeti.ClassFieldTheory.isAdmissibleModulus_ratModulus`: $`(n)\cdot\infty` is
  admissible for $`\mathbb{Q}(\zeta_n)/\mathbb{Q}`.
* {forward}`TauCeti.ClassFieldTheory.rayClassArtinMap_ratModulus`: the ray-class Artin map of
  $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` at $`(n)\cdot\infty` is
  {name (full := TauCeti.GlobalNumberFields.ratModulusEquivGal)}`ratModulusEquivGal`.
* {forward}`TauCeti.ClassFieldTheory.nonempty_algHom_iff_abelianConductor_dvd_ratModulus`: a finite
  abelian extension $`E/\mathbb{Q}` embeds in $`\mathbb{Q}(\zeta_n)` exactly when its conductor
  divides $`(n)\cdot\infty`.
* {forward}`TauCeti.ClassFieldTheory.nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd`
  and {forward}`TauCeti.ClassFieldTheory.nonempty_algHom_cyclotomicField_iff`: it embeds in
  $`\mathbb{Q}(\zeta_n)` exactly when the absolute norm of the finite part of its conductor divides
  $`n`.
* {forward}`TauCeti.ClassFieldTheory.kroneckerWeber`: every finite abelian extension of
  $`\mathbb{Q}` embeds in a cyclotomic field.
* {forward}`TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker`: the same
  for characters of $`G_{\mathbb{Q}}`: one with open kernel and abelian values factors through the
  cyclotomic character mod some $`n`.
* {forward}`TauCeti.ClassFieldTheory.ker_localModularCyclotomicCharacter_le_fixingSubgroup`: a
  finite abelian extension $`E \subseteq \mathbb{Q}^{\mathrm{alg}}` whose finite conductor divides
  $`n` is fixed by the kernel of the cyclotomic character mod $`n`.
* {forward}`TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le`:
  a character of $`G_{\mathbb{Q}}` unramified outside a set $`S` of places factors through the
  cyclotomic character mod some $`n` whose prime factors are norms of places in $`S`.
* {forward}`TauCeti.ClassFieldTheory.exists_eq_localModularCyclotomicCharacter_pow`: a continuous
  character $`G_{\mathbb{Q}} \to (\mathbb{Z}/l)^x` unramified outside $`l` is a power of the
  cyclotomic character mod $`l`.

## References

* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, Example 3.11, and Chapter VIII,
  Theorem 3.4.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, Theorem 7.7 and Corollary 7.8.
* G. Faltings, _Endlichkeitssätze für abelsche Varietäten über Zahlkörpern_, Invent. Math. 73
  (1983), §6, proof of Satz 6, p. 364, for the characters mod $`l` unramified outside $`l`.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField TauCeti.GlobalNumberFields

/-! ### The global Artin map of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` -/

section Cyclotomic

variable (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F]

/-- On the ray class group of an admissible multiple {lean}`𝔫` of $`(n)\cdot\infty`, the ray-class
Artin map of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the transition map to $`(n)\cdot\infty` followed
by {name}`ratModulusEquivGal`: on ideals both are the ideal-theoretic Artin map. -/
private theorem rayClassArtinMap_eq_ratModulusEquivGal_classMap [IsAbelianGalois ℚ F]
    {𝔫 : Modulus ℚ} (h : IsAdmissibleModulus ℚ F 𝔫) (hd : ratModulus n (NeZero.ne n) ∣ 𝔫)
    (c : RayClassGroup 𝔫) :
    rayClassArtinMap 𝔫 h c = ratModulusEquivGal n F (classMap hd c) := by
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔫 c
  rw [rayClassArtinMap_rayClassMk, NumberFieldArithmetic.artinHomAway_mono _ _
      (fun _ hv Q _ _ ↦ isUnramifiedAt_of_notMem_ratModulus_support n F hv Q) _
      (Modulus.support_mono hd),
    ← ratModulusEquivGal_comp_rayClassMk n F, MonoidHom.comp_apply, MonoidHom.comp_apply,
    classMap_rayClassMk, MonoidHom.coe_ofClass]

/-- *The global Artin map of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is explicit*: the Artin symbol of an
idele class is the image under {name}`ratModulusEquivGal` of its ray class modulo $`(n)\cdot\infty`.
-/
theorem ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient [IsAbelianGalois ℚ F]
    (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    ideleClassArtinMap ℚ F c =
      ratModulusEquivGal n F (rayClassQuotient (ratModulus n (NeZero.ne n)) c) := by
  -- Pass to a modulus `(N n)·∞` that is admissible, being a multiple of the conductor.
  obtain ⟨N, hN, hdvd⟩ : ∃ (N : ℕ) (hN : N ≠ 0), abelianConductor ℚ F ∣ ratModulus N hN :=
    ⟨_, _, dvd_ratModulus_absNorm _⟩
  have hNn : N * n ≠ 0 := mul_ne_zero hN (NeZero.ne n)
  have h : IsAdmissibleModulus ℚ F (ratModulus (N * n) hNn) :=
    (isAdmissibleModulus_iff_abelianConductor_dvd _).mpr
      (Modulus.dvd_trans hdvd (ratModulus_dvd_ratModulus_iff.mpr (dvd_mul_right N n)))
  rw [← rayClassArtinMap_rayClassQuotient h,
    rayClassArtinMap_eq_ratModulusEquivGal_classMap n F h
      (ratModulus_dvd_ratModulus_iff.mpr (dvd_mul_left n N)),
    classMap_rayClassQuotient]

/-- *The norm group of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` is the ray subgroup of $`(n)\cdot\infty`*:
an idele class of $`\mathbb{Q}` is a norm from $`\mathbb{Q}(\zeta_n)` exactly when it satisfies the
congruence and sign conditions of $`(n)\cdot\infty`. -/
theorem range_ideleClassNormMap_eq_raySubgroup_ratModulus :
    (ideleClassNormMap ℚ F : IdeleClassGroup (𝓞 F) F →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
      raySubgroup (ratModulus n (NeZero.ne n)) := by
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ F
  ext c
  rw [← ker_ideleClassArtinMap, ← ker_rayClassQuotient, MonoidHom.mem_ker, MonoidHom.mem_ker,
    ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient n F, MulEquiv.map_eq_one_iff]

/-- *The modulus $`(n)\cdot\infty` is admissible for $`\mathbb{Q}(\zeta_n)/\mathbb{Q}`*: the
conductor of $`\mathbb{Q}(\zeta_n)/\mathbb{Q}` divides $`(n)\cdot\infty`. -/
theorem isAdmissibleModulus_ratModulus : IsAdmissibleModulus ℚ F (ratModulus n (NeZero.ne n)) :=
  isAdmissibleModulus_iff.mpr (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F).ge

/-- *Ray-class reciprocity for $`\mathbb{Q}(\zeta_n)/\mathbb{Q}`*: the ray-class Artin map at
$`(n)\cdot\infty` is the identification {name}`ratModulusEquivGal` of the ray class group with
$`\operatorname{Gal}(\mathbb{Q}(\zeta_n)/\mathbb{Q})`. -/
@[simp]
theorem rayClassArtinMap_ratModulus [IsAbelianGalois ℚ F]
    (c : RayClassGroup (ratModulus n (NeZero.ne n))) :
    rayClassArtinMap _ (isAdmissibleModulus_ratModulus n F) c = ratModulusEquivGal n F c := by
  rw [rayClassArtinMap_eq_ratModulusEquivGal_classMap n F _ (Modulus.dvd_refl _),
    classMap_refl_apply]

end Cyclotomic

/-! ### The cyclotomic fields containing an abelian extension -/

section Level

variable (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] (n : ℕ) [NeZero n]

/-- *A finite abelian extension $`E/\mathbb{Q}` embeds in $`\mathbb{Q}(\zeta_n)` exactly when its
conductor divides $`(n)\cdot\infty`*: the norm group of $`\mathbb{Q}(\zeta_n)` is the ray subgroup
of $`(n)\cdot\infty`, and norm groups detect embeddings of abelian extensions. -/
theorem nonempty_algHom_iff_abelianConductor_dvd_ratModulus (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {n} ℚ F] :
    Nonempty (E →ₐ[ℚ] F) ↔ abelianConductor ℚ E ∣ ratModulus n (NeZero.ne n) := by
  have := IsCyclotomicExtension.isGalois {n} ℚ F
  exact nonempty_algHom_iff_abelianConductor_dvd_of_range_eq E
    (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F)

/-- *A finite abelian extension $`E/\mathbb{Q}` embeds in $`\mathbb{Q}(\zeta_n)` exactly when the
absolute norm of the finite part of its conductor divides {lean}`n`.* -/
theorem nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {n} ℚ F] :
    Nonempty (E →ₐ[ℚ] F) ↔ Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n := by
  rw [nonempty_algHom_iff_abelianConductor_dvd_ratModulus E n F, dvd_ratModulus_iff]

/-- *A finite abelian extension $`E/\mathbb{Q}` embeds in {lean}`CyclotomicField n ℚ` exactly when
the absolute norm of the finite part of its conductor divides {lean}`n`.* -/
theorem nonempty_algHom_cyclotomicField_iff :
    Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ) ↔
      Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n := by
  -- Instance search finds `Algebra ℚ (CyclotomicField n ℚ)` through the `ℚ`-algebra structure of
  -- a characteristic-zero field, so the cyclotomic instance is supplied explicitly.
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact nonempty_algHom_iff_absNorm_abelianConductor_finitePart_dvd E n _

end Level

/-! ### The Kronecker–Weber theorem -/

/-- *The Kronecker–Weber theorem*: every finite abelian extension of $`\mathbb{Q}` embeds in a
cyclotomic field $`\mathbb{Q}(\zeta_n)`. -/
theorem kroneckerWeber (E : Type) [Field E] [NumberField E] [IsAbelianGalois ℚ E] :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (E →ₐ[ℚ] CyclotomicField n ℚ) := by
  have hf := NeZero.ne (Ideal.absNorm (abelianConductor ℚ E).finitePart)
  exact ⟨_, hf, (nonempty_algHom_cyclotomicField_iff E _).mpr dvd_rfl⟩

open _root_.IntermediateField in
/-- *A finite abelian subextension of $`\mathbb{Q}^{\mathrm{alg}}` lies in $`\mathbb{Q}(\zeta_n)`
when its conductor divides {lean}`n`.* If the absolute norm of the finite part of the conductor of a
finite abelian extension $`E \subseteq \mathbb{Q}^{\mathrm{alg}}` of $`\mathbb{Q}` divides
{lean}`n`, then $`G_E` contains the kernel of the cyclotomic character mod {lean}`n`. -/
theorem ker_localModularCyclotomicCharacter_le_fixingSubgroup
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField E] [IsAbelianGalois ℚ E] {n : ℕ}
    [NeZero n] (hn : Ideal.absNorm (abelianConductor ℚ E).finitePart ∣ n) :
    (localModularCyclotomicCharacter ℚ n).ker ≤ E.fixingSubgroup := by
  -- `E` embeds in `ℚ(ζ_n)`, a copy of which is `ℚ(ζ) ⊆ ℚ^alg` for a primitive `n`-th root of
  -- unity `ζ`; as `E` is normal, the embedding maps `E` onto itself, so `E ≤ ℚ(ζ)`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  -- As in `nonempty_algHom_cyclotomicField_iff`, the cyclotomic instance is supplied explicitly.
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  obtain ⟨f⟩ := (nonempty_algHom_cyclotomicField_iff E n).mpr hn
  let g : E →ₐ[ℚ] AlgebraicClosure ℚ := ℚ⟮ζ⟯.val.comp
    ((IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) ℚ⟮ζ⟯).toAlgHom.comp f)
  have hle : E ≤ ℚ⟮ζ⟯ := by
    rw [← AlgHom.fieldRange_of_normal g]
    rintro _ ⟨x, rfl⟩
    exact SetLike.coe_mem _
  rw [ker_localModularCyclotomicCharacter_eq_fixingSubgroup ℚ hζ]
  exact fixingSubgroup_antitone hle

open _root_.IntermediateField in
/-- *The Kronecker–Weber theorem for characters of $`G_{\mathbb{Q}}` with restricted ramification.*
Let {lean}`ψ` be a homomorphism from the absolute Galois group of $`\mathbb{Q}` to a commutative
group, with open kernel, whose kernel contains the inertia groups at every finite place outside a
set {lean}`S`. Then {lean}`ψ` is trivial on the kernel of the cyclotomic character mod some
$`n \ne 0` all of whose prime factors are the norms of places in {lean}`S`: it factors through
$`G_{\mathbb{Q}} \to (\mathbb{Z}/n)^x`. -/
theorem exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le {A : Type*}
    [CommGroup A] (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (hS : ∀ v ∉ S, ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ n : ℕ, ∃ _ : NeZero n, (∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ∣ n → v ∈ S) ∧
      (localModularCyclotomicCharacter ℚ n).ker ≤ ψ.ker := by
  -- The field `E` cut out by `ψ` is a finite abelian extension of `ℚ` inside `ℚ^alg`, and the
  -- level is the norm of its conductor.
  have hclosed := Subgroup.isClosed_of_isOpen _ hψ
  let E := fixedField ψ.ker
  have hfix : E.fixingSubgroup = ψ.ker := InfiniteGalois.fixingSubgroup_fixedField ⟨ψ.ker, hclosed⟩
  have : IsAbelianGalois ℚ E := isAbelianGalois_fixedField_ker ψ hclosed
  have : FiniteDimensional ℚ E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hfix]; exact hψ)
  have : NumberField E := { }
  refine ⟨_, inferInstance, fun v hv ↦ ?_,
    hfix ▸ ker_localModularCyclotomicCharacter_le_fixingSubgroup E dvd_rfl⟩
  -- A place outside `S` is unramified in `E`, so it does not divide the conductor of `E`.
  by_contra hvS
  refine notMem_support_abelianConductor_iff.2 ?_ (mem_support_rat_iff.2 hv)
  refine (NumberField.Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn v).1 ?_
  exact (GaloisRep.forall_inertiaGroup_le_fixingSubgroup_iff E v).1
    fun Q hQ hQv ↦ hfix ▸ hS v hvS Q hQ hQv

/-- *The Kronecker–Weber theorem for characters of $`G_{\mathbb{Q}}`.* A homomorphism {lean}`ψ` from
the absolute Galois group of $`\mathbb{Q}` to a commutative group, with open kernel, is trivial on
the kernel of the cyclotomic character mod some $`n \ne 0`: it factors through
$`G_{\mathbb{Q}} \to (\mathbb{Z}/n)^x`. -/
theorem exists_ker_localModularCyclotomicCharacter_le_ker {A : Type*} [CommGroup A]
    (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ))) :
    ∃ n : ℕ, ∃ _ : NeZero n, (localModularCyclotomicCharacter ℚ n).ker ≤ ψ.ker := by
  obtain ⟨n, hn, -, h⟩ := exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le ψ hψ
    Set.univ fun v hv ↦ absurd (Set.mem_univ v) hv
  exact ⟨n, hn, h⟩

/-- *Characters of $`G_{\mathbb{Q}}` unramified outside {lean}`l` factor through the cyclotomic
character mod a power of {lean}`l`.* For $`l \ne 0`, a homomorphism {lean}`ψ` from the absolute
Galois group of $`\mathbb{Q}` to a commutative group, with open kernel, whose kernel contains the
inertia groups at every finite place of $`\mathbb{Q}` of norm other than {lean}`l`, is trivial on
the kernel of the cyclotomic character mod $`l^a` for some $`a`. This is of interest for prime
{lean}`l`: otherwise {lean}`ψ` is unramified everywhere and $`a = 0` works. -/
theorem exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le {A : Type*}
    [CommGroup A] {l : ℕ} [NeZero l] (ψ : Field.absoluteGaloisGroup ℚ →* A)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ≠ l →
      ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
        Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ a : ℕ, (localModularCyclotomicCharacter ℚ (l ^ a)).ker ≤ ψ.ker := by
  obtain ⟨n, _, hnS, hn⟩ := exists_ker_localModularCyclotomicCharacter_le_ker_of_inertiaGroup_le
    ψ hψ {v | Ideal.absNorm v.asIdeal = l} hram
  obtain ⟨a, rfl⟩ : ∃ a, n = l ^ a := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne n)
    fun {p} hp hpn ↦ by
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      rw [← hv]
      exact hnS v (hv ▸ hpn)⟩
  exact ⟨a, hn⟩

/-- *Characters mod {lean}`l` of $`G_{\mathbb{Q}}` unramified outside {lean}`l` are powers of the
cyclotomic character.* For a prime {lean}`l`, a continuous homomorphism
$`\psi : G_{\mathbb{Q}} \to (\mathbb{Z}/l)^x` whose kernel contains the inertia groups at every
finite place of $`\mathbb{Q}` other than {lean}`l` is a power of the cyclotomic character mod
{lean}`l`. -/
theorem exists_eq_localModularCyclotomicCharacter_pow {l : ℕ} [Fact l.Prime]
    (ψ : Field.absoluteGaloisGroup ℚ →* (ZMod l)ˣ) (hψ : Continuous ψ)
    (hram : ∀ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal ≠ l →
      ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
        Q.under (𝓞 ℚ) = v.asIdeal → GaloisRep.inertiaGroup ℚ Q ≤ ψ.ker) :
    ∃ k : ℕ, ψ = localModularCyclotomicCharacter ℚ l ^ k := by
  have hl : l.Prime := Fact.out
  -- By Kronecker–Weber, `ψ` is trivial on the kernel of `χ_{l ^ a}` for some `a`.
  obtain ⟨a, hn⟩ := exists_ker_localModularCyclotomicCharacter_pow_le_ker_of_inertiaGroup_le ψ
    (hψ.isOpen_preimage {1} (isOpen_discrete _)) hram
  -- Hence on the kernel of `χ_{l ^ (a + 1)}`, and, its values having order prime to `l`, on the
  -- kernel of `χ_l`.
  have hker : (localModularCyclotomicCharacter ℚ (l ^ (a + 1))).ker ≤ ψ.ker :=
    fun σ hσ ↦ hn <| by
      have hdvd : l ^ a ∣ l ^ (a + 1) := pow_dvd_pow l a.le_succ
      rw [MonoidHom.mem_ker, ← unitsMap_localModularCyclotomicCharacter ℚ hdvd, hσ, map_one]
  have hexp : (Monoid.exponent (ZMod l)ˣ).Coprime l :=
    Nat.Coprime.coprime_dvd_left (ZMod.card_units l ▸ Group.exponent_dvd_card)
      ((Nat.coprime_self_sub_left hl.one_lt.le).2 (Nat.coprime_one_left l))
  have hψl := ker_localModularCyclotomicCharacter_le_ker_of_coprime_exponent hexp hker
  -- `χ_l` maps onto the cyclic group `(ℤ/l)ˣ`, so `ψ` is an integer power of `χ_l`, and `χ_l`
  -- has finite order.
  obtain ⟨k, hk⟩ := MonoidHom.exists_eq_zpow_of_ker_le
    (surjective_localModularCyclotomicCharacter_rat l) hψl
  have hfin : IsOfFinOrder (localModularCyclotomicCharacter ℚ l) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card (ZMod l)ˣ, Nat.card_pos,
      MonoidHom.ext fun σ ↦ by simp⟩
  obtain ⟨n, hn⟩ :=
    (Submonoid.mem_powers_iff _ _).1 (hfin.mem_powers_iff_mem_zpowers.2 ⟨k, hk.symm⟩)
  exact ⟨n, hn.symm⟩

end TauCeti.ClassFieldTheory
