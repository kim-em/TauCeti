/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic

import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Map
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import scripts.DocRoles

set_option doc.verso true

/-!
# Ray class fields and the Hilbert class field

Let $`K` be a number field and $`\mathfrak{m}` a modulus of $`K`. The ray subgroup
$`U_{\mathfrak{m}}` of the idele class group $`C_K` is open and of finite index, so the global
class-field correspondence attaches to it a unique finite abelian extension of $`K` inside $`K^s`
with idele-class norm group $`U_{\mathfrak{m}}`: the *ray class field*
$`\operatorname{rayClassField}(\mathfrak{m})`. It is the class field of the value of
{name (full := TauCeti.ClassFieldTheory.globalClassField)}`globalClassField` at $`U_{\mathfrak{m}}`,
not an independent construction, and everything below is read off from the correspondence.

* Its norm group is the ray subgroup
  ({forward (full := TauCeti.ClassFieldTheory.range_ideleClassNormMap_rayClassField)}`range_ideleClassNormMap_rayClassField`),
  so $`\mathfrak{m}` is admissible for it
  ({forward (full := TauCeti.ClassFieldTheory.isAdmissibleModulus_rayClassField)}`isAdmissibleModulus_rayClassField`),
  and it is the only finite abelian extension of $`K` with this norm group
  ({forward (full := TauCeti.ClassFieldTheory.fieldRange_eq_rayClassField_iff)}`fieldRange_eq_rayClassField_iff`).
* It is the *largest abelian extension in which $`\mathfrak{m}` is admissible*: a finite abelian
  extension $`L/K` embeds in $`\operatorname{rayClassField}(\mathfrak{m})` exactly when
  $`\mathfrak{m}` is admissible for $`L/K`
  ({forward (full := TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_le_rayClassField)}`isAdmissibleModulus_iff_le_rayClassField`),
  that is, by
  {name (full := TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_abelianConductor_dvd)}`isAdmissibleModulus_iff_abelianConductor_dvd`,
  exactly when the conductor of $`L/K` divides $`\mathfrak{m}`.
* Ray class fields grow with the modulus
  ({forward (full := TauCeti.ClassFieldTheory.rayClassField_mono)}`rayClassField_mono`); more
  precisely
  $`\operatorname{rayClassField}(\mathfrak{m}) \le \operatorname{rayClassField}(\mathfrak{n})`
  exactly when $`U_{\mathfrak{n}} \le U_{\mathfrak{m}}`
  ({forward (full := TauCeti.ClassFieldTheory.rayClassField_le_rayClassField_iff)}`rayClassField_le_rayClassField_iff`).
* The ray-class Artin map of $`\operatorname{rayClassField}(\mathfrak{m})` at $`\mathfrak{m}` is an
  isomorphism
  $`\operatorname{Cl}_{\mathfrak{m}} \simeq_{*} \operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / K)`
  ({forward (full := TauCeti.ClassFieldTheory.rayClassArtinEquiv)}`rayClassArtinEquiv`), hence
  $`[\operatorname{rayClassField}(\mathfrak{m}) : K] = \#\operatorname{Cl}_{\mathfrak{m}}`
  ({forward (full := TauCeti.ClassFieldTheory.finrank_rayClassField)}`finrank_rayClassField`).
  Conversely, an abelian extension of this degree in which $`\mathfrak{m}` is admissible is the ray
  class field
  ({forward}`AlgHom.fieldRange_eq_rayClassField_of_isAdmissibleModulus_of_finrank_eq_card`).

For a totally complex base, the narrow and ordinary Hilbert class fields coincide
({forward (full := TauCeti.ClassFieldTheory.narrowHilbertClassField_eq_hilbertClassField)}`narrowHilbertClassField_eq_hilbertClassField`),
since there are no real places. In general they coincide exactly when the narrow Hilbert class field
is unramified at the infinite places
({forward (full := TauCeti.ClassFieldTheory.narrowHilbertClassField_eq_hilbertClassField_iff)}`narrowHilbertClassField_eq_hilbertClassField_iff`).

The *Hilbert class field* $`\operatorname{hilbertClassField}(K)` is the ray class field of the
trivial modulus, and the *narrow Hilbert class field* $`\operatorname{narrowHilbertClassField}(K)`
that of the modulus carrying every real place and no finite place. The Artin map identifies the
class group of $`K` with the Galois group of the Hilbert class field
({forward (full := TauCeti.ClassFieldTheory.hilbertClassArtinEquiv)}`hilbertClassArtinEquiv`), whose
degree is therefore the class number
({forward (full := TauCeti.ClassFieldTheory.finrank_hilbertClassField)}`finrank_hilbertClassField`).
Likewise it identifies the narrow class group with the Galois group of the narrow Hilbert class
field
({forward (full := TauCeti.ClassFieldTheory.narrowHilbertClassArtinEquiv)}`narrowHilbertClassArtinEquiv`),
whose degree is the order of the narrow class group
({forward (full := TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField)}`finrank_narrowHilbertClassField`).

The Hilbert class field is the *maximal unramified abelian extension* of $`K`: a finite abelian
extension of $`K` embeds in it exactly when it is unramified at every finite prime and at every
infinite place
({forward (full := TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff)}`fieldRange_le_hilbertClassField_iff`),
and it is itself unramified everywhere
({forward (full := TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassField)}`isUnramifiedAt_hilbertClassField`,
{forward (full := TauCeti.ClassFieldTheory.isUnramifiedAtInfinitePlaces_hilbertClassField)}`isUnramifiedAtInfinitePlaces_hilbertClassField`).
The narrow Hilbert class field is the maximal abelian extension unramified at the finite primes, the
real places being allowed to ramify
({forward (full := TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff)}`fieldRange_le_narrowHilbertClassField_iff`,
{forward (full := TauCeti.ClassFieldTheory.isUnramifiedAt_narrowHilbertClassField)}`isUnramifiedAt_narrowHilbertClassField`).

For any tower $`K \to L \to K^s` with $`L` a number field and $`\mathfrak{m}` a modulus of $`L`, we
also realize the ray class field of $`\mathfrak{m}` inside $`K^s` itself
($`\operatorname{rayClassFieldOver}(K, \mathfrak{m})`). It specializes to
$`\operatorname{rayClassField}(\mathfrak{m})` over the base
({forward (full := TauCeti.ClassFieldTheory.rayClassFieldOver_self)}`rayClassFieldOver_self`), is
$`L`-isomorphic to $`\operatorname{rayClassField}(\mathfrak{m})`
({forward (full := TauCeti.ClassFieldTheory.rayClassFieldOverEquivOfAlgHom)}`rayClassFieldOverEquivOfAlgHom`),
inherits its norm-group, admissibility, monotonicity, and degree characterizations
({forward (full := TauCeti.ClassFieldTheory.range_ideleClassNormMap_rayClassFieldOver)}`range_ideleClassNormMap_rayClassFieldOver`,
{forward (full := TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_le_rayClassFieldOver)}`isAdmissibleModulus_iff_le_rayClassFieldOver`,
{forward (full := TauCeti.ClassFieldTheory.fieldRange_eq_rayClassFieldOver_iff)}`fieldRange_eq_rayClassFieldOver_iff`,
{forward (full := TauCeti.ClassFieldTheory.rayClassFieldOver_le_rayClassFieldOver_iff)}`rayClassFieldOver_le_rayClassFieldOver_iff`,
{forward (full := TauCeti.ClassFieldTheory.rayClassFieldOver_mono)}`rayClassFieldOver_mono`,
{forward (full := TauCeti.ClassFieldTheory.finrank_rayClassFieldOver)}`finrank_rayClassFieldOver`),
preserves unramifiedness away from the support of $`\mathfrak{m}`
({forward (full := TauCeti.ClassFieldTheory.isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support)}`isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support`,
{forward (full := TauCeti.ClassFieldTheory.isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt)}`isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt`),
and is Galois over $`K` whenever $`L/K` is Galois and $`\mathfrak{m}` is invariant under
$`\operatorname{Gal}(L/K)`-transport
({forward (full := TauCeti.ClassFieldTheory.isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus)}`isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus`).

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.rayNormSubgroup`: the ray subgroup as an open finite-index
  subgroup.
* {forward}`TauCeti.ClassFieldTheory.rayClassField`: the ray class field of a modulus.
* {forward}`TauCeti.ClassFieldTheory.rayClassArtinEquiv`:
  $`\operatorname{Cl}_{\mathfrak{m}} \simeq_{*} \operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / K)`.
* {forward}`TauCeti.ClassFieldTheory.hilbertClassField`,
  {forward}`TauCeti.ClassFieldTheory.narrowHilbertClassField`: the (narrow) Hilbert class field.
* {forward}`TauCeti.ClassFieldTheory.hilbertClassArtinEquiv`:
  $`\operatorname{Cl}_K \simeq_{*} \operatorname{Gal}(\operatorname{hilbertClassField}(K) / K)`.
* {forward}`TauCeti.ClassFieldTheory.narrowHilbertClassArtinEquiv`:
  $`\operatorname{Cl}^+_K \simeq_{*} \operatorname{Gal}(\operatorname{narrowHilbertClassField}(K) / K)`.
* {forward}`TauCeti.ClassFieldTheory.rayClassFieldOver`: the ray class field of a modulus
  $`\mathfrak{m}` of $`L` realized inside $`\operatorname{SeparableClosure}(K)`.
* {forward}`TauCeti.ClassFieldTheory.toRayClassFieldOver`,
  {forward}`TauCeti.ClassFieldTheory.algebraRayClassFieldOver`: the canonical $`K`-algebra map from
  $`L` to $`\operatorname{rayClassFieldOver}(K, \mathfrak{m})` and induced
  $`\operatorname{Algebra}(L, \operatorname{rayClassFieldOver}(K, \mathfrak{m}))` structure (with
  scalar-tower lemmas
  {forward (full := TauCeti.ClassFieldTheory.isScalarTower_left_rayClassFieldOver)}`isScalarTower_left_rayClassFieldOver`
  and
  {forward (full := TauCeti.ClassFieldTheory.isScalarTower_right_rayClassFieldOver)}`isScalarTower_right_rayClassFieldOver`).
* {forward}`TauCeti.ClassFieldTheory.rayClassFieldOverEquivOfAlgHom`: the $`L`-algebra isomorphism
  $`\operatorname{rayClassField}(\mathfrak{m}) \simeq_{L\text{-alg}} \operatorname{rayClassFieldOver}(K, \mathfrak{m})`
  induced by any $`L`-embedding into $`K^s`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.range_ideleClassNormMap_rayClassField`: the norm group of the
  ray class field of $`\mathfrak{m}` is the ray subgroup of $`\mathfrak{m}`.
* {forward}`TauCeti.ClassFieldTheory.fieldRange_eq_rayClassField_iff`: the ray class field is the
  unique finite abelian extension with norm group the ray subgroup.
* {forward}`TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_le_rayClassField`: $`\mathfrak{m}` is
  admissible for a finite abelian $`L/K` exactly when $`L` embeds in the ray class field of
  $`\mathfrak{m}`.
* {forward}`TauCeti.ClassFieldTheory.gal_rayClassField_equiv_rayClassGroup` and
  {forward}`TauCeti.ClassFieldTheory.gal_hilbertClassField_equiv_classGroup`: the Galois groups of
  the ray class field and the Hilbert class field are the ray class group and the class group.
* {forward}`TauCeti.ClassFieldTheory.finrank_rayClassField`,
  {forward}`TauCeti.ClassFieldTheory.finrank_hilbertClassField` and
  {forward}`TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField`: the degrees are the order of
  the ray class group, the class number and the order of the narrow class group.
* {forward}`TauCeti.ClassFieldTheory.isArithFrobAt_hilbertClassArtinEquiv_mk0` and
  {forward}`TauCeti.ClassFieldTheory.isArithFrobAt_narrowHilbertClassArtinEquiv_mk0`: the Artin
  symbol of the (narrow) class of a prime of $`K` is an arithmetic Frobenius at every prime of the
  (narrow) Hilbert class field above it.
* {forward}`TauCeti.ClassFieldTheory.hilbertClassField_eq_bot_iff`: the Hilbert class field is $`K`
  itself exactly when $`K` has class number one.
* {forward}`TauCeti.ClassFieldTheory.exists_notMem_range_ideleClassNormMap_hilbertClassField`: when
  the class group is nontrivial, not every idele class is a norm from the Hilbert class field.
* {forward}`TauCeti.ClassFieldTheory.fieldRange_le_hilbertClassField_iff`: the Hilbert class field
  is the maximal abelian extension unramified at every finite and every infinite place.
* {forward}`TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff`: the narrow Hilbert
  class field is the maximal abelian extension unramified at every finite prime.
* {forward}`TauCeti.ClassFieldTheory.range_ideleClassNormMap_rayClassFieldOver`,
  {forward}`TauCeti.ClassFieldTheory.isAdmissibleModulus_iff_le_rayClassFieldOver`,
  {forward}`TauCeti.ClassFieldTheory.fieldRange_eq_rayClassFieldOver_iff`,
  {forward}`TauCeti.ClassFieldTheory.rayClassFieldOver_le_rayClassFieldOver_iff`,
  {forward}`TauCeti.ClassFieldTheory.finrank_rayClassFieldOver`: norm-group, universal-property,
  inclusion, and degree characterizations of $`\operatorname{rayClassFieldOver}(K, \mathfrak{m})`.
* {forward}`TauCeti.ClassFieldTheory.isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt`:
  preservation of unramifiedness away from the support of $`\mathfrak{m}` in a tower.
* {forward}`TauCeti.ClassFieldTheory.isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus`:
  Galoisness of $`\operatorname{rayClassFieldOver}(K, \mathfrak{m})` over $`K` from
  $`\operatorname{Gal}(L/K)`-invariance of admissibility of $`\mathfrak{m}`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §6 (the ray class field).
* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, §3.
-/

public noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

section

variable {K : Type} [Field K] [NumberField K]

/-! ### The ray class field -/

/-- The ray subgroup of a modulus, as an open subgroup of finite index of the idele class group:
the source carrier of the global class-field correspondence. -/
def rayNormSubgroup (𝔪 : Modulus K) : GlobalNormSubgroups K :=
  ⟨⟨raySubgroup 𝔪, isOpen_raySubgroup 𝔪⟩, inferInstance⟩

/-- The subgroup underlying {lean}`rayNormSubgroup 𝔪` is the ray subgroup of {lean}`𝔪`. -/
@[simp]
theorem rayNormSubgroup_toSubgroup (𝔪 : Modulus K) :
    (rayNormSubgroup 𝔪).val.toSubgroup = raySubgroup 𝔪 :=
  (rfl)

/-- Inclusions of the bundled ray subgroups are inclusions of the ray subgroups. -/
@[simp]
theorem rayNormSubgroup_le_rayNormSubgroup_iff {𝔪 𝔫 : Modulus K} :
    rayNormSubgroup 𝔪 ≤ rayNormSubgroup 𝔫 ↔ raySubgroup 𝔪 ≤ raySubgroup 𝔫 :=
  Subtype.coe_le_coe.symm.trans OpenSubgroup.toSubgroup_le.symm

/-- *The ray class field of a modulus* {lean}`𝔪` of a number field {lean}`K`: the class field in
$`K^s` of the ray subgroup of {lean}`𝔪` under the global class-field correspondence, that is, the
unique finite abelian extension of {lean}`K` in $`K^s` whose idele-class norm group is the ray
subgroup of {lean}`𝔪` ({forward}`range_ideleClassNormMap_rayClassField`). -/
def rayClassField (𝔪 : Modulus K) : IntermediateField K (SeparableClosure K) :=
  classField K (globalClassField (rayNormSubgroup 𝔪)).val

/-- The ray class field of {lean}`𝔪` is the class field of the value of the global correspondence at
the ray subgroup of {lean}`𝔪`. -/
theorem rayClassField_def (𝔪 : Modulus K) :
    rayClassField 𝔪 = classField K (globalClassField (rayNormSubgroup 𝔪)).val :=
  (rfl)

variable (𝔪 : Modulus K)

/-- The ray class field of {lean}`𝔪` is a finite extension of {lean}`K`. -/
instance finiteDimensional_rayClassField : FiniteDimensional K (rayClassField 𝔪) :=
  finiteDimensional_classField _

/-- The ray class field of {lean}`𝔪` is a number field. -/
instance numberField_rayClassField : NumberField (rayClassField 𝔪) :=
  numberField_classField _

/-- The ray class field of {lean}`𝔪` is an abelian extension of {lean}`K`. -/
instance isAbelianGalois_rayClassField : IsAbelianGalois K (rayClassField 𝔪) :=
  isAbelianGalois_classField_iff.2 (globalClassField (rayNormSubgroup 𝔪)).property

/-- *The norm group of the ray class field is the ray subgroup*:
$`N(C_{K_{\mathfrak{m}}}) = U_{\mathfrak{m}}`. -/
@[simp]
theorem range_ideleClassNormMap_rayClassField :
    (ideleClassNormMap K (rayClassField 𝔪) :
        IdeleClassGroup (𝓞 (rayClassField 𝔪)) (rayClassField 𝔪) →* IdeleClassGroup (𝓞 K) K).range =
      raySubgroup 𝔪 :=
  (globalNormSubgroup_eq_range_classField K _).symm.trans
    ((globalClassField_normSubgroup (rayNormSubgroup 𝔪)).trans (rayNormSubgroup_toSubgroup 𝔪))

/-- A modulus is admissible for its own ray class field. -/
@[simp]
theorem isAdmissibleModulus_rayClassField : IsAdmissibleModulus K (rayClassField 𝔪) 𝔪 :=
  isAdmissibleModulus_iff.2 (range_ideleClassNormMap_rayClassField 𝔪).ge

variable {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]

/-- *The ray class field is the largest abelian extension in which {lean}`𝔪` is admissible*: for a
finite abelian extension $`L/K` of number fields and any {lean}`K`-embedding {lean}`ι` of {lean}`L`
into $`K^s`, the modulus {lean}`𝔪` is admissible for $`L/K` exactly when {lean}`ι` maps {lean}`L`
into the ray class field of {lean}`𝔪`. By {name}`isAdmissibleModulus_iff_abelianConductor_dvd`, this
says that the abelian extensions of {lean}`K` with conductor dividing {lean}`𝔪` are exactly the
subextensions of the ray class field of {lean}`𝔪`. -/
theorem isAdmissibleModulus_iff_le_rayClassField (ι : L →ₐ[K] SeparableClosure K) :
    IsAdmissibleModulus K L 𝔪 ↔ ι.fieldRange ≤ rayClassField 𝔪 := by
  -- Read both norm groups as norm subgroups of layers, compare the abelian layers, and pass to
  -- their class fields, which reverses the inclusion.
  rw [isAdmissibleModulus_iff, ← globalNormSubgroup_fixingOpenNormalSubgroup,
    ← rayNormSubgroup_toSubgroup, ← globalClassField_normSubgroup,
    globalNormSubgroup_le_iff_of_isAbelian isAbelianClassFieldLayer_fixingOpenNormalSubgroup,
    ← classField_le_classField_iff, classField_fixingOpenNormalSubgroup ι, rayClassField_def]

/-- *The ray class field is characterized by its norm group*: a finite abelian extension $`L/K`,
embedded in $`K^s` by {lean}`ι`, is the ray class field of {lean}`𝔪` exactly when its idele-class
norm group is the ray subgroup of {lean}`𝔪`. -/
theorem fieldRange_eq_rayClassField_iff (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange = rayClassField 𝔪 ↔
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
        raySubgroup 𝔪 := by
  -- Both sides say that the abelian layer of `L` is the value of the correspondence at `U_𝔪`.
  rw [← globalNormSubgroup_fixingOpenNormalSubgroup, ← rayNormSubgroup_toSubgroup,
    ← globalClassField_eq_iff (rayNormSubgroup 𝔪)
      ⟨_, isAbelianClassFieldLayer_fixingOpenNormalSubgroup⟩,
    ← classField_fixingOpenNormalSubgroup ι, rayClassField_def, eq_comm,
    (classField_injective K).eq_iff, Subtype.ext_iff]

variable {𝔪}

/-- *Inclusions of ray class fields are inclusions of ray subgroups*, reversed. -/
theorem rayClassField_le_rayClassField_iff {𝔫 : Modulus K} :
    rayClassField 𝔪 ≤ rayClassField 𝔫 ↔ raySubgroup 𝔫 ≤ raySubgroup 𝔪 :=
  (globalClassField_orderReversing (rayNormSubgroup 𝔫) (rayNormSubgroup 𝔪)).symm.trans
    rayNormSubgroup_le_rayNormSubgroup_iff

/-- *Ray class fields grow with the modulus*: if $`\mathfrak{m} \mid \mathfrak{n}`, the ray class
field of {lean}`𝔪` lies in that of {lean}`𝔫`. -/
theorem rayClassField_mono {𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) : rayClassField 𝔪 ≤ rayClassField 𝔫 :=
  rayClassField_le_rayClassField_iff.2 (raySubgroup_antitone h)

/-! ### Ray-class reciprocity for the ray class field -/

variable (𝔪)

/-- *Ray-class reciprocity for the ray class field*: the ray-class Artin map from
$`\operatorname{Cl}_{\mathfrak{m}}` to
$`\operatorname{Gal}(\operatorname{rayClassField}(\mathfrak{m}) / K)` is an isomorphism. -/
def rayClassArtinEquiv : RayClassGroup 𝔪 ≃* Gal(rayClassField 𝔪/K) :=
  MulEquiv.ofBijective (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪))
    ⟨(MonoidHom.ker_eq_bot_iff _).1 <| by
      rw [ker_rayClassArtinMap, range_ideleClassNormMap_rayClassField, Subgroup.map_eq_bot_iff,
        ker_rayClassQuotient],
      rayClassArtinMap_surjective _⟩

/-- {lean}`rayClassArtinEquiv 𝔪` is the ray-class Artin map of the ray class field of {lean}`𝔪`. -/
@[simp]
theorem rayClassArtinEquiv_apply (x : RayClassGroup 𝔪) :
    rayClassArtinEquiv 𝔪 x = rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪) x :=
  (rfl)

/-- The Galois group of the ray class field of {lean}`𝔪` is the ray class group of {lean}`𝔪`,
through the inverse of {lean}`rayClassArtinEquiv 𝔪`. -/
theorem gal_rayClassField_equiv_rayClassGroup :
    Nonempty (Gal(rayClassField 𝔪/K) ≃* RayClassGroup 𝔪) :=
  ⟨(rayClassArtinEquiv 𝔪).symm⟩

/-- *The degree of the ray class field of {lean}`𝔪` is the order of the ray class group of
{lean}`𝔪`.* -/
@[simp]
theorem finrank_rayClassField :
    Module.finrank K (rayClassField 𝔪) = Nat.card (RayClassGroup 𝔪) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (rayClassArtinEquiv 𝔪).toEquiv]

variable {𝔪} in
/-- *An abelian extension exhausting the ray class group is the ray class field*: if {lean}`𝔪` is
admissible for the finite abelian extension $`L/K` and
$`[L : K] = \#\operatorname{Cl}_{\mathfrak{m}}`, then every {lean}`K`-embedding of {lean}`L` into
$`K^s` has image the ray class field of {lean}`𝔪`. -/
theorem _root_.AlgHom.fieldRange_eq_rayClassField_of_isAdmissibleModulus_of_finrank_eq_card
    (ι : L →ₐ[K] SeparableClosure K) (h𝔪 : IsAdmissibleModulus K L 𝔪)
    (hdeg : Module.finrank K L = Nat.card (RayClassGroup 𝔪)) :
    ι.fieldRange = rayClassField 𝔪 := by
  apply IntermediateField.eq_of_le_of_finrank_eq
    ((isAdmissibleModulus_iff_le_rayClassField 𝔪 ι).1 h𝔪)
  rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, finrank_rayClassField, hdeg]

/-! ### The Hilbert class field and the narrow Hilbert class field -/

variable (K)

/-- *The Hilbert class field* of a number field {lean}`K`: the ray class field of the trivial
modulus, the largest abelian extension of {lean}`K` in $`K^s` in which the trivial modulus is
admissible. It is defined for every number field, in every degree. -/
abbrev hilbertClassField : IntermediateField K (SeparableClosure K) :=
  rayClassField (Modulus.one K)

/-- *The narrow Hilbert class field* of a number field {lean}`K`: the ray class field of the modulus
{lean}`narrowModulus K`, which is trivial at the finite places and carries every real place. -/
abbrev narrowHilbertClassField : IntermediateField K (SeparableClosure K) :=
  rayClassField (narrowModulus K)

variable {K} in
/-- The Hilbert class field lies in every ray class field. -/
theorem hilbertClassField_le_rayClassField : hilbertClassField K ≤ rayClassField 𝔪 :=
  rayClassField_mono (Modulus.one_dvd 𝔪)

/-- The Hilbert class field lies in the narrow Hilbert class field. -/
theorem hilbertClassField_le_narrowHilbertClassField :
    hilbertClassField K ≤ narrowHilbertClassField K :=
  hilbertClassField_le_rayClassField _

/-- Over a totally complex number field, the narrow and ordinary Hilbert class fields coincide:
there are no real places at which a narrow class field could allow extra ramification. -/
@[simp]
theorem narrowHilbertClassField_eq_hilbertClassField [IsTotallyComplex K] :
    narrowHilbertClassField K = hilbertClassField K :=
  congrArg rayClassField (narrowModulus_eq_one K)

/-- *Reciprocity for the Hilbert class field*: the Artin map identifies the class group of {lean}`K`
with the Galois group of the Hilbert class field: {name}`rayClassArtinEquiv` at the trivial modulus,
read on the class group through {name}`oneEquivClassGroup`. -/
def hilbertClassArtinEquiv : ClassGroup (𝓞 K) ≃* Gal(hilbertClassField K/K) :=
  oneEquivClassGroup.symm.trans (rayClassArtinEquiv (Modulus.one K))

variable {K} in
/-- On the class group, {name}`hilbertClassArtinEquiv` is the ray-class Artin map of the trivial
modulus. -/
@[simp]
theorem hilbertClassArtinEquiv_oneEquivClassGroup (x : RayClassGroup (Modulus.one K)) :
    hilbertClassArtinEquiv K (oneEquivClassGroup x) = rayClassArtinEquiv (Modulus.one K) x := by
  rw [hilbertClassArtinEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

variable {K} in
/-- The Artin symbol of the class of a fractional ideal {lean}`I` in the Hilbert class field is the
ray-class Artin symbol of {lean}`I` at the trivial modulus. -/
@[simp]
theorem hilbertClassArtinEquiv_mk (I : idealsPrimeTo (Modulus.one K)) :
    hilbertClassArtinEquiv K (ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) =
      rayClassArtinEquiv (Modulus.one K) (rayClassMk (Modulus.one K) I) := by
  rw [← oneEquivClassGroup_rayClassMk, hilbertClassArtinEquiv_oneEquivClassGroup]

variable {K} in
/-- The inverse of {name}`hilbertClassArtinEquiv` is the inverse of the ray-class Artin isomorphism
at the trivial modulus, followed by {name}`oneEquivClassGroup`. -/
@[simp]
theorem hilbertClassArtinEquiv_symm_apply (σ : Gal(hilbertClassField K/K)) :
    (hilbertClassArtinEquiv K).symm σ =
      oneEquivClassGroup ((rayClassArtinEquiv (Modulus.one K)).symm σ) :=
  (rfl)

variable {K} in
/-- *The splitting law for the Hilbert class field*: the Artin symbol of the class of a nonzero
ideal {lean}`I` of {lean}`𝓞 K` is an arithmetic Frobenius at every prime of the Hilbert class field
above {lean}`I` (such a prime exists only when {lean}`I` is prime). -/
theorem isArithFrobAt_hilbertClassArtinEquiv_mk0 (I : (Ideal (𝓞 K))⁰)
    (Q : Ideal (𝓞 (hilbertClassField K))) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    IsArithFrobAt (𝓞 K) (hilbertClassArtinEquiv K (ClassGroup.mk0 I)) Q := by
  let J := integralIdealsPrimeToOneEquiv.symm I
  have hJ : ClassGroup.mk0 I = oneEquivClassGroup (idealClass (Modulus.one K) J) := by
    rw [oneEquivClassGroup_idealClass, Equiv.apply_symm_apply]
  have : Q.LiesOver (J : Ideal (𝓞 K)) := by
    rwa [integralIdealsPrimeToOneEquiv_symm_apply_coe]
  rw [hJ, hilbertClassArtinEquiv_oneEquivClassGroup, rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ J Q

/-- The Galois group of the Hilbert class field is the class group, through the inverse of
{lean}`hilbertClassArtinEquiv K`. -/
theorem gal_hilbertClassField_equiv_classGroup :
    Nonempty (Gal(hilbertClassField K/K) ≃* ClassGroup (𝓞 K)) :=
  ⟨(hilbertClassArtinEquiv K).symm⟩

/-- *The degree of the Hilbert class field is the class number.* -/
@[simp high]
theorem finrank_hilbertClassField : Module.finrank K (hilbertClassField K) = classNumber K := by
  rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (hilbertClassArtinEquiv K).toEquiv,
    classNumber, Nat.card_eq_fintype_card]

/-- *The Hilbert class field is trivial exactly in class number one.* -/
theorem hilbertClassField_eq_bot_iff : hilbertClassField K = ⊥ ↔ classNumber K = 1 := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_hilbertClassField]

/-- *Not every idele class is a norm from a nontrivial Hilbert class field.* The norm group of
the Hilbert class field is the trivial-modulus ray subgroup, the kernel of the quotient onto the
class group, so any nontrivial ideal class lifts to an idele class outside it. -/
theorem exists_notMem_range_ideleClassNormMap_hilbertClassField
    [Nontrivial (ClassGroup (𝓞 K))] :
    ∃ c : IdeleClassGroup (𝓞 K) K,
      c ∉ (ideleClassNormMap K (hilbertClassField K) :
        IdeleClassGroup (𝓞 (hilbertClassField K)) (hilbertClassField K) →*
          IdeleClassGroup (𝓞 K) K).range := by
  rw [range_ideleClassNormMap_rayClassField, ← ker_rayClassQuotient]
  obtain ⟨x, hx⟩ := exists_ne (1 : ClassGroup (𝓞 K))
  obtain ⟨c, hc⟩ := rayClassQuotient_surjective _ (oneEquivClassGroup.symm x)
  refine ⟨c, fun h => hx ?_⟩
  rw [MonoidHom.mem_ker, hc] at h
  simpa using congrArg oneEquivClassGroup h

/-- *Reciprocity for the narrow Hilbert class field*: the Artin map identifies the narrow class
group of {lean}`K` with the Galois group of the narrow Hilbert class field:
{name}`rayClassArtinEquiv` at the narrow modulus, read on the narrow class group through
{name}`narrowEquivNarrowClassGroup`. -/
def narrowHilbertClassArtinEquiv : NarrowClassGroup K ≃* Gal(narrowHilbertClassField K/K) :=
  narrowEquivNarrowClassGroup.symm.trans (rayClassArtinEquiv (narrowModulus K))

variable {K} in
/-- On the narrow class group, {name}`narrowHilbertClassArtinEquiv` is the ray-class Artin map of
the narrow modulus. -/
@[simp]
theorem narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup
    (x : RayClassGroup (narrowModulus K)) :
    narrowHilbertClassArtinEquiv K (narrowEquivNarrowClassGroup x) =
      rayClassArtinEquiv (narrowModulus K) x := by
  rw [narrowHilbertClassArtinEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

variable {K} in
/-- The Artin symbol of the narrow class of a fractional ideal {lean}`I` in the narrow Hilbert class
field is the ray-class Artin symbol of {lean}`I` at the narrow modulus. -/
@[simp]
theorem narrowHilbertClassArtinEquiv_mk (I : idealsPrimeTo (narrowModulus K)) :
    narrowHilbertClassArtinEquiv K (NarrowClassGroup.mk (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) =
      rayClassArtinEquiv (narrowModulus K) (rayClassMk (narrowModulus K) I) := by
  rw [← narrowEquivNarrowClassGroup_rayClassMk,
    narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup]

variable {K} in
/-- The inverse of {name}`narrowHilbertClassArtinEquiv` is the inverse of the ray-class Artin
isomorphism at the narrow modulus, followed by {name}`narrowEquivNarrowClassGroup`. -/
@[simp]
theorem narrowHilbertClassArtinEquiv_symm_apply (σ : Gal(narrowHilbertClassField K/K)) :
    (narrowHilbertClassArtinEquiv K).symm σ =
      narrowEquivNarrowClassGroup ((rayClassArtinEquiv (narrowModulus K)).symm σ) :=
  (rfl)

variable {K} in
/-- *The splitting law for the narrow Hilbert class field*: the Artin symbol of the narrow class of
a nonzero ideal {lean}`I` of {lean}`𝓞 K` is an arithmetic Frobenius at every prime of the narrow
Hilbert class field above {lean}`I` (such a prime exists only when {lean}`I` is prime). -/
theorem isArithFrobAt_narrowHilbertClassArtinEquiv_mk0 (I : (Ideal (𝓞 K))⁰)
    (Q : Ideal (𝓞 (narrowHilbertClassField K))) [Q.IsPrime] [Q.LiesOver (I : Ideal (𝓞 K))] :
    IsArithFrobAt (𝓞 K) (narrowHilbertClassArtinEquiv K (NarrowClassGroup.mk0 I)) Q := by
  -- The narrow modulus has no finite part, so every nonzero ideal is prime to it.
  have hJ : (I : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo (narrowModulus K) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff, narrowModulus_support]
    exact ⟨nonZeroDivisors.coe_ne_zero I, by simp⟩
  let J : integralIdealsPrimeTo (narrowModulus K) := ⟨I, hJ⟩
  have hclass : NarrowClassGroup.mk0 I =
      narrowEquivNarrowClassGroup (idealClass (narrowModulus K) J) := by
    rw [idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk, ← NarrowClassGroup.mk_mk0]
    exact congrArg NarrowClassGroup.mk (Units.ext (by
      rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]))
  -- The ideal underlying `J = ⟨I, hJ⟩` is that of `I` by definition.
  have : Q.LiesOver (J : Ideal (𝓞 K)) := ‹_›
  rw [hclass, narrowHilbertClassArtinEquiv_narrowEquivNarrowClassGroup, rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ J Q

/-- *The degree of the narrow Hilbert class field is the order of the narrow class group.* -/
@[simp high]
theorem finrank_narrowHilbertClassField :
    Module.finrank K (narrowHilbertClassField K) = Nat.card (NarrowClassGroup K) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (narrowHilbertClassArtinEquiv K).toEquiv]

/-! ### The Hilbert class fields are the maximal unramified abelian extensions -/

/-- *The Hilbert class field is unramified at every finite prime*: every prime of the Hilbert
class field of {lean}`K` is unramified over {lean}`𝓞 K`. -/
theorem isUnramifiedAt_hilbertClassField (w : HeightOneSpectrum (𝓞 (hilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassField _)).1 w

/-- *The Hilbert class field is unramified at the infinite places*: every real place of {lean}`K`
stays real in the Hilbert class field. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassField :
    IsUnramifiedAtInfinitePlaces K (hilbertClassField K) :=
  (isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassField _)).2

variable {K} in
/-- *The Hilbert class field is the maximal unramified abelian extension*: a finite abelian
extension $`L/K` of number fields, embedded in $`K^s` by {lean}`ι`, lies in the Hilbert class field
of {lean}`K` exactly when it is unramified at every finite prime and at every infinite place. -/
theorem fieldRange_le_hilbertClassField_iff (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange ≤ hilbertClassField K ↔
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L := by
  rw [← isAdmissibleModulus_iff_le_rayClassField, isAdmissibleModulus_one_iff]

variable {K} in
omit [NumberField L] in
/-- An everywhere-unramified abelian extension whose degree equals the class number is the
Hilbert class field, for every embedding into the separable closure of the base. -/
theorem fieldRange_eq_hilbertClassField_of_unramified_of_finrank_eq_classNumber
    (ι : L →ₐ[K] SeparableClosure K)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hinf : IsUnramifiedAtInfinitePlaces K L) (hdeg : Module.finrank K L = classNumber K) :
    ι.fieldRange = hilbertClassField K := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (hdeg ▸ NumberField.classNumber_pos K)
  have : NumberField L := NumberField.of_module_finite K L
  refine ι.fieldRange_eq_rayClassField_of_isAdmissibleModulus_of_finrank_eq_card
    (isAdmissibleModulus_one_iff.2 ⟨hfin, hinf⟩) ?_
  rw [hdeg, ← finrank_hilbertClassField, finrank_rayClassField]

/-- *The narrow Hilbert class field is unramified at every finite prime*: every prime of the
narrow Hilbert class field of {lean}`K` is unramified over {lean}`𝓞 K`. -/
theorem isUnramifiedAt_narrowHilbertClassField
    (w : HeightOneSpectrum (𝓞 (narrowHilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isAdmissibleModulus_narrowModulus_iff.1 (isAdmissibleModulus_rayClassField _) w

variable {K} in
/-- *The narrow Hilbert class field is the maximal abelian extension unramified at the finite
primes*: a finite abelian extension $`L/K` of number fields, embedded in $`K^s` by {lean}`ι`, lies
in the narrow Hilbert class field of {lean}`K` exactly when it is unramified at every finite prime.
The real places of {lean}`K` may ramify. -/
theorem fieldRange_le_narrowHilbertClassField_iff (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange ≤ narrowHilbertClassField K ↔
      ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  rw [← isAdmissibleModulus_iff_le_rayClassField, isAdmissibleModulus_narrowModulus_iff]

variable {K} in
omit [NumberField L] in
/-- An abelian extension unramified at every finite prime whose degree equals the narrow class
number is the narrow Hilbert class field, for every embedding into the separable closure. -/
theorem _root_.AlgHom.fieldRange_eq_narrowHilbertClassField_of_unramified_of_finrank_eq_card
    (ι : L →ₐ[K] SeparableClosure K)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hdeg : Module.finrank K L = Nat.card (NarrowClassGroup K)) :
    ι.fieldRange = narrowHilbertClassField K := by
  have : Module.Finite K L := Module.finite_of_finrank_pos <| by
    rw [hdeg, ← finrank_narrowHilbertClassField]
    exact Module.finrank_pos
  have : NumberField L := NumberField.of_module_finite K L
  refine ι.fieldRange_eq_rayClassField_of_isAdmissibleModulus_of_finrank_eq_card
    (isAdmissibleModulus_narrowModulus_iff.2 hfin) ?_
  rw [hdeg, ← finrank_narrowHilbertClassField, finrank_rayClassField]

/-- *The narrow and ordinary Hilbert class fields coincide exactly when the narrow Hilbert class
field is unramified at the infinite places.* The Hilbert class field always lies in the narrow
one, and the narrow one lies in the Hilbert class field once no real place ramifies in it. -/
theorem narrowHilbertClassField_eq_hilbertClassField_iff :
    narrowHilbertClassField K = hilbertClassField K ↔
      IsUnramifiedAtInfinitePlaces K (narrowHilbertClassField K) := by
  refine ⟨fun h ↦ h ▸ inferInstance, fun h ↦ le_antisymm ?_
    (hilbertClassField_le_narrowHilbertClassField K)⟩
  simpa only [IntermediateField.fieldRange_val] using
    (fieldRange_le_hilbertClassField_iff (narrowHilbertClassField K).val).2
      ⟨isUnramifiedAt_narrowHilbertClassField K, h⟩

end

/-! ### Relative ray class fields in the separable closure of the base -/

section RelativeClassFields

variable (K : Type) [Field K]
  {L : Type} [Field L] [NumberField L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (𝔪 : Modulus L)

/-- *The ray class field of a modulus {lean}`𝔪` of {lean}`L`, realized in
{lean}`SeparableClosure K`*: the normal closure over {lean}`L` of {lean}`rayClassField 𝔪` inside
{lean}`SeparableClosure K`, viewed as an intermediate field over {lean}`K`. Because
{lean}`rayClassField 𝔪` is normal over {lean}`L`, every {lean}`L`-embedding of
{lean}`rayClassField 𝔪` into {lean}`SeparableClosure K` has this field as its image
({forward}`rayClassFieldOver_eq_fieldRange`). -/
def rayClassFieldOver : IntermediateField K (SeparableClosure K) :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).restrictScalars K

/-- Every {lean}`L`-embedding of {lean}`rayClassField 𝔪` into {lean}`SeparableClosure K` has image
{lean}`rayClassFieldOver K 𝔪`. -/
theorem rayClassFieldOver_eq_fieldRange (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K) :
    rayClassFieldOver K 𝔪 = ι.fieldRange.restrictScalars K :=
  congrArg (IntermediateField.restrictScalars K) (IntermediateField.normalClosure_eq_fieldRange ι)

/-- Over the base field {lean}`K` itself, {lean}`rayClassFieldOver K 𝔪` is {lean}`rayClassField 𝔪`.
-/
@[simp]
theorem rayClassFieldOver_self {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayClassFieldOver K 𝔪 = rayClassField 𝔪 := by
  rw [rayClassFieldOver_eq_fieldRange K 𝔪 (rayClassField 𝔪).val, IntermediateField.fieldRange_val,
    IntermediateField.restrictScalars_self]

/-- The image of {lean}`L` in {lean}`SeparableClosure K` lies inside {lean}`rayClassFieldOver K 𝔪`.
-/
theorem algebraMap_mem_rayClassFieldOver (a : L) :
    algebraMap L (SeparableClosure K) a ∈ rayClassFieldOver K 𝔪 :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).algebraMap_mem a

/-- When {lean}`E` is an intermediate field of {lean}`SeparableClosure K` over {lean}`K`, {lean}`E`
lies inside {lean}`rayClassFieldOver K 𝔪` for every modulus {lean}`𝔪` of {lean}`E`. -/
theorem le_rayClassFieldOver {K : Type} [Field K]
    (E : IntermediateField K (SeparableClosure K)) [NumberField E] (𝔪 : Modulus E) :
    E ≤ rayClassFieldOver K 𝔪 :=
  fun x hx ↦ algebraMap_mem_rayClassFieldOver K 𝔪 ⟨x, hx⟩

/-- Canonical {lean}`K`-algebra homomorphism {lean}`L →ₐ[K] rayClassFieldOver K 𝔪`. -/
def toRayClassFieldOver : L →ₐ[K] rayClassFieldOver K 𝔪 :=
  (IsScalarTower.toAlgHom K L (SeparableClosure K)).codRestrict
    (rayClassFieldOver K 𝔪).toSubalgebra (algebraMap_mem_rayClassFieldOver K 𝔪)

/-- In {lean}`SeparableClosure K`, {lean}`toRayClassFieldOver K 𝔪` is
{lean}`algebraMap L (SeparableClosure K)`. -/
@[simp]
theorem coe_toRayClassFieldOver_apply (a : L) :
    (toRayClassFieldOver K 𝔪 a : SeparableClosure K) = algebraMap L (SeparableClosure K) a :=
  (rfl)

/-- Canonical {lean}`L`-algebra structure on {lean}`rayClassFieldOver K 𝔪`, induced by
{lean}`toRayClassFieldOver K 𝔪`. Activate this as a local instance together with
{forward}`isScalarTower_left_rayClassFieldOver` and {forward}`isScalarTower_right_rayClassFieldOver`
when no compatible {lean}`Algebra L (rayClassFieldOver K 𝔪)` instance is already in scope (it is not
a global instance because for $`L = K` it would compete with {name}`IntermediateField.algebra'`). -/
@[instance_reducible]
def algebraRayClassFieldOver : Algebra L (rayClassFieldOver K 𝔪) :=
  (toRayClassFieldOver K 𝔪).toRingHom.toAlgebra

section
attribute [local instance] algebraRayClassFieldOver

/-- {lean}`K → L → rayClassFieldOver K 𝔪` is a scalar tower for
{lean}`algebraRayClassFieldOver K 𝔪`. -/
theorem isScalarTower_left_rayClassFieldOver :
    IsScalarTower K L (rayClassFieldOver K 𝔪) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
    (IntermediateField.coe_algebraMap_apply _ x).trans
      (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x)

/-- {lean}`L → rayClassFieldOver K 𝔪 → SeparableClosure K` is a scalar tower for
{lean}`algebraRayClassFieldOver K 𝔪`. -/
theorem isScalarTower_right_rayClassFieldOver :
    IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (IntermediateField.algebraMap_apply _ (toRayClassFieldOver K 𝔪 x)).symm

end

/-- Any {lean}`L`-embedding {lean}`ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K` restricts to an
{lean}`L`-algebra isomorphism {lean}`rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪`, for any
compatible {lean}`L`-algebra structure on {lean}`rayClassFieldOver K 𝔪`. -/
def rayClassFieldOverEquivOfAlgHom (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪 :=
  AlgEquiv.ofCommutes
    (e := ι.equivFieldRange.toRingEquiv.trans <|
      (IntermediateField.restrictScalarsAlgEquiv K ι.fieldRange).symm.toRingEquiv.trans
        (IntermediateField.equivOfEq (rayClassFieldOver_eq_fieldRange K 𝔪 ι).symm).toRingEquiv)
    fun a ↦ Subtype.ext <| by
      simp [← IntermediateField.algebraMap_apply (rayClassFieldOver K 𝔪),
        ← IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K)]

/-- In {lean}`SeparableClosure K`, {lean}`rayClassFieldOverEquivOfAlgHom K 𝔪 ι` acts as {lean}`ι`.
-/
@[simp]
theorem coe_rayClassFieldOverEquivOfAlgHom_apply (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] (x : rayClassField 𝔪) :
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι x : SeparableClosure K) = ι x := by
  simp [rayClassFieldOverEquivOfAlgHom]

/-- {lean}`rayClassFieldOver K 𝔪` is {lean}`L`-isomorphic to {lean}`rayClassField 𝔪`. -/
theorem nonempty_algEquiv_rayClassFieldOver [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    Nonempty (rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪) :=
  ⟨rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift⟩

/-- {lean}`rayClassFieldOver K 𝔪` is an abelian Galois extension of {lean}`L`. -/
instance isAbelianGalois_rayClassFieldOver [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAbelianGalois L (rayClassFieldOver K 𝔪) :=
  IsAbelianGalois.of_algHom (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm.toAlgHom

/-- {lean}`rayClassFieldOver K 𝔪` is a number field. -/
instance numberField_rayClassFieldOver : NumberField (rayClassFieldOver K 𝔪) :=
  have : NumberField (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)) :=
    .of_module_finite L _
  .of_ringEquiv _ _ (IntermediateField.restrictScalarsAlgEquiv K _).symm.toRingEquiv

/-- {lean}`rayClassFieldOver K 𝔪` is finite-dimensional over {lean}`K`. -/
instance finiteDimensional_rayClassFieldOver :
    FiniteDimensional K (rayClassFieldOver K 𝔪) := by
  have := (algebraMap K L).charZero
  exact Module.Finite.of_restrictScalars_finite ℚ K (rayClassFieldOver K 𝔪)

/-- {lean}`rayClassFieldOver K 𝔪` is the fraction field of its ring of integers. Instance search
does not find this within its heartbeat budget, so it is stated directly. -/
instance isFractionRing_rayClassFieldOver :
    IsFractionRing (𝓞 (rayClassFieldOver K 𝔪)) (rayClassFieldOver K 𝔪) :=
  NumberField.RingOfIntegers.instIsFractionRingOfIsAlgebraicRat

/-- *The norm group of {lean}`rayClassFieldOver K 𝔪` over {lean}`L` is {lean}`raySubgroup 𝔪`.* -/
@[simp]
theorem range_ideleClassNormMap_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    (ideleClassNormMap L (rayClassFieldOver K 𝔪) :
        IdeleClassGroup (𝓞 (rayClassFieldOver K 𝔪)) (rayClassFieldOver K 𝔪) →*
          IdeleClassGroup (𝓞 L) L).range = raySubgroup 𝔪 :=
  (range_ideleClassNormMap_eq_of_algEquiv
    (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm).trans
    (range_ideleClassNormMap_rayClassField 𝔪)

/-- A modulus {lean}`𝔪` of {lean}`L` is admissible for {lean}`rayClassFieldOver K 𝔪` over {lean}`L`.
-/
@[simp]
theorem isAdmissibleModulus_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAdmissibleModulus L (rayClassFieldOver K 𝔪) 𝔪 :=
  isAdmissibleModulus_iff.2 (range_ideleClassNormMap_rayClassFieldOver K 𝔪).ge

/-- *The degree of {lean}`rayClassFieldOver K 𝔪` over {lean}`L` is the order of
{lean}`RayClassGroup 𝔪`.* -/
@[simp]
theorem finrank_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    Module.finrank L (rayClassFieldOver K 𝔪) = Nat.card (RayClassGroup 𝔪) :=
  (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm.toLinearEquiv.finrank_eq.trans
    (finrank_rayClassField 𝔪)

/-- An {lean}`L`-algebra isomorphism {lean}`e : SeparableClosure K ≃ₐ[L] SeparableClosure L`
identifies {lean}`rayClassFieldOver K 𝔪` with {lean}`(rayClassField 𝔪).map e.symm.toAlgHom`. -/
private theorem rayClassFieldOver_eq_map
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    rayClassFieldOver K 𝔪 = ((rayClassField 𝔪).map e.symm.toAlgHom).restrictScalars K := by
  rw [rayClassFieldOver_eq_fieldRange K 𝔪 (e.symm.toAlgHom.comp (rayClassField 𝔪).val),
    IntermediateField.fieldRange_comp_val]

private theorem restrictScalars_le_rayClassFieldOver_iff
    (F : IntermediateField L (SeparableClosure K))
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    F.restrictScalars K ≤ rayClassFieldOver K 𝔪 ↔ F.map e.toAlgHom ≤ rayClassField 𝔪 := by
  rw [rayClassFieldOver_eq_map K 𝔪 e, IntermediateField.restrictScalars_le_iff K]
  exact ⟨fun h ↦ (IntermediateField.map_mono e.toAlgHom h).trans_eq
      (IntermediateField.map_map_symm e (rayClassField 𝔪)),
    fun h ↦ (IntermediateField.map_symm_map e F).symm.trans_le
      (IntermediateField.map_mono e.symm.toAlgHom h)⟩

private theorem rayClassFieldOver_le_restrictScalars_iff
    (F : IntermediateField L (SeparableClosure K))
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    rayClassFieldOver K 𝔪 ≤ F.restrictScalars K ↔ rayClassField 𝔪 ≤ F.map e.toAlgHom := by
  rw [rayClassFieldOver_eq_map K 𝔪 e, IntermediateField.restrictScalars_le_iff K]
  exact ⟨fun h ↦ (IntermediateField.map_map_symm e (rayClassField 𝔪)).symm.trans_le
      (IntermediateField.map_mono e.toAlgHom h),
    fun h ↦ (IntermediateField.map_mono e.symm.toAlgHom h).trans_eq
      (IntermediateField.map_symm_map e F)⟩

/-- *Universal property of {lean}`rayClassFieldOver K 𝔪`*: for a finite abelian extension $`M/L` and
any {lean}`L`-embedding {lean}`ι : M →ₐ[L] SeparableClosure K`, {lean}`𝔪` is admissible for $`M/L`
if and only if the image of {lean}`ι` lies in {lean}`rayClassFieldOver K 𝔪`. -/
theorem isAdmissibleModulus_iff_le_rayClassFieldOver
    {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
    (ι : M →ₐ[L] SeparableClosure K) :
    IsAdmissibleModulus L M 𝔪 ↔ ι.fieldRange.restrictScalars K ≤ rayClassFieldOver K 𝔪 := by
  have := TauCeti.isSepClosure_tower_top K L (SeparableClosure K)
  let e := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  have hrange : (e.toAlgHom.comp ι).fieldRange = ι.fieldRange.map e.toAlgHom := by ext; simp
  rw [isAdmissibleModulus_iff_le_rayClassField 𝔪 (e.toAlgHom.comp ι), hrange,
    restrictScalars_le_rayClassFieldOver_iff K 𝔪 _ e]

/-- *Norm-group characterization of {lean}`rayClassFieldOver K 𝔪`*: a finite abelian extension
$`M/L` embedded in {lean}`SeparableClosure K` by {lean}`ι` has image {lean}`rayClassFieldOver K 𝔪`
if and only if its idele-class norm group over {lean}`L` is {lean}`raySubgroup 𝔪`. -/
theorem fieldRange_eq_rayClassFieldOver_iff
    {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
    (ι : M →ₐ[L] SeparableClosure K) :
    ι.fieldRange.restrictScalars K = rayClassFieldOver K 𝔪 ↔
      (ideleClassNormMap L M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 L) L).range =
        raySubgroup 𝔪 := by
  have := TauCeti.isSepClosure_tower_top K L (SeparableClosure K)
  let e := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  have hrange : (e.toAlgHom.comp ι).fieldRange = ι.fieldRange.map e.toAlgHom := by ext; simp
  rw [← fieldRange_eq_rayClassField_iff 𝔪 (e.toAlgHom.comp ι), hrange, le_antisymm_iff,
    le_antisymm_iff, restrictScalars_le_rayClassFieldOver_iff K 𝔪 _ e,
    rayClassFieldOver_le_restrictScalars_iff K 𝔪 _ e]

variable {K 𝔪} in
/-- *Inclusions of relative ray class fields are inclusions of ray subgroups, reversed.* -/
theorem rayClassFieldOver_le_rayClassFieldOver_iff {𝔫 : Modulus L} :
    rayClassFieldOver K 𝔪 ≤ rayClassFieldOver K 𝔫 ↔ raySubgroup 𝔫 ≤ raySubgroup 𝔪 := by
  have := TauCeti.isSepClosure_tower_top K L (SeparableClosure K)
  let e := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  rw [rayClassFieldOver_eq_map K 𝔪 e, restrictScalars_le_rayClassFieldOver_iff K 𝔫 _ e,
    IntermediateField.map_map_symm e (rayClassField 𝔪), rayClassField_le_rayClassField_iff]

variable {K 𝔪} in
/-- *Relative ray class fields grow with the modulus*: if $`\mathfrak{m} \mid \mathfrak{n}`, then
{lean}`rayClassFieldOver K 𝔪 ≤ rayClassFieldOver K 𝔫`. -/
theorem rayClassFieldOver_mono {𝔫 : Modulus L} (h : 𝔪 ∣ 𝔫) :
    rayClassFieldOver K 𝔪 ≤ rayClassFieldOver K 𝔫 :=
  rayClassFieldOver_le_rayClassFieldOver_iff.2 (raySubgroup_antitone h)

/-- Every prime {lean}`w` of {lean}`rayClassFieldOver K 𝔪` lying over a prime of {lean}`𝓞 L` outside
{lean}`𝔪.support` is unramified over {lean}`𝓞 L`. -/
theorem isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (rayClassFieldOver K 𝔪))}
    (hw : w.under (𝓞 L) ∉ 𝔪.support) :
    Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal :=
  (isAdmissibleModulus_rayClassFieldOver K 𝔪).isUnramifiedAt_of_notMem_support hw w

/-- If {lean}`w` is a prime of {lean}`rayClassFieldOver K 𝔪` whose restriction {lean}`w.under (𝓞 L)`
avoids {lean}`𝔪.support` and is unramified over {lean}`𝓞 K`, then {lean}`w` is unramified over
{lean}`𝓞 K`. -/
theorem isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (rayClassFieldOver K 𝔪))}
    (hw : w.under (𝓞 L) ∉ 𝔪.support)
    (hL : Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 L)).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have : IsScalarTower K L (rayClassFieldOver K 𝔪) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
      (IntermediateField.coe_algebraMap_apply _ x).trans <|
        (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x).trans <|
          (IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K) _).trans
            (IntermediateField.algebraMap_apply _ _)
  have : Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal :=
    isUnramifiedAt_rayClassFieldOver_tower_top_of_notMem_support K 𝔪 hw
  exact Algebra.IsUnramifiedAt.comp (w.under (𝓞 L)).asIdeal w.asIdeal

/-- For $`L/K` Galois and $`\sigma \in \operatorname{Gal}(K^s/K)`, the image of
{lean}`rayClassFieldOver K 𝔪` under {lean}`σ` carries a compatible {lean}`L`-algebra structure and
is isomorphic to {lean}`rayClassField 𝔪` compatibly with {lean}`σ`'s restriction to {lean}`L`. -/
private theorem exists_ringEquiv_map_rayClassFieldOver [IsGalois K L]
    (σ : Gal(SeparableClosure K/K)) :
    ∃ (_ : Algebra L ((rayClassFieldOver K 𝔪).map
        (σ : SeparableClosure K →ₐ[K] SeparableClosure K))),
      ∃ (_ : IsScalarTower L
          ((rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K))
          (SeparableClosure K)),
        ∃ g : rayClassField 𝔪 ≃+*
            (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K),
          (algebraMap L
              ((rayClassFieldOver K 𝔪).map
                (σ : SeparableClosure K →ₐ[K] SeparableClosure K))).comp
            ((σ.restrictNormal L).toRingEquiv : L →+* L) =
            (g : rayClassField 𝔪 →+* _).comp (algebraMap L (rayClassField 𝔪)) := by
  let _ := algebraRayClassFieldOver K 𝔪
  have := isScalarTower_right_rayClassFieldOver K 𝔪
  let H := rayClassFieldOver K 𝔪
  let Hσ := H.map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
  have hmem (a : L) : algebraMap L (SeparableClosure K) a ∈ Hσ := by
    let b := (σ.restrictNormal L).symm a
    have hσb : (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
        (algebraMap L (SeparableClosure K) b) ∈ Hσ :=
      (H.map_mem_map _).mpr (algebraMap_mem_rayClassFieldOver K 𝔪 b)
    rwa [AlgEquiv.coe_toAlgHom, ← AlgEquiv.restrictNormal_commutes σ L b,
      AlgEquiv.apply_symm_apply] at hσb
  let φL : L →+* Hσ := (algebraMap L (SeparableClosure K)).codRestrict Hσ hmem
  let instAlg : Algebra L Hσ := φL.toAlgebra
  have instTower : IsScalarTower L Hσ (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.algebraMap_apply Hσ (φL x)).trans
        (RingHom.codRestrict_apply _ Hσ hmem x)).symm
  let ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K := IsSepClosed.lift
  let g : rayClassField 𝔪 ≃+* Hσ :=
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι).toRingEquiv.trans
      (H.equivMap (σ : SeparableClosure K →ₐ[K] SeparableClosure K)).toRingEquiv
  refine ⟨instAlg, instTower, g, RingHom.ext fun a ↦ Subtype.ext ?_⟩
  have hEq : ((algebraMap L Hσ (σ.restrictNormal L a) : Hσ) : SeparableClosure K) =
      σ ((algebraMap L H a : H) : SeparableClosure K) :=
    ((IntermediateField.algebraMap_apply Hσ _).symm.trans <|
      (IsScalarTower.algebraMap_apply L Hσ (SeparableClosure K) _).symm.trans
        (AlgEquiv.restrictNormal_commutes σ L a)).trans <|
      congrArg σ <|
        (IsScalarTower.algebraMap_apply L H (SeparableClosure K) a).trans
          (IntermediateField.algebraMap_apply H _)
  simpa [g] using hEq

/-- If $`L/K` is Galois and {lean}`𝔪` remains admissible for every finite abelian extension $`M/L`
linked to {lean}`rayClassField 𝔪` over {lean}`L` by a {lean}`K`-algebra automorphism of {lean}`L`,
then {lean}`rayClassFieldOver K 𝔪` is Galois over {lean}`K`. -/
theorem isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus [IsGalois K L]
    (hadm : ∀ {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
      (f : Gal(L/K)) (g : rayClassField 𝔪 ≃+* M),
      (algebraMap L M).comp (f.toRingEquiv : L →+* L) =
        (g : rayClassField 𝔪 →+* M).comp (algebraMap L (rayClassField 𝔪)) →
      IsAdmissibleModulus L M 𝔪) :
    IsGalois K (rayClassFieldOver K 𝔪) := by
  have : Normal K (rayClassFieldOver K 𝔪) := by
    refine IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ ?_
    obtain ⟨instAlg, instTower, g, hcomp⟩ := exists_ringEquiv_map_rayClassFieldOver K 𝔪 σ
    let Hσ := (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
    have : NumberField Hσ := .of_ringEquiv _ _ g
    have : IsAbelianGalois L Hσ :=
      IsAbelianGalois.of_equiv_equiv (σ.restrictNormal L).toRingEquiv g hcomp
    have hle := (isAdmissibleModulus_iff_le_rayClassFieldOver K 𝔪
      (IsScalarTower.toAlgHom L Hσ (SeparableClosure K))).mp
        (hadm (σ.restrictNormal L) g hcomp)
    intro x hx
    exact hle ⟨⟨x, hx⟩, IntermediateField.algebraMap_apply Hσ ⟨x, hx⟩⟩
  exact {}

end RelativeClassFields

end TauCeti.ClassFieldTheory
