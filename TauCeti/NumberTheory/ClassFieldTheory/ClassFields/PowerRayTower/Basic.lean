/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.FieldTheory.Galois.DirectedComposita
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The ray class field of modulus $`p^{\infty} \mathfrak{f}` and its Galois group

Let $`K` be a number field, $`p` a nonzero natural number and $`\mathfrak{f}` a modulus of $`K`. The
ray class fields $`K(p^n \mathfrak{f})` of the moduli $`p^n \mathfrak{f}`
({forward}`TauCeti.ClassFieldTheory.rayTowerModulus`) increase with $`n`, and their union is the ray
class field of modulus $`p^{\infty} \mathfrak{f}`,
$`K(p^{\infty} \mathfrak{f}) = \bigcup_n K(p^n \mathfrak{f})`
({forward}`TauCeti.ClassFieldTheory.rayTowerField`), an abelian extension of $`K`. For an imaginary
quadratic field $`K` and a prime $`p` this is the two-variable ray tower over $`K` along which the
Iwasawa theory of CM forms takes place, and its Galois group is the CM ray group
$`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)`.

The Artin maps of the ray class fields $`K(p^n \mathfrak{f})` identify that Galois group with the
inverse limit $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}` of the ray class groups along the
transition maps {name (full := TauCeti.GlobalNumberFields.classMap)}`classMap`
({forward}`TauCeti.ClassFieldTheory.rayTowerArtinEquiv`): the restriction of the automorphism
attached to a compatible family $`(x_n)` to $`K(p^n \mathfrak{f})` is the Artin symbol of $`x_n`.
For $`\mathfrak{f} \mid \mathfrak{f}'` the field $`K(p^{\infty} \mathfrak{f})` lies in
$`K(p^{\infty} \mathfrak{f}')`, restriction
$`\operatorname{Gal}(K(p^{\infty} \mathfrak{f}')/K) \to \operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)`
is surjective, and under the Artin identifications it is the coordinatewise transition map of ray
class groups.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.rayTowerModulus` p 𝔣 n: the modulus $`p^n \mathfrak{f}`.
* {forward}`TauCeti.ClassFieldTheory.rayTowerField` p 𝔣: the ray class field
  $`K(p^{\infty} \mathfrak{f})`.
* {forward}`TauCeti.ClassFieldTheory.rayTowerClassGroupTower` p 𝔣: the tower of ray class groups
  $`\operatorname{Cl}_{p^n \mathfrak{f}}` along
  {name (full := TauCeti.GlobalNumberFields.classMap)}`classMap`, whose
  {name}`TauCeti.GroupTower.lim` is the inverse limit
  $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}`.
* {forward}`TauCeti.ClassFieldTheory.rayTowerArtinEquiv` p 𝔣: the Artin isomorphism
  $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}} \simeq_{*} \operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)`.
* {forward}`TauCeti.ClassFieldTheory.rayTowerClassGroupTowerHom` h: for
  $`h : \mathfrak{f} \mid \mathfrak{f}'`, the morphism of towers given by
  {name (full := TauCeti.GlobalNumberFields.classMap)}`classMap` at every level, whose
  {name}`TauCeti.GroupTower.Hom.limMap` is the transition map a monoid homomorphism from
  $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}'}` to $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.mem_rayTowerField_iff`: $`K(p^{\infty} \mathfrak{f})` is the
  union of the $`K(p^n \mathfrak{f})`.
* {forward}`TauCeti.ClassFieldTheory.isAbelianGalois_rayTowerField`: $`K(p^{\infty} \mathfrak{f})`
  is abelian over $`K`.
* {forward}`TauCeti.ClassFieldTheory.hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField`: the
  kernels of restriction to the $`K(p^n \mathfrak{f})` form a basis of neighbourhoods of the
  identity, so that the Krull topology of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is the
  inverse-limit topology.
* {forward}`TauCeti.ClassFieldTheory.isOpen_ker_restrictNormalHom_rayTowerField`,
  {forward}`TauCeti.ClassFieldTheory.compactSpace_ker_restrictNormalHom_rayTowerField` and
  {forward}`TauCeti.ClassFieldTheory.antitone_ker_restrictNormalHom_rayTowerField`: these kernels
  are open, compact subgroups, decreasing in $`n`.
* {forward}`TauCeti.ClassFieldTheory.restrictNormalHom_rayTowerArtinEquiv`: the restriction of
  {forward}`TauCeti.ClassFieldTheory.rayTowerArtinEquiv` p 𝔣 x to $`K(p^n \mathfrak{f})` is the
  Artin symbol of the $`n`-th coordinate of $`x`.
* {forward}`TauCeti.ClassFieldTheory.restrictNormalHom_inclusion_rayTowerField_surjective` and
  {forward}`TauCeti.ClassFieldTheory.restrictNormalHom_inclusion_rayTowerArtinEquiv`: for
  $`\mathfrak{f} \mid \mathfrak{f}'`, restriction from $`K(p^{\infty} \mathfrak{f}')` to
  $`K(p^{\infty} \mathfrak{f})` is surjective and is the transition map of the inverse limits of ray
  class groups.

## References

* K. Kato, _p-adic Hodge theory and values of zeta functions of modular forms_, Astérisque 295
  (2004), §15.1.
* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §6.
-/

public noncomputable section

open IntermediateField IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-! ### The moduli $`p^n \mathfrak{f}` -/

/-- The modulus $`p^n \mathfrak{f}` of {lean}`K`: the product of the modulus $`(p^n)` with
{lean}`𝔣`. -/
def rayTowerModulus (𝔣 : Modulus K) (n : ℕ) : Modulus K :=
  Modulus.spanNat K (p ^ n) * 𝔣

theorem rayTowerModulus_def (𝔣 : Modulus K) (n : ℕ) :
    rayTowerModulus p 𝔣 n = Modulus.spanNat K (p ^ n) * 𝔣 :=
  (rfl)

/-- The modulus $`p^0 \mathfrak{f}` is {lean}`𝔣`. -/
@[simp]
theorem rayTowerModulus_zero (𝔣 : Modulus K) : rayTowerModulus p 𝔣 0 = 𝔣 := by
  simp [rayTowerModulus_def]

/-- The modulus $`p^{n+1} \mathfrak{f}` is $`(p) \cdot p^n \mathfrak{f}`. -/
theorem rayTowerModulus_succ (𝔣 : Modulus K) (n : ℕ) :
    rayTowerModulus p 𝔣 (n + 1) = Modulus.spanNat K p * rayTowerModulus p 𝔣 n := by
  ext <;> simp [rayTowerModulus_def, pow_succ', ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc]

/-- The modulus $`p^n \mathfrak{f}` has the infinite part of {lean}`𝔣`. -/
@[simp]
theorem rayTowerModulus_infinitePart (𝔣 : Modulus K) (n : ℕ) :
    (rayTowerModulus p 𝔣 n).infinitePart = 𝔣.infinitePart := by
  rw [rayTowerModulus_def, Modulus.mul_infinitePart, Modulus.spanNat_infinitePart]
  -- The product of moduli forms this union with `Classical.decEq`, so we pass that instance.
  exact @Finset.empty_union _ (Classical.decEq _) 𝔣.infinitePart

/-- The exponent of a finite place {lean}`v` in $`p^n \mathfrak{f}` is {lean}`n` times its exponent
in $`(p)` plus its exponent in {lean}`𝔣`. -/
theorem rayTowerModulus_exponent (𝔣 : Modulus K) (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (rayTowerModulus p 𝔣 n).exponent v = n * (Modulus.spanNat K p).exponent v + 𝔣.exponent v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rayTowerModulus_succ, Modulus.exponent_mul, ih]
    ring

/-- $`p^m \mathfrak{f}` divides $`p^n \mathfrak{f}` for $`m \le n`. -/
theorem rayTowerModulus_dvd_rayTowerModulus (𝔣 : Modulus K) {m n : ℕ} (h : m ≤ n) :
    rayTowerModulus p 𝔣 m ∣ rayTowerModulus p 𝔣 n :=
  Modulus.mul_dvd_mul (Modulus.spanNat_dvd_spanNat_iff.mpr (pow_dvd_pow p h))
    (Modulus.dvd_refl 𝔣)

/-- $`p^n \mathfrak{f}` divides $`p^n \mathfrak{f}'` for $`\mathfrak{f} \mid \mathfrak{f}'`. -/
theorem rayTowerModulus_dvd_rayTowerModulus_of_dvd {𝔣 𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') (n : ℕ) :
    rayTowerModulus p 𝔣 n ∣ rayTowerModulus p 𝔣' n :=
  Modulus.mul_dvd_mul (Modulus.dvd_refl _) h

/-! ### The field $`K(p^{\infty} \mathfrak{f})` -/

/-- *The ray class field of modulus $`p^{\infty} \mathfrak{f}`*: the union
$`K(p^{\infty} \mathfrak{f}) = \bigcup_n K(p^n \mathfrak{f})` of the ray class fields of the moduli
$`p^n \mathfrak{f}` ({forward}`mem_rayTowerField_iff`), as an intermediate field of $`K^s / K`. -/
def rayTowerField (𝔣 : Modulus K) : IntermediateField K (SeparableClosure K) :=
  ⨆ n, rayClassField (rayTowerModulus p 𝔣 n)

theorem rayTowerField_def (𝔣 : Modulus K) :
    rayTowerField p 𝔣 = ⨆ n, rayClassField (rayTowerModulus p 𝔣 n) :=
  (rfl)

variable (𝔣 : Modulus K)

/-- The ray class fields $`K(p^n \mathfrak{f})` increase with $`n`. -/
theorem monotone_rayClassField_rayTowerModulus :
    Monotone fun n ↦ rayClassField (rayTowerModulus p 𝔣 n) := fun _ _ h ↦
  rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h)

/-- Each $`K(p^n \mathfrak{f})` lies in $`K(p^{\infty} \mathfrak{f})`. -/
theorem rayClassField_le_rayTowerField (n : ℕ) :
    rayClassField (rayTowerModulus p 𝔣 n) ≤ rayTowerField p 𝔣 :=
  le_iSup (fun n ↦ rayClassField (rayTowerModulus p 𝔣 n)) n

/-- The ray class field of {lean}`𝔣` lies in $`K(p^{\infty} \mathfrak{f})`. -/
theorem rayClassField_le_rayTowerField_self : rayClassField 𝔣 ≤ rayTowerField p 𝔣 := by
  simpa using rayClassField_le_rayTowerField p 𝔣 0

/-- $`K(p^{\infty} \mathfrak{f})` is contained in an intermediate field exactly when every
$`K(p^n \mathfrak{f})` is. -/
theorem rayTowerField_le_iff {E : IntermediateField K (SeparableClosure K)} :
    rayTowerField p 𝔣 ≤ E ↔ ∀ n, rayClassField (rayTowerModulus p 𝔣 n) ≤ E :=
  iSup_le_iff

/-- *$`K(p^{\infty} \mathfrak{f})` is the union of the $`K(p^n \mathfrak{f})`*: an element lies in
it exactly when it lies in some $`K(p^n \mathfrak{f})`. -/
theorem mem_rayTowerField_iff {x : SeparableClosure K} :
    x ∈ rayTowerField p 𝔣 ↔ ∃ n, x ∈ rayClassField (rayTowerModulus p 𝔣 n) :=
  mem_iSup_of_directed (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le

/-- $`K(p^{\infty} \mathfrak{f})` grows with {lean}`𝔣`: if $`\mathfrak{f} \mid \mathfrak{f}'`, then
$`K(p^{\infty} \mathfrak{f}) \le K(p^{\infty} \mathfrak{f}')`. -/
theorem rayTowerField_mono {𝔣 𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    rayTowerField p 𝔣 ≤ rayTowerField p 𝔣' :=
  (rayTowerField_le_iff p 𝔣).mpr fun n ↦
    (rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)).trans
      (rayClassField_le_rayTowerField p 𝔣' n)

/-- *$`K(p^{\infty} \mathfrak{f})` is an abelian extension of {lean}`K`*, as a compositum of abelian
extensions. -/
instance isAbelianGalois_rayTowerField : IsAbelianGalois K (rayTowerField p 𝔣) :=
  isAbelianGalois_iSup _

/-- Two automorphisms of $`K(p^{\infty} \mathfrak{f})` agree once their restrictions to every
$`K(p^n \mathfrak{f})` agree. -/
theorem algEquiv_ext_rayTowerField {σ τ : Gal(rayTowerField p 𝔣/K)}
    (h : ∀ n, (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom τ) :
    σ = τ :=
  restrictNormalHomISupPi_injective _ <| funext fun n ↦
    (restrictNormalHomISupPi_apply _ σ n).trans
      ((h n).trans (restrictNormalHomISupPi_apply _ τ n).symm)

open Topology in
/-- *The profinite topology of $`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)` is the
inverse-limit topology*: the kernels of restriction to the ray class fields $`K(p^n \mathfrak{f})`
form a basis of neighbourhoods of the identity in the Krull topology. -/
theorem hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField :
    (𝓝 (1 : Gal(rayTowerField p 𝔣/K))).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker :
        Set Gal(rayTowerField p 𝔣/K)) :=
  hasBasis_nhds_one_ker_restrictNormalHom_iSup
    (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le

/-- The automorphisms of $`K(p^{\infty} \mathfrak{f})` trivial on $`K(p^m \mathfrak{f})` form an
open subgroup. -/
theorem isOpen_ker_restrictNormalHom_rayTowerField (m : ℕ) :
    IsOpen ((inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :
      Set Gal(rayTowerField p 𝔣/K)) :=
  Subgroup.isOpen_of_mem_nhds _
    ((hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣).mem_of_mem trivial)

/-- The automorphisms of $`K(p^{\infty} \mathfrak{f})` trivial on $`K(p^m \mathfrak{f})` form a
compact group. -/
instance compactSpace_ker_restrictNormalHom_rayTowerField (m : ℕ) :
    CompactSpace (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :=
  isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 m)).isCompact

/-! ### The Artin isomorphism with the inverse limit of ray class groups -/

/-- *The tower of ray class groups*
$`\operatorname{Cl}_{\mathfrak{f}} \leftarrow \operatorname{Cl}_{p \mathfrak{f}} \leftarrow \operatorname{Cl}_{p^2 \mathfrak{f}} \leftarrow \cdots`
along the transition maps {name}`classMap`. Its limit {lean}`(rayTowerClassGroupTower p 𝔣).lim` is
the inverse limit $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}`. -/
def rayTowerClassGroupTower : GroupTower fun n ↦ RayClassGroup (rayTowerModulus p 𝔣 n) :=
  fun n ↦ classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ)

@[simp]
theorem rayTowerClassGroupTower_apply (n : ℕ) (x : RayClassGroup (rayTowerModulus p 𝔣 (n + 1))) :
    rayTowerClassGroupTower p 𝔣 n x =
      classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) x :=
  (rfl)

/-- The coordinates of an element of the inverse limit
$`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}` are compatible along every $`m \le n`, not only along
consecutive indices. -/
theorem classMap_rayTowerClassGroupTower_lim (x : (rayTowerClassGroupTower p 𝔣).lim) {m n : ℕ}
    (h : m ≤ n) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (x.val n) = x.val m := by
  induction n, h using Nat.le_induction with
  | base => exact classMap_refl_apply _ _
  | succ n hmn ih =>
    rw [← ih, ← (rayTowerClassGroupTower p 𝔣).map_coe_succ n x, rayTowerClassGroupTower_apply,
      classMap_classMap]

/-- Restriction from $`K(p^{\infty} \mathfrak{f})` to the ray class fields $`K(p^n \mathfrak{f})`,
read in the ray class groups through the Artin isomorphisms, lands in the inverse limit. Its inverse
is {lean}`rayTowerArtinEquiv p 𝔣`. -/
private def toRayTowerClassGroupLimit :
    Gal(rayTowerField p 𝔣/K) →* (rayTowerClassGroupTower p 𝔣).lim :=
  (rayTowerClassGroupTower p 𝔣).lift
    (fun n ↦ ((rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).symm.toMonoidHom).comp
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom)
    fun n σ ↦ (rayClassArtinEquiv _).injective <| by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rayTowerClassGroupTower_apply]
      rw [← restrictNormalHom_inclusion_rayClassArtinEquiv]
      simp only [MulEquiv.apply_symm_apply, restrictNormalHom_inclusion_restrictNormalHom_inclusion]

private theorem rayClassArtinEquiv_toRayTowerClassGroupLimit (σ : Gal(rayTowerField p 𝔣/K))
    (n : ℕ) :
    rayClassArtinEquiv (rayTowerModulus p 𝔣 n) ((toRayTowerClassGroupLimit p 𝔣 σ).val n) =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ := by
  rw [toRayTowerClassGroupLimit, GroupTower.coe_lift_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

private theorem bijective_toRayTowerClassGroupLimit :
    Function.Bijective (toRayTowerClassGroupLimit p 𝔣) := by
  refine ⟨fun σ τ hστ ↦ algEquiv_ext_rayTowerField p 𝔣 fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [← rayClassArtinEquiv_toRayTowerClassGroupLimit, hστ,
      rayClassArtinEquiv_toRayTowerClassGroupLimit]
  -- The Artin symbols of the coordinates of `x` are compatible automorphisms of the increasing
  -- family `K(pⁿ 𝔣)`, so they glue to an automorphism of the union.
  obtain ⟨σ, hσ⟩ := exists_restrictNormalHomISupPi_eq_of_monotone
    (monotone_rayClassField_rayTowerModulus p 𝔣)
    (σ := fun n ↦ rayClassArtinEquiv _ (x.val n)) fun m n h ↦ by
      rw [restrictNormalHom_inclusion_rayClassArtinEquiv
        (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h), classMap_rayTowerClassGroupTower_lim p 𝔣 x h]
  refine ⟨σ, Subtype.ext (funext fun n ↦ (rayClassArtinEquiv _).injective ?_)⟩
  exact (rayClassArtinEquiv_toRayTowerClassGroupLimit p 𝔣 σ n).trans
    ((restrictNormalHomISupPi_apply _ σ n).symm.trans (congrFun hσ n))

/-- *The Artin isomorphism of the ray class field of modulus $`p^{\infty} \mathfrak{f}`*: the Artin
maps of the ray class fields $`K(p^n \mathfrak{f})` identify the inverse limit
$`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}` of the ray class groups with
$`\operatorname{Gal}(K(p^{\infty} \mathfrak{f})/K)`. The automorphism attached to a compatible
family $`x` restricts on each $`K(p^n \mathfrak{f})` to the Artin symbol of the $`n`-th coordinate
of $`x` ({forward}`restrictNormalHom_rayTowerArtinEquiv`). -/
def rayTowerArtinEquiv : (rayTowerClassGroupTower p 𝔣).lim ≃* Gal(rayTowerField p 𝔣/K) :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).symm

private theorem toRayTowerClassGroupLimit_rayTowerArtinEquiv
    (x : (rayTowerClassGroupTower p 𝔣).lim) :
    toRayTowerClassGroupLimit p 𝔣 (rayTowerArtinEquiv p 𝔣 x) = x :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).apply_symm_apply x

/-- *The Artin isomorphism on restrictions*: the restriction of {lean}`rayTowerArtinEquiv p 𝔣 x` to
$`K(p^n \mathfrak{f})` is $`\operatorname{rayClassArtinEquiv}(p^n(\mathfrak{f}), x_n)`. -/
@[simp]
theorem restrictNormalHom_rayTowerArtinEquiv (x : (rayTowerClassGroupTower p 𝔣).lim) (n : ℕ) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (rayTowerArtinEquiv p 𝔣 x) =
      rayClassArtinEquiv (rayTowerModulus p 𝔣 n) (x.val n) := by
  rw [← rayClassArtinEquiv_toRayTowerClassGroupLimit, toRayTowerClassGroupLimit_rayTowerArtinEquiv]

/-- The {lean}`n`-th coordinate of {lean}`(rayTowerArtinEquiv p 𝔣).symm σ` is the ray class whose
Artin symbol is the restriction of {lean}`σ` to $`K(p^n \mathfrak{f})`. -/
@[simp]
theorem rayTowerArtinEquiv_symm_apply (σ : Gal(rayTowerField p 𝔣/K)) (n : ℕ) :
    ((rayTowerArtinEquiv p 𝔣).symm σ).val n =
      (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).symm
        ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ) := by
  rw [MulEquiv.eq_symm_apply, ← restrictNormalHom_rayTowerArtinEquiv, MulEquiv.apply_symm_apply]

variable {p 𝔣} in
/-- The projections
$`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}} \to \operatorname{Cl}_{p^m \mathfrak{f}}` are
surjective. -/
theorem proj_rayTowerClassGroupTower_surjective (m : ℕ) :
    Function.Surjective ((rayTowerClassGroupTower p 𝔣).proj m) := by
  intro c
  obtain ⟨σ, hσ⟩ := AlgHom.restrictNormalHom_surjective
    (inclusion (rayClassField_le_rayTowerField p 𝔣 m)) (rayClassArtinEquiv _ c)
  refine ⟨(rayTowerArtinEquiv p 𝔣).symm σ, ?_⟩
  rw [GroupTower.proj_apply, rayTowerArtinEquiv_symm_apply, hσ, MulEquiv.symm_apply_apply]

variable {p 𝔣} in
/-- *The Artin isomorphism on kernels.* Under {lean}`rayTowerArtinEquiv p 𝔣`, the kernel of the
projection $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}} \to \operatorname{Cl}_{p^m \mathfrak{f}}`
is the kernel of restriction from $`K(p^{\infty} \mathfrak{f})` to $`K(p^m \mathfrak{f})`. -/
theorem map_ker_proj_rayTowerArtinEquiv (m : ℕ) :
    ((rayTowerClassGroupTower p 𝔣).proj m).ker.map (rayTowerArtinEquiv p 𝔣).toMonoidHom =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  ext σ
  rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, GroupTower.proj_apply,
    rayTowerArtinEquiv_symm_apply, MulEquiv.map_eq_one_iff]

/-- The subgroups of automorphisms of $`K(p^{\infty} \mathfrak{f})` trivial on
$`K(p^m \mathfrak{f})` decrease with $`m`. -/
theorem antitone_ker_restrictNormalHom_rayTowerField :
    Antitone fun m ↦ (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  intro m n hmn
  beta_reduce
  rw [← map_ker_proj_rayTowerArtinEquiv, ← map_ker_proj_rayTowerArtinEquiv]
  refine Subgroup.map_mono fun x hx ↦ ?_
  rw [MonoidHom.mem_ker, GroupTower.proj_apply] at hx ⊢
  rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x hmn, hx, map_one]

/-! ### Changing $`\mathfrak{f}` -/

variable {p 𝔣}

/-- *The morphism of towers of ray class groups* for $`\mathfrak{f} \mid \mathfrak{f}'`: the
transition maps {name}`classMap`, monoid homomorphisms from
$`\operatorname{Cl}_{p^n \mathfrak{f}'}` to $`\operatorname{Cl}_{p^n \mathfrak{f}}`, at every
level. Its
{name}`GroupTower.Hom.limMap` is the transition map a monoid homomorphism from
$`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}'}` to $`\lim_n \operatorname{Cl}_{p^n \mathfrak{f}}` of
the inverse limits. -/
def rayTowerClassGroupTowerHom {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    GroupTower.Hom (rayTowerClassGroupTower p 𝔣') (rayTowerClassGroupTower p 𝔣) where
  app n := classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)
  comm n x := by simp

@[simp]
theorem rayTowerClassGroupTowerHom_app {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') (n : ℕ) :
    (rayTowerClassGroupTowerHom (p := p) h).app n =
      classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n) :=
  (rfl)

/-- *Restriction between the fields $`K(p^{\infty} \mathfrak{f})` is surjective*: for
$`\mathfrak{f} \mid \mathfrak{f}'`, every automorphism of $`K(p^{\infty} \mathfrak{f})` is the
restriction of one of $`K(p^{\infty} \mathfrak{f}')`. -/
theorem restrictNormalHom_inclusion_rayTowerField_surjective {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    Function.Surjective (inclusion (rayTowerField_mono p h)).restrictNormalHom :=
  AlgHom.restrictNormalHom_surjective _

/-- *Restriction between the fields $`K(p^{\infty} \mathfrak{f})` is the transition map of ray class
groups*: for $`\mathfrak{f} \mid \mathfrak{f}'`, restricting {lean}`rayTowerArtinEquiv p 𝔣' x` to
$`K(p^{\infty} \mathfrak{f})` gives the automorphism attached to the image of {lean}`x` under the
transition map {lean}`(rayTowerClassGroupTowerHom (p := p) h).limMap`. -/
@[simp]
theorem restrictNormalHom_inclusion_rayTowerArtinEquiv {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣')
    (x : (rayTowerClassGroupTower p 𝔣').lim) :
    (inclusion (rayTowerField_mono p h)).restrictNormalHom (rayTowerArtinEquiv p 𝔣' x) =
      rayTowerArtinEquiv p 𝔣 ((rayTowerClassGroupTowerHom h).limMap x) := by
  refine algEquiv_ext_rayTowerField p 𝔣 fun n ↦ ?_
  -- Both sides restrict on `K(pⁿ 𝔣)` to the Artin symbol of `classMap xₙ`; on the left, restrict
  -- through `K(pⁿ 𝔣')`.
  have hn : rayClassField (rayTowerModulus p 𝔣 n) ≤ rayClassField (rayTowerModulus p 𝔣' n) :=
    rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)
  rw [restrictNormalHom_inclusion_restrictNormalHom_inclusion, restrictNormalHom_rayTowerArtinEquiv,
    GroupTower.Hom.coe_limMap_apply, rayTowerClassGroupTowerHom_app,
    ← restrictNormalHom_inclusion_rayClassArtinEquiv, ← restrictNormalHom_rayTowerArtinEquiv,
    restrictNormalHom_inclusion_restrictNormalHom_inclusion hn
      (rayClassField_le_rayTowerField p 𝔣' n)]

end TauCeti.ClassFieldTheory
