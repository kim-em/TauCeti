/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.PrimarySubfield
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite
import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.Embeddings
import scripts.DocRoles

set_option doc.verso true

/-!
# Primary layers of ray class fields

For prime $`p`,
{forward (full := TauCeti.ClassFieldTheory.primaryRayClassField)}`primaryRayClassField` gives
Rubin's $`K(q)` at the finite-only modulus of a prime ideal $`q` not dividing $`p`, and $`K(1)` at
the trivial modulus (_Euler Systems_, IV, §1). Using
{forward_lean (ns := TauCeti.ClassFieldTheory)}`primarySubfield`,
{forward (full := TauCeti.ClassFieldTheory.le_primaryRayClassField_iff)}`le_primaryRayClassField_iff`
characterizes the contained subfields by their $`p`-power degree and
{forward (full := TauCeti.ClassFieldTheory.primaryRayClassField_mono)}`primaryRayClassField_mono`
gives inclusions for dividing moduli. Using
{name (full := TauCeti.ClassFieldTheory.finrank_rayClassField)}`finrank_rayClassField`,
{forward (full := TauCeti.ClassFieldTheory.finrank_primaryRayClassField)}`finrank_primaryRayClassField`
computes the degree as the $`\operatorname{ordProj}_p` of the ray class number.
{forward (full := TauCeti.ClassFieldTheory.finrank_primaryRayClassField_primaryRayClassField)}`finrank_primaryRayClassField_primaryRayClassField`
computes the relative degree for dividing moduli from the kernel of
{name (full := TauCeti.GlobalNumberFields.classMap)}`classMap`. For the trivial lower modulus,
{forward (full := TauCeti.ClassFieldTheory.finrank_primaryRayClassField_one_primaryRayClassField)}`finrank_primaryRayClassField_one_primaryRayClassField`
expresses the degree over the primary Hilbert class field using
{name (full := TauCeti.GlobalNumberFields.rayClassToClassGroup)}`rayClassToClassGroup`.

Under ray-class reciprocity,
{forward (full := TauCeti.ClassFieldTheory.ker_rayClassArtinMap_primaryRayClassField)}`ker_rayClassArtinMap_primaryRayClassField`
identifies $`\operatorname{Gal}(K(\mathfrak{m})/K)` with the maximal $`p`-quotient of
$`\operatorname{Cl}_{\mathfrak{m}}`: the kernel of the Artin map is the subgroup of
$`\operatorname{ordProj}_p(\#\operatorname{Cl}_{\mathfrak{m}})`-th powers. Relatively, for
$`h : \mathfrak{m} \mid \mathfrak{n}`,
{forward (full := TauCeti.ClassFieldTheory.kerClassMapPrimaryArtinEquiv)}`kerClassMapPrimaryArtinEquiv`
identifies $`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))` with the maximal $`p`-quotient of
the kernel of $`\operatorname{classMap}(h)`, so
$`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))` is a $`p`-group. For the trivial lower
modulus,
{forward (full := TauCeti.ClassFieldTheory.kerRayClassToClassGroupPrimaryArtinEquiv)}`kerRayClassToClassGroupPrimaryArtinEquiv`
identifies Rubin's $`\Gamma_{\mathfrak{m}} = \operatorname{Gal}(K(\mathfrak{m})/K(1))` with the
maximal $`p`-quotient of the kernel of $`\operatorname{Cl}_{\mathfrak{m}} \to \operatorname{Cl}`.
When $`\mathfrak{m}` has no infinite part, that kernel is the quotient of
$`(\mathcal{O} K / \mathfrak{m})^x` by the global units
({name (full := TauCeti.GlobalNumberFields.residueUnitsQuotientEquivKerRayClassToClassGroup)}`residueUnitsQuotientEquivKerRayClassToClassGroup`).
So for a prime $`\mathfrak{q}` the order of $`\Gamma_{\mathfrak{q}}` divides $`N(\mathfrak{q}) - 1`
({forward (full := TauCeti.ClassFieldTheory.card_gal_primaryRayClassField_one_primaryRayClassField_dvd_absNorm_sub_one)}`card_gal_primaryRayClassField_one_primaryRayClassField_dvd_absNorm_sub_one`);
its cyclicity is
{name (scope := "TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimaryRay.Cyclic")}`TauCeti.ClassFieldTheory.isCyclic_primaryRayClassField_one_primaryRayClassField`
in the Cyclic file of this directory.
-/

public section

open scoped Nat
open NumberField IntermediateField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- The primary subfield of the ray class field of {lean}`𝔪`, viewed in {lean}`SeparableClosure K`.
For prime {lean}`p`, it is the maximal subextension of {lean}`p`-power degree. -/
noncomputable def primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  lift (primarySubfield K (rayClassField 𝔪) p)

/-- The primary ray class field is the lift of the primary subfield of the full ray class field. -/
theorem primaryRayClassField_def (𝔪 : Modulus K) (p : ℕ) :
    primaryRayClassField 𝔪 p =
      lift (primarySubfield K (rayClassField 𝔪) p) := (rfl)

/-- The primary ray class field is contained in the full ray class field. -/
@[simp] theorem primaryRayClassField_le_rayClassField (𝔪 : Modulus K) (p : ℕ) :
    primaryRayClassField 𝔪 p ≤ rayClassField 𝔪 :=
  (primaryRayClassField_def 𝔪 p).symm ▸ lift_le _

/-- The primary ray class field is finite over the base. -/
instance finiteDimensional_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    FiniteDimensional K (primaryRayClassField 𝔪 p) :=
  (primaryRayClassField_def 𝔪 p).symm ▸
    (liftAlgEquiv (primarySubfield K (rayClassField 𝔪) p)).toLinearEquiv.finiteDimensional

/-- The primary ray class field is a number field. -/
instance numberField_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    NumberField (primaryRayClassField 𝔪 p) :=
  NumberField.of_module_finite K _

/-- The primary ray class field is abelian Galois over the base. -/
instance isAbelianGalois_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    IsAbelianGalois K (primaryRayClassField 𝔪 p) :=
  IsAbelianGalois.of_algHom (inclusion (primaryRayClassField_le_rayClassField 𝔪 p))

-- Not a simp lemma: it expands membership into a quantified fixed-point condition.
/-- Membership in the primary ray class field means membership in the full ray class field
and being fixed there by the indicated powers. -/
theorem mem_primaryRayClassField_iff {𝔪 : Modulus K} {p : ℕ} {x : SeparableClosure K} :
    x ∈ primaryRayClassField 𝔪 p ↔ ∃ hx : x ∈ rayClassField 𝔪,
      ∀ σ : Gal(rayClassField 𝔪/K),
        (σ ^ ordProj[p] (Nat.card (RayClassGroup 𝔪))) ⟨x, hx⟩ = ⟨x, hx⟩ := by
  rw [primaryRayClassField_def, ← finrank_rayClassField]
  simp only [← mem_primarySubfield_iff]
  exact ⟨fun h ↦ ⟨lift_le _ h, (mem_lift ⟨x, lift_le _ h⟩).mp h⟩,
    fun ⟨hx, h⟩ ↦ (mem_lift ⟨x, hx⟩).mpr h⟩

-- Not a simp lemma: it expands inclusion into an existential degree condition.
/-- For prime {lean}`p`, the primary ray class field is the largest ray subextension
of {lean}`p`-power degree. -/
theorem le_primaryRayClassField_iff {𝔪 : Modulus K} {p : ℕ} (hp : p.Prime)
    {E : IntermediateField K (SeparableClosure K)} :
    E ≤ primaryRayClassField 𝔪 p ↔ E ≤ rayClassField 𝔪 ∧ ∃ n : ℕ, Module.finrank K E = p ^ n := by
  rw [primaryRayClassField_def, E.le_lift_primarySubfield_iff hp]

/-- Divisibility of moduli gives inclusion of their primary ray class fields. -/
theorem primaryRayClassField_mono {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (p : ℕ) :
    primaryRayClassField 𝔪 p ≤ primaryRayClassField 𝔫 p := by
  simpa only [primaryRayClassField_def] using
    (rayClassField 𝔪).lift_primarySubfield_mono (rayClassField_mono h) p

/-- The degree of the primary ray class field is $`\operatorname{ordProj}_p` of the ray class
number, which is $`1` when {lean}`p` is not prime. -/
theorem finrank_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    Module.finrank K (primaryRayClassField 𝔪 p) = ordProj[p] (Nat.card (RayClassGroup 𝔪)) := by
  rw [primaryRayClassField_def,
    ← (liftAlgEquiv (primarySubfield K (rayClassField 𝔪) p)).toLinearEquiv.finrank_eq,
    finrank_primarySubfield, finrank_rayClassField]

/-- The primary ray class field is bottom exactly when $`\operatorname{ordProj}_p` of the ray class
number is one. -/
@[simp] theorem primaryRayClassField_eq_bot_iff {𝔪 : Modulus K} {p : ℕ} :
    primaryRayClassField 𝔪 p = ⊥ ↔ ordProj[p] (Nat.card (RayClassGroup 𝔪)) = 1 := by
  rw [← finrank_primaryRayClassField, IntermediateField.finrank_eq_one_iff]

/-- For $`h : \mathfrak{m} \mid \mathfrak{n}`, the dimension of the upper primary ray class field
over the lower one is independent of the scalar action. It equals $`\operatorname{ordProj}_p` of the
order of the kernel of {lean}`classMap h` (the {lean}`p`-part when {lean}`p` is prime). -/
theorem finrank_primaryRayClassField_primaryRayClassField {𝔪 𝔫 : Modulus K}
    (h : 𝔪 ∣ 𝔫) (p : ℕ)
    [Module (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)] :
    Module.finrank (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p) =
      ordProj[p] (Nat.card (classMap h).ker) := by
  have hfull := Subgroup.card_ker_mul_card_of_surjective (classMap_surjective h)
  rw [mul_comm] at hfull
  have hprimary := Module.finrank_mul_finrank_of_numberField K
    (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)
  rw [finrank_primaryRayClassField, finrank_primaryRayClassField, ← hfull,
    Nat.ordProj_mul p Nat.card_pos.ne' Nat.card_pos.ne'] at hprimary
  exact Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos _ _) hprimary

/-- The degree of the primary ray class field over the primary Hilbert class field is
$`\operatorname{ordProj}_p` of the order of the kernel of {name}`rayClassToClassGroup` (the
{lean}`p`-part when {lean}`p` is prime). -/
theorem finrank_primaryRayClassField_one_primaryRayClassField (𝔪 : Modulus K) (p : ℕ)
    [Module (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)] :
    Module.finrank (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p) =
      ordProj[p] (Nat.card (rayClassToClassGroup 𝔪).ker) := by
  rw [ker_rayClassToClassGroup_eq_ker_classMap_one_dvd]
  exact finrank_primaryRayClassField_primaryRayClassField (Modulus.one_dvd 𝔪) p

/-- The degree above the primary ray field is prime to {lean}`p`. -/
theorem not_dvd_finrank_primaryRayClassField_rayClassField (𝔪 : Modulus K) {p : ℕ} (hp : p.Prime)
    [Module (primaryRayClassField 𝔪 p) (rayClassField 𝔪)] :
    ¬ p ∣ Module.finrank (primaryRayClassField 𝔪 p) (rayClassField 𝔪) := by
  have hmul := Module.finrank_mul_finrank_of_numberField K
    (primaryRayClassField 𝔪 p) (rayClassField 𝔪)
  rw [finrank_primaryRayClassField, finrank_rayClassField] at hmul
  have hdeg : Module.finrank (primaryRayClassField 𝔪 p) (rayClassField 𝔪) =
      ordCompl[p] (Nat.card (RayClassGroup 𝔪)) :=
    Nat.eq_of_mul_eq_mul_left (Nat.ordProj_pos _ _) <|
      hmul.trans (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  rw [hdeg]
  exact Nat.not_dvd_ordCompl hp Nat.card_pos.ne'

/-! ## Reciprocity for primary ray class fields -/

section Reciprocity

section Absolute

variable (𝔪 : Modulus K) (p : ℕ)

/-- A modulus is admissible for its primary ray class field. -/
@[simp]
theorem isAdmissibleModulus_primaryRayClassField :
    IsAdmissibleModulus K (primaryRayClassField 𝔪 p) 𝔪 :=
  (isAdmissibleModulus_iff_le_rayClassField 𝔪 (primaryRayClassField 𝔪 p).val).2 <| by
    rw [fieldRange_val]
    exact primaryRayClassField_le_rayClassField 𝔪 p

/-- *The primary ray class field realizes the maximal {lean}`p`-quotient of the ray class group*:
the kernel of the ray-class Artin map from $`\operatorname{Cl}_{\mathfrak{m}}` to
$`\operatorname{Gal}(K(\mathfrak{m})/K)` of the primary ray class field is the subgroup of
$`\operatorname{ordProj}_p(\#\operatorname{Cl}_{\mathfrak{m}})`-th powers. -/
theorem ker_rayClassArtinMap_primaryRayClassField :
    (rayClassArtinMap 𝔪 (isAdmissibleModulus_primaryRayClassField 𝔪 p)).ker =
      (powMonoidHom (ordProj[p] (Nat.card (RayClassGroup 𝔪)))).range := by
  refine MonoidHom.ker_eq_range_powMonoidHom_ordProj_of_surjective _
    (rayClassArtinMap_surjective _) ?_
  rw [IsGalois.card_aut_eq_finrank, finrank_primaryRayClassField]

end Absolute

section Relative

variable {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (p : ℕ)
  [Algebra (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)]
  [IsScalarTower K (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)]

/-- For $`h : \mathfrak{m} \mid \mathfrak{n}`, the order of
$`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))` is $`\operatorname{ordProj}_p` of the order
of the kernel of {lean}`classMap h`. -/
theorem card_gal_primaryRayClassField_primaryRayClassField :
    Nat.card Gal(primaryRayClassField 𝔫 p/primaryRayClassField 𝔪 p) =
      ordProj[p] (Nat.card (classMap h).ker) := by
  have := IsGalois.tower_top_of_isGalois K (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)
  have := FiniteDimensional.right K (primaryRayClassField 𝔪 p) (primaryRayClassField 𝔫 p)
  rw [IsGalois.card_aut_eq_finrank, finrank_primaryRayClassField_primaryRayClassField h]

/-- For $`h : \mathfrak{m} \mid \mathfrak{n}`, the Artin symbol on $`K(\mathfrak{n})` of a ray class
in the kernel of {lean}`classMap h` fixes $`K(\mathfrak{m})`. -/
private theorem rayClassArtinMap_mem_range_restrictScalarsHom {x : RayClassGroup 𝔫}
    (hx : x ∈ (classMap h).ker) :
    rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p) x ∈
      (AlgEquiv.restrictScalarsHom (S := primaryRayClassField 𝔪 p) K).range := by
  rw [MonoidHom.mem_ker] at hx
  rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom, MonoidHom.mem_ker,
    restrictNormalHom_rayClassArtinMap _ h (isAdmissibleModulus_primaryRayClassField _ p), hx,
    map_one]

/-- The relative Artin map from $`\ker(\operatorname{classMap}(h))` to
$`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))`. -/
private noncomputable def kerArtinHom : (classMap h).ker →*
    Gal(primaryRayClassField 𝔫 p/primaryRayClassField 𝔪 p) :=
  (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective
      (S := primaryRayClassField 𝔪 p) (A := primaryRayClassField 𝔫 p) K)).symm.toMonoidHom.comp
    (((rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p)).comp
      (classMap h).ker.subtype).codRestrict _
      fun x ↦ rayClassArtinMap_mem_range_restrictScalarsHom h p x.property)

/-- {lean}`kerArtinHom h p x` is the Artin symbol of {lean}`x` on $`K(\mathfrak{n})`, viewed over
$`K(\mathfrak{m})`. -/
private theorem restrictScalars_kerArtinHom (x : (classMap h).ker) :
    (kerArtinHom h p x).restrictScalars K =
      rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p) x := by
  rw [← AlgEquiv.restrictScalarsHom_apply K]
  simp [kerArtinHom]

/-- Every automorphism of $`K(\mathfrak{n})/K(\mathfrak{m})` is the Artin symbol of a class in
$`\ker(\operatorname{classMap}(h))`. -/
private theorem kerArtinHom_surjective : Function.Surjective (kerArtinHom h p) := by
  intro τ
  obtain ⟨g, hg⟩ := rayClassArtinMap_surjective (isAdmissibleModulus_primaryRayClassField 𝔫 p)
    (τ.restrictScalars K)
  set a := ordProj[p] (Nat.card (RayClassGroup 𝔫))
  set m := ordCompl[p] (Nat.card (RayClassGroup 𝔫))
  -- The image of `g` in `Cl_𝔪` is in the kernel of the Artin map of `K(𝔪)`, so it is an
  -- `ordProj[p] #Cl_𝔪`-th power, killed by `ordCompl[p] #Cl_𝔪`, which divides `m`.
  have h1 : classMap h g ^ m = 1 := by
    have hmem : classMap h g ∈
        (rayClassArtinMap 𝔪 (isAdmissibleModulus_primaryRayClassField 𝔪 p)).ker := by
      rw [MonoidHom.mem_ker, ← restrictNormalHom_rayClassArtinMap _ h _
        (isAdmissibleModulus_primaryRayClassField 𝔫 p), hg, ← AlgEquiv.restrictScalarsHom_apply,
        ← MonoidHom.mem_ker, ← AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom]
      exact ⟨τ, rfl⟩
    rw [ker_rayClassArtinMap_primaryRayClassField] at hmem
    obtain ⟨c, hc⟩ := hmem
    obtain ⟨k, hk⟩ : ordCompl[p] (Nat.card (RayClassGroup 𝔪)) ∣ m :=
      Nat.ordCompl_dvd_ordCompl_of_dvd (Subgroup.card_dvd_of_surjective (classMap_surjective h)) p
    rw [← hc, powMonoidHom_apply, ← pow_mul, hk, ← mul_assoc, Nat.ordProj_mul_ordCompl_eq_self,
      pow_mul, pow_card_eq_one', one_pow]
  -- Bézout: `1 = a * A + m * B`, so `g ^ (m * B)` lies in the kernel and acts as `g` on `K(𝔫)`.
  have hab : (1 : ℤ) = a * a.gcdA m + m * a.gcdB m := by
    have := Nat.gcd_eq_gcd_ab a m
    rwa [Nat.Coprime.gcd_eq_one (Nat.coprime_ordProj_ordCompl _ _), Nat.cast_one] at this
  have hn : g ^ ((m : ℤ) * a.gcdB m) ∈ (classMap h).ker := by
    rw [MonoidHom.mem_ker, map_zpow, zpow_mul, zpow_natCast, h1, one_zpow]
  have hτ : (τ.restrictScalars K) ^ a = 1 := by
    have hcard : Nat.card Gal(primaryRayClassField 𝔫 p/K) = a := by
      rw [IsGalois.card_aut_eq_finrank, finrank_primaryRayClassField]
    rw [← hcard]
    exact pow_card_eq_one'
  refine ⟨⟨_, hn⟩, AlgEquiv.restrictScalars_injective K ?_⟩
  rw [restrictScalars_kerArtinHom, map_zpow, hg]
  conv_rhs => rw [← zpow_one (τ.restrictScalars K), hab, zpow_add, zpow_mul, zpow_natCast, hτ,
    one_zpow, one_mul]

/-- The kernel of {lean}`kerArtinHom h p` is the subgroup of
{lean}`ordProj[p] (Nat.card (classMap h).ker)`-th powers. -/
private theorem ker_kerArtinHom : (kerArtinHom h p).ker =
    (powMonoidHom (ordProj[p] (Nat.card (classMap h).ker))).range :=
  (kerArtinHom h p).ker_eq_range_powMonoidHom_ordProj_of_surjective (kerArtinHom_surjective h p)
    (card_gal_primaryRayClassField_primaryRayClassField h p)

/-- *Relative reciprocity for primary ray class fields*: for $`h : \mathfrak{m} \mid \mathfrak{n}`,
$`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))` is the maximal {lean}`p`-quotient of the
kernel of {lean}`classMap h`, its quotient by the $`\operatorname{ordProj}_p`-th powers. The
isomorphism sends a class to its Artin symbol on $`K(\mathfrak{n})`
({forward}`restrictScalars_kerClassMapPrimaryArtinEquiv_mk`). -/
noncomputable def kerClassMapPrimaryArtinEquiv :
    (classMap h).ker ⧸
        (powMonoidHom (ordProj[p] (Nat.card (classMap h).ker)) :
          (classMap h).ker →* (classMap h).ker).range ≃*
      Gal(primaryRayClassField 𝔫 p/primaryRayClassField 𝔪 p) :=
  QuotientGroup.liftEquiv _ (kerArtinHom_surjective h p) (ker_kerArtinHom h p).symm

/-- Restricting scalars of {lean}`kerClassMapPrimaryArtinEquiv h p x` to {lean}`K` gives the
ray-class Artin symbol of {lean}`x` on the primary ray class field of {lean}`𝔫`. -/
@[simp]
theorem restrictScalars_kerClassMapPrimaryArtinEquiv_mk (x : (classMap h).ker) :
    (kerClassMapPrimaryArtinEquiv h p x).restrictScalars K =
      rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p) x := by
  simp [kerClassMapPrimaryArtinEquiv, restrictScalars_kerArtinHom]

/-- Pointwise evaluation of {name}`kerClassMapPrimaryArtinEquiv` agrees with the ray-class Artin
symbol on the primary ray class field of {lean}`𝔫`. -/
@[simp]
theorem kerClassMapPrimaryArtinEquiv_mk_apply (x : (classMap h).ker)
    (y : primaryRayClassField 𝔫 p) :
    kerClassMapPrimaryArtinEquiv h p x y =
      rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p) x y := by
  rw [← AlgEquiv.restrictScalars_apply K, restrictScalars_kerClassMapPrimaryArtinEquiv_mk]

include h in
/-- For $`\mathfrak{m} \mid \mathfrak{n}`, $`\operatorname{Gal}(K(\mathfrak{n})/K(\mathfrak{m}))` is
a {lean}`p`-group. -/
theorem isPGroup_gal_primaryRayClassField_primaryRayClassField :
    IsPGroup p Gal(primaryRayClassField 𝔫 p/primaryRayClassField 𝔪 p) :=
  IsPGroup.of_card (card_gal_primaryRayClassField_primaryRayClassField h p)

end Relative

section One

variable (𝔪 : Modulus K) (p : ℕ)
  [Algebra (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)]
  [IsScalarTower K (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)]

/-- *The order of $`\Gamma_{\mathfrak{m}} = \operatorname{Gal}(K(\mathfrak{m})/K(1))`* is
$`\operatorname{ordProj}_p` of the order of
$`\ker(\operatorname{Cl}_{\mathfrak{m}} \to \operatorname{Cl})`. -/
theorem card_gal_primaryRayClassField_one_primaryRayClassField :
    Nat.card Gal(primaryRayClassField 𝔪 p/primaryRayClassField (Modulus.one K) p) =
      ordProj[p] (Nat.card (rayClassToClassGroup 𝔪).ker) := by
  rw [ker_rayClassToClassGroup_eq_ker_classMap_one_dvd]
  exact card_gal_primaryRayClassField_primaryRayClassField (Modulus.one_dvd 𝔪) p

/-- *Relative reciprocity over the primary Hilbert class field*:
$`\Gamma_{\mathfrak{m}} = \operatorname{Gal}(K(\mathfrak{m})/K(1))` is the maximal
{lean}`p`-quotient of the kernel of $`\operatorname{Cl}_{\mathfrak{m}} \to \operatorname{Cl}`, its
quotient by the $`\operatorname{ordProj}_p`-th powers. The isomorphism sends a class to its Artin
symbol on $`K(\mathfrak{m})`
({forward}`restrictScalars_kerRayClassToClassGroupPrimaryArtinEquiv_mk`). -/
noncomputable def kerRayClassToClassGroupPrimaryArtinEquiv :
    (rayClassToClassGroup 𝔪).ker ⧸
        (powMonoidHom (ordProj[p] (Nat.card (rayClassToClassGroup 𝔪).ker)) :
          (rayClassToClassGroup 𝔪).ker →* (rayClassToClassGroup 𝔪).ker).range ≃*
      Gal(primaryRayClassField 𝔪 p/primaryRayClassField (Modulus.one K) p) :=
  let e := MulEquiv.subgroupCongr (ker_rayClassToClassGroup_eq_ker_classMap_one_dvd 𝔪)
  (QuotientGroup.congr _ _ e (by
      rw [← Nat.card_congr e.toEquiv]
      exact e.map_range_powMonoidHom _)).trans
    (kerClassMapPrimaryArtinEquiv (Modulus.one_dvd 𝔪) p)

/-- Restricting scalars of {lean}`kerRayClassToClassGroupPrimaryArtinEquiv 𝔪 p x` to {lean}`K` gives
the ray-class Artin symbol of {lean}`x` on the primary ray class field. -/
@[simp]
theorem restrictScalars_kerRayClassToClassGroupPrimaryArtinEquiv_mk
    (x : (rayClassToClassGroup 𝔪).ker) :
    (kerRayClassToClassGroupPrimaryArtinEquiv 𝔪 p x).restrictScalars K =
      rayClassArtinMap 𝔪 (isAdmissibleModulus_primaryRayClassField 𝔪 p) x := by
  simp [kerRayClassToClassGroupPrimaryArtinEquiv]

/-- Pointwise evaluation of {name}`kerRayClassToClassGroupPrimaryArtinEquiv` agrees with the
ray-class Artin symbol on the primary ray class field. -/
@[simp]
theorem kerRayClassToClassGroupPrimaryArtinEquiv_mk_apply (x : (rayClassToClassGroup 𝔪).ker)
    (y : primaryRayClassField 𝔪 p) :
    kerRayClassToClassGroupPrimaryArtinEquiv 𝔪 p x y =
      rayClassArtinMap 𝔪 (isAdmissibleModulus_primaryRayClassField 𝔪 p) x y := by
  rw [← AlgEquiv.restrictScalars_apply K,
    restrictScalars_kerRayClassToClassGroupPrimaryArtinEquiv_mk]

/-- For a prime $`\mathfrak{q}`, the order of
$`\Gamma_{\mathfrak{q}} = \operatorname{Gal}(K(\mathfrak{q})/K(1))` divides $`N(\mathfrak{q}) - 1`.
-/
theorem card_gal_primaryRayClassField_one_primaryRayClassField_dvd_absNorm_sub_one
    (hprime : 𝔪.finitePart.IsPrime) (hempty : 𝔪.infinitePart = ∅) :
    Nat.card Gal(primaryRayClassField 𝔪 p/primaryRayClassField (Modulus.one K) p) ∣
      Ideal.absNorm 𝔪.finitePart - 1 := by
  rw [card_gal_primaryRayClassField_one_primaryRayClassField]
  exact (Nat.ordProj_dvd _ p).trans
    (card_ker_rayClassToClassGroup_dvd_absNorm_sub_one hprime hempty)

end One

end Reciprocity

end TauCeti.ClassFieldTheory
