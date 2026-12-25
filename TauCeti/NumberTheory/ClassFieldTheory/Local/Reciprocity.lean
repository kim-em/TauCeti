/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite local reciprocity

Let $`K` be a nonarchimedean local field and $`L/K` a finite Galois extension, embedded in the
separable closure $`K^s` by a $`K`-algebra homomorphism $`\iota` from $`L` to $`K^s`. The local
class formation {name}`TauCeti.ClassFieldTheory.localClassFormation` of $`K` has an abstract Artin
reciprocity isomorphism
{name (full := TauCeti.ClassFieldTheory.ClassFormation.artinEquiv)}`ClassFormation.artinEquiv` on
the layer $`V \triangleleft G_K` of $`L`, from the norm quotient of the layer to the abelianized
Galois group of the layer. Reading its two ends through the identifications of the units layer,

* the norm quotient of the layer with $`K^x / N_{L/K}(L^x)`
  ({forward_lean (ns := TauCeti.ClassFieldTheory)}`layerNormQuotientEquiv`), and
* the Galois group of the layer with $`\operatorname{Gal}(L/K)`, by restriction along $`\iota`
  ($`\operatorname{layerGalEquiv}(\iota)`),

gives *finite local reciprocity*
$`\operatorname{localArtinEquiv}(K, L, \iota) : K^x / N_{L/K}(L^x) \simeq \operatorname{Gal}(L/K)^{ab}`,
written additively, and the *local Artin map*
$`\operatorname{localArtinMap}(K, L, \iota) : K^x \to \operatorname{Gal}(L/K)^{ab}`. They are the
abstract Artin equivalence and Artin map of the local class formation transported along these
identifications, and nothing else
({forward (full := TauCeti.ClassFieldTheory.localArtinEquiv_mk)}`localArtinEquiv_mk`); in particular
the kernel of the local Artin map is the norm group $`N_{L/K}(L^x)`
({forward (full := TauCeti.ClassFieldTheory.ker_localArtinMap)}`ker_localArtinMap`) and it is
surjective.

The layer of $`L` does not depend on $`\iota`, and changing $`\iota` changes
$`\operatorname{layerGalEquiv}(\iota)` only by an inner automorphism of $`\operatorname{Gal}(L/K)`,
which is trivial on the abelianization. So finite local reciprocity does not depend on the embedding
({forward (full := TauCeti.ClassFieldTheory.localArtinEquiv_eq_of_iota)}`localArtinEquiv_eq_of_iota`),
and its multiplicative form the multiplicative isomorphism
$`\operatorname{normResidue}(K, L) : K^x / N_{L/K}(L^x) \simeq \operatorname{Gal}(L/K)^{ab}` is
canonical
({forward (full := TauCeti.ClassFieldTheory.toAdditive_normResidue)}`toAdditive_normResidue`).

## Main definitions

* $`\operatorname{localArtinEquiv}(K, L, \iota)`: finite local reciprocity
  $`K^x / N_{L/K}(L^x) \simeq \operatorname{Gal}(L/K)^{ab}`, written additively.
* $`\operatorname{localArtinMap}(K, L, \iota)`: the local Artin map
  $`K^x \to \operatorname{Gal}(L/K)^{ab}`.
* {forward}`TauCeti.ClassFieldTheory.normResidue` of $`K` and $`L`: the norm residue isomorphism,
  the multiplicative form of finite local reciprocity.

## Main results

* {forward}`TauCeti.ClassFieldTheory.localArtinEquiv_mk`: finite local reciprocity is the Artin map
  of the local class formation, read through the identifications of the layer of $`L`.
* {forward}`TauCeti.ClassFieldTheory.localArtinEquiv_eq_of_iota`: finite local reciprocity does not
  depend on the embedding of $`L` into $`K^s`.
* {forward}`TauCeti.ClassFieldTheory.ker_localArtinMap`,
  {forward}`TauCeti.ClassFieldTheory.localArtinMap_eq_zero_iff`: the kernel of the local Artin map
  is the norm group $`N_{L/K}(L^x)`.
* {forward}`TauCeti.ClassFieldTheory.surjective_localArtinMap`: the local Artin map is surjective.
* {forward}`TauCeti.ClassFieldTheory.toAdditive_normResidue`:
  {forward (full := TauCeti.ClassFieldTheory.normResidue)}`normResidue` is finite local reciprocity
  for every embedding.
* {forward}`TauCeti.ClassFieldTheory.index_normGroup_of_isMulCommutative`: the norm group of a
  finite abelian extension has index equal to the degree.
* {forward}`TauCeti.ClassFieldTheory.comap_normUnits_normGroup`: for a tower $`E/F/K` with $`E/K`
  abelian, $`N_{F/K}^{-1}(N_{E/K}(E^x)) = N_{E/F}(E^x)`.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIV, §§4–5.
* J.-P. Serre, _Local Fields_, Chapter XI, §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-! ### Finite local reciprocity -/

/-- *Finite local reciprocity* $`K^x / N_{L/K}(L^x) \simeq \operatorname{Gal}(L/K)^{ab}` for a
finite Galois extension $`L/K` of a nonarchimedean local field, embedded in the separable closure by
{lean}`ι`: the abstract Artin reciprocity isomorphism {name}`ClassFormation.artinEquiv` of the local
class formation on the layer of {lean}`L`, read through {lean}`layerNormQuotientEquiv K L` and
{lean}`layerGalEquiv ι`. It does not depend on {lean}`ι` ({forward}`localArtinEquiv_eq_of_iota`). -/
def localArtinEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Additive (Kˣ ⧸ normGroup K L) ≃+ Additive (Group.Abelianization Gal(L/K)) :=
  (layerNormQuotientEquiv K L).trans <|
    ((localClassFormation K).artinEquiv
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))).trans
      (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr)

/-- *Finite local reciprocity is the abstract Artin map*: the image of the class of $`a \in K^x` is
the Artin symbol, for the local class formation, of {lean}`a` regarded as an element of the ground
level of the layer of {lean}`L`, carried to $`\operatorname{Gal}(L/K)^{ab}` by restriction along
{lean}`ι`. -/
@[simp]
theorem localArtinEquiv_mk (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    localArtinEquiv K L ι (Additive.ofMul (a : Kˣ ⧸ normGroup K L)) =
      MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr
        ((localClassFormation K).artinMap
          (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
          (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
            (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
            (Additive.ofMul a))) := by
  rw [localArtinEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply, layerNormQuotientEquiv_mk,
    ClassFormation.artinMap_apply]

/-- *Finite local reciprocity does not depend on the embedding* of {lean}`L` into the separable
closure: the layer of {lean}`L` is the same for every embedding, and two embeddings change the
identification of its Galois group with $`\operatorname{Gal}(L/K)` by an inner automorphism, which
is trivial on $`\operatorname{Gal}(L/K)^{ab}`. -/
theorem localArtinEquiv_eq_of_iota (ι ι' : L →ₐ[K] SeparableClosure K) :
    localArtinEquiv K L ι = localArtinEquiv K L ι' := by
  rw [localArtinEquiv, localArtinEquiv, abelianizationCongr_layerGalEquiv ι ι']

/-! ### The local Artin map -/

/-- The *local Artin map* $`K^x \to \operatorname{Gal}(L/K)^{ab}` of a finite Galois extension
$`L/K` of a nonarchimedean local field: the class modulo $`N_{L/K}(L^x)` followed by finite local
reciprocity {lean}`localArtinEquiv K L ι`. -/
def localArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Additive Kˣ →+ Additive (Group.Abelianization Gal(L/K)) :=
  (localArtinEquiv K L ι).toAddMonoidHom.comp
    (MonoidHom.toAdditive (QuotientGroup.mk' (normGroup K L)))

/-- The local Artin map is finite local reciprocity applied to the class modulo norms. -/
theorem localArtinMap_apply (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    localArtinMap K L ι (Additive.ofMul a) =
      localArtinEquiv K L ι (Additive.ofMul (a : Kˣ ⧸ normGroup K L)) :=
  (rfl)

/-- The local Artin map does not depend on the embedding of {lean}`L` into the separable closure. -/
theorem localArtinMap_eq_of_iota (ι ι' : L →ₐ[K] SeparableClosure K) :
    localArtinMap K L ι = localArtinMap K L ι' := by
  rw [localArtinMap, localArtinMap, localArtinEquiv_eq_of_iota K L ι ι']

/-- *The kernel of the local Artin map is the norm group*: the Artin symbol of $`a \in K^x` is
trivial exactly when {lean}`a` is a norm from {lean}`L`. -/
@[simp]
theorem localArtinMap_eq_zero_iff (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    localArtinMap K L ι (Additive.ofMul a) = 0 ↔ a ∈ normGroup K L := by
  rw [localArtinMap_apply, EmbeddingLike.map_eq_zero_iff, ofMul_eq_zero, QuotientGroup.eq_one_iff]

/-- *The kernel of the local Artin map is the norm group* $`N_{L/K}(L^x)`, written additively. -/
theorem ker_localArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    (localArtinMap K L ι).ker = (normGroup K L).toAddSubgroup := by
  ext a
  rw [AddMonoidHom.mem_ker, ← ofMul_toMul a, localArtinMap_eq_zero_iff,
    Additive.mem_toAddSubgroup, toMul_ofMul]

/-- *The local Artin map is surjective.* -/
theorem surjective_localArtinMap (ι : L →ₐ[K] SeparableClosure K) :
    Function.Surjective (localArtinMap K L ι) :=
  (localArtinEquiv K L ι).surjective.comp (QuotientGroup.mk'_surjective (normGroup K L))

/-! ### The norm residue isomorphism -/

/-- The *norm residue isomorphism*
$`K^\times / N_{L/K}(L^\times) \simeq_{*} \operatorname{Gal}(L/K)^{\mathrm{ab}}`: the multiplicative
form of finite local reciprocity {name}`localArtinEquiv`, for the embedding of {lean}`L` into the
separable closure supplied by {name}`IsSepClosed.lift`. Since finite local reciprocity does not
depend on the embedding, it is the multiplicative form of {lean}`fun ι => localArtinEquiv K L ι`
for every $`\iota` ({forward}`toAdditive_normResidue`).
-/
def normResidue : (Kˣ ⧸ normGroup K L) ≃* Group.Abelianization Gal(L/K) :=
  MulEquiv.toAdditive.symm (localArtinEquiv K L (IsSepClosed.lift : L →ₐ[K] SeparableClosure K))

/-- *The norm residue isomorphism is finite local reciprocity* for every embedding {lean}`ι` of
{lean}`L` into the separable closure. -/
theorem toAdditive_normResidue (ι : L →ₐ[K] SeparableClosure K) :
    MulEquiv.toAdditive (normResidue K L) = localArtinEquiv K L ι := by
  rw [normResidue, Equiv.apply_symm_apply, localArtinEquiv_eq_of_iota]

/-- The norm residue symbol of the class of $`a \in K^x` is its local Artin symbol, for any
embedding {lean}`ι` of {lean}`L` into the separable closure. -/
theorem normResidue_mk (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    normResidue K L (a : Kˣ ⧸ normGroup K L) =
      (localArtinMap K L ι (Additive.ofMul a)).toMul := by
  rw [localArtinMap_apply, ← toAdditive_normResidue K L ι, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, toMul_ofMul]

/-- The norm residue symbol of the class of $`a \in K^x` is trivial exactly when {lean}`a` is a norm
from {lean}`L`. -/
theorem normResidue_mk_eq_one_iff (a : Kˣ) :
    normResidue K L (a : Kˣ ⧸ normGroup K L) = 1 ↔ a ∈ normGroup K L := by
  rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]

/-- *Powers to the order of $`\operatorname{Gal}(L/K)^{ab}` are norms*: the norm residue isomorphism
identifies $`K^x / N_{L/K}(L^x)` with $`\operatorname{Gal}(L/K)^{ab}`, so
$`a^{\#\operatorname{Gal}(L/K)^{ab}} \in N_{L/K}(L^x)` for every $`a \in K^x`. -/
theorem pow_natCard_abelianization_mem_normGroup (a : Kˣ) :
    a ^ Nat.card (Group.Abelianization Gal(L/K)) ∈ normGroup K L := by
  rw [← normResidue_mk_eq_one_iff, QuotientGroup.mk_pow, map_pow]
  exact pow_card_eq_one'

open scoped IsMulCommutative in
/-- *The norm index of a finite abelian extension*: if $`\operatorname{Gal}(L/K)` is commutative,
then $`[K^x : N_{L/K}(L^x)] = [L : K]`, since the norm residue isomorphism identifies the norm
quotient with $`\operatorname{Gal}(L/K)^{ab}`, which is $`\operatorname{Gal}(L/K)` itself. -/
theorem index_normGroup_of_isMulCommutative [IsMulCommutative Gal(L/K)] :
    (normGroup K L).index = Module.finrank K L := by
  rw [Subgroup.index, Nat.card_congr (normResidue K L).toEquiv,
    ← Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/K))).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- *{lean}`n`-th powers are norms when {lean}`n` kills the Galois group.* If $`\sigma^n = 1` for
every $`\sigma \in \operatorname{Gal}(L/K)`, then $`(K^x)^n \le N_{L/K}(L^x)`: the norm residue
isomorphism identifies $`K^x / N_{L/K}(L^x)` with $`\operatorname{Gal}(L/K)^{ab}`, a quotient of
$`\operatorname{Gal}(L/K)`, so {lean}`n` kills it. -/
theorem powerSubgroup_le_normGroup_of_exponent_dvd {n : ℕ}
    (hn : Monoid.exponent Gal(L/K) ∣ n) : powerSubgroup Kˣ n ≤ normGroup K L := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_powerSubgroup_iff n).1 hx
  have hsurj : Function.Surjective
      ((normResidue K L).symm.toMonoidHom.comp (Group.Abelianization.of (G := Gal(L/K)))) :=
    (normResidue K L).symm.surjective.comp (QuotientGroup.mk'_surjective _)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp ((MonoidHom.exponent_dvd hsurj).trans hn) _

/-! ### Norm groups in a tower -/

section Tower

variable {K} (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] (E : Type*) [Field E] [Algebra K E] [Algebra F E]
  [IsScalarTower K F E] [FiniteDimensional K E] [FiniteDimensional F E] [IsAbelianGalois K E]

/-- *Norm groups in a tower of abelian extensions.* For finite extensions $`E/F/K` of a
nonarchimedean local field {lean}`K` with $`E/K` abelian, an element of $`F^x` is a norm from
{lean}`E` exactly when its norm to {lean}`K` is a norm from {lean}`E`:
$`N_{F/K}^{-1}(N_{E/K}(E^x)) = N_{E/F}(E^x)`. -/
theorem comap_normUnits_normGroup :
    (normGroup K E).comap (Algebra.normUnits K : Fˣ →* Kˣ) = normGroup F E := by
  have : FiniteDimensional K F := .left K F E
  have := IsAbelianGalois.tower_bot K F E
  have := IsAbelianGalois.tower_top K F E
  -- `⊇` is the transitivity of the norm, and both sides have index `[E : F]`.
  have hle : normGroup F E ≤ (normGroup K E).comap (Algebra.normUnits K) := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := mem_normGroup_iff_exists_normUnits.1 hx
    exact mem_normGroup_iff_exists_normUnits.2 ⟨y, Units.ext (by simp [Algebra.norm_norm])⟩
  have hrange : (Algebra.normUnits K : Fˣ →* Kˣ).range = normGroup K F :=
    Subgroup.ext fun _ ↦ mem_normGroup_iff_exists_normUnits.symm
  -- `[Fˣ : N_{F/K}⁻¹(N_{E/K}(Eˣ))] = [N_{F/K}(Fˣ) : N_{E/K}(Eˣ)] = [E : F]`.
  have hindex : ((normGroup K E).comap (Algebra.normUnits K : Fˣ →* Kˣ)).index =
      Module.finrank F E := by
    have hmul := Subgroup.relIndex_mul_index
      (AlgHom.normGroup_le_normGroup (IsScalarTower.toAlgHom K F E))
    rw [index_normGroup_of_isMulCommutative, index_normGroup_of_isMulCommutative,
      ← Module.finrank_mul_finrank K F E, mul_comm] at hmul
    rw [Subgroup.index_comap, hrange]
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  have : ((normGroup K E).comap (Algebra.normUnits K : Fˣ →* Kˣ)).FiniteIndex :=
    ⟨hindex ▸ Module.finrank_pos.ne'⟩
  exact (Subgroup.eq_of_index_dvd_index hle
    (by rw [hindex, index_normGroup_of_isMulCommutative])).symm

end Tower

end TauCeti.ClassFieldTheory
