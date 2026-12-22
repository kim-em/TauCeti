/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Centralizers of character kernels of a split maximal torus

Let $`T = D(X)` be a chosen split maximal torus of an affine group $`G = \operatorname{Spec} H` over
a commutative ring $`R`, with character lattice $`X = \mathbb{Z}^r` written additively, and let
$`\alpha \in X`. This file attaches to $`\alpha` the two subgroups of $`G` from which the rank-one
structure along a root $`\alpha` is built.

* The kernel $`\ker \alpha` of the character is the diagonalizable subgroup
  $`D(X / \mathbb{Z}\alpha)` of $`T`. Its centralizer $`Z_G(\ker \alpha)` is
  {forward (full := TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal)}`SplitMaximalTorus.centralizerKerHopfIdeal`.
* The characters of $`\ker \alpha` modulo torsion form the lattice
  $`(X / \mathbb{Z}\alpha) / \operatorname{torsion}`, which is free. The corresponding subgroup
  $`T_{\alpha} = D((X / \mathbb{Z}\alpha) / \operatorname{torsion})` of $`\ker \alpha` is therefore
  a split torus
  ({forward (full := TauCeti.SplitMaximalTorus.splitTorus_kerTorus)}`SplitMaximalTorus.splitTorus_kerTorus`).
  Over a field, $`T_{\alpha}` is classically $`((\ker \alpha)^{\circ})_{\mathrm{red}}`: the quotient
  $`\ker \alpha / T_{\alpha}` is the finite diagonalizable group whose character group is the
  torsion of $`X / \mathbb{Z}\alpha`. In characteristic zero this is $`(\ker \alpha)^{\circ}`, but
  in characteristic $`p` the identity component can be larger: for $`T = \mathbb{G}_m` and
  $`\alpha = p`, $`\ker \alpha = \mu_p` is connected while $`T_{\alpha}` is trivial. These
  identifications are not proved here. The centralizer $`Z_G(T_{\alpha})` is
  {forward (full := TauCeti.SplitMaximalTorus.centralizerKerTorusHopfIdeal)}`SplitMaximalTorus.centralizerKerTorusHopfIdeal`.

A character $`\chi` vanishes on $`T_{\alpha}` exactly when some positive multiple of $`\chi` lies in
$`\mathbb{Z}\alpha`
({forward (full := TauCeti.SplitMaximalTorus.ofAdd_mem_ker_kerTorusCharacterMap_iff)}`SplitMaximalTorus.ofAdd_mem_ker_kerTorusCharacterMap_iff`),
so $`T_{\alpha}` is cut out by the characters lying on the rational line through $`\alpha`.

Both centralizers contain $`T`, and the inclusions $`T_{\alpha} \subseteq \ker \alpha \subseteq T`
give $`Z_G(T) \subseteq Z_G(\ker \alpha) \subseteq Z_G(T_{\alpha})`. Their Lie algebras are read off
from the weight decomposition $`\mathfrak{g} = \bigoplus \chi, \mathfrak{g}_{\chi}` of
$`\operatorname{Lie} G` under $`T`:

$`\operatorname{Lie} Z_G(\ker \alpha) = \bigsqcup_{n \in \mathbb{Z}} \mathfrak{g}_{n\alpha}`,
$`\operatorname{Lie} Z_G(T_{\alpha}) = \bigsqcup_{\chi \in \{\chi \mid \exists n > 0,\ n \chi \in \mathbb{Z}\alpha\}} \mathfrak{g}_{\chi}`.

Classically, when $`G` is connected reductive over an algebraically closed field and $`\alpha` is a
root, $`Z_G(T_{\alpha})` is the connected reductive subgroup of semisimple rank one inside which the
root group $`U_{\alpha}` and the coroot of $`\alpha` are constructed; that theory is not developed
here. Nothing here assumes a field, smoothness, reductivity, or that $`\alpha` is a root; the
Lie-algebra statements assume only that the augmentation cotangent module of $`H` is finite
projective.

## Main declarations

* {forward}`TauCeti.SplitMaximalTorus.kerCoordinateMap`,
  {forward}`TauCeti.SplitMaximalTorus.kerTorusCoordinateMap`: the closed immersions
  $`\ker \alpha \to G` and $`T_{\alpha} \to G`, in coordinates.
* {forward}`TauCeti.SplitMaximalTorus.splitTorus_kerTorus`: $`T_{\alpha}` is a split torus.
* {forward}`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal`: the centralizer $`Z_G(\ker \alpha)`.
* {forward}`TauCeti.SplitMaximalTorus.centralizerKerTorusHopfIdeal`: the centralizer
  $`Z_G(T_{\alpha})`.
* {forward}`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal_le_definingIdeal`,
  {forward}`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal_le_centralizerHopfIdeal` and
  {forward}`TauCeti.SplitMaximalTorus.centralizerKerTorusHopfIdeal_le_centralizerKerHopfIdeal`: the
  containments $`T \subseteq Z_G(\ker \alpha)` and
  $`Z_G(T) \subseteq Z_G(\ker \alpha) \subseteq Z_G(T_{\alpha})`.
* {forward}`TauCeti.SplitMaximalTorus.centralizerKerHopfIdeal_toIdeal_le_ker_cocharacter`: the image
  $`\lambda` in $`G` of a cocharacter of $`T` factors through $`Z_G(\ker \alpha)`.
* {forward}`TauCeti.SplitMaximalTorus.lieSubalgebra_centralizerKerHopfIdeal_toSubmodule` and
  {forward}`TauCeti.SplitMaximalTorus.lieSubalgebra_centralizerKerTorusHopfIdeal_toSubmodule`: their
  Lie algebras.

## References

* T. A. Springer, _Linear Algebraic Groups_, 2nd ed. (1998), §7.1.
* A. Borel, _Linear Algebraic Groups_, 2nd ed. (1991), §13.18.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

/-! ### The kernel of a character and its torus -/

/-- The character group of $`\ker \alpha`: the characters of the split torus modulo
$`\mathbb{Z}\alpha`. -/
abbrev KerCharacterGroup (α : ULift.{u} (Fin r) →₀ ℤ) : Type u :=
  Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ⧸ Subgroup.zpowers (Multiplicative.ofAdd α)

/-- The character group of the torus $`T_{\alpha}`: the characters of $`\ker \alpha` modulo torsion.
-/
abbrev KerTorusCharacterGroup (α : ULift.{u} (Fin r) →₀ ℤ) : Type u :=
  KerCharacterGroup α ⧸ CommGroup.torsion (KerCharacterGroup α)

/-- Restriction of characters from the split torus to the torus $`T_{\alpha}`. -/
noncomputable def kerTorusCharacterMap (α : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* KerTorusCharacterGroup α :=
  (QuotientGroup.mk' _).comp (QuotientGroup.mk' _)

/-- Restriction to $`T_{\alpha}` sends a character to its class modulo $`\mathbb{Z}\alpha` and
torsion. -/
theorem kerTorusCharacterMap_apply (α : ULift.{u} (Fin r) →₀ ℤ)
    (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    kerTorusCharacterMap α χ = ((χ : KerCharacterGroup α) : KerTorusCharacterGroup α) :=
  (rfl)

/-- The restriction map to the characters of $`T_{\alpha}` is surjective. -/
theorem kerTorusCharacterMap_surjective (α : ULift.{u} (Fin r) →₀ ℤ) :
    Function.Surjective (kerTorusCharacterMap α) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

/-- *A character vanishes on $`T_{\alpha}` exactly when a positive multiple of it lies in
$`\mathbb{Z}\alpha`.* -/
theorem ofAdd_mem_ker_kerTorusCharacterMap_iff (α χ : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd χ ∈ (kerTorusCharacterMap α).ker ↔
      ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, n • χ = m • α := by
  rw [MonoidHom.mem_ker, kerTorusCharacterMap, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    Subgroup.mem_zpowers_iff]
  refine exists_congr fun m ↦ ?_
  rw [← ofAdd_zsmul, ← ofAdd_nsmul, EmbeddingLike.apply_eq_iff_eq, eq_comm]

/-- The characters of $`T_{\alpha}` form a finitely generated torsion-free group. -/
noncomputable abbrev kerTorusCharacterFGGroup (α : ULift.{u} (Fin r) →₀ ℤ) : FGCommGrpCat.{u} :=
  FGCommGrpCat.of (KerTorusCharacterGroup α)

/-- *$`T_{\alpha}` is a split torus*: its character group is finitely generated and torsion-free,
hence free. -/
theorem splitTorus_kerTorus (α : ULift.{u} (Fin r) →₀ ℤ) :
    splitTorusCommHopfAlgProperty R
      (DiagonalizableGroup.coordinateRing R (kerTorusCharacterFGGroup α)) :=
  splitTorusCommHopfAlgProperty_coordinateRing R (kerTorusCharacterFGGroup α)

/-- Restriction of functions on $`G` to $`\ker \alpha`, the composite of restriction to {lean}`T`
and restriction of characters to $`\ker \alpha`. -/
noncomputable def kerCoordinateMap (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ) :
    H →ₐc[R] MonoidAlgebra R (KerCharacterGroup α) :=
  (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' _)).comp T.coordinateMap.hom

/-- Restriction to $`\ker \alpha` is restriction to {lean}`T` followed by passing to classes modulo
$`\mathbb{Z}\alpha`. -/
theorem kerCoordinateMap_def (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.kerCoordinateMap α =
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' _)).comp T.coordinateMap.hom :=
  (rfl)

/-- Restriction of functions on $`G` to $`T_{\alpha}`. -/
noncomputable def kerTorusCoordinateMap (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : H →ₐc[R] MonoidAlgebra R (KerTorusCharacterGroup α) :=
  (MonoidAlgebra.mapDomainBialgHom R (kerTorusCharacterMap α)).comp T.coordinateMap.hom

/-- Restriction to $`T_{\alpha}` is restriction to {lean}`T` followed by restriction of characters.
-/
theorem kerTorusCoordinateMap_def (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.kerTorusCoordinateMap α =
      (MonoidAlgebra.mapDomainBialgHom R (kerTorusCharacterMap α)).comp T.coordinateMap.hom :=
  (rfl)

/-- $`T_{\alpha} \to G` factors through $`\ker \alpha \to G`: restriction to $`T_{\alpha}` is
restriction to $`\ker \alpha` followed by restriction of characters modulo torsion. -/
theorem kerTorusCoordinateMap_eq_comp (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.kerTorusCoordinateMap α =
      (MonoidAlgebra.mapDomainBialgHom R (QuotientGroup.mk' _)).comp (T.kerCoordinateMap α) := by
  rw [kerTorusCoordinateMap, kerCoordinateMap, kerTorusCharacterMap,
    MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]

/-- $`\ker \alpha` is a closed subgroup of $`G`. -/
theorem kerCoordinateMap_surjective (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : Function.Surjective (T.kerCoordinateMap α) :=
  (MonoidAlgebra.mapDomain_surjective (QuotientGroup.mk'_surjective _)).comp T.surjective

/-- $`T_{\alpha}` is a closed subgroup of $`G`. -/
theorem kerTorusCoordinateMap_surjective (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : Function.Surjective (T.kerTorusCoordinateMap α) :=
  (MonoidAlgebra.mapDomain_surjective (kerTorusCharacterMap_surjective α)).comp T.surjective

/-! ### The two centralizers -/

/-- *The centralizer $`Z_G(\ker \alpha)` of the kernel of a character* of a split maximal torus. -/
noncomputable def centralizerKerHopfIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : HopfIdeal R H :=
  BialgHom.centralizerHopfIdeal (T.kerCoordinateMap α)

/-- $`Z_G(\ker \alpha)` is the centralizer of the diagonalizable subgroup $`\ker \alpha \to G`. -/
theorem centralizerKerHopfIdeal_def (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerHopfIdeal α = BialgHom.centralizerHopfIdeal (T.kerCoordinateMap α) :=
  (rfl)

/-- *The centralizer $`Z_G(T_{\alpha})` of the torus of the kernel of a character* of a split
maximal torus. -/
noncomputable def centralizerKerTorusHopfIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : HopfIdeal R H :=
  BialgHom.centralizerHopfIdeal (T.kerTorusCoordinateMap α)

/-- $`Z_G(T_{\alpha})` is the centralizer of the diagonalizable subgroup $`T_{\alpha} \to G`. -/
theorem centralizerKerTorusHopfIdeal_def (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerTorusHopfIdeal α = BialgHom.centralizerHopfIdeal (T.kerTorusCoordinateMap α) :=
  (rfl)

/-- *$`Z_G(T) \subseteq Z_G(\ker \alpha)`*: a point centralizing the torus centralizes the kernel of
each of its characters. -/
theorem centralizerKerHopfIdeal_le_centralizerHopfIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerHopfIdeal α ≤ BialgHom.centralizerHopfIdeal T.coordinateMap.hom := by
  rw [centralizerKerHopfIdeal_def, kerCoordinateMap_def]
  exact BialgHom.centralizerHopfIdeal_comp_le _ _

/-- *$`T \subseteq Z_G(\ker \alpha)`*: the torus centralizes the kernel of each of its characters.
-/
theorem centralizerKerHopfIdeal_le_definingIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : T.centralizerKerHopfIdeal α ≤ T.definingIdeal := by
  intro x hx
  rw [centralizerKerHopfIdeal_def, kerCoordinateMap_def] at hx
  exact (T.mem_definingIdeal x).2 <| (HopfIdeal.mem_kerOfSurjective _ T.surjective).1 <|
    BialgHom.centralizerHopfIdeal_comp_le_kerOfSurjective _ T.surjective _ hx

/-- *$`\lambda` factors through $`Z_G(\ker \alpha)`*: the cocharacter kills the equations of the
centralizer, since it factors through the split maximal torus, which centralizes $`\ker \alpha`. So
$`\lambda` descends to a cocharacter of $`Z_G(\ker \alpha)`. -/
theorem centralizerKerHopfIdeal_toIdeal_le_ker_cocharacter (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ)
    (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ) :
    (T.centralizerKerHopfIdeal α).toIdeal ≤
      RingHom.ker (T.coordinateMap.hom.cocharacter ψ).toAlgHom.toRingHom := by
  intro x hx
  refine T.coordinateMap.hom.ker_le_ker_cocharacter ψ (RingHom.mem_ker.mpr ?_)
  exact (T.mem_definingIdeal x).1 <|
    T.centralizerKerHopfIdeal_le_definingIdeal α (HopfIdeal.mem_toIdeal.mp hx)

/-- *$`Z_G(\ker \alpha) \subseteq Z_G(T_{\alpha})`*, since $`T_{\alpha} \subseteq \ker \alpha`. -/
theorem centralizerKerTorusHopfIdeal_le_centralizerKerHopfIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerTorusHopfIdeal α ≤ T.centralizerKerHopfIdeal α := by
  rw [centralizerKerTorusHopfIdeal_def, kerTorusCoordinateMap_eq_comp, centralizerKerHopfIdeal_def]
  exact BialgHom.centralizerHopfIdeal_comp_le _ _

/-- *$`T \subseteq Z_G(T_{\alpha})`*. -/
theorem centralizerKerTorusHopfIdeal_le_definingIdeal (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) : T.centralizerKerTorusHopfIdeal α ≤ T.definingIdeal :=
  (T.centralizerKerTorusHopfIdeal_le_centralizerKerHopfIdeal α).trans
    (T.centralizerKerHopfIdeal_le_definingIdeal α)

private noncomputable def kerCharacterZeroLift (r : ℕ) :
    KerCharacterGroup (0 : ULift.{u} (Fin r) →₀ ℤ) →*
      Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  QuotientGroup.lift _ (MonoidHom.id _) (by simp)

/-- The kernel of the zero character is the whole torus, so $`Z_G(\ker 0) = Z_G(T)`. -/
@[simp]
theorem centralizerKerHopfIdeal_zero (T : SplitMaximalTorus R H r) :
    T.centralizerKerHopfIdeal 0 = BialgHom.centralizerHopfIdeal T.coordinateMap.hom := by
  rw [centralizerKerHopfIdeal_def, kerCoordinateMap]
  exact BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse T.coordinateMap.hom
    (QuotientGroup.mk' _) (kerCharacterZeroLift r) (QuotientGroup.lift_comp_mk' _ _ _)

/-- The torus of the kernel of the zero character is the whole torus, so $`Z_G(T_0) = Z_G(T)`. -/
@[simp]
theorem centralizerKerTorusHopfIdeal_zero (T : SplitMaximalTorus R H r) :
    T.centralizerKerTorusHopfIdeal 0 = BialgHom.centralizerHopfIdeal T.coordinateMap.hom := by
  -- Restriction has a left inverse: the character lattice has no nontrivial torsion.
  let f := kerCharacterZeroLift r
  let g : KerTorusCharacterGroup (0 : ULift.{u} (Fin r) →₀ ℤ) →*
      Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
    QuotientGroup.lift _ f (by
      intro χ hχ
      have ht : f χ ∈ CommGroup.torsion (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
        CommGroup.le_comap_torsion f hχ
      have htor : CommGroup.torsion (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) = ⊥ :=
        CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mp inferInstance
      simpa only [htor, Subgroup.mem_bot, MonoidHom.mem_ker] using ht)
  have hf : f.comp (QuotientGroup.mk' _) = MonoidHom.id _ :=
    QuotientGroup.lift_comp_mk' _ _ _
  have hg : g.comp (QuotientGroup.mk' _) = f := QuotientGroup.lift_comp_mk' _ _ _
  have hgf : g.comp (kerTorusCharacterMap 0) = MonoidHom.id _ := by
    rw [kerTorusCharacterMap, ← MonoidHom.comp_assoc, hg, hf]
  rw [centralizerKerTorusHopfIdeal_def, kerTorusCoordinateMap]
  exact BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_leftInverse T.coordinateMap.hom
    (kerTorusCharacterMap 0) g hgf

/-- The kernel of $`-\alpha` is the kernel of {lean}`α`, so
$`Z_G(\ker (-\alpha)) = Z_G(\ker \alpha)`. -/
@[simp]
theorem centralizerKerHopfIdeal_neg (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerHopfIdeal (-α) = T.centralizerKerHopfIdeal α := by
  have h : Subgroup.zpowers (Multiplicative.ofAdd (-α)) =
      Subgroup.zpowers (Multiplicative.ofAdd α) := by
    rw [ofAdd_neg, Subgroup.zpowers_inv]
  rw [centralizerKerHopfIdeal_def, centralizerKerHopfIdeal_def, kerCoordinateMap_def,
    kerCoordinateMap_def]
  exact le_antisymm
    (BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_comp_anti _ h.ge)
    (BialgHom.centralizerHopfIdeal_mapDomainBialgHom_mk'_comp_anti _ h.le)

/-- The torus of the kernel of $`-\alpha` is that of {lean}`α`, so
$`Z_G(T_{-\alpha}) = Z_G(T_{\alpha})`. -/
@[simp]
theorem centralizerKerTorusHopfIdeal_neg (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerTorusHopfIdeal (-α) = T.centralizerKerTorusHopfIdeal α := by
  -- Restriction of characters to `T_{-β}` factors through restriction to `T_β`.
  have key (β : ULift.{u} (Fin r) →₀ ℤ) :
      T.centralizerKerTorusHopfIdeal (-β) ≤ T.centralizerKerTorusHopfIdeal β := by
    have h : Subgroup.zpowers (Multiplicative.ofAdd β) ≤
        Subgroup.zpowers (Multiplicative.ofAdd (-β)) := by
      rw [ofAdd_neg, Subgroup.zpowers_inv]
    let f : KerCharacterGroup β →* KerCharacterGroup (-β) :=
      QuotientGroup.map _ _ (MonoidHom.id _) h
    let g : KerTorusCharacterGroup β →* KerTorusCharacterGroup (-β) :=
      QuotientGroup.map _ _ f (CommGroup.le_comap_torsion f)
    have hg : g.comp (kerTorusCharacterMap β) = kerTorusCharacterMap (-β) := by
      ext
      -- Both sides are the iterated quotient projection; the induced maps send each
      -- representative to its own class, so this is the defining quotient computation.
      rfl
    rw [centralizerKerTorusHopfIdeal_def, centralizerKerTorusHopfIdeal_def,
      kerTorusCoordinateMap_def, kerTorusCoordinateMap_def, ← hg,
      MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc]
    exact BialgHom.centralizerHopfIdeal_comp_le _ _
  exact le_antisymm (key α) (by simpa using key (-α))

/-! ### Lie algebras -/

section Lie

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- A tangent vector lies in the Lie algebra of $`Z_G(\ker \alpha)` exactly when it is a sum of
weight vectors of {lean}`T` whose weights are multiples of {lean}`α`. -/
theorem cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.cotangentLinearEquiv (B := R) x ∈
        (T.centralizerKerHopfIdeal α).lieSubalgebra (B := R) ↔
      x ∈ ⨆ n : ℤ, Derivation.adjointWeightSpace T.coordinateMap.hom
        (Multiplicative.ofAdd (n • α)) := by
  rw [centralizerKerHopfIdeal, kerCoordinateMap,
    BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_iff,
    QuotientGroup.ker_mk']
  simp only [Subgroup.mem_zpowers_iff, iSup_exists]
  rw [iSup_comm]
  simp only [iSup_iSup_eq_right, ← ofAdd_zsmul]
  -- The sides differ only in the carrier `SplitTorus.characterGroup`, which unfolds to
  -- `Multiplicative (ULift (Fin r) →₀ ℤ)` by definition.
  exact Iff.rfl

/-- *The Lie algebra of $`Z_G(\ker \alpha)` is
$`\bigsqcup_{n \in \mathbb{Z}} \mathfrak{g}_{n\alpha}`*, the sum of the weight spaces of {lean}`T`
on the multiples of {lean}`α`, transported along cotangent duality. -/
theorem lieSubalgebra_centralizerKerHopfIdeal_toSubmodule (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    ((T.centralizerKerHopfIdeal α).lieSubalgebra (B := R)).toSubmodule =
      (⨆ n : ℤ, Derivation.adjointWeightSpace T.coordinateMap.hom
          (Multiplicative.ofAdd (n • α))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) :
          Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R]
            Derivation R H (Bialgebra.CounitAlgebra R H R)) := by
  ext d
  rw [LieSubalgebra.mem_toSubmodule, Submodule.mem_map_equiv,
    ← cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff,
    LinearEquiv.apply_symm_apply]

/-- A tangent vector lies in the Lie algebra of $`Z_G(T_{\alpha})` exactly when it is a sum of
weight vectors of {lean}`T` whose weights have a positive multiple in $`\mathbb{Z}\alpha`. -/
theorem cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerTorusHopfIdeal_iff
    (T : SplitMaximalTorus R H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    Derivation.cotangentLinearEquiv (B := R) x ∈
        (T.centralizerKerTorusHopfIdeal α).lieSubalgebra (B := R) ↔
      x ∈ ⨆ (χ : ULift.{u} (Fin r) →₀ ℤ) (_ : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, n • χ = m • α),
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ) := by
  rw [centralizerKerTorusHopfIdeal, kerTorusCoordinateMap,
    BialgHom.cotangentLinearEquiv_mem_lieSubalgebra_centralizerHopfIdeal_mapDomainBialgHom_comp_iff]
  rw [← Multiplicative.ofAdd.iSup_comp]
  simp only [ofAdd_mem_ker_kerTorusCharacterMap_iff]
  -- The sides differ only in the carrier `SplitTorus.characterGroup`, which unfolds to
  -- `Multiplicative (ULift (Fin r) →₀ ℤ)` by definition.
  exact Iff.rfl

/-- *The Lie algebra of $`Z_G(T_{\alpha})`* is the sum of the weight spaces $`\mathfrak{g}_{\chi}`
of {lean}`T` over the characters $`\chi` with a positive multiple in $`\mathbb{Z}\alpha`,
transported along cotangent duality. -/
theorem lieSubalgebra_centralizerKerTorusHopfIdeal_toSubmodule (T : SplitMaximalTorus R H r)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    ((T.centralizerKerTorusHopfIdeal α).lieSubalgebra (B := R)).toSubmodule =
      (⨆ (χ : ULift.{u} (Fin r) →₀ ℤ) (_ : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, n • χ = m • α),
          Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ)).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) :
          Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ[R]
            Derivation R H (Bialgebra.CounitAlgebra R H R)) := by
  ext d
  rw [LieSubalgebra.mem_toSubmodule, Submodule.mem_map_equiv,
    ← cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerTorusHopfIdeal_iff,
    LinearEquiv.apply_symm_apply]

end Lie

end TauCeti.SplitMaximalTorus
