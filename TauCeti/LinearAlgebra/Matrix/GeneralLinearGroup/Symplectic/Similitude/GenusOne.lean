/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import scripts.DocRoles

set_option doc.verso true

/-!
# Genus one: the level groups of $`\operatorname{GSp}_2` and the congruence subgroups of
$`\operatorname{SL}(2, \mathbb{Z})`

In genus one ($`l` a singleton) every invertible $`2 \times 2` matrix is a symplectic similitude,
with multiplier its determinant ({name}`TauCeti.GSp.eq_top_of_unique`,
{name}`TauCeti.GSp.multiplier_eq_det`). So $`\operatorname{SL}(2, \mathbb{Z})` maps into
$`\operatorname{GSp}(l \oplus l, R)` for every commutative ring $`R`, by reading an integer matrix
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` over $`R` in $`l \times l` blocks
({forward}`TauCeti.GSp.ofSL2Z`); the map is injective when $`R` has characteristic zero, for
instance $`R = \mathbb{Z}_p`.

Along a ring morphism $`f` from $`R` to {forward_lean}`ZMod N`, the level groups
$`\Gamma(f) \subseteq \Gamma_1(f) \subseteq \Gamma_0(f)` of {name}`TauCeti.GSp.Gamma`,
{name}`TauCeti.GSp.Gamma1` and {name}`TauCeti.GSp.Gamma0` pull back to Mathlib's congruence
subgroups of $`\operatorname{SL}(2, \mathbb{Z})`:

```
Γ(f) ∩ SL(2, ℤ) = Γ(N),    Γ₁(f) ∩ SL(2, ℤ) = Γ₁(N),    Γ₀(f) ∩ SL(2, ℤ) = Γ₀(N).
```

The reason is that every ring morphism out of $`\mathbb{Z}` is the cast, so $`f` reduces an integer
entry exactly as {forward_lean}`ZMod N` does; and the similitude condition $`c(\gamma) \equiv 1` in
$`\Gamma_0(f)` is automatic on $`\operatorname{SL}(2, \mathbb{Z})`, where the multiplier is the
determinant $`1`. For $`R = \mathbb{Z}_p` and $`f` the map {name}`PadicInt.toZModPow` $`m` these are
Scholze's level groups $`\Gamma(p^m) \subseteq \Gamma_1(p^m) \subseteq \Gamma_0(p^m)` of
$`\operatorname{GL}_2(\mathbb{Z}_p) = \operatorname{GSp}_2(\mathbb{Z}_p)`, and $`N = p^m`. On all of
$`\operatorname{GL}_2(\mathbb{Z}_p)` the group $`\Gamma_0(p^m)` differs from the classical
$`\Gamma_0(p^m)` by the condition $`\det \gamma \equiv 1 \bmod p^m`; on
$`\operatorname{SL}(2, \mathbb{Z})` the two agree.

## Main definitions

* {forward}`TauCeti.GSp.ofSL2Z`: the morphism from $`\operatorname{SL}(2, \mathbb{Z})` to
  $`\operatorname{GSp}(l \oplus l, R)` in genus one.

## Main results

* {forward}`TauCeti.GSp.coe_ofSL2Z`: the image of $`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` is
  the block matrix with blocks $`a`, $`b`, $`c`, $`d`.
* {forward}`TauCeti.GSp.ofSL2Z_injective`: the morphism is injective in characteristic zero.
* {forward}`TauCeti.GSp.comap_ofSL2Z_Gamma`, {forward}`TauCeti.GSp.comap_ofSL2Z_Gamma1`,
  {forward}`TauCeti.GSp.comap_ofSL2Z_Gamma0`: the level groups along $`f` from $`R` to
  {forward_lean}`ZMod N` pull back to {forward_lean}`CongruenceSubgroup.Gamma N`,
  {forward_lean}`CongruenceSubgroup.Gamma1 N` and {forward_lean}`CongruenceSubgroup.Gamma0 N`.
* {forward}`TauCeti.GSp.ofSL2Z_mem_Gamma_iff`, {forward}`TauCeti.GSp.ofSL2Z_mem_Gamma1_iff`,
  {forward}`TauCeti.GSp.ofSL2Z_mem_Gamma0_iff`: the same comparisons as membership criteria.

## References

* P. Scholze, _On torsion in the cohomology of locally symmetric varieties_, Ann. of Math. 182
  (2015), §3.1, Definition 3.1.1 and the sentences after it.
-/

public section

open Matrix MatrixGroups

namespace TauCeti

namespace GSp

variable (l : Type*) [DecidableEq l] [Fintype l] [Unique l] (R : Type*) [CommRing R]

/-- The identification of $`l \oplus l` with {lean}`Fin 2` for a singleton {lean}`l`, sending the
left copy to $`0` and the right copy to $`1`. -/
private def sumEquivFinTwo : l ⊕ l ≃ Fin 2 :=
  (Equiv.sumCongr (Equiv.ofUnique l (Fin 1)) (Equiv.ofUnique l (Fin 1))).trans finSumFinEquiv

omit [DecidableEq l] [Fintype l] in
@[simp]
private theorem sumEquivFinTwo_inl (i : l) : sumEquivFinTwo l (Sum.inl i) = 0 :=
  (rfl)

omit [DecidableEq l] [Fintype l] in
@[simp]
private theorem sumEquivFinTwo_inr (i : l) : sumEquivFinTwo l (Sum.inr i) = 1 :=
  (rfl)

/-- *$`\operatorname{SL}(2, \mathbb{Z})` in the genus-one similitude group*: an integer matrix
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of determinant one, read over {lean}`R` with
$`l \times l` blocks $`a`, $`b`, $`c`, $`d` ({forward}`TauCeti.GSp.coe_ofSL2Z`). It is a similitude
because in genus one every invertible matrix is one ({name}`TauCeti.GSp.eq_top_of_unique`), and it
is injective in characteristic zero ({forward}`TauCeti.GSp.ofSL2Z_injective`). -/
noncomputable def ofSL2Z : SL(2, ℤ) →* GSp l R :=
  (((GeneralLinearGroup.reindex R (sumEquivFinTwo l).symm).toMonoidHom.comp
      (SpecialLinearGroup.mapGL R)).codRestrict (GSp l R)) fun _ ↦ (eq_top_of_unique l R).ge trivial

variable {l R}

/-- The image of $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` is {lean}`γ` over {lean}`R`
({name}`Matrix.SpecialLinearGroup.mapGL`), with its indices {lean}`Fin 2` read in $`l \oplus l`. -/
private theorem coe_ofSL2Z_eq_submatrix (γ : SL(2, ℤ)) :
    ((ofSL2Z l R γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (SpecialLinearGroup.mapGL R γ : Matrix (Fin 2) (Fin 2) R).submatrix (sumEquivFinTwo l)
        (sumEquivFinTwo l) :=
  (rfl)

/-- The entries of the image of $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`: the $`(x, y)` entry
is the corresponding entry of {lean}`γ`, cast to {lean}`R`. -/
private theorem coe_ofSL2Z_apply (γ : SL(2, ℤ)) (x y : l ⊕ l) :
    ((ofSL2Z l R γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) x y =
      (γ (sumEquivFinTwo l x) (sumEquivFinTwo l y) : R) :=
  (rfl)

/-- *The image of
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \operatorname{SL}(2, \mathbb{Z})`* is the block
matrix with constant $`l \times l` blocks $`a`, $`b`, $`c`, $`d`, cast to {lean}`R`. -/
@[simp]
theorem coe_ofSL2Z (γ : SL(2, ℤ)) :
    ((ofSL2Z l R γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (of fun _ _ ↦ (γ 0 0 : R)) (of fun _ _ ↦ (γ 0 1 : R))
        (of fun _ _ ↦ (γ 1 0 : R)) (of fun _ _ ↦ (γ 1 1 : R)) := by
  ext (x | x) (y | y) <;> simp [coe_ofSL2Z_apply]

/-- The image of $`\gamma \in \operatorname{SL}(2, \mathbb{Z})` has multiplier $`1`. -/
@[simp]
theorem multiplier_ofSL2Z (γ : SL(2, ℤ)) : multiplier l R (ofSL2Z l R γ) = 1 := by
  rw [multiplier_eq_det]
  ext
  simp [-coe_ofSL2Z, coe_ofSL2Z_eq_submatrix, ← Int.cast_det]

/-- The morphism from $`\operatorname{SL}(2, \mathbb{Z})` to $`\operatorname{GSp}(l \oplus l, R)`
commutes with change of value ring. -/
@[simp]
theorem map_ofSL2Z {S : Type*} [CommRing S] (f : R →+* S) (γ : SL(2, ℤ)) :
    map l f (ofSL2Z l R γ) = ofSL2Z l S γ := by
  ext x y
  simp [coe_ofSL2Z_apply]

/-- *$`\operatorname{SL}(2, \mathbb{Z})` embeds in the genus-one similitude group over a ring of
characteristic zero*, such as $`\mathbb{Z}_p`. -/
theorem ofSL2Z_injective [CharZero R] : Function.Injective (ofSL2Z l R) :=
  fun _ _ h ↦ SpecialLinearGroup.mapGL_injective
    ((GeneralLinearGroup.reindex R (sumEquivFinTwo l).symm).injective (congrArg Subtype.val h))

/-! ### The level groups on $`\operatorname{SL}(2, \mathbb{Z})` -/

variable {N : ℕ} (f : R →+* ZMod N)

/-- *$`\Gamma(f) \cap \operatorname{SL}(2, \mathbb{Z}) = \Gamma(N)`*: an element of
$`\operatorname{SL}(2, \mathbb{Z})` reduces to the identity along {lean}`f : R →+* ZMod N` exactly
when it lies in Mathlib's principal congruence subgroup of level {lean}`N`. For
$`f` the map {name}`PadicInt.toZModPow` $`m` this is
$`\Gamma(p^m) \cap \operatorname{SL}(2, \mathbb{Z}) = \Gamma(p^m)`. -/
theorem comap_ofSL2Z_Gamma : (Gamma l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma_mem,
    ← fromBlocks_one, fromBlocks_map, fromBlocks_inj]
  simp only [← Matrix.ext_iff, map_apply, of_apply, Matrix.one_apply_eq, Matrix.zero_apply,
    map_intCast, Unique.forall_iff]

/-- *$`\Gamma_1(f) \cap \operatorname{SL}(2, \mathbb{Z}) = \Gamma_1(N)`*: an element
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of $`\operatorname{SL}(2, \mathbb{Z})` reduces to
$`\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}` along {lean}`f : R →+* ZMod N` exactly when
$`a \equiv d \equiv 1` and $`c \equiv 0` modulo {lean}`N`. -/
theorem comap_ofSL2Z_Gamma1 :
    (Gamma1 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma1 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma1_iff, coe_ofSL2Z, CongruenceSubgroup.Gamma1_mem]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, ← Matrix.ext_iff,
    map_apply, of_apply, Matrix.one_apply_eq, Matrix.zero_apply, map_intCast, Unique.forall_iff]
  tauto

/-- *$`\Gamma_0(f) \cap \operatorname{SL}(2, \mathbb{Z}) = \Gamma_0(N)`*: an element
$`\begin{pmatrix} a & b \\ c & d \end{pmatrix}` of $`\operatorname{SL}(2, \mathbb{Z})` reduces to a
block upper-triangular matrix of multiplier $`1` along {lean}`f : R →+* ZMod N` exactly when
$`c \equiv 0` modulo {lean}`N`. The multiplier condition is automatic, the multiplier being the
determinant $`1`. -/
theorem comap_ofSL2Z_Gamma0 :
    (Gamma0 l f).comap (ofSL2Z l R) = CongruenceSubgroup.Gamma0 N := by
  ext γ
  rw [Subgroup.mem_comap, mem_Gamma0_iff, multiplier_ofSL2Z, coe_ofSL2Z,
    CongruenceSubgroup.Gamma0_mem]
  simp only [toBlocks_fromBlocks₂₁, ← Matrix.ext_iff, map_apply, of_apply, Matrix.zero_apply,
    map_intCast, Unique.forall_iff, Units.val_one, map_one, and_true]

-- Fire before the general `mem_Gamma_iff`, `mem_Gamma1_iff` and `mem_Gamma0_iff`, which would
-- unfold membership into block-matrix equations.
/-- *Membership of $`\operatorname{SL}(2, \mathbb{Z})` in $`\Gamma(f)`*: the image of {lean}`γ`
reduces to the identity along {lean}`f : R →+* ZMod N` exactly when {lean}`γ` lies in Mathlib's
principal congruence subgroup $`\Gamma(N)`. -/
@[simp high]
theorem ofSL2Z_mem_Gamma_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma l f ↔ γ ∈ CongruenceSubgroup.Gamma N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma f) γ

/-- *Membership of $`\operatorname{SL}(2, \mathbb{Z})` in $`\Gamma_1(f)`*: the image of {lean}`γ`
lies in $`\Gamma_1(f)` exactly when {lean}`γ` lies in Mathlib's congruence subgroup $`\Gamma_1(N)`.
-/
@[simp high]
theorem ofSL2Z_mem_Gamma1_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma1 l f ↔ γ ∈ CongruenceSubgroup.Gamma1 N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma1 f) γ

/-- *Membership of $`\operatorname{SL}(2, \mathbb{Z})` in $`\Gamma_0(f)`*: the image of {lean}`γ`
lies in $`\Gamma_0(f)` exactly when {lean}`γ` lies in Mathlib's congruence subgroup $`\Gamma_0(N)`.
-/
@[simp high]
theorem ofSL2Z_mem_Gamma0_iff {γ : SL(2, ℤ)} :
    ofSL2Z l R γ ∈ Gamma0 l f ↔ γ ∈ CongruenceSubgroup.Gamma0 N :=
  Subgroup.ext_iff.mp (comap_ofSL2Z_Gamma0 f) γ

end GSp

end TauCeti
