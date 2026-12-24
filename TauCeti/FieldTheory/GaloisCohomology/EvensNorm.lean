/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Character
public import TauCeti.FieldTheory.GaloisCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Identities
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The Evens norm of a quadratic field extension

A quadratic extension $`L/K` and a $`K`-algebra embedding $`\sigma : L \to K^s` identify $`G_L`
with the open subgroup $`\operatorname{galoisSubgroup}(K, L, \sigma)` of $`G_K`, which has index
two. This file defines the index-two Evens norm
$`H^1(G_L, \mathbb{F}_2) \to H^2(G_K, \mathbb{F}_2)` along $`L/K`, with trivial $`\mathbb{F}_2`
coefficients, as the transport along
$`\operatorname{galoisF2Iso}(K, L, \sigma)` followed by the norm
{name}`TauCeti.ContCohomology.evensNormIndexTwo` of that index-two subgroup. It is the companion of
{name}`TauCeti.galoisRes` and {name}`TauCeti.galoisCor`, and like them it is a reading of the
subgroup operation, not a second construction of it.

The norm multiplies the degree by the index, so the signature is the index-two case only: for a
cubic extension the target would be $`H^3`. Like the subgroup norm,
{forward (full := TauCeti.galoisEvens)}`galoisEvens` is a function and not an additive map.

The index-two Evens identities are then read on the $`L/K` side, with restriction
{forward_lean (ns := TauCeti)}`galoisRes`, corestriction {forward_lean (ns := TauCeti)}`galoisCor`,
the conjugate class {forward_lean (ns := TauCeti)}`galoisConj` and the quadratic character
$`\chi_{L/K}` = {name}`TauCeti.galoisCharacter`:

```
res N^{Ev}(x)       = x ⌣ galoisConj x,
N^{Ev}(x + y)       = N^{Ev}(x) + N^{Ev}(y) + cor (x ⌣ galoisConj y),
N^{Ev}(res y)       = y ⌣ y + χ_{L/K} ⌣ y.
```

Each is the transport through {forward_lean (ns := TauCeti)}`galoisF2Iso` of the corresponding
identity for {name}`TauCeti.ContCohomology.evensNormIndexTwo`, using that
{forward_lean (ns := TauCeti)}`galoisConj` is the transport of {name}`OpenSubgroup.evensConj`
({name}`TauCeti.galoisConj_evensConj`). Finally,
{forward (full := TauCeti.galoisEvens)}`galoisEvens` does not depend on the embedding $`\sigma`: two
embeddings identify $`G_L` with the fixing subgroup by maps differing by an inner automorphism of
$`G_K`, under which the index-two norm is invariant.

## Main definitions

* {forward}`TauCeti.galoisEvens`: the Evens norm from $`G_L` to $`G_K` on
  $`\mathbb{F}_2`-cohomology, for a quadratic extension.

## Main results

* {forward}`TauCeti.galoisEvens_galoisF2Iso_hom`: read on the open subgroup,
  {forward (full := TauCeti.galoisEvens)}`galoisEvens` is the index-two norm
  {name}`TauCeti.ContCohomology.evensNormIndexTwo` of
  $`\operatorname{galoisSubgroup}(K, L, \sigma)`.
* {forward}`TauCeti.galoisRes_galoisEvens`:
  $`\operatorname{res} N^{Ev}(x) = x \smile \operatorname{galoisConj}(x)`.
* {forward}`TauCeti.galoisEvens_add`:
  $`N^{Ev}(x + y) = N^{Ev}(x) + N^{Ev}(y) + \operatorname{cor}(x \smile \operatorname{galoisConj}(y))`.
* {forward}`TauCeti.galoisEvens_galoisRes`:
  $`N^{Ev}(\operatorname{res}(y)) = y \smile y + \chi_{L/K} \smile y`.
* {forward}`TauCeti.galoisEvens_embedding_independent`:
  {forward (full := TauCeti.galoisEvens)}`galoisEvens` does not depend on the embedding.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer.
  Math. Soc. *108* (1963), 54–65.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313, Lemma 2.4, for the index-two identities.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed.,
  Chapter I, §5, for the open subgroup associated to a finite extension.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-- The Evens norm $`H^1(G_L, \mathbb{F}_2) \to H^2(G_K, \mathbb{F}_2)` of the quadratic extension
$`L/K`, relative to {lean}`σ`. It is the canonical identification of $`G_L` with the index-two open
subgroup {lean}`galoisSubgroup K L σ`, followed by the index-two Evens norm of that subgroup. -/
def galoisEvens (hL : Module.finrank K L = 2)
    (x : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup L))) :
    continuousCohomology 2 (trivialF2 (AbsoluteGaloisGroup K)) :=
  evensNormIndexTwo (galoisSubgroup K L σ) ((galoisSubgroup_index K L σ).trans hL)
    ((galoisF2Iso K L σ 1).inv x)

/-- The definition of the field-extension Evens norm as transport to the open subgroup followed by
the index-two Evens norm of that subgroup. -/
theorem galoisEvens_def (hL : Module.finrank K L = 2)
    (x : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup L))) :
    galoisEvens K L σ hL x =
      evensNormIndexTwo (galoisSubgroup K L σ) ((galoisSubgroup_index K L σ).trans hL)
        ((galoisF2Iso K L σ 1).inv x) :=
  (rfl)

/-- Read on the open subgroup, the field-extension Evens norm is the index-two Evens norm of
{lean}`galoisSubgroup K L σ`: the norm of the transport of a class
$`y \in H^1(\operatorname{galoisSubgroup}(K, L, \sigma), \mathbb{F}_2)` to $`G_L` is
$`\operatorname{evensNormIndexTwo}(y)`. -/
theorem galoisEvens_galoisF2Iso_hom (hL : Module.finrank K L = 2)
    (y : continuousCohomology 1 (trivialF2 ↥(galoisSubgroup K L σ).toSubgroup)) :
    galoisEvens K L σ hL ((galoisF2Iso K L σ 1).hom y) =
      evensNormIndexTwo (galoisSubgroup K L σ) ((galoisSubgroup_index K L σ).trans hL) y := by
  rw [galoisEvens_def, Iso.hom_inv_id_apply]

/-! ### The index-two identities -/

/-- *Restriction of the Evens norm of a quadratic extension*:
$`\operatorname{res} N^{Ev}(x) = x \smile \operatorname{galoisConj}(x)` in
$`H^2(G_L, \mathbb{F}_2)`, for $`x \in H^1(G_L, \mathbb{F}_2)`. -/
theorem galoisRes_galoisEvens (hL : Module.finrank K L = 2)
    (x : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup L))) :
    galoisRes K L σ 2 (galoisEvens K L σ hL x) =
      (trivialF2TopPairing (AbsoluteGaloisGroup L)).cup 1 1 x (galoisConj K L σ 1 x) := by
  rw [galoisRes_def, galoisEvens_def, ConcreteCategory.comp_apply,
    trivialF2ResMap_evensNormIndexTwo, galoisConj_evensConj K L σ hL,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact (galoisF2Iso_hom_cup K L σ 1 1 _ _).trans (by rw [Iso.inv_hom_id_apply])

/-- *Polarization of the Evens norm of a quadratic extension*:
$`N^{Ev}(x + y) = N^{Ev}(x) + N^{Ev}(y) + \operatorname{cor}(x \smile \operatorname{galoisConj}(y))`
in $`H^2(G_K, \mathbb{F}_2)`, for $`x, y \in H^1(G_L, \mathbb{F}_2)`. The cross term involves the
*conjugate* of {lean}`y`. -/
theorem galoisEvens_add (hL : Module.finrank K L = 2)
    (x y : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup L))) :
    galoisEvens K L σ hL (x + y) =
      galoisEvens K L σ hL x + galoisEvens K L σ hL y +
        galoisCor K L σ 2
          ((trivialF2TopPairing (AbsoluteGaloisGroup L)).cup 1 1 x (galoisConj K L σ 1 y)) := by
  have h := evensNormIndexTwo_polarization (galoisSubgroup K L σ)
    ((galoisSubgroup_index K L σ).trans hL) ((galoisF2Iso K L σ 1).inv x)
    ((galoisF2Iso K L σ 1).inv y)
  rw [sub_sub, sub_eq_iff_eq_add'] at h
  rw [galoisEvens_def, galoisEvens_def, galoisEvens_def, map_add, h, galoisCor_def,
    ConcreteCategory.comp_apply, galoisConj_evensConj K L σ hL,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  congr 2
  exact ((galoisF2Iso_inv_cup K L σ 1 1 _ _).trans (by rw [Iso.hom_inv_id_apply])).symm

/-- *The Evens norm of a restricted class*: for a quadratic extension $`L/K` and
$`y \in H^1(G_K, \mathbb{F}_2)`, $`N^{Ev}(\operatorname{res}(y)) = y \smile y + \chi_{L/K} \smile y`
in $`H^2(G_K, \mathbb{F}_2)`, where $`\chi_{L/K}` is the quadratic character
{name}`galoisCharacter`. -/
theorem galoisEvens_galoisRes (hL : Module.finrank K L = 2)
    (y : continuousCohomology 1 (trivialF2 (AbsoluteGaloisGroup K))) :
    galoisEvens K L σ hL (galoisRes K L σ 1 y) =
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 y y +
        (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1 (galoisCharacter K L σ hL) y := by
  rw [galoisRes_def, ConcreteCategory.comp_apply, galoisEvens_galoisF2Iso_hom,
    evensNormIndexTwo_trivialF2ResMap, galoisCharacter_def]

/-! ### Independence of the embedding -/

/-- *The Evens norm of a quadratic extension does not depend on the embedding*: two
{lean}`K`-embeddings $`\sigma, \tau` of $`L` into $`K^s` induce the same norm
$`H^1(G_L, \mathbb{F}_2) \to H^2(G_K, \mathbb{F}_2)`. The two identifications of $`G_L` with its
fixing subgroup differ by an inner automorphism of $`G_K`, and the index-two norm is invariant under
conjugation. -/
theorem galoisEvens_embedding_independent (τ : L →ₐ[K] SeparableClosure K)
    (hL : Module.finrank K L = 2) :
    galoisEvens K L σ hL = galoisEvens K L τ hL := by
  obtain ⟨γ, hγ⟩ := exists_galoisSubgroupComparison_eq_conj K L σ τ
  let κ : (galoisSubgroup K L τ).toSubgroup →ₜ* (galoisSubgroup K L σ).toSubgroup :=
    (galoisSubgroupComparison K L σ τ).toContinuousMonoidHom
  have hinv : (galoisF2Iso K L τ 1).inv = (galoisF2Iso K L σ 1).inv ≫ trivialF2Map κ 1 := by
    rw [galoisF2Iso_inv, galoisF2Iso_inv, ← trivialF2Map_comp]
    congr 1
    ext v
    simp [κ, ContinuousMulEquiv.coe_toContinuousMonoidHom]
  ext x
  rw [galoisEvens_def, galoisEvens_def, hinv, ConcreteCategory.comp_apply,
    evensNormIndexTwo_comp_of_conj _ _ _ _ γ κ hγ]

end TauCeti
