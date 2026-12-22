/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.ModuleCat.QuotSMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bockstein complex and the reduction of principal décalage

Let $`R` be a commutative ring, $`f \in R`, and $`C` a $`\mathbb{Z}`-graded cochain complex of
$`R`-modules on whose terms multiplication by $`f` is injective. The *Bockstein map*
$`\beta : H^n(C / f) \longrightarrow H^{n+1}(C / f)` is the connecting map of the short exact
sequence $`0 \longrightarrow C / f \longrightarrow C / f^2 \longrightarrow C / f \longrightarrow 0`.
On classes, if $`d x = f y` in $`C` then $`\beta [x] = [y]`; since then $`f d y = d d x = 0`, $`y`
is a cocycle of $`C`, so $`\beta \circ \beta = 0`. The modules $`H^n(C / f)` with the differential
$`\beta` form the *Bockstein complex* $`(H\cdot(C / f), \beta)`.

The principal décalage $`E_f(C)`, whose degree-$`n` term is $`\{x \in C^n \mid d x \in f C^{n+1}\}`
with differential $`x \mapsto d x / f`, recovers the Bockstein complex after reduction modulo $`f`:
sending $`x` to the class of its reduction is a cochain map
$`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)`, and it is a quasi-isomorphism, natural in
$`C`. As the terms of $`C` and of $`E_f(C)` are $`f`-torsion-free, the reductions modulo $`f` model
derived reductions $`- \otimes^L R / (f)` when $`f` is a nonzerodivisor of $`R`; this is the
principal case of the comparison
$`(L\eta_f C) \otimes^L R / (f) \simeq (H\cdot(C \otimes^L R / (f)), \beta)` of
Bhatt–Morrow–Scholze. It makes décalage computable modulo $`f`: a cochain map that is a
quasi-isomorphism modulo $`f` induces an isomorphism of Bockstein complexes, so it remains a
quasi-isomorphism modulo $`f` after applying $`E_f`.

For $`R = \mathbb{Z}` and $`f = p`, these are the constructions of
{module -checked}`TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Bockstein` for
complexes of abelian groups.

## Main definitions

* {forward}`CochainComplex.moduleCatBockstein`: the Bockstein map
  $`\beta : H^n(C / f) \longrightarrow H^{n+1}(C / f)`.
* {forward}`CochainComplex.principalDecalageToCycles`: the map sending $`x \in E_f(C)^n` to the
  cocycle of $`C / f` given by its reduction.
* {forward}`CochainComplex.moduleCatBocksteinComplex`: the Bockstein complex
  $`(H\cdot(C / f), \beta)`.
* {forward}`CochainComplex.moduleCatBocksteinComplexMap`: the cochain map of Bockstein complexes
  induced by a cochain map $`C \longrightarrow D`.
* {forward}`CochainComplex.principalDecalageToBocksteinComplex`: the cochain map
  $`E_f(C) \longrightarrow (H\cdot(C / f), \beta)`, $`x \mapsto [x]`.
* {forward}`CochainComplex.principalDecalageQuotToBocksteinComplex`: the induced cochain map
  $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)`.

## Main results

* {forward}`CochainComplex.moduleCatBockstein_homologyπ`: if $`d x = f y`, then $`\beta [x] = [y]`.
* {forward}`CochainComplex.moduleCatBockstein_comp_moduleCatBockstein`: $`\beta \circ \beta = 0`.
* {forward}`CochainComplex.homologyMap_comp_moduleCatBockstein`: $`\beta` is natural in $`C`.
* {forward}`CochainComplex.quasiIso_principalDecalageQuotToBocksteinComplex`:
  $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` is a quasi-isomorphism.
* {forward}`CochainComplex.moduleCatQuotSMulTopMap_comp_principalDecalageQuotToBocksteinComplex`: it
  is natural in $`C`.
* {forward}`CochainComplex.quasiIso_moduleCatQuotSMulTopMap_principalDecalageMap`: if
  $`\varphi : C \longrightarrow D` is a quasi-isomorphism modulo $`f`, then so is $`E_f(\varphi)`.

## References

* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Publ. Math. IHÉS 128 (2018),
  arXiv:1602.03148, Proposition 6.12 and its proof.
* B. Bhatt, J. Lurie, A. Mathew, _Revisiting the de Rham–Witt complex_, Astérisque 424 (2021),
  arXiv:1805.05501, Construction 2.4.4, Proposition 2.4.5 and Corollary 2.4.6.
-/

public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ} {f : R}
  (hC : ∀ n, IsSMulRegular (C.X n) f)

section Bockstein

variable (f) in
/-- The *Bockstein map* $`\beta : H^n(C / f) \longrightarrow H^{n+1}(C / f)`, the connecting map of
the short exact sequence
$`0 \longrightarrow C / f \longrightarrow C / f^2 \longrightarrow C / f \longrightarrow 0` whose
maps are multiplication by {lean}`f` and the projection. -/
noncomputable def moduleCatBockstein (n : ℤ) :
    (C.moduleCatQuotSMulTop f).homology n ⟶ (C.moduleCatQuotSMulTop f).homology (n + 1) :=
  (C.moduleCatQuotSMulTopShortComplex_shortExact (sq f).symm hC).δ n (n + 1) rfl

/-- *The Bockstein map on classes.* If $`x \in C^n` and $`y \in C^{n+1}` satisfy $`d x = f y`, then
the Bockstein map sends the class of the reduction of {lean}`x` to the class of the reduction of
{lean}`y`. -/
lemma moduleCatBockstein_homologyπ {n : ℤ} (z : (C.moduleCatQuotSMulTop f).cycles n) (x : C.X n)
    (hx : (C.moduleCatToQuotSMulTop f).f n x = (C.moduleCatQuotSMulTop f).iCycles n z)
    (w : (C.moduleCatQuotSMulTop f).cycles (n + 1)) (y : C.X (n + 1))
    (hy : (C.moduleCatToQuotSMulTop f).f (n + 1) y =
      (C.moduleCatQuotSMulTop f).iCycles (n + 1) w)
    (hxy : C.d n (n + 1) x = f • y) :
    C.moduleCatBockstein f hC n ((C.moduleCatQuotSMulTop f).homologyπ n z) =
      (C.moduleCatQuotSMulTop f).homologyπ (n + 1) w := by
  refine (C.moduleCatQuotSMulTopShortComplex_shortExact (sq f).symm hC).moduleCat_δ_homologyπ
    n (n + 1) rfl z ((C.moduleCatToQuotSMulTop (f ^ 2)).f n x) ?_ w ?_
  · exact (C.moduleCatQuotSMulTopProj_f_apply (sq f).symm x).trans hx
  · have h := C.moduleCatQuotSMulTopSMul_f_apply (sq f).symm y
    rw [hy, ← hxy] at h
    exact h.trans (moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply x).symm

variable (f) in
/-- An element $`x` of the principal décalage $`E_f(C)^n` reduces to a cocycle of $`C / f`, since
$`d x \in f C^{n+1}`. -/
noncomputable def principalDecalageToCycles (n : ℤ) :
    (C.principalDecalage f hC).X n ⟶ (C.moduleCatQuotSMulTop f).cycles n :=
  (C.moduleCatQuotSMulTop f).liftCycles
    (ModuleCat.ofHom (X := (C.principalDecalage f hC).X n) (Y := C.X n)
      (C.decalageSubmodule f n).subtype ≫ (C.moduleCatToQuotSMulTop f).f n) (n + 1)
    (by simp) (by
      ext x
      obtain ⟨y, hy⟩ := (C.mem_decalageSubmodule_iff f).1 x.property
      simp [← hy])

/-- The cocycle {lean}`principalDecalageToCycles f hC n x` of $`C / f` is the reduction of
{lean}`x`. -/
@[simp]
lemma iCycles_principalDecalageToCycles_apply {n : ℤ} (x : C.decalageSubmodule f n) :
    (C.moduleCatQuotSMulTop f).iCycles n (C.principalDecalageToCycles f hC n x) =
      (C.moduleCatToQuotSMulTop f).f n x.val := by
  rw [← ModuleCat.comp_apply, principalDecalageToCycles, liftCycles_i]
  simp

/-- Every cocycle of $`C / f` is the reduction of an element of $`E_f(C)`. -/
lemma principalDecalageToCycles_surjective (n : ℤ) :
    Function.Surjective (C.principalDecalageToCycles f hC n) := by
  intro z
  obtain ⟨x, hx, t, ht⟩ := exists_moduleCatToQuotSMulTop_eq_iCycles (n + 1) z
  exact ⟨⟨x, mem_decalageSubmodule_of_smul_eq ht⟩,
    (C.moduleCatQuotSMulTop f).moduleCat_iCycles_injective n
      ((C.iCycles_principalDecalageToCycles_apply hC _).trans hx)⟩

/-- The reductions modulo {lean}`f` are killed by {lean}`f`. -/
@[simp]
lemma smul_principalDecalageToCycles_apply {n : ℤ} (x : C.decalageSubmodule f n) :
    f • C.principalDecalageToCycles f hC n x = 0 :=
  (C.moduleCatQuotSMulTop f).moduleCat_iCycles_injective n (by
    rw [map_smul, iCycles_principalDecalageToCycles_apply, smul_moduleCatToQuotSMulTop_f_apply,
      map_zero])

/-- The reduction of the multiple $`f \cdot w \in E_f(C)^n` of any $`w \in C^n` is zero. -/
@[simp]
lemma principalDecalageToCycles_mk_smul {n : ℤ} (w : C.X n) :
    C.principalDecalageToCycles f hC n ⟨f • w, smul_mem_decalageSubmodule f w⟩ = 0 :=
  (C.moduleCatQuotSMulTop f).moduleCat_iCycles_injective n (by
    rw [iCycles_principalDecalageToCycles_apply, map_zero]
    exact (map_smul _ f w).trans (smul_moduleCatToQuotSMulTop_f_apply w))

/-- The class of the reduction of $`x \in E_f(C)^{n+1}` vanishes in $`H^{n+1}(C / f)` iff {lean}`x`
is congruent to a coboundary modulo {lean}`f`: $`f s = x - d w` for some $`w \in C^n` and
$`s \in C^{n+1}`. -/
lemma homologyπ_principalDecalageToCycles_eq_zero_iff {n : ℤ}
    (x : C.decalageSubmodule f (n + 1)) :
    (C.moduleCatQuotSMulTop f).homologyπ (n + 1) (C.principalDecalageToCycles f hC (n + 1) x) = 0 ↔
      ∃ (w : C.X n) (s : C.X (n + 1)), f • s = x.val - C.d n (n + 1) w := by
  rw [moduleCat_homologyπ_eq_zero_iff_exists_d_eq _
      (by simp : (ComplexShape.up ℤ).prev (n + 1) = n),
    (C.moduleCatToQuotSMulTop_f_surjective f n).exists]
  refine exists_congr fun w ↦ ?_
  rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply,
    iCycles_principalDecalageToCycles_apply, eq_comm, moduleCatToQuotSMulTop_f_apply_eq_iff]

/-- *The Bockstein map on $`E_f(C)`.* For $`x \in E_f(C)^n`, the Bockstein map sends the class of
{lean}`x` modulo {lean}`f` to the class of $`d x / f` modulo {lean}`f`. -/
lemma moduleCatBockstein_homologyπ_principalDecalageToCycles_apply {n : ℤ}
    (x : C.decalageSubmodule f n) :
    C.moduleCatBockstein f hC n
        ((C.moduleCatQuotSMulTop f).homologyπ n (C.principalDecalageToCycles f hC n x)) =
      (C.moduleCatQuotSMulTop f).homologyπ (n + 1)
        (C.principalDecalageToCycles f hC (n + 1) (principalDecalageD hC n x)) :=
  C.moduleCatBockstein_homologyπ hC _ x (C.iCycles_principalDecalageToCycles_apply hC x).symm _ _
    (C.iCycles_principalDecalageToCycles_apply hC _).symm (smul_principalDecalageD hC n x).symm

/-- *The Bockstein map squares to zero.* If $`d x = f y`, then $`f d y = d d x = 0`, so $`y` is a
cocycle of {lean}`C` and $`\beta [y] = 0`. -/
@[reassoc (attr := simp)]
lemma moduleCatBockstein_comp_moduleCatBockstein (n : ℤ) :
    C.moduleCatBockstein f hC n ≫ C.moduleCatBockstein f hC (n + 1) = 0 := by
  ext c
  obtain ⟨z, rfl⟩ := (C.moduleCatQuotSMulTop f).moduleCat_homologyπ_surjective n c
  obtain ⟨x, rfl⟩ := C.principalDecalageToCycles_surjective hC n z
  have h : principalDecalageD hC (n + 1) (principalDecalageD hC n x) = 0 :=
    LinearMap.congr_fun (principalDecalageD_comp_principalDecalageD hC n) x
  rw [ModuleCat.comp_apply, moduleCatBockstein_homologyπ_principalDecalageToCycles_apply,
    moduleCatBockstein_homologyπ_principalDecalageToCycles_apply, h, map_zero, map_zero]
  simp

section Naturality

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- The Bockstein map is natural in {lean}`C`. -/
@[reassoc (attr := simp)]
lemma homologyMap_comp_moduleCatBockstein (φ : C ⟶ D) (n : ℤ) :
    homologyMap (moduleCatQuotSMulTopMap f φ) n ≫ D.moduleCatBockstein f hD n =
      C.moduleCatBockstein f hC n ≫ homologyMap (moduleCatQuotSMulTopMap f φ) (n + 1) :=
  (HomologySequence.δ_naturality (moduleCatQuotSMulTopShortComplexMap (sq f).symm φ)
    (C.moduleCatQuotSMulTopShortComplex_shortExact (sq f).symm hC)
    (D.moduleCatQuotSMulTopShortComplex_shortExact (sq f).symm hD) n (n + 1) rfl).symm

/-- The reduction of elements of the principal décalage is natural in {lean}`C`. -/
@[reassoc]
lemma principalDecalageToCycles_comp_cyclesMap (φ : C ⟶ D) (n : ℤ) :
    C.principalDecalageToCycles f hC n ≫ cyclesMap (moduleCatQuotSMulTopMap f φ) n =
      (principalDecalageMap hC hD φ).f n ≫ D.principalDecalageToCycles f hD n := by
  ext x
  refine (D.moduleCatQuotSMulTop f).moduleCat_iCycles_injective n ?_
  simp [moduleCat_iCycles_cyclesMap_apply, C.iCycles_principalDecalageToCycles_apply hC x,
    D.iCycles_principalDecalageToCycles_apply hD, principalDecalageMap_f_apply hC hD φ n x]

end Naturality

end Bockstein

section BocksteinComplex

variable (C f) in
/-- The *Bockstein complex* $`(H\cdot(C / f), \beta)`: the cohomology modules of $`C / f`, with the
Bockstein map as differential. -/
noncomputable abbrev moduleCatBocksteinComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ (C.moduleCatQuotSMulTop f).homology n) (C.moduleCatBockstein f hC)
    (C.moduleCatBockstein_comp_moduleCatBockstein hC)

lemma moduleCatBocksteinComplex_d (n : ℤ) :
    (C.moduleCatBocksteinComplex f hC).d n (n + 1) = C.moduleCatBockstein f hC n :=
  CochainComplex.of_d (fun n ↦ (C.moduleCatQuotSMulTop f).homology n) (C.moduleCatBockstein f hC) n

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- The cochain map $`(H\cdot(C / f), \beta) \longrightarrow (H\cdot(D / f), \beta)` induced by a
cochain map $`\varphi : C \longrightarrow D`: in degree $`n` it is the map induced by {lean}`φ` on
$`H^n(C / f)`. -/
noncomputable def moduleCatBocksteinComplexMap (φ : C ⟶ D) :
    C.moduleCatBocksteinComplex f hC ⟶ D.moduleCatBocksteinComplex f hD :=
  CochainComplex.ofHom (fun n ↦ homologyMap (moduleCatQuotSMulTopMap f φ) n) fun n ↦ by
    rw [moduleCatBocksteinComplex_d, moduleCatBocksteinComplex_d,
      homologyMap_comp_moduleCatBockstein]

@[simp]
lemma moduleCatBocksteinComplexMap_f (φ : C ⟶ D) (n : ℤ) :
    (moduleCatBocksteinComplexMap hC hD φ).f n = homologyMap (moduleCatQuotSMulTopMap f φ) n :=
  (rfl)

@[simp]
lemma moduleCatBocksteinComplexMap_id : moduleCatBocksteinComplexMap hC hC (𝟙 C) = 𝟙 _ := by
  ext n : 1
  simp

@[simp]
lemma moduleCatBocksteinComplexMap_comp {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (hK : ∀ n, IsSMulRegular (K.X n) f) (φ : C ⟶ D) (ψ : D ⟶ K) :
    moduleCatBocksteinComplexMap hC hK (φ ≫ ψ) =
      moduleCatBocksteinComplexMap hC hD φ ≫ moduleCatBocksteinComplexMap hD hK ψ := by
  ext n : 1
  simp [homologyMap_comp]

end BocksteinComplex

section Comparison

/-- The cochain map $`E_f(C) \longrightarrow (H\cdot(C / f), \beta)` sending $`x \in E_f(C)^n` to
the class of its reduction in $`H^n(C / f)`. It is a cochain map because $`\beta [x] = [d x / f]`.
-/
noncomputable def principalDecalageToBocksteinComplex :
    C.principalDecalage f hC ⟶ C.moduleCatBocksteinComplex f hC :=
  CochainComplex.ofHom
    (fun n ↦ C.principalDecalageToCycles f hC n ≫ (C.moduleCatQuotSMulTop f).homologyπ n)
    fun n ↦ by
      rw [moduleCatBocksteinComplex_d]
      ext x
      simpa using (C.moduleCatBockstein_homologyπ_principalDecalageToCycles_apply hC x).symm

lemma principalDecalageToBocksteinComplex_f (n : ℤ) :
    (C.principalDecalageToBocksteinComplex hC).f n =
      C.principalDecalageToCycles f hC n ≫ (C.moduleCatQuotSMulTop f).homologyπ n :=
  (rfl)

@[simp]
lemma principalDecalageToBocksteinComplex_f_apply {n : ℤ} (x : C.decalageSubmodule f n) :
    (C.principalDecalageToBocksteinComplex hC).f n x =
      (C.moduleCatQuotSMulTop f).homologyπ n (C.principalDecalageToCycles f hC n x) :=
  (rfl)

/-- The cochain map $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` sending the class of
$`x \in E_f(C)^n` to the class of its reduction in $`H^n(C / f)`. It is a quasi-isomorphism
({forward}`CochainComplex.quasiIso_principalDecalageQuotToBocksteinComplex`). -/
noncomputable def principalDecalageQuotToBocksteinComplex :
    (C.principalDecalage f hC).moduleCatQuotSMulTop f ⟶ C.moduleCatBocksteinComplex f hC :=
  moduleCatQuotSMulTopDesc (C.principalDecalageToBocksteinComplex hC) fun n x ↦ by
    rw [map_smul, principalDecalageToBocksteinComplex_f_apply, ← map_smul,
      smul_principalDecalageToCycles_apply, map_zero]

@[simp]
lemma principalDecalageQuotToBocksteinComplex_f_apply {n : ℤ} (x : C.decalageSubmodule f n) :
    (C.principalDecalageQuotToBocksteinComplex hC).f n
        (((C.principalDecalage f hC).moduleCatToQuotSMulTop f).f n x) =
      (C.moduleCatQuotSMulTop f).homologyπ n (C.principalDecalageToCycles f hC n x) :=
  moduleCatQuotSMulTopDesc_f_apply (K := C.principalDecalage f hC) (i := n) _ _ x

@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_principalDecalageQuotToBocksteinComplex :
    (C.principalDecalage f hC).moduleCatToQuotSMulTop f ≫
        C.principalDecalageQuotToBocksteinComplex hC =
      C.principalDecalageToBocksteinComplex hC :=
  moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc _ _

/-- $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` is surjective on cohomology. A cocycle of
the Bockstein complex is the class $`[x]` of some $`x \in E_f(C)^n` with
$`\beta [x] = [d x / f] = 0`, so $`d x / f = d w + f t`. Then $`x - f w \in E_f(C)^n` has the same
reduction and $`\delta (x - f w) = f t`, where $`t` is a cocycle of {lean}`C`; so $`x - f w` is a
cocycle of $`E_f(C) / f` lifting $`[x]`. -/
private lemma surjective_homologyMap_principalDecalageQuotToBocksteinComplex (n : ℤ) :
    Function.Surjective (homologyMap (C.principalDecalageQuotToBocksteinComplex hC) n) := by
  set E := C.principalDecalage f hC
  set B := C.moduleCatBocksteinComplex f hC
  intro y
  obtain ⟨z, rfl⟩ := B.moduleCat_homologyπ_surjective n y
  obtain ⟨c, hc⟩ := (C.moduleCatQuotSMulTop f).moduleCat_homologyπ_surjective n (B.iCycles n z)
  obtain ⟨x, rfl⟩ := C.principalDecalageToCycles_surjective hC n c
  -- `β [x] = 0`, so `d x / f` is congruent to a coboundary `d w` modulo `f`.
  have hβ : C.moduleCatBockstein f hC n (B.iCycles n z) = 0 := by
    rw [← moduleCatBocksteinComplex_d hC]
    exact B.moduleCat_d_iCycles_apply n (n + 1) z
  rw [← hc, moduleCatBockstein_homologyπ_principalDecalageToCycles_apply,
    homologyπ_principalDecalageToCycles_eq_zero_iff] at hβ
  obtain ⟨w, t, ht⟩ := hβ
  -- The cocycle `x - f w` of `E_f(C) / f`: its divided differential is `f t`, and `d t = 0`.
  have hx' : f • t =
      (principalDecalageD hC n (x - ⟨f • w, smul_mem_decalageSubmodule f w⟩) : C.X (n + 1)) := by
    rw [ht, map_sub, Submodule.coe_sub, coe_principalDecalageD_mk_smul]
  have ht' : t ∈ C.decalageSubmodule f (n + 1) := by
    refine mem_decalageSubmodule_of_d_eq_zero f (hC (n + 1 + 1) ?_)
    beta_reduce
    rw [smul_zero, ← map_smul, hx', d_principalDecalageD]
  have hcyc : (E.moduleCatQuotSMulTop f).d n (n + 1)
      ((E.moduleCatToQuotSMulTop f).f n (x - ⟨f • w, smul_mem_decalageSubmodule f w⟩)) = 0 := by
    rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply,
      moduleCatToQuotSMulTop_f_apply_eq_zero_iff, principalDecalage_d_apply]
    exact ⟨⟨t, ht'⟩, Subtype.ext hx'⟩
  refine ⟨(E.moduleCatQuotSMulTop f).homologyπ n
    ((E.moduleCatQuotSMulTop f).moduleCatCyclesMk _ (n + 1) (by simp) hcyc), ?_⟩
  rw [moduleCat_homologyMap_homologyπ]
  refine congrArg _ (B.moduleCat_iCycles_injective n ?_)
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk,
    principalDecalageQuotToBocksteinComplex_f_apply, ← hc, map_sub,
    principalDecalageToCycles_mk_smul, sub_zero]

/-- $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` is injective on cohomology. Let
$`x \in E_f(C)^{n+1}` represent a cocycle of $`E_f(C) / f`, so $`d x / f = f t`, whose image $`[x]`
is a Bockstein coboundary $`\beta [u] = [d u / f]` with $`u \in E_f(C)^n`. Then
$`x = d u / f - d w - f s`, and $`s \in E_f(C)^{n+1}` since $`f d s = - d x = - f^2 t`; so
$`x \equiv \delta (u - f w)` modulo $`f E_f(C)`. -/
private lemma injective_homologyMap_principalDecalageQuotToBocksteinComplex (n : ℤ) :
    Function.Injective (homologyMap (C.principalDecalageQuotToBocksteinComplex hC) (n + 1)) := by
  set E := C.principalDecalage f hC
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := (E.moduleCatQuotSMulTop f).moduleCat_homologyπ_surjective (n + 1) y
  obtain ⟨x, hx, t, ht⟩ := exists_moduleCatToQuotSMulTop_eq_iCycles (n + 1 + 1) c
  rw [principalDecalage_d_apply] at ht
  -- `[x]` is the Bockstein of the class of some `u ∈ E_f(C)ⁿ`.
  rw [moduleCat_homologyMap_homologyπ,
    moduleCat_homologyπ_eq_zero_iff_exists_d_eq _
      (by simp : (ComplexShape.up ℤ).prev (n + 1) = n),
    moduleCat_iCycles_cyclesMap_apply, ← hx, principalDecalageQuotToBocksteinComplex_f_apply] at hy
  obtain ⟨b, hb⟩ := hy
  obtain ⟨b', rfl⟩ := (C.moduleCatQuotSMulTop f).moduleCat_homologyπ_surjective n b
  obtain ⟨u, rfl⟩ := C.principalDecalageToCycles_surjective hC n b'
  rw [moduleCatBocksteinComplex_d, moduleCatBockstein_homologyπ_principalDecalageToCycles_apply,
    ← sub_eq_zero, ← map_sub, ← map_sub, homologyπ_principalDecalageToCycles_eq_zero_iff] at hb
  -- `d u / f - x` is congruent to a coboundary `d w` modulo `f`: `x = d u / f - d w - f s`.
  obtain ⟨w, s, hs⟩ := hb
  rw [Submodule.coe_sub] at hs
  -- `s ∈ E_f(C)ⁿ⁺¹`, since `f d s = - d x = - f (d x / f) = - f² t`.
  have hsE : s ∈ C.decalageSubmodule f (n + 1) := by
    refine (C.mem_decalageSubmodule_iff f).2 ⟨-Subtype.val t, hC (n + 1 + 1) ?_⟩
    beta_reduce
    rw [← map_smul _ f s, hs, map_sub, map_sub, d_principalDecalageD, d_comp_d_apply,
      ← smul_principalDecalageD hC, ← ht, Submodule.coe_smul]
    simp
  -- `x = δ (u - f w) - f s`.
  refine ((E.moduleCatQuotSMulTop f).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    (by simp : (ComplexShape.up ℤ).prev (n + 1) = n) _).2
    ⟨(E.moduleCatToQuotSMulTop f).f n (u - ⟨f • w, smul_mem_decalageSubmodule f w⟩), ?_⟩
  rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, ← hx,
    moduleCatToQuotSMulTop_f_apply_eq_iff, principalDecalage_d_apply]
  refine ⟨⟨s, hsE⟩, Subtype.ext ?_⟩
  rw [Submodule.coe_smul, hs, map_sub, Submodule.coe_sub, Submodule.coe_sub,
    coe_principalDecalageD_mk_smul]
  abel

/-- *The Bockstein comparison* (Bhatt–Morrow–Scholze, Proposition 6.12, for a principal ideal). For
a cochain complex {lean}`C` of {lean}`R`-modules with {lean}`f`-torsion-free terms, the map
$`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` sending the class of $`x \in E_f(C)^n` to the
class of its reduction in $`H^n(C / f)` is a quasi-isomorphism. -/
instance quasiIso_principalDecalageQuotToBocksteinComplex :
    QuasiIso (C.principalDecalageQuotToBocksteinComplex hC) where
  quasiIsoAt n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
    exact ⟨C.injective_homologyMap_principalDecalageQuotToBocksteinComplex hC m,
      C.surjective_homologyMap_principalDecalageQuotToBocksteinComplex hC (m + 1)⟩

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)

/-- The Bockstein comparison $`E_f(C) / f \longrightarrow (H\cdot(C / f), \beta)` is natural in
{lean}`C`. -/
@[reassoc]
lemma moduleCatQuotSMulTopMap_comp_principalDecalageQuotToBocksteinComplex (φ : C ⟶ D) :
    moduleCatQuotSMulTopMap f (principalDecalageMap hC hD φ) ≫
        D.principalDecalageQuotToBocksteinComplex hD =
      C.principalDecalageQuotToBocksteinComplex hC ≫ moduleCatBocksteinComplexMap hC hD φ := by
  refine moduleCatQuotSMulTop_hom_ext ?_
  ext n : 1
  simp only [moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopMap_assoc,
    moduleCatToQuotSMulTop_comp_principalDecalageQuotToBocksteinComplex,
    moduleCatToQuotSMulTop_comp_principalDecalageQuotToBocksteinComplex_assoc,
    HomologicalComplex.comp_f, moduleCatBocksteinComplexMap_f,
    principalDecalageToBocksteinComplex_f]
  rw [← principalDecalageToCycles_comp_cyclesMap_assoc hC hD, Category.assoc,
    homologyπ_naturality]

/-- A cochain map $`\varphi : C \longrightarrow D` that induces an isomorphism
$`H^n(C / f) \cong H^n(D / f)` in every degree induces an isomorphism of Bockstein complexes. -/
instance isIso_moduleCatBocksteinComplexMap (φ : C ⟶ D)
    [QuasiIso (moduleCatQuotSMulTopMap f φ)] :
    IsIso (moduleCatBocksteinComplexMap hC hD φ) := by
  have (n : ℤ) : IsIso ((moduleCatBocksteinComplexMap hC hD φ).f n) := by
    rw [moduleCatBocksteinComplexMap_f, ← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- *Principal décalage preserves quasi-isomorphisms modulo {lean}`f`* (Bhatt–Lurie–Mathew,
Corollary 2.4.6, for complexes of modules). If a cochain map $`\varphi : C \longrightarrow D`
between complexes with {lean}`f`-torsion-free terms induces a quasi-isomorphism
$`C / f \longrightarrow D / f`, then $`E_f(\varphi)` induces a quasi-isomorphism
$`E_f(C) / f \longrightarrow E_f(D) / f`. -/
instance quasiIso_moduleCatQuotSMulTopMap_principalDecalageMap (φ : C ⟶ D)
    [QuasiIso (moduleCatQuotSMulTopMap f φ)] :
    QuasiIso (moduleCatQuotSMulTopMap f (principalDecalageMap hC hD φ)) := by
  rw [← quasiIso_iff_comp_right _ (D.principalDecalageQuotToBocksteinComplex hD),
    moduleCatQuotSMulTopMap_comp_principalDecalageQuotToBocksteinComplex]
  infer_instance

end Comparison

end CochainComplex
