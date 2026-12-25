/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Braid relations for the Demazure operators

Let $`P` be a root datum with weight lattice $`M`, and let $`D_i` be the integral Demazure operator
of the root $`\alpha_i` on $`\mathbb{Z}[M]` ({name}`RootPairing.demazureOperator`). This file proves
that the Demazure operators of two roots satisfy the braid relation of the dihedral group they
generate: for roots $`\alpha_i`, $`\alpha_j` with Cartan entries
$`\langle \alpha_i, \alpha_j^\vee \rangle = -1` and $`\langle \alpha_j, \alpha_i^\vee \rangle = -k`
($`k = 1, 2, 3`), the two alternating products of $`D_i` and $`D_j` of length $`3`, $`4`, $`6`
agree, and orthogonal roots give commuting operators. For the simple roots of a base these are
exactly the braid relations of the Coxeter matrix of the base, so by Matsumoto's theorem the product
$`D_{i_1} \cdots D_{i_r}` along a reduced word depends only on the Weyl group element
$`s_{i_1} \cdots s_{i_r}`. This word independence is what makes $`D_w = D_{i_1} \cdots D_{i_r}` a
well-defined operator for each Weyl group element $`w`, the operator in the Demazure character
formula $`\operatorname{char} H^0(X(w), L_\lambda) = D_w(e^\lambda)`.

## Method

Write $`a = e^{-\alpha_i}`, $`b = e^{-\alpha_j}` and $`s_i`, $`s_j` for the reindexing of
$`\mathbb{Z}[M]` along the two reflections. Let $`w_0` be the longest element of the rank-two Weyl
group $`\langle s_i, s_j\rangle` and $`\Delta` the product of the factors $`1 - e^{-\beta}` over its
positive roots $`\beta` (those of the rank-two subsystem with simple roots $`\alpha_i`,
$`\alpha_j`). For either reduced word of $`w_0` the operator $`D_{w_0}` satisfies Demazure's formula

$`\Delta \cdot D_{w_0}(f) = \sum_{w \in \langle s_i, s_j\rangle} (-1)^{\mathcal{l}(w)} e^{w \rho - \rho} w(f)`,

where $`\rho` is the half sum of those positive roots; only the differences $`w \rho - \rho`, which
lie in the root lattice, occur. The right-hand side does not depend on the word. Each instance is
derived from the localization identity $`(1 - e^{-\alpha_k}) D_k(g) = g - e^{-\alpha_k} s_k(g)` of
{module}`TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic`, transported by the reflections
already applied, and from the invariance $`s_k(D_k g) = D_k g`: peeling off the operators from the
outside in, the coefficient of each term $`w(D_k g)` is divisible by $`1 - e^{-w \alpha_k}` with
$`w \alpha_k` positive, and the resulting {tactic}`linear_combination` certificate is checked by
{tactic}`ring`. Since multiplication by $`1 - e^{-\beta}` is injective
({name}`RootPairing.isRegular_one_sub_single_neg_root`), the two words give the same operator. No
rank-two root system needs to be classified: the computation only uses the two Cartan entries.

## Main results

* {forward}`RootPairing.commute_demazureOperator_of_isOrthogonal`: the Demazure operators of
  orthogonal roots commute.
* {forward}`RootPairing.demazureOperator_braid_three`,
  {forward}`RootPairing.demazureOperator_braid_four` and
  {forward}`RootPairing.demazureOperator_braid_six`: the braid relations of types $`A_2`, $`B_2` and
  $`G_2`.
* {forward}`RootPairing.prod_map_demazureOperator_braidWord`: the braid relations of the Coxeter
  matrix of a base.
* {forward}`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq`: *word independence*, the
  product of the Demazure operators along a reduced word depends only on the Weyl group element it
  spells.
* {forward}`RootPairing.demazureOperator_mul_prod_map_demazureOperator_of_isLeftDescent`:
  $`D_i D_w = D_w` when $`s_i` is a left descent of $`w`.
* {forward}`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq_demazureProd`: *word
  independence along arbitrary words*, the product of the Demazure operators along any word, reduced
  or not, is $`D_{\delta(\omega)}` for the Demazure product $`\delta(\omega)` of the word.

## References

* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974).
* S. Kumar, _Kac–Moody Groups, their Flag Varieties and Representation Theory_, Progress in
  Mathematics 204, Birkhäuser (2002), Chapter 8.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Part II, Chapter 14.

Matsumoto's theorem is {name}`TauCeti.matsumoto`.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra CoxeterSystem

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) {i j : ι}

/-! ### The localization identity transported by a ring automorphism -/

/-- The localization identity $`(1 - e^{-\alpha_k}) D_k(X) = X - e^{-\alpha_k} s_k(X)`, transported
by a ring automorphism {lean}`σ` of $`\mathbb{Z}[M]` (in practice, the reindexing along a Weyl group
element $`w`, which sends $`e^{-\alpha_k}` to $`c = e^{-w \alpha_k}`). -/
private lemma one_sub_mul_map_demazureOperator (σ : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M)
    {k : ι} {S : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection k).toAddEquiv = S) (X : AddMonoidAlgebra ℤ M)
    {c : AddMonoidAlgebra ℤ M} (hc : σ (single (-P.root k) 1) = c) :
    (1 - c) * σ (P.demazureOperator k X) = σ X - c * σ (S X) := by
  have := congr(σ $(P.one_sub_single_neg_root_mul_demazureOperator k X))
  simpa [hc, hS] using this

/-- Multiplication by $`1 - c` is injective when {lean}`c` is the image of $`e^{-\alpha_k}` under a
ring automorphism of $`\mathbb{Z}[M]`. -/
private lemma isLeftRegular_one_sub_map (σ : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M)
    (k : ι) {c : AddMonoidAlgebra ℤ M} (hc : σ (single (-P.root k) 1) = c) :
    IsLeftRegular (1 - c) := by
  intro X Y h
  have h' := congr(σ.symm $h)
  simp only [map_mul, map_sub, map_one, ← hc, RingEquiv.symm_apply_apply] at h'
  exact σ.symm.injective ((P.isRegular_one_sub_single_neg_root k).left h')

/-- The reindexings $`s_i`, $`s_j` of $`\mathbb{Z}[M]` satisfy the braid relation of length $`2`:
orthogonal reflections commute ({name}`RootPairing.isOrthogonal_comm`). -/
private lemma map_braid_A1A1 (hij : P.pairing i j = 0) (hji : P.pairing j i = 0)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    S (T f) = T (S f) := by
  have g := (P.isOrthogonal_comm i j ⟨hij, hji⟩).eq
  subst hS hT
  simp only [← RingEquiv.trans_apply, ← mapDomainRingEquiv_trans]
  congr 2
  ext x
  simpa using congr($g x)

/-- The reindexings $`s_i`, $`s_j` of $`\mathbb{Z}[M]` satisfy the braid relation of length $`3`,
transported from the Weyl group ({name}`RootPairing.weylGroup.ofIdx_braid_three`). -/
private lemma map_braid_A2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -1)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    S (T (S f)) = T (S (T f)) := by
  have g := weylGroup.ofIdx_braid_three P i j (by rw [hij, hji]; norm_num)
  subst hS hT
  simp only [← RingEquiv.trans_apply, ← mapDomainRingEquiv_trans]
  congr 2
  ext x
  simpa [mul_smul] using congr($g • x)

/-- The reindexings $`s_i`, $`s_j` of $`\mathbb{Z}[M]` satisfy the braid relation of length $`4`,
transported from the Weyl group ({name}`RootPairing.weylGroup.ofIdx_braid_four`). -/
private lemma map_braid_B2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -2)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    S (T (S (T f))) = T (S (T (S f))) := by
  have g := weylGroup.ofIdx_braid_four P i j (by rw [hij, hji]; norm_num)
  subst hS hT
  simp only [← RingEquiv.trans_apply, ← mapDomainRingEquiv_trans]
  congr 2
  ext x
  simpa [mul_smul] using congr($g • x)

/-- The reindexings $`s_i`, $`s_j` of $`\mathbb{Z}[M]` satisfy the braid relation of length $`6`,
transported from the Weyl group ({name}`RootPairing.weylGroup.ofIdx_braid_six`). -/
private lemma map_braid_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    S (T (S (T (S (T f))))) = T (S (T (S (T (S f))))) := by
  have g := weylGroup.ofIdx_braid_six P i j (by rw [hij, hji]; norm_num)
  subst hS hT
  simp only [← RingEquiv.trans_apply, ← mapDomainRingEquiv_trans]
  congr 2
  ext x
  simpa [mul_smul] using congr($g • x)

/-! ### Demazure's formula for the longest element of a rank-two subsystem

Each lemma below proves $`\Delta \cdot D_{w_0}(f) = \sum (-1)^{\ell(w)} e^{w \rho - \rho} w(f)` for
one reduced word of $`w_0`, with $`a = e^{-\alpha_i}`, $`b = e^{-\alpha_j}`, $`S = s_i`, $`T = s_j`.
Writing the word as $`D_{k_1}(D_{k_2}(\cdots D_{k_m}(f)))`, the hypothesis $`h_n` is the
localization identity of one operator $`D_{k_l}`, transported by the product $`w` of reflections
that multiplies it after the outer operators have been expanded:
$`(1 - e^{-w \alpha_{k_l}}) w(D_{k_l} g) = w(g) - e^{-w \alpha_{k_l}} w(s_{k_l} g)`. The
{tactic}`linear_combination` coefficient of $`h_n` is the coefficient of $`w(D_{k_l} g)` at that
stage divided by $`1 - e^{-w \alpha_{k_l}}`; the {tactic}`simp only [iS, iT]` step uses
$`s_k(D_k g) = D_k g` to merge the terms $`w s_k(D_k g)` and $`w(D_k g)`. -/

/-- The expansion of $`D_i D_j` in type $`A_1 \times A_1`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ij_A1A1 (hji : P.pairing j i = 0) {a b : AddMonoidAlgebra ℤ M}
    (ha : single (-P.root i) 1 = a) (hb : single (-P.root j) 1 = b)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * P.demazureOperator i (P.demazureOperator j f) =
      f - a * S f - b * T f + a * b * S (T f) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS
      (P.demazureOperator j f) (c := a)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT f (c := b)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator S hT f (c := b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji])
  simp only [RingEquiv.refl_apply, iS, iT] at *
  linear_combination (1 - b) * h1 + h2 + (-a) * h3

/-- The expansion of $`D_j D_i` in type $`A_1 \times A_1`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem: the expansion of
$`D_i D_j` with the two roots exchanged. -/
private lemma mul_demazureOperator_ji_A1A1 (hij : P.pairing i j = 0) {a b : AddMonoidAlgebra ℤ M}
    (ha : single (-P.root i) 1 = a) (hb : single (-P.root j) 1 = b)
    {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * P.demazureOperator j (P.demazureOperator i f) =
      f - a * S f - b * T f + a * b * T (S f) := by
  linear_combination P.mul_demazureOperator_ij_A1A1 (i := j) (j := i) hij hb ha hT hS f

/-- The expansion of $`D_i D_j D_i` in type $`A_2`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ij_A2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -1)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * P.demazureOperator i (P.demazureOperator j
      (P.demazureOperator i f)) =
      f - a * S f - b * T f + a ^ 2 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 2 * b ^ 2 * S (T (S f)) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j
      (P.demazureOperator i f)) (c := a)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT
      (P.demazureOperator i f) (c := b)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i f) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji])
  have h4 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS f (c := a)
    (by subst ha hb hS hT; simp)
  have h5 := P.one_sub_mul_map_demazureOperator T hS f (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (T.trans S) hS f (c := b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji])
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT] at *
  linear_combination ((1 - b) * (1 - a * b)) * h1 + (1 - a * b) * h2 + (-a * (1 - b)) * h3 + h4 +
    (-b) * h5 + (a ^ 2 * b) * h6

/-- The expansion of $`D_j D_i D_j` in type $`A_2`, cleared of the denominators $`1 - e^{-\beta}`
for the positive roots $`\beta` of the rank-two subsystem: the expansion of $`D_i D_j D_i` with the
two roots exchanged. -/
private lemma mul_demazureOperator_ji_A2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -1)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * P.demazureOperator j (P.demazureOperator i
      (P.demazureOperator j f)) =
      f - a * S f - b * T f + a ^ 2 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 2 * b ^ 2 * T (S (T f)) := by
  linear_combination P.mul_demazureOperator_ij_A2 (i := j) (j := i) hji hij hb ha hT hS f

/-- The expansion of $`D_i D_j D_i D_j` in type $`B_2`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ij_B2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -2)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * P.demazureOperator i (P.demazureOperator j
      (P.demazureOperator i (P.demazureOperator j f))) =
      f - a * S f - b * T f + a ^ 3 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 4 * b ^ 2 * S (T (S f)) - a ^ 3 * b ^ 3 * T (S (T f))
        + a ^ 4 * b ^ 3 * S (T (S (T f))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j
      (P.demazureOperator i (P.demazureOperator j f))) (c := a)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT (P.demazureOperator i
      (P.demazureOperator j f)) (c := b)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i
      (P.demazureOperator j f)) (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS
      (P.demazureOperator j f) (c := a)
    (by subst ha hb hS hT; simp)
  have h5 := P.one_sub_mul_map_demazureOperator T hS (P.demazureOperator j f) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (T.trans S) hS (P.demazureOperator j f) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h7 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT f (c := b)
    (by subst ha hb hS hT; simp)
  have h8 := P.one_sub_mul_map_demazureOperator S hT f (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator (S.trans T) hT f (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator ((S.trans T).trans S) hT f (c := b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT] at *
  linear_combination ((1 - b) * (1 - a * b) * (1 - a ^ 2 * b)) * h1 +
    ((1 - a * b) * (1 - a ^ 2 * b)) * h2 + (-a * (1 - b) * (1 - a * b)) * h3 +
    ((1 + a * b) * (1 - a * b)) * h4 + (-b * (1 - a ^ 2 * b)) * h5 + (a ^ 3 * b * (1 - b)) * h6 +
    h7 + (-a) * h8 + (a * b ^ 2) * h9 + (-a ^ 4 * b ^ 2) * h10

/-- The expansion of $`D_j D_i D_j D_i` in type $`B_2`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ji_B2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -2)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * P.demazureOperator j (P.demazureOperator i
      (P.demazureOperator j (P.demazureOperator i f))) =
      f - a * S f - b * T f + a ^ 3 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 4 * b ^ 2 * S (T (S f)) - a ^ 3 * b ^ 3 * T (S (T f))
        + a ^ 4 * b ^ 3 * T (S (T (S f))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT (P.demazureOperator i
      (P.demazureOperator j (P.demazureOperator i f))) (c := b)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j
      (P.demazureOperator i f)) (c := a)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator T hS (P.demazureOperator j
      (P.demazureOperator i f)) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT
      (P.demazureOperator i f) (c := b)
    (by subst ha hb hS hT; simp)
  have h5 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i f) (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (S.trans T) hT
      (P.demazureOperator i f) (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h7 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS f (c := a)
    (by subst ha hb hS hT; simp)
  have h8 := P.one_sub_mul_map_demazureOperator T hS f (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator (T.trans S) hS f (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator ((T.trans S).trans T) hS f (c := a)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT] at *
  linear_combination ((1 - a) * (1 - a * b) * (1 - a ^ 2 * b)) * h1 +
    ((1 - a * b) * (1 - a ^ 2 * b)) * h2 + (-b * (1 - a) * (1 - a ^ 2 * b)) * h3 +
    (1 - a ^ 2 * b) * h4 + (-a * (1 - a * b)) * h5 + (a * b ^ 2 * (1 - a)) * h6 + h7 + (-b) * h8 +
    (a ^ 3 * b) * h9 + (-a ^ 3 * b ^ 3) * h10

/-- The expansion of $`D_i D_j D_i D_j Y` in type $`G_2` for an element {lean}`Y` fixed by $`s_i`,
cleared of the denominators $`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two
subsystem. -/
private lemma mul_demazureOperator_ijij_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) {Y : AddMonoidAlgebra ℤ M}
    (hY : S Y = Y) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2) *
      P.demazureOperator i (P.demazureOperator j (P.demazureOperator i (P.demazureOperator j Y))) =
      ((1 - a) * (1 - a ^ 6 * b ^ 4)) * Y - (b * (1 - a * b) * (1 - a ^ 6 * b ^ 3)) * T Y +
        (a ^ 4 * b * (1 - a ^ 2 * b) * (1 - a ^ 3 * b ^ 3)) * S (T Y) -
        (a ^ 4 * b ^ 4 * (1 - a ^ 2 * b) * (1 - a ^ 3 * b)) * T (S (T Y)) +
        (a ^ 9 * b ^ 4 * (1 - b) * (1 - a * b)) * S (T (S (T Y))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j
      (P.demazureOperator i (P.demazureOperator j Y))) (c := a)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT (P.demazureOperator i
      (P.demazureOperator j Y)) (c := b)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i
      (P.demazureOperator j Y)) (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j Y)
    (c := a) (by subst ha hb hS hT; simp)
  have h5 := P.one_sub_mul_map_demazureOperator T hS (P.demazureOperator j Y) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (T.trans S) hS (P.demazureOperator j Y)
    (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h7 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT Y (c := b)
    (by subst ha hb hS hT; simp)
  have h8 := P.one_sub_mul_map_demazureOperator S hT Y (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator (S.trans T) hT Y (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator ((S.trans T).trans S) hT Y (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT, hY] at *
  linear_combination ((1 - b) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h1 + ((1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h2 + (-a * (1 - b) * (1 - a * b) * (1 - a ^ 2 * b) *
    (1 - a ^ 3 * b ^ 2)) * h3 + ((1 + a * b + a ^ 2 * b) * (1 - a * b) * (1 - a ^ 2 * b) *
    (1 - a ^ 3 * b ^ 2)) * h4 + (-b * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h5 + (a ^ 4 * b * (1 - b) * (1 - a * b) * (1 - a ^ 3 * b ^ 2)) * h6 +
    ((1 + a ^ 2 * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b ^ 2)) * h7 +
    ((-a - a ^ 2 * b) * (1 - a * b) * (1 - a ^ 3 * b ^ 2)) * h8 +
    (a * b ^ 2 * (1 - a ^ 2 * b) * (1 - a ^ 3 * b)) * h9 +
    (-a ^ 6 * b ^ 2 * (1 - b) * (1 - a * b)) * h10

/-- The expansion of $`D_i D_j D_i D_j D_i D_j` in type $`G_2`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ij_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2) *
      P.demazureOperator i (P.demazureOperator j (P.demazureOperator i (P.demazureOperator j
      (P.demazureOperator i (P.demazureOperator j f))))) =
      f - a * S f - b * T f + a ^ 4 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 6 * b ^ 2 * S (T (S f)) - a ^ 4 * b ^ 4 * T (S (T f))
        + a ^ 9 * b ^ 4 * S (T (S (T f))) + a ^ 6 * b ^ 5 * T (S (T (S f)))
        - a ^ 10 * b ^ 5 * S (T (S (T (S f)))) - a ^ 9 * b ^ 6 * T (S (T (S (T f))))
        + a ^ 10 * b ^ 6 * S (T (S (T (S (T f))))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h0 := P.mul_demazureOperator_ijij_G2 hij hji ha hb hS hT
    (iS (P.demazureOperator j f))
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS
      (P.demazureOperator j f) (c := a)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator T hS (P.demazureOperator j f) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h3 := P.one_sub_mul_map_demazureOperator (T.trans S) hS
      (P.demazureOperator j f) (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator ((T.trans S).trans T) hS
      (P.demazureOperator j f) (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h5 := P.one_sub_mul_map_demazureOperator (((T.trans S).trans T).trans S) hS
      (P.demazureOperator j f) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT f (c := b)
    (by subst ha hb hS hT; simp)
  have h7 := P.one_sub_mul_map_demazureOperator S hT f (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h8 := P.one_sub_mul_map_demazureOperator (S.trans T) hT f (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator ((S.trans T).trans S) hT f (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator (((S.trans T).trans S).trans T) hT
      f (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h11 := P.one_sub_mul_map_demazureOperator ((((S.trans T).trans S).trans T).trans S) hT
      f (c := b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT] at *
  linear_combination h0 + ((1 + a ^ 3 * b ^ 2) * (1 - a ^ 3 * b ^ 2)) * h1 +
    ((-b - a ^ 2 * b ^ 2 - a ^ 4 * b ^ 3) * (1 - a ^ 2 * b)) * h2 +
    ((a ^ 4 * b + a ^ 5 * b ^ 2 + a ^ 6 * b ^ 3) * (1 - a * b)) * h3 +
    (-a ^ 4 * b ^ 4 * (1 - a ^ 3 * b)) * h4 + (a ^ 9 * b ^ 4 * (1 - b)) * h5 + h6 + (-a) * h7 +
    (a * b ^ 2) * h8 + (-a ^ 6 * b ^ 2) * h9 + (a ^ 6 * b ^ 5) * h10 + (-a ^ 10 * b ^ 5) * h11

/-- The expansion of $`D_j D_i D_j D_i Y` in type $`G_2` for an element {lean}`Y` fixed by $`s_j`,
cleared of the denominators $`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two
subsystem. -/
private lemma mul_demazureOperator_jiji_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) {Y : AddMonoidAlgebra ℤ M}
    (hY : T Y = Y) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2) *
      P.demazureOperator j (P.demazureOperator i (P.demazureOperator j (P.demazureOperator i Y))) =
      ((1 - b) * (1 - a ^ 4 * b ^ 2)) * Y - (a * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2)) * S Y +
        (a * b ^ 2 * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2)) * T (S Y) -
        (a ^ 6 * b ^ 2 * (1 - a * b) * (1 - a ^ 3 * b ^ 2)) * S (T (S Y)) +
        (a ^ 6 * b ^ 5 * (1 - a) * (1 - a ^ 3 * b)) * T (S (T (S Y))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT (P.demazureOperator i
      (P.demazureOperator j (P.demazureOperator i Y))) (c := b)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS (P.demazureOperator j
      (P.demazureOperator i Y)) (c := a)
    (by subst ha hb hS hT; simp)
  have h3 := P.one_sub_mul_map_demazureOperator T hS (P.demazureOperator j
      (P.demazureOperator i Y)) (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT (P.demazureOperator i Y)
    (c := b) (by subst ha hb hS hT; simp)
  have h5 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i Y) (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (S.trans T) hT (P.demazureOperator i Y)
    (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h7 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS Y (c := a)
    (by subst ha hb hS hT; simp)
  have h8 := P.one_sub_mul_map_demazureOperator T hS Y (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator (T.trans S) hS Y (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator ((T.trans S).trans T) hS Y (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT, hY] at *
  linear_combination ((1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h1 + ((1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h2 + (-b * (1 - a) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
    (1 - a ^ 3 * b ^ 2)) * h3 + ((1 - a ^ 2 * b) * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2)) * h4 +
    (-a * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b ^ 2)) * h5 +
    (a * b ^ 2 * (1 - a) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b)) * h6 +
    ((1 + a ^ 2 * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b ^ 2)) * h7 +
    ((-b - a ^ 2 * b ^ 2) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b)) * h8 +
    (a ^ 4 * b * (1 - a * b) * (1 - a ^ 3 * b ^ 2)) * h9 +
    (-a ^ 4 * b ^ 4 * (1 - a) * (1 - a ^ 3 * b)) * h10

/-- The expansion of $`D_j D_i D_j D_i D_j D_i` in type $`G_2`, cleared of the denominators
$`1 - e^{-\beta}` for the positive roots $`\beta` of the rank-two subsystem. -/
private lemma mul_demazureOperator_ji_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) {S T : AddMonoidAlgebra ℤ M ≃+* AddMonoidAlgebra ℤ M}
    (hS : mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S)
    (hT : mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T) (f : AddMonoidAlgebra ℤ M) :
    (1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) * (1 - a ^ 3 * b ^ 2) *
      P.demazureOperator j (P.demazureOperator i (P.demazureOperator j (P.demazureOperator i
      (P.demazureOperator j (P.demazureOperator i f))))) =
      f - a * S f - b * T f + a ^ 4 * b * S (T f) + a * b ^ 2 * T (S f)
        - a ^ 6 * b ^ 2 * S (T (S f)) - a ^ 4 * b ^ 4 * T (S (T f))
        + a ^ 9 * b ^ 4 * S (T (S (T f))) + a ^ 6 * b ^ 5 * T (S (T (S f)))
        - a ^ 10 * b ^ 5 * S (T (S (T (S f)))) - a ^ 9 * b ^ 6 * T (S (T (S (T f))))
        + a ^ 10 * b ^ 6 * T (S (T (S (T (S f))))) := by
  have iS (Y) : S (P.demazureOperator i Y) = P.demazureOperator i Y :=
    hS ▸ P.mapDomainRingEquiv_reflection_demazureOperator i Y
  have iT (Y) : T (P.demazureOperator j Y) = P.demazureOperator j Y :=
    hT ▸ P.mapDomainRingEquiv_reflection_demazureOperator j Y
  have h0 := P.mul_demazureOperator_jiji_G2 hij hji ha hb hS hT
    (iT (P.demazureOperator i f))
  have h1 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hT
      (P.demazureOperator i f) (c := b)
    (by subst ha hb hS hT; simp)
  have h2 := P.one_sub_mul_map_demazureOperator S hT (P.demazureOperator i f) (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have h3 := P.one_sub_mul_map_demazureOperator (S.trans T) hT
      (P.demazureOperator i f) (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h4 := P.one_sub_mul_map_demazureOperator ((S.trans T).trans S) hT
      (P.demazureOperator i f) (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h5 := P.one_sub_mul_map_demazureOperator (((S.trans T).trans S).trans T) hT
      (P.demazureOperator i f) (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h6 := P.one_sub_mul_map_demazureOperator (RingEquiv.refl _) hS f (c := a)
    (by subst ha hb hS hT; simp)
  have h7 := P.one_sub_mul_map_demazureOperator T hS f (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have h8 := P.one_sub_mul_map_demazureOperator (T.trans S) hS f (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h9 := P.one_sub_mul_map_demazureOperator ((T.trans S).trans T) hS f (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h10 := P.one_sub_mul_map_demazureOperator (((T.trans S).trans T).trans S) hS f (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have h11 := P.one_sub_mul_map_demazureOperator ((((T.trans S).trans T).trans S).trans T) hS
      f (c := a)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  simp only [RingEquiv.refl_apply, RingEquiv.trans_apply, iS, iT] at *
  linear_combination h0 + ((1 + a ^ 2 * b) * (1 - a ^ 2 * b)) * h1 +
    (-a * (1 - a ^ 3 * b ^ 2)) * h2 + (a * b ^ 2 * (1 - a ^ 3 * b)) * h3 +
    (-a ^ 6 * b ^ 2 * (1 - a * b)) * h4 + (a ^ 6 * b ^ 5 * (1 - a)) * h5 + h6 + (-b) * h7 +
    (a ^ 4 * b) * h8 + (-a ^ 4 * b ^ 4) * h9 + (a ^ 9 * b ^ 4) * h10 + (-a ^ 9 * b ^ 6) * h11

/-! ### The braid relations -/

/-- The product of the factors $`1 - e^{-\beta}` over the positive roots $`\beta` of the rank-two
subsystem of type $`A_1 \times A_1` is not a zero divisor. -/
private lemma isLeftRegular_A1A1 {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) : IsLeftRegular ((1 - b) * (1 - a)) := by
  subst ha hb
  exact (P.isRegular_one_sub_single_neg_root j).left.mul
    (P.isRegular_one_sub_single_neg_root i).left

/-- The product of the factors $`1 - e^{-\beta}` over the positive roots $`\beta` of the rank-two
subsystem of type $`A_2` is not a zero divisor. -/
private lemma isLeftRegular_A2 (hji : P.pairing j i = -1) {a b : AddMonoidAlgebra ℤ M}
    (ha : single (-P.root i) 1 = a) (hb : single (-P.root j) 1 = b) :
    IsLeftRegular ((1 - b) * (1 - a) * (1 - a * b)) := by
  obtain ⟨S, hS⟩ : ∃ S, mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T := ⟨_, rfl⟩
  have r1 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) j (c := b)
    (by subst ha hb hS hT; simp)
  have r2 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) i (c := a)
    (by subst ha hb hS hT; simp)
  have r3 := P.isLeftRegular_one_sub_map S j (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji])
  exact (r1.mul r2).mul r3

/-- The product of the factors $`1 - e^{-\beta}` over the positive roots $`\beta` of the rank-two
subsystem of type $`B_2` is not a zero divisor. -/
private lemma isLeftRegular_B2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -2)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) :
    IsLeftRegular ((1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b)) := by
  obtain ⟨S, hS⟩ : ∃ S, mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T := ⟨_, rfl⟩
  have r1 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) j (c := b)
    (by subst ha hb hS hT; simp)
  have r2 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) i (c := a)
    (by subst ha hb hS hT; simp)
  have r3 := P.isLeftRegular_one_sub_map T i (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have r4 := P.isLeftRegular_one_sub_map S j (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  exact ((r1.mul r2).mul r3).mul r4

/-- The product of the factors $`1 - e^{-\beta}` over the positive roots $`\beta` of the rank-two
subsystem of type $`G_2` is not a zero divisor. -/
private lemma isLeftRegular_G2 (hij : P.pairing i j = -1) (hji : P.pairing j i = -3)
    {a b : AddMonoidAlgebra ℤ M} (ha : single (-P.root i) 1 = a)
    (hb : single (-P.root j) 1 = b) : IsLeftRegular
      ((1 - b) * (1 - a) * (1 - a * b) * (1 - a ^ 2 * b) * (1 - a ^ 3 * b) *
        (1 - a ^ 3 * b ^ 2)) := by
  obtain ⟨S, hS⟩ : ∃ S, mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv = S := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, mapDomainRingEquiv ℤ (P.reflection j).toAddEquiv = T := ⟨_, rfl⟩
  have r1 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) j (c := b)
    (by subst ha hb hS hT; simp)
  have r2 := P.isLeftRegular_one_sub_map (RingEquiv.refl _) i (c := a)
    (by subst ha hb hS hT; simp)
  have r3 := P.isLeftRegular_one_sub_map T i (c := a * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij]; congr 1; module)
  have r4 := P.isLeftRegular_one_sub_map (T.trans S) i (c := a ^ 2 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  have r5 := P.isLeftRegular_one_sub_map S j (c := a ^ 3 * b)
    (by subst ha hb hS hT; simp [reflection_apply_root, hji]; congr 1; module)
  have r6 := P.isLeftRegular_one_sub_map (S.trans T) j (c := a ^ 3 * b ^ 2)
    (by subst ha hb hS hT; simp [reflection_apply_root, hij, hji]; congr 1; module)
  exact ((((r1.mul r2).mul r3).mul r4).mul r5).mul r6

/-- *The Demazure operators of orthogonal roots commute.* -/
theorem commute_demazureOperator_of_isOrthogonal (h : P.IsOrthogonal i j) :
    Commute (P.demazureOperator i) (P.demazureOperator j) := by
  obtain ⟨hij, hji⟩ := h
  refine LinearMap.ext fun f ↦ P.isLeftRegular_A1A1 (i := i) (j := j) rfl rfl ?_
  simp only [mul_apply_eq_comp]
  rw [P.mul_demazureOperator_ij_A1A1 hji rfl rfl rfl rfl,
    P.mul_demazureOperator_ji_A1A1 hij rfl rfl rfl rfl,
    P.map_braid_A1A1 hij hji rfl rfl]

/-- *The braid relation of length three* for the Demazure operators of two roots with Cartan
entries $`-1` and $`-1`, the $`A_2` configuration: $`D_i D_j D_i = D_j D_i D_j`. -/
theorem demazureOperator_braid_three (hij : P.pairing i j = -1) (hji : P.pairing j i = -1) :
    P.demazureOperator i * P.demazureOperator j * P.demazureOperator i =
      P.demazureOperator j * P.demazureOperator i * P.demazureOperator j := by
  refine LinearMap.ext fun f ↦ P.isLeftRegular_A2 hji rfl rfl ?_
  simp only [mul_apply_eq_comp]
  rw [P.mul_demazureOperator_ij_A2 hij hji rfl rfl rfl rfl,
    P.mul_demazureOperator_ji_A2 hij hji rfl rfl rfl rfl,
    P.map_braid_A2 hij hji rfl rfl]

/-- *The braid relation of length four* for the Demazure operators of two roots with Cartan entries
$`\langle \alpha_i, \alpha_j^\vee \rangle = -1` and $`\langle \alpha_j, \alpha_i^\vee \rangle = -2`,
the $`B_2` configuration: $`D_i D_j D_i D_j = D_j D_i D_j D_i`. -/
theorem demazureOperator_braid_four (hij : P.pairing i j = -1) (hji : P.pairing j i = -2) :
    P.demazureOperator i * P.demazureOperator j * P.demazureOperator i * P.demazureOperator j =
      P.demazureOperator j * P.demazureOperator i * P.demazureOperator j *
        P.demazureOperator i := by
  refine LinearMap.ext fun f ↦ P.isLeftRegular_B2 hij hji rfl rfl ?_
  simp only [mul_apply_eq_comp]
  rw [P.mul_demazureOperator_ij_B2 hij hji rfl rfl rfl rfl,
    P.mul_demazureOperator_ji_B2 hij hji rfl rfl rfl rfl,
    P.map_braid_B2 hij hji rfl rfl]

/-- *The braid relation of length six* for the Demazure operators of two roots with Cartan entries
$`\langle \alpha_i, \alpha_j^\vee \rangle = -1` and $`\langle \alpha_j, \alpha_i^\vee \rangle = -3`,
the $`G_2` configuration: $`(D_i D_j)^3 = (D_j D_i)^3`. -/
theorem demazureOperator_braid_six (hij : P.pairing i j = -1) (hji : P.pairing j i = -3) :
    P.demazureOperator i * P.demazureOperator j * P.demazureOperator i * P.demazureOperator j *
        P.demazureOperator i * P.demazureOperator j =
      P.demazureOperator j * P.demazureOperator i * P.demazureOperator j * P.demazureOperator i *
        P.demazureOperator j * P.demazureOperator i := by
  refine LinearMap.ext fun f ↦ P.isLeftRegular_G2 hij hji rfl rfl ?_
  simp only [mul_apply_eq_comp]
  rw [P.mul_demazureOperator_ij_G2 hij hji rfl rfl rfl rfl,
    P.mul_demazureOperator_ji_G2 hij hji rfl rfl rfl rfl,
    P.map_braid_G2 hij hji rfl rfl]

/-! ### The braid relations of a base and word independence -/

section Base

variable [Finite ι] (b : P.Base)

/-- *The Demazure operators of the simple roots of a base satisfy the braid relations of its Coxeter
matrix*: for simple roots $`\alpha_k`, $`\alpha_l` with Coxeter entry $`m`, the two alternating
products of $`D_k` and $`D_l` of length $`m` agree. -/
theorem prod_map_demazureOperator_braidWord (k l : b.support) :
    ((braidWord (TauCeti.coxeterMatrixOfBase P b) k l).map
        fun m : b.support ↦ P.demazureOperator m).prod =
      ((braidWord (TauCeti.coxeterMatrixOfBase P b) l k).map
        fun m : b.support ↦ P.demazureOperator m).prod :=
  b.prod_map_braidWord_eq_of_rankTwo P.demazureOperator
    (fun _ _ h ↦ P.commute_demazureOperator_of_isOrthogonal h)
    (fun _ _ ↦ P.demazureOperator_braid_three) (fun _ _ ↦ P.demazureOperator_braid_four)
    (fun _ _ ↦ P.demazureOperator_braid_six) k l

/-- *Word independence of the Demazure operators*: the product $`D_{k_1} \cdots D_{k_r}` of the
Demazure operators along a reduced word in the simple reflections of a base depends only on the
element $`s_{k_1} \cdots s_{k_r}` of the Weyl group that the word spells. -/
theorem prod_map_demazureOperator_eq_of_wordProd_eq [P.IsReduced] {ω ω' : List b.support}
    (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω)
    (hω' : (TauCeti.weylCoxeterSystem P b).IsReduced ω')
    (h : (TauCeti.weylCoxeterSystem P b).wordProd ω = (TauCeti.weylCoxeterSystem P b).wordProd ω') :
    (ω.map fun m : b.support ↦ P.demazureOperator m).prod =
      (ω'.map fun m : b.support ↦ P.demazureOperator m).prod :=
  TauCeti.matsumoto (TauCeti.weylCoxeterSystem P b) _ (P.prod_map_demazureOperator_braidWord b)
    hω hω' h

/-- *A Demazure operator absorbs into a product along a word it can start.* If {lean}`ω` is a
reduced word and $`s_i` is a left descent of $`w = s_{k_1} \cdots s_{k_r}`, then
$`D_i D_{k_1} \cdots D_{k_r} = D_{k_1} \cdots D_{k_r}`: some reduced word for $`w` starts with
{lean}`i`, and $`D_i^2 = D_i`. -/
theorem demazureOperator_mul_prod_map_demazureOperator_of_isLeftDescent [P.IsReduced]
    {ω : List b.support} (hω : (TauCeti.weylCoxeterSystem P b).IsReduced ω) {i : b.support}
    (hi : (TauCeti.weylCoxeterSystem P b).IsLeftDescent
      ((TauCeti.weylCoxeterSystem P b).wordProd ω) i) :
    P.demazureOperator i * (ω.map fun m : b.support ↦ P.demazureOperator m).prod =
      (ω.map fun m : b.support ↦ P.demazureOperator m).prod :=
  (TauCeti.weylCoxeterSystem P b).mul_prod_map_eq_of_isLeftDescent _
    (P.prod_map_demazureOperator_braidWord b)
    (LinearMap.ext (P.demazureOperator_demazureOperator i)) hω hi

/-- *Word independence along arbitrary words.* For any word {lean}`ω` in the simple reflections of a
base, reduced or not, the product $`D_{i_1} \cdots D_{i_r}` of the Demazure operators along
{lean}`ω` equals their product along any reduced word {lean}`ν` for the Demazure product
$`\delta(\omega)` ({name}`CoxeterSystem.demazureProd`). So
$`D_{i_1} \cdots D_{i_r} = D_{\delta(\omega)}`, the Demazure operator of a single Weyl group
element. -/
theorem prod_map_demazureOperator_eq_of_wordProd_eq_demazureProd [P.IsReduced]
    {ω ν : List b.support} (hν : (TauCeti.weylCoxeterSystem P b).IsReduced ν)
    (h : (TauCeti.weylCoxeterSystem P b).wordProd ν =
      (TauCeti.weylCoxeterSystem P b).demazureProd ω) :
    (ω.map fun m : b.support ↦ P.demazureOperator m).prod =
      (ν.map fun m : b.support ↦ P.demazureOperator m).prod :=
  (TauCeti.weylCoxeterSystem P b).prod_map_eq_of_wordProd_eq_demazureProd _
    (P.prod_map_demazureOperator_braidWord b)
    (fun i ↦ LinearMap.ext (P.demazureOperator_demazureOperator i)) hν h

end Base

end RootPairing
