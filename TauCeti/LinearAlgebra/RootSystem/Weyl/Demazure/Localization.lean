/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Subword
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The fixed-point formula for products of Demazure operators

Let $`P` be a root datum with weight lattice $`M`, let $`D_i` be the integral Demazure operator of
the root $`\alpha_i` on $`\mathbb{Z}[M]` ({name}`RootPairing.demazureOperator`), and let
$`\omega = i_1 \cdots i_r` be any word in the indices of the roots, reduced or not. This file proves
the *fixed-point formula*

$`D_{i_1} \cdots D_{i_r}(e^{\lambda}) = \sum_{\varepsilon \in \{0,1\}^r} e^{w_r \lambda} / \prod_{j=1}^r (1 - e^{-\beta_j})`,

where for each $`\varepsilon` we write
$`w_j = s_{i_1}^{\varepsilon_1} \cdots s_{i_j}^{\varepsilon_j}` and
$`\beta_j = (-1)^{\varepsilon_j} w_{j-1} \alpha_{ij} = w_j \alpha_{ij}`. Geometrically, the $`2^r`
choices $`\varepsilon` index the fixed points of the maximal torus on the Bott–Samelson variety of
the word, $`\beta_1, \ldots, \beta_r` are the weights of the torus on the tangent space there, and
$`e^{w_r \lambda}` is its weight on the fibre of the pulled-back line bundle $`L_{\lambda}`. The
right-hand side is then the Atiyah–Bott localization of the torus-equivariant Euler characteristic
of that line bundle, and the formula says that this a priori rational expression is the element
$`D_{i_1} \cdots D_{i_r}(e^{\lambda})` of the group algebra.

Both sides are read after a ring homomorphism $`\varphi` from $`\mathbb{Z}[M]` to $`F` into a field
under which every denominator $`1 - e^{-\beta_j}` survives; for instance $`\varphi` may be the
inclusion of $`\mathbb{Z}[M]` into its field of fractions when $`\mathbb{Z}[M]` is a domain (as it
is for a lattice $`M`), or the evaluation of the exponentials at a regular point of a torus. The
formula holds for every element $`f` of $`\mathbb{Z}[M]` in place of $`e^{\lambda}`, with $`w_r f`
in place of $`e^{w_r \lambda}`.

## The argument

For one root it is the localization identity $`(1 - e^{-\alpha}) D_i(g) = g - e^{-\alpha} s_i(g)` of
{module}`TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic`, rewritten with
$`-e^{-\alpha} / (1 - e^{-\alpha}) = 1 / (1 - e^{\alpha})` as the two-point sum
$`D_i(g) = g / (1 - e^{-\alpha}) + s_i(g) / (1 - e^{\alpha})`
({forward}`RootPairing.map_demazureOperator_eq_add_div`). For a longer word $`i :: \omega` apply
this to $`g = D_{\omega}(f)`, and expand both $`\varphi(g)` and $`\varphi(s_i g)` by induction, the
latter for the homomorphism $`\varphi \circ s_i`. The terms with $`\varepsilon_1 = 0` come from
$`\varphi(g)` and those with $`\varepsilon_1 = 1` from $`\varphi(s_i g)`: moving $`s_i` inside
multiplies every later $`w_j` on the left by $`s_i`, and so applies $`s_i` to every later weight
$`\beta_j`.

The subword data $`w_j` ({name}`RootPairing.subwordPrefixProd`, {name}`RootPairing.subwordProd`) and
$`\beta_j` ({name}`RootPairing.subwordRoot`) are defined in
{module}`TauCeti.LinearAlgebra.RootSystem.Weyl.Subword`, and the reindexing step uses
{name}`RootPairing.mapDomainRingEquiv_reflection_mapDomain_smul` of
{module}`TauCeti.LinearAlgebra.RootSystem.Weyl.GroupAlgebra`.

## Main results

* {forward}`RootPairing.map_demazureOperator_eq_add_div`: the fixed-point formula for a single
  Demazure operator.
* {forward}`RootPairing.map_prod_map_demazureOperator_apply_eq_sum_div`: *the fixed-point formula*
  for the product of the Demazure operators along any word, applied to any element of
  $`\mathbb{Z}[M]`, and {forward}`RootPairing.map_prod_map_demazureOperator_single_eq_sum_div`: its
  form on a weight $`e^{\lambda}`.

## References

* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
* M. F. Atiyah, R. Bott, *A Lefschetz fixed point formula for elliptic complexes. II.
  Applications*, Ann. of Math. 88 (1968), 451–491.
* S. Kumar, _Kac–Moody Groups, their Flag Varieties and Representation Theory_, Progress in
  Mathematics 204, Birkhäuser (2002), §8.1.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra (single mapDomain mapDomainRingEquiv mapDomain_single single_mul_single
  one_def)

/-! ### The fixed-point formula -/

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {F : Type*} [Field F]

variable (P) in
/-- *The fixed-point formula for one Demazure operator*: for a ring homomorphism $`\varphi` from
$`\mathbb{Z}[M]` to $`F` into a field under which $`1 - e^{-\alpha_i}` does not vanish (and hence
neither does $`1 - e^{\alpha_i}`, as $`e^{\alpha_i}` is the inverse of $`e^{-\alpha_i}`),

$`\varphi(D_i g) = \varphi(g) / (1 - \varphi(e^{-\alpha_i})) + \varphi(s_i g) / (1 - \varphi(e^{\alpha_i}))`.

On $`g = e^x` the right-hand side is the Atiyah–Bott two-fixed-point sum for the
degree-$`\langle x, \alpha_i^\vee \rangle` line bundle on the projective line; this result is the
algebraic identity only. -/
theorem map_demazureOperator_eq_add_div (φ : AddMonoidAlgebra ℤ M →+* F) (i : ι)
    (h : 1 - φ (single (-P.root i) 1) ≠ 0) (g : AddMonoidAlgebra ℤ M) :
    φ (P.demazureOperator i g) =
      φ g / (1 - φ (single (-P.root i) 1)) +
        φ (mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv g) / (1 - φ (single (P.root i) 1)) := by
  have hloc := congr(φ $(P.one_sub_single_neg_root_mul_demazureOperator i g))
  have hunit : φ (single (-P.root i) 1) * φ (single (P.root i) 1) = 1 := by
    rw [← map_mul, single_mul_single, neg_add_cancel, mul_one, ← one_def, map_one]
  have h' : 1 - φ (single (P.root i) 1) ≠ 0 := by
    intro h0
    apply h
    linear_combination -hunit - φ (single (-P.root i) 1) * h0
  simp only [map_mul, map_sub, map_one] at hloc
  rw [div_add_div _ _ h h', eq_div_iff (mul_ne_zero h h')]
  linear_combination (1 - φ (single (P.root i) 1)) * hloc +
    φ (mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv g) * hunit

/-- *The fixed-point formula for a product of Demazure operators.* Let $`\omega = i_1 \cdots i_r` be
any word, and let $`\varphi` from $`\mathbb{Z}[M]` to $`F` be a ring homomorphism into a field under
which no denominator $`1 - e^{-\beta_j}` vanishes, $`\beta_j` being the roots
{name}`RootPairing.subwordRoot` applied to {lean}`ω`, ε and j of the subwords
$`\varepsilon \in \{0,1\}^r`. Then for every $`f \in \mathbb{Z}[M]`,

$`\varphi(D_{i_1} \cdots D_{i_r} f) = \sum_{\varepsilon \in \{0,1\}^r} \varphi(w_r f) / \prod_{j} (1 - \varphi(e^{-\beta_j}))`,

where $`w_r = s_{i_1}^{\varepsilon_1} \cdots s_{i_r}^{\varepsilon_r}` is
{name}`RootPairing.subwordProd` applied to {lean}`ω` and ε. -/
theorem map_prod_map_demazureOperator_apply_eq_sum_div (φ : AddMonoidAlgebra ℤ M →+* F) (ω : List ι)
    (hφ : ∀ ε k, 1 - φ (single (-P.subwordRoot ω ε k) 1) ≠ 0) (f : AddMonoidAlgebra ℤ M) :
    φ ((ω.map P.demazureOperator).prod f) =
      ∑ ε : Fin ω.length → Bool, φ (mapDomain (P.subwordProd ω ε • ·) f) /
        ∏ k, (1 - φ (single (-P.subwordRoot ω ε k) 1)) := by
  induction ω generalizing φ with
  | nil =>
    have hid : mapDomain (fun x : M ↦ x) f = f := AddMonoidAlgebra.mapDomain_id f
    simp [hid]
  | cons i ω ih =>
    -- `sᵢ` as a ring endomorphism of `ℤ[M]`.
    set s : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ M :=
      (mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv).toRingHom
    -- The hypotheses on `ω` for `φ` and for `φ ∘ sᵢ` are those on `i :: ω` with `ε₁ = 0, 1`.
    have h₀ (ε : Fin ω.length → Bool) (k : Fin ω.length) :
        1 - φ (single (-P.subwordRoot ω ε k) 1) ≠ 0 := by
      simpa using hφ (Fin.cons false ε) k.succ
    have h₁ (ε : Fin ω.length → Bool) (k : Fin ω.length) :
        1 - (φ.comp s) (single (-P.subwordRoot ω ε k) 1) ≠ 0 := by
      simpa [s] using hφ (Fin.cons true ε) k.succ
    have hα : 1 - φ (single (-P.root i) 1) ≠ 0 := by
      simpa using hφ (Fin.cons false fun _ ↦ false) 0
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      map_demazureOperator_eq_add_div P φ i hα,
      ← RingEquiv.coe_toRingHom, ← RingHom.comp_apply, ih φ h₀, ih (φ.comp s) h₁]
    -- Split `ε ∈ {0,1}^{r+1}` as `(ε₁, ε')`.
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv (n := ω.length) fun _ ↦ Bool) _ _
      fun _ ↦ rfl)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun ε _ ↦ ?_ <;>
      simp only [Fin.consEquiv_apply, subwordProd_cons, List.length_cons, Fin.prod_univ_succ,
        subwordRoot_cons_zero, subwordRoot_cons_succ, Bool.false_eq_true, ↓reduceIte, one_mul,
        one_smul, neg_neg, div_div, RingHom.comp_apply, s, RingEquiv.coe_toRingHom,
        mapDomainRingEquiv_reflection_mapDomain_smul, AddMonoidAlgebra.mapDomainRingEquiv_single,
        map_neg]
    · simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, weylGroup.ofIdx_smul,
        Equiv.reflection_smul]
      rw [mul_comm]
    · rw [mul_comm]

/-- *The fixed-point formula on a weight*: for any word $`\omega = i_1 \cdots i_r` and any weight
$`\lambda`,

$`\varphi(D_{i_1} \cdots D_{i_r}(e^{\lambda})) = \sum_{\varepsilon \in \{0,1\}^r} \varphi(e^{w_r \lambda}) / \prod_{j} (1 - \varphi(e^{-\beta_j}))`,

whenever no denominator vanishes under {lean}`φ`. The right-hand side is the Atiyah–Bott
localization sum, the expected fixed-point contributions of the pullback of $`L_{\lambda}` to the
Bott–Samelson variety of {lean}`ω`; identifying it with the torus-equivariant Euler characteristic
is not part of this result. -/
theorem map_prod_map_demazureOperator_single_eq_sum_div (φ : AddMonoidAlgebra ℤ M →+* F)
    (ω : List ι) (hφ : ∀ ε k, 1 - φ (single (-P.subwordRoot ω ε k) 1) ≠ 0) (lam : M) :
    φ ((ω.map P.demazureOperator).prod (single lam 1)) =
      ∑ ε : Fin ω.length → Bool, φ (single (P.subwordProd ω ε • lam) 1) /
        ∏ k, (1 - φ (single (-P.subwordRoot ω ε k) 1)) := by
  simp [map_prod_map_demazureOperator_apply_eq_sum_div φ ω hφ, mapDomain_single]

end RootPairing
