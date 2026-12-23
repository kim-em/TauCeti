/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
-- Proof-only: base change preserves the degree of an isogeny, and `[n]`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
-- Proof-only: Galois descent of isogenies from a separable closure, and faithful base change.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring multiplication through a separable isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`F`. This file proves
that $`[\deg \varphi]` factors through $`\varphi`, by a unique isogeny $`\chi : W_2 \to W_1`, in two
cases (Silverman III.6.1):

* when the kernel of $`\varphi` has $`\deg \varphi` points: every point of $`\ker \varphi` is killed
  by the order of $`\ker \varphi`, which is $`\deg \varphi`, so the kernel form of the factorisation
  theorem {name}`TauCeti.Isogeny.existsUnique_comp_eq_iff_ker_le` applies;
* when $`\varphi` is separable, over any field. Over a separably closed field the kernel of
  $`\varphi` has exactly $`\deg \varphi` points ({name}`TauCeti.Isogeny.card_ker_eq_degree`), which
  is the first case. Over an arbitrary field $`F`, the factor $`\chi` of the base change of
  $`[\deg \varphi]` through the base change of $`\varphi` to a separable closure $`L` is fixed by
  $`\operatorname{Gal}(L/F)`: conjugating $`\chi` gives another factor, since $`\varphi` and
  $`[\deg \varphi]` are defined over $`F`, and the factor is unique. So $`\chi` descends to $`F`
  ({name}`TauCeti.Isogeny.existsUnique_map_eq_iff_galoisFixed`), and the descent is a factor of
  $`[\deg \varphi]` through $`\varphi` because base change is faithful. This is the descent step of
  Silverman III.6.1; the extension attached to $`\varphi` need not be Galois over $`F` itself.

The separable case is the input from which
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic")}`TauCeti.Isogeny.dual`
constructs the dual of an arbitrary isogeny, through Frobenius. Any factor of $`[\deg \varphi]`
through $`\varphi` has degree $`\deg \varphi`, by the tower formula and $`\deg [n] = n^2`.

## Main results

* {forward}`TauCeti.Isogeny.existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq`:
  when $`\#\ker \varphi = \deg \varphi`, there is a unique $`\chi` with
  $`\chi \circ \varphi = [\deg \varphi]`.
* {forward}`TauCeti.Isogeny.degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree`: any such $`\chi`
  has degree $`\deg \varphi`.
* {forward}`TauCeti.Isogeny.existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable`:
  $`[\deg \varphi]` factors uniquely through a separable isogeny $`\varphi`, over any field.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4.8, III.4.10,
  III.4.11 and III.6.1.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

section

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic]

/-- *$`[\deg \varphi]` factors through {lean}`φ` when the kernel of {lean}`φ` has $`\deg \varphi`
points.* The factor $`\chi : W_2 \to W_1` with $`\chi \circ \varphi = [\deg \varphi]` is unique; it
is the dual isogeny of {lean}`φ` (Silverman III.6.1). The kernel of {lean}`φ` is a group of order
$`\deg \varphi`, so $`[\deg \varphi]` kills it, and the kernel form of the factorisation theorem
applies. -/
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq {φ : Isogeny W₁ W₂}
    (hφ : Nat.card φ.ker = φ.degree) :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_pos.ne') := by
  refine (existsUnique_comp_eq_iff_ker_le hφ _).2 fun P hP ↦ ?_
  rw [mem_ker_mulByIntIsogenyOfNeZero_iff, natCast_zsmul, ← hφ]
  exact congrArg Subtype.val (card_nsmul_eq_zero' (G := φ.ker) (x := ⟨P, hP⟩))

omit [DecidableEq F] in
/-- *A factor of $`[\deg \varphi]` through {lean}`φ` has the degree of {lean}`φ`*:
$`\deg \chi \cdot \deg \varphi = \deg [\deg \varphi]`, which is $`(\deg \varphi)^2`. No hypothesis
on the kernel of {lean}`φ` is needed. -/
theorem degree_eq_of_comp_eq_mulByIntIsogenyOfNeZero_degree {φ : Isogeny W₁ W₂}
    {χ : Isogeny W₂ W₁} {hn : (φ.degree : ℤ) ≠ 0}
    (h : χ.comp φ = mulByIntIsogenyOfNeZero W₁ hn) : χ.degree = φ.degree := by
  have hdeg := congrArg degree h
  rw [degree_comp, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, sq] at hdeg
  exact Nat.eq_of_mul_eq_mul_right φ.degree_pos hdeg

end

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
  [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]

/-- *$`[\deg \varphi]` factors uniquely through a separable isogeny {lean}`φ`*, over any field
(Silverman III.6.1). -/
theorem existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_isSeparable :
    ∃! χ : Isogeny W₂ W₁,
      χ.comp φ = mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' h h' ↦
    comp_right_injective φ (h.trans h'.symm)
  let L := SeparableClosure F
  let ι := algebraMap F L
  -- `φ` and `[deg φ]` base-change to the separable closure, where the factor exists
  let φL : Isogeny (W₁⁄L).toAffine (W₂⁄L).toAffine := φ.map ι
  let nL : Isogeny (W₁⁄L).toAffine (W₁⁄L).toAffine :=
    (mulByIntIsogenyOfNeZero W₁ (n := φ.degree) (mod_cast φ.degree_ne_zero)).map ι
  have : Algebra.IsSeparable φL.fieldPullback.fieldRange (W₁⁄L).toAffine.FunctionField :=
    isSeparable_map φ ι
  have hn : mulByIntIsogenyOfNeZero (W₁⁄L).toAffine (n := φL.degree)
      (mod_cast φL.degree_ne_zero) = nL :=
    ((mulByIntIsogeny_map W₁ ι _).trans <| (mulByIntIsogeny_inj (W₁.map ι)
      (m := φ.degree) (n := (φ.map ι).degree) _ _).2 (by rw [degree_map])).symm
  obtain ⟨χ, hχ, -⟩ :=
    existsUnique_comp_eq_mulByIntIsogenyOfNeZero_degree_of_card_ker_eq (card_ker_eq_degree φL)
  rw [hn] at hχ
  -- conjugating the factor gives a factor, since `φ` and `[deg φ]` are defined over `F`
  have hfix (σ : L ≃ₐ[F] L) : χ.galoisConj W₂ W₁ σ = χ := by
    have hφ : φL.galoisConj W₁ W₂ σ = φL := galoisConj_map_algebraMap W₁ W₂ φ σ
    refine comp_right_injective φL ?_
    calc (χ.galoisConj W₂ W₁ σ).comp φL
        = (χ.galoisConj W₂ W₁ σ).comp (φL.galoisConj W₁ W₂ σ) := by rw [hφ]
      _ = nL.galoisConj W₁ W₁ σ := by rw [← galoisConj_comp, hχ]
      _ = χ.comp φL := (galoisConj_map_algebraMap W₁ W₁ _ σ).trans hχ.symm
  -- so it descends, and the descent is a factor because base change is faithful
  obtain ⟨χ₀, hχ₀, -⟩ := (existsUnique_map_eq_iff_galoisFixed W₂ W₁ χ).2 hfix
  refine ⟨χ₀, Hom.ofIsogeny_injective (Hom.map_injective ι ?_)⟩
  have h : (χ₀.comp φ).map ι = nL := (comp_map χ₀ φ ι).trans <| hχ₀ ▸ hχ
  exact (Hom.ofIsogeny_map _ ι).trans
    ((congrArg Hom.ofIsogeny h).trans (Hom.ofIsogeny_map _ ι).symm)

end TauCeti.Isogeny

end
