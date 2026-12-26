/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Level
import scripts.DocRoles

set_option doc.verso true

/-!
# The transpose anti-involution of a permutation Hecke algebra

For a group $`G` acting on a set $`S` and a commutative ring $`A`, the *transpose*
$`h^T(x, y) = h(y, x)` preserves the permutation Hecke module $`\operatorname{Fun}_G(S \times S, A)`
({name}`TauCeti.permutationHeckeModule`): it is invariant under the diagonal action, and it swaps
the diagonal orbits. It is an involution, reverses the matrix product, and fixes the unit, so for
finitely many orbits it is an algebra isomorphism
$`\operatorname{Fun}_G(S \times S, A) \simeq_{A\text{-alg}} \operatorname{Fun}_G(S \times S, A)^{\mathrm{mop}}`
({forward}`TauCeti.PermutationHecke.transposeAlgEquiv`). It sends the indicator of the orbit of
$`(x, y)` to the indicator of the orbit of $`(y, x)`.

For the Hecke algebra of a level $`H(G, U; A)` ({name}`TauCeti.HeckeAlgebraLevel`) the orbits of
$`G / U \times G / U` are the double cosets: the orbit of $`(U, gU)` corresponds to $`UgU`. The
transpose sends the indicator of the orbit of $`(U, gU)` to that of $`(U, g^{-1}U)`
({forward}`TauCeti.HeckeAlgebraLevel.transpose_indicator_orbit`), that is
$`[UgU] \mapsto [Ug^{-1}U]`, and identifies $`H(G, U; A)` with its opposite algebra.

## Main definitions

* {forward}`TauCeti.PermutationHecke.transpose`: the transpose, an involutive $`A`-linear
  equivalence of $`\operatorname{Fun}_G(S \times S, A)`.
* {forward}`TauCeti.PermutationHecke.transposeAlgEquiv`: for finitely many orbits, the transpose as
  an algebra isomorphism with the opposite algebra.

## Main results

* {forward}`TauCeti.PermutationHecke.transpose_mul`: $`(h_1 \cdot h_2)^T = h_2^T \cdot h_1^T`.
* {forward}`TauCeti.PermutationHecke.transpose_one`: $`1^T = 1`.
* {forward}`TauCeti.PermutationHecke.transpose_indicator_orbit`: the transpose of an orbit
  indicator.
* {forward}`TauCeti.HeckeAlgebraLevel.transpose_indicator_orbit`: $`[UgU] \mapsto [Ug^{-1}U]`.

## References

* D. Treumann and A. Venkatesh, _Functoriality, Smith theory, and the Brauer homomorphism_,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section
noncomputable section

open MulAction

namespace TauCeti

namespace PermutationHecke

variable {G S : Type*} [Group G] [MulAction G S] {A : Type*} [CommRing A]

/-- The transpose $`(x, y) \mapsto h(y, x)` of an element of $`\operatorname{Fun}_G(S \times S, A)`
lies in $`\operatorname{Fun}_G(S \times S, A)`. -/
theorem transpose_mem (h : permutationHeckeModule G S A) :
    (fun p : S × S ↦ (h : S × S → A) p.swap) ∈ permutationHeckeModule G S A := by
  have hh := mem_iff.1 h.property
  refine mem_iff.2 ⟨fun g p ↦ hh.1 g p.swap, ?_⟩
  refine (hh.2.image (MulAction.orbitRelQuotientProdComm G S S)).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨Quotient.mk _ p.swap, ⟨p.swap, hp, rfl⟩, MulAction.orbitRelQuotientProdComm_mk _⟩

variable (G S A) in
/-- The *transpose* $`h^T(x, y) = h(y, x)` on $`\operatorname{Fun}_G(S \times S, A)`, an involutive
{lean}`A`-linear equivalence. -/
def transpose : permutationHeckeModule G S A ≃ₗ[A] permutationHeckeModule G S A where
  toFun h := ⟨_, transpose_mem h⟩
  invFun h := ⟨_, transpose_mem h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem transpose_apply (h : permutationHeckeModule G S A) (x y : S) :
    ((transpose G S A h : permutationHeckeModule G S A) : S × S → A) (x, y) =
      (h : S × S → A) (y, x) :=
  (rfl)

@[simp]
theorem transpose_transpose (h : permutationHeckeModule G S A) :
    transpose G S A (transpose G S A h) = h :=
  (rfl)

@[simp]
theorem transpose_symm : (transpose G S A).symm = transpose G S A :=
  (rfl)

/-- The transpose of the indicator of the orbit of {lean}`p` is the indicator of the orbit of
{lean}`p.swap`. -/
@[simp]
theorem transpose_indicator_orbit (p : S × S) :
    transpose G S A ⟨_, indicator_orbit_mem p⟩ = ⟨_, indicator_orbit_mem p.swap⟩ := by
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  have hq := MulAction.swap_mem_orbit_swap_iff (G := G) (p := p.swap) (q := (x, y))
  rw [Prod.swap_swap, Prod.swap_prod_mk] at hq
  classical
  simp only [transpose_apply, Set.indicator_apply, hq, Pi.one_apply]

variable [FiniteStabilizerOrbits G S]

/-- *The transpose reverses the matrix product*: $`(h_1 \cdot h_2)^T = h_2^T \cdot h_1^T`. -/
@[simp]
theorem transpose_mul (h₁ h₂ : permutationHeckeModule G S A) :
    transpose G S A (h₁ * h₂) = transpose G S A h₂ * transpose G S A h₁ := by
  refine Subtype.ext (funext fun ⟨x, z⟩ ↦ ?_)
  rw [transpose_apply, mul_apply, mul_apply]
  exact finsum_congr fun y ↦ by rw [transpose_apply, transpose_apply, mul_comm]

omit [FiniteStabilizerOrbits G S] in
/-- The transpose fixes the unit. -/
@[simp]
theorem transpose_one [Finite (orbitRel.Quotient G S)] :
    transpose G S A (1 : permutationHeckeModule G S A) = 1 := by
  classical
  refine Subtype.ext (funext fun ⟨x, y⟩ ↦ ?_)
  rw [transpose_apply, one_apply, one_apply, Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

variable (G S A) in
/-- *The transpose anti-involution*: for finitely many orbits, the transpose is an algebra
isomorphism of $`\operatorname{Fun}_G(S \times S, A)` with its opposite algebra. -/
def transposeAlgEquiv [Finite (orbitRel.Quotient G S)] :
    permutationHeckeModule G S A ≃ₐ[A] (permutationHeckeModule G S A)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv ((transpose G S A).trans (MulOpposite.opLinearEquiv A))
    fun h₁ h₂ ↦ by simp

@[simp]
theorem transposeAlgEquiv_apply [Finite (orbitRel.Quotient G S)]
    (h : permutationHeckeModule G S A) :
    transposeAlgEquiv G S A h = MulOpposite.op (transpose G S A h) :=
  (rfl)

@[simp]
theorem transposeAlgEquiv_symm_apply [Finite (orbitRel.Quotient G S)]
    (h : (permutationHeckeModule G S A)ᵐᵒᵖ) :
    (transposeAlgEquiv G S A).symm h = transpose G S A h.unop :=
  (rfl)

end PermutationHecke

namespace HeckeAlgebraLevel

variable {G : Type*} [Group G] {U : Subgroup G} {A : Type*} [CommRing A]

/-- *$`[UgU] \mapsto [Ug^{-1}U]`*: in the Hecke algebra of level {lean}`U`, the transpose sends the
indicator of the orbit of $`(U, gU)`, the basis element of the double coset $`UgU`, to the indicator
of the orbit of $`(U, g^{-1}U)`. -/
theorem transpose_indicator_orbit (g : G) :
    PermutationHecke.transpose G (G ⧸ U) A
        ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), (g : G ⧸ U))⟩ =
      ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ U), ((g⁻¹ : G) : G ⧸ U))⟩ := by
  have horb : orbit G ((g : G ⧸ U), ((1 : G) : G ⧸ U)) =
      orbit G (((1 : G) : G ⧸ U), ((g⁻¹ : G) : G ⧸ U)) :=
    orbit_eq_iff.2 ⟨g, by simp [Prod.smul_mk, MulAction.Quotient.smul_mk]⟩
  rw [PermutationHecke.transpose_indicator_orbit, Subtype.mk.injEq, Prod.swap_prod_mk, horb]

end HeckeAlgebraLevel

end TauCeti
