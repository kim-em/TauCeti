/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RepresentationRing.Compact
public import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.BlockSubgroup
import TauCeti.Topology.Algebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The block subgroups detect the representation ring of the orthogonal group

The orthogonal group $`O(n)` is compact, so its representation ring $`R(O(n))`
({name}`TauCeti.contRepRing` of {name}`Matrix.orthogonalGroup`) over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}` is detected by characters. Every orthogonal matrix is conjugate in $`O(n)` to a block
matrix of signs $`\pm1` and plane rotations, an element of the image of a block embedding
{name}`TauCeti.orthogonalBlockHom`, a continuous group homomorphism
$`O(1)^s \times \operatorname{SO}(2)^r \to O(n)`
({name}`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`). Hence a virtual representation of
$`O(n)` is determined by its restrictions to the block subgroups
$`O(1)^s \times \operatorname{SO}(2)^r`, $`s + 2r = n`
({forward}`TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`).

This is how Atiyah and Singer compute the $`O(n)`-equivariant index of the Bott class of
$`\mathbb{R}^n`: the external product theorem gives its value on each block subgroup from the cases
of $`O(1)` acting on $`\mathbb{R}` and $`\operatorname{SO}(2)` acting on $`\mathbb{R}^2`, and
detection then gives it on $`O(n)`. Neither family alone suffices: the maximal torus
$`\operatorname{SO}(2)^r` of $`\operatorname{SO}(n)` misses the elements of determinant $`-1`, and
the finite group $`O(1)^n` of diagonal sign matrices misses the plane rotations by irrational
angles, so it cannot detect $`R(O(2))`. Together the block subgroups separate the determinant from
the trivial representation, since the determinant of a block matrix is the product of its $`O(1)`
signs ({name}`TauCeti.det_orthogonalBlockHom`).

## Main results

* {forward}`TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`: two virtual continuous
  representations of $`O(n)` with the same restriction to every block subgroup are equal.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §4, for the reduction from $`O(n)` to the subgroups
  $`O(1)^a \times \operatorname{SO}(2)^b`.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- *The block subgroups detect the representation ring of $`O(n)`.* Two virtual continuous
representations of the orthogonal group $`O(n)` over $`\mathbb{R}` or $`\mathbb{C}` are equal as
soon as their restrictions along every block embedding (a continuous homomorphism from
$`O(1)^s \times \operatorname{SO}(2)^r` to $`O(n)`) agree. -/
theorem eq_of_forall_contRepRingRes_orthogonalBlockHom_eq
    {x y : contRepRing 𝕜 (orthogonalGroup n ℝ)}
    (h : ∀ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n),
      contRepRingRes 𝕜 (orthogonalBlockHom e) x = contRepRingRes 𝕜 (orthogonalBlockHom e) y) :
    x = y :=
  eq_of_forall_contRepRingRes_eq (fun i : Σ s r : ℕ, Fin s ⊕ Fin 2 × Fin r ≃ n ↦
      orthogonalBlockHom i.2.2)
    (fun g ↦ by
      obtain ⟨s, r, e, p, c, hg⟩ := exists_mul_orthogonalBlockHom_mul_inv_eq g
      exact ⟨⟨s, r, e⟩, p, c, hg⟩)
    fun i ↦ h i.1 i.2.1 i.2.2

end TauCeti
