/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Axioms
public import TauCeti.Algebra.Vertex.Dong
import scripts.DocRoles

set_option doc.verso true

/-!
# State–field correspondence for integer products

Let $`A`, a term of {forward_lean (ns := TauCeti)}`FormalVertexAxioms R V`, be a formal vertex
algebra over a commutative ring $`R`. While the axioms of
{forward_lean (ns := TauCeti.FormalVertexAxioms)}`FormalVertexAxioms` are division-free, recovering
the negative modes of a field on the vacuum from powers of the translation operator $`T` via
$`k! \cdot a_{(-k-1)}|0\rangle = T^k a` requires cancelling $`k!`, i.e. unique divisibility
{name}`HasUniqueDiv` on $`V` (satisfied in particular by every $`\mathbb{Q}`-module).

Under {name}`HasUniqueDiv` on $`V`, Dong's lemma
({name}`VertexOperator.IsLocalOfOrder.nthProduct_left`) and Goddard uniqueness for translation
covariant fields
({name (full := TauCeti.FormalVertexAxioms.eq_field_of_lie_translation)}`FormalVertexAxioms.eq_field_of_lie_translation`)
identify the state–field map on every integer mode product $`(a_{(n)} b)` ($`n : \mathbb{Z}`) with
the $`n`-th field product $`Y(a, z)_{(n)} Y(b, z)`.

## Main results

* {forward}`TauCeti.FormalVertexAxioms.field_ncoeff_apply`: state–field correspondence
  $`Y(a_{(n)} b, z) = Y(a, z)_{(n)} Y(b, z)` for all $`n : \mathbb{Z}` under {name}`HasUniqueDiv` on
  $`V`, together with the specializations
  {forward (full := TauCeti.FormalVertexAxioms.field_ncoeff_neg_one_apply)}`field_ncoeff_neg_one_apply`,
  {forward (full := TauCeti.FormalVertexAxioms.field_ncoeff_natCast_apply)}`field_ncoeff_natCast_apply`,
  {forward (full := TauCeti.FormalVertexAxioms.field_ncoeff_zero_apply)}`field_ncoeff_zero_apply`,
  and
  {forward (full := TauCeti.FormalVertexAxioms.field_ncoeff_neg_natCast_sub_one_apply)}`field_ncoeff_neg_natCast_sub_one_apply`.

## References

* V. Kac, _Vertex Algebras for Beginners_, 2nd ed., §4.5 (Theorem 4.5, state–field correspondence
  for $`n`-th products).
* H. Li, _Local systems of vertex operators, vertex superalgebras and modules_, J. Pure Appl.
  Algebra 109 (1996), 143–195, Proposition 3.2.7.
* E. Frenkel, D. Ben-Zvi, _Vertex Algebras and Algebraic Curves_, 2nd ed., §3.2.
-/

public section

noncomputable section

open scoped VertexOperator
open VertexOperator

namespace TauCeti

namespace FormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (A : FormalVertexAxioms R V)

/-- *State–field correspondence for integer products.* When {lean}`V` has unique divisibility (in
particular over any $`\mathbb{Q}`-module), the field of every {lean}`n`-th product $`a_{(n)} b`
($`n : \mathbb{Z}`) is the {lean}`n`-th field product
$`\operatorname{nthProduct}(n, Y(a, z), Y(b, z))`. -/
theorem field_ncoeff_apply [HasUniqueDiv V] (a b : V) (n : ℤ) :
    A.field (((A.field a)[[n]]) b) = nthProduct n (A.field a) (A.field b) := by
  have hA := A.ncoeff_field_apply_vacuum_of_nonneg a
  have hB := A.ncoeff_field_apply_vacuum_of_nonneg b
  have hvac := ncoeff_neg_one_nthProduct_apply hA hB n
  rw [A.ncoeff_neg_one_field_apply_vacuum] at hvac
  rw [← hvac]
  refine (A.eq_field_of_lie_translation (fun c ↦ ?_)
    (lie_ncoeff_nthProduct (A.lie_translation_ncoeff a) (A.lie_translation_ncoeff b) n)).symm
  obtain ⟨r₀, h₀⟩ := A.exists_isLocalOfOrder a b
  obtain ⟨r₁, h₁⟩ := A.exists_isLocalOfOrder a c
  obtain ⟨r₂, h₂⟩ := A.exists_isLocalOfOrder b c
  exact ⟨_, h₀.nthProduct_left h₁ h₂ n⟩

/-- The field of the $`(-1)`-st product $`a_{(-1)} b` is the normal-ordered product
$`:Y(a,z) Y(b,z):`. -/
theorem field_ncoeff_neg_one_apply [HasUniqueDiv V] (a b : V) :
    A.field (((A.field a)[[-1]]) b) = normalOrder (A.field a) (A.field b) := by
  simp [A.field_ncoeff_apply]

/-- For $`n : \mathbb{N}`, the field of $`a_{(n)} b` is
$`\operatorname{nonnegResidueProduct}(n, Y(a,z), Y(b,z))`. -/
theorem field_ncoeff_natCast_apply [HasUniqueDiv V] (a b : V) (n : ℕ) :
    A.field (((A.field a)[[(n : ℤ)]]) b) = nonnegResidueProduct n (A.field a) (A.field b) := by
  rw [A.field_ncoeff_apply, nthProduct_natCast]

/-- The field of the $`0`-th product $`a_{(0)} b` is
$`\operatorname{nonnegResidueProduct}(0, Y(a,z), Y(b,z))`. -/
theorem field_ncoeff_zero_apply [HasUniqueDiv V] (a b : V) :
    A.field (((A.field a)[[0]]) b) = nonnegResidueProduct 0 (A.field a) (A.field b) := by
  rw [A.field_ncoeff_apply, nthProduct_zero]

/-- For $`k : \mathbb{N}`, $`Y(a_{(-k-1)} b, z)` is $`:(\partial_z^{(k)} Y(a, z)) Y(b, z):`. -/
theorem field_ncoeff_neg_natCast_sub_one_apply [HasUniqueDiv V] (a b : V) (k : ℕ) :
    A.field (((A.field a)[[-(k : ℤ) - 1]]) b) =
      normalOrder (hasseDeriv k (A.field a)) (A.field b) := by
  rw [A.field_ncoeff_apply, nthProduct_neg_natCast_sub_one]

end FormalVertexAxioms

end TauCeti
