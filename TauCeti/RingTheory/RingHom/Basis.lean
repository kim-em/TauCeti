/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Rank
public import Mathlib.RingTheory.RingHom.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# Ring maps with explicit coordinates

Let $`\varphi \colon A \to B` be a ring map and $`L \colon B \simeq_{+} (\iota \to_0 A)` an additive
equivalence that is linear along $`\varphi`, that is $`L(\varphi(a) \cdot b) = a \cdot L(b)`. Then
$`L` is the coordinate map of a basis of $`B` over $`A` for the module structure
{name}`RingHom.toAlgebra` of φ; this only needs commutative semirings. For commutative rings,
$`\varphi` is then flat and {name}`RingHom.finrank` of φ is the constant function
{forward_lean}`Nat.card ι`. Since {forward_lean}`Nat.card ι = 0` for infinite $`\iota`, this is the
rank of $`\varphi` only when $`\iota` is finite.

The statements are about a ring map $`\varphi` rather than an $`A`-algebra $`B`. Applied to an
endomorphism $`\varphi \colon A \to A`, this keeps the module structure {name}`RingHom.toAlgebra`
of φ apart from the multiplication of $`A` on itself, which instance search would otherwise
prefer; the two structures are not defeq.

## Main results

* {forward}`RingHom.basisOfAddEquiv`: the basis of $`B` over $`A` along $`\varphi` with coordinates
  $`L`, with its coordinates and basis vectors computed by
  {forward}`RingHom.basisOfAddEquiv_repr_apply` and {forward}`RingHom.basisOfAddEquiv_apply`.
* {forward}`RingHom.flat_of_addEquiv`: $`\varphi` is flat.
* {forward}`RingHom.finrank_of_addEquiv`: {name}`RingHom.finrank` of φ is constantly
  {forward_lean}`Nat.card ι`; for finite $`\iota` this says that $`\varphi` has rank
  {forward_lean}`Nat.card ι` at every prime.
-/

public section

namespace RingHom

section Semiring

variable {A B ι : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)

include hL

/-- The basis of {lean}`B` over {lean}`A` along {lean}`φ` whose coordinates are given by {lean}`L`.
-/
noncomputable def basisOfAddEquiv : letI := φ.toAlgebra; Module.Basis ι A B :=
  letI := φ.toAlgebra
  .ofRepr { L with
    map_smul' a b := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hL a b }

/-- The coordinates of {name}`RingHom.basisOfAddEquiv` are given by {lean}`L`. -/
@[simp]
theorem basisOfAddEquiv_repr_apply (b : B) :
    letI := φ.toAlgebra; (basisOfAddEquiv φ L hL).repr b = L b := by
  simp [basisOfAddEquiv]

/-- The basis vectors of {name}`RingHom.basisOfAddEquiv` are the preimages under {lean}`L` of the
standard basis vectors. -/
@[simp]
theorem basisOfAddEquiv_apply (i : ι) :
    letI := φ.toAlgebra; basisOfAddEquiv φ L hL i = L.symm (Finsupp.single i 1) := by
  simp [basisOfAddEquiv]

end Semiring

section Ring

variable {A B ι : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)

include hL

/-- {lean}`φ` is flat when {lean}`L` gives coordinates of {lean}`B` over {lean}`A` along {lean}`φ`.
-/
theorem flat_of_addEquiv : φ.Flat :=
  letI := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  Module.Flat.of_free

/-- {lean}`RingHom.finrank φ` is constantly {lean}`Nat.card ι` when {lean}`L` gives coordinates of
{lean}`B` over {lean}`A` along {lean}`φ`. For finite {lean}`ι` this is the rank of {lean}`φ` at
every prime; for infinite {lean}`ι` both sides are $`0` by the convention of {name}`Nat.card` and
{name}`Module.finrank`, although {lean}`B` then has infinite rank. -/
theorem finrank_of_addEquiv : φ.finrank = fun _ ↦ Nat.card ι := by
  ext x
  let := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  have : Nontrivial A := x.nontrivial
  rw [RingHom.finrank, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_nat_card_basis (basisOfAddEquiv φ L hL), Pi.natCast_apply, Nat.cast_id]

end Ring

end RingHom
