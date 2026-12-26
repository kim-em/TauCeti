/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.RingTheory.SeparabilityIdempotent
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Projection.IdealSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Centralizers of separable algebras and reduction modulo an ideal

Let $`\iota \colon A \to B` be a homomorphism of $`R`-algebras. An element
$`t = \sum_i x_i \otimes y_i` of $`A \otimes_{R} A` acts $`R`-linearly on $`B` by
$`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)` ({forward}`AlgHom.mulLeftRightTensor`). When $`e` is
a separability idempotent ({name}`TauCeti.IsSeparabilityIdempotent`), so that $`\sum_i x_i y_i = 1`
and $`(a \otimes 1) e = e (1 \otimes a)`, the map $`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)` is
an $`R`-linear projection of $`B` onto the centralizer of $`\iota(A)`. It commutes with every
algebra homomorphism $`r \colon B \to B'`, taken with $`r \circ \iota` on the target.

Two consequences follow. First, a surjective algebra homomorphism $`r \colon B \to B'` maps the
centralizer of $`\iota(A)` onto the centralizer of $`r(\iota(A))`: lift an element of the target
centralizer to $`B` and project. Second, the centralizer $`C` of $`\iota(A)` is the image of an
$`R`-linear projection of $`B`, so it meets $`I \cdot B` in $`I \cdot C` for every ideal $`I` of
$`R` ({name}`LinearMap.IsProj.smul_top_inf_eq_smul`). Hence if $`r` is moreover surjective with
kernel $`I \cdot B`, it induces an isomorphism from $`C / I \cdot C`, that is
$`C \otimes_{R} R / I`, onto the centralizer of $`r(\iota(A))`
({forward}`TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`).

For $`B = M_n(R)`, a separable algebra $`A` acting on $`R^n`, an ideal $`I` and $`r` the reduction
modulo $`I`, this is the _centralizer base-change identity_: $`C / I \cdot C` is the centralizer of
the image of $`A` in $`M_n(R / I)`. Separability is needed: for $`R = \mathbb{Z}_l` and
$`A = R[\varepsilon]/(\varepsilon^2)` acting on $`R^2` by $`\varepsilon \mapsto l \cdot E_{12}`, the
centralizer of the image consists of the upper triangular matrices with equal diagonal entries,
while modulo $`l` the element $`\varepsilon` acts by zero and the centralizer is all of
$`M_2(\mathbb{F}_l)`.

This is how a statement about the commutant of a separable $`\mathbb{F}_l`-algebra acting on
$`\mathbb{F}_l^n` lifts, through Nakayama's lemma, to the commutant of a separable
$`\mathbb{Z}_l`-order acting on $`\mathbb{Z}_l^n`: for instance, for an abelian variety $`X` and a
prime $`l` at which $`\operatorname{End}(X) \otimes \mathbb{Z}_l` is separable, from
$`\operatorname{End}(X) \otimes \mathbb{F}_l` acting on the $`l`-torsion of $`X` to
$`\operatorname{End}(X) \otimes \mathbb{Z}_l` acting on its Tate module.

## Main definitions

* {forward}`AlgHom.mulLeftRightTensor`: the $`R`-linear map
  $`t \mapsto (b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i))` for $`t = \sum_i x_i \otimes y_i`.
* {forward}`TauCeti.IsSeparabilityIdempotent.centralizerQuotientEquiv`: for a surjective $`r` with
  kernel $`I \cdot B`, the isomorphism $`C / I \cdot C \simeq_{R} C'` of $`R`-modules between the
  centralizer modulo $`I` and the centralizer $`C'` of $`r(\iota(A))`.

## Main results

* {forward}`TauCeti.IsSeparabilityIdempotent.mulLeftRightTensor_mem_centralizer`,
  {forward}`TauCeti.IsSeparabilityIdempotent.mulLeftRightTensor_eq_self_of_mem_centralizer`,
  {forward}`TauCeti.IsSeparabilityIdempotent.range_mulLeftRightTensor`: for a separability
  idempotent, the map is a projection onto the centralizer of $`\iota(A)`.
* {forward}`AlgHom.map_mulLeftRightTensor`: the map commutes with algebra homomorphisms.
* {forward}`TauCeti.IsSeparabilityIdempotent.map_centralizer_range`: a surjective algebra
  homomorphism maps the centralizer of $`\iota(A)` onto the centralizer of the image.
* {forward}`TauCeti.IsSeparabilityIdempotent.smul_top_inf_centralizer`:
  $`I \cdot B \sqcap C = I \cdot C`.
* {forward}`TauCeti.IsSeparabilityIdempotent.map_eq_zero_iff_mem_smul_centralizer`: if $`r` has
  kernel $`I \cdot B`, then $`r` kills exactly $`I \cdot C` on $`C`.
* {forward}`TauCeti.IsSeparabilityIdempotent.map_centralizer_range_mapMatrix`,
  {forward}`TauCeti.IsSeparabilityIdempotent.map_mk_eq_zero_iff_mem_smul_centralizer`: in $`M_n(R)`,
  reduction modulo $`I` maps the centralizer onto the centralizer of the reduced action, with
  kernel $`I \cdot C`.

## References

* F. DeMeyer and E. Ingraham, _Separable Algebras over Commutative Rings_, Lecture Notes in
  Mathematics 181, Springer, 1971, Chapter II.
-/

public section

open TensorProduct

namespace AlgHom

variable {R A B B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring B'] [Algebra R A]
  [Algebra R B] [Algebra R B']

/-- For an algebra homomorphism {lean}`ι : A →ₐ[R] B`, the {lean}`R`-linear map sending
$`t = \sum_i x_i \otimes y_i` in $`A \otimes_{R} A` to the endomorphism
$`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)` of {lean}`B`. For a separability idempotent $`t`
this endomorphism is a projection onto the centralizer of $`\iota(A)`
({forward}`TauCeti.IsSeparabilityIdempotent.range_mulLeftRightTensor`). -/
noncomputable def mulLeftRightTensor (ι : A →ₐ[R] B) : A ⊗[R] A →ₗ[R] Module.End R B :=
  TensorProduct.lift ((LinearMap.mul R (Module.End R B)).compl₁₂
    ((Algebra.lmul R B).toLinearMap ∘ₗ ι.toLinearMap) ((LinearMap.mul R B).flip ∘ₗ ι.toLinearMap))

@[simp]
theorem mulLeftRightTensor_tmul (ι : A →ₐ[R] B) (x y : A) (b : B) :
    ι.mulLeftRightTensor (x ⊗ₜ y) b = ι x * b * ι y := by
  simp [mulLeftRightTensor, mul_assoc]

/-- Left multiplication by {lean}`ι a` corresponds to left multiplication by $`a \otimes 1`. -/
theorem mul_mulLeftRightTensor (ι : A →ₐ[R] B) (a : A) (t : A ⊗[R] A) (b : B) :
    ι a * ι.mulLeftRightTensor t b = ι.mulLeftRightTensor ((a ⊗ₜ 1) * t) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [mul_add, ht, ht']

/-- Right multiplication by {lean}`ι a` corresponds to right multiplication by $`1 \otimes a`. -/
theorem mulLeftRightTensor_mul (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) (a : A) :
    ι.mulLeftRightTensor t b * ι a = ι.mulLeftRightTensor (t * (1 ⊗ₜ a)) b := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- On the centralizer of $`\iota(A)`, $`t = \sum_i x_i \otimes y_i` acts by left multiplication by
$`\iota(\sum_i x_i y_i)`. -/
theorem mulLeftRightTensor_eq_mul_of_mem_centralizer (ι : A →ₐ[R] B) (t : A ⊗[R] A) {b : B}
    (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.mulLeftRightTensor t b = ι (LinearMap.mul' R A t) * b := by
  rw [Subalgebra.mem_centralizer_iff] at hb
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc, ← hb (ι y) ⟨y, rfl⟩]
  | add t t' ht ht' => simp [add_mul, ht, ht']

/-- {name}`AlgHom.mulLeftRightTensor` commutes with algebra homomorphisms {lean}`r : B →ₐ[R] B'`. -/
theorem map_mulLeftRightTensor (r : B →ₐ[R] B') (ι : A →ₐ[R] B) (t : A ⊗[R] A) (b : B) :
    r (ι.mulLeftRightTensor t b) = (r.comp ι).mulLeftRightTensor t (r b) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t t' ht ht' => simp [ht, ht']

end AlgHom

namespace TauCeti.IsSeparabilityIdempotent

variable {R A B B' : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring B'] [Algebra R A]
  [Algebra R B] [Algebra R B'] {e : A ⊗[R] A}

/-- For a separability idempotent {lean}`e`, the map $`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)`
takes values in the centralizer of $`\iota(A)`. -/
theorem mulLeftRightTensor_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (b : B) :
    ι.mulLeftRightTensor e b ∈ Subalgebra.centralizer R (Set.range ι) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  rw [ι.mul_mulLeftRightTensor, ι.mulLeftRightTensor_mul,
    he.tmul_one_mul_eq_mul_one_tmul]

/-- For a separability idempotent {lean}`e`, the map $`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)`
fixes the centralizer of $`\iota(A)`. -/
theorem mulLeftRightTensor_eq_self_of_mem_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) {b : B} (hb : b ∈ Subalgebra.centralizer R (Set.range ι)) :
    ι.mulLeftRightTensor e b = b := by
  rw [ι.mulLeftRightTensor_eq_mul_of_mem_centralizer e hb, he.mul'_eq_one, map_one, one_mul]

/-- For a separability idempotent {lean}`e`, the range of
$`b \mapsto \sum_i \iota(x_i)\, b\, \iota(y_i)` is the centralizer of $`\iota(A)`. -/
theorem range_mulLeftRightTensor (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B) :
    LinearMap.range (ι.mulLeftRightTensor e) =
      Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  ext b
  refine ⟨?_, fun hb ↦ ⟨b, he.mulLeftRightTensor_eq_self_of_mem_centralizer ι hb⟩⟩
  rintro ⟨b, rfl⟩
  exact he.mulLeftRightTensor_mem_centralizer ι b

/-- *Centralizers of separable algebras along surjections.* If {lean}`A` has a separability
idempotent, a surjective algebra homomorphism {lean}`r : B →ₐ[R] B'` maps the centralizer of
$`\iota(A)` onto the centralizer of $`r(\iota(A))`. -/
theorem map_centralizer_range (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    {r : B →ₐ[R] B'} (hr : Function.Surjective r) :
    (Subalgebra.centralizer R (Set.range ι)).map r =
      Subalgebra.centralizer R (r '' Set.range ι) := by
  refine le_antisymm (Subalgebra.map_centralizer_le_centralizer_image _ r) fun c hc ↦ ?_
  rw [← Set.range_comp, ← AlgHom.coe_comp] at hc
  obtain ⟨b, rfl⟩ := hr c
  refine Subalgebra.mem_map.2 ⟨_, he.mulLeftRightTensor_mem_centralizer ι b, ?_⟩
  rw [AlgHom.map_mulLeftRightTensor, he.mulLeftRightTensor_eq_self_of_mem_centralizer _ hc]

/-- *The centralizer meets $`I \cdot B` in $`I \cdot C`.* If {lean}`A` has a separability
idempotent, then for every ideal {lean}`I` of {lean}`R` the centralizer $`C` of $`\iota(A)`
satisfies $`I \cdot B \sqcap C = I \cdot C`. -/
theorem smul_top_inf_centralizer (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) :
    I • ⊤ ⊓ Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) =
      I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) :=
  LinearMap.IsProj.smul_top_inf_eq_smul ⟨he.mulLeftRightTensor_mem_centralizer ι,
    fun _ ↦ he.mulLeftRightTensor_eq_self_of_mem_centralizer ι⟩ I

/-- *The kernel of a homomorphism on the centralizer.* If {lean}`A` has a separability idempotent
and {lean}`r : B →ₐ[R] B'` has kernel $`I \cdot B`, an element {lean}`c` of the centralizer $`C` of
$`\iota(A)` is killed by {lean}`r` exactly when it lies in $`I \cdot C`. -/
theorem map_eq_zero_iff_mem_smul_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (I : Ideal R) {r : B →ₐ[R] B'} (hker : LinearMap.ker r.toLinearMap = I • ⊤)
    {c : B} (hc : c ∈ Subalgebra.centralizer R (Set.range ι)) :
    r c = 0 ↔ c ∈ I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) := by
  rw [← he.smul_top_inf_centralizer ι I, Submodule.mem_inf, ← hker, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply]
  exact (and_iff_left hc).symm

end TauCeti.IsSeparabilityIdempotent

namespace TauCeti.IsSeparabilityIdempotent

variable {R A B B' : Type*} [CommRing R] [Semiring A] [Ring B] [Ring B'] [Algebra R A]
  [Algebra R B] [Algebra R B'] {e : A ⊗[R] A}

private theorem centralizerMap_surjective (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    {r : B →ₐ[R] B'} (hr : Function.Surjective r) : Function.Surjective
      (r.centralizerMap (Set.Subset.refl (r '' Set.range ι))) := by
  rintro ⟨c, hc⟩
  rw [← he.map_centralizer_range ι hr] at hc
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hc
  exact ⟨⟨b, hb⟩, Subtype.ext (r.centralizerMap_apply_coe _ _)⟩

private theorem ker_centralizerMap (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) {r : B →ₐ[R] B'} (hker : LinearMap.ker r.toLinearMap = I • ⊤) :
    LinearMap.ker (r.centralizerMap (Set.Subset.refl (r '' Set.range ι))).toLinearMap = I • ⊤ := by
  ext c
  refine (LinearMap.mem_ker.trans ?_).trans (Submodule.mem_smul_top_iff I
    (Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι))) c).symm
  simp [← Subtype.coe_inj, he.map_eq_zero_iff_mem_smul_centralizer ι I hker c.property]

/-- *The centralizer base-change identity.* If {lean}`A` has a separability idempotent and
{lean}`r : B →ₐ[R] B'` is surjective with kernel $`I \cdot B`, then {lean}`r` identifies
$`C / I \cdot C`, where $`C` is the centralizer of $`\iota(A)`, with the centralizer of
$`r(\iota(A))`; the map is induced by {name}`AlgHom.centralizerMap`. For {lean}`r` the reduction
$`M_n(R) \to M_n(R / I)` the hypotheses are {name}`Matrix.map_surjective` and
{name}`Ideal.Quotient.ker_mapMatrix_mkₐ`. -/
noncomputable def centralizerQuotientEquiv (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] B) (I : Ideal R) {r : B →ₐ[R] B'} (hr : Function.Surjective r)
    (hker : LinearMap.ker r.toLinearMap = I • ⊤) :
    (Subalgebra.centralizer R (Set.range ι) ⧸
        (I • ⊤ : Submodule R (Subalgebra.centralizer R (Set.range ι)))) ≃ₗ[R]
      Subalgebra.centralizer R (r '' Set.range ι) :=
  (Submodule.quotEquivOfEq _ _ (he.ker_centralizerMap ι I hker).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (he.centralizerMap_surjective ι hr))

@[simp]
theorem coe_centralizerQuotientEquiv_mk (he : IsSeparabilityIdempotent R A e) (ι : A →ₐ[R] B)
    (I : Ideal R) {r : B →ₐ[R] B'} (hr : Function.Surjective r)
    (hker : LinearMap.ker r.toLinearMap = I • ⊤) (c : Subalgebra.centralizer R (Set.range ι)) :
    (he.centralizerQuotientEquiv ι I hr hker (Submodule.Quotient.mk c) : B') = r c := by
  simp [centralizerQuotientEquiv, LinearMap.quotKerEquivOfSurjective_apply_mk
    (r.centralizerMap (Set.Subset.refl (r '' Set.range ι))).toLinearMap
    (he.centralizerMap_surjective ι hr)]

end TauCeti.IsSeparabilityIdempotent

namespace TauCeti.IsSeparabilityIdempotent

variable {R A n : Type*} [CommRing R] [Semiring A] [Algebra R A] [Fintype n] [DecidableEq n]
  {e : A ⊗[R] A}

private theorem image_mapMatrix_range (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    (Ideal.Quotient.mkₐ R I).mapMatrix '' Set.range ι =
      Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I) := by
  ext
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  rfl

/-- *Reduction of the centralizer modulo an ideal.* If {lean}`A` has a separability idempotent and
acts on $`R^n` through $`\iota \colon A \to M_n(R)`, reduction modulo an ideal {lean}`I` maps the
centralizer of $`\iota(A)` onto the centralizer of the image of {lean}`A` in $`M_n(R / I)`. -/
theorem map_centralizer_range_mapMatrix (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) :
    (Subalgebra.centralizer R (Set.range ι)).map (Ideal.Quotient.mkₐ R I).mapMatrix =
      Subalgebra.centralizer R (Set.range fun a ↦ (ι a).map (Ideal.Quotient.mk I)) := by
  rw [he.map_centralizer_range ι (Matrix.map_surjective Ideal.Quotient.mk_surjective),
    image_mapMatrix_range]

/-- *The kernel of the reduction of the centralizer.* If {lean}`A` has a separability idempotent and
acts on $`R^n` through $`\iota \colon A \to M_n(R)`, an element {lean}`c` of the centralizer $`C` of
$`\iota(A)` reduces to zero modulo an ideal {lean}`I` exactly when it lies in $`I \cdot C`. -/
theorem map_mk_eq_zero_iff_mem_smul_centralizer (he : IsSeparabilityIdempotent R A e)
    (ι : A →ₐ[R] Matrix n n R) (I : Ideal R) {c : Matrix n n R}
    (hc : c ∈ Subalgebra.centralizer R (Set.range ι)) :
    c.map (Ideal.Quotient.mk I) = 0 ↔
      c ∈ I • Subalgebra.toSubmodule (Subalgebra.centralizer R (Set.range ι)) :=
  he.map_eq_zero_iff_mem_smul_centralizer ι I (Ideal.Quotient.ker_mapMatrix_mkₐ I) hc

end TauCeti.IsSeparabilityIdempotent
