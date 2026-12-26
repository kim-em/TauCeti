/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.Algebra.Ring.Involution
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.NormTrace.BaseChange

-- Proof-only: the companion matrix computes multiplication by a quadratic generator.
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Trace and norm in quadratic algebras and separable quadratic extensions

For a degree-two algebra $`L` over a field $`K`, any non-scalar element $`x` gives the basis
$`(1, x)`. If $`x^2 = t x - d`, multiplication by $`x` has companion matrix
{name}`TauCeti.companionFinTwo` applied to $`t` and $`d`, whose determinant is $`d`. Thus the norm
of $`x` is $`d` ({forward}`TauCeti.Algebra.norm_eq_of_mul_self_eq`), requiring only a ring structure
on $`L`. For a commutative algebra its trace is $`t`, by
{forward}`Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero` with coefficient
$`-t`. This covers split and non-reduced quadratic algebras such as $`K \times K` and $`K[X]/(X^2)`.
The formulas also identify the trace and norm of the eigenvalues used in the elliptic conjugacy
normal forms of $`\operatorname{GL}_2(K)`.

For a quadratic extension $`L/K` with a nontrivial automorphism $`\sigma` (which then makes $`L/K`
Galois) the trace and norm are the two elementary symmetric functions of the pair
$`\{x, \sigma x\}`: $`\operatorname{tr} x = x + \sigma x` and $`N x = x \cdot \sigma x`
({forward (full := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add)}`algebraMap_trace_eq_add`,
{forward (full := Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul)}`algebraMap_norm_eq_mul`), so
the norm-one units $`\{c \in L^\times \mid \sigma(c) \cdot c = 1\}` are the kernel of the norm
$`L^x \to K^x` ({forward}`TauCeti.normOneSubgroup_eq_ker`). For a separable quadratic extension,
which has such a $`\sigma`, these give the discriminant characterisation of the generators:

* {forward (full := Algebra.IsQuadraticExtension.discrim_eq_zero_iff_mem_range_algebraMap)}`discrim_eq_zero_iff_mem_range_algebraMap`:
  the discriminant $`t^2 - 4n` of $`X^2 - tX + n`, the characteristic polynomial of multiplication
  by $`\theta`, vanishes exactly when $`\theta \in K`. (That polynomial is the _minimal_ polynomial
  of $`\theta` precisely when $`\theta \notin K`, which is what the statement says.) Forwards the
  discriminant equals $`(\theta - \sigma\theta)^2`, so it vanishes only where $`\sigma` fixes
  $`\theta`; {forward (full := Algebra.IsQuadraticExtension.discrim_ne_zero)}`discrim_ne_zero` is
  the contrapositive, kept separately because it is the direction consumers use;
* {forward (full := Algebra.IsQuadraticExtension.exists_discrim_ne_zero)}`exists_discrim_ne_zero`
  turns that into a choice principle: some $`\theta` has nonzero discriminant, hence generates. This
  is what a construction over $`L/K` picks its generator by.

Five results hold for a commutative quadratic algebra over any nontrivial commutative base ring
$`K`, including bases with zero divisors. {name}`Algebra.IsQuadraticExtension` for $`K` and $`L`
supplies freeness and rank two; module-finiteness follows from the positive rank. No Euclidean
division, domain, or separability hypothesis is needed. This covers quadratic orders over
$`\mathbb{Z}`, the split algebra $`K \times K`, and the non-reduced $`K[X]/(X^2)`:

* {forward (full := Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul)}`trace_algebraMap_add_algebraMap_mul`
  and
  {forward (full := Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul)}`norm_algebraMap_add_algebraMap_mul`
  evaluate the trace and norm of $`b + a\theta` — the first by $`K`-linearity of the trace, the
  second from the $`2 \times 2` identity
  $`\det (b \cdot 1 + a \cdot M) = b^2 + ab \cdot tr M + a^2 \cdot \det M`. This is how a statement
  about one generator transfers to another;
* {forward (full := Algebra.IsQuadraticExtension.discrim_eq_zero_of_mem_range_algebraMap)}`discrim_eq_zero_of_mem_range_algebraMap`,
  the easy half of the characterisation: a scalar $`\theta = c` has $`t = 2c` and $`n = c^2`, so
  $`t^2 - 4n = 0`;
* {forward (full := Algebra.IsQuadraticExtension.sq_two_mul_sub_trace)}`sq_two_mul_sub_trace` and
  {forward (full := Algebra.IsQuadraticExtension.norm_two_mul_sub_trace)}`norm_two_mul_sub_trace`:
  the element $`2\theta - t`, the derivative at $`\theta` of $`X^2 - tX + n`, squares to the
  discriminant $`t^2 - 4n` and has norm $`-(t^2 - 4n)`.

{forward}`Module.Basis.norm_eq_of_apply_zero_eq_one` reads the norm formula in the coordinates of a
basis $`(1, \theta)`: the norm of $`x + y \theta` is the binary form
$`x^2 + x y \operatorname{Tr}(\theta) + y^2 N(\theta)`.

Separability is genuinely needed for the other half, and hence for
{forward (full := Algebra.IsQuadraticExtension.discrim_ne_zero)}`discrim_ne_zero` and
{forward (full := Algebra.IsQuadraticExtension.exists_discrim_ne_zero)}`exists_discrim_ne_zero`:
over a purely inseparable quadratic extension the trace form vanishes, so $`t = 0` and
$`t^2 - 4n = 0` for _every_ $`\theta`. In characteristic two
{forward (full := Algebra.IsQuadraticExtension.discrim_ne_zero)}`discrim_ne_zero` says $`t \ne 0`,
reflecting that a separable quadratic extension is then Artin–Schreier rather than Kummer.

These formulas support quadratic twists and computations of norms in quadratic number fields.
The nonzero-discriminant criterion selects a generator for a separable quadratic extension
and ensures that twisting by that generator preserves ellipticity.

Over a base field, an element $`\theta \notin K` with $`\theta^2 + t \theta + c = 0` has
characteristic polynomial $`X^2 + t X + c`, in every commutative quadratic algebra, so
$`\operatorname{Tr} \theta = -t` and $`N \theta = c`
({forward (full := Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero)}`trace_eq_neg_of_sq_add_mul_add_eq_zero`,
{forward (full := Algebra.IsQuadraticExtension.norm_eq_of_sq_add_mul_add_eq_zero)}`norm_eq_of_sq_add_mul_add_eq_zero`).
In particular a square root $`x` of $`d \in K` with $`x \notin K` has characteristic polynomial
$`X^2 - d`:

* {forward (full := Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq)}`trace_eq_zero_of_sq_eq`
  and {forward (full := Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq)}`norm_eq_neg_of_sq_eq`:
  $`\operatorname{Tr} x = 0` and $`N x = -d`;
* {forward (full := Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul_of_sq_eq)}`trace_algebraMap_add_algebraMap_mul_of_sq_eq`
  and
  {forward (full := Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq)}`norm_algebraMap_add_algebraMap_mul_of_sq_eq`:
  in square-root coordinates $`\operatorname{Tr}(b + a(x)) = 2b` and $`N(b + a x) = b^2 - a^2 d`.

In a quadratic field extension {forward (full := Algebra.IsQuadraticExtension.trace_inv)}`trace_inv`
gives $`\operatorname{Tr} (a^{-1}) = \operatorname{Tr} a / N a`, with no separability hypothesis.
These are the inputs to the diagonalization of the twisted trace forms
$`y \mapsto \operatorname{Tr}(a y^2)` of a quadratic extension.

{forward}`TauCeti.mem_normGroup_iff_exists_sq_sub_mul_sq` identifies the field norm group in
square-root coordinates with the values $`u^2 - d v^2`. This connects norm equations to
field-theoretic norm and ramification criteria.

{forward}`TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq` gives the same
norm equation after scalar extension to any nontrivial commutative algebra over the base field.
It applies even when the scalar extension is split or nonreduced, as is needed when reading
local norm conditions at all places of a quadratic number field.

Adapted from the FLT project
([ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT),
[FLT/Mathlib/RingTheory/Norm/Quadratic.lean](https://github.com/ImperialCollegeLondon/FLT/blob/bc2fe8ff7396/FLT/Mathlib/RingTheory/Norm/Quadratic.lean)
at revision bc2fe8ff7396, FLT PR #1088, Apache 2.0). That file's own header reads
"Authors: Kevin Buzzard, Claude"; following this repository's convention for adapted material, the
upstream authorship is credited here rather than in the copyright header. The root and square-root
lemmas and {forward (full := Algebra.IsQuadraticExtension.trace_inv)}`trace_inv` are not part of the
adapted material. The companion-matrix calculations follow C. Bonnafé, _Representations of
$`\operatorname{SL}_2(\mathbb{F}_q)`_ (2011), Chapter 1.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F]

/-! ## The basis $`(1, x)` -/

section Basis

variable {E : Type*} [Ring E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- In the basis $`(1, x)`, multiplication by {lean}`x` *is* the companion matrix of the monic
quadratic that {lean}`x` satisfies. -/
private theorem leftMulMatrix_quadraticExtensionBasis {x : E}
    (hx : x ∉ Set.range (algebraMap F E)) {t d : F}
    (hx2 : x * x = algebraMap F E t * x - algebraMap F E d) :
    Algebra.leftMulMatrix
      (quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)) x =
      companionFinTwo t d := by
  let b := quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  -- Use the shared basis under a short name for the two column calculations.
  change Algebra.leftMulMatrix b x = companionFinTwo t d
  have e0 : x * b 0 = b 1 := by
    simp [b]
  have e1 : x * b 1 = (-d) • b 0 + t • b 1 := by
    simp only [b, quadraticExtensionBasis_zero, quadraticExtensionBasis_one, Algebra.smul_def,
      mul_one, map_neg]
    rw [hx2, sub_eq_neg_add]
  rw [companionFinTwo_def]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;> simp [e0, e1]

end Basis

/-! ### The norm of a quadratic generator -/

namespace Algebra

variable {E : Type*}

/-- The norm of a non-scalar element {lean}`x` in a degree-two algebra over a field is {lean}`d`
whenever $`x^2 = t x - d`. The algebra need only be a ring. -/
theorem norm_eq_of_mul_self_eq [Ring E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {x : E} (hx : x ∉ Set.range (algebraMap F E)) {t d : F}
    (hx2 : x * x = algebraMap F E t * x - algebraMap F E d) :
    Algebra.norm F x = d := by
  rw [Algebra.norm_eq_matrix_det
      (quadraticExtensionBasis F E hx (Algebra.IsQuadraticExtension.finrank_eq_two F E)),
    leftMulMatrix_quadraticExtensionBasis hx hx2,
    det_companionFinTwo]

end Algebra

end TauCeti

section CommRing

variable (K L : Type*) [CommRing K] [Nontrivial K] [CommRing L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- The trace of $`b + a\theta` in a commutative quadratic algebra over a nontrivial commutative
ring is $`a\cdot tr(\theta) + 2b`. Neither separability nor invertibility in {lean}`L` is needed. -/
@[simp]
theorem trace_algebraMap_add_algebraMap_mul (a b : K) (θ : L) :
    Algebra.trace K L (algebraMap K L b + algebraMap K L a * θ)
      = a * Algebra.trace K L θ + 2 * b := by
  rw [map_add, Algebra.trace_algebraMap, ← Algebra.smul_def, map_smul,
    Algebra.IsQuadraticExtension.finrank_eq_two]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The norm of $`b + a\theta` in a commutative quadratic algebra over a nontrivial commutative ring
is $`b^2 + ab\cdot tr(\theta) + a^2\cdot N(\theta)`. Neither separability nor invertibility in
{lean}`L` is needed. -/
@[simp]
theorem norm_algebraMap_add_algebraMap_mul (a b : K) (θ : L) :
    Algebra.norm K (algebraMap K L b + algebraMap K L a * θ)
      = b ^ 2 + a * b * Algebra.trace K L θ + a ^ 2 * Algebra.norm K θ := by
  classical
  let bs : Module.Basis (Fin 2) K L :=
    Module.finBasisOfFinrankEq K L (finrank_eq_two K L)
  have key : Algebra.leftMulMatrix bs (algebraMap K L b + algebraMap K L a * θ)
      = a • Algebra.leftMulMatrix bs θ - (-b) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [neg_smul, sub_neg_eq_add, add_comm, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
    simp [Algebra.smul_def]
  rw [Algebra.norm_eq_matrix_det bs, Algebra.trace_eq_matrix_trace bs,
    Algebra.norm_eq_matrix_det bs, key, TauCeti.Matrix.det_smul_sub_smul_one_fin_two]
  ring

/-- The discriminant vanishes on the image of the base ring in a commutative quadratic algebra:
a scalar $`c` has trace $`2c` and norm $`c^2`. This includes split and non-reduced algebras.
For a separable quadratic field extension, the converse is
{forward}`discrim_eq_zero_iff_mem_range_algebraMap`. -/
theorem discrim_eq_zero_of_mem_range_algebraMap {θ : L} (hθ : θ ∈ Set.range (algebraMap K L)) :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ = 0 := by
  obtain ⟨c, rfl⟩ := hθ
  rw [Algebra.trace_algebraMap, Algebra.norm_algebraMap, finrank_eq_two K L]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- In a commutative quadratic algebra, $`2\theta - tr(\theta)`, the derivative at {lean}`θ` of its
characteristic polynomial, squares to the discriminant $`tr(\theta)^2 - 4 N(\theta)`. -/
theorem sq_two_mul_sub_trace (θ : L) :
    (2 * θ - algebraMap K L (Algebra.trace K L θ)) ^ 2 =
      algebraMap K L (Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ) := by
  have h := sq_eq_trace_smul_sub_norm K θ
  rw [Algebra.smul_def] at h
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination 4 * h

/-- In a commutative quadratic algebra, $`2\theta - tr(\theta)` has norm
$`-(tr(\theta)^2 - 4 N(\theta))`, minus the discriminant. -/
theorem norm_two_mul_sub_trace (θ : L) :
    Algebra.norm K (2 * θ - algebraMap K L (Algebra.trace K L θ)) =
      -(Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ) := by
  rw [show 2 * θ - algebraMap K L (Algebra.trace K L θ) =
      algebraMap K L (-Algebra.trace K L θ) + algebraMap K L 2 * θ by
    rw [map_neg, map_ofNat]; ring, norm_algebraMap_add_algebraMap_mul]
  ring

end Algebra.IsQuadraticExtension

end CommRing

namespace Module.Basis

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- *The norm form of a basis $`(1, \theta)`.* For a basis {lean}`B` of a commutative algebra
{lean}`L` over a commutative ring {lean}`K` with {lean}`B 0 = 1` and $`\theta = B 1`, the norm of
$`w = x + y \theta` is $`x^2 + x y \operatorname{Tr}(\theta) + y^2 N(\theta)`. -/
theorem norm_eq_of_apply_zero_eq_one (B : Module.Basis (Fin 2) K L) (hB : B 0 = 1) (w : L) :
    Algebra.norm K w = B.repr w 0 ^ 2 + B.repr w 0 * B.repr w 1 * Algebra.trace K L (B 1) +
      B.repr w 1 ^ 2 * Algebra.norm K (B 1) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  have : Algebra.IsQuadraticExtension K L :=
    { toFree := .of_basis B
      finrank_eq_two' := by rw [Module.finrank_eq_card_basis B, Fintype.card_fin] }
  conv_lhs => rw [← B.sum_repr w]
  rw [Fin.sum_univ_two, hB, Algebra.smul_def, Algebra.smul_def, mul_one,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul]
  ring

end Module.Basis

section SquareRoot

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- In a commutative quadratic algebra over a field, a root $`\theta \notin K` of $`X^2 + t X + c`
has trace $`-t`. -/
theorem trace_eq_neg_of_sq_add_mul_add_eq_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {t c : K} (h : θ ^ 2 + algebraMap K L t * θ + algebraMap K L c = 0) :
    Algebra.trace K L θ = -t := by
  -- By Cayley–Hamilton `θ² = Tr θ · θ - N θ`; comparing with `h` and using that `1, θ` are
  -- linearly independent forces `Tr θ = -t`.
  by_contra hne
  have hsq := sq_eq_trace_smul_sub_norm K θ
  rw [Algebra.smul_def] at hsq
  have key : algebraMap K L (Algebra.trace K L θ + t) * θ =
      algebraMap K L (Algebra.norm K θ - c) := by
    rw [map_add, map_sub]
    linear_combination h - hsq
  have hne' : Algebra.trace K L θ + t ≠ 0 := fun h0 ↦ hne (by linear_combination h0)
  refine hθ ⟨(Algebra.trace K L θ + t)⁻¹ * (Algebra.norm K θ - c), ?_⟩
  rw [map_mul, ← key, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul]

/-- In a commutative quadratic algebra over a field, a root $`\theta \notin K` of $`X^2 + t X + c`
has norm {lean}`c`: its characteristic polynomial
$`X^2 - \operatorname{Tr} \theta \cdot X + N \theta` is $`X^2 + t X + c`. -/
theorem norm_eq_of_sq_add_mul_add_eq_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L))
    {t c : K} (h : θ ^ 2 + algebraMap K L t * θ + algebraMap K L c = 0) :
    Algebra.norm K θ = c := by
  have := Module.nontrivial_of_finrank_eq_succ (finrank_eq_two K L)
  have hsq := sq_eq_trace_smul_sub_norm K θ
  rw [Algebra.smul_def, trace_eq_neg_of_sq_add_mul_add_eq_zero hθ h, map_neg] at hsq
  have key : algebraMap K L (Algebra.norm K θ - c) = 0 := by
    rw [map_sub]
    linear_combination hsq - h
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K L).injective).mp key)

/-- A square root {lean}`x` of an element of the base field, lying outside the base field, has trace
zero. This holds in every commutative quadratic algebra over a field, including split and nonreduced
ones; for field extensions of any finite degree it is
{name (scope := "TauCeti.FieldTheory.Trace")}`TauCeti.Algebra.trace_eq_zero_of_sq_algebraMap_of_not_mem_range`.
-/
theorem trace_eq_zero_of_sq_eq {x : L} {d : K} (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L d) : Algebra.trace K L x = 0 := by
  simpa using trace_eq_neg_of_sq_add_mul_add_eq_zero (t := 0) (c := -d) hx (by simp [hx2])

/-- A square root {lean}`x` of {lean}`d`, lying outside the base field, has norm $`-d`: its
characteristic polynomial $`X^2 - \operatorname{Tr} x \cdot X + N x` is $`X^2 - d`. -/
theorem norm_eq_neg_of_sq_eq {x : L} {d : K} (hx : x ∉ Set.range (algebraMap K L))
    (hx2 : x ^ 2 = algebraMap K L d) : Algebra.norm K x = -d :=
  norm_eq_of_sq_add_mul_add_eq_zero (t := 0) hx (by simp [hx2])

/-- The trace in square-root coordinates: if $`x^2 = d` with $`x \notin K`, then
$`\operatorname{Tr}(b + a x) = 2 b`. -/
theorem trace_algebraMap_add_algebraMap_mul_of_sq_eq {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L d) (a b : K) :
    Algebra.trace K L (algebraMap K L b + algebraMap K L a * x) = 2 * b := by
  rw [trace_algebraMap_add_algebraMap_mul, trace_eq_zero_of_sq_eq hx hx2, mul_zero, zero_add]

/-- The norm in square-root coordinates: if $`x^2 = d` with $`x \notin K`, then
$`N(b + a x) = b^2 - a^2 d`. -/
theorem norm_algebraMap_add_algebraMap_mul_of_sq_eq {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L d) (a b : K) :
    Algebra.norm K (algebraMap K L b + algebraMap K L a * x) = b ^ 2 - a ^ 2 * d := by
  rw [norm_algebraMap_add_algebraMap_mul, trace_eq_zero_of_sq_eq hx hx2,
    norm_eq_neg_of_sq_eq hx hx2]
  ring

end Algebra.IsQuadraticExtension

end SquareRoot

section QuadraticField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- In a quadratic field extension, $`\operatorname{Tr} (a^{-1}) = \operatorname{Tr} a / N a`. Both
sides vanish at $`a = 0`, so no hypothesis is needed. This computes the values of twisted trace
forms $`y \mapsto \operatorname{Tr}(a y^2)` at elements such as $`a^{-1}` or $`x / a`, as in Kahn's
diagonalization of $`\operatorname{Tr}_*\langle a \rangle`. -/
theorem trace_inv (a : L) :
    Algebra.trace K L a⁻¹ = Algebra.trace K L a / Algebra.norm K a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ (finrank_eq_two K L)
  have hN : Algebra.norm K a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h : algebraMap K L (Algebra.norm K a) * a⁻¹ = algebraMap K L (Algebra.trace K L a) - a := by
    have h2 := sq_eq_trace_smul_sub_norm K a
    rw [Algebra.smul_def] at h2
    field_simp
    linear_combination h2
  have h3 := congrArg (Algebra.trace K L) h
  rw [← Algebra.smul_def, map_smul, map_sub, Algebra.trace_algebraMap, finrank_eq_two K L,
    smul_eq_mul, two_nsmul] at h3
  rw [eq_div_iff hN]
  linear_combination h3

end Algebra.IsQuadraticExtension

end QuadraticField

namespace TauCeti

variable {K : Type*} (L : Type*) [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

/-- In a quadratic field extension generated by $`x^2 = a`, membership in the field norm
group is exactly solvability of the binary norm equation $`b = u^2 - a v^2`. -/
theorem mem_normGroup_iff_exists_sq_sub_mul_sq {x : L} {a : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hx2 : x ^ 2 = algebraMap K L a) (b : Kˣ) :
    b ∈ normGroup K L ↔ ∃ u v : K, (b : K) = u ^ 2 - a * v ^ 2 := by
  rw [mem_normGroup_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, u, huv⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hx (y : L)
    refine ⟨u, v, ?_⟩
    rw [huv, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2] at hy
    linear_combination -hy
  · rintro ⟨u, v, hb⟩
    let y := algebraMap K L u + algebraMap K L v * x
    have hy : Algebra.norm K y = b := by
      rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hx hx2]
      linear_combination -hb
    have hy0 : y ≠ 0 := fun h => b.ne_zero (by simpa [h] using hy.symm)
    exact ⟨Units.mk0 y hy0, hy⟩

end TauCeti

namespace TauCeti.Algebra

open scoped TensorProduct

variable {K L : Type*} [Field K] [CommRing L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]

/-- After scalar extension, norms from a quadratic algebra generated by $`\theta^2 = d` are
exactly the unit values of $`x^2 - d y^2`. The scalar extension can be split or nonreduced;
it is not required to be a field. -/
theorem mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq
    (F : Type*) [CommRing F] [Algebra K F] {θ : L} {d : K}
    (hθ : θ ∉ Set.range (algebraMap K L)) (hθ2 : θ ^ 2 = algebraMap K L d) (a : Fˣ) :
    a ∈ (Algebra.normUnits F (S := F ⊗[K] L)).range ↔
      ∃ x y : F, (a : F) = x ^ 2 - algebraMap K F d * y ^ 2 := by
  let b := quadraticExtensionBasis K L hθ (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  let B := b.baseChange F
  have hB : B 0 = 1 := by simp [B, b, Algebra.TensorProduct.one_def]
  have htr : Algebra.trace F (F ⊗[K] L) (B 1) = 0 := by
    simp [B, b, Algebra.trace_baseChange_tmul,
      Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hθ hθ2]
  have hN : Algebra.norm F (B 1) = -algebraMap K F d := by
    simp [B, b, Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hθ hθ2]
  have hnorm (z : F ⊗[K] L) :
      Algebra.norm F z = B.repr z 0 ^ 2 - algebraMap K F d * B.repr z 1 ^ 2 := by
    rw [B.norm_eq_of_apply_zero_eq_one hB, htr, hN]
    ring
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨B.repr (z : F ⊗[K] L) 0, B.repr (z : F ⊗[K] L) 1,
      (Algebra.coe_normUnits F z).trans (hnorm _)⟩
  · rintro ⟨x, y, ha⟩
    let z := B.equivFun.symm ![x, y]
    have hz : Algebra.norm F z = a := by simp [hnorm, z, ha]
    have hzunit : IsUnit z := by
      rw [← Algebra.lmul_isUnit_iff (R := F), LinearMap.isUnit_iff_isUnit_det,
        ← Algebra.norm_apply]
      exact hz.symm ▸ a.isUnit
    refine ⟨hzunit.unit, Units.ext ?_⟩
    simpa only [Algebra.coe_normUnits, IsUnit.unit_spec] using hz

end TauCeti.Algebra

section Field

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- In a quadratic extension, the trace of {lean}`x` is $`x + \sigma x`, where {lean}`σ` is a
nontrivial automorphism. Its existence makes the extension Galois, so no separability is assumed. -/
theorem algebraMap_trace_eq_add {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (x : L) :
    algebraMap K L (Algebra.trace K L x) = x + σ x := by
  classical
  have := isGalois_of_algEquiv_ne_one K L hσ
  rw [trace_eq_sum_automorphisms, univ_eq_pair K L hσ, Finset.sum_pair (Ne.symm hσ)]
  simp

/-- In a quadratic extension, the norm of {lean}`x` is $`x \cdot \sigma x`, where {lean}`σ` is a
nontrivial automorphism. Its existence makes the extension Galois, so no separability is assumed. -/
theorem algebraMap_norm_eq_mul {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (x : L) :
    algebraMap K L (Algebra.norm K x) = x * σ x := by
  classical
  have := isGalois_of_algEquiv_ne_one K L hσ
  rw [Algebra.norm_eq_prod_automorphisms, univ_eq_pair K L hσ, Finset.prod_pair (Ne.symm hσ)]
  simp

end Algebra.IsQuadraticExtension

variable {K L} in
/-- For a quadratic extension $`L/K` with nontrivial automorphism {lean}`σ`, the norm-one units are
the kernel of the norm $`L^x \to K^x`. -/
theorem TauCeti.normOneSubgroup_eq_ker {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    TauCeti.normOneSubgroup (σ : L →+* L) = (TauCeti.Algebra.normUnits K : Lˣ →* Kˣ).ker := by
  ext c
  simp only [TauCeti.mem_normOneSubgroup, MonoidHom.mem_ker, Units.ext_iff,
    TauCeti.Algebra.coe_normUnits]
  rw [← (algebraMap K L).injective.eq_iff]
  simp [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hσ, mul_comm]

namespace Algebra.IsQuadraticExtension

variable [Algebra.IsSeparable K L]

/-- *Nonzero discriminant characterises the generators* of a separable quadratic extension: for
$`t`, $`n` the trace and norm of {lean}`θ`, so that $`\theta^2 = t\theta - n`, the discriminant
$`t^2 - 4n` of the characteristic polynomial $`X^2 - tX + n` of multiplication by {lean}`θ` vanishes
exactly when {lean}`θ` lies in {lean}`K`. (Equivalently, that polynomial is the minimal polynomial
of {lean}`θ` exactly when {lean}`θ` does not lie in {lean}`K`.) Forwards, over the nontrivial
automorphism $`\sigma` the discriminant equals $`(\theta - \sigma\theta)^2`, so it vanishes only if
$`\sigma` fixes {lean}`θ`; backwards is {name}`discrim_eq_zero_of_mem_range_algebraMap`, which needs
neither separability nor a field. This is the form a construction wants: it chooses {lean}`θ` by
nonzero discriminant and needs to know that {lean}`θ` generates. -/
@[simp]
theorem discrim_eq_zero_iff_mem_range_algebraMap {θ : L} :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ = 0 ↔ θ ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h0 => ?_, discrim_eq_zero_of_mem_range_algebraMap K L⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_ne_one K L
  have h1 : (θ - σ θ) ^ 2 = 0 := by
    have h2 := congrArg (algebraMap K L) h0
    simp only [map_sub, map_pow, map_mul, map_zero, map_ofNat,
      algebraMap_trace_eq_add K L hσ, algebraMap_norm_eq_mul K L hσ] at h2
    linear_combination h2
  exact (mem_range_algebraMap_iff_apply_eq_self K L hσ).mpr
    (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)).symm

/-- A generator of a separable quadratic extension — an element outside {lean}`K` — has nonzero
discriminant. The contrapositive half of {name}`discrim_eq_zero_iff_mem_range_algebraMap`, kept as a
named lemma because that is the direction every consumer uses. -/
theorem discrim_ne_zero {θ : L} (hθ : θ ∉ Set.range (algebraMap K L)) :
    Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ ≠ 0 :=
  fun h0 => hθ ((discrim_eq_zero_iff_mem_range_algebraMap K L).mp h0)


/-- A separable quadratic extension has an element of nonzero discriminant $`t^2 - 4n`. Such an
element is automatically a generator, by {name}`discrim_eq_zero_of_mem_range_algebraMap`. Stating it
as an existence result is what lets a construction over $`L/K` choose one. -/
theorem exists_discrim_ne_zero :
    ∃ θ : L, Algebra.trace K L θ ^ 2 - 4 * Algebra.norm K θ ≠ 0 :=
  ⟨_, discrim_ne_zero K L (exists_notMem_range_algebraMap K L).choose_spec⟩

end Algebra.IsQuadraticExtension

end Field

end
