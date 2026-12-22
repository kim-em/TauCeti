/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.InvariantForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Root planes and the coadjoint orbit through a torus element

Let $`L` be a Lie algebra with an invariant bilinear form $`B`, so that $`p \mapsto B p` identifies
the adjoint orbit of $`p \in L` with the coadjoint orbit of $`\nu = B p \in L^*`. For a compact Lie
algebra, a maximal abelian subalgebra $`t` splits the rest of $`L` into *root planes*: real planes
$`E_{\alpha}`, one for each pair of roots $`\pm\alpha`, carrying a rotation $`J_{\alpha}` with
$`J_{\alpha}^2 = -1`, skew for $`B`, such that every $`H \in t` acts on $`E_{\alpha}` by
$`ad H = \alpha(H) J_{\alpha}` ({forward_lean}`TauCeti.IsRootPlane B t α E J`). This file
computes, on one such plane and for $`p \in t`, the quantities that determine the symplectic form
and the height functions of the orbit through $`p`.

Write $`q_p A = [A, p]` for the derivative at the identity of the orbit map
$`g \mapsto \operatorname{Ad}_g p`. Through $`B` it is the algebraic orbit derivative
$`[A, \nu] = B [A, p]` of the coadjoint orbit
({name}`LinearMap.BilinForm.lieInvariant.lie_apply_eq`). On a root plane:

* $`q_p = -\alpha(p) J` ({forward}`TauCeti.IsRootPlane.lie_left`);
* the Kirillov–Kostant–Souriau form is $`\omega_{\nu}([A], [C]) = \alpha(p) B(J A, C)`
  ({forward}`TauCeti.IsRootPlane.kksForm_mk`), and in the tangent vectors $`x = q_p A`, $`y = q_p C`
  it reads $`\alpha(p) \omega_{\nu} = B(J x, y)`, that is
  $`\omega_{\nu}(x, y) = B(J x, y) / \alpha(p)` ({forward}`TauCeti.IsRootPlane.mul_kksForm_mk`);
* for $`X \in t`, the form $`B(q_p A, q_X C) = \alpha(p) \alpha(X) B(A, C)`
  ({forward}`TauCeti.IsRootPlane.apply_lie_lie`). With $`X = p` this is the quotient-coordinate
  congruence $`B(q_p A, q_p C) = \alpha(p)^2 B(A, C)`, so in tangent vectors $`x = q_p A`,
  $`y = q_p C`, $`\alpha(p) B(q_p A, q_X C) = \alpha(X) B(x, y)`
  ({forward}`TauCeti.IsRootPlane.mul_apply_lie_lie`).

These are formulas for $`B(q_p A, q_X C)`. They read as the Hessian of the height
$`f_X = B(\cdot, X)` along the orbit at $`p` when $`B` is invariant and $`[X, p] = 0` (for instance
when $`t` is abelian): then $`p` is a critical point of $`f_X` on its orbit, and $`-B(q_p A, q_X A)`
is the second derivative of $`t \mapsto B(\operatorname{Ad}_{\exp tA} p, X)` at $`t = 0`, computed
in {module -checked}`TauCeti.Geometry.Lie.Adjoint.Exponential.Height`. Polarization gives the
Hessian bilinear form $`\operatorname{Hess}_p f_X(q_p A, q_p C) = -\alpha(X) \alpha(p) B(A, C)`,
that is $`\operatorname{Hess}_p f_X(x, y) = -\alpha(X) B(x, y) / \alpha(p)` in tangent vectors. This
needs no symmetry of $`B`: for an invariant $`B` with $`[X, p] = 0` the form
$`(A, C) \mapsto B(q_p A, q_X C)` is already symmetric
({name}`LinearMap.BilinForm.lieInvariant.apply_lie_lie_comm`).

For an invariant form, root planes whose roots satisfy $`\alpha(H)^2 \ne \alpha'(H)^2` for some
$`H \in t` are orthogonal ({forward}`TauCeti.IsRootPlane.le_orthogonal`), and two root planes that
are orthogonal for $`B` contribute no cross terms to either form
({forward}`TauCeti.IsRootPlane.apply_lie_eq_zero_of_le_orthogonal`,
{forward}`TauCeti.IsRootPlane.apply_lie_lie_eq_zero_of_le_orthogonal`). For a nondegenerate form a
root plane is a tangent direction of the orbit through $`p` exactly when $`\alpha(p) \ne 0`: its
nonzero vectors stabilize $`\nu` exactly when $`\alpha(p) = 0`
({forward}`TauCeti.IsRootPlane.mem_lieAnnihilator_iff`), so a plane with $`\alpha(p) \ne 0` injects
into the algebraic tangent model $`L / L_{\nu}`, while a plane with $`\alpha(p) = 0` lies in the
stabilizer ({forward}`TauCeti.IsRootPlane.le_lieAnnihilator`, which needs only invariance).

For a positive definite invariant form and a subspace $`t` containing every element commuting with
it, *a real root has multiplicity one*: if $`x \ne 0, y` is a pair rotated by a nonzero $`\alpha` as
above, every pair $`u, w` rotated by the same $`\alpha` and $`B`-orthogonal to $`x` and $`y` has
$`u = 0` ({forward}`LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`). Hence two
orthogonal root planes with the same nonzero root cannot both be nonzero
({forward}`TauCeti.IsRootPlane.eq_bot_of_le_orthogonal`); the consequences for root-plane
decompositions are drawn in
{module -checked}`TauCeti.Algebra.Lie.InvariantForm.RootPlane.Multiplicity`.

The formulas themselves are linear algebra over a commutative ring and need neither symmetry nor
positivity of $`B`, and their reading as a Hessian bilinear form needs only invariance; the absence
of zero divisors and nondegeneracy enter only the orthogonality and stabilizer statements.

The root plane of $`\operatorname{so}(3)` and its height Hessian are worked out in
{module -checked}`TauCeti.Algebra.Lie.Orthogonal.CrossProduct.RootPlane`. Summing these formulas
over a decomposition of $`L` into a torus and orthogonal root planes gives the indices of the height
Hessian ({module -checked}`TauCeti.Algebra.Lie.Coadjoint.Height`) and the dimension of the orbit
({module -checked}`TauCeti.Algebra.Lie.Coadjoint.Height.TangentModel`).

## Main definitions

* {forward_lean}`TauCeti.IsRootPlane B t α E J`: $`J` is a $`B`-skew complex structure on $`E`
  and every $`H \in t` acts on $`E` by $`\alpha(H) J`.

## Main results

* {forward}`TauCeti.IsRootPlane.kksForm_mk`, {forward}`TauCeti.IsRootPlane.mul_kksForm_mk`: the KKS
  form on a root plane.
* {forward}`TauCeti.IsRootPlane.apply_lie_lie`, {forward}`TauCeti.IsRootPlane.mul_apply_lie_lie`:
  the form $`B(q_p A, q_X C)` behind the height Hessian on a root plane, in quotient and in tangent
  coordinates.
* {forward}`TauCeti.IsRootPlane.map`: a Lie algebra isomorphism carrying $`B` to $`B'` carries root
  planes to root planes, transporting the root and the rotation.
* {forward}`TauCeti.IsRootPlane.le_orthogonal`: for an invariant form, root planes with
  $`\alpha(H)^2 \ne \alpha'(H)^2` for some $`H \in t` are orthogonal.
* {forward}`TauCeti.IsRootPlane.apply_eq_zero_of_forall_lie_eq_zero`: for an invariant form, a root
  plane with a nonzero root is orthogonal to every element commuting with $`t`.
* {forward}`TauCeti.lie_mem_of_lie_eq_smul`: if every $`H \in t` rotates a pair $`x, y` by
  $`\alpha(H)` ($`[H, x] = \alpha(H) y`, $`[H, y] = -\alpha(H) x`, as $`v, J v` on a root plane) and
  $`t` contains every element commuting with it, then $`[x, y] \in t`; an invariant form pairs
  $`H \in t` with $`[x, y]` to $`\alpha(H) B(y, y)`
  ({forward}`LinearMap.BilinForm.lieInvariant.apply_lie_eq_mul_of_lie_eq_smul`).
* {forward}`LinearMap.BilinForm.lieInvariant.iIsOrtho_of_lie_eq_smul`,
  {forward}`LinearMap.BilinForm.lieInvariant.root_apply_lie_pos_of_lie_eq_smul`: for
  $`\alpha \ne 0`, the triple $`x, y, [x, y]` is orthogonal for a symmetric invariant form, and
  $`\alpha([x, y]) > 0` when the form is positive definite and $`x \ne 0`.
* {forward}`LinearMap.BilinForm.lieInvariant.lie_eq_smul_of_lie_eq_smul`: for a symmetric positive
  definite invariant form, $`[x, y] = B(y, y) \cdot a` when $`[x, y] \in t` and $`a \in t`
  represents $`\alpha`.
* {forward}`TauCeti.IsRootPlane.mem_lieAnnihilator_iff`: a root plane meets the stabilizer of $`B p`
  only in $`0` when $`\alpha(p) \ne 0`, and lies in it when $`\alpha(p) = 0`.
* {forward}`LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`: for a positive
  definite invariant form, a pair rotated by a nonzero $`\alpha` and orthogonal to a pair
  $`x \ne 0, y` rotated by the same $`\alpha` has first component zero.
* {forward}`TauCeti.IsRootPlane.eq_bot_of_le_orthogonal`: a root plane orthogonal to a nonzero root
  plane with the same nonzero root is zero.

## Implementation notes

The proof of multiplicity one
({forward}`LinearMap.BilinForm.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero`) is real and needs no
complexification. Let $`x \ne 0, y` and $`u, w` be pairs rotated by the same $`\alpha \ne 0`, with
$`u, w` orthogonal to $`x, y`.

* The brackets $`A = [x, u] + [y, w]` and $`C = [x, w] - [y, u]` commute with $`t`, so they lie in
  $`t`. Invariance gives $`B(H, A) = \alpha(H) (B(y, u) - B(x, w))` and
  $`B(H, C) = \alpha(H) (B(y, w) + B(x, u))` for $`H \in t`, which vanish by orthogonality; taking
  $`H = A` and $`H = C` shows $`A = C = 0`.
* The bracket $`K = [x, y]` lies in $`t` and $`\alpha(K) > 0`
  ({forward}`LinearMap.BilinForm.lieInvariant.root_apply_lie_pos_of_lie_eq_smul`). By the Jacobi
  identity and $`A = C = 0`, $`\alpha(K) w = [K, u] = [x, [x, w]] + [y, [y, w]]`, so by invariance
  $`\alpha(K) B(w, w) = -B([x, w], [x, w]) - B([y, w], [y, w]) \le 0`. Hence $`w = 0`, and then
  $`\alpha(K) u = -[K, w] = 0` gives $`u = 0`.

In the language of complex root spaces, $`u + i w` would be a vector of the root space of $`x + i y`
killed by the lowering operator of its $`\mathfrak{sl}_2`-triple, a lowest weight vector of positive
weight.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §1 (the root spaces of a compact Lie algebra are
  planes).
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II (coadjoint orbits and their height functions).
-/

public section

open Module (Dual)

namespace TauCeti

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- {lean}`E` is a *root plane* of {lean}`t` for the bilinear form {lean}`B`, with rotation
{lean}`J` and root {lean}`α`: {lean}`J` is a complex structure on {lean}`E` ($`J^2 = -1`) which is
skew for {lean}`B`, and every $`H \in t` acts on {lean}`E` by $`ad H = \alpha(H) J`. For a compact
Lie algebra with a positive invariant form and a maximal abelian subalgebra {lean}`t`, these are the
real planes of the root decomposition, one for each pair of roots $`\pm\alpha`. -/
structure IsRootPlane (B : LinearMap.BilinForm R L) (t : Submodule R L) (α : Dual R t)
    (E : Submodule R L) (J : Module.End R E) : Prop where
  /-- The rotation is a complex structure: {lean}`J (J v) = -v`. -/
  apply_apply (v : E) : J (J v) = -v
  /-- The rotation is skew for {lean}`B`. -/
  apply_left (v w : E) : B (J v) w = -B v (J w)
  /-- Every $`H \in t` acts on the plane by $`\alpha(H) J`. -/
  lie_apply (H : t) (v : E) : ⁅(H : L), (v : L)⁆ = α H • (J v : L)

/-! ### Root pairs -/

section RootPair

variable {t : Submodule R L} {α : Dual R t} {x y : L}

/-- If every $`H \in t` rotates the pair $`x, y` by $`\alpha(H)`, then {lean}`⁅x, y⁆` commutes with
{lean}`t`. -/
theorem lie_lie_eq_zero_of_lie_eq_smul (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y)
    (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x)) (H : t) : ⁅(H : L), ⁅x, y⁆⁆ = 0 := by
  rw [leibniz_lie, hx, hy]
  simp

/-- If every $`H \in t` rotates the pair $`x, y` by $`\alpha(H)`, and {lean}`t` contains every
element commuting with it, then {lean}`⁅x, y⁆ ∈ t`. -/
theorem lie_mem_of_lie_eq_smul (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t)
    (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x)) :
    ⁅x, y⁆ ∈ t :=
  ht _ (lie_lie_eq_zero_of_lie_eq_smul hx hy)

end RootPair

namespace IsRootPlane

variable {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : Dual R t} {E : Submodule R L}
  {J : Module.End R E}

/-- The rotation of a root plane preserves {lean}`B`: {lean}`B (J v) (J w) = B v w`. -/
theorem apply_map_map (h : IsRootPlane B t α E J) (v w : E) :
    B (J v) (J w) = B v w := by
  rw [h.apply_left, h.apply_apply, Submodule.coe_neg, map_neg, neg_neg]

/-- *Reversing the rotation negates the root.* If {lean}`E` is a root plane with rotation {lean}`J`
and root {lean}`α`, it is also a root plane with rotation $`-J` and root $`-\alpha`. -/
protected theorem neg (h : IsRootPlane B t α E J) : IsRootPlane B t (-α) E (-J) where
  apply_apply v := by simp [h.apply_apply]
  apply_left v w := by simp [h.apply_left]
  lie_apply H v := by simp [h.lie_apply]

/-- The rotation of a root plane is injective. -/
theorem injective (h : IsRootPlane B t α E J) : Function.Injective J := fun v w hvw ↦ by
  rw [← neg_neg v, ← h.apply_apply v, hvw, h.apply_apply, neg_neg]

/-- *Transport of a root plane along a Lie algebra isomorphism.* Let $`e : L \simeq L'` be an
isomorphism of Lie algebras carrying the form {lean}`B` to {lean}`B'`, and let $`e_t : t \simeq t'`
and $`e_E : E \simeq E'` be restrictions of {lean}`e`. If {lean}`E` is a root plane of {lean}`t`
with root {lean}`α` and rotation {lean}`J`, then {lean}`E'` is a root plane of {lean}`t'` with root
$`\alpha \circ e_t^{-1}` and rotation $`e_E \circ J \circ e_E^{-1}`. -/
protected theorem map {L' : Type*} [LieRing L'] [LieAlgebra R L'] (h : IsRootPlane B t α E J)
    (e : L ≃ₗ⁅R⁆ L') {B' : LinearMap.BilinForm R L'} (hB : ∀ x y, B' (e x) (e y) = B x y)
    {t' E' : Submodule R L'} (et : t ≃ₗ[R] t') (het : ∀ H, (et H : L') = e H) (eE : E ≃ₗ[R] E')
    (heE : ∀ v, (eE v : L') = e v) :
    IsRootPlane B' t' (α ∘ₗ et.symm.toLinearMap) E' (eE.conj J) where
  apply_apply v := by
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, h.apply_apply, map_neg,
      LinearEquiv.apply_symm_apply]
  apply_left v w := by
    obtain ⟨v, rfl⟩ := eE.surjective v
    obtain ⟨w, rfl⟩ := eE.surjective w
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, heE, hB, h.apply_left]
  lie_apply H v := by
    obtain ⟨H, rfl⟩ := et.surjective H
    obtain ⟨v, rfl⟩ := eE.surjective v
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, het, heE, ← LieEquiv.map_lie, h.lie_apply, map_smul]

/-- *The orbit derivative on a root plane.* The derivative $`q_p A = [A, p]` at the identity
of the orbit map through $`p \in t` is $`-\alpha(p) J` on a root plane. -/
theorem lie_left (h : IsRootPlane B t α E J) (v : E) (H : t) :
    ⁅(v : L), (H : L)⁆ = -(α H • (J v : L)) := by
  rw [← lie_skew, h.lie_apply]

/-- The Kirillov form of {lean}`B p`, for $`p \in t`, with one argument in a root plane:
$`B p\,[A, C] = \alpha(p) B(J A, C)` for $`A` in the plane and any $`C`. -/
theorem apply_lie (h : IsRootPlane B t α E J) (hB : B.lieInvariant L) (p : t) (v : E) (w : L) :
    B p ⁅(v : L), w⁆ = α p * B (J v) w := by
  have hinv := hB (v : L) (p : L) (w : L)
  rw [h.lie_left, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
    at hinv
  linear_combination hinv

/-- *The Kirillov–Kostant–Souriau form on a root plane.* For $`p \in t` and $`\nu = B p`, the KKS
form on the algebraic tangent model $`L / L_{\nu}` of the coadjoint orbit through $`\nu` is
$`\omega_{\nu}([A], [C]) = \alpha(p) B(J A, C)` on the root plane. -/
theorem kksForm_mk (h : IsRootPlane B t α E J) (hB : B.lieInvariant L) (p : t) (v w : E) :
    Dual.kksForm (B p) (Submodule.Quotient.mk (v : L)) (Submodule.Quotient.mk (w : L)) =
      α p * B (J v) w := by
  rw [Dual.kksForm_mk, h.apply_lie hB]

/-- *The Kirillov–Kostant–Souriau form in tangent vectors.* Let $`x = q_p A` and $`y = q_p C` be the
tangent vectors at {lean}`p` of the orbit generated by $`A, C` in a root plane, so that
$`x = [A, p]` and $`y = [C, p]` (these lie in the plane by {name}`TauCeti.IsRootPlane.lie_left`).
Then $`\alpha(p) \omega_{\nu}([A], [C]) = B(J x, y)`; when $`\alpha(p)` is invertible,
$`\omega_{\nu}(x, y) = B(J x, y) / \alpha(p)`. -/
theorem mul_kksForm_mk (h : IsRootPlane B t α E J) (hB : B.lieInvariant L) (p : t)
    {v w x y : E} (hx : (x : L) = ⁅(v : L), (p : L)⁆) (hy : (y : L) = ⁅(w : L), (p : L)⁆) :
    α p * Dual.kksForm (B p) (Submodule.Quotient.mk (v : L)) (Submodule.Quotient.mk (w : L)) =
      B (J x) y := by
  -- The orbit derivative `⁅u, p⁆ = -(α(p) • J u)` (`lie_left`), read in the plane `E`.
  have hq {u z : E} (hz : (z : L) = ⁅(u : L), (p : L)⁆) : z = -(α p • J u) :=
    Subtype.ext (by rw [hz, h.lie_left, Submodule.coe_neg, Submodule.coe_smul])
  have hJx : J x = α p • v := by
    rw [hq hx, map_neg, map_smul, h.apply_apply, smul_neg, neg_neg]
  rw [h.kksForm_mk hB, hJx, hq hy]
  simp only [Submodule.coe_neg, Submodule.coe_smul, map_neg, map_smul, LinearMap.smul_apply,
    smul_eq_mul, h.apply_left v w]
  ring

/-- *The form behind the height Hessian on a root plane.* For $`p, X \in t` and $`A, C` in a root
plane, $`B(q_p A, q_X C) = \alpha(p) \alpha(X) B(A, C)`. When {lean}`B` is invariant and
$`[X, p] = 0` (for instance when {lean}`t` is abelian), its negative $`-B([A, p], [C, X])` is the
Hessian at the critical point {lean}`p` of the height $`f_X = B(\cdot, X)` along the orbit through
{lean}`p`, so $`\operatorname{Hess}_p f_X(q_p A, q_p C) = -\alpha(X) \alpha(p) B(A, C)`. -/
theorem apply_lie_lie (h : IsRootPlane B t α E J) (p X : t) (v w : E) :
    B ⁅(v : L), (p : L)⁆ ⁅(w : L), (X : L)⁆ = α p * α X * B v w := by
  rw [h.lie_left, h.lie_left]
  simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    h.apply_map_map]
  ring

/-- *The quotient-coordinate congruence.* For $`p \in t` and $`A, C` in a root plane, the tangent
vectors $`q_p A = [A, p]` and $`q_p C = [C, p]` satisfy $`B(q_p A, q_p C) = \alpha(p)^2 B(A, C)`. -/
theorem apply_lie_lie_self (h : IsRootPlane B t α E J) (p : t) (v w : E) :
    B ⁅(v : L), (p : L)⁆ ⁅(w : L), (p : L)⁆ = α p ^ 2 * B v w := by
  rw [h.apply_lie_lie, sq]

/-- *The height Hessian in tangent vectors.* For $`p, X \in t` and the tangent vectors $`x = q_p A`,
$`y = q_p C` of the orbit at {lean}`p`, $`\alpha(p) (-B([A, p], [C, X])) = -\alpha(X) B(x, y)`. When
{lean}`B` is invariant and $`[X, p] = 0`, the factor $`-B([A, p], [C, X])` is
$`\operatorname{Hess}_p f_X(x, y)` ({name}`TauCeti.IsRootPlane.apply_lie_lie`), so when $`\alpha(p)`
is also invertible, $`\operatorname{Hess}_p f_X(x, y) = -\alpha(X) B(x, y) / \alpha(p)`. -/
theorem mul_apply_lie_lie (h : IsRootPlane B t α E J) (p X : t) (v w : E) :
    α p * -B ⁅(v : L), (p : L)⁆ ⁅(w : L), (X : L)⁆ =
      -(α X * B ⁅(v : L), (p : L)⁆ ⁅(w : L), (p : L)⁆) := by
  rw [h.apply_lie_lie, h.apply_lie_lie_self]
  ring

/-! #### Orthogonal root planes -/

section Orthogonal

variable {α' : Dual R t} {E' : Submodule R L} {J' : Module.End R E'}

/-- *Root planes with distinct roots are orthogonal.* For an invariant form {lean}`B`, if
$`\alpha(H)^2 \ne \alpha'(H)^2` for some $`H \in t` (so $`\alpha \ne \pm\alpha'`), the root planes
of {lean}`α` and {lean}`α'` are orthogonal for {lean}`B`. -/
theorem le_orthogonal [NoZeroDivisors R] (h : IsRootPlane B t α E J)
    (h' : IsRootPlane B t α' E' J') (hB : B.lieInvariant L) {H : t} (hH : α H ^ 2 ≠ α' H ^ 2) :
    E' ≤ B.orthogonal E := by
  -- Invariance under `H`: `α(H) B(J v, w) = -α'(H) B(v, J' w)`.
  have key (v : E) (w : E') : α H * B (J v) w = -(α' H * B v (J' w)) := by
    have hinv := hB (H : L) (v : L) (w : L)
    rwa [h.lie_apply, h'.lie_apply, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul] at hinv
  intro w hw v hv
  have h₁ := key (J ⟨v, hv⟩) ⟨w, hw⟩
  have h₂ := key ⟨v, hv⟩ (J' ⟨w, hw⟩)
  rw [h.apply_apply, Submodule.coe_neg, map_neg, LinearMap.neg_apply] at h₁
  rw [h'.apply_apply, Submodule.coe_neg, map_neg] at h₂
  have hzero : (α H ^ 2 - α' H ^ 2) * B v w = 0 := by
    linear_combination (-α H) * h₁ + α' H * h₂
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hH)

/-- *No cross terms in the KKS form.* If two root planes are orthogonal for {lean}`B` (for instance
by {name}`TauCeti.IsRootPlane.le_orthogonal`), the Kirillov form of {lean}`B p`, $`p \in t`, pairs
them to zero. -/
theorem apply_lie_eq_zero_of_le_orthogonal (h : IsRootPlane B t α E J) (hB : B.lieInvariant L)
    (horth : E' ≤ B.orthogonal E) (p : t) (v : E) (w : E') :
    B p ⁅(v : L), (w : L)⁆ = 0 := by
  rw [h.apply_lie hB, show B (J v) w = 0 from horth w.property _ (J v).property, mul_zero]

/-- *No cross terms in the height Hessian.* If two root planes are orthogonal for {lean}`B` (for
instance by {name}`TauCeti.IsRootPlane.le_orthogonal`), then $`B(q_p A, q_X C) = 0` for
$`p, X \in t`, $`A` in the first plane and $`C` in the second. -/
theorem apply_lie_lie_eq_zero_of_le_orthogonal (h : IsRootPlane B t α E J)
    (h' : IsRootPlane B t α' E' J') (horth : E' ≤ B.orthogonal E) (p X : t) (v : E) (w : E') :
    B ⁅(v : L), (p : L)⁆ ⁅(w : L), (X : L)⁆ = 0 := by
  have hzero : B (J v) (J' w) = 0 := horth (J' w).property _ (J v).property
  rw [h.lie_left, h'.lie_left]
  simp [hzero]

/-- *A root plane is orthogonal to the centralizer of {lean}`t`.* For an invariant form {lean}`B`
and a root plane with a nonzero root, $`B(H, v) = 0` for every {lean}`H` commuting with {lean}`t`
and every {lean}`v` in the plane. In particular a root plane is orthogonal to an abelian {lean}`t`.
-/
theorem apply_eq_zero_of_forall_lie_eq_zero [NoZeroDivisors R] (h : IsRootPlane B t α E J)
    (hB : B.lieInvariant L) (hα : α ≠ 0) {H : L} (hH : ∀ H' : t, ⁅(H' : L), H⁆ = 0) (v : E) :
    B H v = 0 := by
  obtain ⟨H', hH'⟩ : ∃ H' : t, α H' ≠ 0 := by
    by_contra! h'
    exact hα (LinearMap.ext h')
  -- Invariance under `H'`: `α(H') B(H, J w) = B(H, ⁅H', w⁆) = -B(⁅H', H⁆, w) = 0`.
  have key (w : E) : α H' * B H (J w) = 0 := by
    have hinv := hB (H' : L) H (w : L)
    rw [hH H', map_zero, LinearMap.zero_apply, h.lie_apply, map_smul, smul_eq_mul] at hinv
    linear_combination hinv
  -- Every `v` is `-J (J v)`.
  have hv := key (J v)
  rw [h.apply_apply, Submodule.coe_neg, map_neg, mul_neg, neg_eq_zero] at hv
  exact (mul_eq_zero.mp hv).resolve_left hH'

end Orthogonal

/-! #### Root planes and the stabilizer -/

/-- A root plane with $`\alpha(p) = 0` lies in the stabilizer of {lean}`B p`. -/
theorem le_lieAnnihilator (h : IsRootPlane B t α E J) (hB : B.lieInvariant L) {p : t}
    (hp : α p = 0) : E ≤ (lieAnnihilator R L (B p)).toSubmodule := fun v hv ↦ by
  rw [LieSubalgebra.mem_toSubmodule, hB.mem_lieAnnihilator_iff, h.lie_left ⟨v, hv⟩ p, hp,
    zero_smul, neg_zero, map_zero]

section Stabilizer

variable [IsDomain R]

/-- An element $`H \in t` commutes with a vector {lean}`v` of a root plane exactly when
$`\alpha(H) = 0` or $`v = 0`. -/
theorem lie_eq_zero_iff [Module.IsTorsionFree R L] (h : IsRootPlane B t α E J) (H : t) (v : E) :
    ⁅(H : L), (v : L)⁆ = 0 ↔ α H = 0 ∨ v = 0 := by
  rw [h.lie_apply]
  simp [map_eq_zero_iff J h.injective]

/-- *Root planes and the coadjoint stabilizer.* For a separating invariant form {lean}`B` and
$`p \in t`, a vector $`A` of a root plane stabilizes $`\nu = B p` exactly when $`\alpha(p) = 0` or
$`A = 0`. So a root plane with $`\alpha(p) = 0` lies in the stabilizer $`L_{\nu}`, and one with
$`\alpha(p) \ne 0` meets it only in $`0`: it is a plane of tangent directions of the orbit through
$`\nu`. -/
theorem mem_lieAnnihilator_iff (h : IsRootPlane B t α E J) (hB : B.lieInvariant L)
    (hsep : B.SeparatingLeft) (p : t) (v : E) :
    (v : L) ∈ lieAnnihilator R L (B p) ↔ α p = 0 ∨ v = 0 := by
  have hinj : Function.Injective B :=
    LinearMap.ker_eq_bot.mp ((LinearMap.separatingLeft_iff_ker_eq_bot).mp hsep)
  rw [hB.mem_lieAnnihilator_iff, h.lie_left]
  simp [map_eq_zero_iff B hinj, map_eq_zero_iff J h.injective]

/-- A root plane with $`\alpha(p) \ne 0` meets the stabilizer of {lean}`B p` only in $`0`, so it
injects into the algebraic tangent model $`L / L_{\nu}` of the coadjoint orbit through $`\nu = B p`.
-/
theorem disjoint_lieAnnihilator (h : IsRootPlane B t α E J) (hB : B.lieInvariant L)
    (hsep : B.SeparatingLeft) {p : t} (hp : α p ≠ 0) :
    Disjoint E (lieAnnihilator R L (B p)).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have := (h.mem_lieAnnihilator_iff hB hsep p ⟨v, hv⟩).mp hv'
  simpa [hp] using this

end Stabilizer

end IsRootPlane

end TauCeti

namespace LinearMap.BilinForm.lieInvariant

variable {R L : Type*} [LieRing L]

section CommRing

variable [CommRing R] [LieAlgebra R L] {B : LinearMap.BilinForm R L} {t : Submodule R L}
  {α : Dual R t} {x y : L}

/-- If every $`H \in t` rotates the pair $`x, y` by $`\alpha(H)`, then an invariant form pairs
{lean}`H` with {lean}`⁅x, y⁆` to $`\alpha(H) B(y, y)`. -/
theorem apply_lie_eq_mul_of_lie_eq_smul (hB : B.lieInvariant L)
    (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (H : t) : B H ⁅x, y⁆ = α H * B y y := by
  have h := hB x H y
  simp [← lie_skew x (H : L), hx] at h
  exact h.symm

/-- If every $`H \in t` rotates the pair $`x, y` by a nonzero {lean}`α`, then {lean}`x`, {lean}`y`
and {lean}`⁅x, y⁆` are orthogonal for a symmetric invariant form. -/
theorem iIsOrtho_of_lie_eq_smul [NoZeroDivisors R] [NeZero (2 : R)] (hB : B.lieInvariant L)
    (hBs : B.IsSymm) (hα : α ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) :
    B.iIsOrtho ![x, y, ⁅x, y⁆] := by
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, α H₀ ≠ 0 := by simpa using DFunLike.ne_iff.mp hα
  -- `B(x, y) = -B(y, x)` by invariance under `H₀`, and `B` is symmetric.
  have hxy : B x y = 0 := by
    have h : α H₀ * B x y = -(α H₀ * B x y) := by simpa [hx, hBs.eq y x] using hB H₀ x x
    have h2 : 2 * (α H₀ * B x y) = 0 := by linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left hH₀
  -- `B(⁅x, y⁆, x) = -B(y, ⁅x, x⁆)` and `B(⁅y, x⁆, y) = -B(x, ⁅y, y⁆)` vanish.
  have hZx : B ⁅x, y⁆ x = 0 := by simpa using hB x y x
  have hZy : B ⁅x, y⁆ y = 0 := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, neg_eq_zero]
    simpa using hB y x y
  rw [iIsOrtho_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [hxy, hZx, hZy, hBs.eq y x, hBs.eq x ⁅x, y⁆, hBs.eq y ⁅x, y⁆] at hij ⊢

end CommRing

section OrderedCommRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LieAlgebra R L]
  {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : Dual R t} {x y : L}

/-- If every $`H \in t` rotates the pair $`x \ne 0, y` by a nonzero {lean}`α`, and
{lean}`⁅x, y⁆ ∈ t`, then $`\alpha([x, y]) > 0` for a positive definite invariant form, since
$`B([x, y], [x, y]) = \alpha([x, y]) B(y, y)`. This is the positivity that normalizes the coroot of
{lean}`α`. -/
theorem root_apply_lie_pos_of_lie_eq_smul (hB : B.lieInvariant L) (hBp : B.toQuadraticMap.PosDef)
    (hα : α ≠ 0) (hx0 : x ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y)
    (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x)) (hxy : ⁅x, y⁆ ∈ t) :
    0 < α ⟨⁅x, y⁆, hxy⟩ := by
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, α H₀ ≠ 0 := by simpa using DFunLike.ne_iff.mp hα
  have hpos (v : L) (hv : v ≠ 0) : 0 < B v v := by simpa using hBp v hv
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h := hy H₀
    rw [lie_zero, eq_comm, neg_eq_zero] at h
    have h₀ : α H₀ * B x x = 0 := by simpa using congr(B $h x)
    exact (mul_ne_zero hH₀ (hpos x hx0).ne') h₀
  have hBZ := hB.apply_lie_eq_mul_of_lie_eq_smul hx
  have hZ0 : ⁅x, y⁆ ≠ 0 := by
    intro h
    have h₀ := hBZ H₀
    rw [h, map_zero, eq_comm] at h₀
    exact (mul_ne_zero hH₀ (hpos y hy0).ne') h₀
  exact (pos_iff_pos_of_mul_pos (hBZ _ ▸ hpos _ hZ0)).mpr (hpos y hy0)

omit [IsStrictOrderedRing R] in
/-- If every $`H \in t` rotates the pair $`x, y` by $`\alpha(H)`, {lean}`⁅x, y⁆ ∈ t`, and $`a \in t`
represents {lean}`α` through a symmetric positive definite invariant form {lean}`B`, then
$`[x, y] = B(y, y) \cdot a`: the bracket points in the coroot direction of {lean}`α`. -/
theorem lie_eq_smul_of_lie_eq_smul (hB : B.lieInvariant L) (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hxy : ⁅x, y⁆ ∈ t)
    {a : t} (ha : ∀ H : t, B a H = α H) : ⁅x, y⁆ = B y y • (a : L) := by
  -- `d = ⁅x, y⁆ - B(y, y) • a ∈ t` pairs with itself to `α(d) B(y, y) - B(y, y) α(d) = 0`.
  set d : t := ⟨⁅x, y⁆, hxy⟩ - B y y • a
  have h₁ : B d ⁅x, y⁆ = α d * B y y := hB.apply_lie_eq_mul_of_lie_eq_smul hx d
  have h₂ : B d a = α d := by rw [← ha, hBs.eq]
  have hd : (d : L) = 0 := by
    refine hBp.anisotropic _ ?_
    simp only [LinearMap.BilinMap.toQuadraticMap_apply]
    calc B (d : L) d = B d ⁅x, y⁆ - B y y * B d a := by simp [d, map_sub]
      _ = 0 := by rw [h₁, h₂]; ring
  exact sub_eq_zero.mp hd

end OrderedCommRing

end LinearMap.BilinForm.lieInvariant

/-! ### Multiplicity one of real roots -/

namespace LinearMap.BilinForm

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LieRing L]
  [LieAlgebra R L]

/-- Two root pairs $`x, y` and $`u, w` of {lean}`t` with the same root, {lean}`B`-orthogonal for a
positive definite invariant form, satisfy {lean}`⁅x, u⁆ = -⁅y, w⁆` and {lean}`⁅y, u⁆ = ⁅x, w⁆`: the
brackets {lean}`⁅x, u⁆ + ⁅y, w⁆` and {lean}`⁅x, w⁆ - ⁅y, u⁆` commute with {lean}`t`, so they lie in
{lean}`t`, and they are orthogonal to {lean}`t`. -/
private theorem lie_eq_neg_lie_and_lie_eq_lie (B : LinearMap.BilinForm R L)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule R L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {α : Dual R t} {x y : L}
    (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x))
    {u w : L} (hu : ∀ H : t, ⁅(H : L), u⁆ = α H • w) (hw : ∀ H : t, ⁅(H : L), w⁆ = -(α H • u))
    (hxu : B x u = 0) (hxw : B x w = 0) (hyu : B y u = 0) (hyw : B y w = 0) :
    ⁅x, u⁆ = -⁅y, w⁆ ∧ ⁅y, u⁆ = ⁅x, w⁆ := by
  -- An element `Z ∈ t` with `B(H, Z) = 0` for every `H ∈ t` is zero.
  have hzero_t {Z : L} (hZ : Z ∈ t) (h : ∀ H : t, B H Z = 0) : Z = 0 :=
    hBp.anisotropic Z (by simpa using h ⟨Z, hZ⟩)
  -- Invariance moves `H ∈ t` across a bracket: `B(H, ⁅a, b⁆) = B(⁅H, a⁆, b)`.
  have hinv (H : t) (a b : L) : B H ⁅a, b⁆ = B ⁅(H : L), a⁆ b := by
    have h := hB a (H : L) b
    rw [← lie_skew a (H : L), map_neg, LinearMap.neg_apply] at h
    linear_combination h
  have hA : ⁅x, u⁆ + ⁅y, w⁆ = 0 := by
    refine hzero_t (ht _ fun H ↦ ?_) fun H ↦ ?_
    · rw [lie_add, leibniz_lie, leibniz_lie (H : L) y w, hx, hu, hy, hw]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · rw [map_add, hinv, hinv, hx, hy]
      simp [hyu, hxw]
  have hC : ⁅x, w⁆ - ⁅y, u⁆ = 0 := by
    refine hzero_t (ht _ fun H ↦ ?_) fun H ↦ ?_
    · rw [lie_sub, leibniz_lie, leibniz_lie (H : L) y u, hx, hw, hy, hu]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · rw [map_sub, hinv, hinv, hx, hy]
      simp [hyw, hxu]
  exact ⟨eq_neg_of_add_eq_zero_left hA, (sub_eq_zero.mp hC).symm⟩

/-- *A real root has multiplicity one.* Let {lean}`B` be a positive definite invariant form and
{lean}`t` a subspace containing every element commuting with it. If $`x \ne 0, y` is a root pair of
{lean}`t` with root $`\alpha \ne 0`, $`[H, x] = \alpha(H) y` and $`[H, y] = -\alpha(H) x`, then
every root pair $`u, w` with the same root which is {lean}`B`-orthogonal to {lean}`x` and {lean}`y`
has $`u = 0`. -/
theorem eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero (B : LinearMap.BilinForm R L)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) {t : Submodule R L}
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) {α : Dual R t} (hα : α ≠ 0) {x y : L}
    (hx0 : x ≠ 0) (hx : ∀ H : t, ⁅(H : L), x⁆ = α H • y) (hy : ∀ H : t, ⁅(H : L), y⁆ = -(α H • x))
    {u w : L} (hu : ∀ H : t, ⁅(H : L), u⁆ = α H • w) (hw : ∀ H : t, ⁅(H : L), w⁆ = -(α H • u))
    (hxu : B x u = 0) (hxw : B x w = 0) (hyu : B y u = 0) (hyw : B y w = 0) : u = 0 := by
  have hnn (v : L) : 0 ≤ B v v := by simpa using hBp.nonneg v
  have hzero {v : L} (hv : B v v = 0) : v = 0 := hBp.anisotropic v (by simpa using hv)
  obtain ⟨hxu', hyu'⟩ := lie_eq_neg_lie_and_lie_eq_lie B hBp hB ht hx hy hu hw hxu hxw hyu hyw
  -- The bracket `K = ⁅x, y⁆` lies in `t`, with `α(K) > 0`.
  have hK : ⁅x, y⁆ ∈ t := TauCeti.lie_mem_of_lie_eq_smul ht hx hy
  have hαK : 0 < α ⟨_, hK⟩ := hB.root_apply_lie_pos_of_lie_eq_smul hBp hα hx0 hx hy hK
  -- `α(K) w = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆`, by the Jacobi identity.
  have hKw : α ⟨_, hK⟩ • w = ⁅x, ⁅x, w⁆⁆ + ⁅y, ⁅y, w⁆⁆ := by
    rw [← hu ⟨_, hK⟩, lie_lie, hyu', hxu', lie_neg, sub_neg_eq_add]
  -- Pairing with `w`: `α(K) B(w, w) = -B(⁅x, w⁆, ⁅x, w⁆) - B(⁅y, w⁆, ⁅y, w⁆) ≤ 0`.
  have hww : α ⟨_, hK⟩ * B w w = -B ⁅x, w⁆ ⁅x, w⁆ - B ⁅y, w⁆ ⁅y, w⁆ := by
    have h := congrArg (fun v ↦ B v w) hKw
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply,
      hB x ⁅x, w⁆ w, hB y ⁅y, w⁆ w] at h
    linear_combination h
  have hw0 : w = 0 := by
    refine hzero (le_antisymm ?_ (hnn w))
    have h₁ := hnn ⁅x, w⁆
    have h₂ := hnn ⁅y, w⁆
    by_contra! h
    linarith [mul_pos hαK h]
  -- Then `α(K) u = -⁅K, w⁆ = 0`.
  have hKu : α ⟨_, hK⟩ • u = 0 := by
    have h := hw ⟨_, hK⟩
    rwa [hw0, lie_zero, eq_comm, neg_eq_zero] at h
  refine hzero ?_
  have h := congrArg (fun v ↦ B v u) hKu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left hαK.ne'

end LinearMap.BilinForm

namespace TauCeti.IsRootPlane

variable {R L : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LieRing L]
  [LieAlgebra R L] {B : LinearMap.BilinForm R L} {t : Submodule R L} {α : Dual R t}
  {E E' : Submodule R L} {J : Module.End R E} {J' : Module.End R E'}

/-- *Two orthogonal root planes with the same root.* For a positive definite invariant form and a
subspace {lean}`t` containing every element commuting with it, if {lean}`E` is a nonzero root plane
with nonzero root {lean}`α`, then every root plane {lean}`E'` with the same root which is
{lean}`B`-orthogonal to {lean}`E` is zero. -/
theorem eq_bot_of_le_orthogonal (h : IsRootPlane B t α E J) (h' : IsRootPlane B t α E' J')
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L)
    (ht : ∀ z : L, (∀ H : t, ⁅(H : L), z⁆ = 0) → z ∈ t) (hα : α ≠ 0) (hE : E ≠ ⊥)
    (hEE' : E' ≤ B.orthogonal E) : E' = ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth {a b : L} (ha : a ∈ E) (hb : b ∈ E') : B a b = 0 := hEE' hb a ha
  refine B.eq_zero_of_lie_eq_smul_smul_of_apply_eq_zero hBp hB ht hα (x := v) (y := J ⟨v, hv⟩)
    (w := J' ⟨u, hu⟩) hv0 (fun H ↦ h.lie_apply H ⟨v, hv⟩) (fun H ↦ ?_)
    (fun H ↦ h'.lie_apply H ⟨u, hu⟩) (fun H ↦ ?_) (horth hv hu) (horth hv (J' _).property)
    (horth (J _).property hu) (horth (J _).property (J' _).property)
  · rw [h.lie_apply, h.apply_apply, Submodule.coe_neg, smul_neg]
  · rw [h'.lie_apply, h'.apply_apply, Submodule.coe_neg, smul_neg]

end TauCeti.IsRootPlane
