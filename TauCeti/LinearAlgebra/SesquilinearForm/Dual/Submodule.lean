/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual submodule of a sesquilinear form

Let $`K` be a commutative ring with a ring endomorphism $`\sigma`, let $`R` be a commutative
coefficient ring with {name}`Algebra` $`R` $`K` (typically a ring of integers inside its fraction
field) whose image in $`K` is mapped into itself by $`\sigma`, and let $`B`, a $`\sigma`-semilinear
map from $`V` to the $`K`-linear maps from $`V` to $`K`, be a form, $`\sigma`-semilinear in its
first argument and linear in its second. The *dual* of an $`R`-submodule $`N` of $`V` is

$`N^\vee = \{x \in V \mid B(x, y) \in R \text{ for all } y \in N\}`.

The stability of $`R` under $`\sigma` is what makes $`N^\vee` an $`R`-submodule:
$`B(r \cdot x, y) = \sigma(r) \cdot B(x, y)`. For $`\sigma = id` this is Mathlib's
{name}`LinearMap.BilinForm.dualSubmodule`
({forward}`LinearMap.dualSubmodule_eq_bilinFormDualSubmodule`); for the conjugation of a quadratic
extension $`E/F` and $`R = \mathcal{O} E` it is the dual of a hermitian or skew-hermitian lattice.

Duals are compatible with adjoint maps: if $`B'(w, f(v)) = B(g(w), v)`, the dual of the image
$`f(N)` is the preimage of $`N^\vee` under $`g` ({forward}`LinearMap.dualSubmodule_map`). The main
application is the *duality of projection and intersection*: for a subspace $`Z` with a complement
$`Q` orthogonal to $`Z`, for instance $`Q = Z^\perp` when $`V = Z \oplus Z^\perp`, and the
projection $`P` onto $`Z` along $`Q`, the dual of $`P(N)` taken inside $`Z` for the restricted form
is $`N^\vee \cap Z` ({forward}`LinearMap.dualSubmodule_map_projectionOnto`). Only the identity
$`B(z, P(y)) = B(z, y)` for $`z \in Z` enters
({forward}`LinearMap.apply_projection_of_le_orthogonalBilin`): $`N` is an arbitrary $`R`-submodule,
and neither a symmetry of $`B`, nor its nondegeneracy, nor any finiteness is assumed. Its case of
the real inner product and $`R = \mathbb{Z}` is
{name (scope := "TauCeti.Algebra.Module.ZLattice.Dual")}`ZLattice.dual_map_orthogonalProjectionOnto`.

For an $`\varepsilon`-hermitian form, $`B(y, x) = \varepsilon \sigma(B(x, y))` with
$`\varepsilon = \pm1`, membership in the dual may be tested with $`x` in either argument
({forward}`LinearMap.mem_dualSubmodule_iff_flip`).

## Main definitions

* {forward}`LinearMap.dualSubmodule` applied to $`B`, hσ and $`N`: the dual
  $`\{x \mid \forall y \in N,\ B(x, y) \in R\}` of an $`R`-submodule $`N`.

## Main statements

* {forward}`LinearMap.dualSubmodule_anti`, {forward}`LinearMap.dualSubmodule_sup`: dualizing
  reverses inclusions and takes sums to intersections.
* {forward}`LinearMap.smul_dualSubmodule_le_of_smul_le`: conjugate scales reverse direction under
  duality.
* {forward}`LinearMap.dualSubmodule_map`: the dual of an image under a map with an adjoint is the
  preimage of the dual under the adjoint.
* {forward}`LinearMap.apply_projection_of_le_orthogonalBilin`: $`B(z, P(v)) = B(z, v)` for
  $`z \in Z` and the projection $`P` onto $`Z` along a complement orthogonal to $`Z`.
* {forward}`LinearMap.dualSubmodule_map_projectionOnto`: the dual of the projection of $`N` to $`Z`
  along a complement orthogonal to $`Z` is $`N^\vee \cap Z`.
* {forward}`LinearMap.map_projectionOnto_le_dualSubmodule_comap_subtype`: the projection of an
  integral submodule lies in the dual of its intersection with $`Z` when $`B(Q, Z) = 0`.

## Provenance

{forward}`LinearMap.dualSubmodule_map_projectionOnto` is adapted from the source's lemma on the form
of a string projection and the source's membership criterion for the minus lattice (file
src/Lib/Weil/Periods/PointLattice.lean) in grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), which prove it for a self-dual lattice over the finite adeles
of a CM field and a coordinate projection along the string of a grading, testing membership with the
lattice vector in the first argument. The dual submodule of a sesquilinear form, the statement for
an arbitrary submodule, coefficient ring and complement, and the general adjoint form
{forward}`LinearMap.dualSubmodule_map` are new here.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §82, for dual lattices.
* T. Horesh and Y. Karasik, _Equidistribution of primitive lattices in $`\mathbb{R}^n`_, Quart. J.
  Math. 74 (2023), 1253–1294, Proposition B.5, for the duality of projection and intersection for
  lattices in a euclidean space.
-/

public section

open scoped Pointwise

namespace LinearMap

section Semiring

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- The *dual submodule* of an {lean}`R`-submodule {lean}`N` for a form {lean}`B`,
{lean}`σ`-semilinear in its first argument: the vectors $`x` with $`B x y \in R` for every
$`y \in N`. The hypothesis {lean}`hσ`, that {lean}`σ` maps the image of {lean}`R` into itself, makes
it an {lean}`R`-submodule. -/
def dualSubmodule (N : Submodule R V) : Submodule R V where
  carrier := {x | ∀ y ∈ N, B x y ∈ (1 : Submodule R K)}
  add_mem' {a b} ha hb y hy := by
    rw [map_add, LinearMap.add_apply]
    exact add_mem (ha y hy) (hb y hy)
  zero_mem' y _ := by
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  smul_mem' r x hx y hy := by
    rw [← algebraMap_smul K r x, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 (hσ r)
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 (hx y hy)
    exact Submodule.mem_one.2 ⟨a * b, by rw [map_mul, ha, hb]⟩

variable {B hσ} in
/-- A vector lies in the dual of {lean}`N` if and only if its products with the vectors of {lean}`N`
lie in {lean}`R`. -/
theorem mem_dualSubmodule {N : Submodule R V} {x : V} :
    x ∈ B.dualSubmodule hσ N ↔ ∀ y ∈ N, B x y ∈ (1 : Submodule R K) :=
  Iff.rfl

/-- Dualizing reverses inclusions. -/
theorem dualSubmodule_anti : Antitone (B.dualSubmodule hσ) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

/-- Every vector lies in the dual of the zero submodule. -/
@[simp]
theorem dualSubmodule_bot : B.dualSubmodule hσ ⊥ = ⊤ :=
  eq_top_iff.2 fun x _ y hy ↦ by
    rw [(Submodule.mem_bot R).1 hy, map_zero]
    exact zero_mem _

/-- The dual of a sum of submodules is the intersection of their duals. -/
@[simp]
theorem dualSubmodule_sup (N₁ N₂ : Submodule R V) :
    B.dualSubmodule hσ (N₁ ⊔ N₂) = B.dualSubmodule hσ N₁ ⊓ B.dualSubmodule hσ N₂ := by
  refine le_antisymm (le_inf (B.dualSubmodule_anti hσ le_sup_left)
    (B.dualSubmodule_anti hσ le_sup_right)) fun x hx y hy ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  exact add_mem (mem_dualSubmodule.1 hx₁ y₁ hy₁) (mem_dualSubmodule.1 hx₂ y₂ hy₂)

/-- *Duals of images.* Let {lean}`B` and {lean}`B'` be forms on {lean}`V` and {lean}`W`, and
$`f : V \to W`, $`g : W \to V` {lean}`R`-linear maps adjoint to each other,
$`B'(w, f(v)) = B(g(w), v)`. The dual of the image $`f(N)` is the preimage of the dual $`N^\vee`
under {lean}`g`. -/
theorem dualSubmodule_map (B' : W →ₛₗ[σ] W →ₗ[K] K) {f : V →ₗ[R] W} {g : W →ₗ[R] V}
    (hfg : ∀ w v, B' w (f v) = B (g w) v) (N : Submodule R V) :
    B'.dualSubmodule hσ (N.map f) = (B.dualSubmodule hσ N).comap g := by
  ext w
  simp only [mem_dualSubmodule, Submodule.mem_comap, Submodule.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, hfg]

/-- Conjugate scales reverse direction under duality: a lower bound $`\sigma(c) \cdot L \le M`
induces the upper bound $`c \cdot M^v \le L^v`. The scalar need not be invertible. -/
theorem smul_dualSubmodule_le_of_smul_le (c : K) {L M : Submodule R V} (h : σ c • L ≤ M) :
    c • B.dualSubmodule hσ M ≤ B.dualSubmodule hσ L := by
  have hscale : B.dualSubmodule hσ (σ c • L) =
      (B.dualSubmodule hσ L).comap (DistribSMul.toLinearMap R V c) := by
    rw [Submodule.pointwise_smul_def]
    exact B.dualSubmodule_map hσ B (fun x y ↦ by simp [map_smulₛₗ]) L
  rw [Submodule.pointwise_smul_def, Submodule.map_le_iff_le_comap, ← hscale]
  exact B.dualSubmodule_anti hσ h

end Semiring

section Ring

/-- If $`B(z, q) = 0` for all $`z \in Z` and $`q \in Q`, projecting the second argument along
{lean}`Q` does not change its pairing with any $`z \in Z`. -/
theorem apply_projection_of_le_orthogonalBilin {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {σ τ : K →+* K} (B : V →ₛₗ[σ] V →ₛₗ[τ] K)
    {Z Q : Submodule K V} (h : IsCompl Z Q) (hQ : Q ≤ Z.orthogonalBilin B)
    {z : V} (hz : z ∈ Z) (v : V) : B z (Z.projection Q h v) = B z v := by
  have hv := Submodule.mem_orthogonalBilin.1 (hQ (Submodule.sub_projection_mem h v)) z hz
  exact (sub_eq_zero.mp (by simpa only [map_sub] using hv)).symm

variable {R K V : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  (B : V →ₛₗ[σ] V →ₗ[K] K) (hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))

/-- *Duality of projection and intersection.* Let {lean}`Z` be a subspace of {lean}`V` with a
complement {lean}`Q` orthogonal to it ($`B(z, q) = 0` for $`z \in Z`, $`q \in Q`), for instance
$`Q = Z^\perp` when $`V = Z \oplus Z^\perp`, and let $`P` be the projection onto {lean}`Z` along
{lean}`Q`. For every {lean}`R`-submodule {lean}`N`, the dual of $`P(N)` taken inside {lean}`Z` for
the restricted form is $`N^\vee \cap Z`. -/
theorem dualSubmodule_map_projectionOnto {Z Q : Submodule K V} (h : IsCompl Z Q)
    (hQ : Q ≤ Z.orthogonalBilin B) (N : Submodule R V) :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (N.map ((Z.projectionOnto Q h).restrictScalars R)) =
      (B.dualSubmodule hσ N).comap (Z.subtype.restrictScalars R) :=
  dualSubmodule_map B hσ _ (fun z v ↦ by
    simp [domRestrict₁₂_apply, apply_projection_of_le_orthogonalBilin B h hQ z.property]) N

/-- *Duality of projection and intersection* for the orthogonal decomposition
$`V = Z \oplus Z^\perp`: for the projection $`P` onto {lean}`Z` along $`Z^\perp` and every
{lean}`R`-submodule {lean}`N`, the dual of $`P(N)` taken inside {lean}`Z` is $`N^\vee \cap Z`. -/
theorem dualSubmodule_map_projectionOnto_orthogonalBilin {Z : Submodule K V}
    (h : IsCompl Z (Z.orthogonalBilin B)) (N : Submodule R V) :
    (B.domRestrict₁₂ Z Z).dualSubmodule hσ (N.map ((Z.projectionOnto _ h).restrictScalars R)) =
      (B.dualSubmodule hσ N).comap (Z.subtype.restrictScalars R) :=
  dualSubmodule_map_projectionOnto B hσ h le_rfl N

/-- For an integral submodule {lean}`M`, the projection to {lean}`Z` is contained in the dual of the
intersection with {lean}`Z`, provided $`B(q, z) = 0` for $`q \in Q` and $`z \in Z`, with the
complementary summand {lean}`Q` in the first argument. This bound does not require lattice
biduality. -/
theorem map_projectionOnto_le_dualSubmodule_comap_subtype {Z Q : Submodule K V}
    (h : IsCompl Z Q) (hQ : Z ≤ Q.orthogonalBilin B)
    {M : Submodule R V} (hM : M ≤ B.dualSubmodule hσ M) :
    M.map ((Z.projectionOnto Q h).restrictScalars R) ≤
      (B.domRestrict₁₂ Z Z).dualSubmodule hσ (M.comap (Z.subtype.restrictScalars R)) := by
  let i := Z.subtype.restrictScalars R
  let p := (Z.projectionOnto Q h).restrictScalars R
  have hadj (v : V) (z : Z) : B v (i z) = (B.domRestrict₁₂ Z Z) (p v) z := by
    have hQ' : Q ≤ Z.orthogonalBilin B.flip :=
      (Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin (B := B)).2 hQ
    simpa only [i, p, restrictScalars_apply, Submodule.coe_subtype, domRestrict₁₂_apply,
      Submodule.coe_projectionOnto_apply, flip_apply] using
      (B.flip.apply_projection_of_le_orthogonalBilin h hQ' z.property v).symm
  rw [Submodule.map_le_iff_le_comap,
    ← dualSubmodule_map (B.domRestrict₁₂ Z Z) hσ B hadj]
  exact hM.trans (B.dualSubmodule_anti hσ (Submodule.map_comap_le i M))

end Ring

section SignedHermitian

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V] {σ : K →+* K}
  {B : V →ₛₗ[σ] V →ₗ[K] K} {hσ : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K)}

/-- For an {lean}`ε`-hermitian form, $`B(w, v) = \varepsilon \sigma(B(v, w))` with
$`\varepsilon = \pm1`, membership in the dual can be tested with the vector in the second argument:
$`x \in N^\vee` if and only if $`B y x \in R` for every $`y \in N`. -/
theorem mem_dualSubmodule_iff_flip {ε : ℤˣ} (hB : ∀ v w, B w v = ε • σ (B v w))
    {N : Submodule R V} {x : V} :
    x ∈ B.dualSubmodule hσ N ↔ ∀ y ∈ N, B y x ∈ (1 : Submodule R K) := by
  have key (c : K) (hc : c ∈ (1 : Submodule R K)) : ε • σ c ∈ (1 : Submodule R K) := by
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hc
    rw [Units.smul_def]
    exact Submodule.smul_of_tower_mem _ _ (hσ a)
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · rw [hB x y]
    exact key _ (hx y hy)
  · rw [hB y x]
    exact key _ (hx y hy)

end SignedHermitian

section BilinForm

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- For $`\sigma = id` the dual submodule is Mathlib's {name}`LinearMap.BilinForm.dualSubmodule`. -/
theorem dualSubmodule_eq_bilinFormDualSubmodule (B : LinearMap.BilinForm K V)
    (hσ : ∀ r : R, RingHom.id K (algebraMap R K r) ∈ (1 : Submodule R K)) (N : Submodule R V) :
    LinearMap.dualSubmodule B hσ N = B.dualSubmodule N :=
  Submodule.ext fun _ ↦ mem_dualSubmodule.trans (BilinForm.mem_dualSubmodule B).symm

end BilinForm

end LinearMap
