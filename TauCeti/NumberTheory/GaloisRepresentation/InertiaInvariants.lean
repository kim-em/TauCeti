/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.RepresentationTheory.BaseChange.OfGL
public import TauCeti.RepresentationTheory.OfGL.Invariants
public import TauCeti.RepresentationTheory.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Inertia invariants of a matrix representation

Let a group $`G` act on a ring $`R`, let $`Q` be an ideal of $`R` and let $`I_Q`, given by
{name}`Ideal.inertia` as Q.inertia G, be its inertia subgroup, the elements acting trivially on
$`R / Q`. For the absolute Galois group of $`\mathbb{Q}` acting on the algebraic integers and a
prime $`Q` above $`\mathcal{l}`, this is the inertia group at $`Q`. For a representation $`\rho`, a
monoid homomorphism from $`G` to $`\operatorname{GL}_n(A)`, over a commutative ring $`A`, the
*inertia invariants* of $`\rho` at $`Q` ({forward}`MonoidHom.inertiaInvariants`) are the submodule
$`(A^n)^{I_Q}` of vectors fixed by every $`\rho(g)` with $`g \in I_Q`, that is, the intersection of
the kernels of $`\rho(g) - 1`.

Over a coefficient ring that is not a field the submodule itself, not only its rank, is the relevant
datum. In minimality conditions for deformations of a two-dimensional Galois representation at a
ramified prime with reducible local residual representation, one asks the inertia invariants of a
lift to be a free rank-one direct summand of $`A^2` (Calegari–Geraghty, _Modularity lifting beyond
the Taylor–Wiles method_, Invent. Math. 211 (2018), Definition 3.1). Over $`A = \mathbb{Z}/9` with
inertia acting through $`\operatorname{diag}(4, 1)` the membership criterion
{forward}`MonoidHom.mem_inertiaInvariants_iff_of_forall_eq_diagonal` computes the invariants as
$`3A e_1 \oplus A e_2`, which is not of that form.

The results below specialise to the inertia subgroup the general facts about invariants of
{name}`Representation.ofGL` in {module}`TauCeti.RepresentationTheory.OfGL.Invariants` and
{module}`TauCeti.RepresentationTheory.BaseChange.OfGL`, except
{forward}`MonoidHom.inertiaInvariants_smul`, which uses how the inertia subgroup changes under
conjugation of the ideal.

## Main definitions

* {forward}`MonoidHom.inertiaInvariants` (of ρ at Q): the submodule of $`A^n` fixed by $`\rho(I_Q)`,
  defined as the invariants of the restriction of $`\rho` viewed as a representation via
  {name}`Representation.ofGL` to $`I_Q`.
* {forward}`MonoidHom.inertiaInvariantsBaseChangeMap`: the comparison map from the scalar extension
  of the inertia invariants to the inertia invariants of $`\rho` with its entries mapped to an
  $`A`-algebra.

## Main results

* {forward}`MonoidHom.mem_inertiaInvariants`, {forward}`MonoidHom.inertiaInvariants_eq_iInf_ker`:
  membership means that every inertia element fixes the vector; equivalently the inertia invariants
  are the intersection of the kernels of $`\rho(g) - 1`.
* {forward}`MonoidHom.inertiaInvariants_eq_top_iff`: the inertia invariants are everything exactly
  when inertia acts trivially.
* {forward}`MonoidHom.inertiaInvariants_smul`, {forward}`MonoidHom.inertiaInvariants_conj`:
  replacing $`Q` by a conjugate $`\sigma \cdot Q`, or conjugating $`\rho` by a matrix $`M`,
  transports the inertia invariants by $`\rho(\sigma)`, respectively by $`M`.
* {forward}`MonoidHom.inertiaInvariantsBaseChangeMap_injective`,
  {forward}`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing`,
  {forward}`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_free`: the comparison map is
  injective for flat coefficient extensions, and bijective for flat extensions of a Noetherian ring
  and for free extensions. Without flatness it need not be surjective: for $`A = \mathbb{Z}`,
  $`n = 1` and inertia acting by $`-1` the invariants vanish, while after reduction modulo $`2` they
  are everything.
* {forward}`MonoidHom.mem_inertiaInvariants_iff_of_forall_eq_diagonal`,
  {forward}`MonoidHom.inertiaInvariants_eq_span_single_one`: if inertia acts through diagonal
  matrices $`\operatorname{diag}(\chi, 1)` and $`\chi(g_0) - 1` is a unit for some inertia element
  $`g_0`, the inertia invariants are the line $`A e_2`.
-/

public section

open Matrix Pointwise TensorProduct

namespace MonoidHom

variable {G R : Type*} [Group G] [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Type*} [CommRing A]

section MulAction

variable [MulAction G R]

/-- The *inertia invariants* of $`\rho`, a monoid homomorphism from $`G` to
$`\operatorname{GL}_n(A)`, at an ideal {lean}`Q` of a ring {lean}`R` on which {lean}`G` acts: the
submodule of $`A^n` of vectors fixed by $`\rho(g)` for every $`g` in the inertia subgroup
{lean}`Q.inertia G`. It is the invariant submodule of the restriction of
{lean}`Representation.ofGL ρ` to the inertia subgroup. -/
noncomputable def inertiaInvariants (ρ : G →* GL n A) (Q : Ideal R) : Submodule A (n → A) :=
  (Representation.ofGL (ρ.comp (Q.inertia G).subtype)).invariants

/-- A vector is an inertia invariant exactly when every element of the inertia subgroup fixes
it. -/
@[simp]
theorem mem_inertiaInvariants {ρ : G →* GL n A} {Q : Ideal R} {v : n → A} :
    v ∈ ρ.inertiaInvariants Q ↔ ∀ g ∈ Q.inertia G, (ρ g : Matrix n n A) *ᵥ v = v := by
  simp [inertiaInvariants]

/-- *The inertia invariants are everything exactly when inertia acts trivially.* -/
theorem inertiaInvariants_eq_top_iff {ρ : G →* GL n A} {Q : Ideal R} :
    ρ.inertiaInvariants Q = ⊤ ↔ Q.inertia G ≤ ρ.ker := by
  rw [inertiaInvariants, Representation.invariants_ofGL_eq_top_iff, ← range_le_ker_iff,
    Subgroup.range_subtype]

/-- *Conjugating the representation transports the inertia invariants.* Conjugating {lean}`ρ` by an
invertible matrix {lean}`M` moves the inertia invariants by {lean}`M`. -/
theorem inertiaInvariants_conj (ρ : G →* GL n A) (Q : Ideal R) (M : GL n A) :
    ((MulAut.conj M : GL n A →* GL n A).comp ρ).inertiaInvariants Q =
      (ρ.inertiaInvariants Q).map (mulVecLin (M : Matrix n n A)) := by
  rw [inertiaInvariants, inertiaInvariants, comp_assoc, Representation.invariants_ofGL_conj]

/-- The inertia invariants are the intersection over the inertia subgroup of the kernels of
$`\rho(g) - 1`. -/
theorem inertiaInvariants_eq_iInf_ker (ρ : G →* GL n A) (Q : Ideal R) :
    ρ.inertiaInvariants Q =
      ⨅ g : Q.inertia G, LinearMap.ker (mulVecLin (ρ g : Matrix n n A) - LinearMap.id) :=
  Representation.invariants_ofGL_eq_iInf_ker _

/-- If inertia acts through diagonal matrices $`\operatorname{diag}(d(g))`, a vector {lean}`v` is an
inertia invariant exactly when $`d(g, i) \cdot v(i) = v(i)` for every inertia element $`g` and every
index $`i`. -/
theorem mem_inertiaInvariants_iff_of_forall_eq_diagonal {ρ : G →* GL n A} {Q : Ideal R}
    {d : G → n → A} (hρ : ∀ g ∈ Q.inertia G, (ρ g : Matrix n n A) = diagonal (d g))
    {v : n → A} : v ∈ ρ.inertiaInvariants Q ↔ ∀ g ∈ Q.inertia G, ∀ i, d g i * v i = v i :=
  (Representation.mem_invariants_ofGL_iff_of_forall_eq_diagonal
    (d := fun g : Q.inertia G ↦ d g) fun g ↦ hρ g g.property).trans Subtype.forall

/-- *Inertia acting through $`\operatorname{diag}(\chi, 1)` with a unit $`\chi(g_0) - 1` fixes
exactly the line $`A e_2`.* If every inertia element acts by a diagonal matrix
$`\operatorname{diag}(\chi(g), 1)` and {lean}`χ g₀ - 1` is a unit for one inertia element
{lean}`g₀`, the inertia invariants are the free rank-one direct summand spanned by the second basis
vector. -/
theorem inertiaInvariants_eq_span_single_one {ρ : G →* GL (Fin 2) A} {Q : Ideal R}
    {χ : G → A} (hρ : ∀ g ∈ Q.inertia G, (ρ g : Matrix (Fin 2) (Fin 2) A) = diagonal ![χ g, 1])
    {g₀ : G} (hg₀ : g₀ ∈ Q.inertia G) (hu : IsUnit (χ g₀ - 1)) :
    ρ.inertiaInvariants Q = A ∙ Pi.single 1 1 :=
  Representation.invariants_ofGL_eq_span_single_one (χ := fun g : Q.inertia G ↦ χ g)
    (fun g ↦ hρ g g.property) (h₀ := ⟨g₀, hg₀⟩) hu

section BaseChange

variable (B : Type*) [CommRing B] [Algebra A B]

/-- The *coefficient-change comparison map* of the inertia invariants: for an {lean}`A`-algebra
{lean}`B`, the {lean}`B`-linear map from the scalar extension $`B \otimes_A (A^n)^{I_Q}` of the
inertia invariants of {lean}`ρ` to the inertia invariants of {lean}`ρ` with its entries mapped to
{lean}`B`, sending $`b \otimes v` to the vector with entries $`v i \cdot b`
({forward}`MonoidHom.coe_inertiaInvariantsBaseChangeMap_tmul`). It is
{name}`Representation.ofGLInvariantsBaseChangeMap` for the restriction of {lean}`ρ` to the inertia
subgroup. It is injective for flat {lean}`B` and bijective under the further hypotheses of
{forward}`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing` and
{forward}`MonoidHom.inertiaInvariantsBaseChangeMap_bijective_of_free`. -/
noncomputable def inertiaInvariantsBaseChangeMap (ρ : G →* GL n A) (Q : Ideal R) :
    B ⊗[A] ρ.inertiaInvariants Q →ₗ[B]
      ((GeneralLinearGroup.map (algebraMap A B)).comp ρ).inertiaInvariants Q :=
  (LinearEquiv.ofEq _ (((GeneralLinearGroup.map (algebraMap A B)).comp ρ).inertiaInvariants Q)
      (by rw [inertiaInvariants, comp_assoc])).toLinearMap ∘ₗ
    Representation.ofGLInvariantsBaseChangeMap B (ρ.comp (Q.inertia G).subtype) ∘ₗ
    (LinearEquiv.baseChange A B _ _
      (LinearEquiv.ofEq (ρ.inertiaInvariants Q) _ (by rw [inertiaInvariants]))).toLinearMap

/-- The comparison map sends $`b \otimes v` to the vector with entries $`v i \cdot b`. -/
@[simp]
theorem coe_inertiaInvariantsBaseChangeMap_tmul (ρ : G →* GL n A) (Q : Ideal R) (b : B)
    (v : ρ.inertiaInvariants Q) :
    (ρ.inertiaInvariantsBaseChangeMap B Q (b ⊗ₜ v) : n → B) = fun i ↦ (v : n → A) i • b := by
  simp [inertiaInvariantsBaseChangeMap]

/-- The comparison map is bijective exactly when the comparison map of invariants for the
restriction of {lean}`ρ` to the inertia subgroup is. -/
private theorem inertiaInvariantsBaseChangeMap_bijective_iff (ρ : G →* GL n A) (Q : Ideal R) :
    Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) ↔ Function.Bijective
      (Representation.ofGLInvariantsBaseChangeMap B (ρ.comp (Q.inertia G).subtype)) := by
  simp only [inertiaInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  rw [(LinearEquiv.bijective _).of_comp_iff', Function.Bijective.of_comp_iff _
    (LinearEquiv.bijective _)]

/-- *The comparison map is injective for flat coefficients.* -/
theorem inertiaInvariantsBaseChangeMap_injective [Module.Flat A B] (ρ : G →* GL n A)
    (Q : Ideal R) : Function.Injective (ρ.inertiaInvariantsBaseChangeMap B Q) := by
  simp only [inertiaInvariantsBaseChangeMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp
    ((Representation.ofGLInvariantsBaseChangeMap_injective B _).comp (LinearEquiv.injective _))

/-- *Inertia invariants commute with flat extension of a Noetherian coefficient ring.* The
inertia subgroup need not be finitely generated: finitely many of its elements already cut out the
invariants ({name}`Representation.exists_finset_mem_invariants_iff`). -/
theorem inertiaInvariantsBaseChangeMap_bijective_of_isNoetherianRing [IsNoetherianRing A]
    [Module.Flat A B] (ρ : G →* GL n A) (Q : Ideal R) :
    Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) :=
  (inertiaInvariantsBaseChangeMap_bijective_iff B ρ Q).2
    (Representation.ofGLInvariantsBaseChangeMap_bijective_of_isNoetherianRing B _)

/-- *Inertia invariants commute with free coefficient extension*, with no finiteness
hypothesis on {lean}`A`. -/
theorem inertiaInvariantsBaseChangeMap_bijective_of_free [Module.Free A B] (ρ : G →* GL n A)
    (Q : Ideal R) : Function.Bijective (ρ.inertiaInvariantsBaseChangeMap B Q) :=
  (inertiaInvariantsBaseChangeMap_bijective_iff B ρ Q).2
    (Representation.ofGLInvariantsBaseChangeMap_bijective_of_free B _)

end BaseChange

end MulAction

/-- *Conjugating the prime transports the inertia invariants.* The inertia invariants at the
conjugate ideal $`\sigma \cdot Q` are the image under $`\rho(\sigma)` of the inertia invariants at
{lean}`Q`, since the inertia subgroup of $`\sigma \cdot Q` is
$`\sigma \, \operatorname{inertia}(Q, G) \, \sigma^{-1}` ({name}`Ideal.inertia_smul`). -/
theorem inertiaInvariants_smul [MulSemiringAction G R] (ρ : G →* GL n A) (σ : G) (Q : Ideal R) :
    ρ.inertiaInvariants (σ • Q) =
      (ρ.inertiaInvariants Q).map (mulVecLin (ρ σ : Matrix n n A)) := by
  rw [inertiaInvariants, inertiaInvariants, Ideal.inertia_smul, Representation.ofGL_comp,
    Representation.ofGL_comp, ← toLin'_apply', ← Representation.ofGL_apply,
    Representation.map_invariants_comp_subtype]

end MonoidHom
