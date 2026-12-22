/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions on algebra maps by postcomposition and precomposition

For algebras $`L` and $`M` over a commutative semiring $`K`, the group
$`\operatorname{Aut}_{K\text{-alg}}(M)` of $`K`-algebra automorphisms of $`M` acts on the set of
algebra maps $`\operatorname{Hom}_{K\text{-alg}}(L, M)` by postcomposition,
$`\sigma \cdot \varphi = \sigma \circ \varphi`.

Only semiring structure is involved, so the action is defined here rather than alongside the
field-theoretic facts about it. The orbits and the kernel of this action are what turn a set of
embeddings into a group-theoretic object; those statements need fields and live in
{module -checked}`TauCeti.FieldTheory.Normal.Embeddings`.

Dually, a monoid $`G` acting on $`L` by $`K`-algebra endomorphisms (by automorphisms when $`G` is a
group) acts on $`\operatorname{Hom}_{K\text{-alg}}(L, M)` on the right by precomposition,
$`\varphi \cdot g = \varphi \circ (g \cdot \cdot)`; as a left action this is an action of the
opposite monoid $`G^{mop}`. For $`M = K` this is the right action of $`G` on the $`K`-points of
$`L`: for a finite-dimensional commutative algebra $`L` over a field $`K` with an action of a Galois
group $`G`, the finite set $`\operatorname{Hom}_{K\text{-alg}}(L, K)` is a right $`G`-set, and the
stabilizer $`G_{\psi}` of a point $`\psi` is the subgroup of $`G` that acts on the fibre
$`K \otimes_{L,\psi} V` of an $`L`-module $`V` with a compatible semilinear $`G`-action.

## Main results

* {forward}`AlgEquiv.smul_algHom_def`: the action is postcomposition,
  {forward_lean}`∀ {K L M : Type} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M] (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M), σ • φ = σ.toAlgHom.comp φ`.
* {forward}`AlgEquiv.smul_algHom_apply`: it evaluates as $`\sigma` after $`\varphi`.
* {forward}`AlgEquiv.smul_algHom_eq_self_iff`: an equivalence fixes an algebra map exactly when it
  fixes its values.
* {forward}`AlgHom.mulActionMulOpposite`: the right action of $`G` on
  $`\operatorname{Hom}_{K\text{-alg}}(L, M)` by precomposition.
* {forward}`AlgHom.op_smul_def`: the right action is precomposition,
  $`\operatorname{op}(g) \cdot \varphi = \varphi \circ (g \cdot \cdot)`.
* {forward}`AlgHom.op_smul_apply`: it evaluates as $`\varphi` after $`g`.
* {forward}`AlgHom.op_smul_eq_self_iff`: $`g` fixes $`\varphi` exactly when
  $`\varphi (g \cdot x) = \varphi x` for every $`x`.
-/

public section

namespace AlgEquiv

variable {K L M : Type*} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M]

/-- Postcomposition makes {lean}`L →ₐ[K] M` an {lean}`M ≃ₐ[K] M`-set:
$`\sigma \cdot \varphi = \sigma \circ \varphi`. -/
instance mulActionAlgHom : MulAction (M ≃ₐ[K] M) (L →ₐ[K] M) where
  smul σ φ := σ.toAlgHom.comp φ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The action is postcomposition. -/
theorem smul_algHom_def (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M) : σ • φ = σ.toAlgHom.comp φ :=
  rfl

/-- *The action is evaluation of {lean}`σ` after {lean}`φ`.* -/
@[simp]
theorem smul_algHom_apply (σ : M ≃ₐ[K] M) (φ : L →ₐ[K] M) (x : L) : (σ • φ) x = σ (φ x) :=
  rfl

/-- *An algebra equivalence fixes an algebra map exactly when it fixes its values.* -/
theorem smul_algHom_eq_self_iff {σ : M ≃ₐ[K] M} {φ : L →ₐ[K] M} :
    σ • φ = φ ↔ ∀ x, σ (φ x) = φ x := by
  simp only [AlgHom.ext_iff, smul_algHom_apply]

end AlgEquiv

namespace AlgHom

variable {K L M G : Type*} [CommSemiring K] [Semiring L] [Semiring M] [Algebra K L] [Algebra K M]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- Precomposition with the action of a monoid {lean}`G` on {lean}`L` by {lean}`K`-algebra
endomorphisms is a right action of {lean}`G` on {lean}`L →ₐ[K] M`, that is, an action of $`G^{mop}`:
$`op g \cdot \varphi = \varphi \circ (g \cdot \cdot)`. -/
instance mulActionMulOpposite : MulAction Gᵐᵒᵖ (L →ₐ[K] M) where
  smul g φ := φ.comp (MulSemiringAction.toAlgHom K L g.unop)
  one_smul φ := AlgHom.ext fun x ↦ congrArg φ (one_smul G x)
  mul_smul g h φ := AlgHom.ext fun x ↦ congrArg φ (mul_smul h.unop g.unop x)

/-- The right action is precomposition with the action of {lean}`g`. -/
theorem op_smul_def (g : G) (φ : L →ₐ[K] M) :
    MulOpposite.op g • φ = φ.comp (MulSemiringAction.toAlgHom K L g) :=
  rfl

/-- *The right action is evaluation of {lean}`φ` after {lean}`g`.* -/
@[simp]
theorem op_smul_apply (g : G) (φ : L →ₐ[K] M) (x : L) : (MulOpposite.op g • φ) x = φ (g • x) :=
  (rfl)

/-- An element of {lean}`G` fixes an algebra map {lean}`φ` under precomposition exactly when
{lean}`φ` is invariant under it. -/
theorem op_smul_eq_self_iff {g : G} {φ : L →ₐ[K] M} :
    MulOpposite.op g • φ = φ ↔ ∀ x, φ (g • x) = φ x := by
  simp only [AlgHom.ext_iff, op_smul_apply]

end AlgHom

end
