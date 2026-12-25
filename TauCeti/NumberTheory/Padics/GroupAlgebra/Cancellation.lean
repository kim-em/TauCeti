/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.KrullSchmidt.Henselian
import TauCeti.Algebra.Module.Projective.Schanuel
import scripts.DocRoles

set_option doc.verso true

/-!
# Krull-Schmidt cancellation over finite $`p`-adic group algebras

For a finite monoid $`G`, in particular a finite group, finitely generated modules over the group
algebra $`\mathbb{Z}_p[G]` cancel from direct sums: $`M \times P \simeq N \times P` with $`P`
finitely generated gives $`M \simeq N`. This is the specialization to $`R = \mathbb{Z}_p` and
$`A = \mathbb{Z}_p[G]` of {name}`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing`,
as the complete local ring $`\mathbb{Z}_p` is Henselian; a finitely generated
$`\mathbb{Z}_p[G]`-module is finitely generated over $`\mathbb{Z}_p` because $`\mathbb{Z}_p[G]` is.

⚠ The corresponding statement over $`\mathbb{Z}[G]` fails in general: Swan's stably free, non-free
modules over the integral group rings of generalized quaternion groups. The completeness of
$`\mathbb{Z}_p` is what makes the endomorphism rings of indecomposable $`\mathbb{Z}_p[G]`-modules
local.

Together with Schanuel's lemma, cancellation shows that two maps with the same range from a finitely
generated projective $`\mathbb{Z}_p[G]`-module have isomorphic kernels. In particular the kernel of
a surjection from $`\mathbb{Z}_p[G]^n` onto a module depends only on $`n` and the module, not on the
surjection.

## Main results

* {forward}`TauCeti.nonempty_linearEquiv_of_prod_linearEquiv`: finitely generated
  $`\mathbb{Z}_p[G]`-modules cancel.
* {forward}`TauCeti.nonempty_ker_linearEquiv_of_range_eq`: maps with the same range from a finitely
  generated projective $`\mathbb{Z}_p[G]`-module have isomorphic kernels.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition,
  Proposition (5.6.10)(i).
-/

public section

namespace TauCeti

universe u v w x

variable (p : ℕ) [Fact p.Prime] (G : Type u) [Monoid G] [Finite G]

/-- *Krull-Schmidt cancellation over $`\mathbb{Z}_p[G]`* (NSW (5.6.10)(i)). For a finite monoid
{lean}`G`, in particular a finite group, a finitely generated $`\mathbb{Z}_p[G]`-module {lean}`P`
cancels from direct sums: a linear equivalence $`M \times P \simeq N \times P` induces a linear
equivalence $`M \simeq N`. No hypothesis is placed on {lean}`M` and {lean}`N`. -/
theorem nonempty_linearEquiv_of_prod_linearEquiv (M : Type v) (N : Type w) (P : Type x)
    [AddCommGroup M] [Module (MonoidAlgebra ℤ_[p] G) M]
    [AddCommGroup N] [Module (MonoidAlgebra ℤ_[p] G) N]
    [AddCommGroup P] [Module (MonoidAlgebra ℤ_[p] G) P]
    [Module.Finite (MonoidAlgebra ℤ_[p] G) P]
    (h : Nonempty ((M × P) ≃ₗ[MonoidAlgebra ℤ_[p] G] (N × P))) :
    Nonempty (M ≃ₗ[MonoidAlgebra ℤ_[p] G] N) := by
  -- Give `P` the `ℤ_p`-module structure restricted from `ℤ_p[G]`; then `P` is finite over `ℤ_p`.
  let _ : Module ℤ_[p] P := .compHom P (algebraMap ℤ_[p] (MonoidAlgebra ℤ_[p] G))
  have : IsScalarTower ℤ_[p] (MonoidAlgebra ℤ_[p] G) P :=
    IsScalarTower.of_compHom ℤ_[p] (MonoidAlgebra ℤ_[p] G) P
  have : Module.Finite ℤ_[p] P := .trans (MonoidAlgebra ℤ_[p] G) P
  exact nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing ℤ_[p] h

variable {p G}

open LinearMap

/-- *Kernels of maps with the same range.* Two $`\mathbb{Z}_p[G]`-linear maps $`a b : P \to E` with
the same range, from a finitely generated projective $`\mathbb{Z}_p[G]`-module {lean}`P`, have
isomorphic kernels. In particular two surjections from $`\mathbb{Z}_p[G]^n` onto the same module
have isomorphic kernels. -/
theorem nonempty_ker_linearEquiv_of_range_eq {P : Type v} {E : Type w}
    [AddCommGroup P] [Module (MonoidAlgebra ℤ_[p] G) P]
    [Module.Finite (MonoidAlgebra ℤ_[p] G) P] [Module.Projective (MonoidAlgebra ℤ_[p] G) P]
    [AddCommGroup E] [Module (MonoidAlgebra ℤ_[p] G) E]
    {a b : P →ₗ[MonoidAlgebra ℤ_[p] G] E} (h : LinearMap.range a = LinearMap.range b) :
    Nonempty (LinearMap.ker a ≃ₗ[MonoidAlgebra ℤ_[p] G] LinearMap.ker b) := by
  -- Schanuel's lemma: an automorphism `e` of `P × P` with `a ∘ fst = b ∘ snd ∘ e`.
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_fst_eq_comp_snd_comp h
  -- `e` carries `ker (a ∘ fst) = ker a × P` onto `ker (b ∘ snd) = P × ker b`.
  have hmap : Submodule.map e.toLinearMap ((ker a).prod ⊤) = (⊤ : Submodule _ P).prod (ker b) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [Submodule.mem_map_equiv] using congr($(LinearMap.congr_fun he x) = 0)
  have hl : range ((ker a).subtype.prodMap (LinearMap.id : P →ₗ[_] P)) = (ker a).prod ⊤ := by
    rw [range_prodMap, Submodule.range_subtype, range_id]
  have hr : range ((LinearMap.id : P →ₗ[_] P).prodMap (ker b).subtype) = (⊤ : Submodule _ P).prod
      (ker b) := by
    rw [range_prodMap, Submodule.range_subtype, range_id]
  let l := LinearEquiv.ofInjective ((ker a).subtype.prodMap (LinearMap.id : P →ₗ[_] P))
    ((ker a).injective_subtype.prodMap Function.injective_id)
  let r := LinearEquiv.ofInjective ((LinearMap.id : P →ₗ[_] P).prodMap (ker b).subtype)
    (Function.injective_id.prodMap (ker b).injective_subtype)
  -- So `ker a × P ≃ P × ker b ≃ ker b × P`, and `P` cancels.
  exact nonempty_linearEquiv_of_prod_linearEquiv p G _ _ P
    ⟨l ≪≫ₗ .ofEq _ _ hl ≪≫ₗ e.ofSubmodules _ _ hmap ≪≫ₗ .ofEq _ _ hr.symm ≪≫ₗ r.symm ≪≫ₗ
      .prodComm _ _ _⟩

end TauCeti
