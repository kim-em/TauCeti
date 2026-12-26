/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TensorProduct.Nontrivial
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.Ideal.GoingUp
import scripts.DocRoles

set_option doc.verso true

/-!
# Embedding finite-type domains into finite extensions of a large field

Let $`k` be a field and $`A` a finitely generated $`k`-algebra which is a domain. If $`\Omega` is a
field extension of $`k` whose transcendence degree over $`k` is at least that of $`A`, then $`A`
embeds over $`k` into a finite field extension $`K` of $`\Omega`
({forward}`TauCeti.exists_injective_algHom_of_trdeg_le`).

By Noether normalization $`A` is finite over a polynomial ring $`P = k[X_0, \ldots, X_{s-1}]` with
$`s \le \operatorname{trdeg}(k, A)`. Choosing $`s` elements of $`\Omega` algebraically independent
over $`k` ({name}`TauCeti.exists_algebraicIndependent_fin`) embeds $`P` into $`\Omega`. The ring
$`\Omega \otimes_{P} A` is then a nonzero finite $`\Omega`-algebra, and its quotient $`K` by a
maximal ideal is a finite extension of $`\Omega`. The map $`A \to K` is a $`P`-algebra map from a
domain integral over $`P` into a field in which $`P` embeds, hence injective
({name}`AlgHom.injective_of_isIntegral`).

Applied to the coordinate ring of an affine open subset of an integral scheme of finite type over
$`k`, this produces points over finite extensions of $`\Omega` lying over the generic point. For
instance the completed maximal unramified extension of a $`p`-adic field has infinite transcendence
degree, so every variety over a finite extension of $`\mathbb{Q}_p` has a generic point defined over
a finite extension of $`\breve{\mathbb{Q}}_p`.

## Main results

* {forward}`TauCeti.exists_injective_algHom_of_trdeg_le`: a finite-type domain over $`k` embeds into
  a finite extension of any extension field $`\Omega` of $`k` of at least the same transcendence
  degree.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, Lemma 5.10.
* The Stacks Project, [Tag 00OW](https://stacks.math.columbia.edu/tag/00OW) (Noether
  normalization).
-/

public section

open Cardinal TensorProduct

universe u v

namespace TauCeti

variable {k : Type u} {A Ω : Type v} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Field Ω] [Algebra k Ω]

/-- A finitely generated {lean}`k`-algebra {lean}`A` which is a domain embeds over {lean}`k` into a
finite field extension $`K` of any extension field {lean}`Ω` of {lean}`k` whose transcendence degree
over {lean}`k` is at least that of {lean}`A`. -/
theorem exists_injective_algHom_of_trdeg_le (hΩ : Algebra.trdeg k A ≤ Algebra.trdeg k Ω) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra k K)
      (_ : IsScalarTower k Ω K) (_ : Module.Finite Ω K) (f : A →ₐ[k] K),
      Function.Injective f := by
  -- Noether normalization: `A` is finite over `P = k[X₀, …, X_{s-1}]`.
  obtain ⟨s, g, hg, hgfin⟩ := exists_finite_inj_algHom_of_fg k A
  set P := MvPolynomial (Fin s) k
  have hs : (s : Cardinal) ≤ Algebra.trdeg k Ω := by
    have h := lift_trdeg_le_of_injective g hg
    simp only [MvPolynomial.trdeg_of_isDomain, mk_fin, lift_natCast, natCast_le_lift_iff] at h
    exact h.trans hΩ
  -- Embed `P` into `Ω` by sending the variables to algebraically independent elements.
  obtain ⟨x, hx⟩ := exists_algebraicIndependent_fin hs
  let : Algebra P A := g.toRingHom.toAlgebra
  let : Algebra P Ω := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have : Module.Finite P A := hgfin
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have : IsScalarTower k P Ω :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((MvPolynomial.aeval x).commutes c).symm
  have hPΩ : Function.Injective (algebraMap P Ω) := hx
  have : Nontrivial (Ω ⊗[P] A) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain P Ω A hPΩ hg
  -- The residue field `K` of a maximal ideal of `Ω ⊗[P] A` is finite over `Ω`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Ω ⊗[P] A)
  let : Field (Ω ⊗[P] A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite Ω (Ω ⊗[P] A ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ Ω m).toLinearMap Ideal.Quotient.mk_surjective
  -- `A → K` is a `P`-algebra map into a field in which `P` embeds, so it is injective.
  have : FaithfulSMul P (Ω ⊗[P] A ⧸ m) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq P Ω]
    exact (algebraMap Ω _).injective.comp hPΩ
  let f : A →ₐ[P] Ω ⊗[P] A ⧸ m :=
    (Ideal.Quotient.mkₐ P m).comp Algebra.TensorProduct.includeRight
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f.restrictScalars k, f.injective_of_isIntegral⟩

end TauCeti
