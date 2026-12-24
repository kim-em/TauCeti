/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.AlgebraicGeometry.Scheme.NormalBaseChange
public import TauCeti.FieldTheory.Separable.GeometricallyReduced
public import TauCeti.RingTheory.Normal.TranscendentalSeparable
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.RingTheory.TensorProduct.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for geometrically normal algebras

{name}`Algebra.IsGeometricallyNormal` of $`k` and $`A` asks that $`K \otimes_{k} A` be a normal
ring, every localization at a prime an integrally closed domain, for every field extension $`K / k`.

* $`\mathbb{Q}(i)` is geometrically normal over $`\mathbb{Q}`, as every extension of the perfect
  field $`\mathbb{Q}` is separable
  ({forward (full := TauCeti.GeometricallyNormalExample.isGeometricallyNormal_rat_adjoin_I)}`isGeometricallyNormal_rat_adjoin_I`),
  but for $`K = \mathbb{Q}(i)` the ring $`K \otimes_{\mathbb{Q}} \mathbb{Q}(i)` is not a domain
  ({forward (full := TauCeti.GeometricallyNormalExample.not_isDomain_tensorProduct_rat_adjoin_I)}`not_isDomain_tensorProduct_rat_adjoin_I`):
  a definition demanding integrally closed domains would exclude this separable extension.
* For every field $`k`, the purely transcendental extension $`k(s)` is geometrically normal, though
  not algebraic
  ({forward (full := TauCeti.GeometricallyNormalExample.isGeometricallyNormal_fractionRing_polynomial)}`isGeometricallyNormal_fractionRing_polynomial`).
* The zero ring is geometrically normal
  ({forward (full := TauCeti.GeometricallyNormalExample.isGeometricallyNormal_punit)}`isGeometricallyNormal_punit`).
* Over a field $`k` of characteristic $`p`, a field $`A \supseteq k` containing an element
  $`a \notin k` with $`a^p \in k`, such as $`k(t^{1 / p})` over $`\mathbb{F}_p(t)`, is normal but
  not geometrically normal: $`A \otimes_{k} A` has the nonzero nilpotent
  $`a \otimes 1 - 1 \otimes a`
  ({forward (full := TauCeti.GeometricallyNormalExample.not_isGeometricallyNormal_of_pow_char_mem_range)}`not_isGeometricallyNormal_of_pow_char_mem_range`).
  So the separability hypothesis of
  {name}`TauCeti.isGeometricallyNormal_of_isTranscendentalSeparable` cannot be dropped.
-/

public section

open IntermediateField TensorProduct

universe u

namespace TauCeti.GeometricallyNormalExample

/-- *Check.* $`\mathbb{Q}(i)` is geometrically normal over $`\mathbb{Q}`. -/
theorem isGeometricallyNormal_rat_adjoin_I :
    Algebra.IsGeometricallyNormal ℚ ℚ⟮Complex.I⟯ :=
  isGeometricallyNormal_of_isTranscendentalSeparable

/-- *Check.* $`\mathbb{Q}(i) \otimes_{\mathbb{Q}} \mathbb{Q}(i)` is not a domain, though it is
normal by {name}`isGeometricallyNormal_rat_adjoin_I`. -/
theorem not_isDomain_tensorProduct_rat_adjoin_I :
    ¬ IsDomain (ℚ⟮Complex.I⟯ ⊗[ℚ] ℚ⟮Complex.I⟯) :=
  not_isDomain_tensorProduct_of_mul_self_mem_range
    NormalBaseChangeExample.gen_rat_adjoin_I_notMem_range_algebraMap ⟨-1, Subtype.ext (by simp)⟩

/-- *Check.* For every field {lean}`k`, $`k(s)` is geometrically normal over {lean}`k`. -/
theorem isGeometricallyNormal_fractionRing_polynomial (k : Type u) [Field k] :
    Algebra.IsGeometricallyNormal k (FractionRing (Polynomial k)) :=
  isGeometricallyNormal_of_isTranscendentalSeparable

/-- *Check.* The zero ring is geometrically normal. -/
theorem isGeometricallyNormal_punit (k : Type u) [Field k] :
    Algebra.IsGeometricallyNormal k PUnit :=
  .of_subsingleton

/-- *Check.* In characteristic {lean}`p`, a field $`A \supseteq k` with an element $`a \notin k`
such that $`a^p \in k` is not geometrically normal: for $`K = A`, the ring $`A \otimes_{k} A` is not
reduced. -/
theorem not_isGeometricallyNormal_of_pow_char_mem_range {k A : Type u} [Field k] [Field A]
    [Algebra k A] (p : ℕ) [Fact p.Prime] [CharP k p] {a : A}
    (ha : a ∉ Set.range (algebraMap k A)) (hap : a ^ p ∈ Set.range (algebraMap k A)) :
    ¬ Algebra.IsGeometricallyNormal k A := fun _ ↦
  not_isReduced_tensorProduct_of_pow_char_mem_range p ha hap
    (Algebra.IsGeometricallyNormal.isReduced_tensorProduct A)

end TauCeti.GeometricallyNormalExample
