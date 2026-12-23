/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of open subschemes that are geometrically connected, irreducible or integral

Let $`f : W \longrightarrow S` be a morphism of schemes, $`C` an open subscheme of $`W`, and
$`t : T \longrightarrow S` a morphism. Write $`W_T` for the fibre product $`W \times_S T` and
$`pr : W_T \longrightarrow W` for its first projection. The base change $`C \times_S T` of $`C` is
the open subscheme $`pr^{-1}(C)` of $`W_T`: the square formed by
$`pr|_C : pr^{-1}(C) \longrightarrow C`, the inclusions and the structure morphisms to $`S` and $`T`
is a pullback square ({name}`AlgebraicGeometry.Scheme.Hom.isPullback_pullback_fst_preimage`).
Consequently, if $`C` is geometrically connected, geometrically irreducible or geometrically
integral over $`S` and $`T = \operatorname{Spec} K` for a field $`K`, then $`pr^{-1}(C)` is
connected, irreducible or integral.

When $`C` is moreover closed in $`W` and geometrically connected over $`S`, and
$`T = \operatorname{Spec} K`, the open and closed connected subset $`pr^{-1}(C)` is therefore the
connected component of $`W_T` through each of its points
({name (scope := "TauCeti.Topology.ConnectedComponents")}`IsPreconnected.eq_connectedComponent_of_isClopen`):
a component of $`W` that is geometrically connected does not split after extending the field. When
$`pr^{-1}(C)` is irreducible and $`t` is surjective, every nonempty open subset of $`C` pulls back
to a nonempty, hence dense, open subset of $`pr^{-1}(C)`.

This is how properties of a connected component of a scheme over a field $`k`, such as the marked
component of a Kronecker graph pulled back along an étale chart, are transported to the base
change along a field extension $`K / k`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.connectedSpace_pullback_fst_preimage`,
  {forward}`TauCeti.AlgebraicGeometry.irreducibleSpace_pullback_fst_preimage`,
  {forward}`TauCeti.AlgebraicGeometry.isIntegral_pullback_fst_preimage`: for
  $`T = \operatorname{Spec} K`, $`pr^{-1}(C)` is connected, irreducible or integral when
  $`C \longrightarrow S` is geometrically so.
* {forward}`TauCeti.AlgebraicGeometry.dense_morphismRestrict_preimage`: for $`pr^{-1}(C)`
  irreducible and $`t` surjective, a nonempty open subset of $`C` has dense preimage in
  $`pr^{-1}(C)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {W S T : Scheme.{u}} (f : W ⟶ S) (C : W.Opens)

/-- If an open subscheme {lean}`C` of {lean}`W` is geometrically connected over {lean}`S`, then its
base change $`pr^{-1}(C) \subseteq W \times_S \operatorname{Spec} K` along a field-valued point of
{lean}`S` is connected. -/
instance connectedSpace_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyConnected (C.ι ≫ f)] :
    ConnectedSpace (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyConnected.geometrically_connectedSpace t _ _
    (f.isPullback_pullback_fst_preimage C t)

/-- If an open subscheme {lean}`C` of {lean}`W` is geometrically irreducible over {lean}`S`, then
its base change $`pr^{-1}(C) \subseteq W \times_S \operatorname{Spec} K` along a field-valued point
of {lean}`S` is irreducible. -/
instance irreducibleSpace_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyIrreducible (C.ι ≫ f)] :
    IrreducibleSpace (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyIrreducible.geometrically_irreducibleSpace t _ _
    (f.isPullback_pullback_fst_preimage C t)

/-- If an open subscheme {lean}`C` of {lean}`W` is geometrically integral over {lean}`S`, then its
base change $`pr^{-1}(C) \subseteq W \times_S \operatorname{Spec} K` along a field-valued point of
{lean}`S` is integral. -/
instance isIntegral_pullback_fst_preimage {K : Type u} [Field K] (t : Spec (.of K) ⟶ S)
    [GeometricallyIntegral (C.ι ≫ f)] :
    IsIntegral (pullback.fst f t ⁻¹ᵁ C).toScheme :=
  GeometricallyIntegral.geometrically_isIntegral t _ _ (f.isPullback_pullback_fst_preimage C t)

variable {f C} {t : T ⟶ S}

/-- If $`t : T \longrightarrow S` is surjective and the preimage of an open subscheme {lean}`C` of
{lean}`W` under the first projection $`W \times_S T \longrightarrow W` is irreducible, for instance
because {lean}`C` is geometrically irreducible over {lean}`S` and $`T = \operatorname{Spec} K` for a
field $`K` ({name}`irreducibleSpace_pullback_fst_preimage`), then every nonempty open subset
{lean}`V` of {lean}`C` has nonempty, hence dense, preimage in it. -/
theorem dense_morphismRestrict_preimage [IrreducibleSpace (pullback.fst f t ⁻¹ᵁ C).toScheme]
    [Surjective t] {V : Set C} (hV : IsOpen V) (hne : V.Nonempty) :
    Dense ((pullback.fst f t ∣_ C) ⁻¹' V) :=
  have : Surjective (pullback.fst f t ∣_ C) :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance C
  (hV.preimage (pullback.fst f t ∣_ C).continuous).dense
    (hne.preimage (pullback.fst f t ∣_ C).surjective)

end AlgebraicGeometry

end TauCeti
