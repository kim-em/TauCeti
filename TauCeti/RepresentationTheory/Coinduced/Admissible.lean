/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.FiniteLevel
public import TauCeti.RepresentationTheory.Smooth.Admissible
import TauCeti.Topology.Algebra.Group.FiniteType

set_option doc.verso true

/-!
# Admissibility of smooth coinduced representations

Let $`\varphi : H \to G` be a group homomorphism into a topological group $`G`, and let $`\rho` be
a representation of $`H` on a noetherian module $`V` over a commutative ring $`A` (in particular,
a finitely generated module over a noetherian commutative ring).

When $`G / \varphi(H)` is compact, every open subgroup $`U \le G` has finite double coset
quotient $`\varphi(H) \backslash G / U`, so by {name}`Representation.isNoetherian_invariants_coind`
and {name}`Subrepresentation.isNoetherian_invariants_toRepresentation`, the $`U`-invariants of
the smooth vectors ({name}`Representation.smoothVectors`) of the coinduced representation
{name}`Representation.coind` $`\varphi\ \rho` are noetherian (hence finitely generated), making the
representation on the smooth vectors admissible
({forward}`Representation.isAdmissible_smoothVectors_coind`). By the converse compactness
criterion for a single compact subgroup $`K` with finite $`\varphi(H) \backslash G / K`, the same
holds whenever such a compact level exists
({forward}`Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`).

## Main results

* {forward}`Representation.isAdmissible_smoothVectors_coind`: when $`G / \varphi(H)` is compact
  and $`V` is a noetherian $`A`-module, the representation on the smooth vectors of
  {name}`Representation.coind` $`\varphi\ \rho` is admissible.
* {forward}`Representation.isAdmissible_smoothVectors_coind_of_finite_doubleCoset`: when some
  compact subgroup $`K` has finite double coset quotient $`\varphi(H) \backslash G / K` and $`V`
  is a noetherian $`A`-module, the representation on the smooth vectors of
  {name}`Representation.coind` $`\varphi\ \rho` is admissible.

## References

* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), §§4–6.
* ShortProof: grh-lean, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1],
  [grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean][HeckeEigenforms]
  ([New.finite\_levelSpace\_smoothFormRep][HeckeEigenforms-304]) and
  [grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean][LocalFormTypes]
  ([New.Patching.localFormRep][LocalFormTypes-63]).
  Adapted and generalized from algebraic modular forms over $`\mathbb{C}` to smooth coinduced
  representations over arbitrary commutative rings with noetherian coefficient modules.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[HeckeEigenforms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean
[HeckeEigenforms-304]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean#L304
[LocalFormTypes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean
[LocalFormTypes-63]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/LocalGlobal/LocalFormTypes.lean#L63
-/

public section

namespace Representation

section Admissible

variable {A H G V : Type*} [CommRing A] [Group H] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] (ρ : Representation A H V) (φ : H →* G)

/-- If $`G / \varphi(H)` is compact and {lean}`V` is a noetherian {lean}`A`-module, then the smooth
coinduced representation {lean}`(coind φ ρ).smoothVectors.toRepresentation` is admissible. -/
instance isAdmissible_smoothVectors_coind [IsTopologicalGroup G] [CompactSpace (G ⧸ φ.range)]
    [IsNoetherian A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation where
  finite_invariants U _ := by
    have := φ.range.finite_doubleCoset_of_compactSpace_quotient U U.isOpen
    infer_instance

/-- If some compact subgroup {lean}`K` has finite double coset quotient
$`\varphi(H) \backslash G / K` and {lean}`V` is a noetherian {lean}`A`-module, then the smooth
coinduced representation {lean}`(coind φ ρ).smoothVectors.toRepresentation` is admissible. -/
theorem isAdmissible_smoothVectors_coind_of_finite_doubleCoset [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsAdmissible (V := (coind φ ρ).smoothVectors.toSubmodule)
      (coind φ ρ).smoothVectors.toRepresentation := by
  have := φ.range.compactSpace_quotient_of_finite_doubleCoset K hK
  infer_instance

end Admissible

end Representation
