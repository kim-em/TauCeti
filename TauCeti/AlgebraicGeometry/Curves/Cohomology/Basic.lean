/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing above degree one and finiteness of quasi-coherent cohomology on a curve

Let $`X` be a proper integral curve over a field $`k` whose codimension-one local rings are
discrete valuation rings, for instance a smooth proper connected curve. Then $`X` is covered by
two affine opens $`U` and $`V` ({name}`AlgebraicGeometry.Scheme.exists_two_affine_opens`), their
intersection is affine because $`X` is separated, and quasi-coherent sheaves on the Noetherian
affine schemes $`U`, $`V` and $`U \cap V` have no higher cohomology. The Mayer–Vietoris sequence of
the cover then shows that every quasi-coherent sheaf $`M` on $`X` has $`H^n(X, M) = 0` for all
$`n \ge 2`: cohomology vanishes above the dimension of the curve.

Through the long exact cohomology sequence, this vanishing makes $`H^1(X, -)` right exact on
quasi-coherent sheaves. For a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules with $`M_1` quasi-coherent, the map $`H^1(X, M_2) \longrightarrow H^1(X, M_3)` is
surjective; in particular an epimorphism of quasi-coherent sheaves is surjective on $`H^1`, and a
quotient of a quasi-coherent sheaf with finite-dimensional $`H^1` again has finite-dimensional
$`H^1`. The vanishing of $`H^2` is also the vanishing hypothesis in
{name (full := AlgebraicGeometry.Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add)}`Scheme.Modules.finrank_cohomology_zero_sub_one_eq_add`;
together with finite-dimensional $`H^1` of the first term and finite-dimensional $`H^0` and $`H^1`
of the middle term, it makes the Euler characteristic
$`\chi(X, M) = \dim H^0(X, M) - \dim H^1(X, M)` additive.

The cohomology of a quasi-coherent sheaf $`M` of finite type on $`X` is finite-dimensional over $`k`
in every degree. A rational function $`x \in k(X)` transcendental over $`k` gives a finite morphism
to the projective line ({name}`AlgebraicGeometry.Scheme.homToProjectiveLine`). The cohomology of a
coherent sheaf on a scheme finite over $`\mathbb{P}^1_k` is finite-dimensional
({name}`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine`).

Neither a rational point nor a perfect base field is assumed.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver`:
  $`H^n(X, M) = 0` for $`n \ge 2` and $`M` quasi-coherent on a regular proper curve;
* {forward}`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_smooth_of_connected`:
  the same on a smooth proper connected curve of relative dimension one;
* {forward}`AlgebraicGeometry.Scheme.Modules.cohomologyMap_one_surjective_of_isCurveOver` and
  {forward}`AlgebraicGeometry.Scheme.Modules.cohomologyMap_one_surjective_of_epi_of_isCurveOver`:
  right exactness of $`H^1` on such a curve;
* {forward}`AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_one_of_epi_of_isCurveOver`:
  finite-dimensionality of $`H^1` passes to quotients;
* {forward}`AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver` and
  {forward}`AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_of_smooth_of_connected`:
  $`H^n(X, M)` is finite-dimensional for $`M` quasi-coherent of finite type, on a regular proper
  curve and on a smooth proper connected curve.

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter III, Theorem 2.7 (Grothendieck vanishing),
  Theorem 4.5 (Čech computation of quasi-coherent cohomology on a separated Noetherian scheme) and
  Theorem 5.2 (finiteness of cohomology on projective schemes, here for curves).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

section IsCurveOver

variable (k) [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

include k

/-- *Vanishing above the dimension of a curve.* On a proper integral curve over a field whose
codimension-one local rings are discrete valuation rings, a quasi-coherent sheaf of modules has
no cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_isCurveOver (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_two_le_of_isSeparated (R := k) (X.exists_two_affine_opens (k := k)) M
    n hn

/-- On a proper integral curve over a field whose codimension-one local rings are discrete valuation
rings, $`H^1` is right exact: for a short exact sequence
$`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` of sheaves of
modules with $`M_1` quasi-coherent, $`H^1(X, M_2) \longrightarrow H^1(X, M_3)` is surjective. -/
theorem cohomologyMap_one_surjective_of_isCurveOver {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    Function.Surjective (cohomologyMap S.g 1) :=
  cohomologyMap_surjective hS 1 2 rfl
    (subsingleton_cohomology_of_two_le_of_isCurveOver k S.X₁ 2 le_rfl)

/-- On a proper integral curve over a field whose codimension-one local rings are discrete
valuation rings, an epimorphism of quasi-coherent sheaves of modules is surjective on $`H^1`. -/
theorem cohomologyMap_one_surjective_of_epi_of_isCurveOver {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f] :
    Function.Surjective (cohomologyMap f 1) := by
  have : (ShortComplex.kernelSequence f).X₁.IsQuasicoherent := isQuasicoherent_kernel f
  have : Epi (ShortComplex.kernelSequence f).g := ‹Epi f›
  exact cohomologyMap_one_surjective_of_isCurveOver k
    (.mk' (ShortComplex.kernelSequence_exact f) inferInstance inferInstance)

/-- On a proper integral curve over a field whose codimension-one local rings are discrete
valuation rings, a quotient of a quasi-coherent sheaf of modules with finite-dimensional $`H^1`
again has finite-dimensional $`H^1`. -/
theorem finiteDimensional_cohomology_one_of_epi_of_isCurveOver {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f]
    [FiniteDimensional k (Cohomology M 1)] : FiniteDimensional k (Cohomology N 1) := by
  apply Module.Finite.of_surjective (cohomologyMapBaseLinear k X f 1)
  simpa only [coe_cohomologyMapBaseLinear] using
    cohomologyMap_one_surjective_of_epi_of_isCurveOver k f

/-- *Finiteness of coherent cohomology on a curve.* On a proper integral curve over a field
{lean}`k` whose codimension-one local rings are discrete valuation rings, the cohomology of a
quasi-coherent sheaf of modules of finite type is finite-dimensional over {lean}`k` in every degree.
-/
theorem finiteDimensional_cohomology_of_isCurveOver (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (n : ℕ) : FiniteDimensional k (Cohomology M n) := by
  have hF := IsCurveOver.isFunctionField (k := k) (X := X)
  obtain ⟨_, hx⟩ := hF.exists_transcendental
  exact finite_cohomology_of_isFinite_to_projectiveLine k (Scheme.homToProjectiveLine hx) M n

end IsCurveOver

variable (k) in
/-- *Vanishing above the dimension of a smooth curve.* On a smooth proper connected curve of
relative dimension one over any field, a quasi-coherent sheaf of modules has no cohomology in
degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_smooth_of_connected [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [ConnectedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology M n) :=
  subsingleton_cohomology_of_two_le_of_isSeparated (R := k)
    (X.exists_two_affine_opens_of_smooth (k := k)) M n hn

variable (k) in
/-- *Finiteness of coherent cohomology on a smooth curve.* On a smooth proper connected curve of
relative dimension one over any field {lean}`k`, the cohomology of a quasi-coherent sheaf of modules
of finite type is finite-dimensional over {lean}`k` in every degree. -/
theorem finiteDimensional_cohomology_of_smooth_of_connected [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [ConnectedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (n : ℕ) : FiniteDimensional k (Cohomology M n) := by
  have := IsCurveOver.of_smooth_of_connected k X
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  exact finiteDimensional_cohomology_of_isCurveOver k M n

end AlgebraicGeometry.Scheme.Modules
