/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.IntersectionForm
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

import TauCeti.CategoryTheory.Linear.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Poincaré duality for an oriented closed manifold with coefficients in a ring

Let $`M` be a compact Hausdorff manifold of dimension $`n` with a homological orientation $`o`, and
let $`k` be a commutative ring. The fundamental class over $`k`, $`[M]_k`
({name}`TauCeti.HomologicalOrientation.fundamentalClassOver`), is the image of the integral
fundamental class $`[M]` in $`H_n(M; k)` under the change of coefficients $`\mathbb{Z} \to k`
({name}`TopCat.restrictScalarsHomologyMap`), where homology and cohomology over $`k` are formed from
singular chains over $`k`. This file proves Poincaré duality over $`k`: capping with $`[M]_k` is a
bijection $`H^p(M; k) \to H_q(M; k)` for $`p + q = n`
({forward}`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`).

The integral theorem
{name}`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass` already gives
duality with coefficients in any abelian group, for integral chains; here the coefficient group is
$`k`. Restricting cochains over $`k` to integral chains is an isomorphism of cochain complexes,
singular homology commutes with restriction of scalars, and the cap product is compatible with both
comparisons ({name}`TopCat.restrictScalarsHomologyMap_comp_map_singularCap`), so the cap product
with $`[M]_k` is the integral duality isomorphism between the comparisons.

Over a field $`k` this makes the cup pairing
$`(\alpha, \beta) \mapsto \langle \alpha \smile \beta, [M]_k \rangle` of $`H^p(M; k)` with
$`H^q(M; k)` nondegenerate
({forward}`TauCeti.HomologicalOrientation.nondegenerate_singularCupPairing_fundamentalClassOver`),
by the duality between cap products and the cup pairing over a field. In a middle degree $`p` with
$`p + p = n` and $`p` odd, and with $`2 \ne 0` in $`k`, the cup pairing on $`H^p(M; k)` is moreover
alternating, so $`H^p(M; k)` and $`H_p(M; k)` have even dimension
({forward}`TauCeti.HomologicalOrientation.even_finrank_singularCohomology_of_odd`,
{forward}`TauCeti.HomologicalOrientation.even_finrank_singularHomology_of_odd`). For $`n = 2` this
is the evenness of the first Betti number of a closed oriented surface. For an ordered field and
$`n = 2p + d + 1` with $`p + d + 1` even, this discharges the nondegeneracy hypothesis of the
computation of the indices of inertia of the cup pairing on $`S^{d+1} \times M` against
$`[S^{d+1}] \times [M]_k`: both are $`\dim H^p(M; k)`
({forward}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_sphere_fundamentalClassOver` and
{forward}`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_sphere_fundamentalClassOver`).
For a closed oriented three-manifold $`Y` with finite-dimensional real cohomology,
$`k = \mathbb{R}`, $`d = 0` and $`p = 1`, this is $`b_2^+ = b_2^- = b_1(Y)` for the real cup pairing
of $`S^1 \times Y` against $`[S^1] \times [Y]_{\mathbb{R}}`.

A map $`f : M \to N` of compact oriented $`n`-manifolds with $`N` preconnected carries $`[M]_k` to
$`\deg f \cdot [N]_k`
({name}`TauCeti.HomologicalOrientation.map_fundamentalClassOver_eq_degree_smul`), so by naturality
of the Kronecker pairing
$`\langle f^*\alpha, [M]_k \rangle = \deg f \cdot \langle \alpha, [N]_k \rangle` for
$`\alpha \in H^n(N; k)`
({forward (full := TauCeti.HomologicalOrientation.singularKronecker_singularCohomologyMap_fundamentalClassOver_eq_degree_smul)}`singularKronecker_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`),
and by naturality of the cup pairing
$`\langle f^*\alpha \smile f^*\beta, [M]_k \rangle = \deg f \cdot \langle \alpha \smile \beta, [N]_k \rangle`
({forward (full := TauCeti.HomologicalOrientation.singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul)}`singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`).
In particular a self-map of degree one, such as an orientation-preserving homeomorphism, is an
isometry of the cup pairing on the middle cohomology
({forward}`TauCeti.HomologicalOrientation.isIsometry_singularCohomologyMap_of_degree_eq_one`). On a
closed oriented surface over a field with $`2 \ne 0` that pairing on $`H^1(M; k)` is nondegenerate
and alternating, so the action of such a map on $`H^1(M; k)` is symplectic.

*The fundamental class of $`S^{d+1} \times M`.* Over a field, $`[M]_k` is nonzero on a nonempty
$`M`, since the unit of $`H^0(M; k)` pairs nontrivially against it
({forward}`TauCeti.HomologicalOrientation.fundamentalClassOver_ne_zero`), so on a connected $`M` it
is a fundamental class
({forward}`TauCeti.HomologicalOrientation.isFundamentalClass_fundamentalClassOver`). For connected
$`M`, the cross product $`[S^{d+1}] \times [M]_k` is then a fundamental class of the connected
product
({name}`TauCeti.IsFundamentalClass.singularHomologyTopCatSphereGenerator_singularHomologyCross`). A
homeomorphism $`e : X \simeq_{t} S^{d+1} \times M` carries it to a fundamental class of $`X`
({name}`TauCeti.IsFundamentalClass.map_homeomorph`), and every top class of the connected manifold
$`X` is a unique multiple of that class. So for every homological orientation of $`X`, whatever its
manifold structure, its fundamental class over $`k` is a nonzero multiple
$`c \, e^{-1}_*([S^{d+1}] \times [M]_k)`
({forward (full := TauCeti.HomologicalOrientation.exists_ne_zero_fundamentalClassOver_eq_smul_singularHomologyCross)}`HomologicalOrientation.exists_ne_zero_fundamentalClassOver_eq_smul_singularHomologyCross`);
for $`X = S^{d+1} \times M` and $`e` the identity it is $`c ([S^{d+1}] \times [M]_k)`. Pulling back
along $`e^{-1}`, which is an isomorphism on cohomology, identifies the quadratic form of the cup
pairing against $`e^{-1}_* z` with that of the cup pairing on $`S^{d+1} \times M` against $`z`
({name}`TopCat.equivalent_toQuadraticMap_singularCupPairing_map`), and scaling the cup pairing by
$`c` keeps or exchanges its two indices of inertia, according to the sign of $`c`, and these are
equal. Hence both indices of inertia of the cup pairing against $`[X]_k` are $`\dim H^p(M; k)`
({forward}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`,
{forward}`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph`).
For a closed connected oriented three-manifold $`Y` with finite-dimensional real cohomology,
$`k = \mathbb{R}`, $`d = 0` and $`p = 1`, this is $`b_2^+(X) = b_2^-(X) = b_1(Y)` for the real
intersection form of either orientation of any manifold $`X` homeomorphic to $`S^1 \times Y`, such
as $`(\mathbb{R} / T\mathbb{Z}) \times Y`
({module -checked}`TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm`).

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and Proposition 3.38.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

section CommRing

variable {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (k : Type)
  [CommRing k]

/-- *Poincaré duality with coefficients in a commutative ring.* For a compact Hausdorff manifold
{lean}`M` without boundary of dimension {lean}`n` with a homological orientation, and a commutative
ring {lean}`k`, capping with the fundamental class $`[M]_k \in H_n(M; k)` over {lean}`k` is a
bijection $`H^p(M; k) \to H_q(M; k)` for $`p + q = n`, with homology and cohomology formed from
singular chains over {lean}`k`. -/
theorem bijective_singularCapLinearMap_fundamentalClassOver [CompactSpace M] {p q : ℕ}
    (h : p + q = n) :
    Function.Bijective ((TopCat.of M).singularCapLinearMap k h (o.fundamentalClassOver hn k)) := by
  -- The integral duality theorem is stated for the `ℤ`-linear structure of a preadditive
  -- category, the comparison for that of a category of modules; they agree by uniqueness.
  have hPD (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)] :
      Function.Bijective fun β : (TopCat.of M).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ModuleCat.restrictScalars (Int.castRingHom k)).obj (𝟙_ (ModuleCat k))) p ↦
        ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p q n h β).hom
          (o.fundamentalClass hn) := by
    obtain rfl := Subsingleton.elim ‹Linear ℤ (ModuleCat.{0} ℤ)› Linear.preadditiveIntLinear
    exact (congrArg Function.Bijective (funext fun β ↦ TopCat.singularCapAddHom_apply ℤ
      (ρ_ _).inv (ρ_ _).hom (TopCat.of M) h (o.fundamentalClass hn) β)).mp
        (o.bijective_singularCapAddHom_fundamentalClass hn _ p q h)
  -- The two comparisons, read with the carriers of the cohomology and homology over `k`, which
  -- are those of their restrictions of scalars.
  have hT : Function.Bijective fun α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p ↦ (TopCat.of M).restrictScalarsCohomologyMap (Int.castRingHom k)
        (ModuleCat.uliftUnitToRestrictScalars _) p α :=
    ConcreteCategory.bijective_of_isIso ((TopCat.of M).restrictScalarsCohomologyMap
      (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) p)
  have hΘ : Function.Bijective fun x ↦ @id (((singularHomologyFunctor (ModuleCat k) q).obj
      (𝟙_ (ModuleCat k))).obj (TopCat.of M))
        ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom k) (𝟙 _) q x) :=
    ConcreteCategory.bijective_of_isIso ((TopCat.of M).restrictScalarsHomologyMap
      (Int.castRingHom k) (𝟙 _) q)
  convert hΘ.comp ((hPD ModuleCat.instLinear).comp hT) using 1
  funext α
  rw [TopCat.singularCapLinearMap_apply, fundamentalClassOver_def]
  exact ConcreteCategory.congr_hom ((TopCat.of M).restrictScalarsHomologyMap_comp_map_singularCap
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) p q n h α) (o.fundamentalClass hn)

end CommRing

section Field

variable {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) {k : Type} [Field k]

/-- *The cup pairing of a closed oriented manifold over a field is nondegenerate*: for a compact
Hausdorff manifold {lean}`M` of dimension {lean}`n` with a homological orientation and a field
{lean}`k`, the cup pairing $`(\alpha, \beta) \mapsto \langle \alpha \smile \beta, [M]_k \rangle` of
$`H^p(M; k)` with $`H^q(M; k)`, $`p + q = n`, is nondegenerate. -/
theorem nondegenerate_singularCupPairing_fundamentalClassOver [CompactSpace M] {p q : ℕ}
    (h : p + q = n) :
    ((TopCat.of M).singularCupPairing k h (o.fundamentalClassOver hn k)).Nondegenerate :=
  ⟨((TopCat.of M).injective_singularCapLinearMap_iff k h _).1
      (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h).1,
    ((TopCat.of M).separatingRight_singularCupPairing_iff k h (by omega) _).2
      (o.bijective_singularCapLinearMap_fundamentalClassOver hn k (by omega)).1⟩

include o hn in
variable (k) in
/-- *The middle cohomology of odd degree of a closed oriented manifold has even dimension.* For a
compact Hausdorff manifold {lean}`M` of dimension $`n = 2p` with a homological orientation,
{lean}`p` odd and a field {lean}`k` with $`2 \ne 0`, the cup pairing on $`H^p(M; k)` against
$`[M]_k` is alternating and nondegenerate, so $`\operatorname{finrank}_k H^p(M; k)` is even. For
$`n = 2` this is the evenness of the first Betti number of a closed oriented surface. In
characteristic two the cup pairing need not be alternating and this argument does not apply,
although the conclusion still holds there for an oriented manifold, by the integral universal
coefficient theorem. -/
theorem even_finrank_singularCohomology_of_odd [CompactSpace M] (h2 : (2 : k) ≠ 0) {p : ℕ}
    (hp : Odd p) (h : p + p = n) :
    Even (finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p)) :=
  (TopCat.of M).even_finrank_singularCohomology_of_injective_singularCapLinearMap k h2 hp h _
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h).1

include o hn in
variable (k) in
/-- *The middle homology of odd degree of a closed oriented manifold has even dimension.* For a
compact Hausdorff manifold {lean}`M` of dimension $`n = 2p` with a homological orientation,
{lean}`p` odd and a field {lean}`k` with $`2 \ne 0`, $`\operatorname{finrank}_k H_p(M; k)` is even.
For $`n = 2` this is the evenness of the first Betti number of a closed oriented surface. -/
theorem even_finrank_singularHomology_of_odd [CompactSpace M] (h2 : (2 : k) ≠ 0) {p : ℕ}
    (hp : Odd p) (h : p + p = n) :
    Even (finrank k
      (((singularHomologyFunctor (ModuleCat k) p).obj (𝟙_ (ModuleCat k))).obj (TopCat.of M))) :=
  (TopCat.of M).even_finrank_singularHomology_of_injective_singularCapLinearMap k h2 hp h _
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h).1

/-- *The fundamental class over a field is nonzero* on a nonempty compact oriented manifold: a
nonzero class of $`H^0(M; k)`, such as the constant function $`1`, pairs nontrivially with some
class against $`[M]_k` by Poincaré duality. -/
theorem fundamentalClassOver_ne_zero [CompactSpace M] [Nonempty M] (k : Type) [Field k] :
    o.fundamentalClassOver hn k ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := exists_singularCohomologyZeroEval_eq (X := TopCat.of M) (k := k)
    (fun _ ↦ 1) fun _ _ _ ↦ rfl
  have hu0 : u = 0 := (o.nondegenerate_singularCupPairing_fundamentalClassOver hn (k := k)
    (p := 0) (q := n) (by omega)).1 u fun β ↦ by rw [h0]; simp
  obtain ⟨x⟩ := ‹Nonempty M›
  simpa [hu0] using hu x

/-- *The fundamental class over a field is a fundamental class*: on a compact connected oriented
manifold, the image $`[M]_k` of the integral fundamental class generates the local homology
$`H_n(M, M \setminus \{x\}; k)` at every point {lean}`x`. -/
theorem isFundamentalClass_fundamentalClassOver [CompactSpace M] [ConnectedSpace M] (k : Type)
    [Field k] : IsFundamentalClass (o.fundamentalClassOver hn k) :=
  have : Nonempty M := ConnectedSpace.toNonempty
  (isFundamentalClass_iff_ne_zero hn _).2 (o.fundamentalClassOver_ne_zero hn k)

end Field

section Degree

variable {N F : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F N] {n : ℕ} (o : HomologicalOrientation M E n)
  (o' : HomologicalOrientation N F n) (hn : finrank ℝ E = n) (k : Type) [CommRing k]
  [CompactSpace M]

/-- *The degree formula for the Kronecker pairing*: for a map $`f : M \to N` of compact oriented
{lean}`n`-manifolds with {lean}`N` preconnected, a commutative ring {lean}`k` and a class
$`\alpha \in H^n(N; k)`,
$`\langle f^*\alpha, [M]_k \rangle = \deg f \cdot \langle \alpha, [N]_k \rangle`. -/
theorem singularKronecker_singularCohomologyMap_fundamentalClassOver_eq_degree_smul
    (hF : finrank ℝ F = n) [CompactSpace N] [PreconnectedSpace N] (f : C(M, N))
    (α : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) n) :
    ((TopCat.of M).singularKronecker k n (TopCat.singularCohomologyMap (TopCat.ofHom f) n α)).hom
        (o.fundamentalClassOver hn k) =
      o.degree o' hn f • ((TopCat.of N).singularKronecker k n α).hom
        (o'.fundamentalClassOver hF k) := by
  rw [TopCat.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    o.map_fundamentalClassOver_eq_degree_smul o' hn hF, map_zsmul]

/-- *The cup pairing under a map of degree $`d`*: for a map $`f : M \to N` of compact oriented
{lean}`n`-manifolds with {lean}`N` preconnected, a commutative ring {lean}`k` and classes
$`\alpha \in H^p(N; k)`, $`\beta \in H^q(N; k)` with $`p + q = n`,
$`\langle f^*\alpha \smile f^*\beta, [M]_k \rangle = \deg f \cdot \langle \alpha \smile \beta, [N]_k \rangle`.
-/
theorem singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul
    (hF : finrank ℝ F = n) [CompactSpace N] [PreconnectedSpace N] {p q : ℕ} (h : p + q = n)
    (f : C(M, N))
    (α : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p)
    (β : (TopCat.of N).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) q) :
    (TopCat.of M).singularCupPairing k h (o.fundamentalClassOver hn k)
        (TopCat.singularCohomologyMap (TopCat.ofHom f) p α)
        (TopCat.singularCohomologyMap (TopCat.ofHom f) q β) =
      o.degree o' hn f •
        (TopCat.of N).singularCupPairing k h (o'.fundamentalClassOver hF k) α β := by
  rw [TopCat.singularCupPairing_naturality, o.map_fundamentalClassOver_eq_degree_smul o' hn hF,
    TopCat.singularCupPairing_apply, TopCat.singularCupPairing_apply, map_zsmul]

/-- *A map of degree one preserves the middle cup pairing*: for a self-map {lean}`f` of degree one
of a compact connected oriented {lean}`n`-manifold, such as an orientation-preserving homeomorphism,
and $`p + p = n`, the pull-back $`f^*` on $`H^p(M; k)` is an isometry of the cup pairing
$`(\alpha, \beta) \mapsto \langle \alpha \smile \beta, [M]_k \rangle`. -/
theorem isIsometry_singularCohomologyMap_of_degree_eq_one [PreconnectedSpace M] {p : ℕ}
    (h : p + p = n) {f : C(M, M)} (hf : o.degree o hn f = 1) :
    BilinForm.IsIsometry ((TopCat.of M).singularCupPairing k h (o.fundamentalClassOver hn k))
      (TopCat.singularCohomologyMap (TopCat.ofHom f) p).hom :=
  BilinForm.isIsometry_iff.2 fun α β ↦ by
    simpa [hf] using o.singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul
      o hn k hn h f α β

end Degree

section Prod

/-! ### The fundamental class of a space homeomorphic to $`S^{d+1} \times M` -/

variable [CompactSpace M] [ConnectedSpace M] {n : ℕ} (o : HomologicalOrientation M E n)
  (hn : finrank ℝ E = n) {k : Type} [Field k] {d N : ℕ} {X E' : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' X] (oX : HomologicalOrientation X E' N) (hX : finrank ℝ E' = N)
  (e : X ≃ₜ TopCat.sphere.{0} (d + 1) × M) (h : d + 1 + n = N)

/-- *The fundamental class of a manifold homeomorphic to $`S^{d+1} \times M` over a field.* For a
compact connected oriented manifold {lean}`M` of dimension {lean}`n`, a homeomorphism
$`e : X \simeq_{t} S^{d+1} \times M` and any homological orientation of the manifold {lean}`X`, the
fundamental class $`[X]_k` over a field {lean}`k` is a nonzero multiple of the image under $`e^{-1}`
of the cross product $`[S^{d+1}] \times [M]_k`, read with coefficients {lean}`k` through
$`k \otimes k \cong k`. For {lean}`e` the identity,
$`[S^{d+1} \times M]_k = c ([S^{d+1}] \times [M]_k)` with $`c \ne 0`. -/
theorem exists_ne_zero_fundamentalClassOver_eq_smul_singularHomologyCross :
    ∃ c : k, c ≠ 0 ∧ oX.fundamentalClassOver hX k =
      c • ((singularHomologyFunctor (ModuleCat k) N).obj (𝟙_ (ModuleCat k))).map
        (TopCat.ofHom e.symm.toContinuousMap :
          TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M ⟶ TopCat.of X)
        (((singularHomologyFunctor (ModuleCat k) N).map
          (λ_ (𝟙_ (ModuleCat k))).hom).app (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M)
          (TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
            (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) (d + 1) n N h
            (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ
              o.fundamentalClassOver hn k))) := by
  subst h
  -- The cross product is a fundamental class of the product, and so is its image in `X`.
  have hcross : IsFundamentalClass (M := TopCat.sphere.{0} (d + 1) × M)
      ((TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
        (ModuleCat.of k k) (ModuleCat.of k k) (d + 1) n (d + 1 + n) rfl).hom
        (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ o.fundamentalClassOver hn k)) :=
    IsFundamentalClass.singularHomologyTopCatSphereGenerator_singularHomologyCross hn
      (o.isFundamentalClass_fundamentalClassOver hn k)
  have hz := ((isFundamentalClass_singularHomologyFunctor_map_app_iff (λ_ (𝟙_ (ModuleCat k)))
    _).2 hcross).map_homeomorph e.symm
  -- On the connected manifold `X`, every top class is a multiple of this fundamental class.
  have : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨c, hc, -⟩ := hz.existsUnique_eq_smul hX (oX.fundamentalClassOver hX k)
  have : Nonempty X := ConnectedSpace.toNonempty
  refine ⟨c, ?_, hc⟩
  rintro rfl
  exact oX.fundamentalClassOver_ne_zero hX k (hc.trans (zero_smul k _))

end Prod

section Signature

variable {k : Type} [Field k] [CompactSpace M] {d p : ℕ}
  (o : HomologicalOrientation M E (p + p + (d + 1))) (hn : finrank ℝ E = p + p + (d + 1))

/-- The cup pairing of $`H^{p+d+1}(M; k)` with $`H^p(M; k)` against $`[M]_k` separates the classes
of $`H^p(M; k)`. -/
private theorem injective_flip_singularCupPairing_fundamentalClassOver :
    Function.Injective ((TopCat.of M).singularCupPairing k (p := p + (d + 1)) (q := p)
      (by omega) (o.fundamentalClassOver hn k)).flip :=
  LinearMap.ker_eq_bot.1 (LinearMap.separatingRight_iff_flip_ker_eq_bot.1
    (o.nondegenerate_singularCupPairing_fundamentalClassOver hn (by omega)).2)

variable [LinearOrder k] [IsStrictOrderedRing k]

/-- *The positive index of inertia of the cup pairing on $`S^{d+1} \times M`*: for a compact
oriented manifold {lean}`M` of dimension $`2p + d + 1` with $`p + d + 1` even and an ordered field
{lean}`k` over which $`H^{p+d+1}(M; k)` and $`H^p(M; k)` are finite dimensional, the cup pairing on
$`H^{p+d+1}(S^{d+1} \times M; k)` against $`[S^{d+1}] \times [M]_k` has positive index of inertia
$`\dim H^p(M; k)`. For a closed oriented three-manifold $`Y` with finite-dimensional real
cohomology, $`k = \mathbb{R}`, $`d = 0` and $`p = 1`, this gives $`b_2^+ = b_1(Y)` for the real cup
pairing of $`S^1 \times Y` against $`[S^1] \times [Y]_{\mathbb{R}}`; against the fundamental class
of a manifold homeomorphic to $`S^1 \times Y` this is
{forward}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`.
-/
theorem sigPos_singularCupPairing_sphere_fundamentalClassOver (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega)
        (((singularHomologyFunctor (ModuleCat k) (p + p + (d + 1) + (d + 1))).map
          (λ_ (𝟙_ (ModuleCat k))).hom).app (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M)
          (TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
            (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) (d + 1) (p + p + (d + 1))
            (p + p + (d + 1) + (d + 1)) (by omega)
            (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ
              o.fundamentalClassOver hn k))))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  TopCat.sigPos_singularCupPairing_sphere_singularHomologyCross_of_injective_flip hn (by omega)
    hp _ (o.injective_flip_singularCupPairing_fundamentalClassOver hn)

/-- *The negative index of inertia of the cup pairing on $`S^{d+1} \times M`*: under the hypotheses
of {name}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_sphere_fundamentalClassOver`, the
cup pairing on $`H^{p+d+1}(S^{d+1} \times M; k)` against $`[S^{d+1}] \times [M]_k` has negative
index of inertia $`\dim H^p(M; k)`. For a closed oriented three-manifold $`Y` with
finite-dimensional real cohomology, $`k = \mathbb{R}`, $`d = 0` and $`p = 1`, this gives
$`b_2^- = b_1(Y)` for the real cup pairing of $`S^1 \times Y` against
$`[S^1] \times [Y]_{\mathbb{R}}`; against the fundamental class of a manifold homeomorphic to
$`S^1 \times Y` this is
{forward}`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph`.
-/
theorem sigNeg_singularCupPairing_sphere_fundamentalClassOver (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
        (q := p + (d + 1)) (by omega)
        (((singularHomologyFunctor (ModuleCat k) (p + p + (d + 1) + (d + 1))).map
          (λ_ (𝟙_ (ModuleCat k))).hom).app (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M)
          (TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
            (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) (d + 1) (p + p + (d + 1))
            (p + p + (d + 1) + (d + 1)) (by omega)
            (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ
              o.fundamentalClassOver hn k))))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) :=
  TopCat.sigNeg_singularCupPairing_sphere_singularHomologyCross_of_injective_flip hn (by omega)
    hp _ (o.injective_flip_singularCupPairing_fundamentalClassOver hn)

variable [ConnectedSpace M] {X E' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' X]
  (oX : HomologicalOrientation X E' (p + p + (d + 1) + (d + 1)))
  (hX : finrank ℝ E' = p + p + (d + 1) + (d + 1)) (e : X ≃ₜ TopCat.sphere.{0} (d + 1) × M)

omit [LinearOrder k] [IsStrictOrderedRing k] in
include e in
/-- The cup pairing against the fundamental class of a manifold {lean}`X` homeomorphic to
$`S^{d+1} \times M` is, as a quadratic form, equivalent to a nonzero multiple of the cup pairing on
$`S^{d+1} \times M` against $`[S^{d+1}] \times [M]_k`. -/
private theorem exists_ne_zero_equivalent_smul_singularCupPairing :
    ∃ c : k, c ≠ 0 ∧ (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of X).singularCupPairing k (p := p + (d + 1)) (q := p + (d + 1)) (by omega)
        (oX.fundamentalClassOver hX k))).Equivalent
      (c • LinearMap.BilinMap.toQuadraticMap
        ((TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M).singularCupPairing k (p := p + (d + 1))
          (q := p + (d + 1)) (by omega)
          (((singularHomologyFunctor (ModuleCat k) (p + p + (d + 1) + (d + 1))).map
            (λ_ (𝟙_ (ModuleCat k))).hom).app (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M)
            (TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
              (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) (d + 1) (p + p + (d + 1))
              (p + p + (d + 1) + (d + 1)) (by omega)
              (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ
                o.fundamentalClassOver hn k))))) := by
  obtain ⟨c, hc0, hc⟩ :=
    o.exists_ne_zero_fundamentalClassOver_eq_smul_singularHomologyCross hn (k := k) oX hX e
      (by omega)
  let g : TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M ≅ TopCat.of X := TopCat.isoOfHomeo e.symm
  -- The cross product `[Sᵈ⁺¹] × [M]_k`, with coefficients `k`.
  let z := (((singularHomologyFunctor (ModuleCat k) (p + p + (d + 1) + (d + 1))).map
      (λ_ (𝟙_ (ModuleCat k))).hom).app (TopCat.sphere.{0} (d + 1) ⊗ TopCat.of M)
      (TopCat.singularHomologyCross (TopCat.sphere.{0} (d + 1)) (TopCat.of M)
        (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k)) (d + 1) (p + p + (d + 1))
        (p + p + (d + 1) + (d + 1)) (by omega)
        (TauCeti.singularHomologyTopCatSphereGenerator k d ⊗ₜ o.fundamentalClassOver hn k)))
  -- The cup pairing against `[X]_k = c • e⁻¹_* z` is `c` times the cup pairing against `e⁻¹_* z`.
  have hQ : LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of X).singularCupPairing k (p := p + (d + 1)) (q := p + (d + 1)) (by omega)
        (oX.fundamentalClassOver hX k)) = c • LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of X).singularCupPairing k (p := p + (d + 1)) (q := p + (d + 1)) (by omega)
        ((((singularHomologyFunctor (ModuleCat k) (p + p + (d + 1) + (d + 1))).obj
          (𝟙_ (ModuleCat k))).map g.hom).hom z)) := by
    rw [hc]
    ext α
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, smul_apply,
      TopCat.singularCupPairing_apply, map_smul]
    -- `g.hom` is `e⁻¹` as a morphism of `TopCat`.
    rfl
  -- Pulling back along `e⁻¹` carries the cup pairing on `e⁻¹_* z` to the cup pairing on `z`.
  obtain ⟨f⟩ := TopCat.equivalent_toQuadraticMap_singularCupPairing_map k g
    (p := p + (d + 1)) (by omega) z
  refine ⟨c, hc0, ?_⟩
  rw [hQ]
  exact ⟨{ f.toLinearEquiv with
    map_app' := fun α ↦ by
      rw [smul_apply, smul_apply]
      exact congrArg (c • ·) (f.map_app α) }⟩

include o hn e in
/-- *The positive index of inertia of the intersection form of a manifold homeomorphic to
$`S^{d+1} \times M`.* For a compact connected oriented manifold {lean}`M` of dimension $`2p + d + 1`
with $`p + d + 1` even, an ordered field {lean}`k` over which $`H^{p+d+1}(M; k)` and $`H^p(M; k)`
are finite dimensional, a homeomorphism $`e : X \simeq_{t} S^{d+1} \times M` and any homological
orientation of the manifold {lean}`X`, the cup pairing on $`H^{p+d+1}(X; k)` against the fundamental
class $`[X]_k` has positive index of inertia $`\dim H^p(M; k)`. For a closed connected oriented
three-manifold $`Y` with finite-dimensional real cohomology, $`k = \mathbb{R}`, $`d = 0` and
$`p = 1`, this is $`b_2^+(X) = b_1(Y)` for any {lean}`X` homeomorphic to $`S^1 \times Y`, for either
orientation of {lean}`X`; for $`X = (\mathbb{R} / T\mathbb{Z}) \times Y` it is
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm")}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`.
-/
theorem sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of X).singularCupPairing k (p := p + (d + 1)) (q := p + (d + 1)) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) := by
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_equivalent_smul_singularCupPairing o hn (k := k) oX hX e
  rw [hc.sigPos_eq]
  rcases hc0.lt_or_gt with hneg | hpos
  · rw [QuadraticForm.sigPos_smul_of_neg _ hneg]
    exact o.sigNeg_singularCupPairing_sphere_fundamentalClassOver hn hp
  · rw [QuadraticForm.sigPos_smul_of_pos _ hpos]
    exact o.sigPos_singularCupPairing_sphere_fundamentalClassOver hn hp

include o hn e in
/-- *The negative index of inertia of the intersection form of a manifold homeomorphic to
$`S^{d+1} \times M`.* Under the hypotheses of
{name}`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`,
for a manifold {lean}`X` homeomorphic to $`S^{d+1} \times M`, the cup pairing on $`H^{p+d+1}(X; k)`
against $`[X]_k` has negative index of inertia $`\dim H^p(M; k)`. For a closed connected oriented
three-manifold $`Y` with finite-dimensional real cohomology, $`k = \mathbb{R}`, $`d = 0` and
$`p = 1`, this is $`b_2^-(X) = b_1(Y)` for any {lean}`X` homeomorphic to $`S^1 \times Y`. -/
theorem sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph (hp : Even (p + (d + 1)))
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) (p + (d + 1)))]
    [FiniteDimensional k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p)] :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((TopCat.of X).singularCupPairing k (p := p + (d + 1)) (q := p + (d + 1)) (by omega)
        (oX.fundamentalClassOver hX k))) =
      finrank k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p) := by
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_equivalent_smul_singularCupPairing o hn (k := k) oX hX e
  rw [hc.sigNeg_eq]
  rcases hc0.lt_or_gt with hneg | hpos
  · rw [QuadraticForm.sigNeg_smul_of_neg _ hneg]
    exact o.sigPos_singularCupPairing_sphere_fundamentalClassOver hn hp
  · rw [QuadraticForm.sigNeg_smul_of_pos _ hpos]
    exact o.sigNeg_singularCupPairing_sphere_fundamentalClassOver hn hp

end Signature

end TauCeti.HomologicalOrientation
