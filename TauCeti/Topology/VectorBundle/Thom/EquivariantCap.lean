/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.EquivariantCap
public import TauCeti.Topology.VectorBundle.Thom.Homology
import scripts.DocRoles

set_option doc.verso true

/-!
# The equivariant cap product with a Thom cocycle

Let a group $`G` act on a real vector bundle $`E \to B` of rank $`r`, on its total space, on the
complement $`E_0` of the zero section and on the base, compatibly with the inclusion
$`E_0 \subseteq E` and the projection $`\pi : E \longrightarrow B`, and let $`\varphi` be a relative
cocycle of degree $`r` of the Thom pair $`(E, E_0)` which, pulled back to $`E`, satisfies
$`\varphi(g \cdot c) = \chi(g) \varphi(c)` for a character $`\chi`, a monoid homomorphism from $`G`
to $`k^{\times}`. If the class of $`\varphi` is a Thom class, then the equivariant cap product with
$`\varphi`,

$`C(E, E_0; k) \longrightarrow (k_{\chi} \otimes C(B; k))[r]`,
$`x \mapsto \pm \pi_*(x \frown \varphi)`

({name}`TopPair.singularChainsRepCap`), is a quasi-isomorphism of complexes of representations of
$`G` ({forward}`TauCeti.quasiIso_singularChainsRepCap_thomPair`): forgetting the action, it is the
chain-level homology Thom isomorphism {name}`TauCeti.quasiIso_pushforwardCapChainMap_thomPair`.

This is the chain-level, equivariant form of the homology Thom isomorphism used to compute the
homology of a Thom pair with local coefficients from a covering. For the pull-back $`E'` of $`E` to
its orientation double cover $`B'`, with $`G = \mathbb{Z}^x` acting by the deck involution and
$`\chi` the sign character, the bundle $`E'` is oriented, and a cocycle representing its Thom class
which the deck involution negates is semi-invariant. When $`G` acts freely on the base, the twisted
chains of the base are projective representations
({name}`TauCeti.projective_tensorLeft_singularChainsRep_X`). If moreover the Thom pair maps to a
pair $`(Q, Q_0)` by quotient covering maps $`E \longrightarrow Q` and $`E_0 \longrightarrow Q_0`, as
for the pull-back to the orientation double cover, this quasi-isomorphism computes the homology of
$`(Q, Q_0)` with twisted coefficients
({name}`TopPair.twistedHomologyIsoHomologyCoinvariantsTensorObj`). If also the base maps to a space
$`Z` by a quotient covering map $`B \longrightarrow Z`, this is a Thom isomorphism of the quotient:
for every representation $`D` of $`G`,

$`H_{q + r}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})`,

where $`L_D` and $`L_{D \otimes k_{\chi}}` are the local systems associated to $`D` and to
$`D \otimes k_{\chi}` ({forward}`TauCeti.quotientTwistedHomologyThomIso`). For $`D` the trivial
representation $`k` this reads $`H_{q + r}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`
({forward}`TauCeti.quotientSingularHomologyThomIso`). For the pull-back to the orientation double
cover, $`(Q, Q_0)` is the Thom pair of the original bundle and $`Z` its base. In this
orientation-cover application ($`G = \mathbb{Z}^x`, $`\chi = \operatorname{sign}`) the coefficient
system $`L_{k_{\chi}}` is the one associated to the one-dimensional representation of
$`\operatorname{sign}`, while the orientation local system is associated to
the representation {name}`Rep.ofDistribMulAction` of $`\mathbb{Z}^\times` on $`k`
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Cover.SignRepresentation")}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`);
the identification of these two sign representations is not part of this file.

## Main results

* {forward}`TauCeti.quasiIso_singularChainsRepCap_thomPair`: the equivariant cap product with a
  semi-invariant cocycle representing a Thom class is a quasi-isomorphism.
* {forward}`TauCeti.quotientTwistedHomologyThomIso`: the Thom isomorphism of a quotient of the Thom
  pair, with coefficients in associated local systems.
* {forward}`TauCeti.quotientSingularHomologyThomIso`: its case of constant coefficients on the
  quotient, $`H_{q + r}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module MonoidalCategory

universe u

namespace TauCeti

variable {B : Type u} [TopologicalSpace B] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {k : Type u} [CommRing k] {G : Type u} [Group G]
  [MulAction G (thomPair F E).fst] [ContinuousConstSMul G (thomPair F E).fst]
  [MulAction G (thomPair F E).snd] [ContinuousConstSMul G (thomPair F E).snd]
  [MulAction G (TopCat.of B)] [ContinuousConstSMul G (TopCat.of B)]

/-- *The equivariant cap product with a Thom cocycle is a quasi-isomorphism.* Let {lean}`G` act on
the Thom pair $`(E, E_0)` of a real vector bundle of rank $`r` and on its base, compatibly with the
inclusion and the projection, and let {lean}`φ` be a relative cocycle of degree $`r` which, pulled
back to {lean}`E`, satisfies $`\varphi(g \cdot c) = \chi(g) \varphi(c)`
({name}`TopPair.IsSemiInvariantCocycle`). If the class of {lean}`φ` is a Thom class, then the
equivariant cap product $`C(E, E_0; k) \longrightarrow (k_{\chi} \otimes C(B; k))[r]` with {lean}`φ`
is a quasi-isomorphism of complexes of representations of {lean}`G`. -/
theorem quasiIso_singularChainsRepCap_thomPair
    (hP : ∀ (g : G) x, (thomPair F E).map (g • x) = g • (thomPair F E).map x)
    (hp₀ : ∀ (g : G) x, thomPairProj F E (g • x) = g • thomPairProj F E x) (χ : G →* kˣ)
    {φ : ((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles
      (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle χ φ)
    (hu : IsThomClass F E
      (((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
        (finrank ℝ F) φ)) :
    QuasiIso ((thomPair F E).singularChainsRepCap hp₀ χ hφ hP) :=
  (TopPair.quasiIso_singularChainsRepCap_iff _ hp₀ χ hφ hP).2
    (quasiIso_pushforwardCapChainMap_thomPair φ hu)

/-- *The Thom isomorphism of a quotient of an equivariant vector bundle.* Let {lean}`G` act on the
Thom pair $`(E, E_0)` of a real vector bundle of rank $`r` and on its base, compatibly with the
inclusion and the projection, let $`(E, E_0) \longrightarrow (Q, Q_0)` restrict to quotient covering
maps $`E \longrightarrow Q` and $`E_0 \longrightarrow Q_0` and let $`B \longrightarrow Z` be a
quotient covering map, all for the action of {lean}`G`. If a relative cocycle {lean}`φ` of degree
$`r`, semi-invariant for a character {lean}`χ : G →* kˣ`, represents a Thom class, then for every
representation {lean}`D` of {lean}`G`,
$`H_{q + r}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})`, where $`L_D` and
$`L_{D \otimes k_{\chi}}` are the local systems associated to {lean}`D` and to
$`D \otimes k_{\chi}`. -/
def quotientTwistedHomologyThomIso {P : TopPair.{u}} {ψ : thomPair F E ⟶ P}
    (hfst : IsQuotientCoveringMap (TopPair.Hom.fst ψ) G)
    (hsnd : IsQuotientCoveringMap (TopPair.Hom.snd ψ) G) {Z : TopCat.{u}} {p : TopCat.of B ⟶ Z}
    (hB : IsQuotientCoveringMap p G)
    (hP : ∀ (g : G) x, (thomPair F E).map (g • x) = g • (thomPair F E).map x)
    (hp₀ : ∀ (g : G) x, thomPairProj F E (g • x) = g • thomPairProj F E x) (χ : G →* kˣ)
    {φ : ((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles
      (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle χ φ)
    (hu : IsThomClass F E
      (((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
        (finrank ℝ F) φ))
    (D : Rep.{u} k G) (q : ℕ) :
    P.twistedHomology (hfst.associatedLocalSystem k D) (q + finrank ℝ F) ≅
      LocalCoefficientSystem.twistedHomology
        (hB.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI := quasiIso_singularChainsRepCap_thomPair hP hp₀ χ hφ hu
  TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hB χ D
    ((thomPair F E).singularChainsRepCap hp₀ χ hφ hP) q

/-- The isomorphism {name}`TauCeti.quotientTwistedHomologyThomIso` is
{name}`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso` for the equivariant cap product with the
Thom cocycle, which is a quasi-isomorphism by
{name}`TauCeti.quasiIso_singularChainsRepCap_thomPair`. -/
theorem quotientTwistedHomologyThomIso_def {P : TopPair.{u}} {ψ : thomPair F E ⟶ P}
    (hfst : IsQuotientCoveringMap (TopPair.Hom.fst ψ) G)
    (hsnd : IsQuotientCoveringMap (TopPair.Hom.snd ψ) G) {Z : TopCat.{u}} {p : TopCat.of B ⟶ Z}
    (hB : IsQuotientCoveringMap p G)
    (hP : ∀ (g : G) x, (thomPair F E).map (g • x) = g • (thomPair F E).map x)
    (hp₀ : ∀ (g : G) x, thomPairProj F E (g • x) = g • thomPairProj F E x) (χ : G →* kˣ)
    {φ : ((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles
      (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle χ φ)
    (hu : IsThomClass F E
      (((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
        (finrank ℝ F) φ))
    (D : Rep.{u} k G) (q : ℕ) :
    quotientTwistedHomologyThomIso hfst hsnd hB hP hp₀ χ hφ hu D q =
      haveI := quasiIso_singularChainsRepCap_thomPair hP hp₀ χ hφ hu
      TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hB χ D
        ((thomPair F E).singularChainsRepCap hp₀ χ hφ hP) q :=
  (rfl)

/-- *The Thom isomorphism of a quotient of an equivariant vector bundle, with constant coefficients
upstairs.* Under the hypotheses of {name}`TauCeti.quotientTwistedHomologyThomIso`,
$`H_{q + r}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`, where $`L_{k_{\chi}}` is the local system
associated to the one-dimensional representation of {lean}`χ`. -/
def quotientSingularHomologyThomIso {P : TopPair.{u}} {ψ : thomPair F E ⟶ P}
    (hfst : IsQuotientCoveringMap (TopPair.Hom.fst ψ) G)
    (hsnd : IsQuotientCoveringMap (TopPair.Hom.snd ψ) G) {Z : TopCat.{u}} {p : TopCat.of B ⟶ Z}
    (hB : IsQuotientCoveringMap p G)
    (hP : ∀ (g : G) x, (thomPair F E).map (g • x) = g • (thomPair F E).map x)
    (hp₀ : ∀ (g : G) x, thomPairProj F E (g • x) = g • thomPairProj F E x) (χ : G →* kˣ)
    {φ : ((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles
      (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle χ φ)
    (hu : IsThomClass F E
      (((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
        (finrank ℝ F) φ))
    (q : ℕ) :
    P.singularHomology (ModuleCat.of k k) (q + finrank ℝ F) ≅
      LocalCoefficientSystem.twistedHomology
        (hB.associatedLocalSystem k (Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI := quasiIso_singularChainsRepCap_thomPair hP hp₀ χ hφ hu
  TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hB χ
    ((thomPair F E).singularChainsRepCap hp₀ χ hφ hP) q

/-- The isomorphism {name}`TauCeti.quotientSingularHomologyThomIso` is
{name}`TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso` for the equivariant cap product with
the Thom cocycle, which is a quasi-isomorphism by
{name}`TauCeti.quasiIso_singularChainsRepCap_thomPair`. -/
theorem quotientSingularHomologyThomIso_def {P : TopPair.{u}} {ψ : thomPair F E ⟶ P}
    (hfst : IsQuotientCoveringMap (TopPair.Hom.fst ψ) G)
    (hsnd : IsQuotientCoveringMap (TopPair.Hom.snd ψ) G) {Z : TopCat.{u}} {p : TopCat.of B ⟶ Z}
    (hB : IsQuotientCoveringMap p G)
    (hP : ∀ (g : G) x, (thomPair F E).map (g • x) = g • (thomPair F E).map x)
    (hp₀ : ∀ (g : G) x, thomPairProj F E (g • x) = g • thomPairProj F E x) (χ : G →* kˣ)
    {φ : ((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles
      (finrank ℝ F)}
    (hφ : TopPair.IsSemiInvariantCocycle χ φ)
    (hu : IsThomClass F E
      (((thomPair F E).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ
        (finrank ℝ F) φ))
    (q : ℕ) :
    quotientSingularHomologyThomIso hfst hsnd hB hP hp₀ χ hφ hu q =
      haveI := quasiIso_singularChainsRepCap_thomPair hP hp₀ χ hφ hu
      TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hB χ
        ((thomPair F E).singularChainsRepCap hp₀ χ hφ hP) q :=
  (rfl)

end TauCeti
