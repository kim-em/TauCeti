/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalSystem
public import TauCeti.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.TopCat.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# The local system of fibre cohomology of a Serre fibration

Let $`p : E \to B` be a Serre fibration ({name}`TauCeti.TopCat.serreFibrations`). For a path
$`\gamma` from $`b_0` to $`b_1` in $`B`, the base change
$`\gamma^*E = \{(t, e) \mid \gamma(t) = p(e)\}` of $`p` along $`\gamma` is a Serre fibration over
the interval, and the inclusions of the fibres over $`b_0` and $`b_1` into $`\gamma\cdot E` are weak
homotopy equivalences. They induce isomorphisms on singular cohomology, and the *transport* along
$`\gamma` ({forward}`TauCeti.TopCat.fiberCohomologyTransport`) is the composite

$`H^n(p^{-1}(b_0); M) \cong H^n(\gamma^*E; M) \cong H^n(p^{-1}(b_1); M)`

of the inverse of the restriction to the fibre over $`b_0` with the restriction to the fibre over
$`b_1`. It depends only on the homotopy class of $`\gamma` relative to its end points, sends
constant paths to identities and concatenations to composites, so $`b \mapsto H^n(p^{-1}(b); M)` is
a local coefficient system on $`B` ({forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystem`), the
local system of fibre cohomology of $`p`. With path transport as its monodromy, it is the
coefficient system of the second page $`E_2^{s,t} = H^s(B; H^t(F; M))` of the cohomological Serre
spectral sequence of $`p`. This is the cohomological counterpart of the local system of fibre
homology
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem")}`TauCeti.TopCat.serreFiberLocalSystem`,
with the same construction: the fibre inclusions are now inverted on the source side of the
transport rather than on its target side.

As for homology, everything is a special case of transport over an arbitrary contractible parameter
space $`K` ({forward}`TauCeti.TopCat.pullbackFiberCohomologyTransport`): for a map $`g : K \to B`
and points $`t_0, t_1` of $`K`, the inclusions of the fibres over $`g t_0` and $`g t_1` into the
base change of $`p` along $`g` induce isomorphisms on cohomology, which compose to a map between the
cohomology of the two fibres. This transport is transitive, natural in maps of parameter spaces over
$`B` and in maps of fibrations, and trivial along paths in $`K` on which $`g` is constant. Homotopy
invariance follows by taking for $`K` the square, on which a homotopy of paths is defined.

A map of Serre fibrations, that is, a commutative square from $`p` to $`p'` over $`g : B \to B'`,
maps the pullback along $`g` of the local system of fibre cohomology of $`p'` to that of $`p`,
acting on the fibres by restriction along the maps of fibres
({forward}`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`); this is contravariant, where
the corresponding map of fibre homology is covariant. It is an isomorphism when the maps of fibres
are weak homotopy equivalences, as for the base change of a Serre fibration. A linear map of value
modules $`M \longrightarrow M'`, acting on cochains by postcomposition, likewise maps the local
system of fibre cohomology with values in $`M` to that with values in $`M'`
({forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapCoeff`).

When $`p` has a lifting function $`\Lambda`, so that it is a Hurewicz fibration with a transport map
$`\operatorname{transport}_{\Lambda}(\gamma)` between its fibres, the transport on cohomology along
$`\gamma` is inverse to the restriction along $`\operatorname{transport}_{\Lambda}(\gamma)`
({forward}`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport` and
{forward}`TauCeti.TopCat.singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport`).

## Main definitions

* {forward}`TauCeti.TopCat.pullbackFiberCohomologyTransport`: transport on cohomology over a
  contractible parameter space.
* {forward}`TauCeti.TopCat.fiberCohomologyTransport`: transport on cohomology along a path.
* {forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystem`: the local system
  $`b \mapsto H^n(p^{-1}(b); M)`.
* {forward}`CategoryTheory.CommSq.serreFiberCohomologyLocalSystemMap`: the morphism of local systems
  induced by a map of Serre fibrations.
* {forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystemMapCoeff`: the morphism of local systems
  induced by a map of value modules.
* {forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`: the local system of fibre
  cohomology of a base change of $`p` along $`g` is the pullback along $`g` of that of $`p`.
* {forward}`TauCeti.TopCat.serreFiberCohomologyLocalSystemOn`: its restriction to a subspace of
  $`B`.

## Main results

* {forward}`TauCeti.TopCat.fiberCohomologyTransport_congr`,
  {forward}`TauCeti.TopCat.fiberCohomologyTransport_refl`,
  {forward}`TauCeti.TopCat.fiberCohomologyTransport_trans`: transport is invariant under homotopy
  and functorial.
* {forward}`TauCeti.TopCat.fiberCohomologyTransport_symm_comp`,
  {forward}`TauCeti.TopCat.fiberCohomologyTransport_comp_symm`: transport along the reverse of a
  path is inverse to transport along it.
* {forward}`TauCeti.TopCat.singularCohomologyMap_inclusion_comp_fiberCohomologyTransport`: the
  restrictions to the fibres of a class over a subset $`S` of $`B` are carried to one another by
  transport along every path in $`S`.
* {forward}`TauCeti.TopCat.fiberCohomologyTransport_naturality`: transport is natural in maps of
  Serre fibrations.
* {forward}`TauCeti.TopCat.fiberCohomologyTransport_naturality_coeff`: transport is natural in the
  value module.
* {forward}`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport`,
  {forward}`TauCeti.TopCat.singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport`: for
  a fibration with a lifting function, transport on cohomology is inverse to the restriction along
  the transport map.
* {forward}`CategoryTheory.CommSq.isIso_serreFiberCohomologyLocalSystemMap`: a map of Serre
  fibrations which is a weak homotopy equivalence on every fibre induces an isomorphism of local
  systems of fibre cohomology.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology unitInterval

universe w w' u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B}

/-! ### Fibre inclusions into a base change -/

section Pullback

variable {K : TopCat.{u}}

variable (hp : serreFibrations p)
include hp

variable {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)

/-- Over a contractible base, the fibre inclusions into a base change of a Serre fibration induce
isomorphisms on singular cohomology, for any chain coefficients and values in any module. -/
theorem isIso_singularCohomologyMap_pullbackFiberι [ContractibleSpace K]
    (g : K ⟶ B) {t : K} {b : B} (h : g t = b) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (p.pullbackFiberι g h) n) :=
  (isWeakHomotopyEquivalence_pullbackFiberι hp g h).isIso_singularCohomologyMap R k M n

/-- *Transport on cohomology over a contractible parameter space.* For a Serre fibration {lean}`p`,
a map $`g : K \longrightarrow B` from a contractible space and points $`t_0, t_1` of {lean}`K` over
$`b_0, b_1`, the map $`H^n(p^{-1}(b_0); M) \to H^n(p^{-1}(b_1); M)` given by the inverse of the
restriction to the fibre over {lean}`b₀` from the base change of {lean}`p` along {lean}`g`, at
{lean}`t₀`, followed by the restriction to the fibre over {lean}`b₁`, at {lean}`t₁`. -/
def pullbackFiberCohomologyTransport [ContractibleSpace K] (g : K ⟶ B)
    {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n :=
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  inv (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n) ≫
    _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n

variable [ContractibleSpace K]

/-- The restriction to the fibre at the starting point, followed by transport, is the restriction
to the fibre at the end point. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport (g : K ⟶ B)
    {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n ≫
        pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ =
      _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  simp [pullbackFiberCohomologyTransport]

/-- *Characterization of transport.* Transport is the unique map which, preceded by the
restriction to the fibre at the starting point, is the restriction to the fibre at the end point. -/
theorem eq_pullbackFiberCohomologyTransport_iff (g : K ⟶ B) {t₀ t₁ : K}
    {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁)
    (f : (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n) :
    f = pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ↔
      _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n ≫ f =
        _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₁) n := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n),
    singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

/-- Transport from a point to itself is the identity. -/
@[simp]
theorem pullbackFiberCohomologyTransport_self (g : K ⟶ B) {t : K} {b : B} (h : g t = b) :
    pullbackFiberCohomologyTransport hp R k M n g h h = 𝟙 _ :=
  ((eq_pullbackFiberCohomologyTransport_iff hp R k M n g h h _).2 (Category.comp_id _)).symm

/-- *Transport is transitive.* -/
@[reassoc (attr := simp)]
theorem pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport (g : K ⟶ B)
    {t₀ t₁ t₂ : K} {b₀ b₁ b₂ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) (h₂ : g t₂ = b₂) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ≫
        pullbackFiberCohomologyTransport hp R k M n g h₁ h₂ =
      pullbackFiberCohomologyTransport hp R k M n g h₀ h₂ :=
  (eq_pullbackFiberCohomologyTransport_iff hp R k M n g h₀ h₂ _).2 (by simp)

/-- *Transport along a path on which the map to {lean}`B` is constant is the identity.* If {lean}`γ`
is a path from {lean}`t₀` to {lean}`t₁` in {lean}`K` which {lean}`g` maps to the point {lean}`b`,
then transport from {lean}`t₀` to {lean}`t₁` is the identity of the cohomology of the fibre over
{lean}`b`: the fibre inclusions at {lean}`t₀` and {lean}`t₁` are homotopic through the fibre
inclusions at the points of {lean}`γ`. -/
theorem pullbackFiberCohomologyTransport_eq_id (g : K ⟶ B) {t₀ t₁ : K} {b : B}
    (γ : Path t₀ t₁) (hγ : ∀ s, g (γ s) = b) (h₀ : g t₀ = b) (h₁ : g t₁ = b) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ = 𝟙 _ := by
  refine ((eq_pullbackFiberCohomologyTransport_iff hp R k M n g h₀ h₁ _).2 ?_).symm
  rw [Category.comp_id]
  exact (p.pullbackFiberιHomotopy g γ hγ h₀ h₁).congr_singularCohomologyMap R k M n

/-- *Transport is natural in maps of Serre fibrations.* For a commutative square from {lean}`p` to
{lean}`p'` over $`g_B : B \longrightarrow B'`, and a map $`\varphi : K \longrightarrow K'` of
contractible parameter spaces compatible with $`g : K \longrightarrow B` and
$`g' : K' \longrightarrow B'`, transport along {lean}`g'` followed by the restriction along the map
of fibres over {lean}`b₁` is the restriction along the map of fibres over {lean}`b₀` followed by
transport along {lean}`g`. -/
@[reassoc]
theorem pullbackFiberCohomologyTransport_naturality {E' B' K' : TopCat.{u}} {p' : E' ⟶ B'}
    [ContractibleSpace K'] {f : E ⟶ E'} {g_B : B ⟶ B'} (sq : CommSq f p p' g_B)
    (hp' : serreFibrations p') (g : K ⟶ B) (g' : K' ⟶ B') (φ : K ⟶ K')
    (hφ : φ ≫ g' = g ≫ g_B) {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁)
    (h₀' : g' (φ t₀) = g_B b₀) (h₁' : g' (φ t₁) = g_B b₁) :
    pullbackFiberCohomologyTransport hp' R k M n g' h₀' h₁' ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁) n =
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀) n ≫
        pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp' R k M n g' h₀'
  -- On a fibre, restriction from the base change of `p'` along the map of fibres is restriction
  -- along the map of base changes, followed by restriction to the fibre of the base change of `p`.
  have hm {t : K} {b : B} (h : g t = b) (h' : g' (φ t) = g_B b) :
      _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
          (p'.pullbackFiberι g' h') n ≫ _root_.TopCat.singularCohomologyMap (sq.fiberMap b) n =
        _root_.TopCat.singularCohomologyMap (sq.pullbackMapOfCompEq φ hφ) n ≫
          _root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h) n := by
    rw [← _root_.TopCat.singularCohomologyMap_comp, ← _root_.TopCat.singularCohomologyMap_comp,
      sq.pullbackFiberι_comp_pullbackMapOfCompEq]
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p'.pullbackFiberι g' h₀') n)]
  simp only [singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport_assoc,
    hm h₁ h₁', reassoc_of% (hm h₀ h₀'),
    singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

/-- *Transport is natural in maps of parameter spaces.* If $`\varphi : K' \longrightarrow K` lies
over {lean}`B`, that is $`\varphi \gg g = g'`, transport along {lean}`g'` from {lean}`t₀` to
{lean}`t₁` is transport along {lean}`g` from {lean}`φ t₀` to {lean}`φ t₁`, here written {lean}`t₀'`
and {lean}`t₁'`. -/
theorem pullbackFiberCohomologyTransport_comp_left {K' : TopCat.{u}} [ContractibleSpace K']
    (g : K ⟶ B) (g' : K' ⟶ B) (φ : K' ⟶ K) (hφ : φ ≫ g = g')
    {t₀ t₁ : K'} {t₀' t₁' : K} (ht₀ : φ t₀ = t₀') (ht₁ : φ t₁ = t₁') {b₀ b₁ : B}
    (h₀ : g' t₀ = b₀) (h₁ : g' t₁ = b₁) (h₀' : g t₀' = b₀) (h₁' : g t₁' = b₁) :
    pullbackFiberCohomologyTransport hp R k M n g' h₀ h₁ =
      pullbackFiberCohomologyTransport hp R k M n g h₀' h₁' := by
  subst hφ ht₀ ht₁
  -- This is naturality for the identity map of `p`.
  simpa using (pullbackFiberCohomologyTransport_naturality hp R k M n
    (CommSq.mk (by simp : 𝟙 E ≫ p = p ≫ 𝟙 B)) hp (φ ≫ g) g φ (Category.comp_id _).symm
    h₀ h₁ h₀' h₁').symm

instance isIso_pullbackFiberCohomologyTransport (g : K ⟶ B) {t₀ t₁ : K} {b₀ b₁ : B}
    (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    IsIso (pullbackFiberCohomologyTransport hp R k M n g h₀ h₁) := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₁
  unfold pullbackFiberCohomologyTransport
  infer_instance

/-- *Transport is natural in the value module.* Transport commutes with the maps induced on
cohomology by a linear map $`\psi : M \longrightarrow M'` of value modules, which postcompose
cochains with {lean}`ψ`. -/
@[reassoc]
theorem pullbackFiberCohomologyTransport_naturality_coeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (g : K ⟶ B) {t₀ t₁ : K} {b₀ b₁ : B} (h₀ : g t₀ = b₀) (h₁ : g t₁ = b₁) :
    pullbackFiberCohomologyTransport hp R k M n g h₀ h₁ ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₁)).chainComplex R).linearYonedaObjMap k ψ) n =
      HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₀)).chainComplex R).linearYonedaObjMap k ψ) n ≫
        pullbackFiberCohomologyTransport hp R k M' n g h₀ h₁ := by
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n g h₀
  -- Restriction along any map commutes with the coefficient map: on cochains, the first is
  -- precomposition and the second is postcomposition.
  have hψ {X Y : _root_.TopCat.{u}} (f : X ⟶ Y) :
      _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n ≫
          HomologicalComplex.homologyMap
            (((_root_.TopCat.toSSet.obj X).chainComplex R).linearYonedaObjMap k ψ) n =
        HomologicalComplex.homologyMap
            (((_root_.TopCat.toSSet.obj Y).chainComplex R).linearYonedaObjMap k ψ) n ≫
          _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M') f n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k _ ψ).symm
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap (p.pullbackFiberι g h₀) n)]
  simp only [singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport_assoc,
    hψ, reassoc_of% hψ, singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport]

end Pullback

/-! ### Transport along paths -/

section Path

variable {b₀ b₁ b₂ : B}

variable (hp : serreFibrations p) {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w')
  [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)
include hp

/-- *Transport on fibre cohomology along a path.* For a Serre fibration {lean}`p` and a path
{lean}`γ` from {lean}`b₀` to {lean}`b₁`, the inverse of the isomorphism
$`H^n(\gamma^*E; M) \cong H^n(p^{-1}(b_0); M)` induced by the inclusion of the fibre over {lean}`b₀`
into the base change $`\gamma\cdot E` of {lean}`p` along {lean}`γ`, followed by the isomorphism
$`H^n(\gamma^*E; M) \cong H^n(p^{-1}(b_1); M)` induced by the inclusion of the fibre over
{lean}`b₁`. -/
def fiberCohomologyTransport (γ : Path b₀ b₁) :
    (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n :=
  pullbackFiberCohomologyTransport hp R k M n (TopCat.pathEquiv.symm γ).hom (t₀ := 0) (t₁ := 1)
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁

/-- Transport along a path is transport over the interval, along the path seen as a map from
{name}`TopCat.I`, from $`0` to $`1`. -/
lemma fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ =
      pullbackFiberCohomologyTransport hp R k M n (TopCat.pathEquiv.symm γ).hom (t₀ := 0)
        (t₁ := 1) (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ :=
  (rfl)

/-- *Characterization of transport along a path.* The restriction from $`\gamma\cdot E` to the fibre
over {lean}`b₀`, followed by transport along {lean}`γ`, is the restriction to the fibre over
{lean}`b₁`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport (γ : Path b₀ b₁) :
    _root_.TopCat.singularCohomologyMap
        (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀)
        n ≫ fiberCohomologyTransport hp R k M n γ =
      _root_.TopCat.singularCohomologyMap
        (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1) (TopCat.pathEquiv.symm γ).hom₁)
        n :=
  singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport hp R k M n _ _ _

/-- Transport along {lean}`γ` is the unique map which, preceded by the restriction from
$`\gamma\cdot E` to the fibre over {lean}`b₀`, is the restriction to the fibre over {lean}`b₁`. -/
theorem eq_fiberCohomologyTransport_iff (γ : Path b₀ b₁)
    (f : (p.fiber b₀).singularCohomology R k M n ⟶ (p.fiber b₁).singularCohomology R k M n) :
    f = fiberCohomologyTransport hp R k M n γ ↔
      _root_.TopCat.singularCohomologyMap
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀)
          n ≫ f =
        _root_.TopCat.singularCohomologyMap
          (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 1) (TopCat.pathEquiv.symm γ).hom₁)
          n :=
  eq_pullbackFiberCohomologyTransport_iff hp R k M n _ _ _ f

instance isIso_fiberCohomologyTransport (γ : Path b₀ b₁) :
    IsIso (fiberCohomologyTransport hp R k M n γ) := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  infer_instance

/-- *Transport along the image of a path in a contractible space.* For $`g : K \longrightarrow B`
with {lean}`K` contractible and a path {lean}`ε` from {lean}`t₀` to {lean}`t₁` in {lean}`K`,
transport along the image of {lean}`ε` under {lean}`g` is transport over {lean}`K` from {lean}`t₀`
to {lean}`t₁`. -/
theorem fiberCohomologyTransport_map_eq_pullbackFiberCohomologyTransport {K : TopCat.{u}}
    [ContractibleSpace K] (g : K ⟶ B) {t₀ t₁ : K} (ε : Path t₀ t₁) :
    fiberCohomologyTransport hp R k M n (ε.map g.hom.continuous) =
      pullbackFiberCohomologyTransport hp R k M n g (rfl : g t₀ = g t₀) (rfl : g t₁ = g t₁) := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_comp_left hp R k M n g _ (TopCat.pathEquiv.symm ε).hom
    (TopCat.pathEquiv_symm_map_hom ε g).symm (TopCat.pathEquiv.symm ε).hom₀
    (TopCat.pathEquiv.symm ε).hom₁ _ _ _ _

/-- *Transport along a path is natural in the value module.* -/
@[reassoc]
theorem fiberCohomologyTransport_naturality_coeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₁)).chainComplex R).linearYonedaObjMap k ψ) n =
      HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b₀)).chainComplex R).linearYonedaObjMap k ψ) n ≫
        fiberCohomologyTransport hp R k M' n γ :=
  pullbackFiberCohomologyTransport_naturality_coeff hp R k M n ψ _ _ _

/-- *Transport along a constant path is the identity.* -/
@[simp]
theorem fiberCohomologyTransport_refl (b : B) :
    fiberCohomologyTransport hp R k M n (Path.refl b) = 𝟙 _ := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_eq_id hp R k M n
    (TopCat.pathEquiv.symm (Path.refl b)).hom (b := b)
    (TopCat.pathEquiv ⟨𝟙 _, rfl, rfl⟩)
    (fun _ ↦ by rw [TopCat.pathEquiv_symm_hom_apply, Path.refl_apply]) (by simp) (by simp)

/-- *Transport is invariant under homotopy of paths* relative to their end points. -/
theorem fiberCohomologyTransport_congr {γ γ' : Path b₀ b₁} (h : γ.Homotopic γ') :
    fiberCohomologyTransport hp R k M n γ = fiberCohomologyTransport hp R k M n γ' := by
  obtain ⟨F⟩ := h
  -- Transport over the square on which `F` is defined: transport along `γ` and `γ'` is transport
  -- along its left and right edges, and transport along its bottom and top edges, on which `F` is
  -- constant, is the identity.
  have hl : fiberCohomologyTransport hp R k M n γ =
      pullbackFiberCohomologyTransport hp R k M n F.squareHom (F.squareHom_apply_source 0)
        (F.squareHom_apply_target 0) :=
    pullbackFiberCohomologyTransport_comp_left hp R k M n F.squareHom _ (TopCat.squareVertical 0)
      (by simp) (TopCat.squareVertical_apply_zero 0) (TopCat.squareVertical_apply_one 0) _ _ _ _
  have hr : fiberCohomologyTransport hp R k M n γ' =
      pullbackFiberCohomologyTransport hp R k M n F.squareHom (F.squareHom_apply_source 1)
        (F.squareHom_apply_target 1) :=
    pullbackFiberCohomologyTransport_comp_left hp R k M n F.squareHom _ (TopCat.squareVertical 1)
      (by simp) (TopCat.squareVertical_apply_zero 1) (TopCat.squareVertical_apply_one 1) _ _ _ _
  have hb := pullbackFiberCohomologyTransport_eq_id hp R k M n F.squareHom
    (TopCat.squareHorizontal 0) (fun s ↦ by simpa using F.squareHom_apply_source s)
    (F.squareHom_apply_source 0) (F.squareHom_apply_source 1)
  have ht := pullbackFiberCohomologyTransport_eq_id hp R k M n F.squareHom
    (TopCat.squareHorizontal 1) (fun s ↦ by simpa using F.squareHom_apply_target s)
    (F.squareHom_apply_target 0) (F.squareHom_apply_target 1)
  rw [hl, hr, ← Category.comp_id
      (pullbackFiberCohomologyTransport hp R k M n F.squareHom _ (F.squareHom_apply_target 0)),
    ← ht, pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport,
    ← pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport hp R k M n
      F.squareHom _ (F.squareHom_apply_source 1), hb, Category.id_comp]

/-- *Transport along a concatenation is the composite of the transports.* -/
@[simp]
theorem fiberCohomologyTransport_trans (γ : Path b₀ b₁) (δ : Path b₁ b₂) :
    fiberCohomologyTransport hp R k M n (γ.trans δ) =
      fiberCohomologyTransport hp R k M n γ ≫ fiberCohomologyTransport hp R k M n δ := by
  -- Transport over the interval along `γ.trans δ` passes through the midpoint, and its two halves
  -- are transport along `γ` and along `δ`.
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport,
    ← pullbackFiberCohomologyTransport_comp_pullbackFiberCohomologyTransport hp R k M n _ _
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberCohomologyTransport_comp_left hp R k M n _ _ TopCat.I.firstHalf
      (TopCat.firstHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.firstHalf_zero TopCat.I.firstHalf_one (TopCat.pathEquiv.symm γ).hom₀
      (TopCat.pathEquiv.symm γ).hom₁
      (TopCat.pathEquiv.symm (γ.trans δ)).hom₀ (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ),
    pullbackFiberCohomologyTransport_comp_left hp R k M n _ _ TopCat.I.secondHalf
      (TopCat.secondHalf_comp_pathEquiv_symm_trans_hom γ δ)
      TopCat.I.secondHalf_zero TopCat.I.secondHalf_one (TopCat.pathEquiv.symm δ).hom₀
      (TopCat.pathEquiv.symm δ).hom₁
      (TopCat.pathEquiv_symm_trans_hom_midpoint γ δ) (TopCat.pathEquiv.symm (γ.trans δ)).hom₁]

/-- Transport back along the reverse of a path, followed by transport along the path, is the
identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_symm_comp (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ.symm ≫ fiberCohomologyTransport hp R k M n γ = 𝟙 _ := by
  rw [← fiberCohomologyTransport_trans,
    ← fiberCohomologyTransport_congr hp R k M n ⟨Path.Homotopy.reflSymmTrans γ⟩,
    fiberCohomologyTransport_refl]

/-- Transport along a path, followed by transport back along its reverse, is the identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_comp_symm (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫ fiberCohomologyTransport hp R k M n γ.symm = 𝟙 _ := by
  simpa using fiberCohomologyTransport_symm_comp hp R k M n γ.symm

/-- *Transport along a path is natural in maps of Serre fibrations.* For a commutative square from
{lean}`p` to {lean}`p'` over $`g : B \longrightarrow B'`, transport along the image of {lean}`γ`
under {lean}`g` followed by the restriction along the map of fibres over {lean}`b₁` is the
restriction along the map of fibres over {lean}`b₀` followed by transport along {lean}`γ`. -/
@[reassoc]
theorem fiberCohomologyTransport_naturality {E' B' : TopCat.{u}} {p' : E' ⟶ B'} {f : E ⟶ E'}
    {g : B ⟶ B'} (sq : CommSq f p p' g) (hp' : serreFibrations p') (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp' R k M n (γ.map g.hom.continuous) ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁) n =
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀) n ≫
        fiberCohomologyTransport hp R k M n γ :=
  pullbackFiberCohomologyTransport_naturality hp R k M n sq hp' (TopCat.pathEquiv.symm γ).hom
    (TopCat.pathEquiv.symm (γ.map g.hom.continuous)).hom (𝟙 _)
    (by rw [Category.id_comp, TopCat.pathEquiv_symm_map_hom])
    (TopCat.pathEquiv.symm γ).hom₀ (TopCat.pathEquiv.symm γ).hom₁ (by simp) (by simp)

/-- *The local system of fibre cohomology of a Serre fibration* $`b \mapsto H^n(p^{-1}(b); M)`, with
singular cohomology with chain coefficients {lean}`R` and values in a module {lean}`M`. The class of
a path acts by transport along it ({name}`TauCeti.TopCat.fiberCohomologyTransport`). -/
def serreFiberCohomologyLocalSystem : LocalCoefficientSystem.{w', u, u} k B where
  obj b := (p.fiber b.as).singularCohomology R k M n
  map {b₀ b₁} := Quotient.lift (fun γ ↦ fiberCohomologyTransport hp R k M n γ)
    (fun _ _ h ↦ fiberCohomologyTransport_congr hp R k M n h)
  -- The identity of the fundamental groupoid is the class of the constant path
  -- (`FundamentalGroupoid.id_eq_path_refl`).
  map_id b := fiberCohomologyTransport_refl hp R k M n b.as
  -- Composition in the fundamental groupoid is the class of the concatenation
  -- (`FundamentalGroupoid.comp_eq`), on which `Quotient.lift` evaluates by definition.
  map_comp f g := by
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    induction g using Path.Homotopic.Quotient.ind with | mk δ =>
    exact fiberCohomologyTransport_trans hp R k M n γ δ

/-- The value of the local system of fibre cohomology at a point is the cohomology of the fibre
over it. -/
def serreFiberCohomologyLocalSystemObjIso (b : FundamentalGroupoid B) :
    (serreFiberCohomologyLocalSystem hp R k M n).obj b ≅
      (p.fiber b.as).singularCohomology R k M n :=
  Iso.refl _

/-- The local system of fibre cohomology sends the class of a path to transport along it. -/
@[simp]
theorem serreFiberCohomologyLocalSystem_map_mk {b₀ b₁ : FundamentalGroupoid B}
    (γ : Path b₀.as b₁.as) :
    (serreFiberCohomologyLocalSystem hp R k M n).map (Path.Homotopic.Quotient.mk γ) =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b₀).hom ≫
        fiberCohomologyTransport hp R k M n γ ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₁).inv := by
  simp only [serreFiberCohomologyLocalSystemObjIso, Iso.refl_hom, Iso.refl_inv]
  -- `Quotient.lift` evaluates on the class of a path by definition.
  rfl

/-- *Functoriality of the local system of fibre cohomology in the value module.* A linear map
$`\psi : M \longrightarrow M'` of value modules induces a morphism of local systems of fibre
cohomology, acting on the fibre over each point by the map induced on cohomology by {lean}`ψ`. -/
def serreFiberCohomologyLocalSystemMapCoeff {M' : ModuleCat.{u} A} (ψ : M ⟶ M') :
    serreFiberCohomologyLocalSystem hp R k M n ⟶ serreFiberCohomologyLocalSystem hp R k M' n where
  app b := (serreFiberCohomologyLocalSystemObjIso hp R k M n b).hom ≫
    HomologicalComplex.homologyMap
      (((_root_.TopCat.toSSet.obj (p.fiber b.as)).chainComplex R).linearYonedaObjMap k ψ) n ≫
      (serreFiberCohomologyLocalSystemObjIso hp R k M' n b).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    simp only [serreFiberCohomologyLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc,
      fiberCohomologyTransport_naturality_coeff_assoc]

/-- On the fibre over {lean}`b`, the morphism of local systems induced by a map of value modules is
the map it induces on the cohomology of the fibre. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapCoeff_app {M' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (b : FundamentalGroupoid B) :
    (serreFiberCohomologyLocalSystemMapCoeff hp R k M n ψ).app b =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b).hom ≫
        HomologicalComplex.homologyMap
          (((_root_.TopCat.toSSet.obj (p.fiber b.as)).chainComplex R).linearYonedaObjMap k ψ) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M' n b).inv :=
  (rfl)

/-- Changing the value module along the identity is the identity morphism of local systems. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMapCoeff_id :
    serreFiberCohomologyLocalSystemMapCoeff hp R k M n (𝟙 M) = 𝟙 _ := by
  ext b : 2
  simp

/-- Changing the value module along a composite is the composite of the changes. -/
@[simp, reassoc]
theorem serreFiberCohomologyLocalSystemMapCoeff_comp {M' M'' : ModuleCat.{u} A} (ψ : M ⟶ M')
    (ψ' : M' ⟶ M'') :
    serreFiberCohomologyLocalSystemMapCoeff hp R k M n (ψ ≫ ψ') =
      serreFiberCohomologyLocalSystemMapCoeff hp R k M n ψ ≫
        serreFiberCohomologyLocalSystemMapCoeff hp R k M' n ψ' := by
  ext b : 2
  simp [HomologicalComplex.homologyMap_comp]

/-! ### Comparison with the transport of a lifting function -/

/-- *Transport on cohomology is inverse to the restriction along the transport of a lifting
function.* If the Serre fibration {lean}`p` has a lifting function {lean}`Λ`, transport along
{lean}`γ` on the cohomology of the fibres, followed by the restriction along the transport map
{lean}`Λ.transport γ`, is the identity. -/
@[reassoc (attr := simp)]
theorem fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport
    (Λ : LiftingFunction p.hom) (γ : Path b₀ b₁) :
    fiberCohomologyTransport hp R k M n γ ≫
        _root_.TopCat.singularCohomologyMap (fiberTransport Λ γ) n = 𝟙 _ := by
  -- The lifts of `γ` form a homotopy, in `γ*E`, from the inclusion of the fibre over `b₀` to the
  -- transport followed by the inclusion of the fibre over `b₁`.
  have := isIso_singularCohomologyMap_pullbackFiberι hp R k M n (TopCat.pathEquiv.symm γ).hom
    (TopCat.pathEquiv.symm γ).hom₀
  rw [← cancel_epi (_root_.TopCat.singularCohomologyMap
      (p.pullbackFiberι (TopCat.pathEquiv.symm γ).hom (k := 0) (TopCat.pathEquiv.symm γ).hom₀) n),
    singularCohomologyMap_pullbackFiberι_comp_fiberCohomologyTransport_assoc,
    ← _root_.TopCat.singularCohomologyMap_comp, Category.comp_id,
    (pullbackFiberιHomotopyFiberTransport Λ γ).congr_singularCohomologyMap R k M n]

/-- For a Serre fibration with a lifting function {lean}`Λ`, the restriction along the transport map
{lean}`Λ.transport γ`, followed by transport along {lean}`γ` on the cohomology of the fibres, is the
identity. With
{name}`TauCeti.TopCat.fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport`, the
restriction along {lean}`Λ.transport γ` is the inverse of transport along {lean}`γ`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_fiberTransport_comp_fiberCohomologyTransport
    (Λ : LiftingFunction p.hom) (γ : Path b₀ b₁) :
    _root_.TopCat.singularCohomologyMap (fiberTransport Λ γ) n ≫
        fiberCohomologyTransport hp R k M n γ = 𝟙 _ := by
  rw [IsIso.eq_inv_of_hom_inv_id
    (fiberCohomologyTransport_comp_singularCohomologyMap_fiberTransport hp R k M n Λ γ),
    IsIso.inv_hom_id]

/-- *Restrictions of a class over a subset are flat along the paths in it.* For a subset {lean}`S`
of {lean}`B` and a path {lean}`γ` from {lean}`b₀` to {lean}`b₁` in {lean}`S`, transport along
{lean}`γ` carries the restriction of a class of $`H^n(p^{-1}(S); M)` to the fibre over {lean}`b₀` to
its restriction to the fibre over {lean}`b₁`. -/
@[reassoc]
theorem singularCohomologyMap_inclusion_comp_fiberCohomologyTransport {S : Set B}
    (γ : Path b₀ b₁) (hγ : ∀ t, γ t ∈ S) :
    _root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (_root_.TopCat.ofHom
        (ContinuousMap.inclusion (Set.preimage_mono (f := p)
          (Set.singleton_subset_iff.2 (γ.source ▸ hγ 0))))) n ≫
        fiberCohomologyTransport hp R k M n γ =
      _root_.TopCat.singularCohomologyMap (_root_.TopCat.ofHom
        (ContinuousMap.inclusion (Set.preimage_mono (f := p)
          (Set.singleton_subset_iff.2 (γ.target ▸ hγ 1))))) n := by
  -- The base change `γ*E` of `p` along `γ` maps to `p⁻¹(S)`, extending the inclusions of the fibres
  -- over the end points.
  let Φ : _root_.TopCat.of {x : TopCat.I × E // (TopCat.pathEquiv.symm γ).hom x.1 = p x.2} ⟶
      _root_.TopCat.of (p ⁻¹' S) :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.2, by rw [Set.mem_preimage, ← x.property]; exact hγ _⟩,
      by fun_prop⟩
  have h (t : TopCat.I) {b : B} (hb : b ∈ S) (ht : (TopCat.pathEquiv.symm γ).hom t = b) :
      _root_.TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono (f := p)
        (Set.singleton_subset_iff.2 hb))) = p.pullbackFiberι _ ht ≫ Φ := by
    ext e
    exact congrArg Prod.snd (p.coe_pullbackFiberι_apply _ _ e).symm
  rw [h 0 (γ.source ▸ hγ 0) (TopCat.pathEquiv.symm γ).hom₀,
    h 1 (γ.target ▸ hγ 1) (TopCat.pathEquiv.symm γ).hom₁,
    _root_.TopCat.singularCohomologyMap_comp, _root_.TopCat.singularCohomologyMap_comp,
    Category.assoc, ← (eq_fiberCohomologyTransport_iff hp R k M n γ _).1 rfl]

end Path

section Restriction

variable (C : Set B) (R : Type u) [CommRing R] (hp : serreFibrations p) (M : ModuleCat.{u} R)

/-- The local system of fibre cohomology $`b \mapsto H^q(p^{-1}(b); R, M)` of a Serre fibration
{lean}`p`, restricted to a subspace $`C \subseteq B`. -/
abbrev serreFiberCohomologyLocalSystemOn (q : ℕ) :
    LocalCoefficientSystem.{u, u, u} R (TopCat.of C) :=
  (LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M q)

end Restriction

end TauCeti.TopCat

/-! ### Maps of Serre fibrations -/

namespace CategoryTheory.CommSq

open TauCeti TauCeti.TopCat

variable {E B E' B' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}
  (sq : CommSq f p p' g) (hp : serreFibrations p) (hp' : serreFibrations p')
  {A : Type w} [Ring A] (R : ModuleCat.{u} A) (k : Type w') [Ring k]
  [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) (n : ℕ)

/-- *Functoriality of the local system of fibre cohomology in maps of Serre fibrations.* A
commutative square from {lean}`p` to {lean}`p'` over {lean}`g` maps the pullback along {lean}`g` of
the local system of fibre cohomology of {lean}`p'` to that of {lean}`p`, acting on the fibre over
each point by the restriction along {name}`CommSq.fiberMap`. -/
def serreFiberCohomologyLocalSystemMap :
    (LocalCoefficientSystem.pullback g.hom).obj (serreFiberCohomologyLocalSystem hp' R k M n) ⟶
      serreFiberCohomologyLocalSystem hp R k M n where
  app b :=
    (serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
      _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
      (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv
  naturality {b₀ b₁} q := by
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    -- The pulled-back functor agrees with `serreFiberCohomologyLocalSystem hp' R k M n` on
    -- `.mk (g b.as)` only up to unfolding `FundamentalGroupoid.map`, so `change` aligns the
    -- endpoints before `rw`.
    change (serreFiberCohomologyLocalSystem hp' R k M n).map
          (Path.Homotopic.Quotient.mk (γ.map g.hom.continuous)) ≫
        ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b₁.as))).hom ≫
          _root_.TopCat.singularCohomologyMap (sq.fiberMap b₁.as) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₁).inv) =
      ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b₀.as))).hom ≫
          _root_.TopCat.singularCohomologyMap (sq.fiberMap b₀.as) n ≫
          (serreFiberCohomologyLocalSystemObjIso hp R k M n b₀).inv) ≫
        (serreFiberCohomologyLocalSystem hp R k M n).map (Path.Homotopic.Quotient.mk γ)
    rw [serreFiberCohomologyLocalSystem_map_mk, serreFiberCohomologyLocalSystem_map_mk]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact fiberCohomologyTransport_naturality hp R k M n sq hp' γ

/-- On the fibre over {lean}`b`, the map of local systems induced by a map of Serre fibrations is
the restriction along the map of fibres. -/
@[simp]
theorem serreFiberCohomologyLocalSystemMap_app (b : FundamentalGroupoid B) :
    (sq.serreFiberCohomologyLocalSystemMap hp hp' R k M n).app b =
      (serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
        _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
        (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv :=
  (rfl)

/-- When a map of Serre fibrations induces weak homotopy equivalences of all fibres, as for the
base change of a Serre fibration along any map, the induced map of local systems of fibre cohomology
is an isomorphism. -/
theorem isIso_serreFiberCohomologyLocalSystemMap
    (h : ∀ b, (sq.fiberMap b).hom.IsWeakHomotopyEquivalence) :
    IsIso (sq.serreFiberCohomologyLocalSystemMap hp hp' R k M n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  have : IsIso (_root_.TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (sq.fiberMap b.as) n) := (h b.as).isIso_singularCohomologyMap R k M n
  -- Unfold `app b` across the definitional equality `(FundamentalGroupoid.map g.hom).obj b =
  -- .mk (g b.as)` so each factor's domain and codomain match at reducible transparency.
  change IsIso ((serreFiberCohomologyLocalSystemObjIso hp' R k M n (.mk (g b.as))).hom ≫
    _root_.TopCat.singularCohomologyMap (sq.fiberMap b.as) n ≫
    (serreFiberCohomologyLocalSystemObjIso hp R k M n b).inv)
  infer_instance

end CategoryTheory.CommSq

/-! ### Base change -/

namespace TauCeti.TopCat

variable {E B B' : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) {A : Type w} [Ring A]
  (R : ModuleCat.{u} A) (k : Type w') [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A)
  (g : B' ⟶ B) (n : ℕ)

/-- *The local system of fibre cohomology of a base change.* For a Serre fibration
$`p : E \longrightarrow B` and a map $`g : B' \longrightarrow B`, the pullback along {lean}`g` of
the local system $`b \mapsto H^n(p^{-1}(b); M)` of fibre cohomology of {lean}`p` is the local system
$`b' \mapsto H^n((B' \times_B E)_{b'}; M)` of the base change $`B' \times_B E \longrightarrow B'`:
the fibre of the base change over $`b'` is the fibre of {lean}`p` over $`g(b')`. -/
def serreFiberCohomologyLocalSystemPullbackFstIso :
    (LocalCoefficientSystem.pullback g.hom).obj (serreFiberCohomologyLocalSystem hp R k M n) ≅
      serreFiberCohomologyLocalSystem (mem_serreFibrations_pullbackFst hp g) R k M n :=
  haveI := CommSq.isIso_serreFiberCohomologyLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp R k M n
    (isWeakHomotopyEquivalence_fiberMap_pullbackSnd g p)
  asIso (CommSq.serreFiberCohomologyLocalSystemMap
    (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).toCommSq
    (mem_serreFibrations_pullbackFst hp g) hp R k M n)

/-- On the fibre over {lean}`b'`, the identification
{name}`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso` is the restriction along the
identification {name}`TopCat.Hom.fiberPullbackFstIso` of the fibre of the base change over
{lean}`b'` with the fibre of {lean}`p` over $`g(b')`. -/
@[simp]
theorem serreFiberCohomologyLocalSystemPullbackFstIso_hom_app (b' : FundamentalGroupoid B') :
    (serreFiberCohomologyLocalSystemPullbackFstIso hp R k M g n).hom.app b' =
      (serreFiberCohomologyLocalSystemObjIso hp R k M n (.mk (g b'.as))).hom ≫
        _root_.TopCat.singularCohomologyMap (p.fiberPullbackFstIso g b'.as).hom n ≫
        (serreFiberCohomologyLocalSystemObjIso (mem_serreFibrations_pullbackFst hp g) R k M n
          b').inv := by
  rw [serreFiberCohomologyLocalSystemPullbackFstIso, asIso_hom,
    CommSq.serreFiberCohomologyLocalSystemMap_app, CommSq.fiberMap_pullbackSnd]

end TauCeti.TopCat
