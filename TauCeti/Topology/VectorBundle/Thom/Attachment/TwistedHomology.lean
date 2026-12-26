/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Attachment.Finrank
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Attaching finitely many disc bundles, with orientation-twisted coefficients

Let $`E j \to B j`, for $`j` in a finite type, be real vector bundles of ranks $`r j` with fibre
gauges $`\rho j` ({name}`TauCeti.IsFiberGauge`) and disc-sphere pairs
$`(D_{\rho j}(E j), S_{\rho j}(E j))` ({name}`TauCeti.gaugeDiscSpherePair`), and let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` be maps of pairs which
together induce an isomorphism
$`\bigoplus_j H_n(D_{\rho j}(E j), S_{\rho j}(E j); k) \cong H_n(X, A; k)`. This is what happens
when $`X` is obtained from a closed subspace $`A` by attaching the disc bundles along their sphere
bundles ({name}`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles`), and
across a critical level of a Morse–Bott function, where the $`\psi j` are the characteristic maps of
the negative disc bundles of the critical submanifolds on that level
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.Thom.Family")}`TauCeti.SmoothEmbedding.exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`,
in the namespace
{name (scope := "TauCeti.Geometry.Manifold.SmoothEmbedding.Basic")}`TauCeti.SmoothEmbedding`).

For every commutative ring $`k`, $`\mathbb{Z}` included, and with no orientation of the bundles,
this file identifies

$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)`

({forward}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology`), where
$`o(E j)` is the orientation local system of $`E j`
({name}`TauCeti.VectorBundleOrientationCover.signLocalSystem`). On the summand of a bundle of rank
$`r j \le n` it is the inverse of $`(\psi j)_*` followed by the twisted homology of the disc-sphere
pair, $`H_n(D_{\rho j}(E j), S_{\rho j}(E j); k) \cong H_{n - r j}(B j; o(E j) \otimes k)`
({name}`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`).
A bundle of rank $`r j > n` contributes nothing in degree $`n`, since the homology of its
disc-sphere pair vanishes below the rank
({name}`TauCeti.isZero_singularHomology_gaugeDiscSpherePair`), as that of its Thom pair does. For a
single bundle of rank $`r` and degree $`p + r` this is
{name}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`.

The identification is natural along bundle isomorphisms: let $`\varphi j b : E' j b \simeq E j b` be
fibrewise isomorphisms with continuous total-space maps carrying fibre gauges $`\rho' j` of $`E' j`
to the $`\rho j`, and let
$`\psi' j : (D_{\rho' j}(E' j), S_{\rho' j}(E' j)) \longrightarrow (X', A')` induce an isomorphism
on homology in the same way. If a map of pairs $`\tau : (X', A') \longrightarrow (X, A)` satisfies
$`\psi' j \gg \tau = \varphi_* \gg \psi j` for every $`j`, then $`\tau_*` corresponds to the sum of
the changes of coefficients along the isomorphisms $`o(E' j) \cong o(E j)` induced by the
$`\varphi j`
({forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology_hom_naturality)}`singularHomologyIsoBiproductTwistedHomology_hom_naturality`).
This is the form of the comparison, along a diffeomorphism $`\sigma` carrying a Morse–Bott function
$`f \circ \sigma` to $`f`, of the twisted descriptions of the homology across a critical level
carrying several critical submanifolds: there $`\tau` is the map of sublevel pairs of $`\sigma`, and
the $`\varphi j` are the isomorphisms of negative normal bundles induced by its differential.

## Main definitions

* {forward}`TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology`:
  $`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` for maps of pairs
  from finitely many disc-sphere pairs which together induce an isomorphism on homology.

## Main results

In the namespace {name}`TauCeti.VectorBundleOrientationCover`:

* {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom)}`singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom`:
  on the summand of a bundle of rank $`r j \le n`, the identification is the twisted homology of the
  disc-sphere pair.
* {forward (full := TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology_hom_naturality)}`singularHomologyIsoBiproductTwistedHomology_hom_naturality`:
  naturality along bundle isomorphisms.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (twisted coefficients).
* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module TauCeti.LocalCoefficientSystem

namespace TauCeti

universe w

namespace VectorBundleOrientationCover

variable {α : Type*} [Finite α] {B : α → Type w} [∀ j, TopologicalSpace (B j)]
  {F : α → Type w} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] {E E' : ∀ j, B j → Type w}
  [∀ j b, AddCommGroup (E j b)] [∀ j b, Module ℝ (E j b)] [∀ j b, TopologicalSpace (E j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E j))] [∀ j, FiberBundle (F j) (E j)]
  [∀ j, VectorBundle ℝ (F j) (E j)]
  [∀ j b, AddCommGroup (E' j b)] [∀ j b, Module ℝ (E' j b)] [∀ j b, TopologicalSpace (E' j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E' j))] [∀ j, FiberBundle (F j) (E' j)]
  [∀ j, VectorBundle ℝ (F j) (E' j)]
  {ι : α → Type} [∀ j, Fintype (ι j)] (hι : ∀ j, Fintype.card (ι j) = finrank ℝ (F j))
  (k : Type w) [CommRing k] (ω : ∀ j, Orientation ℝ (F j) (ι j))
  {ρ : ∀ j, TotalSpace (F j) (E j) → ℝ} (hρ : ∀ j, IsFiberGauge (ρ j))
  {P : TopPair.{w}} (ψ : ∀ j, gaugeDiscSpherePair (ρ j) ⟶ P)

include ω hρ in
/-- The twisted homology of the disc-sphere pair of the bundle {lean}`E j`, of rank $`r j \le n`,
read in degree $`n = (n - r j) + r j`. -/
private def summandIso (j : α) (n : ℕ) (hj : finrank ℝ (F j) ≤ n) :
    (gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k) n ≅
      twistedHomology (signLocalSystem (F j) (E j) k (hι j)) (n - finrank ℝ (F j)) :=
  eqToIso (congrArg ((gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k))
      (Nat.sub_add_cancel hj).symm) ≪≫
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hι j) k (ω j) (hρ j)
      (n - finrank ℝ (F j))

include ω hρ in
/-- *The homology of finitely many attached disc bundles, with orientation-twisted coefficients.*
Let $`E j \to B j`, for $`j` in a finite type, be real vector bundles of ranks $`r j` with fibre
gauges $`\rho j`, let {lean}`k` be a commutative ring, for instance $`\mathbb{Z}`, and let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` be maps of pairs which
together induce an isomorphism
$`\bigoplus_j H_n(D_{\rho j}(E j), S_{\rho j}(E j); k) \cong H_n(X, A; k)`, such as the
characteristic maps of disc bundles attached along their sphere bundles to a closed subspace $`A`.
Then $`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)`, where $`o(E j)`
is the orientation local system of $`E j`: the inverse of the isomorphism induced by the $`\psi j`,
followed on each summand of rank $`r j \le n` by
{name}`gaugeDiscSpherePairSingularHomologyIsoTwistedHomology` for the orientation $`\omega j` of the
model fibre. The summands of rank $`r j > n` are zero. No orientation of the bundles is assumed. -/
def singularHomologyIsoBiproductTwistedHomology (n : ℕ)
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)] :
    P.singularHomology (ModuleCat.of k k) n ≅
      ⨁ fun j : {j // finrank ℝ (F j) ≤ n} ↦
        twistedHomology (signLocalSystem (F j) (E j) k (hι j)) (n - finrank ℝ (F j)) :=
  (asIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)).symm ≪≫
    (biproductSubtypeIsoOfIsZero
      (fun j ↦ (gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k) n)
      (fun j ↦ finrank ℝ (F j) ≤ n)
      fun j hj ↦
        isZero_singularHomology_gaugeDiscSpherePair (hρ j) (ModuleCat.of k k) (not_le.1 hj)).symm ≪≫
    biproduct.mapIso fun j ↦ summandIso hι k ω hρ j.val n j.property

/-- *The summands of {name}`singularHomologyIsoBiproductTwistedHomology`.* For a bundle {lean}`E j`
of rank $`r j \le n`, the map $`(\psi j)_*` followed by
$`H_n(X, A; k) \cong \bigoplus_{r l \le n} H_{n - r l}(B l; o(E l) \otimes k)` is the twisted
homology $`H_n(D_{\rho j}(E j), S_{\rho j}(E j); k) \cong H_{n - r j}(B j; o(E j) \otimes k)` of the
disc-sphere pair, read in degree $`n = (n - r j) + r j`, followed by the inclusion of the summand of
{lean}`j`. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    (j : α) (hj : finrank ℝ (F j) ≤ n) :
    TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomology hι k ω hρ ψ n).hom =
      eqToHom (congrArg ((gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k))
          (Nat.sub_add_cancel hj).symm) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hι j) k (ω j) (hρ j)
          (n - finrank ℝ (F j))).hom ≫
        biproduct.ι (fun l : {l // finrank ℝ (F l) ≤ n} ↦
          twistedHomology (signLocalSystem (F l) (E l) k (hι l)) (n - finrank ℝ (F l)))
          ⟨j, hj⟩ := by
  simp only [singularHomologyIsoBiproductTwistedHomology, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, biproductSubtypeIsoOfIsZero_inv, biproduct.mapIso_hom]
  rw [← biproduct.ι_desc_assoc (fun l ↦ TopPair.singularHomologyMap (ψ l) (ModuleCat.of k k) n) j,
    IsIso.hom_inv_id_assoc, biproduct.ι_toSubtype_subtype_assoc (j := ⟨j, hj⟩), biproduct.ι_map]
  simp [summandIso]

/-- *Naturality of the twisted homology of finitely many attached disc bundles along bundle
isomorphisms.* Let $`\varphi j b : E' j b \simeq E j b` be fibrewise isomorphisms of real vector
bundles over $`B j` with continuous total-space maps, carrying fibre gauges $`\rho' j` of $`E' j` to
the fibre gauges $`\rho j` of $`E j`. Let
$`\psi j : (D_{\rho j}(E j), S_{\rho j}(E j)) \longrightarrow (X, A)` and
$`\psi' j : (D_{\rho' j}(E' j), S_{\rho' j}(E' j)) \longrightarrow (X', A')` be maps of pairs which
together induce isomorphisms on $`H_n(-; k)`. If a map of pairs
$`\tau : (X', A') \longrightarrow (X, A)` satisfies $`\psi' j \gg \tau = \varphi_* \gg \psi j` for
every $`j`, then $`\tau_*` followed by
$`H_n(X, A; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E j) \otimes k)` is
$`H_n(X', A'; k) \cong \bigoplus_{r j \le n} H_{n - r j}(B j; o(E' j) \otimes k)` followed by the
sum of the changes of coefficients along the isomorphisms $`o(E' j) \cong o(E j)` induced by the
$`\varphi j`, over every commutative ring {lean}`k`. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomology_hom_naturality
    {φ : ∀ j b, E' j b ≃L[ℝ] E j b}
    (hφ : ∀ j, Continuous fun v : TotalSpace (F j) (E' j) ↦
      TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd))
    {ρ' : ∀ j, TotalSpace (F j) (E' j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (hρρ' : ∀ j (v : TotalSpace (F j) (E' j)),
      ρ j (TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd)) = ρ' j v)
    {P' : TopPair.{w}} (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P') (τ : P' ⟶ P)
    (hτ : ∀ j, ψ' j ≫ τ =
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j) (hρρ' j) ≫ ψ j)
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomology hι k ω hρ ψ n).hom =
      (singularHomologyIsoBiproductTwistedHomology hι k ω hρ' ψ' n).hom ≫
        biproduct.map fun j : {j // finrank ℝ (F j) ≤ n} ↦ twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k (hι j) (hι j) (hφ j)).inv (n - finrank ℝ (F j)) := by
  -- It suffices to compare the two sides on the summand of each `ψ' j`.
  refine (cancel_epi (biproduct.desc fun j ↦
    TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)).1 (biproduct.hom_ext' _ _ fun j ↦ ?_)
  simp only [biproduct.ι_desc_assoc]
  by_cases hj : finrank ℝ (F j) ≤ n
  · -- On a summand of rank at most `n`, `τ` becomes `φ_*` through `hτ`, and the square is the
    -- naturality of the twisted homology of one disc-sphere pair, read in degree `n`.
    rw [← TopPair.singularHomologyMap_comp_assoc, hτ, TopPair.singularHomologyMap_comp_assoc,
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom,
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom_assoc
        hι k ω hρ' ψ' n j hj,
      biproduct.ι_map, ← gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_assoc,
      eqToHom_naturality_assoc (fun m ↦ TopPair.singularHomologyMap
        (gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j) (hρρ' j))
        (ModuleCat.of k k) m) (Nat.sub_add_cancel hj).symm]
  · -- Below the rank the source vanishes.
    exact (isZero_singularHomology_gaugeDiscSpherePair (hρ' j) (ModuleCat.of k k)
      (not_le.1 hj)).eq_of_src _ _

end VectorBundleOrientationCover

end TauCeti
