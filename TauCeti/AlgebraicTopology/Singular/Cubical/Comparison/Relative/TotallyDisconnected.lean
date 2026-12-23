/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.TotallyDisconnected
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative classes of degree zero at a point of a totally disconnected space

Let $`r` be a point of a totally disconnected space $`X`, such as a discrete one. A normalized
$`0`-chain of $`X` is a formal combination of points
({name}`TauCeti.NormalizedCubicalChain.zeroEquiv`), and $`X` has no normalized chains of positive
dimension ({name}`TauCeti.NormalizedCubicalChain.instSubsingletonSuccOfTotallyDisconnectedSpace`),
so a relative $`0`-chain of the pair $`(X, X \setminus \{r\})` bounds only when it is a chain of
$`X \setminus \{r\}`, and its coefficient at $`r` is then zero. The point $`r` represents a multiple
$`s \cdot \mu` of any generator $`\mu` of $`H_0(X, X \setminus \{r\})`. Two $`0`-chains representing
the same class have the same coefficient at $`r`
({forward}`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`), so if a $`0`-chain $`a`
represents $`\mu`, comparing the coefficients at $`r` of the point and of $`s \cdot a` gives
$`s \cdot a(r) = 1`: the coefficient of the chain at $`r` is a unit
({forward}`TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`). The same holds for the local homology
$`H_0(X, X \setminus \{r\})` in singular homology, the form in which fundamental classes relative to
the boundary are defined, through the relative comparison of cubical and simplicial singular
homology ({forward}`TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`). On a space
with at most one point a $`0`-chain is that coefficient times the point, so its augmentation is then
a unit ({forward}`TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top`).

For the compactified spaces of Morse trajectories between critical points whose indices differ by
one, which are finite and discrete, this says that a chain representing the fundamental class
gives every trajectory a unit coefficient, the coefficient $`1` modulo two.

## Main results

* {forward}`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`: two $`0`-chains representing the
  same class of the relative cubical homology $`H_0(X, X \setminus \{r\})` have the same coefficient
  at $`r`.
* {forward}`TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`: a $`0`-chain representing a generator of
  the relative cubical homology $`H_0(X, X \setminus \{r\})` has a unit coefficient at $`r`.
* {forward}`TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`: a $`0`-chain
  representing a class of $`H_0(X, A)` whose image generates the local singular homology
  $`H_0(X, X \setminus \{r\})` at a point $`r \notin A` has a unit coefficient at $`r`.
* {forward}`TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top`: on a space with at most one
  point, such a chain has unit augmentation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti NormalizedCubicalChain

universe u

namespace TopPair

variable {k : Type u} {X : TopCat.{u}} [TotallyDisconnectedSpace X]

section Ring

variable [Ring k]

/-- *Representatives of a class of $`H_0(X, X \setminus \{r\})` agree at {lean}`r`.* Let {lean}`r`
be a point of a totally disconnected space {lean}`X`. Two $`0`-chains of {lean}`X` representing the
same class of the relative cubical homology $`H_0(X, X \setminus \{r\})` have the same coefficient
at {lean}`r`: their difference is a relative boundary, and {lean}`X` has no normalized $`1`-chains,
so it is a chain of $`X \setminus \{r\}`. -/
theorem zeroEquiv_apply_eq_of_isCubicalRepresentative {r : X} {a b : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ)
    (hb : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k b μ) :
    zeroEquiv X k a r = zeroEquiv X k b r := by
  obtain ⟨c, e, he⟩ := ((ha.sub hb).eq_zero_iff).1 (sub_self μ)
  -- The space has no normalized `1`-chains, so `a - b` is a chain of `X ∖ {r}`, whose
  -- coefficient at `r` vanishes.
  obtain rfl : c = 0 :=
    (normalizedCubicalChainComplexXEquiv (R := k) X 1).injective (Subsingleton.elim _ _)
  rw [map_zero, sub_zero] at he
  have he' : NormalizedCubicalChain.map k (ContinuousMap.subtypeVal ({r}ᶜ : Set X)) 0 e =
      a - b :=
    (normalizedCubicalChainComplex_map_f_apply _ _ _).symm.trans he
  have h := DFunLike.congr_fun (zeroEquiv_map k (ContinuousMap.subtypeVal ({r}ᶜ : Set X)) e) r
  rw [he', Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ ↦ y.property hy] at h
  simpa [sub_eq_zero] using h

end Ring

variable [CommRing k]

/-- *A generator of $`H_0(X, X \setminus \{r\})` has a unit coefficient at {lean}`r`.* Let {lean}`r`
be a point of a totally disconnected space {lean}`X`. If a $`0`-chain {lean}`a` of {lean}`X`
represents a class generating the relative cubical homology $`H_0(X, X \setminus \{r\})`, then the
coefficient of {lean}`a` at {lean}`r` is a unit. -/
theorem isUnit_zeroEquiv_apply_of_span_eq_top {r : X} {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ) (hμ : k ∙ μ = ⊤) :
    IsUnit (zeroEquiv X k a r) := by
  -- The point `r` represents a multiple `s • μ` of `μ`, which `s • a` also represents.
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_of_dim_zero (P := ofSubset ({r}ᶜ : Set X))
    (ofCube X k (SingularCube.point r))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hμ ▸ Submodule.mem_top : ν ∈ k ∙ μ)
  have h := zeroEquiv_apply_eq_of_isCubicalRepresentative hν (hs ▸ ha.smul s)
  have hsa : zeroEquiv X k (s • a) r = s * zeroEquiv X k a r :=
    (DFunLike.congr_fun ((zeroEquiv X k).map_smul s a) r).trans (smul_eq_mul _ _)
  rw [zeroEquiv_ofCube_point, Finsupp.single_eq_same] at h
  exact IsUnit.of_mul_eq_one_right s (h.trans hsa).symm

/-- *A chain representing a local generator at {lean}`r` has a unit coefficient at {lean}`r`.* Let
{lean}`r` be a point of a totally disconnected space {lean}`X`, outside a subset {lean}`A`. If a
$`0`-chain {lean}`a` of {lean}`X` represents a class of $`H_0(X, A)` whose image generates the local
singular homology $`H_0(X, X \setminus \{r\})`, then the coefficient of {lean}`a` at {lean}`r` is a
unit. -/
theorem isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top {A : Set X} {r : X} (hr : r ∉ A)
    {a : NormalizedCubicalChain X k 0} {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ)
    (hμ : (k ∙ ((ofSubset A).singularHomologyMap (ofSubsetMap (𝟙 X)
      (Set.subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) 0).hom
        ((singularCubicalHomologyIso k (ofSubset A) 0).inv.hom μ)) = ⊤) :
    IsUnit (zeroEquiv X k a r) := by
  -- Read the local class in relative cubical homology, where `a` still represents it.
  have hmap := ha.map (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))
  -- The map of ambient spaces is the identity, so the pushed-forward chain is `a` itself.
  have hid : NormalizedCubicalChain.map k
      (Hom.fst (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))).hom 0 a = a := by
    rw [ofSubsetMap_fst (B := A) (𝟙 X) (Set.subset_compl_singleton_iff.2 hr)]
    exact LinearMap.congr_fun (map_id k 0) a
  refine isUnit_zeroEquiv_apply_of_span_eq_top (hid ▸ hmap) ?_
  rw [← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality,
    ModuleCat.comp_apply] at hμ
  -- The comparison isomorphism carries generators to generators.
  rw [← Submodule.map_eq_top_iff (e := (singularCubicalHomologyIso k _ 0).toLinearEquiv.symm)]
  simpa [Submodule.map_span] using hμ

omit [TotallyDisconnectedSpace X] in
/-- *A local generator of a one-point space has unit augmentation.* Let {lean}`r` be a point outside
a subset {lean}`A` of a space {lean}`X` with at most one point. If a $`0`-chain {lean}`a` of
{lean}`X` represents a class of $`H_0(X, A)` whose image generates the local singular homology
$`H_0(X, X \setminus \{r\})`, then the augmentation of {lean}`a` is a unit. -/
theorem isUnit_augment_of_span_singularHomologyMap_eq_top [Subsingleton X] {A : Set X} {r : X}
    (hr : r ∉ A) {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ)
    (hμ : (k ∙ ((ofSubset A).singularHomologyMap (ofSubsetMap (𝟙 X)
      (Set.subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) 0).hom
        ((singularCubicalHomologyIso k (ofSubset A) 0).inv.hom μ)) = ⊤) :
    IsUnit (augment X k a) := by
  have : DiscreteTopology X := Subsingleton.discreteTopology
  -- On a space with at most one point, a `0`-chain is its coefficient at `r` times the point `r`,
  -- and that coefficient is a unit by `isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`.
  have hs : zeroEquiv X k a = Finsupp.single r (zeroEquiv X k a r) := by
    ext y
    rw [Subsingleton.elim y r, Finsupp.single_eq_same]
  have haug : augment X k a = zeroEquiv X k a r := by
    conv_lhs => rw [← (zeroEquiv X k).symm_apply_apply a, hs, zeroEquiv_symm_single]
    simp
  rw [haug]
  exact isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top hr ha hμ

end TopPair
