/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
public import TauCeti.Topology.Sheaves.KSheaf.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-isomorphisms of homotopy K-sheaves are detected on stalks

Let $`\tau : F \longrightarrow G` be a morphism of homotopy K-sheaves of complexes of modules on a
locally compact Hausdorff space $`X` ({name}`TopCat.KPresheaf.IsHomotopyKSheaf`), whose cohomology
is locally bounded below: every point has a neighbourhood $`U` and an integer $`N` such that the
cohomology of $`F(K)` and of $`G(K)` vanishes in degrees $`\le N` for every compact
$`K \subseteq U`. Then $`\tau_K : F(K) \longrightarrow G(K)` is a quasi-isomorphism for every
compact $`K` exactly when it is one on every stalk $`F(\{x\}) \longrightarrow G(\{x\})` (Pardon,
Corollary A.4.19;
{forward}`TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`). This is the
analogue for homotopy K-sheaves of the fact that a morphism of sheaves is an isomorphism when it is
one on stalks. In Pardon's construction of virtual fundamental cycles it is how the virtual cochain
complexes of implicit atlases are compared with each other and with Čech complexes: such comparisons
are built as morphisms of homotopy K-sheaves and checked at points.

The proof passes to the mapping cone $`K \mapsto \operatorname{cone}(\tau_K)`
({name}`CategoryTheory.NatTrans.mappingConeFunctor`), which is a homotopy K-sheaf
({name}`TopCat.KPresheaf.isHomotopyKSheaf_mappingConeFunctor`, Pardon, Lemma A.2.11), and in which
$`\tau_K` is a quasi-isomorphism exactly when $`\operatorname{cone}(\tau_K)` is acyclic
({name}`CochainComplex.quasiIso_iff_acyclic_mappingCone`). Its stalks are acyclic, and its
cohomology is locally bounded below, one degree lower than the bounds for $`F` and $`G`
({name}`TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, by
{name}`CochainComplex.exactAt_mappingCone`). A homotopy K-sheaf of complexes of modules with these
two properties is acyclic on every compact set
({name}`TopCat.KPresheaf.IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`): near a point the
vanishing of the cohomology propagates upwards from the local lower bound through the stalks, and
the Mayer–Vietoris axiom makes it global.

Pure homotopy K-sheaves ({name}`TopCat.KPresheaf.IsPure`, Pardon, Definition A.5.1) have locally
bounded below cohomology and stalks with cohomology only in degree $`0`, so a morphism between them
is a quasi-isomorphism on every compact set as soon as it induces isomorphisms on the cohomology of
the stalks in degree $`0` ({forward}`TopCat.KPresheaf.quasiIso_app_of_isPure`). This is the form in
which the partial and global virtual complexes of a locally orientable implicit atlas, which are
pure, are compared.

## Main results

* {forward}`TopCat.KPresheaf.quasiIso_app_of_forall_quasiIso_app_singleton`: a morphism of homotopy
  K-sheaves with locally bounded below cohomology which is a quasi-isomorphism on all stalks is a
  quasi-isomorphism on all compact sets.
* {forward}`TopCat.KPresheaf.forall_quasiIso_app_iff_forall_quasiIso_app_singleton`: Pardon's
  Corollary A.4.19.
* {forward}`TopCat.KPresheaf.quasiIso_app_of_isPure`: for pure homotopy K-sheaves it suffices to
  check the cohomology of the stalks in degree $`0`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A.2 (Lemma A.2.11) and
  Appendix A.4 (Proposition A.4.18 and Corollary A.4.19).
-/

public section

open CategoryTheory Opposite TopologicalSpace HomologicalComplex CochainComplex Topology

universe w

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {R : Type w} [Ring R]
  {F G : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X}

/-- *Quasi-isomorphisms on stalks.* Let $`\tau : F \longrightarrow G` be a morphism of homotopy
K-sheaves of complexes of modules on a locally compact Hausdorff space, whose cohomology is locally
bounded below: every point has neighbourhoods on whose compact subsets the cohomology of {lean}`F`
and of {lean}`G` vanishes below some degree. If {lean}`τ` is a quasi-isomorphism
$`F(\{x\}) \longrightarrow G(\{x\})` on every stalk, then $`\tau_K : F(K) \longrightarrow G(K)` is a
quasi-isomorphism for every compact {lean}`K`. -/
theorem quasiIso_app_of_forall_quasiIso_app_singleton (τ : F ⟶ G) (hF : F.IsHomotopyKSheaf)
    (hG : G.IsHomotopyKSheaf) (hFlb : F.LocallyBoundedBelow) (hGlb : G.LocallyBoundedBelow)
    (h : ∀ x : X, QuasiIso (τ.app (op {x}))) (K : Compacts X) : QuasiIso (τ.app (op K)) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  exact (isHomotopyKSheaf_mappingConeFunctor τ hF hG).acyclic_of_forall_acyclic_singleton
    (hFlb.mappingConeFunctor τ hGlb) (fun x ↦ (quasiIso_iff_acyclic_mappingCone _).1 (h x)) K

/-- *Pardon, Corollary A.4.19.* A morphism $`\tau : F \longrightarrow G` of homotopy K-sheaves of
complexes of modules on a locally compact Hausdorff space, whose cohomology is locally bounded
below, is a quasi-isomorphism $`F(K) \longrightarrow G(K)` on every compact set $`K` exactly when it
is a quasi-isomorphism $`F(\{x\}) \longrightarrow G(\{x\})` on every stalk. -/
theorem forall_quasiIso_app_iff_forall_quasiIso_app_singleton (τ : F ⟶ G)
    (hF : F.IsHomotopyKSheaf) (hG : G.IsHomotopyKSheaf) (hFlb : F.LocallyBoundedBelow)
    (hGlb : G.LocallyBoundedBelow) :
    (∀ K : Compacts X, QuasiIso (τ.app (op K))) ↔ ∀ x : X, QuasiIso (τ.app (op {x})) :=
  ⟨fun h x ↦ h {x}, quasiIso_app_of_forall_quasiIso_app_singleton τ hF hG hFlb hGlb⟩

/-- *Pure homotopy K-sheaves.* A morphism $`\tau : F \longrightarrow G` of pure homotopy K-sheaves
of complexes of modules on a locally compact Hausdorff space is a quasi-isomorphism
$`F(K) \longrightarrow G(K)` on every compact set {lean}`K` as soon as it induces isomorphisms
$`H^0(F(\{x\})) \longrightarrow H^0(G(\{x\}))` on the cohomology of the stalks in degree $`0`, the
only degree in which the stalks of {lean}`F` and {lean}`G` have cohomology. -/
theorem quasiIso_app_of_isPure (τ : F ⟶ G) (hF : F.IsPure) (hG : G.IsPure)
    (h : ∀ x : X, IsIso (homologyMap (τ.app (op {x})) 0)) (K : Compacts X) :
    QuasiIso (τ.app (op K)) := by
  refine quasiIso_app_of_forall_quasiIso_app_singleton τ hF.toIsHomotopyKSheaf
    hG.toIsHomotopyKSheaf hF.locallyBoundedBelow hG.locallyBoundedBelow
    (fun x ↦ (quasiIso_iff _).2 fun i ↦ ?_) K
  by_cases hi : i = 0
  · subst hi
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).2 (h x)
  · exact (quasiIsoAt_iff_exactAt _ _ (hF.exactAt_singleton x hi)).2 (hG.exactAt_singleton x hi)

end TopCat.KPresheaf
