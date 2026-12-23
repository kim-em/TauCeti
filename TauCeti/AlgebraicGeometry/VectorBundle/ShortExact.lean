/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of finite locally free sheaves

Let $`0 \to E \to M \to G \to 0` be a short exact sequence of $`\mathcal{O}_X`-modules on a scheme
$`X` whose end terms $`E` and $`G` are finite locally free. Then $`M` is finite locally free, and
its rank is the sum of the ranks of $`E` and $`G` at every point.

Over an affine open $`U`, taking sections gives a short exact sequence
$`0 \to \Gamma(E, U) \to \Gamma(M, U) \to \Gamma(G, U) \to 0` of modules over $`\Gamma(X, U)`
({name}`AlgebraicGeometry.Scheme.Modules.shortExact_map_sectionsFunctor`), which splits since
$`\Gamma(G, U)` is projective
({name}`AlgebraicGeometry.Scheme.Modules.nonempty_linearEquiv_prod_sections`). So
$`\Gamma(M, U) \cong \Gamma(E, U) \times \Gamma(G, U)` is finitely generated and projective, and the
rank of $`M` at a point of $`U`, being the rank of $`\Gamma(M, U)` at the corresponding prime
({name}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rankAtStalk_sections`), is the sum of the
ranks.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree`: finite
  locally free $`\mathcal{O}_X`-modules are closed under extensions;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_of_shortExact`: the rank is
  additive on short exact sequences;
* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.ofShortExact`: the middle
  term of an extension of fixed-rank sheaves, bundled with the sum of their ranks.

## References

* {cite "hartshorne1977"}[R. Hartshorne, _Algebraic Geometry_], Chapter II, Exercise 5.16(d)
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- *Extensions of finite locally free sheaves.* Finite locally free $`\mathcal{O}_X`-modules are
closed under extensions: in a short exact sequence $`0 \to E \to M \to G \to 0` of
$`\mathcal{O}_X`-modules with $`E` and $`G` finite locally free, $`M` is finite locally free. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.isClosedUnderExtensions_isFiniteLocallyFree
    (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderExtensions (Scheme.Modules.isFiniteLocallyFree X) where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have := S.X₁.isQuasicoherent_of_isFiniteLocallyFree h₁
    have := S.X₃.isQuasicoherent_of_isFiniteLocallyFree h₃
    have : S.X₂.IsQuasicoherent :=
      (Scheme.Modules.isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
    refine S.X₂.isFiniteLocallyFree_iff_forall_isAffineOpen.2 fun U hU ↦ ?_
    obtain ⟨_, _⟩ := S.X₁.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₁ U hU
    obtain ⟨_, _⟩ := S.X₃.isFiniteLocallyFree_iff_forall_isAffineOpen.1 h₃ U hU
    obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_prod_sections hS hU
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

namespace FiniteLocallyFreeSheaf

/-- *Additivity of the rank.* In a short exact sequence $`0 \to E \to F \to G \to 0` of finite
locally free sheaves, the rank of {lean}`F` at every point is the sum of the ranks of {lean}`E` and
{lean}`G`. -/
theorem rank_apply_of_shortExact {E F G : FiniteLocallyFreeSheaf X} {f : E.obj ⟶ F.obj}
    {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0} (h : (ShortComplex.mk f g hz).ShortExact) (x : X) :
    F.rank x = E.rank x + G.rank x := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U hU
  obtain ⟨_, _⟩ := G.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 G.property U hU
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_prod_sections h hU
  have hx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  rw [← hx, ← F.rankAtStalk_sections hU, ← E.rankAtStalk_sections hU,
    ← G.rankAtStalk_sections hU, Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod,
    Pi.add_apply]

namespace FixedRank

variable {n r : ℕ} {E : FixedRank X n} {G : FixedRank X r} {M : X.Modules}
  {f : E.obj.obj ⟶ M} {g : M ⟶ G.obj.obj} {hz : f ≫ g = 0}

-- Expose the underlying module so the original sequence maps can be used with the bundled term.
/-- In a short exact sequence $`0 \to E \to M \to G \to 0` with {lean}`E` and {lean}`G` finite
locally free of constant ranks {lean}`n` and {lean}`r`, the middle term {lean}`M` as a finite
locally free sheaf of rank $`n + r`. -/
@[expose]
def ofShortExact (h : (ShortComplex.mk f g hz).ShortExact) : FixedRank X (n + r) :=
  let F : FiniteLocallyFreeSheaf X :=
    ⟨M, (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact h
      E.obj.property G.obj.property⟩
  ⟨F, (isConstantRank_iff F (n + r)).2 fun x ↦ (rank_apply_of_shortExact (F := F) h x).trans
    (congrArg₂ Nat.add (E.rank_apply x) (G.rank_apply x))⟩

/-- The underlying $`\mathcal{O}_X`-module of {name}`ofShortExact` is the middle term of the
sequence. -/
@[simp]
lemma ofShortExact_obj_obj (h : (ShortComplex.mk f g hz).ShortExact) :
    (ofShortExact h).obj.obj = M :=
  (rfl)

end FixedRank

end FiniteLocallyFreeSheaf

end TauCeti.AlgebraicGeometry
