/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant morphisms between quotients by overgroups of a Borel subgroup

Let $`G` be a finite-type commutative Hopf algebra over an algebraically closed field $`k`, with
affine group $`\operatorname{Spec} G`, also written $`G` below. Let $`B` be a Borel subgroup of $`G`
which is its own normalizer on rational points: a rational point $`g` with $`g B g^{-1} = B` lies in
$`B(k)`. Let $`P` and $`Q` be closed subgroups containing $`B`, and let $`X` and $`Y` be schemes
representing the homogeneous quotients $`G/P` and $`G/Q`, with actions of $`G` making the
projections from $`G` equivariant.

In the statements, $`B`, $`P` and $`Q` are given by their defining Hopf ideals $`B`, $`I` and $`J`.
The Hopf-ideal order is reversed: $`I \le B` means $`B \subseteq P`, and $`J \le I` means
$`P \subseteq Q`.

Every $`G`-equivariant morphism $`X \longrightarrow Y` is $`xP \mapsto xgQ` for a rational point
$`g` with $`g^{-1} P g \subseteq Q`
({name}`CommHopfAlgCat.isModHom_iff_exists_eq_representedQuotientRightMul`). Here $`B \subseteq P`,
so $`g^{-1} B g \subseteq Q`, and since $`B` is self-normalizing this forces $`g \in Q(k)`
({name (full := TauCeti.HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le)}`HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le`):
the only point of $`G/Q` fixed by $`B` is the base point $`eQ`. Hence:

* an equivariant morphism $`X \longrightarrow Y` exists exactly when $`P \subseteq Q`, and it is
  then unique: the projection
  {name (full := CommHopfAlgCat.fppfHomogeneousQuotientSchemeMap)}`fppfHomogeneousQuotientSchemeMap`
  induced by the inclusion;
* the only equivariant endomorphism of $`X` is the identity;
* $`X` and $`Y` are equivariantly isomorphic exactly when $`P = Q`.

The self-normalizing hypothesis holds for connected groups by Chevalley's normalizer theorem; for
the upper-triangular subgroup of $`\operatorname{GL}_{n+1}` it is
{name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Normalizer")}`TauCeti.GeneralLinear.UpperTriangular.conjugate_eq_self_iff`.
No smoothness, reducedness or connectedness of $`G`, $`P` or $`Q` is assumed.

## Main declarations

All declarations below are in the {name}`TauCeti.HopfIdeal.IsBorelOverAlgClosed` namespace.

* {forward (full := TauCeti.HopfIdeal.IsBorelOverAlgClosed.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap)}`isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap`:
  the equivariant morphisms $`X \longrightarrow Y` are the projections.
* {forward (full := TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_isModHom_iff_le)}`exists_isModHom_iff_le`:
  an equivariant morphism $`X \longrightarrow Y` exists exactly when $`P \subseteq Q`.
* {forward (full := TauCeti.HopfIdeal.IsBorelOverAlgClosed.isModHom_iff_eq_id)}`isModHom_iff_eq_id`:
  the identity is the only equivariant endomorphism of $`X`.
* {forward (full := TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_iso_isModHom_iff_eq)}`exists_iso_isModHom_iff_eq`:
  $`X` and $`Y` are equivariantly isomorphic exactly when $`P = Q`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Proposition 5.22 and Theorem 17.9(b).
* J. E. Humphreys, _Linear Algebraic Groups_, GTM 21, §23.1 and §30.1.
* N. Bourbaki, _Groupes et algèbres de Lie_, Ch. IV, §2, no. 6.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CommHopfAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal.IsBorelOverAlgClosed

universe u

attribute [local instance] ModObj.regular

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B I J : HopfIdeal k G} (hB : HopfIdeal.IsBorelOverAlgClosed k G B)
  (hN : ∀ g : WithConv (G →ₐ[k] k), B.conjugate g = B →
    g ∈ quotientPointsSubgroup G.obj B (CommAlgCat.of k k))
  (hIB : I ≤ B) (hJB : J ≤ B)
  {X Y : Over (Spec (CommRingCat.of k))}
  (eI : fppfHomogeneousQuotient G.obj I ≅ CommAlgCat.pointsSheaf X)
  (eJ : fppfHomogeneousQuotient G.obj J ≅ CommAlgCat.pointsSheaf Y)
  [ModObj ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) X]
  [ModObj ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) Y]
  [IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection G.obj I eI)]
  [IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k)))
    (representedQuotientProjection G.obj J eJ)]
include hB hN

include hIB hJB in
/-- *Equivariant morphisms are projections.* Let {lean}`B` be a Borel subgroup of {lean}`G` which is
its own normalizer on rational points, and let $`P \supseteq B` and $`Q \supseteq B` be the closed
subgroups cut out by {lean}`I` and {lean}`J`. A morphism $`f : G/P \longrightarrow G/Q` of
representing schemes is {lean}`G`-equivariant exactly when $`P \subseteq Q` and {lean}`f` is the
projection induced by this inclusion. In Hopf ideal order $`P \subseteq Q` is $`J \le I`. -/
theorem isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap {f : X ⟶ Y} :
    IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f ↔
      ∃ h : J ≤ I, f = fppfHomogeneousQuotientSchemeMap G.obj h eI eJ := by
  rw [isModHom_iff_exists_eq_representedQuotientRightMul eI eJ]
  constructor
  · rintro ⟨g, hg, rfl⟩
    -- The point `gQ` is fixed by `B ⊆ P`, so it is the base point `eQ`.
    obtain ⟨hJI, hgJ⟩ := (hB.conjugate_le_iff hN hIB hJB).mp hg
    refine ⟨hJI, ?_⟩
    rw [← representedQuotientRightMul_one eI eJ (by rwa [HopfIdeal.conjugate_one]),
      representedQuotientRightMul_eq_representedQuotientRightMul_iff, mul_one]
    exact inv_mem hgJ
  · rintro ⟨hJI, rfl⟩
    exact ⟨1, by rwa [HopfIdeal.conjugate_one], (representedQuotientRightMul_one eI eJ _).symm⟩

include hIB hJB eI eJ in
/-- *Existence of equivariant morphisms.* For the closed subgroups $`P` and $`Q` cut out by
{lean}`I` and {lean}`J`, both containing a self-normalizing Borel subgroup, there is a
{lean}`G`-equivariant morphism $`G/P \longrightarrow G/Q` of representing schemes exactly when
$`P \subseteq Q`. In Hopf ideal order $`P \subseteq Q` is $`J \le I`. -/
theorem exists_isModHom_iff_le :
    (∃ f : X ⟶ Y, IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f) ↔
      J ≤ I := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun hJI ↦ ⟨fppfHomogeneousQuotientSchemeMap G.obj hJI eI eJ,
    isModHom_fppfHomogeneousQuotientSchemeMap eI eJ hJI⟩⟩
  exact ((hB.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap hN hIB hJB eI eJ).mp hf).1

include hIB eI in
/-- *Equivariant endomorphisms are trivial.* For the closed subgroup $`P` cut out by {lean}`I`,
containing a self-normalizing Borel subgroup, the identity is the only {lean}`G`-equivariant
endomorphism of a scheme representing $`G/P`. -/
theorem isModHom_iff_eq_id {f : X ⟶ X} :
    IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) f ↔ f = 𝟙 X := by
  rw [hB.isModHom_iff_exists_eq_fppfHomogeneousQuotientSchemeMap hN hIB hIB eI eI,
    exists_prop_of_true le_rfl, fppfHomogeneousQuotientSchemeMap_refl]

include hIB hJB eI eJ in
/-- *Equivariant isomorphisms.* For the closed subgroups $`P` and $`Q` cut out by {lean}`I` and
{lean}`J`, both containing a self-normalizing Borel subgroup, schemes representing $`G/P` and $`G/Q`
are {lean}`G`-equivariantly isomorphic exactly when $`P = Q`, that is when $`I = J`. -/
theorem exists_iso_isModHom_iff_eq :
    (∃ e : X ≅ Y,
        IsModHom ((Spec (CommRingCat.of G.obj)).asOver (Spec (CommRingCat.of k))) e.hom) ↔
      I = J := by
  refine ⟨fun ⟨e, he⟩ ↦ le_antisymm ?_ ?_, fun hIJ ↦ ?_⟩
  · exact (hB.exists_isModHom_iff_le hN hJB hIB eJ eI).mp ⟨e.inv, inferInstance⟩
  · exact (hB.exists_isModHom_iff_le hN hIB hJB eI eJ).mp ⟨e.hom, he⟩
  · subst hIJ
    refine ⟨representedQuotientIso G.obj I eI eJ, ?_⟩
    rw [representedQuotientIso_hom]
    exact isModHom_fppfHomogeneousQuotientSchemeMap eI eJ le_rfl

end TauCeti.HopfIdeal.IsBorelOverAlgClosed
