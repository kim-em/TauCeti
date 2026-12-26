/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.FiniteFibers
public import TauCeti.Topology.Sheaves.Cech.Invariants
public import TauCeti.Topology.Sheaves.Cech.Equivariant
public import TauCeti.Topology.Sheaves.Cech.Supports.Equivariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of a quotient by a finite group

Let a group $`\Gamma` act on a space $`X` together with a presheaf $`Q`, as a functor
$`E : \operatorname{SingleObj}(\Gamma) \longrightarrow \operatorname{PresheafedSpace}(A)`: each
$`g \in \Gamma` acts by a homeomorphism $`g : X \longrightarrow X` and a coefficient morphism
$`Q \longrightarrow g_* Q`, compatibly with composition. This is a $`\Gamma`-equivariant presheaf on
$`X`. Let $`\pi : X \longrightarrow Y` be invariant, $`g \gg \pi = \pi` for every $`g`, for instance
the quotient map $`X \longrightarrow X/\Gamma`. Then $`\Gamma` acts in two places:

* on the Čech cohomology $`H^n(X; Q)`, where $`g` acts by pullback along $`g^{-1}` with its
  coefficient morphism ({name}`TauCeti.Topology.cechCohomologyAction`, from
  {module}`TauCeti.Topology.Sheaves.Cech.Equivariant`);
* on the direct image $`\pi_* Q`, where $`g` acts on the sections $`Q(\pi^{-1} V)` over the
  invariant open $`\pi^{-1} V` by the coefficient morphism of $`g^{-1}`
  ({name}`TauCeti.Topology.pushforwardAction`, from {module}`TauCeti.Topology.Sheaves.Equivariant`).

If $`X` is Hausdorff, $`\pi` is closed with finite fibres and $`Q` is a sheaf, pullback along $`\pi`
is an isomorphism $`H^n(Y; \pi_* Q) \cong H^n(X; Q)` (Pardon, Lemma A.4.8,
{name}`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`). Pullback along
any invariant map intertwines the two actions, so this is an isomorphism of $`\Gamma`-objects
({forward}`TauCeti.Topology.pushforwardActionCompCechCohomologyIso`). These hypotheses hold for the
quotient map of a finite group acting on a Hausdorff space. If moreover $`\Gamma` is finite and its
order is a unit of $`k`, for a $`k`-linear category of coefficients, the Čech cohomology of the
invariants $`(\pi_* Q)^\Gamma` commutes with taking invariants
({name}`TauCeti.Topology.isIso_limit_post_cechCohomology`), and together

$`H^n(Y; (\pi_* Q)^\Gamma) \cong H^n(Y; \pi_* Q)^\Gamma \cong H^n(X; Q)^\Gamma`

({forward}`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso`). Its composite with the
inclusion of the invariants of $`H^n(X; Q)` is pullback along $`\pi` of the inclusion
$`(\pi_* Q)^\Gamma \longrightarrow \pi_* Q`
({forward}`TauCeti.Topology.cechCohomologyLimitPushforwardActionIso_hom_π`).

The same holds with compact supports. If $`X` and $`Y` are Hausdorff and $`\pi` is proper with
finite fibres, then $`\Gamma` acts on $`H^n_c(X; Q)` by pullback with compact supports
({name}`TauCeti.Topology.compactSupportCechCohomologyAction`, from
{module}`TauCeti.Topology.Sheaves.Cech.Supports.Equivariant`), the isomorphism
$`H^n_c(Y; \pi_* Q) \cong H^n_c(X; Q)` of Pardon's Lemma A.4.8 with compact supports
({name}`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`) is
an isomorphism of $`\Gamma`-objects
({forward}`TauCeti.Topology.pushforwardActionCompCompactSupportCechCohomologyIso`), and when
$`|\Gamma|` is a unit of $`k`

$`H^n_c(Y; (\pi_* Q)^\Gamma) \cong H^n_c(Y; \pi_* Q)^\Gamma \cong H^n_c(X; Q)^\Gamma`

({forward}`TauCeti.Topology.compactSupportCechCohomologyLimitPushforwardActionIso`).

For a sheaf $`F` on $`X/\Gamma` and $`Q = \pi^* F`, these are the second and third maps of Pardon's
chain of isomorphisms

$`H^n(X/\Gamma; F) \longrightarrow H^n(X/\Gamma; (\pi_* \pi^* F)^\Gamma) \longrightarrow H^n(X/\Gamma; \pi_* \pi^* F)^\Gamma \longrightarrow H^n(X; \pi^* F)^\Gamma`,

and of its version with compact supports.

The canonical equivariant structure of $`\pi^* F` and the first map are not treated here; the
statements above hold for every equivariant sheaf, such as orientation sheaves on which $`\Gamma`
acts with a sign, which are not pulled back from the quotient.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemmas A.4.8 and A.4.9.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)

section Comparison

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] {Y : TopCat.{u}}
  (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)
  [T2Space (E.obj (SingleObj.star Γ)).carrier] (hf : IsClosedMap π)
  (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hQ : (E.obj (SingleObj.star Γ)).presheaf.IsSheaf)

/-- *The Čech cohomology of a direct image with its group action* (the third map of Pardon, Lemma
A.4.9). For a closed map {lean}`π` with finite fibres from a Hausdorff space, invariant under the
action {lean}`E` of {lean}`Γ` on $`X` and a sheaf $`Q`, the isomorphism
$`H^n(Y; \pi_* Q) \cong H^n(X; Q)` of Pardon, Lemma A.4.8, is an isomorphism of {lean}`Γ`-objects:
an isomorphism of functors on {lean}`SingleObj Γ`. In particular it identifies the invariants
$`H^n(Y; \pi_* Q)^\Gamma \cong H^n(X; Q)^\Gamma` for all coefficients. -/
def pushforwardActionCompCechCohomologyIso :
    pushforwardAction E π hπ ⋙ cechCohomology Y A n ≅ cechCohomologyAction E n :=
  NatIso.ofComponents
    (fun _ ↦ cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n ⟨_, hQ⟩)
    fun {X Y} g ↦ by
      obtain rfl : X = SingleObj.star Γ := rfl
      obtain rfl : Y = SingleObj.star Γ := rfl
      rw [Functor.comp_map, cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom]
      exact cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback E π hπ n g

/-- The isomorphism $`H^n(Y; \pi_* Q) \cong H^n(X; Q)` of {lean}`Γ`-objects is pullback along
{lean}`π`. -/
@[simp]
theorem pushforwardActionCompCechCohomologyIso_hom_app (X : SingleObj Γ) :
    (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ).hom.app X =
      TopCat.Hom.cechCohomologyPullback π n (𝟙 _) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  rw [pushforwardActionCompCechCohomologyIso]
  exact cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom hf hfin n _

section Invariants

variable {k : Type*} [CommRing k] [Linear k A] [Fintype Γ] [HasLimitsOfShape (SingleObj Γ) A]
  (hΓ : IsUnit (Fintype.card Γ : k))

/-- *Čech cohomology of a quotient by a finite group* (Pardon, Lemma A.4.9, for an equivariant
sheaf). Let a finite group {lean}`Γ`, whose order is a unit of {lean}`k`, act on a Hausdorff space
$`X` and a sheaf $`Q` with values in a {lean}`k`-linear category, and let
$`\pi : X \longrightarrow Y` be an invariant closed map with finite fibres, such as the quotient map
$`X \longrightarrow X/\Gamma`. Then the Čech cohomology of the invariants $`(\pi_* Q)^\Gamma` of the
direct image is the invariant part of the Čech cohomology of $`Q`:
$`H^n(Y; (\pi_* Q)^\Gamma) \cong H^n(Y; \pi_* Q)^\Gamma \cong H^n(X; Q)^\Gamma`. -/
def cechCohomologyLimitPushforwardActionIso :
    (cechCohomology Y A n).obj (limit (pushforwardAction E π hπ)) ≅
      limit (cechCohomologyAction E n) :=
  have := isIso_limit_post_cechCohomology Y n hΓ (pushforwardAction E π hπ)
  asIso (limit.post _ _) ≪≫
    HasLimit.isoOfNatIso (pushforwardActionCompCechCohomologyIso E π hπ n hf hfin hQ)

/-- The isomorphism $`H^n(Y; (\pi_* Q)^\Gamma) \cong H^n(X; Q)^\Gamma`, followed by the inclusion of
the invariants, is pullback along {lean}`π` with the inclusion
$`(\pi_* Q)^\Gamma \longrightarrow \pi_* Q` as coefficient morphism. -/
@[reassoc (attr := simp)]
theorem cechCohomologyLimitPushforwardActionIso_hom_π (X : SingleObj Γ) :
    (cechCohomologyLimitPushforwardActionIso E π hπ n hf hfin hQ hΓ).hom ≫
        limit.π (cechCohomologyAction E n) X =
      TopCat.Hom.cechCohomologyPullback π n (limit.π (pushforwardAction E π hπ) X) := by
  obtain rfl : X = SingleObj.star Γ := rfl
  simp only [cechCohomologyLimitPushforwardActionIso, Iso.trans_hom, asIso_hom, Category.assoc,
    HasLimit.isoOfNatIso_hom_π, pushforwardActionCompCechCohomologyIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans (((limit.post_π _ _ _) =≫ _).trans ?_)
  -- absorb the inclusion of the invariants into the coefficient morphism
  exact (TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback π n _ _).trans
    (congrArg (TopCat.Hom.cechCohomologyPullback π n) (Category.comp_id _))

end Invariants

section CompactSupport

variable [HasKernels A] [T2Space Y]
  [HasColimitsOfShape (Compacts (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (Compacts Y) A] (hπp : IsProperMap π)

/-- *The Čech cohomology with compact supports of a direct image with its group action* (the third
map of Pardon, Lemma A.4.9, with compact supports). For a proper map {lean}`π` with finite fibres
between Hausdorff spaces, invariant under the action {lean}`E` of {lean}`Γ` on $`X` and a sheaf
$`Q`, the isomorphism $`H^n_c(Y; \pi_* Q) \cong H^n_c(X; Q)` of Pardon, Lemma A.4.8, is an
isomorphism of {lean}`Γ`-objects. -/
def pushforwardActionCompCompactSupportCechCohomologyIso :
    pushforwardAction E π hπ ⋙ compactSupportCechCohomology Y A n ≅
      compactSupportCechCohomologyAction E n :=
  NatIso.ofComponents
    (fun _ ↦ compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hπp hfin n
      ⟨_, hQ⟩)
    fun {X Y} g ↦ by
      obtain rfl : X = SingleObj.star Γ := rfl
      obtain rfl : Y = SingleObj.star Γ := rfl
      rw [Functor.comp_map,
        compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom]
      exact compactSupportCechCohomology_map_pushforwardAction_map_comp_pullback E π hπ n hπp g

/-- The isomorphism $`H^n_c(Y; \pi_* Q) \cong H^n_c(X; Q)` of {lean}`Γ`-objects is pullback along
{lean}`π`.
-/
@[simp]
theorem pushforwardActionCompCompactSupportCechCohomologyIso_hom_app (X : SingleObj Γ) :
    (pushforwardActionCompCompactSupportCechCohomologyIso E π hπ n hfin hQ hπp).hom.app X =
      TopCat.Hom.compactSupportCechCohomologyPullback π n (𝟙 _) hπp := by
  obtain rfl : X = SingleObj.star Γ := rfl
  rw [pushforwardActionCompCompactSupportCechCohomologyIso]
  exact compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom hπp hfin n _

variable {k : Type*} [CommRing k] [Linear k A] [Fintype Γ] [HasLimitsOfShape (SingleObj Γ) A]
  (hΓ : IsUnit (Fintype.card Γ : k))

/-- *Čech cohomology with compact supports of a quotient by a finite group* (Pardon, Lemma A.4.9,
with compact supports, for an equivariant sheaf). Let a finite group {lean}`Γ`, whose order is a
unit of {lean}`k`, act on a Hausdorff space $`X` and a sheaf $`Q` with values in a {lean}`k`-linear
category, and let $`\pi : X \longrightarrow Y` be an invariant proper map with finite fibres to a
Hausdorff space, such as the quotient map $`X \longrightarrow X/\Gamma`. Then the Čech cohomology
with compact supports of the invariants $`(\pi_* Q)^\Gamma` of the direct image is the invariant
part of that of $`Q`:
$`H^n_c(Y; (\pi_* Q)^\Gamma) \cong H^n_c(Y; \pi_* Q)^\Gamma \cong H^n_c(X; Q)^\Gamma`. -/
def compactSupportCechCohomologyLimitPushforwardActionIso :
    (compactSupportCechCohomology Y A n).obj (limit (pushforwardAction E π hπ)) ≅
      limit (compactSupportCechCohomologyAction E n) :=
  have := isIso_limit_post_compactSupportCechCohomology Y n hΓ (pushforwardAction E π hπ)
  asIso (limit.post _ _) ≪≫
    HasLimit.isoOfNatIso (pushforwardActionCompCompactSupportCechCohomologyIso E π hπ n hfin hQ hπp)

/-- The isomorphism $`H^n_c(Y; (\pi_* Q)^\Gamma) \cong H^n_c(X; Q)^\Gamma`, followed by the
inclusion of the invariants, is pullback with compact supports along {lean}`π` with the inclusion
$`(\pi_* Q)^\Gamma \longrightarrow \pi_* Q` as coefficient morphism. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyLimitPushforwardActionIso_hom_π (X : SingleObj Γ) :
    (compactSupportCechCohomologyLimitPushforwardActionIso E π hπ n hfin hQ hπp hΓ).hom ≫
        limit.π (compactSupportCechCohomologyAction E n) X =
      TopCat.Hom.compactSupportCechCohomologyPullback π n
        (limit.π (pushforwardAction E π hπ) X) hπp := by
  obtain rfl : X = SingleObj.star Γ := rfl
  simp only [compactSupportCechCohomologyLimitPushforwardActionIso, Iso.trans_hom, asIso_hom,
    Category.assoc, HasLimit.isoOfNatIso_hom_π,
    pushforwardActionCompCompactSupportCechCohomologyIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans (((limit.post_π _ _ _) =≫ _).trans ?_)
  -- absorb the inclusion of the invariants into the coefficient morphism
  exact (TopCat.Hom.compactSupportCechCohomology_map_comp_compactSupportCechCohomologyPullback
    π n _ hπp _).trans (congrArg (fun c ↦ TopCat.Hom.compactSupportCechCohomologyPullback π n c hπp)
      (Category.comp_id _))

end CompactSupport

end Comparison

end TauCeti.Topology
