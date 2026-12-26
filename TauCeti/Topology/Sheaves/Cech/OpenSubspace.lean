/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Opens
public import TauCeti.Topology.Sheaves.Cech.Excision
public import TauCeti.Topology.Sets.Compacts
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology with supports on an open subspace

Let $`W` be an open subset of a topological space $`X`, with inclusion $`j : W \longrightarrow X`,
and let $`P` be a presheaf on $`X`, with restriction $`P|_W = j^{-1} P` to $`W` (the presheaf
$`V \mapsto P(j V)`). For a closed subset $`S` of $`X` and the closed subset $`T = j^{-1} S` of
$`W`, a section of $`P` over an open $`V \subseteq W` is supported in $`S` exactly when, as a
section of $`P|_W`, it is supported in $`T`: both conditions say that it vanishes on
$`V \setminus S = V \setminus T`. So restricting the presheaf of sections supported in $`S` to $`W`
gives the presheaf of sections of $`P|_W` supported in $`T`,

$`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)`

({forward}`TopologicalSpace.Opens.supportedSectionsRestrictIso`), compatibly with the inclusions
into $`P|_W`, with support enlargement and with maps of presheaves.

Combined with restriction to $`W` on Čech cohomology this gives a map from the Čech cohomology of
$`X` with supports in $`S` to that of $`W` with supports in $`T`,

$`H^n_S(X; P) \longrightarrow H^n_T(W; P|_W)`

({forward}`TopologicalSpace.Opens.supportedCechCohomologyRestrict`), natural in the supports and in
$`P`. When $`S \subseteq W` it is an isomorphism
({forward}`TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`): this is excision
({name}`TauCeti.Topology.isIso_cechCohomologyRestrict_supportedSections`) read on $`W`. So the
cohomology of $`X` with supports in a closed subset of $`W` is computed by $`P|_W` alone.

On a Hausdorff space, a compact subset $`K` of $`W` is a compact subset $`j(K)` of $`X` with
$`j^{-1}(j(K)) = K`. Composing the inverse of the isomorphism
$`H^n_{j(K)}(X; P) \cong H^n_K(W; P|_W)` with the structure map of the colimit defining compact
supports, over all compact $`K \subseteq W`, gives the *extension by zero* map on Čech cohomology
with compact supports,

$`H^n_c(W; P|_W) \longrightarrow H^n_c(X; P)`

({forward}`TopologicalSpace.Opens.compactSupportCechCohomologyExtend`). In Pardon's theory of
virtual fundamental cycles it is the comparison $`H^n_c(W; F) \longrightarrow H^n_c(X; j_! F)` for a
sheaf $`F` on $`W`, read through $`(j_! F)|_W \cong F`, and Pardon's Lemma A.4.7 says that it is
then an isomorphism; on a locally compact Hausdorff space it is, for every sheaf of modules whose
stalks vanish outside $`W`
({name (scope := "TauCeti.Topology.Sheaves.Cech.ExtensionByZero")}`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtend`).
It is not an isomorphism for an arbitrary presheaf $`P`: the compact subsets of $`X` meeting
$`X \setminus W` contribute to $`H^n_c(X; P)` and not to $`H^n_c(W; P|_W)`. For the constant sheaf
$`\mathbb{Z}` on $`X = [0, 1]` and $`W = (0, 1)`, the source is $`\mathbb{Z}` in degree $`1` and the
target is $`\mathbb{Z}` in degree $`0`.

## Main definitions

* {forward}`TopologicalSpace.Opens.supportedSectionsRestrictIso`:
  $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)` for $`T = j^{-1} S`.
* {forward}`TopologicalSpace.Opens.supportedCechCohomologyRestrict`: the restriction
  $`H^n_S(X; P) \longrightarrow H^n_T(W; P|_W)`, and
  {forward}`TopologicalSpace.Opens.supportedCechCohomologyRestrictIso`, the same map as an
  isomorphism when $`S \subseteq W`.
* {forward}`TopologicalSpace.Opens.compactSupportCechCohomologyExtend`: the extension by zero
  $`H^n_c(W; P|_W) \longrightarrow H^n_c(X; P)`.

## Main results

* {forward}`TopologicalSpace.Opens.isIso_supportedCechCohomologyRestrict`: excision with supports,
  read on $`W`: $`H^n_S(X; P) \cong H^n_T(W; P|_W)` when $`S \subseteq W`.
* {forward}`TopologicalSpace.Opens.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict`:
  restriction commutes with support enlargement.
* {forward (full := TopologicalSpace.Opens.compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend)}`compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend`
  (in the namespace {name}`TopologicalSpace.Opens`): on the classes supported in a compact
  $`K \subseteq W`, extension by zero is the inverse of restriction followed by the structure map of
  $`j(K)`.
* {forward (full := TopologicalSpace.Opens.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv)}`supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv`
  (in the namespace {name}`TopologicalSpace.Opens`): for compact subsets $`K \subseteq K'` of $`W`,
  enlarging the support from $`K` to $`K'` on $`W` is enlarging it from $`j(K)` to $`j(K')` on $`X`.
* {forward}`TopologicalSpace.Opens.compactSupportCechCohomologyExtend_naturality`: extension by zero
  is natural in the presheaf.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Definitions A.3.5 and A.4.3 and Lemma A.4.7.
* M. Kashiwara and P. Schapira, _Sheaves on Manifolds_, §2.3 and §2.6, for sections with supports,
  extension by zero and their restriction to open subsets.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Topology TauCeti.Topology

universe u v w

namespace TopologicalSpace.Opens

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasKernels A] {X : TopCat.{u}}
  (W : Opens X)

attribute [local instance] Preadditive.hasEqualizers_of_hasKernels

section Sections

variable (S : Closeds X) (T : Closeds ((Opens.toTopCat X).obj W))
  (hT : (T : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S) (P : (Opens X)ᵒᵖ ⥤ A)

/-- The restriction to {lean}`W` of a section of {lean}`P` supported in {lean}`S`, as a section of
$`P|_W` supported in $`T = j^{-1} S`. -/
private def supportedSectionsRestrictHom :
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ (supportedSections A S).obj P ⟶
      (supportedSections A T).obj (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  (KernelFork.IsLimit.lift' (isLimitSupportedSectionsObj T _)
    (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
      ((supportedSectionsι A S).app P)) (by
      ext V
      exact supportedSectionsι_app_app_comp_map_eq_zero S P _
        (Set.disjoint_of_subset_left (W.isOpenMap_functor_obj_inf_compl hT V.unop).le
          (Set.disjoint_left.2 fun _ hx ↦ hx.2)))).val

@[reassoc]
private theorem supportedSectionsRestrictHom_comp_supportedSectionsι :
    supportedSectionsRestrictHom W S T hT P ≫
        (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
        ((supportedSectionsι A S).app P) :=
  (KernelFork.IsLimit.lift' _ _ _).property

private theorem isIso_supportedSectionsRestrictHom_app (V : Opens ((Opens.toTopCat X).obj W)) :
    IsIso ((supportedSectionsRestrictHom W S T hT P).app (op V)) := by
  -- the inverse lifts the inclusion of the sections of `P|_W` supported in `T` through the
  -- kernel defining the sections of `P` supported in `S`
  let Φ := W.isOpenEmbedding.isOpenMap.functor
  have hι : (supportedSectionsRestrictHom W S T hT P).app (op V) ≫
      ((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V) =
        ((supportedSectionsι A S).app P).app (op (Φ.obj V)) :=
    congr_app (supportedSectionsRestrictHom_comp_supportedSectionsι W S T hT P) (op V)
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (isLimitSupportedSectionsObjObj S P (Φ.obj V))
    (((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V)) (by
      have hg : S.complInclusion (Φ.obj V) =
          homOfLE (W.isOpenMap_functor_obj_inf_compl hT V).ge ≫ Φ.map (T.complInclusion V) :=
        Subsingleton.elim _ _
      rw [hg, op_comp, P.map_comp]
      exact (supportedSectionsι_app_app_comp_map_assoc T (Φ.op ⋙ P) V _).trans zero_comp)
  rw [KernelFork.ι_ofι] at hl
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono (((supportedSectionsι A S).app P).app (op (Φ.obj V))), Category.assoc, hl,
      hι, Category.id_comp]
  · rw [← cancel_mono (((supportedSectionsι A T).app (Φ.op ⋙ P)).app (op V)), Category.assoc, hι,
      hl, Category.id_comp]

/-- *Sections with supports restrict to sections with supports.* For a closed subset {lean}`S` of
{lean}`X` and $`T = j^{-1} S` its trace on the open subspace {lean}`W`, the restriction to {lean}`W`
of the presheaf $`\Gamma_S P` of sections of {lean}`P` supported in {lean}`S` is the presheaf
$`\Gamma_T (P|_W)` of sections of $`P|_W` supported in {lean}`T`: over an open $`V` of {lean}`W`,
both are the sections of {lean}`P` over $`j(V)` vanishing on $`j V \setminus S = j (V \setminus T)`.
-/
def supportedSectionsRestrictIso :
    W.isOpenEmbedding.isOpenMap.functor.op ⋙ (supportedSections A S).obj P ≅
      (supportedSections A T).obj (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  have := fun V ↦ isIso_supportedSectionsRestrictHom_app W S T hT P (unop V)
  have := NatIso.isIso_of_isIso_app (supportedSectionsRestrictHom W S T hT P)
  asIso (supportedSectionsRestrictHom W S T hT P)

/-- The isomorphism $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)` commutes with the inclusions into
$`P|_W`. -/
@[reassoc (attr := simp)]
theorem supportedSectionsRestrictIso_hom_comp_supportedSectionsι :
    (W.supportedSectionsRestrictIso S T hT P).hom ≫
        (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
        ((supportedSectionsι A S).app P) :=
  supportedSectionsRestrictHom_comp_supportedSectionsι W S T hT P

/-- The inverse of $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)` commutes with the inclusions into
$`P|_W`. -/
@[reassoc (attr := simp)]
theorem supportedSectionsRestrictIso_inv_comp_whiskerLeft_supportedSectionsι :
    (W.supportedSectionsRestrictIso S T hT P).inv ≫
        Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSectionsι A S).app P) =
      (supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) := by
  rw [Iso.inv_comp_eq, supportedSectionsRestrictIso_hom_comp_supportedSectionsι]

/-- The isomorphism $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)` is natural in the presheaf {lean}`P`.
-/
@[reassoc]
theorem supportedSectionsRestrictIso_hom_naturality {Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSections A S).map α) ≫
        (W.supportedSectionsRestrictIso S T hT Q).hom =
      (W.supportedSectionsRestrictIso S T hT P).hom ≫
        (supportedSections A T).map
          (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α) := by
  simp [← cancel_mono ((supportedSectionsι A T).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ Q)),
    ← Functor.whiskerLeft_comp]

/-- The isomorphism $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)` is compatible with support enlargement.
-/
@[reassoc]
theorem supportedSectionsRestrictIso_hom_comp_supportedSectionsMap {S' : Closeds X}
    {T' : Closeds ((Opens.toTopCat X).obj W)}
    (hT' : (T' : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S') (h : S ≤ S')
    (h' : T ≤ T') :
    (W.supportedSectionsRestrictIso S T hT P).hom ≫ (supportedSectionsMap A h').app _ =
      Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op
          ((supportedSectionsMap A h).app P) ≫
        (W.supportedSectionsRestrictIso S' T' hT' P).hom := by
  simp [← cancel_mono ((supportedSectionsι A T').app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P)),
    ← Functor.whiskerLeft_comp, ← NatTrans.comp_app]

end Sections

section Cohomology

variable [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover ((Opens.toTopCat X).obj W)) A] (n : ℕ)
  (S : Closeds X) (T : Closeds ((Opens.toTopCat X).obj W))
  (hT : (T : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S) (P : (Opens X)ᵒᵖ ⥤ A)

/-- *Restriction of Čech cohomology with supports to an open subspace.* For a closed subset
{lean}`S` of {lean}`X` and its trace $`T = j^{-1} S` on the open subspace {lean}`W`, the map
$`H^n_S(X; P) \longrightarrow H^n_T(W; P|_W)`: restriction to {lean}`W` of the Čech cohomology of
$`\Gamma_S P`, read through $`(\Gamma_S P)|_W \cong \Gamma_T (P|_W)`. -/
def supportedCechCohomologyRestrict :
    ((supportedCechCohomology X A n).obj S).obj P ⟶
      ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
    (cechCohomology ((Opens.toTopCat X).obj W) A n).map
      (W.supportedSectionsRestrictIso S T hT P).hom

theorem supportedCechCohomologyRestrict_def :
    W.supportedCechCohomologyRestrict n S T hT P =
      W.cechCohomologyRestrict n ((supportedSections A S).obj P) ≫
        (cechCohomology ((Opens.toTopCat X).obj W) A n).map
          (W.supportedSectionsRestrictIso S T hT P).hom :=
  (rfl)

/-- *Excision with supports, read on the open subspace.* If the closed subset {lean}`S` lies in
{lean}`W`, then restriction $`H^n_S(X; P) \longrightarrow H^n_T(W; P|_W)` is an isomorphism, for
$`T = j^{-1} S` and every presheaf {lean}`P`. -/
theorem isIso_supportedCechCohomologyRestrict (hSW : (S : Set X) ⊆ W) :
    IsIso (W.supportedCechCohomologyRestrict n S T hT P) := by
  have := isIso_cechCohomologyRestrict_supportedSections W n hSW P
  rw [supportedCechCohomologyRestrict_def]
  exact IsIso.comp_isIso' this
    ((cechCohomology _ A n).mapIso (W.supportedSectionsRestrictIso S T hT P)).isIso_hom

/-- Restriction $`H^n_S(X; P) \cong H^n_T(W; P|_W)` as an isomorphism, for a closed subset
$`S \subseteq W` and its trace $`T = j^{-1} S` on {lean}`W`. -/
def supportedCechCohomologyRestrictIso (hSW : (S : Set X) ⊆ W) :
    ((supportedCechCohomology X A n).obj S).obj P ≅
      ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) :=
  have := W.isIso_supportedCechCohomologyRestrict n S T hT P hSW
  asIso (W.supportedCechCohomologyRestrict n S T hT P)

@[simp]
theorem supportedCechCohomologyRestrictIso_hom (hSW : (S : Set X) ⊆ W) :
    (W.supportedCechCohomologyRestrictIso n S T hT P hSW).hom =
      W.supportedCechCohomologyRestrict n S T hT P :=
  (rfl)

/-- *Restriction commutes with support enlargement*: for closed subsets $`S \le S'` of {lean}`X`
with traces $`T \le T'` on {lean}`W`, enlarging the support from {lean}`S` to {lean}`S'` and
restricting agrees with restricting and enlarging the support from {lean}`T` to {lean}`T'`. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict {S' : Closeds X}
    {T' : Closeds ((Opens.toTopCat X).obj W)}
    (hT' : (T' : Set ((Opens.toTopCat X).obj W)) = W.inclusion' ⁻¹' S') (f : S ⟶ S')
    (g : T ⟶ T') :
    ((supportedCechCohomology X A n).map f).app P ≫
        W.supportedCechCohomologyRestrict n S' T' hT' P =
      W.supportedCechCohomologyRestrict n S T hT P ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).map g).app
          (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) := by
  -- by `supportedCechCohomology_map`, `Functor.whiskerRight_app` and
  -- `supportedCechCohomologyRestrict_def` (all `rfl`), the left side is `Hⁿ` of a support
  -- enlargement followed by restriction; these are equalities of functors, so the objects of the
  -- composites cannot be rewritten and the naturality of restriction is applied up to them
  refine (W.cechCohomologyRestrict_naturality_assoc n _ ((supportedSectionsMap A (leOfHom f)).app P)
    ((cechCohomology _ A n).map (W.supportedSectionsRestrictIso S' T' hT' P).hom)).trans ?_
  rw [← Functor.map_comp, ← supportedSectionsRestrictIso_hom_comp_supportedSectionsMap W S T hT P
    hT' (leOfHom f) (leOfHom g), Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- *Restriction is natural in the presheaf.* -/
@[reassoc]
theorem supportedCechCohomologyRestrict_naturality {Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    ((supportedCechCohomology X A n).obj S).map α ≫ W.supportedCechCohomologyRestrict n S T hT Q =
      W.supportedCechCohomologyRestrict n S T hT P ≫
        ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).obj T).map
          (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α) := by
  -- by `supportedCechCohomology_obj`, `Functor.comp_map` and
  -- `supportedCechCohomologyRestrict_def` (all `rfl`), the left side is `Hⁿ` of `Γ_S α` followed
  -- by restriction; as above, the naturality of restriction is applied up to these equalities
  refine (W.cechCohomologyRestrict_naturality_assoc n _ ((supportedSections A S).map α)
    ((cechCohomology _ A n).map (W.supportedSectionsRestrictIso S T hT Q).hom)).trans ?_
  rw [← Functor.map_comp, supportedSectionsRestrictIso_hom_naturality, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

section CompactSupports

variable [T2Space X]

/-- For compact subsets $`K \subseteq K'` of {lean}`W`, enlarging the support from {lean}`K` to
{lean}`K'` on {lean}`W` is enlarging it from $`j(K)` to $`j(K')` on {lean}`X`, through the
restriction isomorphisms. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv
    {K K' : Compacts ((Opens.toTopCat X).obj W)} (h : K ⟶ K') :
    ((supportedCechCohomology ((Opens.toTopCat X).obj W) A n).map
          ((Compacts.toClosedsFunctor _).map h)).app
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ≫
      (W.supportedCechCohomologyRestrictIso n
        (K'.map W.inclusion' (map_continuous _)).toCloseds K'.toCloseds
        (W.preimage_inclusion'_compacts_map K').symm P (W.compacts_map_inclusion'_subset K')).inv =
    (W.supportedCechCohomologyRestrictIso n
        (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
        (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
      ((supportedCechCohomology X A n).map ((Compacts.toClosedsFunctor X).map
        (homOfLE (Compacts.map_mono W.inclusion' (map_continuous _) (leOfHom h))))).app P := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (W.supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrict n _ _
    (W.preimage_inclusion'_compacts_map K).symm P (W.preimage_inclusion'_compacts_map K').symm _
    _).symm

variable [HasColimitsOfShape (Compacts X) A]
  [HasColimitsOfShape (Compacts ((Opens.toTopCat X).obj W)) A]

/-- *Extension by zero on Čech cohomology with compact supports.* The map
$`H^n_c(W; P|_W) \longrightarrow H^n_c(X; P)` which on the classes supported in a compact subset
$`K` of {lean}`W` is the inverse of the excision isomorphism
$`H^n_{j(K)}(X; P) \cong H^n_K(W; P|_W)` followed by the structure map of $`j(K)`. -/
def compactSupportCechCohomologyExtend :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj W) A n).obj
        (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ⟶
      (compactSupportCechCohomology X A n).obj P :=
  compactSupportCechCohomologyDesc _ A n
    (fun K ↦ (W.supportedCechCohomologyRestrictIso n
        (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
        (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
      (compactSupportCechCohomologyι X A n (K.map W.inclusion' (map_continuous _))).app P)
    fun K K' h ↦ by
      rw [supportedCechCohomology_map_app_comp_supportedCechCohomologyRestrictIso_inv_assoc,
        supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app]

/-- On the classes supported in a compact subset {lean}`K` of {lean}`W`, extension by zero is the
inverse of the excision isomorphism $`H^n_{j(K)}(X; P) \cong H^n_K(W; P|_W)` followed by the
structure map of the compact subset $`j(K)` of {lean}`X`. -/
@[reassoc (attr := simp), elementwise nosimp]
theorem compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend
    (K : Compacts ((Opens.toTopCat X).obj W)) :
    (compactSupportCechCohomologyι _ A n K).app (W.isOpenEmbedding.isOpenMap.functor.op ⋙ P) ≫
        W.compactSupportCechCohomologyExtend n P =
      (W.supportedCechCohomologyRestrictIso n
          (K.map W.inclusion' (map_continuous _)).toCloseds K.toCloseds
          (W.preimage_inclusion'_compacts_map K).symm P (W.compacts_map_inclusion'_subset K)).inv ≫
        (compactSupportCechCohomologyι X A n
          (K.map W.inclusion' (map_continuous _))).app P :=
  compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyDesc _ _ _ _

/-- *Extension by zero is natural in the presheaf.* -/
@[reassoc]
theorem compactSupportCechCohomologyExtend_naturality {Q : (Opens X)ᵒᵖ ⥤ A} (α : P ⟶ Q) :
    (compactSupportCechCohomology ((Opens.toTopCat X).obj W) A n).map
        (Functor.whiskerLeft W.isOpenEmbedding.isOpenMap.functor.op α) ≫
      W.compactSupportCechCohomologyExtend n Q =
    W.compactSupportCechCohomologyExtend n P ≫ (compactSupportCechCohomology X A n).map α := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  rw [← (compactSupportCechCohomologyι _ A n K).naturality_assoc,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyExtend_assoc,
    ← (compactSupportCechCohomologyι X A n _).naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  -- the inverses of the restriction isomorphisms are natural in the presheaf
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (W.supportedCechCohomologyRestrict_naturality n _ _ _ P α).symm

end CompactSupports

end Cohomology

end TopologicalSpace.Opens
