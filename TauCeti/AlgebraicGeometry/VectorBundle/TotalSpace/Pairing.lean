/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The evaluation pairing between a vector bundle and its dual

For a finite locally free sheaf $`E` on a scheme $`X`, let
$`\mathbb{V}(E) = \operatorname{Spec}_X(\operatorname{Sym} E^\vee)` be its geometric total space and
$`\mathbb{V}(E^\vee)` that of its dual. This file constructs the evaluation pairing
$`\langle\ ,\ \rangle : \mathbb{V}(E) \times_X \mathbb{V}(E^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_X)`
over $`X` ({forward (full := TauCeti.AlgebraicGeometry.totalSpacePairing)}`totalSpacePairing`), with
values in the total space of the trivial line bundle, the additive group scheme $`\mathbb{G}_{a,X}`.
On points it is evaluation: for a scheme $`q : T \longrightarrow X` over $`X`, a point $`e` of
$`\mathbb{V}(E)` is a section $`s : \mathcal{O}_T \longrightarrow q^* E` and a point $`e'` of
$`\mathbb{V}(E^\vee)` is a linear functional $`\varphi : q^* E \longrightarrow \mathcal{O}_T`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv`,
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceDualHomEquiv`), and
$`\langle e, e'\rangle` is the point of $`\mathbb{V}(\mathcal{O}_X)` given by the function
$`\varphi \circ s = e'(e)`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_totalSpacePairing)}`totalSpaceHomEquiv_lift_comp_totalSpacePairing`).

The pairing is bilinear for the group and module structures of the total spaces over the affine
line: it is additive in each variable
({forward (full := TauCeti.AlgebraicGeometry.lift_add_left_comp_totalSpacePairing)}`lift_add_left_comp_totalSpacePairing`,
{forward (full := TauCeti.AlgebraicGeometry.lift_add_right_comp_totalSpacePairing)}`lift_add_right_comp_totalSpacePairing`),
vanishes when either argument lies on the zero section
({forward (full := TauCeti.AlgebraicGeometry.lift_zero_left_comp_totalSpacePairing)}`lift_zero_left_comp_totalSpacePairing`,
{forward (full := TauCeti.AlgebraicGeometry.lift_zero_right_comp_totalSpacePairing)}`lift_zero_right_comp_totalSpacePairing`)
and commutes with multiplication by functions in each variable
({forward (full := TauCeti.AlgebraicGeometry.lift_smul_left_comp_totalSpacePairing)}`lift_smul_left_comp_totalSpacePairing`,
{forward (full := TauCeti.AlgebraicGeometry.lift_smul_right_comp_totalSpacePairing)}`lift_smul_right_comp_totalSpacePairing`).
It satisfies the transpose law $`\langle f(e_1), e'_2\rangle = \langle e_1, f^\vee(e'_2)\rangle` for
a morphism $`f : E_1 \longrightarrow E_2`, on points
({forward (full := TauCeti.AlgebraicGeometry.lift_comp_map_comp_totalSpacePairing)}`lift_comp_map_comp_totalSpacePairing`)
and as an identity of morphisms
$`\mathbb{V}(E_1) \times_X \mathbb{V}(E_2^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_X)`
({forward (full := TauCeti.AlgebraicGeometry.map_whiskerRight_comp_totalSpacePairing)}`map_whiskerRight_comp_totalSpacePairing`).

The pairing is symmetric under biduality: identifying $`E` with its double dual $`E^{\vee\vee}` by
{name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso)}`FiniteLocallyFreeSheaf.evalIso`,
the pairing
$`\mathbb{V}(E^\vee) \times_X \mathbb{V}(E^{\vee\vee}) \longrightarrow \mathbb{V}(\mathcal{O}_X)` of
$`E^\vee` is the pairing of $`E` with its factors exchanged,
$`\langle e', e\rangle = \langle e, e'\rangle`, on points
({forward (full := TauCeti.AlgebraicGeometry.lift_comp_map_evalIso_hom_comp_totalSpacePairing)}`lift_comp_map_evalIso_hom_comp_totalSpacePairing`)
and as an identity of morphisms
({forward (full := TauCeti.AlgebraicGeometry.braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing)}`braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing`).

The pairing commutes with base change along $`f : Y \longrightarrow X`: the pairing of the
pulled-back bundle $`f^* E`, followed by the projection
$`\mathbb{V}(\mathcal{O}_Y) \cong \mathbb{V}(f^* \mathcal{O}_X) \longrightarrow \mathbb{V}(\mathcal{O}_X)`,
is the pairing of $`E` at the projections $`\mathbb{V}(f^* E) \longrightarrow \mathbb{V}(E)` and
$`\mathbb{V}((f^* E)^\vee) \cong \mathbb{V}(f^* E^\vee) \longrightarrow \mathbb{V}(E^\vee)`, on
points
({forward (full := TauCeti.AlgebraicGeometry.lift_totalSpacePullbackFst_comp_totalSpacePairing)}`lift_totalSpacePullbackFst_comp_totalSpacePairing`)
and as an identity of morphisms
({forward (full := TauCeti.AlgebraicGeometry.map_totalSpacePairing_comp_totalSpacePullbackFst)}`map_totalSpacePairing_comp_totalSpacePullbackFst`).

The pairing defines the kernel $`\langle\ ,\ \rangle^* \mathcal{L}_{\psi}` of the Fourier–Deligne
transform on the vector bundle $`\mathbb{V}(E)`: the transform pulls a complex back along the
projections of $`\mathbb{V}(E) \times_X \mathbb{V}(E^\vee)` and twists it by the pullback
$`\langle\ ,\ \rangle^* \mathcal{L}_{\psi}` along the pairing of an Artin–Schreier sheaf
$`\mathcal{L}_{\psi}` on $`\mathbb{G}_a`. The bilinearity and transpose laws are what make that
kernel multiplicative and compatible with linear maps, the symmetry under biduality makes the kernel
of the dual bundle $`\mathbb{V}(E^\vee)` the transpose of the kernel of $`\mathbb{V}(E)`, and the
base change of the pairing makes the kernel compatible with base change of the bundle.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.totalSpacePairing`: the pairing
  $`\mathbb{V}(E) \times_X \mathbb{V}(E^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_X)`;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceHomEquiv_lift_comp_totalSpacePairing`: on points it
  is evaluation of a linear functional at a section;
* {forward}`TauCeti.AlgebraicGeometry.lift_add_left_comp_totalSpacePairing`,
  {forward}`TauCeti.AlgebraicGeometry.lift_add_right_comp_totalSpacePairing`,
  {forward}`TauCeti.AlgebraicGeometry.lift_smul_left_comp_totalSpacePairing` and
  {forward}`TauCeti.AlgebraicGeometry.lift_smul_right_comp_totalSpacePairing`: bilinearity;
* {forward}`TauCeti.AlgebraicGeometry.map_whiskerRight_comp_totalSpacePairing`: the transpose law;
* {forward}`TauCeti.AlgebraicGeometry.braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing`:
  symmetry under biduality;
* {forward}`TauCeti.AlgebraicGeometry.lift_totalSpacePullbackFst_comp_totalSpacePairing` and
  {forward}`TauCeti.AlgebraicGeometry.map_totalSpacePairing_comp_totalSpacePullbackFst`: base
  change.

## References

* G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (1.2.1): the pairing and the Fourier kernel.
* N. Katz, G. Laumon, _Transformation de Fourier et majoration de sommes exponentielles_,
  Publ. Math. IHÉS 62 (1985), (2.1.1): the pairing, written $`\Sigma_i x_i x'_i` in coordinates.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

/-- *The evaluation pairing of a vector bundle with its dual.* The morphism
$`\langle\ ,\ \rangle : \mathbb{V}(E) \times_X \mathbb{V}(E^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_X)`
over {lean}`X` sending a pair of points, a section $`s` of $`q^* E` and a linear functional
$`\varphi` on $`q^* E`, to the function $`\varphi \circ s`
({forward}`totalSpaceHomEquiv_lift_comp_totalSpacePairing`). It is the point of
$`\mathbb{V}(\mathcal{O}_X)` over the product given by the universal pair of points, the two
projections. -/
def totalSpacePairing :
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) ⊗
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((totalSpaceScheme X).obj (𝟙_ (FiniteLocallyFreeSheaf X))) :=
  (totalSpaceHomEquiv (𝟙_ _) _).symm
    (totalSpaceHomEquiv E _ (fst _ _) ≫ totalSpaceDualHomEquiv E _ (snd _ _) ≫
      (Scheme.Modules.pullbackObjUnitIso _).inv)

/-- *The pairing on points is evaluation.* For a scheme $`q : T \longrightarrow X` over {lean}`X`, a
point {lean}`e` of $`\mathbb{V}(E)` and a point {lean}`e'` of $`\mathbb{V}(E^\vee)`, the point
$`\langle e, e'\rangle` of $`\mathbb{V}(\mathcal{O}_X)` has section
$`\varphi \circ s : \mathcal{O}_T \longrightarrow \mathcal{O}_T \cong q^* \mathcal{O}_X`, where $`s`
is the section of $`q^* E` of {lean}`e` and $`\varphi` the linear functional on $`q^* E` of
{lean}`e'`. Not a {tactic}`simp` lemma: {tactic}`simp` rewrites the unit object of finite locally
free sheaves in the type of the section, so the left-hand side is not in normal form. -/
theorem totalSpaceHomEquiv_lift_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceHomEquiv (𝟙_ _) T (lift e e' ≫ totalSpacePairing E) =
      totalSpaceHomEquiv E T e ≫ totalSpaceDualHomEquiv E T e' ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  -- Both sides are natural in the test scheme: write `e` and `e'` as the projections precomposed
  -- with `lift e e'` and pull back the section of the pairing at the universal point.
  have h₁ := (congrArg (totalSpaceHomEquiv (dual E) T) (lift_snd e e').symm).trans
    (totalSpaceHomEquiv_comp (dual E) (lift e e') (snd _ _))
  have h₂ := (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((toQuasicoherent X).obj (dual E)) T) (lift_fst e e').symm).trans
    (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp _ (lift e e') (fst _ _))
  have hP : totalSpaceHomEquiv (𝟙_ _) _ (totalSpacePairing E) =
      totalSpaceHomEquiv (dual E) _ (snd _ _) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) _
          (fst _ _) ≫ (Scheme.Modules.pullbackObjUnitIso _).inv := by
    rw [totalSpacePairing, Equiv.apply_symm_apply]
    exact (totalSpaceHomEquiv_dual_comp_functional_assoc E _ _ _).symm
  rw [totalSpaceHomEquiv_comp (𝟙_ _) (lift e e') (totalSpacePairing E), hP,
    ← totalSpaceHomEquiv_dual_comp_functional_assoc, h₁, h₂]
  exact Scheme.Modules.pullbackObjUnitIso_inv_conj_comp _ _ _ _ _ _

/-- The pairing on points, through the section of {lean}`e'` and the linear functional of {lean}`e`
on $`q^* E^\vee`; this is the form used for the second variable. -/
private theorem totalSpaceHomEquiv_lift_comp_totalSpacePairing' {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    totalSpaceHomEquiv (𝟙_ _) T (lift e e' ≫ totalSpacePairing E) =
      totalSpaceHomEquiv (dual E) T e' ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E)) T e ≫
          (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing, totalSpaceHomEquiv_dual_comp_functional_assoc]

/-- *The pairing is additive in the first variable*:
$`\langle e_1 + e_2, e'\rangle = \langle e_1, e'\rangle + \langle e_2, e'\rangle` for the fibrewise
additions of $`\mathbb{V}(E)` and of $`\mathbb{V}(\mathcal{O}_X)`. -/
theorem lift_add_left_comp_totalSpacePairing {T : Over X}
    (e₁ e₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift (e₁ + e₂) e' ≫ totalSpacePairing E =
      lift e₁ e' ≫ totalSpacePairing E + lift e₂ e' ≫ totalSpacePairing E := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_add]
  simp only [totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing]
  rw [← totalSpaceHomAddEquiv_apply E, map_add, Preadditive.add_comp, totalSpaceHomAddEquiv_apply,
    totalSpaceHomAddEquiv_apply]

/-- *The pairing is additive in the second variable*:
$`\langle e, e'_1 + e'_2\rangle = \langle e, e'_1\rangle + \langle e, e'_2\rangle` for the fibrewise
additions of $`\mathbb{V}(E^\vee)` and of $`\mathbb{V}(\mathcal{O}_X)`. -/
theorem lift_add_right_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e'₁ e'₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e (e'₁ + e'₂) ≫ totalSpacePairing E =
      lift e e'₁ ≫ totalSpacePairing E + lift e e'₂ ≫ totalSpacePairing E := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_add]
  simp only [totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  rw [← totalSpaceHomAddEquiv_apply (dual E), map_add, Preadditive.add_comp,
    totalSpaceHomAddEquiv_apply, totalSpaceHomAddEquiv_apply]

/-- *The pairing is linear in the first variable*:
$`\langle a \cdot e, e'\rangle = a \cdot \langle e, e'\rangle` for a function
$`a : T \longrightarrow \mathbb{A}^1_X`, with the scalar actions of the affine line on
$`\mathbb{V}(E)` and on $`\mathbb{V}(\mathcal{O}_X)`. -/
theorem lift_smul_left_comp_totalSpacePairing {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift (lift a e ≫ relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual E))) e' ≫
        totalSpacePairing E =
      lift a (lift e e' ≫ totalSpacePairing E) ≫
        relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (𝟙_ _))) := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine Eq.trans ?_
    (totalSpaceHomEquiv_lift_comp_smul (𝟙_ _) a (lift e e' ≫ totalSpacePairing E)).symm
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing E _ e').trans ?_
  refine (congrArg (· ≫ _) (totalSpaceHomEquiv_lift_comp_smul E a e)).trans ?_
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing]
  simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  -- the two sides differ only in writing `𝒪_X` as the unit of finite locally free sheaves
  rfl

/-- *The pairing is linear in the second variable*:
$`\langle e, a \cdot e'\rangle = a \cdot \langle e, e'\rangle` for a function
$`a : T \longrightarrow \mathbb{A}^1_X`, with the scalar actions of the affine line on
$`\mathbb{V}(E^\vee)` and on $`\mathbb{V}(\mathcal{O}_X)`. -/
theorem lift_smul_right_comp_totalSpacePairing {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e (lift a e' ≫
          relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (dual E)))) ≫
        totalSpacePairing E =
      lift a (lift e e' ≫ totalSpacePairing E) ≫
        relativeSpecSymmetricAlgebraSMul ((toQuasicoherent X).obj (dual (𝟙_ _))) := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine Eq.trans ?_
    (totalSpaceHomEquiv_lift_comp_smul (𝟙_ _) a (lift e e' ≫ totalSpacePairing E)).symm
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing' E e _).trans ?_
  refine (congrArg (· ≫ _) (totalSpaceHomEquiv_lift_comp_smul (dual E) a e')).trans ?_
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  simp only [Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
  -- the two sides differ only in writing `𝒪_X` as the unit of finite locally free sheaves
  rfl

/-- *The transpose law on points.* For a morphism $`f : E_1 \longrightarrow E_2`, a point {lean}`e`
of $`\mathbb{V}(E_1)` and a point {lean}`e'` of $`\mathbb{V}(E_2^\vee)`,
$`\langle f(e), e'\rangle = \langle e, f^\vee(e')\rangle`, where {lean}`f` and its dual
$`f^\vee : E_2^\vee \longrightarrow E_1^\vee` act on points through the induced maps of total
spaces.
-/
theorem lift_comp_map_comp_totalSpacePairing {E₁ E₂ : FiniteLocallyFreeSheaf X} (f : E₁ ⟶ E₂)
    {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E₁))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E₂))) :
    lift (e ≫ (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map f)) e' ≫
        totalSpacePairing E₂ =
      lift e (e' ≫ (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (dualFunctor.map f.op))) ≫ totalSpacePairing E₁ := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing E₂ _ e').trans
    (Eq.trans ?_ (totalSpaceHomEquiv_lift_comp_totalSpacePairing E₁ e _).symm)
  rw [totalSpaceHomEquiv_comp_map]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (totalSpaceDualHomEquiv_comp_map f T e').symm)))

/-- *The transpose law.* For a morphism $`f : E_1 \longrightarrow E_2`, the two morphisms
$`\mathbb{V}(E_1) \times_X \mathbb{V}(E_2^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_X)` obtained
by applying {lean}`f` to the first factor and pairing on {lean}`E₂`, or applying the dual
$`f^\vee : E_2^\vee \longrightarrow E_1^\vee` to the second factor and pairing on {lean}`E₁`, agree.
-/
theorem map_whiskerRight_comp_totalSpacePairing {E₁ E₂ : FiniteLocallyFreeSheaf X}
    (f : E₁ ⟶ E₂) :
    (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map f) ▷
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E₂)) ≫
        totalSpacePairing E₂ =
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E₁) ◁
        (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (dualFunctor.map f.op)) ≫ totalSpacePairing E₁ := by
  have h := lift_comp_map_comp_totalSpacePairing f (fst _ _) (snd _ _)
  rwa [← lift_whiskerRight, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp,
    Category.id_comp] at h

/-- The pairing vanishes on the zero section of $`\mathbb{V}(E)`: $`\langle0, e'\rangle = 0`. -/
@[simp]
theorem lift_zero_left_comp_totalSpacePairing {T : Over X}
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift 0 e' ≫ totalSpacePairing E = 0 := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_zero, totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing,
    ← totalSpaceHomAddEquiv_apply E, map_zero, Limits.zero_comp]

/-- The pairing vanishes on the zero section of $`\mathbb{V}(E^\vee)`: $`\langle e, 0\rangle = 0`.
-/
@[simp]
theorem lift_zero_right_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    lift e 0 ≫ totalSpacePairing E = 0 := by
  apply (totalSpaceHomAddEquiv (𝟙_ _) T).injective
  rw [map_zero, totalSpaceHomAddEquiv_apply, totalSpaceHomEquiv_lift_comp_totalSpacePairing',
    ← totalSpaceHomAddEquiv_apply (dual E), map_zero, Limits.zero_comp]

/-- *Symmetry of the pairing under biduality, on points.* For a point {lean}`e` of $`\mathbb{V}(E)`
and a point {lean}`e'` of $`\mathbb{V}(E^\vee)`, pairing {lean}`e'` with the image of {lean}`e` in
$`\mathbb{V}(E^{\vee\vee})` under the biduality $`E \cong E^{\vee\vee}` is pairing {lean}`e` with
{lean}`e'`: $`\langle e', e\rangle = \langle e, e'\rangle`. -/
theorem lift_comp_map_evalIso_hom_comp_totalSpacePairing {T : Over X}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E))) :
    lift e' (e ≫ (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (evalIso E).hom)) ≫ totalSpacePairing (dual E) =
      lift e e' ≫ totalSpacePairing E := by
  apply (totalSpaceHomEquiv (𝟙_ _) T).injective
  -- both sides are the linear functional of `e` evaluated at the section of `e'`
  refine (totalSpaceHomEquiv_lift_comp_totalSpacePairing (dual E) e' _).trans ?_
  refine Eq.trans ?_ (totalSpaceHomEquiv_lift_comp_totalSpacePairing E e e').symm
  refine Eq.trans ?_ (totalSpaceHomEquiv_dual_comp_functional_assoc E e e' _)
  exact congrArg (_ ≫ · ≫ _) (totalSpaceDualHomEquiv_comp_map_evalIso_hom E e)

/-- *Symmetry of the pairing under biduality.* Exchanging the factors of
$`\mathbb{V}(E) \times_X \mathbb{V}(E^\vee)`, identifying $`\mathbb{V}(E)` with
$`\mathbb{V}(E^{\vee\vee})` by the biduality $`E \cong E^{\vee\vee}` and pairing on $`E^\vee` is the
pairing on {lean}`E`. -/
theorem braiding_hom_comp_whiskerLeft_map_evalIso_hom_comp_totalSpacePairing :
    (β_ ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E))
          ((MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)))).hom ≫
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (dual E)) ◁
          (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (evalIso E).hom) ≫
        totalSpacePairing (dual E) =
      totalSpacePairing E := by
  have h := lift_comp_map_evalIso_hom_comp_totalSpacePairing E (fst _ _) (snd _ _)
  rwa [← lift_whiskerLeft, lift_snd_fst, lift_fst_snd, Category.id_comp, Category.assoc] at h

/-- For $`q : T \longrightarrow Y`, the section of $`(q \gg f)^* \mathcal{O}_X` of the pairing of
{lean}`E` at the projections to $`\mathbb{V}(E)` and $`\mathbb{V}(E^\vee)` of a point {lean}`e` of
$`\mathbb{V}(f^* E)` and a point {lean}`e'` of $`\mathbb{V}((f^* E)^\vee)` is the linear functional
of {lean}`e'` applied to the section of {lean}`e`, read through
$`\mathcal{O}_T \cong (q \gg f)^* \mathcal{O}_X`. -/
private theorem totalSpaceHomEquiv_lift_totalSpacePullbackFst_comp_totalSpacePairing
    {Y : Scheme.{u}} (f : Y ⟶ X) {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)
        (lift ((Over.map f).map e ≫ totalSpacePullbackFst f E)
          ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
            ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
            totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E) =
      totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e ≫
        totalSpaceDualHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e' ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map f).obj T).hom).inv := by
  -- the section of the projection of `e'` is the section of `e'`, through `(f^* E)^∨ ≅ f^* E^∨`
  have hsec : totalSpaceHomEquiv (dual E) ((Over.map f).obj T)
      ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
        ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
        totalSpacePullbackFst f (dual E)) =
      totalSpaceHomEquiv (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)) T e' ≫
        (Scheme.Modules.pullback T.hom).map ((pullbackDualIso f E).inv.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E))) ≫
        (Scheme.Modules.pullbackComp T.hom f).hom.app (dual E).obj := by
    rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst, totalSpaceHomEquiv_comp_map,
      Functor.map_comp, eqToHom_map]
    simp only [Category.assoc]
  have hA : totalSpaceHomEquiv (dual E) ((Over.map f).obj T)
        ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv ((toQuasicoherent X).obj (dual E))
          ((Over.map f).obj T) ((Over.map f).map e ≫ totalSpacePullbackFst f E) =
      totalSpaceHomEquiv (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)) T e' ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv
          ((toQuasicoherent Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E))) T e := by
    rw [hsec, relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_totalSpacePullbackFst]
    -- the composition comparisons cancel, and so do the two identifications of `(f^* E)^∨`
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      ← pullbackDualIso_hom_hom, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  -- the pairing at the projected points, through the linear functional of the projection of `e`
  rw [totalSpaceHomEquiv_lift_comp_totalSpacePairing']
  exact ((reassoc_of% hA) _).trans (totalSpaceHomEquiv_dual_comp_functional_assoc _ e e' _)

/-- For $`q : T \longrightarrow Y`, the section of $`(q \gg f)^* \mathcal{O}_X` of the projection to
$`\mathbb{V}(\mathcal{O}_X)` of the pairing of $`f^* E` at $`(e, e')` is the linear functional of
{lean}`e'` applied to the section of {lean}`e`, read through
$`\mathcal{O}_T \cong (q \gg f)^* \mathcal{O}_X`. -/
private theorem totalSpaceHomEquiv_map_totalSpacePairing_comp_totalSpacePullbackFst
    {Y : Scheme.{u}} (f : Y ⟶ X) {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)
        ((Over.map f).map (lift e e' ≫
          totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
          (MorphismProperty.Over.forget _ _ Y).map
            ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _)) =
      totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e ≫
        totalSpaceDualHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T e' ≫
        (Scheme.Modules.pullbackObjUnitIso ((Over.map f).obj T).hom).inv := by
  rw [totalSpaceHomEquiv_map_comp_totalSpacePullbackFst, ← Category.assoc (lift e e'),
    totalSpaceHomEquiv_comp_map, totalSpaceHomEquiv_lift_comp_totalSpacePairing,
    pullbackUnitIso_inv_hom]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact congrArg (_ ≫ _ ≫ ·) (Scheme.Modules.pullbackObjUnitIso_inv_comp T.hom f)

section BaseChange

variable {Y : Scheme.{u}} (f : Y ⟶ X)

/-- *Base change of the pairing, on points.* For $`f : Y \longrightarrow X`, a scheme
$`q : T \longrightarrow Y` over {lean}`Y`, a point {lean}`e` of $`\mathbb{V}(f^* E)` and a point
{lean}`e'` of $`\mathbb{V}((f^* E)^\vee)`, project {lean}`e` to $`\mathbb{V}(E)` and {lean}`e'`,
through $`(f^* E)^\vee \cong f^* E^\vee`, to $`\mathbb{V}(E^\vee)`. The pairing of {lean}`E` at the
projected points is the projection to $`\mathbb{V}(\mathcal{O}_X)` of the pairing of $`f^* E` at
$`(e, e')`, through $`\mathcal{O}_Y \cong f^* \mathcal{O}_X`. -/
theorem lift_totalSpacePullbackFst_comp_totalSpacePairing {T : Over Y}
    (e : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj ((FiniteLocallyFreeSheaf.pullback f).obj E)))
    (e' : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj
      ((totalSpaceScheme Y).obj (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)))) :
    lift ((Over.map f).map e ≫ totalSpacePullbackFst f E)
        ((Over.map f).map (e' ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E =
      (Over.map f).map (lift e e' ≫ totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
        (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _) :=
  -- both sides have the section `φ ∘ s` of the pairing of `f^* E` at `(e, e')`
  (totalSpaceHomEquiv (𝟙_ _) ((Over.map f).obj T)).injective
    ((totalSpaceHomEquiv_lift_totalSpacePullbackFst_comp_totalSpacePairing E f e e').trans
      (totalSpaceHomEquiv_map_totalSpacePairing_comp_totalSpacePullbackFst E f e e').symm)

/-- *Base change of the pairing.* For $`f : Y \longrightarrow X`, the pairing
$`\mathbb{V}(f^* E) \times_Y \mathbb{V}((f^* E)^\vee) \longrightarrow \mathbb{V}(\mathcal{O}_Y)` of
the pulled-back bundle, followed by the projection
$`\mathbb{V}(\mathcal{O}_Y) \cong \mathbb{V}(f^* \mathcal{O}_X) \longrightarrow \mathbb{V}(\mathcal{O}_X)`,
is the pairing of {lean}`E` composed with the projections
$`\mathbb{V}(f^* E) \longrightarrow \mathbb{V}(E)` and
$`\mathbb{V}((f^* E)^\vee) \cong \mathbb{V}(f^* E^\vee) \longrightarrow \mathbb{V}(E^\vee)` of the
two factors. -/
theorem map_totalSpacePairing_comp_totalSpacePullbackFst :
    (Over.map f).map (totalSpacePairing ((FiniteLocallyFreeSheaf.pullback f).obj E) ≫
        (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackUnitIso f).inv)) ≫
        totalSpacePullbackFst f (𝟙_ _) =
      lift ((Over.map f).map (fst _ _) ≫ totalSpacePullbackFst f E)
        ((Over.map f).map (snd _ _ ≫ (MorphismProperty.Over.forget _ _ Y).map
          ((totalSpaceScheme Y).map (pullbackDualIso f E).inv)) ≫
          totalSpacePullbackFst f (dual E)) ≫ totalSpacePairing E := by
  have h := lift_totalSpacePullbackFst_comp_totalSpacePairing E f (fst _ _) (snd _ _)
  rw [lift_fst_snd, Category.id_comp] at h
  exact h.symm

end BaseChange

end

end TauCeti.AlgebraicGeometry
