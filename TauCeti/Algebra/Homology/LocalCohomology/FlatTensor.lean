/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Ext.FlatTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Local cohomology commutes with flat tensor products

Let $`R` be a Noetherian ring, $`J` an ideal of $`R`, $`M` an $`R`-module and $`N` a flat
$`R`-module. Mathlib defines the local cohomology module $`H^i_J(M)`, the image of $`M` under the
functor {name}`localCohomology` of $`J` and $`i` as the colimit over $`t` of the $`R`-modules
$`\operatorname{Ext}^i(R / J^t, M)`. Tensoring with $`N` commutes with this colimit, and on each
term
$`N \otimes_{R} \operatorname{Ext}^i(R / J^t, M) \cong \operatorname{Ext}^i(R / J^t, N \otimes_{R} M)`
because $`R / J^t` is a finite module ({name}`ModuleCat.tensorExtEquiv`), compatibly with the
transition maps. Hence $`N \otimes_{R} H^i_J(M) \cong H^i_J(N \otimes_{R} M)`
({forward}`localCohomology.tensorIso`). On the term of index $`t` it is the comparison
$`x \otimes e \mapsto e` followed by $`m \mapsto x \otimes m`
({forward}`localCohomology.whiskerLeft_ι_tensorIso_hom`).

For a flat ring map $`R \to S`, applied to $`N = S`, this computes $`S \otimes_{R} H^i_J(M)` as the
local cohomology over $`R` of the $`R`-module $`S \otimes_{R} M`. For instance, for a Noetherian
local ring $`A` with maximal ideal $`\mathfrak{m}` and its $`\mathfrak{m}`-adic completion
{forward_lean}`Â`, the local cohomology over $`A` of the $`A`-module {forward_lean}`Â` is
$`\hat{A} \otimes_{A} H^i_{\mathfrak{m}}(A)`, so it is killed by every element of $`A` that kills
$`H^i_{\mathfrak{m}}(A)`.

## References

* H. Matsumura, _Commutative Ring Theory_, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press (1986), Theorem 7.11, for the flat base change of $`\operatorname{Ext}`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace localCohomology

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (N : Type u) [AddCommGroup N]
  [Module R N] [Module.Flat R N] (J : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)

/-- The terms
$`N \otimes_{R} \operatorname{Ext}^i(R / J^t, M) \cong \operatorname{Ext}^i(R / J^t, N \otimes_{R} M)`
of the comparison, natural in $`t`. -/
private def tensorDiagramIso :
    (diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj M) ⋙
        tensorLeft (ModuleCat.of R N) ≅
      diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj (ModuleCat.of R (N ⊗[R] M)) :=
  NatIso.ofComponents
    (fun t ↦ (ModuleCat.tensorExtEquiv N (ModuleCat.of R (R ⧸ J ^ t.unop.unop)) M i).toModuleIso)
    fun _ ↦ by
      simp only [Functor.comp_map, evaluation_obj_map, Abelian.linearExtFunctor_map_app,
        curriedTensor_obj_map, LinearEquiv.toModuleIso_hom, ModuleCat.tensorExtEquiv_toLinearMap]
      -- The objects of the diagram are the groups `Extⁱ(R ⧸ Jᵗ, M)` only after unfolding
      -- `linearExtFunctor` and `evaluation`, so the goal is not type correct at the transparency
      -- of `rw` and `simp`, and `ModuleCat.hom_comp` and `ModuleCat.hom_whiskerLeft` do not
      -- rewrite it. Up to this unfolding, `N ◁ f` is `ofHom (f.hom.lTensor N)`
      -- (`ModuleCat.hom_whiskerLeft`), and the square is
      -- `ModuleCat.precompOfLinear_comp_tensorExt`.
      exact ModuleCat.hom_ext
        (ModuleCat.precompOfLinear_comp_tensorExt N (Abelian.Ext.mk₀ _) (zero_add i)).symm

/-- *Local cohomology commutes with flat tensor products.* For a flat module {lean}`N` over a
Noetherian ring {lean}`R`, $`N \otimes_{R} H^i_J(M) \cong H^i_J(N \otimes_{R} M)`. On each term
$`\operatorname{Ext}^i(R / J^t, M)` of the colimit defining $`H^i_J(M)`, it sends $`x \otimes e` to
$`e` followed by $`m \mapsto x \otimes m` ({forward}`localCohomology.whiskerLeft_ι_tensorIso_hom`).
-/
def tensorIso :
    ModuleCat.of R (N ⊗[R] (localCohomology J i).obj M) ≅
      (localCohomology J i).obj (ModuleCat.of R (N ⊗[R] M)) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (tensorLeft (ModuleCat.of R N))
      (isColimitOfPreserves ((evaluation _ _).obj M) (colimit.isColimit _)))
    (isColimitOfPreserves ((evaluation _ _).obj (ModuleCat.of R (N ⊗[R] M)))
      (colimit.isColimit _))
    (tensorDiagramIso N J i M)

/-- On the term $`\operatorname{Ext}^i(R / J^t, M)` of the colimit defining $`H^i_J(M)`, the
isomorphism $`N \otimes_{R} H^i_J(M) \cong H^i_J(N \otimes_{R} M)` is the comparison map
{name}`ModuleCat.tensorExt`, sending $`x \otimes e` to $`e` followed by $`m \mapsto x \otimes m`. -/
@[reassoc]
theorem whiskerLeft_ι_tensorIso_hom (t : ℕᵒᵖᵒᵖ) :
    ModuleCat.of R N ◁ (colimit.ι (diagram (idealPowersDiagram J) i) t).app M ≫
        (tensorIso N J i M).hom =
      ModuleCat.ofHom (ModuleCat.tensorExt N _ M i) ≫
        (colimit.ι (diagram (idealPowersDiagram J) i) t).app (ModuleCat.of R (N ⊗[R] M)) := by
  -- The legs of the cocones and the components of `tensorDiagramIso` have the stated sources and
  -- targets only after unfolding `mapCocone` and the diagram, so the goals are not type correct
  -- at the transparency of `rw` and `simp`. The leg of index `t` is handled by
  -- `IsColimit.comp_coconePointsIsoOfNatIso_hom`, and the component is identified with
  -- `ModuleCat.tensorExt` through `NatIso.ofComponents_hom_app`, `LinearEquiv.toModuleIso_hom` and
  -- `ModuleCat.tensorExtEquiv_toLinearMap`.
  rw [tensorIso]
  refine (IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ (tensorDiagramIso N J i M) t).trans ?_
  exact congrArg (· ≫ _) <| (NatIso.ofComponents_hom_app _ _ t).trans <|
    (LinearEquiv.toModuleIso_hom _).trans <|
      congrArg ModuleCat.ofHom ModuleCat.tensorExtEquiv_toLinearMap

end localCohomology
