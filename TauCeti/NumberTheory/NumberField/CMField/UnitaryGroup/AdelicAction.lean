/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of the adelic unitary group on adelic vectors

The adelic unitary group $`G(s) = G_{\infty}(s) \times G_f` acts on the adelic vectors
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` componentwise by matrices.
The action preserves the adelic Heisenberg datum
$`\beta_s(x, y) = \psi(t \cdot y^* \varepsilon_s x)`: the infinite component preserves the form
$`\varepsilon_s = \operatorname{diag}(s)` by definition of $`G_{\infty}(s)`, and the finite
component is unitary. This is the invariance of the datum required of the Weil multiplier of
$`G(s)`.

The action is adapted from the source's [distributive action][AdelicRepresentation-174] of
$`G(s)` on $`\mathbb{A}^{n}`, here on
$`E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}`, and its invariance is the invariance field of
the source's adelic action structure, both in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation] of
[lsernau/grh-lean][weil] at [72fead1][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[weil]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean

## Main declarations

* {forward}`TauCeti.adelicUnitaryGroup.instDistribMulActionInfinite`,
  {forward (full := TauCeti.adelicUnitaryGroup.instDistribMulActionFinite)}`instDistribMulActionFinite`:
  $`G(s)` acts on $`E_{\infty}^{\iota}` and $`\mathbb{A}_f^{\iota}` through its components, hence on
  $`\mathbb{A}^{\iota}` componentwise, and the action is continuous componentwise
  ({forward (full := TauCeti.adelicUnitaryGroup.instContinuousSMulInfinite)}`instContinuousSMulInfinite`,
  {forward (full := TauCeti.adelicUnitaryGroup.instContinuousSMulFinite)}`instContinuousSMulFinite`).
* {forward}`TauCeti.infiniteHeisenbergDatum_unitary_smul_smul`,
  {forward}`TauCeti.finiteHeisenbergDatum_unitary_smul_smul`: the infinite and finite data are
  invariant under $`G_{\infty}(s)` and $`G_f`.
* {forward}`TauCeti.adelicUnitaryGroup.smul_def`:
  $`g \cdot (x_{\infty}, x_f) = (g_{\infty} \cdot x_{\infty}, g_f \cdot x_f)`, through
  {name (full := TauCeti.adelicUnitaryGroup.infinitePart)}`adelicUnitaryGroup.infinitePart` and
  {name (full := TauCeti.adelicUnitaryGroup.finitePart)}`adelicUnitaryGroup.finitePart`, and
  {forward}`TauCeti.adelicUnitaryGroup.smul_eq_mulVec`:
  $`g \cdot (x_{\infty}, x_f) = (g_{\infty} x_{\infty}, g_f x_f)` (matrix-vector products).
* {forward}`TauCeti.adelicHeisenbergDatum_smul_smul`: the adelic datum is invariant under $`G(s)`.

[AdelicRepresentation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[AdelicRepresentation-174]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/AdelicRepresentation.lean#L174
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ}

/-- The infinite Heisenberg datum of signs {lean}`s` is invariant under $`G_{\infty}(s)`. -/
@[simp↓]
theorem infiniteHeisenbergDatum_unitary_smul_smul (t : InfiniteAdeleRing E)
    (ht : t ∈ skewAdjoint (InfiniteAdeleRing E)) (g : infiniteAdelicUnitaryGroup E s)
    (x y : ι → InfiniteAdeleRing E) :
    infiniteHeisenbergDatum ι t ht s (g • x) (g • y) = infiniteHeisenbergDatum ι t ht s x y := by
  simp only [Subgroup.smul_def, infiniteHeisenbergDatum_apply, Units.smul_def,
    Matrix.smul_eq_mulVec, mem_unitaryGroupOf_iff_forall_dotProduct.mp g.property]

/-- The finite Heisenberg datum is invariant under the finite adelic unitary group $`G_f`. -/
@[simp↓]
theorem finiteHeisenbergDatum_unitary_smul_smul (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E])
    (g : finiteAdelicUnitaryGroup E ι) (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht (g • x) (g • y) = finiteHeisenbergDatum ι t ht x y := by
  simp only [Subgroup.smul_def, finiteHeisenbergDatum_apply, Units.smul_def,
    Matrix.smul_eq_mulVec, star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property)]

namespace adelicUnitaryGroup

/-- The adelic unitary group $`G(s)` acts on $`E_{\infty}^{\iota}` by matrices, through its infinite
component $`g_{\infty}`. -/
noncomputable instance instDistribMulActionInfinite :
    DistribMulAction (adelicUnitaryGroup E s) (ι → InfiniteAdeleRing E) :=
  DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype)

/-- The adelic unitary group $`G(s)` acts on $`\mathbb{A}_f^{\iota}` by matrices, through its finite
component $`g_f`. Together with {name}`instDistribMulActionInfinite`, $`G(s)` acts on the adelic
vectors $`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` componentwise
({name}`Prod.distribMulAction`),
$`(g_{\infty}, g_f) \cdot (x_{\infty}, x_f) = (g_{\infty} x_{\infty}, g_f x_f)`. -/
noncomputable instance instDistribMulActionFinite :
    DistribMulAction (adelicUnitaryGroup E s) (ι → 𝔸ᶠ[E]) :=
  DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp (adelicUnitaryGroup E s).subtype)

/-- $`g \in G(s)` acts on $`E_{\infty}^{\iota}` through its infinite component
$`g_{\infty} \in G_{\infty}(s)`. -/
@[simp]
theorem smul_infinite_def (g : adelicUnitaryGroup E s) (x : ι → InfiniteAdeleRing E) :
    g • x = infinitePart E s g • x := by
  rw [Subgroup.smul_def, coe_infinitePart]
  -- `instDistribMulActionInfinite` acts through the first projection.
  rfl

/-- $`g \in G(s)` acts on $`\mathbb{A}_f^{\iota}` through its finite component $`g_f \in G_f`. -/
@[simp]
theorem smul_finite_def (g : adelicUnitaryGroup E s) (x : ι → 𝔸ᶠ[E]) :
    g • x = finitePart E s g • x := by
  rw [Subgroup.smul_def, coe_finitePart]
  -- `instDistribMulActionFinite` acts through the second projection.
  rfl

/-- $`g \in G(s)` acts on $`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` by
$`(g_{\infty} x_{\infty}, g_f x_f)`. -/
theorem smul_def (g : adelicUnitaryGroup E s) (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    g • x = (infinitePart E s g • x.1, finitePart E s g • x.2) :=
  Prod.ext (smul_infinite_def g x.1) (smul_finite_def g x.2)

/-- $`g \in G(s)` acts on $`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` by
matrix-vector multiplication in each component:
$`g \cdot (x_{\infty}, x_f) = (g_{\infty} x_{\infty}, g_f x_f)` (matrix-vector products). -/
theorem smul_eq_mulVec (g : adelicUnitaryGroup E s)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    g • x = (((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι _) *ᵥ x.1,
      ((g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι _) *ᵥ x.2) := by
  rw [smul_def, Subgroup.smul_def, Subgroup.smul_def, coe_infinitePart, coe_finitePart,
    Units.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.smul_eq_mulVec]

/-- The action of $`G(s)` on $`E_{\infty}^{\iota}` is jointly continuous. -/
instance instContinuousSMulInfinite :
    ContinuousSMul (adelicUnitaryGroup E s) (ι → InfiniteAdeleRing E) where
  continuous_smul := by
    simp only [smul_infinite_def, Subgroup.smul_def, coe_infinitePart, Units.smul_def,
      Matrix.smul_eq_mulVec]
    fun_prop

/-- The action of $`G(s)` on $`\mathbb{A}_f^{\iota}` is jointly continuous; with
{name}`instContinuousSMulInfinite`, {name}`Prod.continuousSMul` makes the action on
$`\mathbb{A}^{\iota}` jointly continuous. -/
instance instContinuousSMulFinite : ContinuousSMul (adelicUnitaryGroup E s) (ι → 𝔸ᶠ[E]) where
  continuous_smul := by
    simp only [smul_finite_def, Subgroup.smul_def, coe_finitePart, Units.smul_def,
      Matrix.smul_eq_mulVec]
    fun_prop

end adelicUnitaryGroup

/-- *The adelic Heisenberg datum is invariant under $`G(s)`*:
$`\beta_s(g x, g y) = \beta_s(x, y)`. -/
@[simp↓]
theorem adelicHeisenbergDatum_smul_smul (t : E) (ht : t ∈ skewAdjoint E)
    (g : adelicUnitaryGroup E s) (x y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s (g • x) (g • y) = adelicHeisenbergDatum ι t ht s x y := by
  simp only [adelicHeisenbergDatum_eq_prod, HeisenbergDatum.prod_apply, adelicUnitaryGroup.smul_def,
    infiniteHeisenbergDatum_unitary_smul_smul, finiteHeisenbergDatum_unitary_smul_smul]

end TauCeti
