/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Polar.GLSymplectic
public import TauCeti.Geometry.Lie.Exponential.Matrix.Symplectic
public import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartan decompositions of the real symplectic group and of the realified
$`\operatorname{GL}(n, \mathbb{C})`

Two closed subgroups $`H` of
$`\operatorname{GL}(2n, \mathbb{R}) = \operatorname{GL} (n \oplus n) \mathbb{R}` have the realified
unitary group $`U(n)` as their orthogonal part $`H \cap O(2n)`: the real symplectic group
$`\operatorname{Sp}(2n, \mathbb{R})` ({name}`TauCeti.GLSymplectic.inf_unitarySubgroup`) and the
realification $`C_{\mathbb{R}}` of $`\operatorname{GL}(n, \mathbb{C})`, the invertible real matrices
commuting with $`J` ({name}`Matrix.GeneralLinearGroup.unitarySubgroup_inf_range_realify`). Both are
stable under transposition ({name}`TauCeti.GLSymplectic.star_mem`,
{name}`Matrix.GeneralLinearGroup.star_mem_range_realify`). This file proves their global Cartan
decompositions

$`U(n) \times \mathfrak{p}_H \simeq_t H`,  $`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X`,

where $`\mathfrak{p}_H` is the space of symmetric matrices in the Lie algebra of $`H`: the symmetric
matrices in the symplectic Lie algebra $`\mathfrak{sp}(2n, \mathbb{R})` for
$`H = \operatorname{Sp}(2n, \mathbb{R})`, and the symmetric matrices commuting with $`J` for
$`H = C_{\mathbb{R}}`. The unitary factor of $`A \in H` is the orthogonal polar factor of $`A`, so
for $`\operatorname{Sp}(2n, \mathbb{R})` it is the factor {name}`TauCeti.GLSymplectic.polarUnitary`
of the direct polar argument, and the symmetric factor is the logarithm $`\log \sqrt{A^T A}` of its
positive polar factor.

Both decompositions instantiate {name}`Subgroup.cartanHomeomorph`, which needs two inputs. The
subgroup must be closed under transposition, and an exponential $`\exp X` of a symmetric matrix $`X`
may lie in $`H` only when the whole line $`\exp(t(X))` does. The second input holds because the
logarithm inverts the exponential on symmetric matrices:

* $`\exp X` commutes with $`J` exactly when $`X` does, since $`X = \log(\exp X)` lies in the
  functional calculus of $`\exp X` ({name}`Matrix.IsHermitian.commute_exp_iff`);
* $`\exp X` is symplectic exactly when $`X \in \mathfrak{sp}(2n, \mathbb{R})`, since then
  $`\exp X = (\exp X)^T = J (\exp X)^{-1} J^{-1} = \exp (J (-X) J^{-1})` with $`J (-X) J^{-1}`
  symmetric, as $`J` is orthogonal, and the exponential is injective on symmetric matrices
  ({name}`Matrix.IsHermitian.exp_mem_symplecticGroup_iff`).

The compact factor $`\{u \in O(2n) \mid u \in H\}` produced by the generic theorem is then
identified with $`U(n)` by realification
({name}`Matrix.GeneralLinearGroup.realifyUnitaryHomeomorph`).

## Main results

* {forward}`TauCeti.GLSymplectic.cartanHomeomorph`: the Cartan decomposition
  $`U(n) \times (\mathfrak{sp}(2n, \mathbb{R}) \cap \operatorname{Sym}) \simeq_t \operatorname{Sp}(2n, \mathbb{R})`,
  with
  {forward}`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst`
  comparing its unitary factor with {name}`TauCeti.GLSymplectic.polarUnitary`.
* {forward}`Matrix.GeneralLinearGroup.realifyCartanHomeomorph`: the Cartan decomposition
  $`U(n) \times \{X \in \operatorname{Sym} \mid J X = X J\} \simeq_t C_{\mathbb{R}}`.
* {forward}`TauCeti.GLSymplectic.leftCartanHomeomorph`: the Cartan decomposition of
  $`\operatorname{Sp}(2n, \mathbb{R})` in the other factor order,
  $`(X, U) \mapsto \exp X \cdot \operatorname{realify}(U)`, which is the polar decomposition
  $`A = P U` with $`P = \exp X = \sqrt{A A^T}`
  ({forward}`TauCeti.GLSymplectic.exp_leftCartanHomeomorph_symm_apply_fst`) and $`U` the orthogonal
  polar factor ({forward}`TauCeti.GLSymplectic.realify_leftCartanHomeomorph_symm_apply_snd`). It is
  obtained from {forward}`TauCeti.GLSymplectic.cartanHomeomorph` by inversion,
  $`(\operatorname{realify}(U^{-1}) \cdot \exp(-X))^{-1} = \exp X \cdot \operatorname{realify}(U)`.
* {forward}`Matrix.GeneralLinearGroup.sqrt_mul_star_eq_exp_and_polarUnitary_eq_realify`: a
  factorization $`A = \exp X \cdot \operatorname{realify}(U)` with $`X` symmetric and $`U` unitary
  is the polar decomposition of $`A`.
* {forward}`TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff`: the symmetric part
  {name}`Subgroup.hermitianLieSubmodule` of the Lie algebra of $`\operatorname{Sp}(2n, \mathbb{R})`
  consists of the symmetric matrices in $`\mathfrak{sp}(2n, \mathbb{R})`.
* {forward}`Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff`: the symmetric
  part of the Lie algebra of the realified $`\operatorname{GL}(n, \mathbb{C})` consists of the
  symmetric matrices commuting with $`J`.

## References

* Anthony W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter I, Section 17 (global Cartan decomposition of a closed linear
  group stable under transpose) and Chapter VI, Section 2.
* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (Proposition 2.2.4
  and Lemma 2.2.11 on $`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n) = U(n)` and polar factors of
  symplectic matrices).
-/

public section

noncomputable section

open TauCeti
open scoped MatrixOrder

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

-- `TauCeti.expUnit` is stated for normed `ℚ`-algebras; the `ℓ²` operator norm gives a normed
-- `ℝ`-algebra, whose scalars this instance restricts.
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable (n) in
/-- *The Cartan decomposition of the real symplectic group*: the map
$`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X` is a homeomorphism from the product of the
unitary group $`U(n)` and the symmetric matrices in the symplectic Lie algebra
$`\mathfrak{sp}(2n, \mathbb{R})` onto $`\operatorname{Sp}(2n, \mathbb{R})`.

The unitary factor of $`A` is its orthogonal polar factor {name}`TauCeti.GLSymplectic.polarUnitary`
({forward}`TauCeti.GLSymplectic.unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst`),
and the symmetric factor is the logarithm of its positive polar factor $`\sqrt{A^T A}`. -/
def cartanHomeomorph :
    unitaryGroup n ℂ × {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ LieAlgebra.Symplectic.sp n ℝ} ≃ₜ
      GLSymplectic n ℝ := by
  -- The general statement needs a complete normed `ℝ`-algebra with an isometric functional
  -- calculus, which `Matrix (n ⊕ n) (n ⊕ n) ℝ` is for the scoped `ℓ²` operator norm.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  have hline (x : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
      (∀ t : ℝ, expUnit (t • x) ∈ GLSymplectic n ℝ) ↔ x ∈ LieAlgebra.Symplectic.sp n ℝ := by
    simp only [mem_iff_mem_symplecticGroup, expUnit_coe]
    exact forall_exp_smul_mem_symplecticGroup_iff_mem_sp x
  let eP : {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ LieAlgebra.Symplectic.sp n ℝ} ≃ₜ
      {x : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        ∀ t : ℝ, expUnit (t • (x : Matrix (n ⊕ n) (n ⊕ n) ℝ)) ∈ GLSymplectic n ℝ} :=
    { toFun X := ⟨X.val, (hline _).2 X.property⟩
      invFun x := ⟨x.val, (hline _).1 x.property⟩
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  exact ((realifyUnitaryHomeomorph inf_unitarySubgroup).prodCongr eP).trans
    ((GLSymplectic n ℝ).cartanHomeomorph (fun _ ↦ star_mem) fun x hx h ↦ (hline x).2
      ((IsHermitian.exp_mem_symplecticGroup_iff hx.isHermitian).1 (by simpa using h)))

/-- The Cartan decomposition map of $`\operatorname{Sp}(2n, \mathbb{R})` sends $`(U, X)` to
$`\operatorname{realify}(U) \cdot \exp X`. -/
@[simp]
theorem val_cartanHomeomorph_apply
    (p : unitaryGroup n ℂ × {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
      (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ LieAlgebra.Symplectic.sp n ℝ}) :
    ((cartanHomeomorph n p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify *
        NormedSpace.exp
          ((p.2 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [cartanHomeomorph]

/-- The unitary factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})`
realifies to the orthogonal polar factor of {lean}`A`. -/
@[simp]
theorem realify_cartanHomeomorph_symm_apply_fst (A : GLSymplectic n ℝ) :
    ((((cartanHomeomorph n).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [cartanHomeomorph]

/-- The unitary factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})` is
the orthogonal polar factor {lean}`TauCeti.GLSymplectic.polarUnitary A`, under the identification
{name}`Matrix.unitaryGroupEquivSymplecticInfOrthogonal` of $`U(n)` with
$`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`. -/
theorem unitaryGroupEquivSymplecticInfOrthogonal_cartanHomeomorph_symm_apply_fst
    (A : GLSymplectic n ℝ) :
    unitaryGroupEquivSymplecticInfOrthogonal ((cartanHomeomorph n).symm A).1 = polarUnitary A :=
  Subtype.ext (Units.ext (by simp))

/-- The symmetric factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})`
is the logarithm of its positive polar factor $`\sqrt{A^T A}`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_snd (A : GLSymplectic n ℝ) :
    ((((cartanHomeomorph n).symm A).2 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [cartanHomeomorph, CFC.log]

end TauCeti.GLSymplectic

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

-- `TauCeti.expUnit` is stated for normed `ℚ`-algebras; the `ℓ²` operator norm gives a normed
-- `ℝ`-algebra, whose scalars this instance restricts.
attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable (n) in
/-- *The Cartan decomposition of the realified complex general linear group*: the map
$`(U, X) \mapsto \operatorname{realify}(U) \cdot \exp X` is a homeomorphism from the product of the
unitary group $`U(n)` and the symmetric real matrices commuting with {name}`J` onto the subgroup of
{lean}`GL (n ⊕ n) ℝ` of invertible real matrices commuting with {name}`J`, the realification of
$`\operatorname{GL}(n, \mathbb{C})`.

The unitary factor of $`A` realifies to its orthogonal polar factor, and the symmetric factor is the
logarithm of its positive polar factor $`\sqrt{A^T A}`. -/
def realifyCartanHomeomorph :
    unitaryGroup n ℂ × {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        Commute (J n ℝ) (X : Matrix (n ⊕ n) (n ⊕ n) ℝ)} ≃ₜ
      (realify n ℂ).range := by
  -- The general statement needs a complete normed `ℝ`-algebra with an isometric functional
  -- calculus, which `Matrix (n ⊕ n) (n ⊕ n) ℝ` is for the scoped `ℓ²` operator norm.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  have hline {x : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hx : x.IsHermitian) :
      (∀ t : ℝ, expUnit (t • x) ∈ (realify n ℂ).range) ↔ Commute (J n ℝ) x := by
    simp only [mem_range_realify_iff, expUnit_coe]
    exact ⟨fun h ↦ hx.commute_exp_iff.1 (by simpa using h 1),
      fun h t ↦ (h.smul_right t).exp_right⟩
  let eP : {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        Commute (J n ℝ) (X : Matrix (n ⊕ n) (n ⊕ n) ℝ)} ≃ₜ
      {x : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        ∀ t : ℝ, expUnit (t • (x : Matrix (n ⊕ n) (n ⊕ n) ℝ)) ∈ (realify n ℂ).range} :=
    { toFun X := ⟨X.val, (hline (isHermitian_iff_isSelfAdjoint.2 X.val.property)).2 X.property⟩
      invFun x := ⟨x.val, (hline (isHermitian_iff_isSelfAdjoint.2 x.val.property)).1 x.property⟩
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }
  exact ((realifyUnitaryHomeomorph (inf_comm (realify n ℂ).range _ ▸
      unitarySubgroup_inf_range_realify)).prodCongr eP).trans
    ((realify n ℂ).range.cartanHomeomorph (fun _ ↦ star_mem_range_realify) fun x hx h ↦
      (hline hx.isHermitian).2 ((IsHermitian.commute_exp_iff hx.isHermitian).1
        (by simpa using mem_range_realify_iff.1 h)))

/-- The Cartan decomposition map of the realified $`\operatorname{GL}(n, \mathbb{C})` sends
$`(U, X)` to $`\operatorname{realify}(U) \cdot \exp X`. -/
@[simp]
theorem val_realifyCartanHomeomorph_apply
    (p : unitaryGroup n ℂ × {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
      Commute (J n ℝ) (X : Matrix (n ⊕ n) (n ⊕ n) ℝ)}) :
    ((realifyCartanHomeomorph n p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      (p.1 : Matrix n n ℂ).realify *
        NormedSpace.exp
          ((p.2 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [realifyCartanHomeomorph]

/-- The unitary factor of the Cartan decomposition of an element {lean}`A` of the realified
$`\operatorname{GL}(n, \mathbb{C})` realifies to the orthogonal polar factor of {lean}`A`. -/
@[simp]
theorem realify_realifyCartanHomeomorph_symm_apply_fst (A : (realify n ℂ).range) :
    ((((realifyCartanHomeomorph n).symm A).1 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [realifyCartanHomeomorph]

/-- The symmetric factor of the Cartan decomposition of an element {lean}`A` of the realified
$`\operatorname{GL}(n, \mathbb{C})` is the logarithm of its positive polar factor $`\sqrt{A^T A}`.
-/
@[simp]
theorem coe_realifyCartanHomeomorph_symm_apply_snd (A : (realify n ℂ).range) :
    ((((realifyCartanHomeomorph n).symm A).2 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  simp [realifyCartanHomeomorph, CFC.log]

/-- A factorization $`A = \exp X \cdot \operatorname{realify}(U)` of a real invertible matrix, with
{lean}`X` symmetric and {lean}`U` complex unitary, is its polar decomposition $`A = P U`: the
positive factor $`\sqrt{A A^T}` is $`\exp X` and the orthogonal factor is {forward_lean}`realify U`.
-/
theorem sqrt_mul_star_eq_exp_and_polarUnitary_eq_realify {A : GL (n ⊕ n) ℝ}
    {X : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hX : X.IsHermitian) (U : unitaryGroup n ℂ)
    (hA : (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) = NormedSpace.exp X * (U : Matrix n n ℂ).realify) :
    CFC.sqrt ((A : Matrix (n ⊕ n) (n ⊕ n) ℝ) * star (A : Matrix (n ⊕ n) (n ⊕ n) ℝ)) =
        NormedSpace.exp X ∧
      (A.polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) = (U : Matrix n n ℂ).realify := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n ⊕ n) (𝕜 := ℝ)
  have hU : (U : Matrix n n ℂ).realify ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
    realify_mem_orthogonalGroup_iff.2 U.property
  have h := (Units.mul_eq_iff_sqrt_mul_star_eq_and_polarUnitary_eq A
    (nonneg_iff_posSemidef.2 hX.posDef_exp.posSemidef) (v := ⟨_, hU⟩)).1 hA.symm
  exact ⟨h.1, congrArg Subtype.val h.2⟩

end Matrix.GeneralLinearGroup

/-! ### The Cartan decomposition of $`\operatorname{Sp}(2n, \mathbb{R})` in the order
$`A = \exp X \cdot U` -/

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- *The Cartan decomposition of the real symplectic group in the polar order $`A = P U`*: the map
$`(X, U) \mapsto \exp X \cdot \operatorname{realify}(U)` is a homeomorphism from the product of the
symmetric matrices in the symplectic Lie algebra $`\mathfrak{sp}(2n, \mathbb{R})` and the unitary
group $`U(n)` onto $`\operatorname{Sp}(2n, \mathbb{R})`.

For $`A \in \operatorname{Sp}(2n, \mathbb{R})`, $`\exp X` is the positive polar factor
$`\sqrt{A A^T}` ({forward}`TauCeti.GLSymplectic.exp_leftCartanHomeomorph_symm_apply_fst`) and
{forward_lean}`realify U` is the orthogonal polar factor
({forward}`TauCeti.GLSymplectic.realify_leftCartanHomeomorph_symm_apply_snd`). Compare
{name}`TauCeti.GLSymplectic.cartanHomeomorph`, the other factor order $`A = U \exp X'`, which has
the same unitary factor and $`\exp X' = \sqrt{A^T A}`. -/
def leftCartanHomeomorph :
    {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
        (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ LieAlgebra.Symplectic.sp n ℝ} × unitaryGroup n ℂ ≃ₜ
      GLSymplectic n ℝ :=
  -- `(X, U) ↦ (realify U⁻¹ * exp (-X))⁻¹`
  ((Homeomorph.prodComm _ _).trans ((Homeomorph.inv _).prodCongr
    ((Homeomorph.neg _).subtype fun X ↦ by simp [neg_mem_iff]))).trans
    ((cartanHomeomorph n).trans (Homeomorph.inv _))

/-- The Cartan decomposition map of $`\operatorname{Sp}(2n, \mathbb{R})` in the polar order sends
$`(X, U)` to $`\exp X \cdot \operatorname{realify}(U)`. -/
@[simp]
theorem val_leftCartanHomeomorph_apply
    (p : {X : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ) //
      (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ LieAlgebra.Symplectic.sp n ℝ} × unitaryGroup n ℂ) :
    ((leftCartanHomeomorph n p : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      NormedSpace.exp ((p.1 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
          Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        (p.2 : Matrix n n ℂ).realify := by
  simp only [leftCartanHomeomorph, Homeomorph.trans_apply, Homeomorph.coe_prodComm,
    Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap,
    Homeomorph.coe_inv, Subgroup.coe_inv, Matrix.coe_units_inv, val_cartanHomeomorph_apply,
    Homeomorph.subtype_apply_coe, Homeomorph.coe_neg, NegMemClass.coe_neg]
  refine Matrix.inv_eq_right_inv ?_
  have hU : ((p.2⁻¹ : unitaryGroup n ℂ) : Matrix n n ℂ).realify * (p.2 : Matrix n n ℂ).realify =
      1 := by
    rw [← realify_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, realify_one]
  -- `exp (-X) * exp X = 1`
  have hX : NormedSpace.exp (-((p.1 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
      Matrix (n ⊕ n) (n ⊕ n) ℝ)) * NormedSpace.exp ((p.1 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
    rw [Matrix.exp_neg]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _), hX, Matrix.one_mul, hU]

/-- The two factors of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})` in the
polar order are its polar factors. -/
private theorem polar_leftCartanHomeomorph_symm_apply (A : GLSymplectic n ℝ) :
    CFC.sqrt (((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) =
      NormedSpace.exp ((((leftCartanHomeomorph n).symm A).1 :
        selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∧
    ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      ((((leftCartanHomeomorph n).symm A).2 : unitaryGroup n ℂ) : Matrix n n ℂ).realify := by
  refine sqrt_mul_star_eq_exp_and_polarUnitary_eq_realify
    (isHermitian_iff_isSelfAdjoint.2 ((leftCartanHomeomorph n).symm A).1.val.property) _ ?_
  rw [← val_leftCartanHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The exponential of the symmetric factor of the Cartan decomposition of
$`A \in \operatorname{Sp}(2n, \mathbb{R})` in the polar order is the positive polar factor
$`\sqrt{A A^T}`. -/
theorem exp_leftCartanHomeomorph_symm_apply_fst (A : GLSymplectic n ℝ) :
    NormedSpace.exp ((((leftCartanHomeomorph n).symm A).1 :
        selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      CFC.sqrt (((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) :=
  (polar_leftCartanHomeomorph_symm_apply A).1.symm

/-- The symmetric factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})`
in the polar order is the logarithm of the positive polar factor $`\sqrt{A A^T}`. -/
@[simp]
theorem coe_leftCartanHomeomorph_symm_apply_fst (A : GLSymplectic n ℝ) :
    ((((leftCartanHomeomorph n).symm A).1 : selfAdjoint (Matrix (n ⊕ n) (n ⊕ n) ℝ)) :
        Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      cfc Real.log (CFC.sqrt (((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) *
        star ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))) := by
  rw [← exp_leftCartanHomeomorph_symm_apply_fst,
    (isHermitian_iff_isSelfAdjoint.2 ((leftCartanHomeomorph n).symm A).1.val.property).cfc_log_exp]

/-- The unitary factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})` in
the polar order realifies to the orthogonal polar factor of {lean}`A`. -/
@[simp]
theorem realify_leftCartanHomeomorph_symm_apply_snd (A : GLSymplectic n ℝ) :
    ((((leftCartanHomeomorph n).symm A).2 : unitaryGroup n ℂ) : Matrix n n ℂ).realify =
      ((A : GL (n ⊕ n) ℝ).polarUnitary : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  (polar_leftCartanHomeomorph_symm_apply A).2.symm

/-- The unitary factor of the Cartan decomposition of $`A \in \operatorname{Sp}(2n, \mathbb{R})` in
the polar order is the orthogonal polar factor {lean}`TauCeti.GLSymplectic.polarUnitary A`, under
the identification {name}`Matrix.unitaryGroupEquivSymplecticInfOrthogonal` of $`U(n)` with
$`\operatorname{Sp}(2n, \mathbb{R}) \cap O(2n)`. -/
theorem unitaryGroupEquivSymplecticInfOrthogonal_leftCartanHomeomorph_symm_apply_snd
    (A : GLSymplectic n ℝ) :
    unitaryGroupEquivSymplecticInfOrthogonal ((leftCartanHomeomorph n).symm A).2 =
      polarUnitary A :=
  Subtype.ext (Units.ext (by simp))

end TauCeti.GLSymplectic

/-! ### The symmetric parts of the Lie algebras -/

section HermitianLieSubmodule

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symmetric part of the Lie algebra of $`\operatorname{Sp}(2n, \mathbb{R})` consists of the
symmetric matrices in the symplectic Lie algebra $`\mathfrak{sp}(2n, \mathbb{R})`. -/
@[simp high]
theorem TauCeti.GLSymplectic.mem_hermitianLieSubmodule_iff {X : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    X ∈ (GLSymplectic n ℝ).hermitianLieSubmodule ↔
      X.IsHermitian ∧ X ∈ LieAlgebra.Symplectic.sp n ℝ := by
  simp only [Subgroup.mem_hermitianLieSubmodule_iff_forall_expUnit_mem (isClosed_GLSymplectic n ℝ),
    mem_iff_mem_symplecticGroup, expUnit_coe, forall_exp_smul_mem_symplecticGroup_iff_mem_sp]

/-- The symmetric part of the Lie algebra of the realified $`\operatorname{GL}(n, \mathbb{C})`
consists of the symmetric matrices commuting with {name}`J`. -/
@[simp high]
theorem Matrix.GeneralLinearGroup.mem_hermitianLieSubmodule_range_realify_iff
    {X : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    X ∈ (realify n ℂ).range.hermitianLieSubmodule ↔ X.IsHermitian ∧ Commute (J n ℝ) X := by
  simp only [Subgroup.mem_hermitianLieSubmodule_iff_forall_expUnit_mem (isClosed_range_realify n ℂ),
    mem_range_realify_iff, expUnit_coe]
  exact and_congr_right fun hX ↦ ⟨fun h ↦ hX.commute_exp_iff.1 (by simpa using h 1),
    fun h t ↦ (h.smul_right t).exp_right⟩

end HermitianLieSubmodule
