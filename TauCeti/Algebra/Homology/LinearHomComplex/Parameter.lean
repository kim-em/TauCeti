/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Functional
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameter-first readout of functionals of parametrized operations

Let $`A`, $`L` and $`B` be cochain complexes of modules over a commutative ring $`R`, with dual
complex $`B\lor = \operatorname{Hom}(B, R[0])`. A count over a family of moduli spaces parametrized
by an oriented chain $`P` is a functional on the external kernel $`A \otimes L \otimes B\lor`,
ordered as the input, then the orientation line $`L = \det(P)` of the parameter, then the dual of
the output. This file reads such a functional as an operator from $`A` to $`B` for each element
$`\mathcal{l}` of $`L`, with the parameter read first.

*The readout.* The functional $`w` on $`(A \otimes L) \otimes B\lor` is first read as an operator
$`A \otimes L \longrightarrow B` with $`A \otimes L` as its input
({name}`TauCeti.linearHomComplexTensorDualIso`); precomposing with the Koszul interchange
$`L \otimes A \cong A \otimes L` and currying gives $`\mathcal{l} \mapsto T_{\mathcal{l}}`, a
cochain from $`L` to $`\operatorname{Hom}(A, B)`. The second step,
{name}`TauCeti.linearHomComplexCurryRightIso` applied to $`A`, $`L` and $`B`, an isomorphism
$`\operatorname{Hom}(A \otimes L, B) \cong \operatorname{Hom}(L, \operatorname{Hom}(A, B))`, needs
no reflexivity, and multiplies the value at $`a \otimes \mathcal{l}` by the Koszul sign
$`(-1)^{p r}` of moving $`\mathcal{l}` in $`L^r` past $`a` in $`A^p`
({name}`TauCeti.linearHomComplexCurryRightIso_hom_f_apply_v_apply`). The composite is an isomorphism
of complexes

{forward}`TauCeti.linearHomComplexParameterReadoutIso` applied to $`A`, $`L` and $`B`, an
isomorphism
$`((A \otimes L) \otimes B\lor)\lor \cong \operatorname{Hom}(L, \operatorname{Hom}(A, B))`.

*Its coefficient.* For $`w` of degree $`m`, $`\mathcal{l}` in $`L^r`, $`a` in $`A^p` and a form
$`\varphi` on $`B^{r+p+m}`,

$`\varphi(T_{\mathcal{l}}(a)) = (-1)^{p r + r + p + m} w((a \otimes \mathcal{l}) \otimes \varphi)`

({forward}`TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply`). Relative to
the operator $`A \otimes L \longrightarrow B` read with the input first, the parameter-first reading
differs by the Koszul sign $`(-1)^{p r}` of moving $`\mathcal{l}` past $`a`
({forward}`TauCeti.linearHomComplexParameterReadoutIso_hom_f_apply_v_apply`), and that operator
carries the sign $`(-1)^{r + p + m}` of the chain-compatible bidual map in the degree of its output
({name}`TauCeti.linearDualXEquiv_linearHomComplexTensorDualIso_hom_f_apply`). For a count
functional, of degree $`m = 0`, on an input of homological degree $`i = -p` and a parameter line of
homological degree $`j = -r`, the coefficient is $`(-1)^{i + j + i j}`. With no parameter, $`r = 0`,
it is the coefficient $`(-1)^{p + m}` of the input-first reading; for an input of degree $`0` and a
one-dimensional parameter, $`r = -1`, it is $`-1` in degree $`m = 0`.

*The Hom differential.* Since the readout is an isomorphism of complexes, it intertwines the dual
differential $`\delta` of functionals, $`w \mapsto (-1)^{m + 1} w \circ d` in degree $`m`, with the
differential of $`\operatorname{Hom}(L, \operatorname{Hom}(A, B))`. At an element $`\mathcal{l}`
with $`d \mathcal{l} = 0`, such as an element of an orientation line with zero differential, the
operator of the boundary of $`w` is the Hom differential of the operator of $`w`,

$`T_{\mathcal{l}}(\delta w) = d_B \circ T_{\mathcal{l}}(w) - (-1)^k T_{\mathcal{l}}(w) \circ d_A`

for $`T_{\mathcal{l}}(w)` of degree $`k`
({forward}`TauCeti.linearHomComplexParameterReadoutIso_hom_f_d_apply`, with Mathlib's differential
{name}`CochainComplex.HomComplex.δ` of cochains). So a parametrized functional whose boundary is a
prescribed functional gives an operator whose Hom differential is the operator of that functional,
read with the same convention.

## Main definitions

* {forward}`TauCeti.linearHomComplexParameterReadoutIso`: the parameter-first readout
  $`((A \otimes L) \otimes B\lor)\lor \cong \operatorname{Hom}(L, \operatorname{Hom}(A, B))`.

## Main results

* {forward}`TauCeti.linearHomComplexParameterReadoutIso_hom_f_apply_v_apply`: the parameter-first
  reading is $`(-1)^{p r}` times the input-first reading of $`A \otimes L`.
* {forward}`TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply` and
  {forward}`TauCeti.linearDualXEquiv_linearHomComplexParameterReadoutIso_inv_f_apply`: the
  coefficient $`(-1)^{p r + r + p + m}` of the readout and of its inverse.
* {forward}`TauCeti.linearHomComplexParameterReadoutIso_hom_f_d_apply`: the readout of the boundary
  of a functional is the Hom differential of its readout.

## References

* C. A. Weibel, _An introduction to homological algebra_, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory CochainComplex
  CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable {R : Type v} [CommRing R]

variable (A L B : CochainComplex (ModuleCat.{v} R) ℤ) [∀ p, Module.IsReflexive R (B.X p)]

/-- *The parameter-first readout.* A functional on $`(A \otimes L) \otimes B\lor` is read as an
operator $`A \otimes L \longrightarrow B` ({name}`TauCeti.linearHomComplexTensorDualIso`),
precomposed with the Koszul interchange $`L \otimes A \cong A \otimes L` and curried into a cochain
from {lean}`L` to $`\operatorname{Hom}(A, B)` ({name}`TauCeti.linearHomComplexCurryRightIso`): its
value at $`\mathcal{l}` is the operator of the functional with the parameter $`\mathcal{l}` read
first. -/
noncomputable def linearHomComplexParameterReadoutIso :
    linearDual R ((A ⊗ L) ⊗ linearDual R B) ≅ linearHomComplex R L (linearHomComplex R A B) :=
  linearHomComplexTensorDualIso (A ⊗ L) B ≪≫ linearHomComplexCurryRightIso A L B

/-- The parameter-first readout is the input-first readout of $`A \otimes L`, then currying of the
right factor. -/
theorem linearHomComplexParameterReadoutIso_hom :
    (linearHomComplexParameterReadoutIso A L B).hom =
      (linearHomComplexTensorDualIso (A ⊗ L) B).hom ≫ (linearHomComplexCurryRightIso A L B).hom :=
  (rfl)

/-- The functional of a cochain from {lean}`L` to $`\operatorname{Hom}(A, B)` is its uncurried form,
with the right factor uncurried, read as a functional on $`(A \otimes L) \otimes B\lor`. -/
theorem linearHomComplexParameterReadoutIso_inv :
    (linearHomComplexParameterReadoutIso A L B).inv =
      (linearHomComplexCurryRightIso A L B).inv ≫ (linearHomComplexTensorDualIso (A ⊗ L) B).inv :=
  (rfl)

variable {A L B}

/-- *Parameter first versus input first.* The operator $`T_{\mathcal{l}}` of a functional {lean}`w`
at $`\mathcal{l}` in $`L^r` takes {lean}`a` in $`A^p` to $`(-1)^{p r}` times the value at
$`a \otimes \mathcal{l}` of the operator $`A \otimes L \longrightarrow B` read from {lean}`w` with
$`A \otimes L` as its input: the Koszul sign of moving $`\mathcal{l}` past {lean}`a`. -/
theorem linearHomComplexParameterReadoutIso_hom_f_apply_v_apply {m r p : ℤ}
    (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r) (a : A.X p) :
    ((((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a =
      (p * r).negOnePow • ((((linearHomComplexTensorDualIso (A ⊗ L) B).hom.f m).hom w :
        Cochain (A ⊗ L) B m).v (r + p) (r + p + m) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l)) :=
  linearHomComplexCurryRightIso_hom_f_apply_v_apply _ l a

/-- *The coefficient of the parameter-first readout.* The operator $`T_{\mathcal{l}}` of a
functional {lean}`w` of degree {lean}`m` at $`\mathcal{l}` in $`L^r` satisfies
$`\varphi(T_{\mathcal{l}}(a)) = (-1)^{p r + r + p + m} w((a \otimes \mathcal{l}) \otimes \varphi)`
for {lean}`a` in $`A^p` and a form {lean}`φ` on $`B^{r + p + m}`, of degree $`q = -(r + p + m)`. -/
theorem linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply {m r p q : ℤ}
    (h : r + p + m + q = 0) (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r)
    (a : A.X p) (φ : (linearDual R B).X q) :
    linearDualXEquiv B h φ
      (((((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a) =
      (p * r + (r + p + m)).negOnePow • linearDualXEquiv ((A ⊗ L) ⊗ linearDual R B)
        (by omega : r + p + q + m = 0) w
        ((HomologicalComplex.ιTensorObj (A ⊗ L) (linearDual R B) (r + p) q (r + p + q) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l) ⊗ₜ φ)) := by
  rw [linearHomComplexParameterReadoutIso_hom_f_apply_v_apply, Units.smul_def, map_zsmul,
    linearDualXEquiv_linearHomComplexTensorDualIso_hom_f_apply h, Units.smul_def, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, Units.smul_def]

/-- *The functional of a parametrized operator.* The functional $`w` of a cochain
$`\mathcal{l} \mapsto T_{\mathcal{l}}` of degree {lean}`m` from {lean}`L` to
$`\operatorname{Hom}(A, B)` takes the value
$`w((a \otimes \mathcal{l}) \otimes \varphi) = (-1)^{p r + r + p + m} \varphi(T_{\mathcal{l}}(a))`
on {lean}`a` in $`A^p`, $`\mathcal{l}` in $`L^r` and a form {lean}`φ` on $`B^{r + p + m}`. -/
@[simp]
theorem linearDualXEquiv_linearHomComplexParameterReadoutIso_inv_f_apply {m r p q : ℤ}
    (h : r + p + m + q = 0) (T : (linearHomComplex R L (linearHomComplex R A B)).X m)
    (l : L.X r) (a : A.X p) (φ : (linearDual R B).X q) :
    (dsimp% only [linearHomComplex_X]
      linearDualXEquiv ((A ⊗ L) ⊗ linearDual R B) (by omega : r + p + q + m = 0)
        (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T)
        ((HomologicalComplex.ιTensorObj (A ⊗ L) (linearDual R B) (r + p) q (r + p + q) rfl).hom
          ((HomologicalComplex.ιTensorObj A L p r (r + p) (add_comm p r)).hom (a ⊗ₜ l) ⊗ₜ φ))) =
      (p * r + (r + p + m)).negOnePow • linearDualXEquiv B h φ
        (((((T : Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l :
          Cochain A B (r + m)).v p (r + p + m) (by omega)).hom a) := by
  have := linearDualXEquiv_linearHomComplexParameterReadoutIso_hom_f_apply h
    (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T) l a φ
  have hT : ((linearHomComplexParameterReadoutIso A L B).hom.f m).hom
      (((linearHomComplexParameterReadoutIso A L B).inv.f m).hom T) = T :=
    Iso.inv_hom_id_apply
      (HomologicalComplex.Hom.isoApp (linearHomComplexParameterReadoutIso A L B) m) T
  rw [hT] at this
  rw [this, smul_smul, Int.units_mul_self, one_smul]

/-- *The readout of a boundary is a Hom differential.* At $`\mathcal{l}` in $`L^r` with
$`d \mathcal{l} = 0`, the operator of the boundary of a functional {lean}`w` of degree {lean}`m` is
the differential {name}`δ` of the operator of {lean}`w`, of degree $`r + m`, that is
$`d_B \circ T_{\mathcal{l}} - (-1)^{r + m} T_{\mathcal{l}} \circ d_A`. -/
theorem linearHomComplexParameterReadoutIso_hom_f_d_apply {m r : ℤ}
    (w : (linearDual R ((A ⊗ L) ⊗ linearDual R B)).X m) (l : L.X r)
    (hl : (L.d r (r + 1)).hom l = 0) :
    (((((linearHomComplexParameterReadoutIso A L B).hom.f (m + 1)).hom
        (((linearDual R ((A ⊗ L) ⊗ linearDual R B)).d m (m + 1)).hom w) :
          Cochain L (linearHomComplex R A B) (m + 1)).v r (r + (m + 1)) rfl).hom l :
            Cochain A B (r + (m + 1))) =
      δ (r + m) (r + (m + 1)) (((((linearHomComplexParameterReadoutIso A L B).hom.f m).hom w :
        Cochain L (linearHomComplex R A B) m).v r (r + m) rfl).hom l : Cochain A B (r + m)) := by
  have hcomm := congrArg (fun f => f.hom w)
    ((linearHomComplexParameterReadoutIso A L B).hom.comm m (m + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm, linearHomComplex_d_hom_apply, δ_v_apply_of_d_eq_zero _ rfl rfl hl,
    linearHomComplex_d_hom_apply]

end TauCeti
