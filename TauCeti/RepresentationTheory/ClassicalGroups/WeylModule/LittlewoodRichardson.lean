/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Multiplicity
public import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of Weyl modules: the Littlewood–Richardson rule for
$`\operatorname{GL} n \mathbb{C}` and $`\mathfrak{gl}_n`

For Young diagrams $`\lambda` and $`\mu`, the tensor product of the Weyl modules
$`\mathbb{S}^{\lambda}(\mathbb{C}^n) = \operatorname{weylModuleOfShape}(\mathbb{C}, n, \lambda)` and
$`\mathbb{S}^{\mu}(\mathbb{C}^n)`, as a representation of $`\operatorname{GL} n \mathbb{C}`,
decomposes as

$`\mathbb{S}^{\lambda}(\mathbb{C}^n) \otimes \mathbb{S}^{\mu}(\mathbb{C}^n) \cong \bigoplus_{\nu} \mathbb{S}^{\nu}(\mathbb{C}^n)^{c_{\nu}}`,

the sum running over the partitions $`\nu` of $`|\lambda| + |\mu|`, where $`c_{\nu}` is the number
of $`\lambda`-Yamanouchi semistandard tableaux $`T` of shape $`\mu` with entries below $`n` whose
content added to $`\lambda` is $`\nu` ({forward}`TauCeti.nonempty_equiv_tprod_weylRepOfShape`). The
decomposition is indexed by these tableaux themselves, each contributing one copy of
$`\mathbb{S}^{\nu}(\mathbb{C}^n)`.

When $`\nu` has at most $`n` rows, the entries of such a tableau are row indices of $`\nu`, so they
are automatically below $`n` and $`c_{\nu}` is the Littlewood–Richardson coefficient
$`c^{\nu}_{\lambda\mu}` in Stembridge's form. The Littlewood–Richardson coefficients
$`c^{\nu}_{\lambda\mu}` for $`\nu` with at most $`n` rows are thus the tensor-product multiplicities
of the polynomial irreducible representations of $`\operatorname{GL} n \mathbb{C}`. For $`\nu` with
more than $`n` rows the bounded count $`c_{\nu}` can be smaller than $`c^{\nu}_{\lambda\mu}` (for
$`n = 1` and $`\lambda = \mu = (1)`, it is $`0` for $`\nu = (1, 1)` while
$`c^{\nu}_{\lambda\mu} = 1`), but this does not affect the decomposition: Weyl modules of diagrams
with more than $`n` rows are zero, as is $`\mathbb{S}^{\lambda}(\mathbb{C}^n)` itself when
$`\lambda` has more than $`n` rows, so no bound on the number of rows is needed in the statement.

Both sides are rational representations of $`\operatorname{GL} n \mathbb{C}`
({name}`TauCeti.IsRationalRep.tprod` and {name}`TauCeti.IsRationalRep.directSum`), and rational
representations whose characters agree on the diagonal torus are equivalent
({name}`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`). On the torus the
character of a Weyl module is its Schur polynomial
({name}`TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly`), and the character of a
tensor product is the product of the characters, so the two characters agree by the
Littlewood–Richardson rule for Schur polynomials,
{name}`TauCeti.diagramSchurPoly_mul_diagramSchurPoly`.

The same holds for the rational Weyl modules $`V_{\lambda}`, given by
{name}`TauCeti.rationalWeylRep` applied to $`\mathbb{C}`, $`n` and $`\lambda` of arbitrary dominant
weights, whose entries may be negative. Writing $`\lambda = \lambda_0 + a\cdot(1, \ldots, 1)` and
$`\mu = \mu_0 + b\cdot(1, \ldots, 1)` with polynomial parts $`\lambda_0`, $`\mu_0` and
$`a = \lambda_n`, $`b = \mu_n`, the tensor product $`V_{\lambda} \otimes V_{\mu}` is the determinant
twist by $`\det^{a + b}` of
$`\mathbb{S}^{\lambda_0}(\mathbb{C}^n) \otimes \mathbb{S}^{\mu_0}(\mathbb{C}^n)`, so

$`V_{\lambda} \otimes V_{\mu} \cong \bigoplus_{\nu} V_{\nu + (a + b)\cdot(1, \ldots, 1)}^{c^{\nu}_{\lambda_0\mu_0}}`

({forward}`TauCeti.nonempty_equiv_tprod_rationalWeylRep`). Here, unlike in the polynomial form, the
sum has to be restricted to the partitions $`\nu` with at most $`n` rows: the weight
{forward_lean}`TauCeti.weightOfShape n ν` records only the first $`n` rows of $`\nu`, so its
rational Weyl module is not zero when $`\nu` has more rows. Those partitions contribute nothing to
the character, since their Schur polynomials in $`n` variables vanish. On the torus the character of
$`V_{\lambda}` is the Laurent polynomial $`\left(\prod_i t_i\right)^a \cdot s_{\lambda_0}(t)`
({name}`TauCeti.char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly`), and the proof is otherwise
the one above.

Indexing the decomposition by Littlewood–Richardson tableaux instead
({forward}`TauCeti.nonempty_equiv_tprod_weylRepOfShape_lrTableau`) and restricting it to the
partitions $`\nu` with at most $`n` rows, it differentiates to the Lie algebra
$`\mathfrak{gl}_n(\mathbb{C})`. A rational representation differentiates to a
$`\mathfrak{gl}_n`-module ({name}`TauCeti.IsRationalRep.differential`), compatibly with
equivalences, tensor products and direct sums, and the Weyl module $`\mathbb{S}^{\nu}(\mathbb{C}^n)`
of a diagram with at most $`n` rows differentiates to the named irreducible $`L(\nu)`, given by
{name}`TauCeti.glIrreducible` applied to $`n` and $`\nu` of highest weight the row lengths of
$`\nu`. This gives *the Littlewood–Richardson rule for $`\mathfrak{gl}_n`*: for Young diagrams
$`\lambda` and $`\mu` with at most $`n` rows,

$`L(\lambda) \otimes L(\mu) \cong \bigoplus_{\nu} L(\nu)^{c^{\nu}_{\lambda\mu}}`, with
$`c^{\nu}_{\lambda\mu} = \#\operatorname{LRTableau}(\lambda, \nu, \mu)`
(the {name}`Nat.card` of {name}`TauCeti.LRTableau`),

the sum running over the partitions $`\nu` of $`|\lambda| + |\mu|` with at most $`n` rows
({forward}`TauCeti.nonempty_lieModuleEquiv_tensorProduct_glIrreducible`). Since the $`L(\nu)` of
distinct diagrams with at most $`n` rows are not isomorphic, the multiplicity of $`L(\nu)` in
$`L(\lambda) \otimes L(\mu)` is the Littlewood–Richardson coefficient for every diagram $`\nu` with
at most $`n` rows, and in particular vanishes unless $`\lambda \subseteq \nu` and
$`|\nu| = |\lambda| + |\mu|` ({forward}`TauCeti.isotypicMultiplicity_tensorProduct_glIrreducible`).

## Main results

* {forward}`TauCeti.nonempty_equiv_tprod_weylRepOfShape`: *the Littlewood–Richardson rule for
  $`\operatorname{GL} n \mathbb{C}`*, the decomposition of
  $`\mathbb{S}^{\lambda}(\mathbb{C}^n) \otimes \mathbb{S}^{\mu}(\mathbb{C}^n)` as an equivalence of
  representations; {forward}`TauCeti.nonempty_equiv_tprod_weylRepOfShape_lrTableau` is the same
  decomposition indexed by Littlewood–Richardson tableaux.
* {forward}`TauCeti.nonempty_equiv_tprod_rationalWeylRep`: the Littlewood–Richardson rule for the
  rational Weyl modules $`V_{\lambda} \otimes V_{\mu}` of two dominant weights.
* {forward}`TauCeti.nonempty_lieModuleEquiv_tensorProduct_glIrreducible`: *the Littlewood–Richardson
  rule for $`\mathfrak{gl}_n`*, the decomposition of $`L(\lambda) \otimes L(\mu)` as an equivalence
  of $`\mathfrak{gl}_n`-modules.
* {forward}`TauCeti.isotypicMultiplicity_tensorProduct_glIrreducible`: *the multiplicity of
  $`L(\nu)` in $`L(\lambda) \otimes L(\mu)` is
  $`\#\operatorname{LRTableau}(\lambda, \nu, \mu)`.*

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, §6.1, and
  Appendix A.1.
* J. R. Stembridge, _A concise proof of the Littlewood–Richardson rule_, Electron. J. Combin.
  *9* (2002), Note 5.
-/

public section

namespace TauCeti

open Finset MvPolynomial YoungDiagram TensorProduct

open scoped DirectSum

variable (n : ℕ)

variable {n} in
/-- The common step of the decompositions below: the tensor product of two rational representations
on Weyl modules is equivalent to a finite direct sum of rational representations on Weyl modules as
soon as, on the diagonal torus, the product of the two characters is the sum of the characters of
the summands. -/
private theorem nonempty_equiv_tprod_directSum_of_forall_character_diagGL_eq
    {a b : YoungDiagram} {ι : Type*} [Fintype ι] {c : ι → YoungDiagram}
    {ρ : Representation ℂ (GL (Fin n) ℂ) (weylModuleOfShape ℂ n a).toSubmodule}
    {σ : Representation ℂ (GL (Fin n) ℂ) (weylModuleOfShape ℂ n b).toSubmodule}
    {τ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (weylModuleOfShape ℂ n (c i)).toSubmodule}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) (hτ : ∀ i, IsRationalRep (τ i))
    (h : letI : AddCommGroup (weylModuleOfShape ℂ n a).toSubmodule := inferInstance
      letI : AddCommGroup (weylModuleOfShape ℂ n b).toSubmodule := inferInstance
      letI (i : ι) : AddCommGroup (weylModuleOfShape ℂ n (c i)).toSubmodule := inferInstance
      ∀ t : Fin n → ℂˣ, ρ.character (Matrix.GeneralLinearGroup.diagonal t) *
          σ.character (Matrix.GeneralLinearGroup.diagonal t) =
        ∑ i, (τ i).character (Matrix.GeneralLinearGroup.diagonal t)) :
    Nonempty (Representation.Equiv (ρ.tprod σ) (Representation.directSum τ)) := by
  -- Instance search does not find the additive groups of the summands under the binder of the
  -- direct sum, through the tensor power they are submodules of, so they are supplied here.
  let _ (i : ι) : AddCommGroup (weylModuleOfShape ℂ n (c i)).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n a).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n b).toSubmodule := inferInstance
  -- Nor does it find the additive group of the tensor product: its additive monoid is built from
  -- those of the two submodules, which unification cannot recognize as coming from additive
  -- groups. The two agree up to instance unfolding, so the group is given explicitly.
  let _ : AddCommGroup (TensorProduct ℂ (weylModuleOfShape ℂ n a).toSubmodule
      (weylModuleOfShape ℂ n b).toSubmodule) :=
    TensorProduct.addCommGroup (R := ℂ) (M := (weylModuleOfShape ℂ n a).toSubmodule)
      (N := (weylModuleOfShape ℂ n b).toSubmodule)
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq (hρ.tprod hσ)
    (IsRationalRep.directSum hτ) fun t => ?_
  -- `Representation.char_tensor` is stated for the additive group of the tensor product given
  -- above, which `rw` does not match syntactically, so it is applied up to unfolding.
  refine (congrFun (Representation.char_tensor (V := (weylModuleOfShape ℂ n a).toSubmodule)
    (W := (weylModuleOfShape ℂ n b).toSubmodule) ρ σ) (Matrix.GeneralLinearGroup.diagonal
        t)).trans ?_
  rw [Pi.mul_apply, Representation.char_directSum, h]

open scoped Classical in
/-- *The Littlewood–Richardson rule for $`\operatorname{GL} n \mathbb{C}`.* The tensor product of
the Weyl modules of two Young diagrams $`\lambda` and {lean}`μ` is equivalent to the direct sum of
the Weyl modules $`\mathbb{S}^{\nu}(\mathbb{C}^n)`, one for each $`\lambda`-Yamanouchi semistandard
tableau $`T` of shape {lean}`μ` with entries below {lean}`n`, where $`\nu` is the partition of
$`|\lambda| + |\mu|` with $`\lambda + c(T) = \nu`. So when $`\nu` has at most {lean}`n` rows,
$`\mathbb{S}^{\nu}(\mathbb{C}^n)` occurs with multiplicity the Littlewood–Richardson coefficient
$`c^{\nu}_{\lambda\mu}`; the summands for $`\nu` with more than {lean}`n` rows are zero. -/
theorem nonempty_equiv_tprod_weylRepOfShape (lam μ : YoungDiagram) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n μ))
      (Representation.directSum fun p : Σ ν : (lam.card + μ.card).Partition,
          {T : BoundedSSYT n μ // T.val.IsYamanouchi lam ∧
            ∀ i, lam.rowLen i + T.val.content i = (ofPartition ν).rowLen i} =>
        weylRepOfShape ℂ n (ofPartition p.1))) := by
  refine nonempty_equiv_tprod_directSum_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape n lam).isRationalRep
    (isPolynomialRep_weylRepOfShape n μ).isRationalRep ?_ fun t => ?_
  · exact fun p => (isPolynomialRep_weylRepOfShape n (ofPartition p.1)).isRationalRep
  -- Both characters are sums of Schur polynomials: on the left by the Littlewood–Richardson rule
  -- for the product `s_λ s_μ`, on the right one summand per tableau.
  rw [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, ← eval_mul,
    diagramSchurPoly_mul_diagramSchurPoly, map_sum, Fintype.sum_sigma]
  refine sum_congr rfl fun ν _ => ?_
  simp only [map_nsmul, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, sum_const,
    card_univ, Fintype.card_subtype]

open scoped Classical in
/-- *The Littlewood–Richardson rule for the rational representations of
$`\operatorname{GL} n \mathbb{C}`.* Write the dominant weights $`\lambda` and $`\mu` as
$`\lambda_0 + a\cdot(1, \ldots, 1)` and $`\mu_0 + b\cdot(1, \ldots, 1)` with $`a = \lambda_n`,
$`b = \mu_n` and polynomial parts $`\lambda_0 = \operatorname{detShiftShape}(\lambda)`,
$`\mu_0 = \operatorname{detShiftShape}(\mu)`. The tensor product of the rational Weyl modules
$`V_{\lambda} \otimes V_{\mu}` is equivalent to the direct sum of the rational Weyl modules
$`V_{\nu + (a + b)\cdot(1, \ldots, 1)}`, one for each partition $`\nu` of $`|\lambda_0| + |\mu_0|`
with at most {lean}`n` rows and each $`\lambda_0`-Yamanouchi semistandard tableau $`T` of shape
$`\mu_0` with entries below {lean}`n` with $`\lambda_0 + c(T) = \nu`. So
$`V_{\nu + (a + b)\cdot(1, \ldots, 1)}` occurs with multiplicity the Littlewood–Richardson
coefficient $`c^{\nu}_{\lambda_0\mu_0}`; each summand is irreducible by
{name}`TauCeti.isIrreducible_rationalWeylRep`.
-/
theorem nonempty_equiv_tprod_rationalWeylRep (l m : DominantWeight n) :
    Nonempty (Representation.Equiv ((rationalWeylRep ℂ n l).tprod (rationalWeylRep ℂ n m))
      (Representation.directSum fun p : Σ ν : {ν : (l.detShiftShape.card +
            m.detShiftShape.card).Partition // (ofPartition ν).colLen 0 ≤ n},
          {T : BoundedSSYT n m.detShiftShape // T.val.IsYamanouchi l.detShiftShape ∧
            ∀ i, l.detShiftShape.rowLen i + T.val.content i = (ofPartition ν.val).rowLen i} =>
        rationalWeylRep ℂ n ((weightOfShape n (ofPartition p.1.val)).shift
          (l.detShift + m.detShift)))) := by
  refine nonempty_equiv_tprod_directSum_of_forall_character_diagGL_eq
    (isRationalRep_rationalWeylRep n l) (isRationalRep_rationalWeylRep n m) ?_ fun t => ?_
  · exact fun p => isRationalRep_rationalWeylRep n _
  -- The character of `V_λ ⊗ V_μ` on the torus is `(∏ᵢ tᵢ) ^ (a + b) · (s_{λ₀} s_{μ₀})(t)`: the two
  -- determinant twists combine into one.
  rw [char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly,
    char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly, mul_mul_mul_comm, ← eval_mul,
    ← Units.val_mul, ← zpow_add]
  -- Expand `s_{λ₀} s_{μ₀}` by the Littlewood–Richardson rule for Schur polynomials, over the
  -- partitions with at most `n` rows, and the sum of characters over partitions and then tableaux.
  rw [diagramSchurPoly_mul_diagramSchurPoly, sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum,
    mul_sum, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun ν => ?_
  simp only [char_rationalWeylRep_shift_weightOfShape_diagonal ℂ n ν.property, sum_const, card_univ,
    Fintype.card_subtype, map_nsmul, mul_smul_comm]

variable {n} in
open CategoryTheory MonoidalCategory in
/-- The {name}`FDRep` tensor-product form of {name}`TauCeti.nonempty_equiv_tprod_rationalWeylRep`:
the representation underlying
$`\operatorname{rationalWeylFDRep}(\mathbb{C}, n, \mathrm{lam}) \otimes \operatorname{rationalWeylFDRep}(\mathbb{C}, n, \mu)`
is equivalent to the direct sum of
$`\operatorname{rationalWeylFDRep}(\mathbb{C}, n, \operatorname{shift}(\operatorname{weightOfShape}(n, \operatorname{ofPartition}(p_1)), \operatorname{detShift}(\mathrm{lam}) + \operatorname{detShift}(\mu)))`
indexed by $`\lambda_0`-Yamanouchi semistandard tableaux of shape $`\mu_0`. -/
theorem nonempty_equiv_tensor_rationalWeylFDRep (lam μ : DominantWeight n) :
    Nonempty (Representation.Equiv
      (rationalWeylFDRep ℂ n lam ⊗ rationalWeylFDRep ℂ n μ).ρ
      (Representation.directSum fun p :
          Σ ν : {ν : (lam.detShiftShape.card + μ.detShiftShape.card).Partition //
              (ofPartition ν).colLen 0 ≤ n},
            {T : BoundedSSYT n μ.detShiftShape //
              T.val.IsYamanouchi lam.detShiftShape ∧
                ∀ i, lam.detShiftShape.rowLen i + T.val.content i = (ofPartition ν.val).rowLen i} =>
        (rationalWeylFDRep ℂ n
          ((weightOfShape n (ofPartition p.fst.val)).shift (lam.detShift + μ.detShift))).ρ)) :=
  let ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep n lam μ
  ⟨(FDRep.tprodEquiv _ _).trans e⟩

/-- *The Littlewood–Richardson rule for $`\operatorname{GL} n \mathbb{C}`, with
Littlewood–Richardson tableaux.* The tensor product of the Weyl modules of two Young diagrams
$`\lambda` and {lean}`μ` is equivalent to the direct sum of the Weyl modules
$`\mathbb{S}^{\nu}(\mathbb{C}^n)`, one for each partition $`\nu` of $`|\lambda| + |\mu|` with at
most {lean}`n` rows and each Littlewood–Richardson tableau of shape $`\nu / \lambda` and content
{lean}`μ`. So $`\mathbb{S}^{\nu}(\mathbb{C}^n)` occurs with multiplicity the Littlewood–Richardson
coefficient
$`c^{\nu}_{\lambda\mu} = \#\operatorname{LRTableau}(\lambda, \nu, \mu)`,
the {name}`Nat.card` of {name}`LRTableau`. -/
theorem nonempty_equiv_tprod_weylRepOfShape_lrTableau (lam μ : YoungDiagram) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ n lam).tprod (weylRepOfShape ℂ n μ))
      (Representation.directSum fun p : Σ ν : {ν : (lam.card + μ.card).Partition //
            (ofPartition ν).colLen 0 ≤ n}, LRTableau lam (ofPartition ν.val) μ =>
        weylRepOfShape ℂ n (ofPartition p.1.val))) := by
  let _ (ν : (lam.card + μ.card).Partition) : Fintype (LRTableau lam (ofPartition ν) μ) :=
    Fintype.ofFinite _
  refine nonempty_equiv_tprod_directSum_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape n lam).isRationalRep
    (isPolynomialRep_weylRepOfShape n μ).isRationalRep ?_ fun t => ?_
  · exact fun p => (isPolynomialRep_weylRepOfShape n (ofPartition p.1.val)).isRationalRep
  rw [char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, ← eval_mul,
    diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun ν => ?_
  simp only [map_nsmul, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly, sum_const,
    card_univ, Nat.card_eq_fintype_card]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- *The Littlewood–Richardson rule for $`\mathfrak{gl}_n`.* For Young diagrams $`\lambda` and
{lean}`μ` with at most {lean}`n` rows, the tensor product of the irreducible
$`\mathfrak{gl}_n(\mathbb{C})`-modules $`L(\lambda) = \operatorname{glIrreducible}(n, \lambda)` and
$`L(\mu)` of highest weights the row-length vectors of $`\lambda` and {lean}`μ` is the direct sum of
the modules $`L(\nu)`, one for each partition $`\nu` of $`|\lambda| + |\mu|` with at most {lean}`n`
rows and each Littlewood–Richardson tableau of shape $`\nu / \lambda` and content {lean}`μ`. So
$`L(\nu)` occurs with multiplicity the Littlewood–Richardson coefficient
$`c^{\nu}_{\lambda\mu} = \#\operatorname{LRTableau}(\lambda, \nu, \mu)`,
the {name}`Nat.card` of {name}`LRTableau`. -/
theorem nonempty_lieModuleEquiv_tensorProduct_glIrreducible {lam μ : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hμ : μ.colLen 0 ≤ n) :
    Nonempty ((glIrreducible n fun i ↦ (lam.rowLen i : ℂ)) ⊗[ℂ]
        (glIrreducible n fun i ↦ (μ.rowLen i : ℂ)) ≃ₗ⁅ℂ,Matrix (Fin n) (Fin n) ℂ⁆
      ⨁ p : Σ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ n},
          LRTableau lam (ofPartition ν.val) μ,
        glIrreducible n fun i ↦ ((ofPartition p.1.val).rowLen i : ℂ)) := by
  let ι := Σ ν : {ν : (lam.card + μ.card).Partition // (ofPartition ν).colLen 0 ≤ n},
    LRTableau lam (ofPartition ν.val) μ
  let _ (p : ι) : AddCommGroup (weylModuleOfShape ℂ n (ofPartition p.1.val)).toSubmodule :=
    inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n lam).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ n μ).toSubmodule := inferInstance
  have hlam' := (isPolynomialRep_weylRepOfShape n lam).isRationalRep
  have hμ' := (isPolynomialRep_weylRepOfShape n μ).isRationalRep
  have hν (p : ι) := (isPolynomialRep_weylRepOfShape n (ofPartition p.1.val)).isRationalRep
  obtain ⟨φ⟩ := nonempty_equiv_tprod_weylRepOfShape_lrTableau n lam μ
  obtain ⟨e₁⟩ := nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible hlam
  obtain ⟨e₂⟩ := nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible hμ
  have e (p : ι) := (nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible p.1.property).some
  -- Differentiate: `L(λ) ⊗ L(μ) ≅ 𝕊^λ ⊗ 𝕊^μ ≅ ⨁ 𝕊^ν ≅ ⨁ L(ν)`, the two middle modules carrying the
  -- differentials of the tensor product and of the direct sum.
  let _ := LieRingModule.compLieHom
    ((weylModuleOfShape ℂ n lam).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
    (hlam'.tprod hμ').differential
  let _ := LieRingModule.compLieHom
    (⨁ p : ι, (weylModuleOfShape ℂ n (ofPartition p.1.val)).toSubmodule)
    (IsRationalRep.directSum hν).differential
  exact ⟨((hlam'.tprodLieModuleEquiv hμ' e₁ e₂).symm.trans
    (IsRationalRep.lieModuleEquivOfEquiv (hlam'.tprod hμ') (IsRationalRep.directSum hν) φ)).trans
    (IsRationalRep.directSumLieModuleEquiv hν e)⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- *The Littlewood–Richardson coefficients are the tensor-product multiplicities of
$`\mathfrak{gl}_n`.* For Young diagrams $`\lambda`, {lean}`μ` and {lean}`ν` with at most {lean}`n`
rows, the irreducible $`\mathfrak{gl}_n(\mathbb{C})`-module
$`L(\nu) = \operatorname{glIrreducible}(n, \nu)` occurs in $`L(\lambda) \otimes L(\mu)` with
multiplicity the Littlewood–Richardson coefficient
$`c^{\nu}_{\lambda\mu}` = {lean}`Nat.card (LRTableau lam ν μ)`: this is
the dimension of the space of $`\mathfrak{gl}_n`-module maps
$`L(\nu) \to L(\lambda) \otimes L(\mu)`. In particular it is zero unless $`\lambda \subseteq \nu`
and $`|\nu| = |\lambda| + |\mu|`. -/
theorem isotypicMultiplicity_tensorProduct_glIrreducible {lam μ ν : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    LieModule.isotypicMultiplicity ℂ (Matrix (Fin n) (Fin n) ℂ)
      ((glIrreducible n fun i ↦ (lam.rowLen i : ℂ)) ⊗[ℂ]
        glIrreducible n fun i ↦ (μ.rowLen i : ℂ))
      (glIrreducible n fun i ↦ (ν.rowLen i : ℂ)) = Nat.card (LRTableau lam ν μ) := by
  classical
  have hirr (κ : YoungDiagram) :=
    isIrreducible_glIrreducible (K := ℂ) (isGlDominantIntegral_rowLen (n := n) κ)
  let _ (ν' : (lam.card + μ.card).Partition) : Fintype (LRTableau lam (ofPartition ν') μ) :=
    Fintype.ofFinite _
  -- Pass to the direct sum decomposition, where each summand `L(ν')` contributes `1` if `ν' = ν`
  -- and `0` otherwise.
  obtain ⟨e⟩ := nonempty_lieModuleEquiv_tensorProduct_glIrreducible n hlam hμ
  rw [LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv e,
    LieModule.isotypicMultiplicity_directSum _ fun p ↦
      have := hirr ν
      have := hirr (ofPartition p.1.val)
      TauCeti.LieModule.finite_lieModuleHom_of_isIrreducible,
    Fintype.sum_sigma]
  have hterm (ν' : {ν' : (lam.card + μ.card).Partition // (ofPartition ν').colLen 0 ≤ n}) :
      LieModule.isotypicMultiplicity ℂ (Matrix (Fin n) (Fin n) ℂ)
          (glIrreducible n fun i ↦ ((ofPartition ν'.val).rowLen i : ℂ))
          (glIrreducible n fun i ↦ (ν.rowLen i : ℂ)) =
        if ofPartition ν'.val = ν then 1 else 0 := by
    have := hirr ν
    have := hirr (ofPartition ν'.val)
    rw [LieModule.isotypicMultiplicity_def, TauCeti.LieModule.finrank_lieModuleHom]
    exact if_congr ((nonempty_lieModuleEquiv_glIrreducible_rowLen_iff hν ν'.property).trans eq_comm)
      rfl rfl
  simp only [hterm, sum_const, card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hcard : ν.card = lam.card + μ.card
  · -- Exactly one summand has shape `ν`.
    let ν₀ : {ν' : (lam.card + μ.card).Partition // (ofPartition ν').colLen 0 ≤ n} :=
      ⟨ν.toPartition hcard, by rwa [ofPartition_toPartition]⟩
    rw [Fintype.sum_eq_single ν₀ fun ν' hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (Subtype.ext
      (ofPartition_injective (h.trans (ofPartition_toPartition hcard).symm)))).elim]
    simp only [ν₀, ofPartition_toPartition hcard, ↓reduceIte]
  · -- No summand has shape `ν`, and there is no tableau of shape `ν / λ` and content `μ`.
    rw [@Nat.card_of_isEmpty _ (isEmpty_lrTableau_of_card_ne hcard)]
    refine Fintype.sum_eq_zero _ fun ν' ↦ ite_eq_right_iff.mpr fun h ↦ (hcard ?_).elim
    rw [← h, card_ofPartition]

end TauCeti
