/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Algebra.Homology.LinearHomComplex.Composition
public import TauCeti.Algebra.Homology.LinearHomComplex.Curry
public import TauCeti.Algebra.Homology.LinearHomComplex.Tensor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual-tensor comparison of cochain complexes of modules

Let $`A` and $`B` be cochain complexes of modules over a commutative ring $`R`, and let
$`A\lor = \operatorname{Hom}(A, R[0])` be the $`R`-linear Hom complex from $`A` to the tensor unit
$`R[0]`, the dual complex. Its term of degree $`q` consists of the linear forms on $`A^{-q}`, and
its differential is $`d f = (-1)^{q + 1} f \circ d_A`, the differential of Mathlib's
{name}`CochainComplex.HomComplex` ({forward}`TauCeti.cochainToTensorUnitLinearEquiv_δ`). This file
constructs the *dual-tensor comparison*

{forward}`TauCeti.linearHomComplexDualTensor` $`R`, $`A`, $`B` :
$`B \otimes A^\vee \longrightarrow \operatorname{Hom}(A, B)`,

which sends $`b \otimes \varphi`, for $`b \in B^p` and $`\varphi \in (A\lor)^q`, to the cochain
$`a \mapsto \varphi(a) \cdot b` of degree $`p + q`. No sign enters: in the Koszul convention,
$`\varphi` already stands next to its argument. It is the complex-level form of Mathlib's
contraction {name}`dualTensorHom`.

The comparison also computes the dual of a tensor product. The pairing
$`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor`, $`(g \otimes f)(a \otimes b) = f(a) g(b)`
({name}`TauCeti.linearHomComplexDualDistrib`), is the dual-tensor comparison
$`B\lor \otimes A\lor \longrightarrow \operatorname{Hom}(A, B\lor)` followed by uncurrying
$`\operatorname{Hom}(A, \operatorname{Hom}(B, R[0])) \cong \operatorname{Hom}(A \otimes B, R[0])`,
with no sign ({forward}`TauCeti.linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv`). So
when $`A` is a finite complex of finitely generated projective modules, the dual of $`A \otimes B`
is $`B\lor \otimes A\lor`, for every $`B`.

This is how a functional on an external kernel $`A \otimes B\lor` is read as an operator from $`A`
to $`B`, as counts of moduli spaces are in Floer theory: currying gives an operator from $`A` to
$`B\lor\lor`, and the inverse of the chain-compatible bidual map $`j : B \longrightarrow B\lor\lor`
({name}`CochainComplex.bidualHom`) brings it back to $`B`
({forward}`TauCeti.linearHomComplexTensorDualIso`). Through
$`B\lor\lor \otimes A\lor \longrightarrow (A \otimes B\lor)\lor`, this reading is $`j^{-1}` on the
first factor followed by the dual-tensor comparison
$`B \otimes A\lor \longrightarrow \operatorname{Hom}(A, B)`
({forward}`TauCeti.linearHomComplexDualDistrib_comp_linearHomComplexTensorDualIso_hom`).

The comparison is built from structure that already exists rather than by hand:

* Cochains out of the tensor unit are elements: $`\operatorname{Hom}(R[0], K) \cong K`, by
  evaluation at $`1` ({forward}`TauCeti.linearHomComplexFromTensorUnitIso`), with no sign, since
  $`R[0]` has zero differential. Its degreewise form is
  {forward}`TauCeti.cochainFromTensorUnitLinearEquiv`, from Mathlib's
  {name}`CochainComplex.HomComplex.Cochain.fromSingleLinearEquiv`. Dually, the terms of $`A\lor` are
  the linear forms: {forward}`TauCeti.cochainToTensorUnitLinearEquiv` identifies $`(A\lor)^q` with
  the dual of $`A^{-q}`, from Mathlib's
  {name}`CochainComplex.HomComplex.Cochain.toSingleLinearEquiv`.
* The comparison is composition of cochains
  $`\operatorname{Hom}(R[0], B) \otimes \operatorname{Hom}(A, R[0]) \longrightarrow \operatorname{Hom}(A, B)`
  ({name}`TauCeti.linearHomComplexComp`) after this identification, so it is a morphism of complexes
  and it is natural in $`A` and in $`B`
  ({forward}`TauCeti.linearHomComplexDualTensor_naturality_source`,
  {forward}`TauCeti.linearHomComplexDualTensor_naturality_target`).

## Main results

* {forward}`TauCeti.linearHomComplexUnit_tensorUnit`: on the tensor unit, the identity cochain is
  the inverse of evaluation at $`1`; consequently composition with
  $`\operatorname{Hom}(R[0], R[0]) \cong R[0]` is a unitor
  ({forward}`TauCeti.linearHomComplexComp_eq_rightUnitor`,
  {forward}`TauCeti.linearHomComplexComp_eq_leftUnitor`).
* {forward}`TauCeti.linearHomComplexDualTensor_ιTensorObj_tmul`,
  {forward}`TauCeti.linearHomComplexDualTensor_ιTensorObj_tmul_v` and
  {forward}`TauCeti.linearHomComplexDualTensor_ιTensorObj_tmul_v_eq_zero`: the value on
  $`b \otimes \varphi`, whose only nonzero component is $`a \mapsto \varphi(a) \cdot b` on
  $`A^{-q}`.
* {forward}`TauCeti.isIso_linearHomComplexDualTensor`: if every term of $`A` is a finitely generated
  projective module and only finitely many terms are nonzero, the comparison is an isomorphism of
  complexes for every $`B`. In degree $`n` it is the sum over $`i` of the contractions
  $`B^{i+n} \otimes (A^i)\lor \longrightarrow \operatorname{Hom}(A^i, B^{i+n})`, which are bijective
  by Mathlib's {name}`dualTensorHomEquiv`, and the finiteness of $`A` makes the direct sum over $`i`
  agree with the product of the Hom complex.
  {forward}`TauCeti.isIso_linearHomComplexDualTensor_of_isStrictlyGE_of_isStrictlyLE` states this
  for bounded complexes. Without finiteness the comparison need not be surjective: the Hom complex
  is a product over $`i`, while the tensor product is a direct sum.
* {forward}`TauCeti.linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv`: the pairing
  $`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor` is the dual-tensor comparison followed by
  uncurrying.
* {forward}`TauCeti.isIso_linearHomComplexDualDistrib` and
  {forward}`TauCeti.isIso_linearHomComplexDualDistrib_of_isStrictlyGE_of_isStrictlyLE`: the pairing
  $`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor` is an isomorphism when $`A` is a finite
  complex of finitely generated projective modules, with no hypothesis on $`B`.
* {forward}`TauCeti.linearHomComplexTensorDualIso`: the identification
  $`(A \otimes B\lor)\lor \cong \operatorname{Hom}(A, B)` for $`B` with reflexive terms, and
  {forward}`TauCeti.linearHomComplexDualDistrib_comp_linearHomComplexTensorDualIso_hom`, its reading
  through $`B\lor\lor \otimes A\lor`.

## References

* C. A. Weibel, _An introduction to homological algebra_, Section 2.7, on the Hom and tensor
  complexes and their sign conventions.
* Mathlib's {module}`Mathlib.LinearAlgebra.Contraction` ({name}`dualTensorHom`,
  {name}`dualTensorHomEquiv`) for the degreewise comparison, and Joël Riou's
  {name}`CochainComplex.HomComplex` and its single-complex API for the Hom complex.
-/

public section

open CategoryTheory Limits MonoidalCategory CochainComplex CochainComplex.HomComplex
open scoped TensorProduct

namespace TauCeti

universe v

variable (R : Type v) [CommRing R]

/-- Cochains of degree {lean}`n` from the tensor unit $`R[0]` to {lean}`K` are the elements of
$`K^n`: such a cochain is a single map $`R \longrightarrow K^n`, determined by its value at $`1`. -/
noncomputable def cochainFromTensorUnitLinearEquiv (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℤ) : Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K n ≃ₗ[R] K.X n :=
  (Cochain.fromSingleLinearEquiv (zero_add n)).trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R (K.X n)))

variable {R}

/-- A cochain {lean}`z` of degree {lean}`n` from the tensor unit corresponds to the value at $`1` of
its component $`R \longrightarrow K^n` on degree $`0`. -/
@[simp]
lemma cochainFromTensorUnitLinearEquiv_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (z : Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K n) :
    cochainFromTensorUnitLinearEquiv R K n z =
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv ≫
        z.v 0 n (zero_add n)).hom 1 :=
  (rfl)

/-- The tensor unit {lean}`𝟙_ (ModuleCat R)` is the module {lean}`ModuleCat.of R R`, so the
identifications {name}`HomologicalComplex.singleObjXSelf` of the degree-zero term of the single
complexes on the two cancel, although the two single complexes are presented differently. -/
lemma singleObjXSelf_hom_singleObjXSelf_inv_apply (r : R) :
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of R R)).hom.hom
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv.hom r) = r :=
  congrArg (fun u => u.hom r)
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv_hom_id

/-- A cochain from the tensor unit given by a map $`f : R \longrightarrow K^n` corresponds to
{lean}`f 1`. -/
lemma cochainFromTensorUnitLinearEquiv_fromSingleMk (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℤ) (f : 𝟙_ (ModuleCat.{v} R) ⟶ K.X n) :
    cochainFromTensorUnitLinearEquiv R K n (Cochain.fromSingleMk f (zero_add n)) = f.hom 1 :=
  congrArg (fun g : 𝟙_ (ModuleCat.{v} R) ⟶ K.X n => g.hom 1)
    (Cochain.fromSingleEquiv_fromSingleMk f (zero_add n))

/-- The cochain from the tensor unit corresponding to $`x \in K^n` is the map
$`r \mapsto r \cdot x`. -/
@[simp]
lemma cochainFromTensorUnitLinearEquiv_symm_apply (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (n : ℤ) (x : K.X n) :
    (cochainFromTensorUnitLinearEquiv R K n).symm x =
      Cochain.fromSingleMk (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X n) x))
        (zero_add n) :=
  (cochainFromTensorUnitLinearEquiv R K n).symm_apply_eq.2 <| by
    rw [cochainFromTensorUnitLinearEquiv_fromSingleMk]
    exact (one_smul R x).symm

/-- Evaluation at $`1` intertwines the differential of the Hom complex out of the tensor unit with
the differential of {lean}`K`. -/
lemma cochainFromTensorUnitLinearEquiv_δ (K : CochainComplex (ModuleCat.{v} R) ℤ) (n m : ℤ)
    (z : Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K n) :
    cochainFromTensorUnitLinearEquiv R K m (δ n m z) =
      (K.d n m).hom (cochainFromTensorUnitLinearEquiv R K n z) := by
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
  rw [Cochain.δ_fromSingleMk f (zero_add n) m m (zero_add m),
    cochainFromTensorUnitLinearEquiv_fromSingleMk, cochainFromTensorUnitLinearEquiv_fromSingleMk,
    ModuleCat.hom_comp, LinearMap.comp_apply]

variable (R) in
/-- *Cochains out of the tensor unit.* The {lean}`R`-linear Hom complex from the tensor unit $`R[0]`
to {lean}`K` is isomorphic to {lean}`K`, by evaluating a cochain at $`1`. -/
noncomputable def linearHomComplexFromTensorUnitIso (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplex R (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (cochainFromTensorUnitLinearEquiv R K n).toModuleIso) fun n m _ => by
      ext z
      exact (cochainFromTensorUnitLinearEquiv_δ K n m z).symm

/-- The isomorphism {name}`linearHomComplexFromTensorUnitIso` evaluates a cochain of degree
{lean}`n` at $`1`. -/
@[simp]
lemma linearHomComplexFromTensorUnitIso_hom_f_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (z : ModuleCat.of R (Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K n)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexFromTensorUnitIso R K).hom.f n) z) =
      cochainFromTensorUnitLinearEquiv R K n z :=
  (rfl)

/-- The inverse of {name}`linearHomComplexFromTensorUnitIso` sends $`x \in K^n` to the cochain
$`r \mapsto r \cdot x`. -/
@[simp]
lemma linearHomComplexFromTensorUnitIso_inv_f_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (x : K.X n) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexFromTensorUnitIso R K).inv.f n) x) =
      ((cochainFromTensorUnitLinearEquiv R K n).symm x :
        ModuleCat.of R (Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K n)) :=
  (rfl)

/-- Evaluation at $`1` is natural in the target complex. -/
@[reassoc]
lemma linearHomComplexFromTensorUnitIso_hom_naturality {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (ψ : K₁ ⟶ K₂) :
    linearHomComplexPostcomp R _ ψ ≫ (linearHomComplexFromTensorUnitIso R K₂).hom =
      (linearHomComplexFromTensorUnitIso R K₁).hom ≫ ψ := by
  ext n (z : ModuleCat.of R (Cochain (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) K₁ n))
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective z n (zero_add n)
  simp [← Cochain.fromSingleMk_postcomp]

/-- The inverse of evaluation at $`1` is natural in the target complex. -/
@[reassoc]
lemma linearHomComplexFromTensorUnitIso_inv_naturality {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (ψ : K₁ ⟶ K₂) :
    ψ ≫ (linearHomComplexFromTensorUnitIso R K₂).inv =
      (linearHomComplexFromTensorUnitIso R K₁).inv ≫ linearHomComplexPostcomp R _ ψ :=
  ((Iso.inv_comp_eq _).2 (by
    rw [← Category.assoc, ← linearHomComplexFromTensorUnitIso_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])).symm

variable (R) in
/-- On the tensor unit, the inverse of evaluation at $`1` is the identity cochain: the cochain
$`r \mapsto r \cdot 1` of $`\operatorname{Hom}(R[0], R[0])` is $`r` times the identity. -/
lemma linearHomComplexUnit_tensorUnit :
    linearHomComplexUnit R (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) =
      (linearHomComplexFromTensorUnitIso R (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ))).inv := by
  rw [← cancel_mono (linearHomComplexFromTensorUnitIso R _).hom, Iso.inv_hom_id]
  apply HomologicalComplex.from_single_hom_ext
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).inv]
  refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f]
  rw [linearHomComplexUnit_f_zero_apply]
  simp only [linearHomComplex_X, map_smul, linearHomComplexFromTensorUnitIso_hom_f_apply,
    cochainFromTensorUnitLinearEquiv_apply, Cochain.ofHom_v, HomologicalComplex.id_f,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
  -- What remains is `r • ι(1) = ι(r)` for the inclusion `ι` of `R` as the degree-zero term.
  exact (map_smul (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).inv.hom r 1).symm.trans (congrArg _ (mul_one r))

/-- Composition
$`\operatorname{Hom}(R[0], B) \otimes \operatorname{Hom}(R[0], R[0]) \longrightarrow \operatorname{Hom}(R[0], B)`
is the right unitor, once $`\operatorname{Hom}(R[0], R[0])` is identified with $`R[0]` by evaluation
at $`1`. -/
lemma linearHomComplexComp_eq_rightUnitor (B : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexComp R (𝟙_ _) (𝟙_ _) B =
      _ ◁ (linearHomComplexFromTensorUnitIso R (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ))).hom ≫
        (ρ_ _).hom := by
  rw [← linearHomComplexComp_unit (R := R) (F := 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) (G := B),
    linearHomComplexUnit_tensorUnit, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

/-- Composition
$`\operatorname{Hom}(R[0], R[0]) \otimes \operatorname{Hom}(A, R[0]) \longrightarrow \operatorname{Hom}(A, R[0])`
is the left unitor, once $`\operatorname{Hom}(R[0], R[0])` is identified with $`R[0]` by evaluation
at $`1`. -/
lemma linearHomComplexComp_eq_leftUnitor (A : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexComp R A (𝟙_ _) (𝟙_ _) =
      (linearHomComplexFromTensorUnitIso R (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ))).hom ▷ _ ≫
        (λ_ _).hom := by
  rw [← linearHomComplexUnit_comp (R := R) (F := A) (G := 𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)),
    linearHomComplexUnit_tensorUnit, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp]

variable (R) in
/-- Cochains of degree {lean}`q` from {lean}`A` to the tensor unit $`R[0]` are the linear forms on
$`A^i`, for $`i + q = 0`: such a cochain is a single map $`A^i \longrightarrow R`. These are the
terms of the dual complex $`A\lor = \operatorname{Hom}(A, R[0])`. -/
noncomputable def cochainToTensorUnitLinearEquiv (A : CochainComplex (ModuleCat.{v} R) ℤ)
    {i q : ℤ} (hi : i + q = 0) :
    Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q ≃ₗ[R] Module.Dual R (A.X i) :=
  (Cochain.toSingleLinearEquiv hi).trans ModuleCat.homLinearEquiv

/-- A cochain {lean}`φ` of degree {lean}`q` to the tensor unit corresponds to its component
$`A^i \longrightarrow R`, for $`i + q = 0`. -/
@[simp]
lemma cochainToTensorUnitLinearEquiv_apply (A : CochainComplex (ModuleCat.{v} R) ℤ) {i q : ℤ}
    (hi : i + q = 0) (φ : Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q) :
    cochainToTensorUnitLinearEquiv R A hi φ = (Cochain.toSingleEquiv hi φ).hom :=
  (rfl)

/-- The cochain to the tensor unit corresponding to a linear form {lean}`f` on $`A^i` is the single
cochain given by {lean}`f`. -/
@[simp]
lemma cochainToTensorUnitLinearEquiv_symm_apply (A : CochainComplex (ModuleCat.{v} R) ℤ)
    {i q : ℤ} (hi : i + q = 0) (f : Module.Dual R (A.X i)) :
    (cochainToTensorUnitLinearEquiv R A hi).symm f = Cochain.toSingleMk (ModuleCat.ofHom f) hi :=
  (rfl)

/-- The differential of the dual complex: for $`i + q = 0` and $`i' + q' = 0`, the linear form of
$`\delta \varphi` on $`A^{i'}` is {forward_lean}`(-1)^q'` times the linear form of {lean}`φ`
composed with $`d_A : A^{i'} \longrightarrow A^i`. -/
lemma cochainToTensorUnitLinearEquiv_δ (A : CochainComplex (ModuleCat.{v} R) ℤ)
    {i i' q q' : ℤ} (hi : i + q = 0) (hi' : i' + q' = 0)
    (φ : Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q) :
    cochainToTensorUnitLinearEquiv R A hi' (δ q q' φ) =
      q'.negOnePow • cochainToTensorUnitLinearEquiv R A hi φ ∘ₗ (A.d i' i).hom := by
  obtain ⟨f, rfl⟩ := Cochain.toSingleMk_surjective φ i hi
  rw [Cochain.δ_toSingleMk f hi q' i' hi']
  simp

variable (R) in
/-- The *dual-tensor comparison*
$`B \otimes \operatorname{Hom}(A, R[0]) \longrightarrow \operatorname{Hom}(A, B)` of cochain
complexes of {lean}`R`-modules. It sends $`b \otimes \varphi`, for $`b \in B^p` and a cochain
$`\varphi` of degree $`q` from {lean}`A` to $`R[0]`, to the cochain $`a \mapsto \varphi(a) \cdot b`
of degree $`p + q`, with no sign: it is composition of cochains,
$`\operatorname{Hom}(R[0], B) \otimes \operatorname{Hom}(A, R[0]) \longrightarrow \operatorname{Hom}(A, B)`,
after identifying {lean}`B` with $`\operatorname{Hom}(R[0], B)`. -/
noncomputable def linearHomComplexDualTensor (A B : CochainComplex (ModuleCat.{v} R) ℤ) :
    B ⊗ linearHomComplex R A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) ⟶
      linearHomComplex R A B :=
  (linearHomComplexFromTensorUnitIso R B).inv ▷ _ ≫ linearHomComplexComp R A _ B

/-- The dual-tensor comparison is composition after identifying {lean}`B` with
$`\operatorname{Hom}(R[0], B)`. -/
lemma linearHomComplexDualTensor_def (A B : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexDualTensor R A B =
      (linearHomComplexFromTensorUnitIso R B).inv ▷ _ ≫ linearHomComplexComp R A _ B :=
  (rfl)

/-- On the summand $`B^p \otimes \operatorname{Hom}(A, R[0])^q`, the dual-tensor comparison sends
$`b \otimes \varphi` to the composite of {lean}`φ` with the cochain $`r \mapsto r \cdot b`. -/
lemma linearHomComplexDualTensor_ιTensorObj_tmul (A B : CochainComplex (ModuleCat.{v} R) ℤ)
    (p q n : ℤ) (h : p + q = n) (b : B.X p)
    (φ : ModuleCat.of R (Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q)) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom
        (HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h ≫
          (linearHomComplexDualTensor R A B).f n) (b ⊗ₜ φ)) =
      (φ.comp ((cochainFromTensorUnitLinearEquiv R B p).symm b) (by omega) :
        ModuleCat.of R (Cochain A B n)) := by
  rw [linearHomComplexDualTensor_def, HomologicalComplex.comp_f,
    HomologicalComplex.ι_whiskerRight_assoc]
  have hι := ι_linearHomComplexComp R A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) B p q n h
  rw [HomologicalComplex.ιTensorObj, hι, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply, linearHomComplexFromTensorUnitIso_inv_f_apply]
  exact cochainCompTensor_tmul R A _ B p q n h _ φ

/-- The dual-tensor comparison of $`b \otimes \varphi`, for $`b \in B^p` and {lean}`φ` of degree
{lean}`q`, has as component on $`A^i` with $`i + q = 0` the map $`a \mapsto \varphi(a) \cdot b`. -/
@[simp]
lemma linearHomComplexDualTensor_ιTensorObj_tmul_v (A B : CochainComplex (ModuleCat.{v} R) ℤ)
    {p q n : ℤ} (h : p + q = n) (b : B.X p)
    (φ : ModuleCat.of R (Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q)) {i : ℤ}
    (hi : i + q = 0) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexDualTensor R A B).f n)
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom (b ⊗ₜ φ)) :
        ModuleCat.of R (Cochain A B n)).v i p (by omega) =
      Cochain.toSingleEquiv hi φ ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R (B.X p) b) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    linearHomComplexDualTensor_ιTensorObj_tmul, Cochain.comp_v _ _ _ i 0 p hi (zero_add p),
    cochainFromTensorUnitLinearEquiv_symm_apply, Cochain.fromSingleMk_v,
    Cochain.toSingleEquiv_apply, Category.assoc]
  -- The tensor unit of `ModuleCat R` is `ModuleCat.of R R`, but the two single complexes are
  -- presented differently on the two sides.
  rfl

/-- The dual-tensor comparison of $`b \otimes \varphi`, for {lean}`φ` of degree {lean}`q`, vanishes
on $`A^i` unless $`i + q = 0`. -/
@[simp]
lemma linearHomComplexDualTensor_ιTensorObj_tmul_v_eq_zero
    (A B : CochainComplex (ModuleCat.{v} R) ℤ) {p q n : ℤ} (h : p + q = n) (b : B.X p)
    (φ : ModuleCat.of R (Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) q)) {i j : ℤ}
    (hij : i + n = j) (hi : i + q ≠ 0) :
    (dsimp% only [linearHomComplex_X]
      ModuleCat.Hom.hom ((linearHomComplexDualTensor R A B).f n)
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom (b ⊗ₜ φ)) :
        ModuleCat.of R (Cochain A B n)).v i j hij = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    linearHomComplexDualTensor_ιTensorObj_tmul, Cochain.comp_v _ _ _ i (i + q) j rfl (by omega),
    cochainFromTensorUnitLinearEquiv_symm_apply,
    Cochain.fromSingleMk_v_eq_zero _ _ _ _ _ hi, Limits.comp_zero]

/-- The dual-tensor comparison is natural in the source complex $`A`, contravariantly on both
sides. -/
@[reassoc]
lemma linearHomComplexDualTensor_naturality_source {A₁ A₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : A₁ ⟶ A₂) (B : CochainComplex (ModuleCat.{v} R) ℤ) :
    B ◁ linearHomComplexPrecomp R φ _ ≫ linearHomComplexDualTensor R A₁ B =
      linearHomComplexDualTensor R A₂ B ≫ linearHomComplexPrecomp R φ B := by
  rw [linearHomComplexDualTensor_def, linearHomComplexDualTensor_def, whisker_exchange_assoc,
    linearHomComplexComp_naturality_source, Category.assoc]

/-- The dual-tensor comparison is natural in the target complex $`B`. -/
@[reassoc]
lemma linearHomComplexDualTensor_naturality_target (A : CochainComplex (ModuleCat.{v} R) ℤ)
    {B₁ B₂ : CochainComplex (ModuleCat.{v} R) ℤ} (ψ : B₁ ⟶ B₂) :
    ψ ▷ _ ≫ linearHomComplexDualTensor R A B₂ =
      linearHomComplexDualTensor R A B₁ ≫ linearHomComplexPostcomp R A ψ := by
  rw [linearHomComplexDualTensor_def, linearHomComplexDualTensor_def, ← comp_whiskerRight_assoc,
    linearHomComplexFromTensorUnitIso_inv_naturality, comp_whiskerRight_assoc,
    linearHomComplexComp_naturality_target, Category.assoc]

section Isomorphism

variable (A B : CochainComplex (ModuleCat.{v} R) ℤ)

/-- On a summand $`B^p \otimes \operatorname{Hom}(A, R[0])^q`, the component on $`A^i` with
$`i + q = 0` of the dual-tensor comparison is Mathlib's contraction {name}`dualTensorHom`, after
identifying $`\operatorname{Hom}(A, R[0])^q` with the dual of $`A^i`. -/
private lemma vLinearMap_linearHomComplexDualTensor {p q n : ℤ} (h : p + q = n) {i : ℤ}
    (hi : i + q = 0) (t : ↑(B.X p) ⊗[R] ↑((linearHomComplex R A (𝟙_ _)).X q)) :
    Cochain.vLinearMap A B n i p (by omega) (((linearHomComplexDualTensor R A B).f n).hom
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t)) =
      dualTensorHom R (A.X i) (B.X p) (TensorProduct.comm R _ _ (TensorProduct.map LinearMap.id
        (cochainToTensorUnitLinearEquiv R A hi).toLinearMap t)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b φ =>
    rw [Cochain.vLinearMap_apply, linearHomComplexDualTensor_ιTensorObj_tmul_v A B h b φ hi]
    ext a
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul, dualTensorHom_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, cochainToTensorUnitLinearEquiv_apply]
    exact LinearMap.toSpanSingleton_apply ..

/-- On a summand $`B^p \otimes \operatorname{Hom}(A, R[0])^q`, the dual-tensor comparison vanishes
on $`A^i` unless $`i + q = 0`. -/
private lemma vLinearMap_linearHomComplexDualTensor_eq_zero {p q n : ℤ} (h : p + q = n)
    {i j : ℤ} (hij : i + n = j) (hi : i + q ≠ 0)
    (t : ↑(B.X p) ⊗[R] ↑((linearHomComplex R A (𝟙_ _)).X q)) :
    Cochain.vLinearMap A B n i j hij (((linearHomComplexDualTensor R A B).f n).hom
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t)) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul b φ =>
    rw [Cochain.vLinearMap_apply,
      linearHomComplexDualTensor_ιTensorObj_tmul_v_eq_zero A B h b φ hij hi, ModuleCat.hom_zero]

variable [∀ i, Module.Finite R (A.X i)] [∀ i, Module.Projective R (A.X i)]

/-- Under finite projectivity of $`A^i`, the contraction of
$`B^p \otimes \operatorname{Hom}(A, R[0])^q` onto the $`R`-linear maps from $`A^i` to $`B^p`, for
$`i + q = 0`, is a linear equivalence. -/
private noncomputable def dualTensorSummandEquiv {p q i : ℤ} (hi : i + q = 0) :
    (↑(B.X p) ⊗[R] ↑((linearHomComplex R A (𝟙_ _)).X q)) ≃ₗ[R] (A.X i →ₗ[R] B.X p) :=
  (TensorProduct.congr (LinearEquiv.refl R _) (cochainToTensorUnitLinearEquiv R A hi)).trans
    ((TensorProduct.comm R _ _).trans (dualTensorHomEquiv R (A.X i) (B.X p)))

private lemma vLinearMap_linearHomComplexDualTensor_eq {p q n : ℤ} (h : p + q = n) {i : ℤ}
    (hi : i + q = 0) (t : ↑(B.X p) ⊗[R] ↑((linearHomComplex R A (𝟙_ _)).X q)) :
    Cochain.vLinearMap A B n i p (by omega) (((linearHomComplexDualTensor R A B).f n).hom
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t)) =
      dualTensorSummandEquiv A B hi t := by
  simp [dualTensorSummandEquiv, vLinearMap_linearHomComplexDualTensor A B h hi t,
    ← toLinearMap_dualTensorHomEquiv, TensorProduct.congr]

/-- The inverse of the dual-tensor comparison in degree {lean}`n`, when $`A^i` vanishes for
$`i \notin S`: the component of a cochain on $`A^i` is sent back to the summand
$`B^{i+n} \otimes \operatorname{Hom}(A, R[0])^{-i}`. -/
private noncomputable def dualTensorInv (S : Finset ℤ) (n : ℤ) :
    Cochain A B n →ₗ[R] (B ⊗ linearHomComplex R A (𝟙_ _)).X n :=
  ∑ i ∈ S, (HomologicalComplex.ιTensorObj B (linearHomComplex R A _) (i + n) (-i) n
      (by omega)).hom ∘ₗ (dualTensorSummandEquiv A B (add_neg_cancel i)).symm.toLinearMap ∘ₗ
    Cochain.vLinearMap A B n i (i + n) rfl

/-- The inverse undoes the dual-tensor comparison on every summand. -/
private lemma dualTensorInv_linearHomComplexDualTensor (S : Finset ℤ)
    (hS : ∀ i ∉ S, IsZero (A.X i)) {p q n : ℤ} (h : p + q = n)
    (t : ↑(B.X p) ⊗[R] ↑((linearHomComplex R A (𝟙_ _)).X q)) :
    dualTensorInv A B S n (((linearHomComplexDualTensor R A B).f n).hom
        ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t)) =
      (HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t := by
  have key (i : ℤ) (hi : i + q = 0) :
      (HomologicalComplex.ιTensorObj B (linearHomComplex R A _) (i + n) (-i) n (by omega)).hom
          ((dualTensorSummandEquiv A B (add_neg_cancel i)).symm
            (Cochain.vLinearMap A B n i (i + n) rfl (((linearHomComplexDualTensor R A B).f n).hom
              ((HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t)))) =
        (HomologicalComplex.ιTensorObj B (linearHomComplex R A _) p q n h).hom t := by
    obtain rfl : q = -i := by omega
    obtain rfl : p = i + n := by omega
    rw [vLinearMap_linearHomComplexDualTensor_eq A B h hi, LinearEquiv.symm_apply_apply]
  rw [dualTensorInv, LinearMap.sum_apply, Finset.sum_eq_single (-q)]
  · exact key (-q) (neg_add_cancel q)
  · intro i _ hiq
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      vLinearMap_linearHomComplexDualTensor_eq_zero A B h rfl (by omega), map_zero,
      map_zero]
  · intro hq
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      Cochain.vLinearMap_eq_zero_of_isZero rfl (hS _ hq), map_zero, map_zero]

/-- The dual-tensor comparison undoes the inverse on every cochain. -/
private lemma linearHomComplexDualTensor_dualTensorInv (S : Finset ℤ)
    (hS : ∀ i ∉ S, IsZero (A.X i)) (n : ℤ) (z : Cochain A B n) :
    ((linearHomComplexDualTensor R A B).f n).hom (dualTensorInv A B S n z) = z := by
  refine Cochain.ext _ _ fun i j hij => ModuleCat.hom_ext ?_
  rw [← Cochain.vLinearMap_apply, ← Cochain.vLinearMap_apply]
  obtain rfl : j = i + n := hij.symm
  rw [dualTensorInv, LinearMap.sum_apply, map_sum, map_sum, Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply,
      vLinearMap_linearHomComplexDualTensor_eq A B _ (add_neg_cancel i),
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  · intro k _ hki
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      vLinearMap_linearHomComplexDualTensor_eq_zero A B _ rfl (by omega)]
  · intro hi
    exact Cochain.vLinearMap_eq_zero_of_isZero rfl (hS _ hi) _

end Isomorphism

/-- *The dual-tensor comparison is an isomorphism for finite complexes of finite projective
modules.* If every term of {lean}`A` is a finitely generated projective {lean}`R`-module and only
finitely many terms of {lean}`A` are nonzero, then
$`B \otimes \operatorname{Hom}(A, R[0]) \longrightarrow \operatorname{Hom}(A, B)` is an isomorphism
of complexes, for every complex {lean}`B`. -/
theorem isIso_linearHomComplexDualTensor (A B : CochainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Finite R (A.X i)] [∀ i, Module.Projective R (A.X i)] (S : Finset ℤ)
    (hS : ∀ i ∉ S, IsZero (A.X i)) : IsIso (linearHomComplexDualTensor R A B) := by
  have (n : ℤ) : IsIso ((linearHomComplexDualTensor R A B).f n) := by
    refine ⟨ModuleCat.ofHom (dualTensorInv A B S n), ?_, ?_⟩
    · refine HomologicalComplex.mapBifunctor.hom_ext fun p q h =>
        ModuleCat.MonoidalCategory.tensor_ext fun b φ => ?_
      exact dualTensorInv_linearHomComplexDualTensor A B S hS h (b ⊗ₜ φ)
    · exact ModuleCat.hom_ext (LinearMap.ext (linearHomComplexDualTensor_dualTensorInv A B S hS n))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The dual-tensor comparison is an isomorphism when {lean}`A` is a bounded complex of finitely
generated projective {lean}`R`-modules. -/
theorem isIso_linearHomComplexDualTensor_of_isStrictlyGE_of_isStrictlyLE
    (A B : CochainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (A.X i)]
    [∀ i, Module.Projective R (A.X i)] (a b : ℤ) [CochainComplex.IsStrictlyGE A a]
    [CochainComplex.IsStrictlyLE A b] :
    IsIso (linearHomComplexDualTensor R A B) :=
  isIso_linearHomComplexDualTensor A B (Finset.Icc a b) fun i hi => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    exact hi.elim (fun h => CochainComplex.isZero_of_isStrictlyGE A a i h)
      (fun h => CochainComplex.isZero_of_isStrictlyLE A b i h)

/-! ### The dual of a tensor product -/

/-- Uncurrying the cochain $`a \mapsto f(a) \cdot g` from {lean}`A` to $`B\lor`, for {lean}`g` of
degree {lean}`i` in $`B\lor` and {lean}`f` of degree {lean}`j` in $`A\lor`, gives the pairing
$`a \otimes b \mapsto f(a) g(b)` of {lean}`g` and {lean}`f` on $`A \otimes B`. -/
theorem
    _root_.CochainComplex.HomComplex.Cochain.curry_symm_comp_cochainFromTensorUnitLinearEquiv_symm
    {A B : CochainComplex (ModuleCat.{v} R) ℤ} {i j n : ℤ} (h : i + j = n)
    (g : Cochain B (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) i)
    (f : Cochain A (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) j) :
    Cochain.curry.symm (f.comp ((cochainFromTensorUnitLinearEquiv R (linearHomComplex R B (𝟙_ _))
      i).symm g) (by omega : j + i = n)) = g.dualDistrib f n h := by
  obtain ⟨φ, rfl⟩ := Cochain.toSingleMk_surjective f (-j) (by omega)
  obtain ⟨ψ, rfl⟩ := Cochain.toSingleMk_surjective g (-i) (by omega)
  refine Cochain.ext_tensorObj fun a b k l hab hkl => ModuleCat.MonoidalCategory.tensor_ext
    fun x y => ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  -- Both sides vanish unless `x` and `y` lie in the degrees `-j` and `-i` on which `f` and `g`
  -- are supported.
  by_cases ha : a = -j
  swap
  · rw [Cochain.curry_symm_v_hom_ιTensorObj_apply _ hkl hab x y rfl,
      Cochain.comp_v _ _ _ a (a + j) (a + n) rfl (by omega),
      Cochain.toSingleMk_v_eq_zero _ _ _ _ _ ha, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      Cochain.ιTensorObj_dualDistrib_v _ _ h a b k l (a + j) (b + i) hab hkl rfl rfl,
      Cochain.toSingleMk_v_eq_zero _ _ _ _ _ ha]
    simp
  subst ha
  rw [Cochain.curry_symm_v_hom_ιTensorObj_apply _ hkl hab x y (show -j + n = i by omega),
    Cochain.comp_v _ _ _ (-j) 0 i (by omega) (by omega), Cochain.toSingleMk_v,
    cochainFromTensorUnitLinearEquiv_symm_apply, Cochain.fromSingleMk_v]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply]
  rw [singleObjXSelf_hom_singleObjXSelf_inv_apply, Cochain.smul_v, ModuleCat.hom_smul,
    LinearMap.smul_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
  by_cases hb : b = -i
  swap
  · rw [Cochain.ιTensorObj_dualDistrib_v _ _ h (-j) b k l 0 (b + i) hab hkl (by omega) rfl,
      Cochain.toSingleMk_v_eq_zero _ _ _ _ _ hb, Cochain.toSingleMk_v_eq_zero _ _ _ _ _ hb]
    simp
  subst hb
  obtain rfl : l = 0 := by omega
  rw [Cochain.ιTensorObj_dualDistrib_v _ _ h (-j) (-i) k 0 0 0 hab hkl (by omega) (by omega),
    Cochain.toSingleMk_v, Cochain.toSingleMk_v]
  have hunit := congrArg (fun u => u.hom
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv.hom (φ.hom x) ⊗ₜ
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ (ModuleCat.{v} R))).inv.hom (ψ.hom y)))
    (HomologicalComplex.ι_leftUnitor_hom_f (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at hunit ⊢
  refine Eq.trans ?_ hunit.symm
  rw [Iso.inv_hom_id_apply]

/-- *The dual of a tensor product through currying.* The comparison
$`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor` is the dual-tensor comparison
$`B\lor \otimes A\lor \longrightarrow \operatorname{Hom}(A, B\lor)`, which sends $`g \otimes f` to
$`a \mapsto f(a) \cdot g`, followed by uncurrying
$`\operatorname{Hom}(A, \operatorname{Hom}(B, R[0])) \cong \operatorname{Hom}(A \otimes B, R[0])`.
-/
@[reassoc]
theorem linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv
    (A B : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexDualTensor R A (linearHomComplex R B (𝟙_ _)) ≫
        (linearHomComplexCurryIso A B (𝟙_ _)).inv =
      linearHomComplexDualDistrib R A B := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j h =>
    ModuleCat.MonoidalCategory.tensor_ext fun g f => ?_
  rw [ι_linearHomComplexDualDistrib_tmul, HomologicalComplex.comp_f]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (congrArg (fun z => ((linearHomComplexCurryIso A B _).inv.f n).hom z)
    (linearHomComplexDualTensor_ιTensorObj_tmul A _ i j n h g f)).trans ?_
  rw [linearHomComplexCurryIso_inv_f_apply]
  exact Cochain.curry_symm_comp_cochainFromTensorUnitLinearEquiv_symm h g f

/-- *The dual of a tensor product is the tensor product of the duals.* If every term of {lean}`A` is
a finitely generated projective module and only finitely many terms are nonzero, the comparison
$`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor` is an isomorphism of complexes, for every
complex {lean}`B`. -/
theorem isIso_linearHomComplexDualDistrib (A B : CochainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Finite R (A.X i)] [∀ i, Module.Projective R (A.X i)] (S : Finset ℤ)
    (hS : ∀ i ∉ S, IsZero (A.X i)) : IsIso (linearHomComplexDualDistrib R A B) := by
  have := isIso_linearHomComplexDualTensor A (linearHomComplex R B (𝟙_ _)) S hS
  rw [← linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv]
  infer_instance

/-- The comparison $`B\lor \otimes A\lor \longrightarrow (A \otimes B)\lor` is an isomorphism when
{lean}`A` is a bounded complex of finitely generated projective modules. -/
theorem isIso_linearHomComplexDualDistrib_of_isStrictlyGE_of_isStrictlyLE
    (A B : CochainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (A.X i)]
    [∀ i, Module.Projective R (A.X i)] (a b : ℤ) [CochainComplex.IsStrictlyGE A a]
    [CochainComplex.IsStrictlyLE A b] :
    IsIso (linearHomComplexDualDistrib R A B) := by
  have := isIso_linearHomComplexDualTensor_of_isStrictlyGE_of_isStrictlyLE A
    (linearHomComplex R B (𝟙_ _)) a b
  rw [← linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv]
  infer_instance

/-! ### Functionals on $`A \otimes B\lor` as operators from $`A` to $`B` -/

/-- *Functionals on $`A \otimes B\lor` are operators from {lean}`A` to {lean}`B`.* Currying
identifies the dual $`(A \otimes B\lor)\lor` with $`\operatorname{Hom}(A, B\lor\lor)`, and the
inverse of the chain-compatible bidual map $`j : B \longrightarrow B\lor\lor`
({name}`CochainComplex.bidualHom`, $`j(b) = (-1)^{|b|} (\varphi \mapsto \varphi(b))`) identifies
this with $`\operatorname{Hom}(A, B)` when every term of {lean}`B` is reflexive. Through the
comparison $`B\lor\lor \otimes A\lor \longrightarrow (A \otimes B\lor)\lor` it is $`j^{-1}` followed
by the dual-tensor comparison $`B \otimes A\lor \longrightarrow \operatorname{Hom}(A, B)`
({forward}`TauCeti.linearHomComplexDualDistrib_comp_linearHomComplexTensorDualIso_hom`). -/
noncomputable def linearHomComplexTensorDualIso (A B : CochainComplex (ModuleCat.{v} R) ℤ)
    [∀ p, Module.IsReflexive R (B.X p)] :
    linearHomComplex R (A ⊗ linearHomComplex R B (𝟙_ _)) (𝟙_ _) ≅ linearHomComplex R A B :=
  linearHomComplexCurryIso A (linearHomComplex R B (𝟙_ _)) (𝟙_ _) ≪≫
    ((linearHomComplexFunctor R).obj (Opposite.op A)).mapIso
      (asIso (CochainComplex.bidualHom B)).symm

variable (A B : CochainComplex (ModuleCat.{v} R) ℤ) [∀ p, Module.IsReflexive R (B.X p)]

/-- The operator read off a functional on $`A \otimes B\lor` is its curried form followed by the
inverse of the bidual map of {lean}`B`. -/
theorem linearHomComplexTensorDualIso_hom :
    (linearHomComplexTensorDualIso A B).hom =
      (linearHomComplexCurryIso A (linearHomComplex R B (𝟙_ _)) (𝟙_ _)).hom ≫
        linearHomComplexPostcomp R A (inv (CochainComplex.bidualHom B)) :=
  (rfl)

/-- The functional on $`A \otimes B\lor` of an operator $`T` from {lean}`A` to {lean}`B` is
$`a \otimes \varphi \mapsto j(T a)(\varphi)`: the bidual map of {lean}`B` followed by uncurrying. -/
theorem linearHomComplexTensorDualIso_inv :
    (linearHomComplexTensorDualIso A B).inv =
      linearHomComplexPostcomp R A (CochainComplex.bidualHom B) ≫
        (linearHomComplexCurryIso A (linearHomComplex R B (𝟙_ _)) (𝟙_ _)).inv :=
  (rfl)

/-- *Reading a functional as an operator through $`B\lor\lor \otimes A\lor`.* On the image of
$`B\lor\lor \otimes A\lor \longrightarrow (A \otimes B\lor)\lor`, the identification
$`(A \otimes B\lor)\lor \cong \operatorname{Hom}(A, B)` is the inverse of the bidual map
$`j : B \longrightarrow B\lor\lor` followed by the dual-tensor comparison
$`B \otimes A\lor \longrightarrow \operatorname{Hom}(A, B)`. -/
@[reassoc]
theorem linearHomComplexDualDistrib_comp_linearHomComplexTensorDualIso_hom :
    linearHomComplexDualDistrib R A (linearHomComplex R B (𝟙_ _)) ≫
        (linearHomComplexTensorDualIso A B).hom =
      inv (CochainComplex.bidualHom B) ▷ _ ≫ linearHomComplexDualTensor R A B := by
  rw [← linearHomComplexDualTensor_comp_linearHomComplexCurryIso_inv,
    linearHomComplexTensorDualIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    linearHomComplexDualTensor_naturality_target]
  -- The double dual `CochainComplex.linearDual` is taken into the single complex on
  -- `ModuleCat.of R R`, which is the tensor unit `𝟙_` of cochain complexes of modules.
  rfl

end TauCeti
