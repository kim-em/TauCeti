/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Inverse
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction of a character

Let $`f` from $`C` to $`D` be a morphism of coalgebras over a commutative ring $`R`, with $`C` flat,
and let $`\chi` be a group-like element of $`D`. The base ring $`R` is a right $`D`-comodule through
$`\chi`, with coaction $`r \mapsto r \otimes \chi` ({name}`TauCeti.Comodule.groupLike`). This file
computes the comodule induced from it ({name}`TauCeti.Comodule.induced`): it is the subcomodule of
the regular comodule $`C`

```
{c | ∑ f c₁ ⊗ c₂ = χ ⊗ c},
```

the $`\chi`-weight space of $`C` for the left coaction of $`D` through $`f`, with $`C` coacting by
the comultiplication.

For an affine monoid or group scheme $`G = \operatorname{Spec} C` and a closed submonoid
$`B = \operatorname{Spec} D`, with $`f` the restriction of functions and $`\chi` a multiplicative
function on $`B` with $`\chi(1) = 1`, these are the functions $`F` on $`G` with
$`F(b g) = \chi(b) F(g)`, and $`G` acts on them by right translation. When $`G` is an affine group
scheme and $`B` a closed subgroup scheme for which the quotient of $`G` by $`B` exists and the
quotient map is a $`B`-torsor, $`\chi` is a character of $`B` and these functions are the global
sections of the line bundle on the quotient attached to $`\chi`; for a Borel subgroup of a reductive
group they are the induced modules of highest weight theory. No such line bundle is available for a
general submonoid, where only the description by functions applies. The identification with the
induced comodule carries evaluation at the identity, the counit of Frobenius reciprocity
({name}`TauCeti.Comodule.inducedEval`), to the counit of $`C`. For bialgebras the weight spaces
multiply: the product of functions of weights $`\chi` and $`\psi` has weight $`\chi \cdot \psi`.

No antipode is used, so the statements apply to bialgebras such as the coordinate ring of the
monoid of matrices. For Hopf algebras the antipode turns these functions into the functions with
$`F(g b) = \chi(b)^{-1} F(g)` under left translation; see
{module -checked}`TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular`.

## Main declarations

* {forward}`LinearMap.leftSemiInvariants`: the elements $`c` with
  $`\sum f(c_1) \otimes c_2 = h \otimes c`, for a linear map $`f` and any $`h`, as a subcomodule of
  the regular comodule.
* {forward}`GroupLike.leftWeightSubcomodule`: the functions with $`F(b g) = \chi(b) F(g)`, as a
  subcomodule of the regular comodule.
* {forward}`GroupLike.matrixCoefficient_mem_leftWeightSubcomodule`: the matrix coefficients of a
  linear functional that is semi-invariant of weight $`\chi` are functions with
  $`F(b g) = \chi(b) F(g)`.
* {forward}`GroupLike.apply_eq_counit_smul_of_mem_leftWeightSubcomodule`: such a function restricts
  along $`f` to $`F(1) \chi`.
* {forward}`TauCeti.Comodule.mem_induced_groupLike_iff`: the cotensor equalizer for a module on
  which $`D` coacts through $`\chi`.
* {forward}`TauCeti.Comodule.inducedGroupLikeHom` and
  {forward}`TauCeti.Comodule.inducedGroupLikeInv`: the mutually inverse comodule morphisms between
  the comodule induced from $`\chi` and {forward}`GroupLike.leftWeightSubcomodule`, given by
  $`r \otimes c \mapsto r \cdot c` and $`c \mapsto 1 \otimes c`.
* {forward}`TauCeti.Comodule.counit_inducedGroupLikeHom`: evaluation at the identity is the counit.
* {forward}`GroupLike.mul_mem_leftWeightSubcomodule` and
  {forward}`GroupLike.pow_mem_leftWeightSubcomodule`: weights add under multiplication of functions.
* {forward}`GroupLike.val_mem_leftWeightSubcomodule_mapGroupLike`: a character of $`C`, as a
  function, has left weight its restriction along $`f`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., I.3.3 and II.2.1.
* J. S. Milne, _Algebraic Groups_ (2017), Definition 22.21.
-/

public section

open scoped TensorProduct

attribute [local instance] TauCeti.Comodule.cofree

universe u v w x

namespace TauCeti.Comodule

section SemiInvariants

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D]

/-- For a linear map $`f : C \to D` and an element {lean}`h` of {lean}`D`, the elements $`c` of
{lean}`C` with $`\sum f(c_1) \otimes c_2 = h \otimes c` form a subcomodule of the regular comodule.
For a function on a group this says that the function is semi-invariant under the left translations
by a subgroup, and the coaction is the right translation. -/
noncomputable def _root_.LinearMap.leftSemiInvariants (f : C →ₗ[R] D) (h : D) : Subcomodule R C C :=
  Hom.ker (Hom.cofreeLift (C := C) f -
    Hom.cofreeLift (C := C) (LinearMap.toSpanSingleton R D h ∘ₗ Coalgebra.counit))

/-- An element {lean}`c` is left semi-invariant exactly when
$`\sum f(c_1) \otimes c_2 = h \otimes c`. -/
@[simp]
theorem _root_.LinearMap.mem_leftSemiInvariants {f : C →ₗ[R] D} {h : D} {c : C} :
    c ∈ f.leftSemiInvariants h ↔ f.rTensor C (Coalgebra.comul c) = h ⊗ₜ[R] c := by
  -- `sub_eq_zero` needs a group; this is the instance `Hom.sub_apply` uses for the difference
  -- in `leftSemiInvariants`.
  let _ : AddCommGroup (D ⊗[R] C) := Module.addCommMonoidToAddCommGroup R
  rw [LinearMap.leftSemiInvariants, Hom.mem_ker, Hom.sub_apply, sub_eq_zero]
  simp [Hom.cofreeLift_apply, LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul]

end SemiInvariants

end TauCeti.Comodule

namespace GroupLike

open TauCeti TauCeti.Comodule

section Coalgebra

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- The {lean}`χ`-weight space of a coalgebra {lean}`C` for the left coaction
$`c \mapsto \sum f(c_1) \otimes c_2` of {lean}`D` through a coalgebra morphism
{lean}`f : C →ₗc[R] D`, as a subcomodule of the regular comodule {lean}`C`. It consists of the $`c`
with $`\sum f(c_1) \otimes c_2 = \chi \otimes c` ({forward}`GroupLike.mem_leftWeightSubcomodule`):
the functions $`F` with $`F(b g) = \chi(b) F(g)`, under right translation. -/
noncomputable def leftWeightSubcomodule (χ : GroupLike R D) (f : C →ₗc[R] D) :
    Subcomodule R C C :=
  (f : C →ₗ[R] D).leftSemiInvariants (χ : D)

/-- An element {lean}`c` has left weight {lean}`χ` exactly when
$`\sum f(c_1) \otimes c_2 = \chi \otimes c`. -/
@[simp]
theorem mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₗc[R] D} {c : C} :
    c ∈ χ.leftWeightSubcomodule f ↔
      (f : C →ₗ[R] D).rTensor C (Coalgebra.comul c) = (χ : D) ⊗ₜ[R] c :=
  LinearMap.mem_leftSemiInvariants

/-- *Matrix coefficients of a semi-invariant functional have its weight.* Let {lean}`φ` be a linear
functional on a {lean}`C`-comodule {lean}`M` which is semi-invariant of weight {lean}`χ` along
{lean}`f`: the image under {lean}`f` of the matrix coefficient $`\sum \varphi(m_0) m_1` of every
vector {lean}`m` is $`\varphi(m) \chi`. Then each of these matrix coefficients has left weight
{lean}`χ`. For a closed submonoid $`B` of an affine monoid $`G` this reads: if
$`\varphi(b m) = \chi(b) \varphi(m)` for $`b` in $`B`, then the function $`g \mapsto \varphi(g m)`
satisfies $`F(b g) = \chi(b) F(g)`. This is the morphism into the induced module that Frobenius
reciprocity attaches to {lean}`φ`. -/
theorem matrixCoefficient_mem_leftWeightSubcomodule {M : Type x} [AddCommMonoid M] [Module R M]
    [Comodule R C M] {χ : GroupLike R D} {f : C →ₗc[R] D} {φ : Module.Dual R M}
    (hφ : ∀ m, f (matrixCoefficient (C := C) φ m) = φ m • (χ : D)) (m : M) :
    matrixCoefficient (C := C) φ m ∈ χ.leftWeightSubcomodule f := by
  have h : (f : C →ₗ[R] D) ∘ₗ matrixCoefficientLinear (C := C) φ =
      LinearMap.toSpanSingleton R D (χ : D) ∘ₗ φ :=
    LinearMap.ext fun m ↦ by simpa using hφ m
  rw [mem_leftWeightSubcomodule, comul_matrixCoefficient, LinearMap.rTensor_def,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, h, LinearMap.comp_id,
    matrixCoefficient_def]
  induction coact (R := R) (C := C) m with
  | tmul x c => simp [TensorProduct.smul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]

/-- *The restriction of a function of left weight {lean}`χ`.* A function $`F` with
$`F(b g) = \chi(b) F(g)` restricts along {lean}`f` to $`F(1) \chi`: in terms of coalgebras,
$`f c = \varepsilon(c) \cdot \chi`. -/
theorem apply_eq_counit_smul_of_mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₗc[R] D}
    {c : C} (hc : c ∈ χ.leftWeightSubcomodule f) :
    f c = Coalgebra.counit (R := R) c • (χ : D) := by
  -- Apply `id ⊗ ε` to the weight equation `(f ⊗ id) (Δ c) = χ ⊗ c`.
  simpa using Coalgebra.apply_eq_counit_smul_of_rTensor_comul_eq_tmul
    (mem_leftWeightSubcomodule.mp hc)

end Coalgebra

section Bialgebra

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [Semiring D] [Bialgebra R D]

/-- The constant function $`1` has trivial left weight. -/
theorem one_mem_leftWeightSubcomodule (f : C →ₐc[R] D) :
    (1 : C) ∈ (1 : GroupLike R D).leftWeightSubcomodule f.toCoalgHom := by
  rw [mem_leftWeightSubcomodule, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul]
  simp

/-- An element {lean}`c` has left weight {lean}`χ` exactly when
$`(f \otimes id) (\Delta c) = \chi \otimes c`, where $`f \otimes id` is the tensor product of the
algebra maps: this form is multiplicative in {lean}`c`. -/
theorem mem_leftWeightSubcomodule_iff_map_comul {χ : GroupLike R D} {f : C →ₐc[R] D} {c : C} :
    c ∈ χ.leftWeightSubcomodule f.toCoalgHom ↔
      Algebra.TensorProduct.map (f : C →ₐ[R] D) (AlgHom.id R C) (Coalgebra.comul c) =
        (χ : D) ⊗ₜ[R] c := by
  -- The coalgebra map and the algebra map of `f` have the same underlying linear map.
  rw [mem_leftWeightSubcomodule, BialgHom.toCoalgHom_toLinearMap,
    ← BialgHom.toAlgHom_toLinearMap, ← AlgHom.toLinearMap_eq_coe,
    AlgHom.rTensor_toLinearMap_apply]

/-- *Weights add under multiplication.* The product of functions of left weights {lean}`χ` and
{lean}`ψ` has left weight $`\chi \cdot \psi`. -/
theorem mul_mem_leftWeightSubcomodule {χ ψ : GroupLike R D} {f : C →ₐc[R] D} {a b : C}
    (ha : a ∈ χ.leftWeightSubcomodule f.toCoalgHom)
    (hb : b ∈ ψ.leftWeightSubcomodule f.toCoalgHom) :
    a * b ∈ (χ * ψ).leftWeightSubcomodule f.toCoalgHom := by
  -- `f ⊗ id` is multiplicative, and so is the comultiplication.
  rw [mem_leftWeightSubcomodule_iff_map_comul] at ha hb ⊢
  rw [Bialgebra.comul_mul, map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, val_mul]

/-- The {lean}`n`th power of a function of left weight {lean}`χ` has left weight $`\chi^n`. -/
theorem pow_mem_leftWeightSubcomodule {χ : GroupLike R D} {f : C →ₐc[R] D} {a : C}
    (ha : a ∈ χ.leftWeightSubcomodule f.toCoalgHom) (n : ℕ) :
    a ^ n ∈ (χ ^ n).leftWeightSubcomodule f.toCoalgHom := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact one_mem_leftWeightSubcomodule f
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_mem_leftWeightSubcomodule ih ha

/-- *Characters are weight functions.* A character {lean}`g` of {lean}`C`, as a function, has left
weight its restriction {lean}`f g` along {lean}`f`: it satisfies $`g(b x) = g(b) g(x)`. -/
theorem val_mem_leftWeightSubcomodule_mapGroupLike (g : GroupLike R C) (f : C →ₐc[R] D) :
    (g : C) ∈ (f.mapGroupLike g).leftWeightSubcomodule f.toCoalgHom := by
  rw [mem_leftWeightSubcomodule, g.isGroupLikeElem_val.comul_eq_tmul_self,
    LinearMap.rTensor_tmul, BialgHom.val_mapGroupLike, BialgHom.toCoalgHom_toLinearMap,
    LinearMap.coe_ofClass]

end Bialgebra

end GroupLike

namespace TauCeti.Comodule

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable (f : C →ₗc[R] D) (χ : GroupLike R D)

/-- *The cotensor equalizer for a character.* Let {lean}`D` coact on a module {lean}`M` through a
group-like element {lean}`χ`. A tensor $`t \in M \otimes_{R} C` lies in the induced comodule exactly
when $`(id \otimes (f \otimes id) \circ \Delta) t = (id \otimes (\chi \otimes \cdot)) t` in
$`M \otimes_{R} (D \otimes_{R} C)`. -/
theorem mem_induced_groupLike_iff {M : Type x} [AddCommMonoid M] [Module R M] {t : M ⊗[R] C} :
    letI := groupLike (R := R) (C := D) (M := M) χ
    t ∈ induced f M ↔
      ((f : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul).lTensor M t =
        (TensorProduct.mk R D C (χ : D)).lTensor M t := by
  let _ := groupLike (R := R) (C := D) (M := M) χ
  have h : (coact (R := R) (C := D) (M := M)).rTensor C t =
      (TensorProduct.assoc R M D C).symm ((TensorProduct.mk R D C (χ : D)).lTensor M t) := by
    induction t using TensorProduct.inductionOn with
    | tmul m c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_induced_iff, h, (TensorProduct.assoc R M D C).symm.injective.eq_iff, eq_comm]

/-- The tensor $`1 \otimes c` lies in the comodule induced from the character {lean}`χ` exactly when
{lean}`c` has left weight {lean}`χ`. -/
theorem one_tmul_mem_induced_groupLike_iff {c : C} :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (1 : R) ⊗ₜ[R] c ∈ induced f R ↔ c ∈ χ.leftWeightSubcomodule f := by
  rw [mem_induced_groupLike_iff, GroupLike.mem_leftWeightSubcomodule, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
    ← TensorProduct.lid_symm_apply, ← TensorProduct.lid_symm_apply,
    (TensorProduct.lid R (D ⊗[R] C)).symm.injective.eq_iff]

/-- The comodule morphism $`c \mapsto 1 \otimes c` from the functions of left weight {lean}`χ` to
the comodule induced from the character {lean}`χ`. -/
noncomputable def inducedGroupLikeInv :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Hom R C (χ.leftWeightSubcomodule f) (induced f R) :=
  letI := groupLike (R := R) (C := D) (M := R) χ
  ((Hom.cofreeLift (C := C) (Coalgebra.counit (R := R) (A := C))).comp
    (Subcomodule.subtype (χ.leftWeightSubcomodule f))).codRestrict (induced f R) fun c ↦ by
      rw [Hom.comp_apply, Subcomodule.subtype_apply, Hom.cofreeLift_apply, instSelf_coact,
        Coalgebra.rTensor_counit_comul]
      exact (one_tmul_mem_induced_groupLike_iff f χ).mpr c.property

/-- The comparison {name}`inducedGroupLikeInv` sends {lean}`c` to $`1 \otimes c`. -/
@[simp]
theorem coe_inducedGroupLikeInv_apply (c : χ.leftWeightSubcomodule f) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (inducedGroupLikeInv f χ c : R ⊗[R] C) = (1 : R) ⊗ₜ[R] (c : C) := by
  rw [inducedGroupLikeInv, Hom.codRestrict_apply, Hom.comp_apply, Subcomodule.subtype_apply,
    Hom.cofreeLift_apply, instSelf_coact, Coalgebra.rTensor_counit_comul]

/-- The comparison $`c \mapsto 1 \otimes c` is bijective. -/
theorem inducedGroupLikeInv_bijective :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Function.Bijective (inducedGroupLikeInv f χ) := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  refine ⟨fun c c' h ↦ Subtype.ext ?_, fun t ↦ ?_⟩
  · have h' := congrArg (fun s : induced f R ↦ TensorProduct.lid R C (s : R ⊗[R] C)) h
    simpa using h'
  · have ht : (1 : R) ⊗ₜ[R] TensorProduct.lid R C (t : R ⊗[R] C) = (t : R ⊗[R] C) := by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
    refine ⟨⟨TensorProduct.lid R C (t : R ⊗[R] C),
      (one_tmul_mem_induced_groupLike_iff f χ).mp (ht.symm ▸ t.property)⟩, Subtype.ext ?_⟩
    rw [coe_inducedGroupLikeInv_apply, ht]

/-- *Induction of a character.* The comodule induced from the base ring, on which {lean}`D` coacts
through the group-like element {lean}`χ`, is the comodule of functions of left weight {lean}`χ`: the
morphism $`r \otimes c \mapsto r \cdot c` is the inverse of {name}`inducedGroupLikeInv`. -/
noncomputable def inducedGroupLikeHom :
    letI := groupLike (R := R) (C := D) (M := R) χ
    Hom R C (induced f R) (χ.leftWeightSubcomodule f) :=
  letI := groupLike (R := R) (C := D) (M := R) χ
  Hom.inverse (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ)

/-- The comparison {name}`inducedGroupLikeHom` is inverse to {name}`inducedGroupLikeInv` on the
induced comodule. -/
@[simp]
theorem inducedGroupLikeInv_inducedGroupLikeHom
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    inducedGroupLikeInv f χ (inducedGroupLikeHom f χ t) = t := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  exact congrArg (fun k ↦ k t)
    (Hom.comp_inverse (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ))

/-- The comparison {name}`inducedGroupLikeHom` is inverse to {name}`inducedGroupLikeInv` on the
functions of left weight {lean}`χ`. -/
@[simp]
theorem inducedGroupLikeHom_inducedGroupLikeInv (c : χ.leftWeightSubcomodule f) :
    inducedGroupLikeHom f χ (inducedGroupLikeInv f χ c) = c := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  exact congrArg (fun k ↦ k c)
    (Hom.inverse_comp_self (inducedGroupLikeInv f χ) (inducedGroupLikeInv_bijective f χ))

/-- The comparison {name}`inducedGroupLikeHom` sends $`r \otimes c` to $`r \cdot c`. -/
@[simp]
theorem coe_inducedGroupLikeHom_apply
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    (inducedGroupLikeHom f χ t : C) = TensorProduct.lid R C (t : R ⊗[R] C) := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  have h := congrArg Subtype.val (inducedGroupLikeInv_inducedGroupLikeHom f χ t)
  rw [coe_inducedGroupLikeInv_apply] at h
  rw [← h, TensorProduct.lid_tmul, one_smul]

/-- *Evaluation at the identity is the counit.* Under the identification of the comodule induced
from {lean}`χ` with the functions of left weight {lean}`χ`, the counit of Frobenius reciprocity
{name}`inducedEval` is the counit of {lean}`C`. -/
theorem counit_inducedGroupLikeHom
    (t : letI := groupLike (R := R) (C := D) (M := R) χ; induced f R) :
    letI := groupLike (R := R) (C := D) (M := R) χ
    letI := Corestrict (M := induced f R) f
    Coalgebra.counit (R := R) (inducedGroupLikeHom f χ t : C) = inducedEval f t := by
  let _ := groupLike (R := R) (C := D) (M := R) χ
  rw [coe_inducedGroupLikeHom_apply, inducedEval_apply, cofreeCounit_def]
  generalize (t : R ⊗[R] C) = s
  induction s using TensorProduct.inductionOn with
  | tmul r c => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end TauCeti.Comodule
