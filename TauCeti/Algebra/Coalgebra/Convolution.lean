/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Comultiplication as a convolution product

Let $`C` be an $`R`-algebra carrying a comultiplication. This file records that, for the convolution
product of linear maps from $`C` to $`C \otimes_{R} C` over $`R`, comultiplication is the
convolution product of the two canonical inclusions $`c \mapsto c \otimes 1` and
$`c \mapsto 1 \otimes c` of $`C` into its tensor square.

For the convolution dual {forward_lean}`Module.Dual R C` of a module carrying comultiplication
and counit data, the element $`1` is the counit and multiplication is successive contraction of
comultiplication. Only when the counit laws hold (for a {name}`Coalgebra`) is this $`1` a
multiplicative identity.

The file also provides the exterior convolution product {forward}`WithConv.mulTensor`: linear maps
out of modules $`M` and $`N`, valued in a (not necessarily unital or associative) algebra, applied
legwise on $`M \otimes_{R} N` and multiplied in the codomain. Its normalization rules (zero,
addition, scalars) and its multiplicativity for the convolution product make it the engine for
composition-level convolution calculations: when the coefficient multiplication is commutative and
associative, convolution products interleave legwise. Composing a multiplicative map with a
multiplication gives its exterior square ({forward}`NonUnitalAlgHom.toConv_coe_comp_mul'`, with the
algebra-map form {forward}`AlgHom.toConv_toLinearMap_comp_mul'`), and conversely a unital linear map
satisfying this identity is an algebra map ({forward}`AlgHom.ofConvMul`). The Leibniz-rule
counterpart, that a counit-valued derivation composed with multiplication is the sum of its two
exterior products with the counit, is in
{module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Basic`.

The file also records how convolution algebras change with their coefficients. An algebra map $`g`
from $`B` to $`B'` over $`R` induces Mathlib's {name}`AlgHom.convPostcomp` on convolution algebras,
and when $`B'` is a $`B`-algebra with a finite basis over $`B`, taking coordinates identifies the
convolution algebra with coefficients in $`B'` with a free module over the one with coefficients in
$`B`.

Finally, convolution products respect submodule-valued maps: the convolution product of maps with
values in $`R`-submodules $`M` and $`N` of the algebra has values in $`M \cdot N`, so the $`n`-th
convolution power of a map with values in $`M` has values in $`M^n`. Applied to an ideal $`I`,
viewed as an $`R`-submodule, and a point $`x = 1 + D` of an affine group with $`D` valued in $`I`,
this controls the binomial expansion of the powers of $`x`.

Last, a product map is dominant when one pair of points detects it: if $`x` and $`y` are linear maps
into an algebra whose convolution product $`(x \circ f) \cdot (y \circ g)` is injective, then
$`(f \otimes g) \circ \Delta` is injective.

## Main declarations

* {forward}`LinearMap.ofConv_one_eq_counit`: the convolution dual's $`1` is the counit.
* {forward}`LinearMap.convMul_eq_comp_tensorComponent`: convolution-dual multiplication as
  contraction.
* {forward}`LinearMap.tensorComponent_lTensor_comul`: successive contractions on the right tensor
  factor.
* {forward}`LinearMap.id_mul_algebraLinearMap_comp`: the convolution of the identity with a
  functional is the contraction of the comultiplication with that functional.
* {forward}`LinearMap.algebraLinearMap_comp_mul_id`: the mirror statement, contracting on the left.
* {forward}`IsGroupLikeElem.ofConv_convMul_apply`: at a group-like element, a convolution product is
  the product of the values.
* {forward}`IsGroupLikeElem.evalConv`: evaluation at a group-like element, as a homomorphism of
  convolution algebras into the coefficients.
* {forward}`TauCeti.Coalgebra.comul_eq_convMul_includeLeft_includeRight`: comultiplication as the
  convolution product of the two tensor inclusions.
* {forward}`TauCeti.Bialgebra.comulPoint_eq_include_mul`: the corresponding identity for the
  algebra-hom points of a commutative bialgebra.
* {forward}`AlgHom.toConv_comp_comulAlgHom`: the functorial form of the previous identity, after
  post-composing with an arbitrary algebra map out of the tensor square.
* {forward}`AlgHom.convMul_comp_bialgHom_distrib'`: pre-composition with a morphism of bialgebras
  distributes over the convolution product of algebra maps, for a source that need not be
  commutative.
* {forward}`TauCeti.Bialgebra.ofConv_one_eq_counitAlgHom` and
  {forward}`TauCeti.Bialgebra.toConv_counitAlgHom` identify the counit with the identity base-valued
  point.
* {forward}`AlgHom.map_comp_comulAlgHom_of_mul`: an algebra map into a commutative bialgebra
  respects the comultiplications when pre-composition with it is multiplicative on points.
* {forward}`AlgHom.translatedAlgHom`: the algebra map of $`(x, g) \mapsto f(x) \cdot g` for a point
  $`f`, with {forward}`AlgHom.toConv_translatedAlgHom`: it is the product of $`f` and the projection
  as points.
* {forward}`WithConv.mulTensor`: the exterior convolution product, with its normalization rules,
  {forward}`WithConv.mulTensor_convMul` and {forward}`WithConv.mulTensor_one_one`; its products with
  the convolution unit on opposite sides commute
  ({forward}`WithConv.commute_mulTensor_one_mulTensor_one`).
* {forward}`WithConv.mulTensorAlgHom`: the exterior product as an algebra map from the tensor
  product of convolution algebras.
* {forward}`NonUnitalAlgHom.toConv_coe_comp_mul'`: a non-unital algebra map composed with
  multiplication is its own exterior square, with the algebra-map form
  {forward}`AlgHom.toConv_toLinearMap_comp_mul'`; conversely, {forward}`AlgHom.ofConvMul` builds an
  algebra map from a unital linear map satisfying this identity.
* {forward}`WithConv.toConv_toLinearMap_injective`: a point (an $`R`-algebra map from $`A` to $`C`)
  is determined by its image in the convolution algebra of linear maps.
* {forward}`AlgHom.convPostcomp_mulTensor`: post-composition with an algebra map of the coefficients
  commutes with the exterior product.
* {forward}`Module.Basis.convCoordEquiv`: the coordinates of a convolution-algebra element in a
  finite basis of the coefficients, with {forward}`Module.Basis.convCoordEquiv_convPostcomp_mul`
  recording that they are linear over the convolution algebra of the smaller coefficient ring.
* {forward}`LinearMap.convMul_apply_mem_mul` and {forward}`LinearMap.convPow_apply_mem_pow`:
  convolution products and powers of submodule-valued maps.
* {forward}`LinearMap.injective_map_comp_comul_of_injective_convMul`: $`(f \otimes g) \circ \Delta`
  is injective when a convolution product $`(x \circ f) \cdot (y \circ g)` is.
-/

public section

open TensorProduct WithConv

namespace LinearMap

variable {R C : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- The element $`1` of the convolution dual is the counit. It is a multiplicative identity only
when the counit laws hold, as for a {name}`Coalgebra`. -/
@[simp]
theorem ofConv_one_eq_counit :
    (1 : WithConv (Module.Dual R C)).ofConv = Coalgebra.counit := by
  simp [convOne_def]

/-- Multiplication in the convolution dual is successive contraction of comultiplication. -/
theorem convMul_eq_comp_tensorComponent (f g : WithConv (Module.Dual R C)) :
    (f * g).ofConv = f.ofConv ∘ₗ tensorComponent g.ofConv ∘ₗ Coalgebra.comul := by
  have hp : f.ofConv ∘ₗ tensorComponent g.ofConv =
      LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv := by
    ext c d
    simp [mul_comm]
  rw [← comp_assoc, hp, convMul_def, comp_assoc]

/-- Successive contractions of a comultiplication on the right tensor factor are
contraction by the convolution product. -/
theorem tensorComponent_lTensor_comul {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : WithConv (Module.Dual R C)) (x : M ⊗[R] C) :
    tensorComponent f.ofConv
        ((tensorComponent g.ofConv).lTensor M (Coalgebra.comul.lTensor M x)) =
      tensorComponent (f * g).ofConv x := by
  simp [lTensor_def, convMul_eq_comp_tensorComponent, comp_assoc]

/-- Convolving the identity of an algebra carrying a comultiplication with a functional, viewed
as an algebra-valued map, is the contraction of the comultiplication with that functional:
$`c \mapsto \sum c_1 \varphi(c_2)`. -/
theorem id_mul_algebraLinearMap_comp {A : Type*} [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (φ : A →ₗ[R] R) :
    (toConv (LinearMap.id : A →ₗ[R] A) * toConv (Algebra.linearMap R A ∘ₗ φ)).ofConv =
      tensorComponent φ ∘ₗ Coalgebra.comul := by
  ext a
  simp only [convMul_apply, coe_comp, Function.comp_apply]
  induction (Coalgebra.comul (R := R) a : A ⊗[R] A) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c => simp [Algebra.smul_def, Algebra.commutes]

/-- Convolving a functional, viewed as an algebra-valued map, with the identity of an algebra
carrying a comultiplication is the contraction of the comultiplication with that functional on
the left: $`c \mapsto \sum \varphi(c_1) c_2`. -/
theorem algebraLinearMap_comp_mul_id {A : Type*} [Semiring A] [Algebra R A]
    [CoalgebraStruct R A] (φ : A →ₗ[R] R) :
    (toConv (Algebra.linearMap R A ∘ₗ φ) * toConv (LinearMap.id : A →ₗ[R] A)).ofConv =
      (TensorProduct.lid R A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ Coalgebra.comul := by
  ext a
  simp only [convMul_apply, coe_comp, Function.comp_apply]
  induction (Coalgebra.comul (R := R) a : A ⊗[R] A) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c => simp [Algebra.smul_def]

end LinearMap

/-- A convolution product evaluated at a group-like element is the product of the values. -/
theorem IsGroupLikeElem.ofConv_convMul_apply {R C A : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [Semiring A] [Algebra R A] {c : C} (hc : IsGroupLikeElem R c)
    (f g : WithConv (C →ₗ[R] A)) : (f * g).ofConv c = f.ofConv c * g.ofConv c := by
  rw [LinearMap.convMul_apply, hc.comul_eq_tmul_self, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

namespace IsGroupLikeElem

variable {R C M : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M] {m : M}

/-- Evaluation at a group-like element, a homomorphism from the convolution algebra to the
coefficients. -/
noncomputable def evalConv (hm : IsGroupLikeElem R m) : WithConv (M →ₗ[R] C) →ₐ[C] C where
  toFun f := f.ofConv m
  map_one' := by simp [hm.counit_eq_one]
  map_mul' f g := hm.ofConv_convMul_apply f g
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, hm.counit_eq_one]

@[simp, grind =]
theorem evalConv_apply (hm : IsGroupLikeElem R m) (f : WithConv (M →ₗ[R] C)) :
    hm.evalConv f = f.ofConv m :=
  (rfl)

end IsGroupLikeElem

namespace TauCeti

namespace Coalgebra

variable {R : Type*} {C : Type*} [CommSemiring R] [Semiring C] [Algebra R C]
  [_root_.CoalgebraStruct R C]

/-- *Comultiplication is the convolution product of the two tensor inclusions.* In the convolution
product on maps {lean}`C →ₗ[R] C ⊗[R] C`, the product of
{name (full := Algebra.TensorProduct.includeLeft)}`includeLeft` and
{name (full := Algebra.TensorProduct.includeRight)}`includeRight` multiplies the two legs of
$`\Delta c` back together in order, which is $`\Delta` itself.

Only the comultiplication _data_ is used, so this needs {name}`CoalgebraStruct` rather than
{name}`Coalgebra`: no coalgebra law, bialgebra compatibility or antipode axiom enters. -/
theorem comul_eq_convMul_includeLeft_includeRight :
    (toConv (Coalgebra.comul : C →ₗ[R] C ⊗[R] C) : WithConv (C →ₗ[R] C ⊗[R] C)) =
      toConv (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := C)).toLinearMap *
        toConv (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := C)).toLinearMap := by
  apply WithConv.ofConv_injective
  have hmul : LinearMap.mul' R (C ⊗[R] C) ∘ₗ
      TensorProduct.map
        (Algebra.TensorProduct.includeLeft (R := R) (A := C) (B := C)).toLinearMap
        (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := C)).toLinearMap =
      LinearMap.id := by
    -- Mathlib's `lmul'_comp_map` requires a commutative target algebra, whereas `C ⊗[R] C`
    -- is only a semiring here. `lift_includeLeft_includeRight` computes the same pure tensors,
    -- but identifying this linear composite still requires tensor-product extensionality.
    apply TensorProduct.ext
    ext x y
    simp
  simp only [LinearMap.convMul_def]
  rw [← LinearMap.comp_assoc, hmul]
  simp

end Coalgebra

namespace Bialgebra

variable {R : Type*} [CommSemiring R]

section Semiring

variable {H : Type*} [Semiring H] [_root_.Bialgebra R H]

/-- *Post-composition splits the comultiplication point into its two inclusions.* For any algebra
map $`\varphi` out of the tensor square, the point $`\varphi \circ \Delta` is the convolution
product of $`\varphi` restricted along the two inclusions.

The convolution monoid here is the one on points of {lean}`H` with values in the _commutative_
algebra {lean}`A`, so {lean}`H` itself need only be a semiring: the tensor square $`H \otimes_{R} H`
is used solely as the source of $`\varphi`, never as a convolution target. That is why this is
proved from the linear-map identity
{name}`TauCeti.Coalgebra.comul_eq_convMul_includeLeft_includeRight` rather than from
{forward}`TauCeti.Bialgebra.comulPoint_eq_include_mul`, which needs $`H \otimes_{R} H` to be
commutative. -/
theorem _root_.AlgHom.toConv_comp_comulAlgHom {A : Type*} [CommSemiring A] [Algebra R A]
    (phi : H ⊗[R] H →ₐ[R] A) :
    toConv (phi.comp (Bialgebra.comulAlgHom R H)) =
      toConv (phi.comp (Algebra.TensorProduct.includeLeft
        (R := R) (A := H) (B := H))) *
      toConv (phi.comp (Algebra.TensorProduct.includeRight
        (R := R) (A := H) (B := H))) := by
  apply WithConv.ofConv_injective
  apply AlgHom.toLinearMap_injective
  apply WithConv.toConv_injective
  rw [AlgHom.toLinearMap_convMul, AlgHom.comp_toLinearMap, Bialgebra.toLinearMap_comulAlgHom]
  -- Split `Δ` into the two tensor inclusions and distribute `phi` over their product.
  rw [← ofConv_toConv Coalgebra.comul, Coalgebra.comul_eq_convMul_includeLeft_includeRight,
    LinearMap.algHom_comp_convMul_distrib, toConv_ofConv]
  simp only [AlgHom.comp_toLinearMap]

/-- *Pre-composition with a morphism of bialgebras distributes over convolution*:
$`(f \cdot g) \circ h = (f \circ h) \cdot (g \circ h)` for algebra maps $`f, g` from $`H` to $`A`
over $`R` into a commutative algebra and a morphism of bialgebras {lean}`h : B →ₐc[R] H`.

Mathlib's {name}`AlgHom.convMul_comp_bialgHom_distrib` asks {lean}`B` to be commutative; here
{lean}`B` need only be a semiring. -/
theorem _root_.AlgHom.convMul_comp_bialgHom_distrib' {A B : Type*} [CommSemiring A] [Algebra R A]
    [Semiring B] [_root_.Bialgebra R B] (f g : WithConv (H →ₐ[R] A)) (h : B →ₐc[R] H) :
    (f * g).ofConv.comp (h : B →ₐ[R] H) =
      ofConv (toConv (f.ofConv.comp h) * toConv (g.ofConv.comp h)) := by
  simp only [AlgHom.convMul_def, ofConv_toConv, AlgHom.comp_assoc, BialgHom.map_comp_comulAlgHom,
    Algebra.TensorProduct.map_comp]

/-- The identity of the convolution monoid of base-valued points {lean}`H →ₐ[R] R` is the counit. -/
theorem ofConv_one_eq_counitAlgHom :
    (1 : WithConv (H →ₐ[R] R)).ofConv = Bialgebra.counitAlgHom R H := by
  rw [AlgHom.convOne_def, ofConv_toConv, Algebra.ofId_self, AlgHom.id_comp]

/-- The base-valued counit represents the identity convolution point. Use this explicitly:
{tactic}`simp [AlgHom.convOne_def]` expands the identity back to the counit. -/
theorem toConv_counitAlgHom :
    toConv (Bialgebra.counitAlgHom R H) = (1 : WithConv (H →ₐ[R] R)) := by
  rw [← ofConv_one_eq_counitAlgHom, toConv_ofConv]

end Semiring

variable {H : Type*} [CommSemiring H] [_root_.Bialgebra R H]

/-- The comultiplication point of a commutative bialgebra is the convolution product of the
two canonical tensor-factor points. This is the algebra-hom form of
{name}`Coalgebra.comul_eq_convMul_includeLeft_includeRight`. -/
theorem comulPoint_eq_include_mul :
    toConv (Bialgebra.comulAlgHom R H) =
      toConv (Algebra.TensorProduct.includeLeft
        (R := R) (A := H) (B := H)) *
      toConv (Algebra.TensorProduct.includeRight
        (R := R) (A := H) (B := H)) := by
  simpa only [AlgHom.id_comp] using
    (AlgHom.id R (H ⊗[R] H)).toConv_comp_comulAlgHom

/-- *A criterion for respecting comultiplication.* An {lean}`R`-algebra map {lean}`φ : A →ₐ[R] B` of
bialgebras, with {lean}`B` commutative, respects the comultiplications as soon as pre-composition
with {lean}`φ` is multiplicative on the convolution monoid of points of {lean}`B` with values in
$`B \otimes_{R} B`, where the comultiplication of {lean}`B` is the product of the two tensor
inclusions ({name}`TauCeti.Bialgebra.comulPoint_eq_include_mul`). In particular it suffices that
pre-composition with {lean}`φ` is multiplicative on points with values in every commutative
{lean}`R`-algebra. -/
theorem _root_.AlgHom.map_comp_comulAlgHom_of_mul {A B : Type*} [Semiring A] [CommSemiring B]
    [_root_.Bialgebra R A] [_root_.Bialgebra R B] (φ : A →ₐ[R] B)
    (hmul : ∀ f g : WithConv (B →ₐ[R] B ⊗[R] B),
      toConv ((f * g).ofConv.comp φ) = toConv (f.ofConv.comp φ) * toConv (g.ofConv.comp φ)) :
    (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R A) =
      (Bialgebra.comulAlgHom R B).comp φ := by
  refine WithConv.toConv_injective ?_
  rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
    Algebra.TensorProduct.map_comp_includeRight, ← hmul, ← comulPoint_eq_include_mul,
    ofConv_toConv]

end Bialgebra

end TauCeti

/-! ### Translated points

Let $`f`, an $`R`-algebra map from $`H` to $`B`, be a point of the affine monoid
$`G = \operatorname{Spec} H`, that is, a morphism $`X \to G` for $`X = \operatorname{Spec} B`. The
translated morphism is $`X \times G \to G`, $`(x, g) \mapsto f(x) \cdot g`. -/

namespace AlgHom

open Algebra.TensorProduct WithConv
open scoped TensorProduct

section Semiring

variable {R H B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The algebra map $`H \to B \otimes H` of the morphism $`(x, g) \mapsto f(x) \cdot g`. It sends
$`h` to $`\sum f(h_1) \otimes h_2`. -/
noncomputable def translatedAlgHom [Semiring B] [Algebra R B] (f : H →ₐ[R] B) : H →ₐ[R] B ⊗[R] H :=
  (Algebra.TensorProduct.map f (AlgHom.id R H)).comp (Bialgebra.comulAlgHom R H)

/-- The value of the algebra map of the translated morphism. -/
theorem translatedAlgHom_apply [Semiring B] [Algebra R B] (f : H →ₐ[R] B) (h : H) :
    f.translatedAlgHom h = Algebra.TensorProduct.map f (AlgHom.id R H) (Coalgebra.comul h) := by
  simp only [translatedAlgHom, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]

/-- For the identity morphism of $`G`, the translated morphism is the multiplication of $`G`. -/
@[simp]
theorem translatedAlgHom_id :
    (AlgHom.id R H).translatedAlgHom = Bialgebra.comulAlgHom R H := by
  rw [translatedAlgHom, Algebra.TensorProduct.map_id, AlgHom.id_comp]

end Semiring

/-- The translated morphism is the product of {lean}`f` and the projection to $`G`, as points of
$`G` with values in $`B \otimes H`. -/
theorem toConv_translatedAlgHom {R H B : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
    [CommSemiring B] [Algebra R B] (f : H →ₐ[R] B) : toConv f.translatedAlgHom =
    toConv ((includeLeft : B →ₐ[R] B ⊗[R] H).comp f) *
      toConv (includeRight : H →ₐ[R] B ⊗[R] H) := by
  rw [translatedAlgHom, AlgHom.toConv_comp_comulAlgHom, map_comp_includeLeft,
    map_comp_includeRight, AlgHom.comp_id]

end AlgHom

section ExteriorProduct

open WithConv TensorProduct

variable {R M N S : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [NonUnitalNonAssocSemiring S] [Module R S]
  [SMulCommClass R S S] [IsScalarTower R S S]

namespace WithConv

/-- The exterior convolution product on $`M \otimes_{R} N`: apply one factor on each tensor leg and
multiply the results in the coefficients. It underlies the Leibniz-rule manipulations for
counit-valued derivations (there at $`N = M`): a derivation $`d` composed with the multiplication of
the bialgebra is the sum $`\operatorname{mulTensor}(1, d) + \operatorname{mulTensor}(d, 1)` of its
two exterior products with the counit. -/
def mulTensor (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    WithConv (M ⊗[R] N →ₗ[R] S) :=
  toConv (LinearMap.mul' R S ∘ₗ map s.ofConv t.ofConv)

/-- The exterior product evaluates a pure tensor legwise and multiplies the results
in the coefficients. -/
@[simp]
lemma mulTensor_apply_tmul
    (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) (x : M) (y : N) :
    (mulTensor s t).ofConv (x ⊗ₜ[R] y) = s.ofConv x * t.ofConv y := by
  simp [mulTensor]

/-- The exterior product vanishes when the left factor is zero. -/
@[simp]
lemma mulTensor_zero_left (t : WithConv (N →ₗ[R] S)) :
    mulTensor (0 : WithConv (M →ₗ[R] S)) t = 0 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp

/-- The exterior product vanishes when the right factor is zero. -/
@[simp]
lemma mulTensor_zero_right (s : WithConv (M →ₗ[R] S)) :
    mulTensor s (0 : WithConv (N →ₗ[R] S)) = 0 := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp

/-- The exterior product is additive in the left factor. -/
@[simp]
lemma mulTensor_add_left (s₁ s₂ : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor (s₁ + s₂) t = mulTensor s₁ t + mulTensor s₂ t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [add_mul]

/-- The exterior product is additive in the right factor. -/
@[simp]
lemma mulTensor_add_right (s : WithConv (M →ₗ[R] S)) (t₁ t₂ : WithConv (N →ₗ[R] S)) :
    mulTensor s (t₁ + t₂) = mulTensor s t₁ + mulTensor s t₂ := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [mul_add]

/-- Scalars pull out of the left factor of the exterior product. -/
@[simp]
lemma mulTensor_smul_left (r : R) (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor (r • s) t = r • mulTensor s t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [smul_mul_assoc]

/-- Scalars pull out of the right factor of the exterior product. -/
@[simp]
lemma mulTensor_smul_right (r : R) (s : WithConv (M →ₗ[R] S)) (t : WithConv (N →ₗ[R] S)) :
    mulTensor s (r • t) = r • mulTensor s t := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp [mul_smul_comm]

end WithConv

end ExteriorProduct

section ExteriorProductAlgHom

variable {R A S : Type*} [CommSemiring R]

namespace NonUnitalAlgHom

variable [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]

/-- A multiplicative linear map composed with multiplication is its own exterior square:
the multiplicativity of the map, in convolution form. Neither algebra need be unital or
associative. -/
@[simp]
lemma toConv_coe_comp_mul' (g : A →ₙₐ[R] S) :
    toConv ((g : A →ₗ[R] S) ∘ₗ LinearMap.mul' R A) =
      mulTensor (toConv (g : A →ₗ[R] S)) (toConv (g : A →ₗ[R] S)) := by
  -- Not a re-derivation: this is Mathlib's `NonUnitalAlgHom.comp_mul'` transported into the
  -- file's own `mulTensor` vocabulary, which is what consumers rewrite with.
  exact congrArg toConv (NonUnitalAlgHom.comp_mul' g)

end NonUnitalAlgHom

namespace AlgHom

variable [Semiring A] [Algebra R A] [Semiring S] [Algebra R S]

/-- An algebra-map point composed with multiplication is its own exterior square. This is
{name}`NonUnitalAlgHom.toConv_coe_comp_mul'` in the {name}`AlgHom.toLinearMap` form that algebra-map
points are written in. -/
@[simp]
lemma toConv_toLinearMap_comp_mul' (g : A →ₐ[R] S) :
    toConv (g.toLinearMap ∘ₗ LinearMap.mul' R A) =
      mulTensor (toConv g.toLinearMap) (toConv g.toLinearMap) :=
  (g : A →ₙₐ[R] S).toConv_coe_comp_mul'

/-- *An algebra map from multiplicativity in convolution form.* A linear map $`g : A \to S` with
{lean}`g 1 = 1` whose composite with the multiplication of {lean}`A` is its own exterior square is
an algebra map; this is the converse of {name}`AlgHom.toConv_toLinearMap_comp_mul'`. -/
def ofConvMul (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) : A →ₐ[R] S :=
  AlgHom.ofLinearMap g.ofConv h1 fun a b => by
    simpa only [ofConv_toConv, LinearMap.comp_apply, LinearMap.mul'_apply,
      mulTensor_apply_tmul] using congrArg (fun F => F.ofConv (a ⊗ₜ[R] b)) hmul

/-- {lean}`AlgHom.ofConvMul g` evaluates as {lean}`g`. -/
@[simp]
theorem ofConvMul_apply (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) (a : A) :
    ofConvMul g h1 hmul a = g.ofConv a :=
  (rfl)

/-- The convolution element of {lean}`AlgHom.ofConvMul g` is {lean}`g`. -/
@[simp]
theorem toConv_toLinearMap_ofConvMul (g : WithConv (A →ₗ[R] S)) (h1 : g.ofConv 1 = 1)
    (hmul : toConv (g.ofConv ∘ₗ LinearMap.mul' R A) = mulTensor g g) :
    toConv (ofConvMul g h1 hmul).toLinearMap = g :=
  (rfl)

end AlgHom

/-- A point $`g`, an $`R`-algebra map from $`A` to $`C`, is determined by its image
{name}`WithConv.toConv` of {name}`AlgHom.toLinearMap` of $`g` in the convolution algebra of linear
maps. -/
theorem WithConv.toConv_toLinearMap_injective {R A C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring C] [Algebra R C] :
    Function.Injective fun g : WithConv (A →ₐ[R] C) => toConv g.ofConv.toLinearMap :=
  fun _ _ h => ofConv_injective (AlgHom.toLinearMap_injective (congrArg ofConv h))

end ExteriorProductAlgHom

section ExteriorConvolution

open WithConv TensorProduct

variable {R C D S : Type*} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]
  [NonUnitalCommSemiring S] [Module R S] [SMulCommClass R S S] [IsScalarTower R S S]

namespace WithConv

/-- The exterior product is multiplicative for convolution: products interleave
legwise. Only the comultiplication _data_ on each leg is used — no multiplication on the
sources and no bialgebra compatibility — so the two legs may be distinct coalgebras. The
coefficients need to be commutative and associative, but not unital. -/
@[simp]
lemma mulTensor_convMul
    (s u : WithConv (C →ₗ[R] S)) (t v : WithConv (D →ₗ[R] S)) :
    mulTensor s t * mulTensor u v = mulTensor (s * u) (t * v) := by
  refine ofConv_injective (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.convMul_apply, TensorProduct.comul_tmul, mulTensor_apply_tmul]
  -- On pure tensors `Δ x = a ⊗ b` and `Δ y = c ⊗ d` both sides are
  -- `s a * u b * (t c * v d)` up to `mul_mul_mul_comm`; extend additively in each leg.
  induction (CoalgebraStruct.comul x : C ⊗[R] C) with
  | add a b ha hb => simp_all [add_tmul, add_mul]
  | tmul a b =>
    induction (CoalgebraStruct.comul y : D ⊗[R] D) with
    | add c d hc hd => simp_all [tmul_add, mul_add]
    | tmul c d => simp [mul_mul_mul_comm]

end WithConv

end ExteriorConvolution

section ExteriorConvolutionUnit

open WithConv

variable {R C M N : Type*} [CommSemiring R] [CommSemiring C] [Algebra R C]
  [AddCommMonoid M] [Module R M] [Coalgebra R M]
  [AddCommMonoid N] [Module R N] [Coalgebra R N]

namespace WithConv

/-- The exterior product of the two counits is the counit of the tensor product. -/
@[simp]
theorem mulTensor_one_one :
    mulTensor (1 : WithConv (M →ₗ[R] C)) (1 : WithConv (N →ₗ[R] C)) = 1 := by
  apply ofConv_injective
  apply TensorProduct.ext
  ext m n
  simp [mul_comm]

/-- The exterior products of two linear maps with the convolution unit, on opposite sides,
commute. -/
theorem commute_mulTensor_one_mulTensor_one (f : WithConv (N →ₗ[R] C))
    (g : WithConv (M →ₗ[R] C)) : Commute (mulTensor 1 f) (mulTensor g 1) := by
  simp only [Commute, SemiconjBy, mulTensor_convMul, one_mul, mul_one]

/-- The exterior product as an algebra map from the tensor product of convolution algebras
to the convolution algebra of the tensor product. -/
noncomputable def mulTensorAlgHom :
    WithConv (M →ₗ[R] C) ⊗[R] WithConv (N →ₗ[R] C) →ₐ[R]
      WithConv (M ⊗[R] N →ₗ[R] C) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.lift (LinearMap.mk₂ R mulTensor mulTensor_add_left mulTensor_smul_left
      mulTensor_add_right mulTensor_smul_right))
    (fun _ _ _ _ => by simp) (by simp)

/-- On pure tensors, the exterior-product algebra map is the exterior product. -/
@[simp]
theorem mulTensorAlgHom_apply_tmul (f : WithConv (M →ₗ[R] C)) (g : WithConv (N →ₗ[R] C)) :
    mulTensorAlgHom (f ⊗ₜ[R] g) = mulTensor f g := by
  simp [mulTensorAlgHom, Algebra.TensorProduct.algHomOfLinearMapTensorProduct]

end WithConv

end ExteriorConvolutionUnit

section CoefficientChange

open WithConv

/-- Post-composition with an algebra map commutes with the exterior product. -/
theorem AlgHom.convPostcomp_mulTensor {R B B' M N : Type*} [CommSemiring R] [Semiring B]
    [Algebra R B] [Semiring B'] [Algebra R B'] [AddCommMonoid M] [Module R M] [Coalgebra R M]
    [AddCommMonoid N] [Module R N] [Coalgebra R N] (φ : B →ₐ[R] B') (f : WithConv (M →ₗ[R] B))
    (g : WithConv (N →ₗ[R] B)) :
    φ.convPostcomp (mulTensor f g) = mulTensor (φ.convPostcomp f) (φ.convPostcomp g) := by
  refine ofConv_injective (TensorProduct.ext' fun m n => ?_)
  simp

/-- A finite basis of {lean}`B'` over {lean}`B` identifies linear maps $`C \to B'` with families of
linear maps $`C \to B`, by taking coordinates. -/
noncomputable def _root_.Module.Basis.convCoordEquiv {ι B B' : Type*} [Finite ι]
    [Semiring B] [AddCommMonoid B'] [Module B B'] (b : Module.Basis ι B B') (R : Type*)
    [CommSemiring R] [Algebra R B] [Module R B'] [IsScalarTower R B B'] (C : Type*)
    [AddCommMonoid C] [Module R C] :
    WithConv (C →ₗ[R] B') ≃ₗ[R] (ι → WithConv (C →ₗ[R] B)) where
  toFun φ i := toConv ((b.coord i).restrictScalars R ∘ₗ φ.ofConv)
  invFun v := toConv ((b.equivFun.symm.toLinearMap.restrictScalars R) ∘ₗ
    _root_.LinearMap.pi fun i => (v i).ofConv)
  map_add' φ ψ := by ext; simp
  map_smul' r φ := by ext; simp
  left_inv φ := by
    ext c
    simp [LinearEquiv.symm_apply_eq, funext_iff]
  right_inv v := by
    ext i c
    simp [← Module.Basis.equivFun_apply]

section Basis

variable {ι B B' R C : Type*} [Finite ι] [CommSemiring R] [AddCommMonoid C] [Module R C]

section Module

variable [Semiring B] [AddCommMonoid B'] [Module B B'] [Algebra R B] [Module R B']
  [IsScalarTower R B B']

/-- The {lean}`i`-th component of {lean}`b.convCoordEquiv R C φ` is the {lean}`i`-th coordinate of
{lean}`φ`. -/
@[simp]
theorem _root_.Module.Basis.convCoordEquiv_apply (b : Module.Basis ι B B')
    (φ : WithConv (C →ₗ[R] B')) (i : ι) :
    b.convCoordEquiv R C φ i = toConv ((b.coord i).restrictScalars R ∘ₗ φ.ofConv) :=
  (rfl)

/-- The inverse of {lean}`b.convCoordEquiv R C` reassembles a family of coordinate maps. -/
@[simp]
theorem _root_.Module.Basis.convCoordEquiv_symm_apply (b : Module.Basis ι B B')
    (v : ι → WithConv (C →ₗ[R] B)) :
    (b.convCoordEquiv R C).symm v =
      toConv ((b.equivFun.symm.toLinearMap.restrictScalars R) ∘ₗ
        _root_.LinearMap.pi fun i => (v i).ofConv) :=
  (rfl)

end Module

variable [CommSemiring B] [Semiring B'] [Algebra B B'] [Algebra R B] [Algebra R B']
  [IsScalarTower R B B']

/-- Taking coordinates in a finite basis of {lean}`B'` over {lean}`B` is linear over the convolution
algebra with coefficients in {lean}`B`, which acts on maps into {lean}`B'` through post-composition
with {lean}`algebraMap B B'`. -/
theorem _root_.Module.Basis.convCoordEquiv_convPostcomp_mul [_root_.Coalgebra R C]
    (b : Module.Basis ι B B') (f : WithConv (C →ₗ[R] B)) (φ : WithConv (C →ₗ[R] B')) (i : ι) :
    b.convCoordEquiv R C ((IsScalarTower.toAlgHom R B B').convPostcomp (C := C) f * φ) i =
      f * b.convCoordEquiv R C φ i := by
  ext c
  simp only [Module.Basis.convCoordEquiv_apply, AlgHom.convPostcomp_apply_ofConv,
    _root_.LinearMap.convMul_apply, _root_.LinearMap.comp_apply, ofConv_toConv]
  induction (CoalgebraStruct.comul c : C ⊗[R] C) with
  | tmul x y => simp [← Algebra.smul_def]
  | add x y hx hy => simp_all [map_add]

end Basis

end CoefficientChange

section SubmoduleValued

open WithConv

namespace LinearMap

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Semiring A]
  [Algebra R A]

/-- The convolution product of a linear map with values in a submodule {lean}`M` and one with values
in a submodule {lean}`N` has values in $`M \cdot N`. -/
theorem convMul_apply_mem_mul [CoalgebraStruct R C] {M N : Submodule R A}
    {f g : WithConv (C →ₗ[R] A)} (hf : ∀ c, f c ∈ M) (hg : ∀ c, g c ∈ N) (c : C) :
    (f * g) c ∈ M * N := by
  rw [(Coalgebra.Repr.arbitrary R c).convMul_apply]
  exact (M * N).sum_mem fun i _ => Submodule.mul_mem_mul (hf _) (hg _)

/-- The {lean}`n`-th convolution power of a linear map with values in a submodule {lean}`M` has
values in $`M^n`. -/
theorem convPow_apply_mem_pow [_root_.Coalgebra R C] {M : Submodule R A}
    {f : WithConv (C →ₗ[R] A)} (hf : ∀ c, f c ∈ M) (n : ℕ) (c : C) : (f ^ n) c ∈ M ^ n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih => simpa [pow_succ, Submodule.pow_succ] using convMul_apply_mem_mul ih hf c

end LinearMap

end SubmoduleValued

section Injective

open WithConv

namespace LinearMap

variable {R C D E A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [CoalgebraStruct R C] [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
  [Semiring A] [Algebra R A]

/-- *Dominance of a product map, tested on a pair of points.* Let {lean}`f : C →ₗ[R] D` and
{lean}`g : C →ₗ[R] E` be linear maps out of a module with a comultiplication, and
{lean}`x : D →ₗ[R] A` and {lean}`y : E →ₗ[R] A` linear maps into an algebra. If the convolution
product $`(x \circ f) \cdot (y \circ g)` is injective, then so is $`(f \otimes g) \circ \Delta`.

For the restrictions {lean}`f` and {lean}`g` of functions on an affine group scheme $`G` to closed
subgroup schemes $`B` and $`U`, and points {lean}`x` of $`B` and {lean}`y` of $`U` with values in
{lean}`A`, the convolution product is the point $`x y` of $`G`; it is injective, for instance, when
$`x y` is the generic point of a dense open subscheme of an integral $`G`. -/
theorem injective_map_comp_comul_of_injective_convMul (f : C →ₗ[R] D) (g : C →ₗ[R] E)
    (x : D →ₗ[R] A) (y : E →ₗ[R] A)
    (h : Function.Injective (toConv (x ∘ₗ f) * toConv (y ∘ₗ g) : WithConv (C →ₗ[R] A))) :
    Function.Injective (TensorProduct.map f g ∘ₗ Coalgebra.comul (R := R) (A := C)) := by
  have hcomp : (toConv (x ∘ₗ f) * toConv (y ∘ₗ g) : WithConv (C →ₗ[R] A)).ofConv =
      (LinearMap.mul' R A ∘ₗ TensorProduct.map x y) ∘ₗ
        (TensorProduct.map f g ∘ₗ Coalgebra.comul) := by
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv, ofConv_toConv,
      TensorProduct.map_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  refine Function.Injective.of_comp (f := LinearMap.mul' R A ∘ₗ TensorProduct.map x y) ?_
  rw [← LinearMap.coe_comp, ← hcomp]
  exact h

end LinearMap

end Injective
