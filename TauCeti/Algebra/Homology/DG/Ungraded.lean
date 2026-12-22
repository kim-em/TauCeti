/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.Algebra.Homology.DG.Twisted.Continuation
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
import TauCeti.Algebra.Ring.NegOnePow
import scripts.DocRoles

set_option doc.verso true

/-!
# Ungraded differential algebras and modules, and matrices over them

An *ungraded differential algebra* is an $`R`-algebra $`A` with an $`R`-linear map $`d` which
squares to zero and satisfies the Leibniz rule $`d(a \cdot b) = d(a) \cdot b + a \cdot d(b)` with no
sign ({forward}`TauCeti.IsUngradedDGAlgebra`). An *ungraded differential right module* over it is a
right $`A`-module $`M`, written as a module over $`A^{mop}`, with a square-zero $`R`-linear map
$`\operatorname{dM}` such that
$`\operatorname{dM}(m \cdot a) = \operatorname{dM}(m) \cdot a + m \cdot d(a)`
({forward}`TauCeti.IsUngradedDGRightModule`).

These are the algebraic objects of bordered Heegaard Floer homology over $`\mathbb{F}_2`, whose
strands algebras are graded by noncommutative groups rather than by $`\mathbb{Z}`. Tau Ceti's
differential graded algebras ({name}`TauCeti.IsDGAlgebra`) are internally $`\mathbb{Z}`-graded with
a differential of degree one, so an ungraded differential does not fit them: placing an algebra in
degree zero forces the differential to vanish. Over a ring of characteristic two the Koszul signs of
the graded theory all disappear, which is why the ungraded Leibniz rule is the right one there:
forgetting the grading, the differential of a nonunital DG algebra is then an ungraded differential
({forward}`TauCeti.IsNonUnitalDGAlgebra.isUngradedDGAlgebra`).

The differential acts on matrices over $`A` entrywise, through {name}`Matrix.map`, and satisfies the
Leibniz rule for matrix products ({forward}`TauCeti.IsUngradedDGAlgebra.map_mul_matrix`) and for the
action {name}`TauCeti.continuationMap` of matrices on row vectors with entries in a right module
({forward}`TauCeti.IsUngradedDGRightModule.map_continuationMap`). Matrices are how type $`D`
structures and their morphisms are written in a basis.

The tensor product $`A \otimes_{R} B` of two algebras with ungraded differentials $`d` and $`d'`
carries the differential $`d \otimes 1 + 1 \otimes d'`
({forward}`TauCeti.ungradedTensorDifferential`). It always satisfies the Leibniz rule, and over a
ring of characteristic two, where the Koszul sign of the graded tensor product disappears, it also
squares to zero ({forward}`TauCeti.IsUngradedDGAlgebra.tensorProduct`). This is the algebra over
which bordered Heegaard Floer homology writes its type $`\mathit{DD}` bimodules.

The balanced tensor product $`M \otimes_A N` of a right module $`(M, \operatorname{dM})` and a left
module $`(N, \operatorname{dN})` satisfying the ungraded Leibniz rules carries the differential
$`d(m \otimes n) = \operatorname{dM}(m) \otimes n + m \otimes \operatorname{dN}(n)`
({forward}`TauCeti.BalancedTensorProduct.ungradedDifferential`). The two Leibniz rules are what make
this formula balanced; its square is
$`\operatorname{dM}^2 \otimes 1 + 1 \otimes \operatorname{dN}^2` plus twice
$`\operatorname{dM} \otimes \operatorname{dN}`, so it squares to zero over a ring of characteristic
two. This is the characteristic-two counterpart of the signed tensor differential of
{module -checked}`TauCeti.Algebra.Homology.DG.Module.TensorProduct.Differential`.

## Main definitions

* {forward}`TauCeti.IsUngradedDGAlgebra`: an ungraded differential on an algebra.
* {forward}`TauCeti.IsUngradedDGRightModule`: an ungraded differential on a right module.
* {forward}`TauCeti.ungradedTensorDifferential`: the differential $`d \otimes 1 + 1 \otimes d'` of a
  tensor product.
* {forward}`TauCeti.BalancedTensorProduct.ungradedDifferential`: the tensor differential
  $`\operatorname{dM} \otimes 1 + 1 \otimes \operatorname{dN}` on a balanced tensor product.

## Main results

* {forward}`TauCeti.IsUngradedDGAlgebra.isUngradedDGRightModule`: an ungraded differential algebra
  is an ungraded differential right module over itself.
* {forward}`TauCeti.IsNonUnitalDGAlgebra.isUngradedDGAlgebra`: in characteristic two, the
  differential of a $`\mathbb{Z}`-graded nonunital DG algebra is an ungraded differential, and
  {forward}`TauCeti.IsDGRightModule.isUngradedDGRightModule`: so is that of a $`\mathbb{Z}`-graded
  DG right module.
* {forward}`TauCeti.IsUngradedDGRightModule.mappingCone`: in characteristic two, the mapping cone of
  an equivariant chain map of differential right modules is a differential right module.
* {forward}`TauCeti.IsUngradedDGAlgebra.map_mul_matrix`:
  $`d(F \cdot G) = d(F) \cdot G + F \cdot d(G)` for matrices.
* {forward}`TauCeti.IsUngradedDGRightModule.map_continuationMap`:
  $`\operatorname{dM}(\varphi \cdot F) = \operatorname{dM}(\varphi) \cdot F + \varphi \cdot d(F)`.
* {forward}`TauCeti.IsUngradedDGAlgebra.tensorProduct`: in characteristic two, the tensor product of
  ungraded differential algebras is an ungraded differential algebra.
* {forward}`Matrix.kroneckerTMul_map_ungradedTensorDifferential`:
  $`d(F \otimes_{kt} G) = d(F) \otimes_{kt} G + F \otimes_{kt} d'(G)`.
* {forward}`TauCeti.BalancedTensorProduct.ungradedDifferential_ungradedDifferential`: over a ring of
  characteristic two the tensor differential squares to zero.
* {forward}`TauCeti.BalancedTensorProduct.ungradedDifferential_comp_map`: tensoring equivariant maps
  which commute with the differentials commutes with the tensor differential.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (differential algebras and modules over $`\mathbb{F}_2`).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type $`\mathit{DD}` structures as type $`D` structures over a tensor product of algebras).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- {lean}`d` is an *ungraded differential* on the {lean}`R`-algebra {lean}`A`: it squares to zero
and satisfies the Leibniz rule $`d(a \cdot b) = d(a) \cdot b + a \cdot d(b)`, with no sign. -/
structure IsUngradedDGAlgebra (d : A →ₗ[R] A) : Prop where
  /-- The Leibniz rule. -/
  map_mul (a b : A) : d (a * b) = d a * b + a * d b
  /-- The differential squares to zero. -/
  map_map (a : A) : d (d a) = 0

/-- {lean}`dM` is an *ungraded differential* on the right {lean}`A`-module {lean}`M` over the
ungraded differential {lean}`d` of {lean}`A`: it squares to zero and satisfies
$`\operatorname{dM}(m \cdot a) = \operatorname{dM}(m) \cdot a + m \cdot d(a)`, the right action
being written {lean}`fun (a : A) (m : M) => MulOpposite.op a • m`. -/
structure IsUngradedDGRightModule [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
    (d : A →ₗ[R] A) (dM : M →ₗ[R] M) : Prop where
  /-- The Leibniz rule for the right action. -/
  map_smul (a : A) (m : M) : dM (op a • m) = op a • dM m + op (d a) • m
  /-- The differential squares to zero. -/
  map_map (m : M) : dM (dM m) = 0

namespace IsUngradedDGAlgebra

/-- The zero map is a differential on any algebra. -/
@[simp]
theorem zero : IsUngradedDGAlgebra (0 : A →ₗ[R] A) := ⟨by simp, by simp⟩

variable {d : A →ₗ[R] A}

/-- The differential of an ungraded differential algebra kills the unit. -/
@[simp]
theorem map_one (hd : IsUngradedDGAlgebra d) : d 1 = 0 := by
  have h := hd.map_mul 1 1
  simp only [mul_one, one_mul] at h
  simpa using h

/-- The Leibniz rule of an ungraded differential algebra for its left action on itself:
{lean}`d (a • x) = a • d x + d a • x`. -/
theorem map_smul_left (hd : IsUngradedDGAlgebra d) (a x : A) : d (a • x) = a • d x + d a • x := by
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hd.map_mul, add_comm]

/-- An ungraded differential algebra is an ungraded differential right module over itself. -/
theorem isUngradedDGRightModule (hd : IsUngradedDGAlgebra d) : IsUngradedDGRightModule d d where
  map_smul a b := by simp [hd.map_mul]
  map_map := hd.map_map

variable {m n o : Type*}

/-- *The Leibniz rule for matrices.* The entrywise differential of a product of matrices is
$`d(F \cdot G) = d(F) \cdot G + F \cdot d(G)`. -/
theorem map_mul_matrix [Fintype n] (hd : IsUngradedDGAlgebra d) (F : Matrix m n A)
    (G : Matrix n o A) :
    (F * G).map d = F.map d * G + F * G.map d := by
  ext x z
  simp [Matrix.mul_apply, hd.map_mul, Finset.sum_add_distrib]

/-- The entrywise differential of a matrix squares to zero. -/
theorem map_map_matrix (hd : IsUngradedDGAlgebra d) (F : Matrix m n A) :
    (F.map d).map d = 0 := by
  ext x y
  simp [hd.map_map]

end IsUngradedDGAlgebra

namespace IsNonUnitalDGAlgebra

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A}

/-- *Forgetting the grading of a DG algebra in characteristic two.* Over a ring of characteristic
two, the differential of a $`\mathbb{Z}`-graded nonunital DG algebra is an ungraded differential:
the Koszul sign $`(-1)^p` of the graded Leibniz rule
$`d(a \cdot b) = d(a) \cdot b + (-1)^p a \cdot d(b)`, for $`a` of degree $`p`, is $`1`, and both
sides of the ungraded Leibniz rule are additive in $`a`, which is a sum of homogeneous elements. -/
theorem isUngradedDGAlgebra [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) :
    IsUngradedDGAlgebra d where
  map_mul a b := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
      rw [h.leibniz a.property b,
        negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
    | add a a' ha ha' =>
      rw [add_mul, map_add, ha, ha', map_add, add_mul, add_mul]
      abel
  map_map := h.sq_zero

end IsNonUnitalDGAlgebra

namespace IsDGRightModule

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}

/-- *Forgetting the grading of a DG right module in characteristic two.* Over a ring of
characteristic two, the differential of a $`\mathbb{Z}`-graded DG right module is an ungraded
differential over the underlying ungraded differential algebra: the Koszul sign $`(-1)^q` of the
graded Leibniz rule
$`\operatorname{dM}(x \cdot a) = \operatorname{dM}(x) \cdot a + (-1)^q x \cdot d(a)`, for $`x` of
degree $`q`, is $`1`, and both sides of the ungraded Leibniz rule are additive in $`x`, which is a
sum of homogeneous elements. -/
theorem isUngradedDGRightModule [CharP R 2] (hM : IsDGRightModule h ℳ dM) :
    IsUngradedDGRightModule d dM where
  map_smul a m := by
    induction m using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | homogeneous m =>
      rw [hM.leibniz m.property a,
        negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
    | add m m' hm hm' =>
      rw [smul_add, map_add, hm, hm', map_add, smul_add, smul_add]
      abel
  map_map := hM.sq_zero

end IsDGRightModule


namespace IsUngradedDGRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {d : A →ₗ[R] A} {dM : M →ₗ[R] M} {m n : Type*}
  [Fintype m]

/-- *The Leibniz rule for the action of matrices.* Applying the differential to the row vector
$`\varphi \cdot F = \operatorname{continuationMap}(R, M, F, \varphi)` gives
$`\operatorname{dM}(\varphi) \cdot F + \varphi \cdot d(F)`. -/
theorem map_continuationMap (hM : IsUngradedDGRightModule d dM) (φ : m → M) (F : Matrix m n A)
    (y : n) :
    dM (continuationMap R M F φ y) =
      continuationMap R M F (fun x => dM (φ x)) y + continuationMap R M (F.map d) φ y := by
  simp [continuationMap_apply (R := R) (M := M) F,
    continuationMap_apply (R := R) (M := M) (F.map d), hM.map_smul, Finset.sum_add_distrib]

end IsUngradedDGRightModule

namespace IsUngradedDGRightModule

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] {d : A →ₗ[R] A}
  {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'}

/-- The differential of a differential right module squares to zero, as an equation of linear
maps. -/
theorem comp_self_eq_zero (hM : IsUngradedDGRightModule d dM) : dM ∘ₗ dM = 0 :=
  LinearMap.ext hM.map_map

/-- *The mapping cone of a map of differential right modules.* Over a ring of characteristic two, an
equivariant map $`f : M \to M'` commuting with the differentials has a mapping cone
$`(m, m') \mapsto (-\operatorname{dM}(m), f(m) + \operatorname{dM}'(m'))`
({name}`LinearMap.mappingCone`), which is a differential on the right module $`M \times M'`. It is
acyclic exactly when {lean}`f` induces a bijection on homology
({name}`LinearMap.ker_le_range_mappingCone_iff`). -/
theorem mappingCone [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) :
    IsUngradedDGRightModule d (LinearMap.mappingCone dM dM' f) where
  map_smul a m := by
    -- The sign of `-dM` is invisible in characteristic two.
    refine Prod.ext ?_ ?_ <;>
      simp only [LinearMap.mappingCone_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, hM.map_smul, hM'.map_smul, hf, smul_add, neg_eq_self_of_charTwo R,
        add_assoc]
  map_map m :=
    congr($(LinearMap.mappingCone_comp_self f hM.comp_self_eq_zero hM'.comp_self_eq_zero hfd) m)

end IsUngradedDGRightModule

/-! ### Tensor products -/

section TensorProduct

open scoped TensorProduct

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B]

/-- The map $`d \otimes 1 + 1 \otimes d'` on the tensor product $`A \otimes_{R} B` of two modules
with linear endomorphisms {lean}`d` and {lean}`d'`, with no Koszul sign. For algebras with
differentials it satisfies the Leibniz rule ({forward}`TauCeti.ungradedTensorDifferential_mul`), and
in characteristic two it is an ungraded differential
({forward}`TauCeti.IsUngradedDGAlgebra.tensorProduct`). -/
noncomputable def ungradedTensorDifferential (d : A →ₗ[R] A) (d' : B →ₗ[R] B) :
    A ⊗[R] B →ₗ[R] A ⊗[R] B :=
  TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d'

@[simp]
theorem ungradedTensorDifferential_tmul (d : A →ₗ[R] A) (d' : B →ₗ[R] B) (a : A) (b : B) :
    ungradedTensorDifferential d d' (a ⊗ₜ b) = d a ⊗ₜ b + a ⊗ₜ d' b := by
  simp [ungradedTensorDifferential]

/-- $`d \otimes 1 + 1 \otimes d'` vanishes on a pure tensor of cycles of {lean}`d` and {lean}`d'`.
-/
theorem ungradedTensorDifferential_tmul_eq_zero {d : A →ₗ[R] A} {d' : B →ₗ[R] B} {a : A} {b : B}
    (ha : d a = 0) (hb : d' b = 0) : ungradedTensorDifferential d d' (a ⊗ₜ b) = 0 := by
  rw [ungradedTensorDifferential_tmul, ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    add_zero]

end TensorProduct

section TensorProductAlgebra

open scoped TensorProduct

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- *The Leibniz rule on a tensor product.* If {lean}`d` and {lean}`d'` satisfy the ungraded Leibniz
rule, then so does $`d \otimes 1 + 1 \otimes d'`; no hypothesis on the characteristic is needed. -/
theorem ungradedTensorDifferential_mul {d : A →ₗ[R] A} {d' : B →ₗ[R] B}
    (hd : ∀ a a', d (a * a') = d a * a' + a * d a')
    (hd' : ∀ b b', d' (b * b') = d' b * b' + b * d' b') (x y : A ⊗[R] B) :
    ungradedTensorDifferential d d' (x * y) =
      ungradedTensorDifferential d d' x * y + x * ungradedTensorDifferential d d' y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']
    abel
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']
      abel
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ungradedTensorDifferential_tmul, hd, hd',
        add_mul, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel

/-- *The tensor product of ungraded differential algebras.* Over a ring of characteristic two,
$`d \otimes 1 + 1 \otimes d'` is an ungraded differential on $`A \otimes_{R} B`. Its square is
$`2 (d \otimes d')`, which is why the characteristic matters. -/
theorem IsUngradedDGAlgebra.tensorProduct [CharP R 2] {d : A →ₗ[R] A} {d' : B →ₗ[R] B}
    (hd : IsUngradedDGAlgebra d) (hd' : IsUngradedDGAlgebra d') :
    IsUngradedDGAlgebra (ungradedTensorDifferential d d') where
  map_mul := ungradedTensorDifferential_mul hd.map_mul hd'.map_mul
  map_map x := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, hx, hx', add_zero]
    | tmul a b =>
      simp only [ungradedTensorDifferential_tmul, map_add, hd.map_map, hd'.map_map,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
      exact add_self_eq_zero_of_charTwo R _

end TensorProductAlgebra

namespace BalancedTensorProduct

/-! ### The tensor differential -/

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N]
  {d : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
  (hM : ∀ (a : A) (m : M), dM (op a • m) = op a • dM m + op (d a) • m)
  (hN : ∀ (a : A) (n : N), dN (a • n) = d a • n + a • dN n)

/-- The *tensor differential*
$`d(m \otimes n) = \operatorname{dM}(m) \otimes n + m \otimes \operatorname{dN}(n)` on the balanced
tensor product $`M \otimes_A N` of a right module and a left module whose differentials obey the
ungraded Leibniz rules $`\operatorname{dM}(m \cdot a) = \operatorname{dM}(m) \cdot a + m \cdot d(a)`
and $`\operatorname{dN}(a \cdot n) = d(a) \cdot n + a \cdot \operatorname{dN}(n)`. These rules make
the formula balanced; no square law is needed to define it. -/
noncomputable def ungradedDifferential : Module.End R (BalancedTensorProduct R A M N) :=
  lift ((mk R A).comp dM + (mk R A).compl₂ dN) fun a m n => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, mk_apply, hM,
      hN, add_tmul, tmul_add, balance]
    abel

@[simp]
theorem ungradedDifferential_tmul (m : M) (n : N) :
    ungradedDifferential hM hN (tmul R A m n) = tmul R A (dM m) n + tmul R A m (dN n) := by
  simp [ungradedDifferential]

/-- *The tensor differential squares to zero* over a ring of characteristic two, when {lean}`dM` and
{lean}`dN` do: the two mixed terms $`\operatorname{dM}(m) \otimes \operatorname{dN}(n)` cancel. -/
@[simp]
theorem ungradedDifferential_ungradedDifferential [CharP R 2] (hM₂ : ∀ m, dM (dM m) = 0)
    (hN₂ : ∀ n, dN (dN n) = 0) (z : BalancedTensorProduct R A M N) :
    ungradedDifferential hM hN (ungradedDifferential hM hN z) = 0 := by
  induction z using induction_on with
  | ht m n =>
    simp only [ungradedDifferential_tmul, map_add, hM₂, hN₂, zero_tmul, tmul_zero, zero_add,
      add_zero]
    exact add_self_eq_zero_of_charTwo R _
  | ha x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The tensor differential squares to zero, as an equation of linear maps. -/
theorem ungradedDifferential_comp_self [CharP R 2] (hM₂ : ∀ m, dM (dM m) = 0)
    (hN₂ : ∀ n, dN (dN n) = 0) :
    ungradedDifferential hM hN ∘ₗ ungradedDifferential hM hN = 0 :=
  LinearMap.ext (ungradedDifferential_ungradedDifferential hM hN hM₂ hN₂)

variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N']
  [Module R N'] [Module A N'] {dM' : M' →ₗ[R] M'} {dN' : N' →ₗ[R] N'}
  (hM' : ∀ (a : A) (m : M'), dM' (op a • m) = op a • dM' m + op (d a) • m)
  (hN' : ∀ (a : A) (n : N'), dN' (a • n) = d a • n + a • dN' n)

/-- *Naturality*: tensoring equivariant maps {lean}`f`, {lean}`g` which commute with the
differentials commutes with the tensor differentials. -/
theorem ungradedDifferential_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hg : ∀ (a : A) n, g (a • n) = a • g n)
    (hfd : dM' ∘ₗ f = f ∘ₗ dM) (hgd : dN' ∘ₗ g = g ∘ₗ dN) :
    ungradedDifferential hM' hN' ∘ₗ map f g hf hg = map f g hf hg ∘ₗ ungradedDifferential hM hN :=
  hom_ext fun m n => by
    simp only [LinearMap.comp_apply, map_tmul, ungradedDifferential_tmul, map_add,
      ← LinearMap.comp_apply dM' f, ← LinearMap.comp_apply dN' g, hfd, hgd]

end BalancedTensorProduct

end TauCeti

namespace Matrix

open scoped Kronecker TensorProduct

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B]

/-- *The Leibniz rule for Kronecker products.* The entrywise differential
$`d \otimes 1 + 1 \otimes d'` of the Kronecker product {lean}`F ⊗ₖₜ[R] G` of matrices over {lean}`A`
and over {lean}`B` is {lean}`F.map d ⊗ₖₜ[R] G + F ⊗ₖₜ[R] G.map d'`. -/
@[simp]
theorem kroneckerTMul_map_ungradedTensorDifferential {l m n p : Type*} {d : A →ₗ[R] A}
    {d' : B →ₗ[R] B} (F : Matrix l m A) (G : Matrix n p B) :
    (F ⊗ₖₜ[R] G).map (TauCeti.ungradedTensorDifferential d d') =
      F.map d ⊗ₖₜ[R] G + F ⊗ₖₜ[R] G.map d' := by
  ext ⟨i, k⟩ ⟨j, o⟩
  simp

end Matrix
