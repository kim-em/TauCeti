/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Transpose
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke functions and the Hecke algebra of a level

Let $`K` be a subgroup of a group $`G` such that every double coset $`K g K` is a finite union of
left cosets $`x K`, that is, every orbit of a point stabilizer on $`G / K` is finite
({name}`TauCeti.FiniteStabilizerOrbits` for $`G` acting on $`G / K`). This holds for a compact open
subgroup of a topological group
({name (scope := "TauCeti.Topology.Algebra.GroupAction.Discrete")}`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`)
and, more generally, for a subgroup commensurated by $`G`
({name (scope := "TauCeti.NumberTheory.HeckeRing.Commensurated")}`TauCeti.FiniteStabilizerOrbits.of_isHeckeTriple`),
for instance for $`\operatorname{GL}_n(O)` in $`\operatorname{GL}_n(F)` over a nonarchimedean local
field $`F` with ring of integers $`O`. This file compares two algebras attached to $`(G, K)` over a
commutative ring $`A`:

* the algebra of Hecke functions $`\mathcal{H}(G, K; A)` ({name}`Subgroup.HeckeFunctionAlgebra` of
  $`K` over $`A`): the $`K`-bi-invariant functions $`f : G \to A` supported on finitely many left
  cosets, multiplied by $`(f * f')(x) = \sum_{gK \in G/K} f(g) \cdot f'(g^{-1} x)`;
* the Hecke algebra of level $`K`, $`H(G, K; A) = \operatorname{Fun}_G(G/K \times G/K, A)`
  ({name}`TauCeti.HeckeAlgebraLevel` of $`G`, $`K` and $`A`), multiplied as matrices.

Under this finiteness, the Hecke functions are exactly the $`K`-bi-invariant functions supported on
finitely many double cosets ({forward}`Subgroup.isHeckeFunction_iff_finite_doubleCoset`), and
$`x \mapsto f x^{-1}` is a Hecke function for every Hecke function $`f`
({forward}`Subgroup.IsHeckeFunction.comp_inv`), which gives an $`A`-linear involution
$`f \mapsto f^{\iota}` of $`\mathcal{H}(G, K; A)`
({forward}`Subgroup.HeckeFunctionAlgebra.compInv`).

The map $`f \mapsto h_f`, $`h_f(x K, y K) = f(x^{-1} y)`, is an isomorphism of $`A`-algebras
$`\mathcal{H}(G, K; A) \simeq_{A\text{-alg}} H(G, K; A)`
({forward}`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv`), with inverse
$`h \mapsto (x \mapsto h(K, x K))`. It sends the indicator of $`K g K` to the basis element
$`[K g K]` of $`H(G, K; A)`, the indicator of the diagonal orbit of $`(K, g K)`
({forward}`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_indicator_doubleCoset`), and the function
$`f^{\iota}` to the transpose of $`h_f`
({forward}`Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv_compInv`).

On the coset permutation representation, right convolution sends $`v` to
$`xK \mapsto \sum_{yK} v(yK) f(y^{-1}x)`. This gives an $`A`-algebra isomorphism
$`\mathcal{H}(G, K; A) \simeq_{A\text{-alg}} (\operatorname{End}_G A[G / K])^{\mathrm{mop}}`
({forward}`Subgroup.HeckeFunctionAlgebra.toRightConvolutionAlgEquiv`). The inverse recovers $`f` by
applying the operator to the basis vector of the identity coset
({forward}`Subgroup.HeckeFunctionAlgebra.toRightConvolutionAlgEquiv_symm_apply`).

On the $`K`-invariants of a representation $`\rho` of $`G`, the Hecke operator
$`T_f v = \sum_{gK \in G/K} f(g) \cdot \rho(g) v` is the right action $`v \cdot h_{f^{\iota}}` of
$`H(G, K; A)` ({name}`TauCeti.HeckeAlgebraLevel.rightAction`), where $`f^{\iota} x = f x^{-1}`
({forward}`Subgroup.HeckeFunctionAlgebra.coe_rightAction_toLevelAlgEquiv_compInv`). So
$`f \mapsto T_f` is the action of $`H(G, K; A)` on invariants, read as a left action through the
transpose {name}`TauCeti.PermutationHecke.transpose`, an involution reversing products
({name}`TauCeti.PermutationHecke.transpose_mul`) that sends $`[K g K]` to $`[K g^{-1} K]`.

## References

* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Chapter 3, §3.1.
* D. Treumann and A. Venkatesh, _Functoriality, Smith theory, and the Brauer homomorphism_,
  Ann. of Math. 183 (2016), §2.10, (2.10.1)–(2.10.3), pp. 187–188 (arXiv:1407.2346v1 §2.10).
-/

public section

noncomputable section

open MulAction TauCeti DoubleCoset

variable {G : Type*} [Group G] {K : Subgroup G}

/-! ### Hecke functions supported on finitely many double cosets -/

/-- A left and right {lean}`K`-invariant function takes the same value at {lean}`g` and at the
chosen representative of the double coset $`K g K`. -/
private theorem apply_doubleCoset_out {X : Type*} {f : G → X}
    (hinv : ∀ g : G, ∀ k ∈ K, f (k * g) = f g ∧ f (g * k) = f g) (g : G) :
    f (DoubleCoset.mk K K g).out = f g :=
  DoubleCoset.apply_out_mk (fun k hk g ↦ (hinv g k hk).1) (fun g k hk ↦ (hinv g k hk).2) g

section Semiring

variable {A : Type*} [CommSemiring A] [FiniteStabilizerOrbits G (G ⧸ K)]

/-- *Hecke functions are supported on finitely many double cosets.* When every double coset $`K g K`
is a finite union of left cosets, a function $`f : G \to A` is a Hecke function exactly when it is
left and right {lean}`K`-invariant and supported on finitely many double cosets. -/
theorem Subgroup.isHeckeFunction_iff_finite_doubleCoset {f : G → A} :
    K.IsHeckeFunction f ↔ (∀ g : G, ∀ k ∈ K, f (k * g) = f g ∧ f (g * k) = f g) ∧
      {d : DoubleCoset.Quotient (K : Set G) K | f d.out ≠ 0}.Finite := by
  refine ⟨fun hf ↦ ⟨(isHeckeFunction_iff.1 hf).2, ?_⟩,
    fun ⟨hinv, hfin⟩ ↦ isHeckeFunction_iff.2 ⟨?_, hinv⟩⟩
  · -- The double coset of `d.out` meets the left coset of `d.out`, which lies in the support.
    refine (hf.finite_support.image fun q : G ⧸ K ↦ DoubleCoset.mk K K q.out).subset
      fun d hd ↦ ⟨(d.out : G ⧸ K), ?_, ?_⟩
    · rwa [Set.mem_ofPred_eq, QuotientGroup.apply_out_mk (f := f) fun g _ hk ↦ hf.mul_right g hk]
    · exact (QuotientGroup.apply_out_mk (f := DoubleCoset.mk K K)
        (fun g k hk ↦ DoubleCoset.mk_mul_mem ⟨k, hk⟩ g) d.out).trans (DoubleCoset.out_eq' d)
  · -- A left coset `q` in the support lies in the orbit of `d.out K` under the stabilizer `K` of
    -- the coset `K`, where `d` is the double coset of `q.out`, which has finitely many points.
    refine (hfin.biUnion fun d _ ↦ FiniteStabilizerOrbits.finite_orbit (G := G)
      ((1 : G) : G ⧸ K) (d.out : G ⧸ K)).subset fun q hq ↦ ?_
    obtain ⟨a, ha, b, hb, hd⟩ := DoubleCoset.mk_out_eq_mul K K q.out
    refine Set.mem_biUnion (x := DoubleCoset.mk K K q.out) ?_ ⟨⟨a⁻¹, ?_⟩, ?_⟩
    · rwa [Set.mem_ofPred_eq, apply_doubleCoset_out hinv]
    · rw [mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.mk_eq_one_iff.2 (K.inv_mem ha)
    · simp [hd, MulAction.Quotient.smul_mk, mul_assoc, QuotientGroup.mk_mul_of_mem _ hb]

/-- *$`x \mapsto f x^{-1}` is a Hecke function* when {lean}`f` is one and every double coset is a
finite union of left cosets: inversion carries the double coset $`K g K` to $`K g^{-1} K`. -/
theorem Subgroup.IsHeckeFunction.comp_inv {f : G → A} (hf : K.IsHeckeFunction f) :
    K.IsHeckeFunction fun x ↦ f x⁻¹ := by
  obtain ⟨hinv, hfin⟩ := isHeckeFunction_iff_finite_doubleCoset.1 hf
  refine isHeckeFunction_iff_finite_doubleCoset.2 ⟨fun g k hk ↦ ?_, ?_⟩
  · rw [mul_inv_rev, mul_inv_rev]
    exact ⟨(hinv _ k⁻¹ (K.inv_mem hk)).2, (hinv _ k⁻¹ (K.inv_mem hk)).1⟩
  · -- The double coset of `d.out⁻¹` lies in the support of `f`, and determines `d`.
    refine (hfin.image fun e ↦ DoubleCoset.mk K K e.out⁻¹).subset fun d hd ↦ ?_
    refine ⟨DoubleCoset.mk K K d.out⁻¹, ?_, ?_⟩
    · rwa [Set.mem_ofPred_eq, apply_doubleCoset_out hinv]
    · -- `y ↦ K y⁻¹ K` is `K`-bi-invariant, so it agrees at `d.out⁻¹` and at the representative.
      refine (apply_doubleCoset_out (f := fun y ↦ DoubleCoset.mk K K y⁻¹)
        (fun g k hk ↦ ⟨DoubleCoset.eq.2 ⟨1, K.one_mem, k, hk, by group⟩,
          DoubleCoset.eq.2 ⟨k, hk, 1, K.one_mem, by group⟩⟩) d.out⁻¹).trans ?_
      rw [inv_inv, DoubleCoset.out_eq']

variable (K A) in
/-- The involution $`f \mapsto f^{\iota}`, $`f^{\iota} x = f x^{-1}`, of the algebra of Hecke
functions, when every double coset is a finite union of left cosets. It is {lean}`A`-linear. -/
def Subgroup.HeckeFunctionAlgebra.compInv : K.HeckeFunctionAlgebra A ≃ₗ[A] K.HeckeFunctionAlgebra A
    where
  toFun f := ⟨_, f.isHeckeFunction.comp_inv⟩
  invFun f := ⟨_, f.isHeckeFunction.comp_inv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := ext fun x ↦ by simp
  right_inv f := ext fun x ↦ by simp

/-- $`f^{\iota} x = f x^{-1}`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_apply (f : K.HeckeFunctionAlgebra A) (x : G) :
    compInv K A f x = f x⁻¹ :=
  (rfl)

/-- $`f \mapsto f^{\iota}` is an involution: $`(f^{\iota})^{\iota} = f`. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_compInv (f : K.HeckeFunctionAlgebra A) :
    compInv K A (compInv K A f) = f :=
  (compInv K A).left_inv f

/-- $`f \mapsto f^{\iota}` is its own inverse. -/
@[simp]
theorem Subgroup.HeckeFunctionAlgebra.compInv_symm : (compInv K A).symm = compInv K A :=
  (rfl)

end Semiring

/-! ### The isomorphism with the Hecke algebra of level $`K` -/

namespace Subgroup.HeckeFunctionAlgebra

variable {A : Type*} [CommRing A]

/-- The kernel $`h_f(x K, y K) = f(x^{-1} y)` of a Hecke function, computed at representatives. -/
private def levelFun (f : K.HeckeFunctionAlgebra A) (p : (G ⧸ K) × (G ⧸ K)) : A :=
  f (p.1.out⁻¹ * p.2.out)

private theorem levelFun_mk (f : K.HeckeFunctionAlgebra A) (x y : G) :
    levelFun f ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) := by
  rw [levelFun, f.isHeckeFunction.apply_out_inv_mul, f.isHeckeFunction.apply_mul_out]

/-- The kernel of a Hecke function is invariant under the diagonal action of {lean}`G`, and its
support lies in the orbits of the pairs $`(K, q)` with $`q` in the support of {lean}`f`. -/
private theorem levelFun_mem (f : K.HeckeFunctionAlgebra A) :
    levelFun f ∈ permutationHeckeModule G (G ⧸ K) A := by
  refine PermutationHecke.mem_iff.2 ⟨fun g ⟨x, y⟩ ↦ ?_, ?_⟩
  · induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    simp [Prod.smul_mk, MulAction.Quotient.smul_mk, levelFun_mk, mul_assoc]
  · refine (f.isHeckeFunction.finite_support.image fun q ↦
      Quotient.mk (orbitRel G ((G ⧸ K) × (G ⧸ K))) (((1 : G) : G ⧸ K), q)).subset ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    refine ⟨((x⁻¹ * y : G) : G ⧸ K), ?_, Quotient.sound ⟨x⁻¹, ?_⟩⟩
    · rw [Function.mem_support, levelFun_mk] at hxy
      rwa [Set.mem_ofPred_eq, apply_out]
    · simp [Prod.smul_mk, MulAction.Quotient.smul_mk]

private theorem levelFun_mul (f f' : K.HeckeFunctionAlgebra A) (x z : G) :
    levelFun (f * f') ((x : G ⧸ K), (z : G ⧸ K)) =
      ∑ᶠ y : G ⧸ K, levelFun f ((x : G ⧸ K), y) * levelFun f' (y, (z : G ⧸ K)) := by
  -- Reindex the convolution at `x⁻¹ z` along the cosets `x⁻¹ • y`.
  rw [levelFun_mk, mul_apply, ← finsum_comp_equiv (MulAction.toPerm x⁻¹ : Equiv.Perm (G ⧸ K))]
  refine finsum_congr fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H w => ?_
  simp [MulAction.Quotient.smul_mk, f'.isHeckeFunction.apply_out_inv_mul, levelFun_mk, mul_assoc]

/-- A kernel {lean}`h` in $`H(G, K; A)` restricted to $`x \mapsto h(K, x K)` is a Hecke function. -/
private theorem isHeckeFunction_apply_one_mk [FiniteStabilizerOrbits G (G ⧸ K)]
    (h : HeckeAlgebraLevel G K A) :
    K.IsHeckeFunction fun x : G ↦ (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) := by
  refine isHeckeFunction_iff.2
    ⟨(PermutationHecke.finite_support_row h ((1 : G) : G ⧸ K)).subset fun q hq ↦ ?_,
      fun g k hk ↦ ⟨?_, by rw [QuotientGroup.mk_mul_of_mem _ hk]⟩⟩
  · rwa [Set.mem_ofPred_eq, QuotientGroup.out_eq'] at hq
  · -- `h (K, k g K) = h (k⁻¹ K, g K)` by `G`-invariance, and `k⁻¹ K = K`.
    rw [← inv_inv k, h.apply_one_mk_inv_mul, QuotientGroup.mk_eq_one_iff.2 (K.inv_mem hk)]

variable [FiniteStabilizerOrbits G (G ⧸ K)]

variable (K A) in
/-- *Hecke functions are the Hecke algebra of level {lean}`K`.* When every double coset $`K g K` is
a finite union of left cosets, $`f \mapsto h_f`, $`h_f(x K, y K) = f(x^{-1} y)`, is an isomorphism
of {lean}`A`-algebras from the algebra of Hecke functions $`\mathcal{H}(G, K; A)` to the Hecke
algebra of level {lean}`K`, $`H(G, K; A) = \operatorname{Fun}_G(G/K \times G/K, A)`, taking Hecke
convolution to the matrix product. Its inverse sends $`h` to $`x \mapsto h(K, x K)`. -/
def toLevelAlgEquiv : K.HeckeFunctionAlgebra A ≃ₐ[A] HeckeAlgebraLevel G K A :=
  AlgEquiv.ofLinearEquiv
    { toFun f := ⟨levelFun f, levelFun_mem f⟩
      invFun h := ⟨_, isHeckeFunction_apply_one_mk h⟩
      map_add' f f' := Subtype.ext (funext fun p ↦ by simp [levelFun])
      map_smul' c f := Subtype.ext (funext fun p ↦ by simp [levelFun])
      left_inv f := ext fun x ↦ by simp [levelFun_mk]
      right_inv h := HeckeAlgebraLevel.ext_mk fun x y ↦
        (levelFun_mk _ x y).trans (h.apply_one_mk_inv_mul x y) }
    fun f f' ↦ HeckeAlgebraLevel.ext_mk (levelFun_mul f f')

/-- The kernel of a Hecke function {lean}`f` at $`(x K, y K)` is {lean}`f` at the quotient of the
chosen representatives. -/
-- Not `@[simp]`: its right-hand side introduces the arbitrary `out`. The `@[simp]` form is
-- `toLevelAlgEquiv_apply_mk`, at explicit representatives.
theorem toLevelAlgEquiv_apply (f : K.HeckeFunctionAlgebra A) (p : (G ⧸ K) × (G ⧸ K)) :
    (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) p = f (p.1.out⁻¹ * p.2.out) :=
  (rfl)

/-- *The kernel of a Hecke function*: $`h_f(x K, y K) = f(x^{-1} y)`. -/
@[simp]
theorem toLevelAlgEquiv_apply_mk (f : K.HeckeFunctionAlgebra A) (x y : G) :
    (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) ((x : G ⧸ K), (y : G ⧸ K)) = f (x⁻¹ * y) :=
  levelFun_mk f x y

/-- The Hecke function of a kernel {lean}`h` is $`x \mapsto h(K, x K)`. -/
@[simp]
theorem toLevelAlgEquiv_symm_apply (h : HeckeAlgebraLevel G K A) (x : G) :
    (toLevelAlgEquiv K A).symm h x =
      (h : (G ⧸ K) × (G ⧸ K) → A) (((1 : G) : G ⧸ K), (x : G ⧸ K)) :=
  (rfl)

open PermutationHecke in
/-- A Hecke function acts by right convolution on the coset permutation representation.
Transposing the level kernel makes this an isomorphism to the opposite endomorphism algebra. -/
noncomputable def toRightConvolutionAlgEquiv :
    K.HeckeFunctionAlgebra A ≃ₐ[A]
      ((Representation.ofMulAction A G (G ⧸ K)).IntertwiningMap
        (Representation.ofMulAction A G (G ⧸ K)))ᵐᵒᵖ :=
  (toLevelAlgEquiv K A).trans <|
    (transposeAlgEquiv G (G ⧸ K) A).trans <|
      AlgEquiv.op (toIntertwiningMapAlgEquiv G (G ⧸ K) A)

open PermutationHecke in
private theorem unop_toRightConvolutionAlgEquiv (f : K.HeckeFunctionAlgebra A) :
    (toRightConvolutionAlgEquiv f).unop =
      toIntertwiningMap G (G ⧸ K) A (transpose G (G ⧸ K) A (toLevelAlgEquiv K A f)) := by
  simp [toRightConvolutionAlgEquiv]

open PermutationHecke in
/-- Right convolution in coset-sum coordinates has kernel $`(xK, yK) \mapsto f(y^{-1} x)`. -/
theorem coeff_unop_toRightConvolutionAlgEquiv_apply (f : K.HeckeFunctionAlgebra A)
    (v : MonoidAlgebra A (G ⧸ K)) (x : G) :
    ((toRightConvolutionAlgEquiv f).unop v).coeff (x : G ⧸ K) =
      K.heckeConv (fun y : G ↦ v.coeff (y : G ⧸ K)) f x := by
  have hkernel (q : G ⧸ K) :
      (toLevelAlgEquiv K A f : (G ⧸ K) × (G ⧸ K) → A) (q, (x : G ⧸ K)) =
        f (q.out⁻¹ * x) := by
    conv_lhs => rw [← QuotientGroup.out_eq' q, toLevelAlgEquiv_apply_mk]
  rw [unop_toRightConvolutionAlgEquiv, coeff_toIntertwiningMap_apply, toEnd_apply, heckeConv_def]
  simp [hkernel, mul_comm]

open PermutationHecke in
/-- On the coset basis vector $`c \cdot yK`, right convolution by {lean}`f` has coefficient
{lean}`c * f (y⁻¹ * x)` at $`xK`. -/
@[simp] theorem coeff_unop_toRightConvolutionAlgEquiv_apply_single
    (f : K.HeckeFunctionAlgebra A) (y x : G) (c : A) :
    ((toRightConvolutionAlgEquiv f).unop (MonoidAlgebra.single (y : G ⧸ K) c)).coeff
        (x : G ⧸ K) = c * f (y⁻¹ * x) := by
  rw [unop_toRightConvolutionAlgEquiv, coeff_toIntertwiningMap_apply,
    MonoidAlgebra.coeff_single, toEnd_single]
  simp

/-- Recover a Hecke function from its operator applied to the identity coset. -/
@[simp] theorem toRightConvolutionAlgEquiv_symm_apply
    (T : ((Representation.ofMulAction A G (G ⧸ K)).IntertwiningMap
      (Representation.ofMulAction A G (G ⧸ K)))ᵐᵒᵖ) (x : G) :
    toRightConvolutionAlgEquiv.symm T x =
      (T.unop (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1)).coeff (x : G ⧸ K) := by
  obtain ⟨f, rfl⟩ := (toRightConvolutionAlgEquiv (K := K) (A := A)).surjective T
  rw [AlgEquiv.symm_apply_apply, coeff_unop_toRightConvolutionAlgEquiv_apply_single]
  simp

/-- *$`[K g K]` corresponds to the indicator of $`K g K`.* The isomorphism sends the indicator of
the double coset $`K g K` to the basis element $`[K g K]` of $`H(G, K; A)`, the indicator of the
diagonal orbit of $`(K, g K)`. -/
@[simp]
theorem toLevelAlgEquiv_indicator_doubleCoset (g : G) :
    toLevelAlgEquiv K A (indicatorDoubleCoset K A g) =
      ⟨_, PermutationHecke.indicator_orbit_mem (((1 : G) : G ⧸ K), (g : G ⧸ K))⟩ := by
  classical
  exact HeckeAlgebraLevel.ext_mk fun x y ↦ by
    simp only [toLevelAlgEquiv_apply_mk, coe_indicatorDoubleCoset, Set.indicator_apply,
      mk_mem_orbit_iff_inv_mul_mem_doubleCoset, Pi.one_apply]

/-- *Inversion is the transpose.* The isomorphism sends $`f^{\iota}`, $`f^{\iota} x = f x^{-1}`, to
the transpose of the kernel of {lean}`f`. -/
@[simp]
theorem toLevelAlgEquiv_compInv (f : K.HeckeFunctionAlgebra A) :
    toLevelAlgEquiv K A (compInv K A f) =
      PermutationHecke.transpose G (G ⧸ K) A (toLevelAlgEquiv K A f) :=
  HeckeAlgebraLevel.ext_mk fun x y ↦ by simp [PermutationHecke.transpose_apply]

section RightAction

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- *Hecke operators are the right action of the Hecke algebra of level {lean}`K`.* On a
{lean}`K`-invariant vector {lean}`v`, the Hecke operator
$`T_f v = \sum_{gK \in G/K} f(g) \cdot \rho(g) v` is $`v \cdot h_{f^{\iota}}`, the right action of
the kernel of $`f^{\iota} x = f x^{-1}`. -/
theorem coe_rightAction_toLevelAlgEquiv_compInv (f : K.HeckeFunctionAlgebra A)
    (v : Representation.invariants (ρ.comp K.subtype)) :
    (HeckeAlgebraLevel.rightAction ρ
        (MulOpposite.op (toLevelAlgEquiv K A (compInv K A f))) v : V) =
      ρ.heckeOp K f v := by
  -- The column of the kernel of `f^ι` at the coset `K` is `q ↦ f q.out`.
  have hcol (q : G ⧸ K) : PermutationHecke.column
      (toLevelAlgEquiv K A (compInv K A f)) ((1 : G) : G ⧸ K) q = f q.out := by
    induction q using QuotientGroup.induction_on with | H x => ?_
    simp [PermutationHecke.column_apply, PermutationHecke.transpose_apply]
  rw [HeckeAlgebraLevel.coe_rightAction_apply, Representation.heckeOp_def,
    finsum_eq_sum_of_support_subset _ (s := (PermutationHecke.column
      (toLevelAlgEquiv K A (compInv K A f)) ((1 : G) : G ⧸ K)).support)
      fun q hq ↦ Finsupp.mem_support_iff.2 ((hcol q).symm ▸ left_ne_zero_of_smul hq)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hcol]

end RightAction

end Subgroup.HeckeFunctionAlgebra
