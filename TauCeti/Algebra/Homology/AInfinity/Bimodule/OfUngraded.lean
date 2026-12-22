/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Taylor
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer gradings of ungraded $`A_\infty` bimodules in characteristic two

Over a ring of characteristic two, a $`\mathbb{Z}`-graded $`A_\infty` bimodule over nonunital DG
algebras $`(A, \mathit{dA})` on the left and $`(B, \mathit{dB})` on the right forgets to an ungraded
$`A_\infty` bimodule, a type AA bimodule, with the same operations
({name}`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`). This file constructs the converse.
An ungraded $`A_\infty` bimodule $`\mathit{Mm}` is *integer graded* by a family
$`\mathcal{M} : \mathbb{Z} \to \operatorname{Submodule}(R, M)` over gradings $`\mathcal{A}` of $`A`
and $`\mathcal{B}` of $`B` ({forward}`TauCeti.UngradedAInfinityBimodule.IsIntGraded`) when its
operation $`m_{i,1,j}` has cohomological degree $`1 - i - j`: for $`a_k` of degrees $`d_k`, $`x` of
degree $`p` and $`b_k` of degrees $`e_k`, $`m_{i,1,j}(a_1, \ldots, a_i, x, b_1, \ldots, b_j)` has
degree $`d_1 + \cdots + d_i + p + e_1 + \cdots + e_j + 1 - i - j`. When $`\mathcal{M}` is the family
of pieces of an internal grading $`G` of $`M`, the same operations are then those of a
$`\mathbb{Z}`-graded $`A_\infty` bimodule of Tau Ceti's general theory
({forward}`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule`).

The bimodule is built from its Taylor map ({name}`TauCeti.AInfinityBimodule.ofTaylor`), the
operation $`m_{i,1,j}` on the summand $`A^{\otimes i} \otimes M \otimes B^{\otimes j}` of the bar
bicomodule ({name}`TauCeti.AInfinityBimodule.taylorOfMultilinear`). In any characteristic, the
integer grading says that this map has degree one in the suspended gradings
({name}`TauCeti.AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem`). In characteristic two every
Koszul twist of the suspension is moreover the identity, so on pure words the coderivation it
generates, followed by the Taylor map, gives exactly the terms of the ungraded relation
({name}`TauCeti.AInfinityBimodule.apply_gradedCoderiv_tmul_of_tprod_of_charTwo`): the square-zero
law is the ungraded relation.

The two constructions are inverse to each other
({forward}`TauCeti.UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule` and
{forward}`TauCeti.AInfinityBimodule.toAInfinityBimodule_toUngradedAInfinityBimodule`), and the
operations of a $`\mathbb{Z}`-graded bimodule are integer graded by its grading
({forward}`TauCeti.AInfinityBimodule.isIntGraded_toUngradedAInfinityBimodule`). So in characteristic
two the $`\mathbb{Z}`-graded $`A_\infty` bimodules over $`(A, \mathit{dA})` and $`(B, \mathit{dB})`
with a fixed grading $`G` are exactly the type AA bimodules over them which are integer graded by
$`G` ({forward}`TauCeti.AInfinityBimodule.ungradedEquiv`). This is the two-sided counterpart of
{name}`TauCeti.AInfinityRightModule.ungradedEquiv`, whose integer-grading condition restricts to
that of right modules on the operations with no left input
({forward}`TauCeti.UngradedAInfinityBimodule.IsIntGraded.toRightModule`). Through it, a type AA
bimodule of bordered Floer theory carrying an integer grading becomes a bimodule of the general
theory, to which its Taylor maps, bar constructions and morphism complexes then apply.

## Main definitions

* {forward}`TauCeti.UngradedAInfinityBimodule.IsIntGraded`: the operation $`m_{i,1,j}` of an
  ungraded $`A_\infty` bimodule has cohomological degree $`1 - i - j` for integer gradings of the
  bimodule and of the two algebras.
* {forward}`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule`: in characteristic two, an
  ungraded $`A_\infty` bimodule integer graded by an internal grading, as a $`\mathbb{Z}`-graded
  $`A_\infty` bimodule.
* {forward}`TauCeti.AInfinityBimodule.ungradedEquiv`: in characteristic two, the
  $`\mathbb{Z}`-graded $`A_\infty` bimodules with a fixed grading are the ungraded bimodules integer
  graded by it.

## Main results

* {forward}`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule_m`: the operations of the graded
  bimodule are those of the ungraded bimodule.
* {forward}`TauCeti.UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule` and
  {forward}`TauCeti.AInfinityBimodule.toAInfinityBimodule_toUngradedAInfinityBimodule`: the two
  constructions are inverse to each other.
* {forward}`TauCeti.AInfinityBimodule.isIntGraded_toUngradedAInfinityBimodule`: the operations of a
  $`\mathbb{Z}`-graded bimodule are integer graded by its grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. *19* (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type
  AA bimodules over $`\mathbb{F}_2`, with and without gradings).
* B. Keller, _Introduction to A-infinity algebras and modules_, Homology Homotopy Appl. *3* (2001),
  1–35, Sections 4–5 ($`\mathbb{Z}`-graded $`A_\infty` modules and bimodules and their sign
  conventions).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

namespace UngradedAInfinityBimodule

/-! ### Integer gradings -/

section IsIntGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- An ungraded $`A_\infty` bimodule, left over {lean}`A` and right over {lean}`B`, is *integer
graded* by {lean}`ℳ : ℤ → Submodule R M` over the gradings {lean}`𝒜` of {lean}`A` and {lean}`ℬ` of
{lean}`B` when its operation $`m_{i,1,j}` has cohomological degree $`1 - i - j`: for left inputs
$`a_k` of degrees $`d_k`, $`x` of degree $`p` and right inputs $`b_k` of degrees $`e_k`,
$`m_{i,1,j}(a_1, \ldots, a_i, x, b_1, \ldots, b_j)` has degree
$`d_1 + \cdots + d_i + p + e_1 + \cdots + e_j + 1 - i - j`. So $`m_{0,1,0}` raises the degree by one
and $`m_{1,1,0}` and $`m_{0,1,1}` are graded actions. This is the two-sided counterpart of
{name}`TauCeti.UngradedAInfinityRightModule.IsIntGraded`. -/
def IsIntGraded (Mm : UngradedAInfinityBimodule dA dB M) (𝒜 : ℤ → Submodule R A)
    (ℬ : ℤ → Submodule R B) (ℳ : ℤ → Submodule R M) : Prop :=
  ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
    (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
      Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j))

variable {Mm : UngradedAInfinityBimodule dA dB M} {𝒜 : ℤ → Submodule R A}
  {ℬ : ℤ → Submodule R B} {ℳ : ℤ → Submodule R M}

/-- The definition of an integer graded $`A_\infty` bimodule, unfolded. -/
theorem isIntGraded_iff : Mm.IsIntGraded 𝒜 ℬ ℳ ↔
    ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
      (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
        Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j)) :=
  Iff.rfl

/-- The operation $`m_{i,1,j}` of an integer graded $`A_\infty` bimodule has degree $`1 - i - j`. -/
theorem IsIntGraded.act_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) {i j : ℕ} {d : Fin i → ℤ}
    {a : Fin i → A} {p : ℤ} {x : M} {e : Fin j → ℤ} {b : Fin j → B} (ha : ∀ k, a k ∈ 𝒜 (d k))
    (hx : x ∈ ℳ p) (hb : ∀ k, b k ∈ ℬ (e k)) :
    Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j)) :=
  hMm i j d a p x e b ha hx hb

/-- An integer grading over gradings {lean}`𝒜` and {lean}`ℬ` of the algebras is an integer grading
over any smaller gradings {lean}`𝒜'` and {lean}`ℬ'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} {ℬ' : ℤ → Submodule R B}
    (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) (hℬ : ∀ k, ℬ' k ≤ ℬ k) :
    Mm.IsIntGraded 𝒜' ℬ' ℳ :=
  fun _ _ _ _ _ _ _ _ ha hx hb ↦
    hMm.act_mem (fun k ↦ h𝒜 _ (ha k)) hx (fun k ↦ hℬ _ (hb k))

/-- The differential $`m_{0,1,0}` of an integer graded $`A_\infty` bimodule raises the degree by
one. -/
theorem IsIntGraded.act_zero_zero_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (a : Fin 0 → A)
    (b : Fin 0 → B) {p : ℤ} {x : M} (hx : x ∈ ℳ p) : Mm.act 0 0 a b x ∈ ℳ (p + 1) := by
  simpa using hMm.act_mem (d := Fin.elim0) (e := Fin.elim0) (fun k ↦ k.elim0) hx
    (fun k ↦ k.elim0)

/-- The operation $`m_{1,1,0}` of an integer graded $`A_\infty` bimodule is a graded left action. -/
theorem IsIntGraded.act_one_zero_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) {a : Fin 1 → A} {q : ℤ}
    (ha : a 0 ∈ 𝒜 q) (b : Fin 0 → B) {p : ℤ} {x : M} (hx : x ∈ ℳ p) :
    Mm.act 1 0 a b x ∈ ℳ (q + p) := by
  simpa using hMm.act_mem (i := 1) (d := fun _ ↦ q) (e := Fin.elim0)
    (fun k ↦ by rwa [Subsingleton.elim k 0]) hx (fun k ↦ k.elim0)

/-- The operation $`m_{0,1,1}` of an integer graded $`A_\infty` bimodule is a graded right action.
-/
theorem IsIntGraded.act_zero_one_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (a : Fin 0 → A)
    {b : Fin 1 → B} {q : ℤ} (hb : b 0 ∈ ℬ q) {p : ℤ} {x : M} (hx : x ∈ ℳ p) :
    Mm.act 0 1 a b x ∈ ℳ (p + q) := by
  simpa using hMm.act_mem (j := 1) (d := Fin.elim0) (e := fun _ ↦ q) (fun k ↦ k.elim0) hx
    (fun k ↦ by rwa [Subsingleton.elim k 0])

/-- The underlying right module of an integer graded $`A_\infty` bimodule, its operations with no
left input, is integer graded. -/
theorem IsIntGraded.toRightModule (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) :
    Mm.toRightModule.IsIntGraded ℬ ℳ := by
  refine UngradedAInfinityRightModule.isIntGraded_iff.2 fun n e b p x hb hx ↦ ?_
  have h := hMm.act_mem (d := Fin.elim0) (a := Fin.elim0) (fun k ↦ k.elim0) hx hb
  rw [toRightModule_act]
  simpa [sub_eq_add_neg, add_assoc] using h

end IsIntGraded

/-! ### The $`\mathbb{Z}`-graded bimodule -/

section ToAInfinityBimodule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} (Mm : UngradedAInfinityBimodule dA dB M)

/-- The Taylor map of an integer graded bimodule has degree one in the suspended gradings. -/
private theorem isHomogeneous_ungradedTaylor (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ)
    (hG : Mm.IsIntGraded 𝒜 ℬ G.piece) :
    LinearMap.IsHomogeneous (AInfinityBimodule.taylorOfMultilinear Mm.act)
      (AInfinityBimodule.barGrading h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra G).piece
      (G.shift 1).piece 1 := by
  refine AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem _ _ G
    fun i j a d ha x p hx b e hb ↦ ?_
  simp only [InternalGrading.shift_piece, h𝒜.mem_toAInfinityAlgebra_grading_piece,
    hℬ.mem_toAInfinityAlgebra_grading_piece] at ha hb hx ⊢
  rw [AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]
  have h := hG.act_mem ha hx hb
  -- The suspension raises each of the `i + 1 + j` input degrees by one and the output degree by
  -- one, which the operation of degree `1 - i - j` compensates.
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  convert h using 2
  ring

variable [CharP R 2]

/-- The Taylor map of an ungraded bimodule vanishes after the coderivation it generates: on pure
words this is the ungraded relation. -/
private theorem ungradedTaylor_comp_gradedCoderiv (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ) :
    AInfinityBimodule.taylorOfMultilinear Mm.act ∘ₗ
      AInfinityBimodule.gradedCoderiv h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra G
        (AInfinityBimodule.taylorOfMultilinear Mm.act) = 0 :=
  TensorWords.linearMap_ext_threefold R A fun i j a x b ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply,
      AInfinityBimodule.apply_gradedCoderiv_tmul_of_tprod_of_charTwo G
        (AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod Mm.act)
        (AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod Mm.act)]
    exact Mm.stasheff i j a b x

/-- *An integer graded ungraded $`A_\infty` bimodule is a $`\mathbb{Z}`-graded $`A_\infty` bimodule,
in characteristic two.* Over a ring of characteristic two, an ungraded $`A_\infty` bimodule over
nonunital DG algebras {lean}`(A, dA)` and {lean}`(B, dB)` which is integer graded by the pieces of
an internal grading {lean}`G` of {lean}`M` is a $`\mathbb{Z}`-graded $`A_\infty` bimodule over the
$`A_\infty` algebras of {lean}`(A, dA)` and {lean}`(B, dB)`, with grading {lean}`G` and the same
operations ({forward}`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule_m`). -/
noncomputable def toAInfinityBimodule (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ)
    (hG : Mm.IsIntGraded 𝒜 ℬ G.piece) :
    AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M :=
  AInfinityBimodule.ofTaylor G (AInfinityBimodule.taylorOfMultilinear Mm.act)
    (isHomogeneous_ungradedTaylor Mm h𝒜 hℬ G hG) (ungradedTaylor_comp_gradedCoderiv Mm h𝒜 hℬ G)

variable {Mm} (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (G : InternalGrading R M ℤ) (hG : Mm.IsIntGraded 𝒜 ℬ G.piece)

/-- The grading of the $`\mathbb{Z}`-graded bimodule built from an integer graded bimodule is the
given grading. -/
@[simp]
theorem toAInfinityBimodule_grading : (Mm.toAInfinityBimodule h𝒜 hℬ G hG).grading = G :=
  AInfinityBimodule.ofTaylor_grading ..

/-- The operation $`m_{i,1,j}` of the $`\mathbb{Z}`-graded bimodule built from an integer graded
bimodule is the operation $`m_{i,1,j}` of the ungraded bimodule. -/
@[simp]
theorem toAInfinityBimodule_m (i j : ℕ) (x : M) (a : Fin i → A) (b : Fin j → B) :
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).m i j x a b = Mm.act i j a b x := by
  rw [← AInfinityBimodule.ungradedAct_apply,
    ← AInfinityBimodule.taylor_tmul_of_tprod_of_charTwo, toAInfinityBimodule,
    AInfinityBimodule.ofTaylor_taylor, AInfinityBimodule.taylorOfMultilinear_tmul_of_tprod]

/-- *Forgetting the grading of the bimodule built from an integer graded bimodule gives it
back.* -/
@[simp]
theorem toUngradedAInfinityBimodule_toAInfinityBimodule :
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).toUngradedAInfinityBimodule = Mm := by
  ext i j a b x
  rw [AInfinityBimodule.toUngradedAInfinityBimodule_act, toAInfinityBimodule_m]

/-- The operations of the $`\mathbb{Z}`-graded bimodule built from an integer graded bimodule, as
multilinear maps ({name}`TauCeti.AInfinityBimodule.ungradedAct`), are the operations of the ungraded
bimodule. -/
@[simp]
theorem toAInfinityBimodule_ungradedAct :
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).ungradedAct = Mm.act := by
  rw [← AInfinityBimodule.toUngradedAInfinityBimodule_act_eq,
    toUngradedAInfinityBimodule_toAInfinityBimodule]

end ToAInfinityBimodule

end UngradedAInfinityBimodule

namespace AInfinityBimodule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA}
  {hℬ : IsNonUnitalDGAlgebra ℬ dB} [CharP R 2]
  (MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M)

/-- *The operations of a $`\mathbb{Z}`-graded bimodule are integer graded.* In characteristic two,
the ungraded $`A_\infty` bimodule of a $`\mathbb{Z}`-graded $`A_\infty` bimodule over nonunital DG
algebras is integer graded by the grading of the bimodule: $`m_{i,1,j}` has cohomological degree
$`1 - i - j`.
-/
theorem isIntGraded_toUngradedAInfinityBimodule :
    MM.toUngradedAInfinityBimodule.IsIntGraded 𝒜 ℬ MM.grading.piece := by
  refine UngradedAInfinityBimodule.isIntGraded_iff.2 fun i j d a p x e b ha hx hb ↦ ?_
  rw [toUngradedAInfinityBimodule_act]
  exact MM.m_mem_piece i j hx a d (fun k ↦ h𝒜.mem_toAInfinityAlgebra_grading_piece.2 (ha k)) b e
    fun k ↦ hℬ.mem_toAInfinityAlgebra_grading_piece.2 (hb k)

/-- *A $`\mathbb{Z}`-graded bimodule is rebuilt from its ungraded bimodule and its grading*, in
characteristic two. -/
@[simp]
theorem toAInfinityBimodule_toUngradedAInfinityBimodule :
    MM.toUngradedAInfinityBimodule.toAInfinityBimodule h𝒜 hℬ MM.grading
        MM.isIntGraded_toUngradedAInfinityBimodule = MM :=
  ext_m (UngradedAInfinityBimodule.toAInfinityBimodule_grading ..) fun i j ↦ by
    ext x a b
    rw [UngradedAInfinityBimodule.toAInfinityBimodule_m, toUngradedAInfinityBimodule_act]

variable (h𝒜 hℬ) in
/-- *$`\mathbb{Z}`-graded $`A_\infty` bimodules in characteristic two are the integer graded
ungraded bimodules.* Over a ring of characteristic two, forgetting the grading identifies the
$`A_\infty` bimodules over the $`A_\infty` algebras of nonunital DG algebras {lean}`(A, dA)` and
{lean}`(B, dB)` with a given internal grading {lean}`G` with the ungraded $`A_\infty` bimodules over
{lean}`(A, dA)` and {lean}`(B, dB)` which are integer graded by {lean}`G`. -/
noncomputable def ungradedEquiv (G : InternalGrading R M ℤ) :
    {MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M // MM.grading = G} ≃
      {Mm : UngradedAInfinityBimodule dA dB M // Mm.IsIntGraded 𝒜 ℬ G.piece} where
  toFun MM := ⟨MM.val.toUngradedAInfinityBimodule, by
    obtain ⟨MM, rfl⟩ := MM
    exact MM.isIntGraded_toUngradedAInfinityBimodule⟩
  invFun Mm := ⟨Mm.val.toAInfinityBimodule h𝒜 hℬ G Mm.property,
    UngradedAInfinityBimodule.toAInfinityBimodule_grading ..⟩
  left_inv MM := by
    obtain ⟨MM, rfl⟩ := MM
    exact Subtype.ext MM.toAInfinityBimodule_toUngradedAInfinityBimodule
  right_inv Mm := Subtype.ext
    (UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule h𝒜 hℬ G
      Mm.property)

@[simp]
theorem ungradedEquiv_apply_coe (G : InternalGrading R M ℤ)
    (MM : {MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M //
      MM.grading = G}) :
    (ungradedEquiv h𝒜 hℬ G MM : UngradedAInfinityBimodule dA dB M) =
      MM.val.toUngradedAInfinityBimodule := by
  simp [ungradedEquiv]

@[simp]
theorem ungradedEquiv_symm_apply_coe (G : InternalGrading R M ℤ)
    (Mm : {Mm : UngradedAInfinityBimodule dA dB M // Mm.IsIntGraded 𝒜 ℬ G.piece}) :
    ((ungradedEquiv h𝒜 hℬ G).symm Mm :
        AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M) =
      Mm.val.toAInfinityBimodule h𝒜 hℬ G Mm.property := by
  simp [ungradedEquiv]

end AInfinityBimodule

end TauCeti
