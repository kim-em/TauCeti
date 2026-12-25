/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Matrix.Grading
public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of type $`DA` bimodules and of their box tensor products with type $`D` structures

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by nonabelian groups with
distinguished central elements, and a type $`DA` bimodule $`{}^B P_A` is graded by a set carrying a
left action of the grading group $`G_B` of $`B` and a right action of the grading group $`G_A` of
$`A`. This file grades the type $`DA` bimodules of
{module -checked}`TauCeti.LowDimTopology.Bordered.TypeDA` and shows that the box tensor product
$`P \boxtimes N` with a graded type $`D` structure $`N` over $`A` is a graded type $`D` structure
over $`B`, with structure map of the same degree. It extends the gradings of type $`D` structures
({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.Basic`), whose structure map plays the
role of the operation $`\delta^1_1` of a bimodule.

As there, the algebras are graded by families of submodules
$`Ag : G_A \to \operatorname{Submodule}(R, A)` and $`Bg : G_B \to \operatorname{Submodule}(R, B)`,
and $`l` is the degree of the differentials ($`\lambda^{-1}` in the bordered algebras). The right
action of $`G_A` on the grading set $`U` of $`P` is written as a left action of the opposite group
$`G_A^{mop}`, $`u \cdot g = op g \cdot u`. Unlike the inverse convention
$`s \cdot g = g^{-1} \cdot s` used for type $`A` modules, this lets $`U` carry both actions when
$`G_A = G_B`, as for the identity bimodule.

* *Graded type $`DA` bimodules.* A bimodule with generators $`y : Y` is graded by $`gr : Y \to U`
  ({forward}`TauCeti.TypeDAStructure.IsGraded`) when its operation $`\delta^1_{n+1}` has degree
  $`\lambda^{n-1} = l^{1-n}`: for inputs $`a_i` of degrees $`g_i`, each coefficient of
  $`\delta^1_{n+1}(y, a_1, \ldots, a_n) = \sum_{y'} b \otimes y'` is a sum of elements $`b` of
  degrees $`h` with $`h \cdot gr y' = l^{1-n} \cdot gr y \cdot (g_1 \cdots g_n)`. So $`\delta^1_1`
  has degree $`l`, as the structure map of a type $`D` structure
  ({forward}`TauCeti.TypeDAStructure.IsGraded.coeff_zero_mem`), and $`\delta^1_2` is graded with no
  shift ({forward}`TauCeti.TypeDAStructure.IsGraded.coeff_one_mem`). The identity bimodule $`[I]` is
  graded by the regular $`G`-biset $`G`, every generator in degree $`1`
  ({forward}`TauCeti.TypeDAStructure.isGraded_identity`).
* *Homogeneous families.* More generally, a family of coefficient matrices
  $`\varphi_n(a_1, \ldots, a_n)` from $`Y` to $`Y'`, standing for maps
  $`\varphi^1_{n+1} : Y \otimes A^{\otimes n} \to B \otimes Y'`, is homogeneous of degree $`c`
  ({forward}`TauCeti.IsHomogeneousFamily`) when $`\varphi^1_{n+1}` has degree
  $`c \lambda^n = c l^{-n}`. A bimodule is graded exactly when its operations form such a family of
  degree $`l` ({forward}`TauCeti.TypeDAStructure.isGraded_iff_isHomogeneousFamily`); the
  coefficients of homogeneous morphisms and homotopies of bimodules are the others
  ({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Hom`).
* *Box tensor products.* Let $`N` be a type $`D` structure over $`A` with generators graded by a
  left $`G_A`-set $`T` and structure map of central degree $`l_A`. The generators $`y \otimes x` of
  $`P \boxtimes N` are graded by $`\pi(gr(y), gr(x))` for any map $`\pi : U \to T \to V` into a left
  $`G_B`-set $`V` that is balanced, $`\pi (u \cdot g) t = \pi u (g \cdot t)`, equivariant,
  $`\pi (h \cdot u) t = h \cdot \pi u t`, and identifies the central elements,
  $`\pi u (l_A \cdot t) = l \cdot \pi u t`. When the two actions on $`U` commute and
  $`u \cdot l_A = l \cdot u`, as for the bimodule grading sets of Lipshitz, Ozsváth and Thurston,
  the quotient of $`U \times T` by $`(u \cdot g, t) \sim (u, g \cdot t)`, the balanced product
  $`U \times_{G_A} T` ({name}`TauCeti.BisetProduct`), is such a map, through which the others factor
  ({name}`TauCeti.BisetProduct.lift`). Then the structure map of $`P \boxtimes N` has degree $`l`
  ({forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices`, and
  {forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices_bisetProduct` for the
  balanced product): along a path of $`k` coefficients of $`N`, the degrees multiply to $`l_A^k`,
  and $`\delta^1_{k+1}` has degree $`l^{1-k}`. The same count shows that the box of any homogeneous
  family of degree $`c` with $`N` has degree $`c`
  ({forward}`TauCeti.IsHomogeneousFamily.boxMatrix_mem_homogeneousMatrices`). No boundedness is
  needed: an infinite sum is $`0` by the convention of {name}`TauCeti.boxMatrix`.

## Main definitions

* {forward}`TauCeti.IsHomogeneousFamily`: a family of coefficient matrices with $`\varphi^1_{n+1}`
  of degree $`c \lambda^n`.
* {forward}`TauCeti.TypeDAStructure.IsGraded`: a type $`DA` bimodule graded by a set with a left
  $`G_B` action and a right $`G_A` action, with $`\delta^1_{n+1}` of degree $`\lambda^{n-1}`.

## Main results

* {forward}`TauCeti.TypeDAStructure.IsGraded.coeff_zero_mem` and
  {forward}`TauCeti.TypeDAStructure.IsGraded.coeff_one_mem`: the degrees of $`\delta^1_1` and
  $`\delta^1_2`.
* {forward}`TauCeti.TypeDAStructure.isGraded_identity`: the grading of the identity bimodule.
* {forward}`TauCeti.TypeDAStructure.isGraded_iff_isHomogeneousFamily`: a bimodule is graded exactly
  when its operations form a homogeneous family of degree $`l`.
* {forward}`TauCeti.IsHomogeneousFamily.boxMatrix_mem_homogeneousMatrices`: the box of a homogeneous
  family with a graded type $`D` structure is homogeneous of the same degree.
* {forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices`: the structure map of
  the box tensor product of a graded type $`DA` bimodule with a graded type $`D` structure is
  homogeneous.
* {forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices_bisetProduct`: in
  particular $`P \boxtimes N` is graded by the balanced product of the grading sets.
* {forward}`TauCeti.TypeDAStructure.boxCoeff_identity_mem_homogeneousMatrices`: $`[I] \boxtimes N`
  is graded as $`N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element, of type $`D` structures by $`G`-sets,
  and of box tensor products by balanced products of grading sets).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of type $`DA` bimodules by sets with commuting left and right actions, and of their box
  tensor products).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]

/-! ### Homogeneous families of coefficient matrices -/

/-- A family {lean}`φ` of coefficient matrices from {lean}`Z` to {lean}`Z'`, standing for maps
$`\varphi^1_{n+1} : Z \otimes A^{\otimes n} \to B \otimes Z'`, is *homogeneous of degree {lean}`c`*
for gradings $`gr : Z \to U` and $`gr' : Z' \to U`, with differentials of degree {lean}`l`
($`\lambda^{-1}` in the bordered algebras), when $`\varphi^1_{n+1}` has degree
$`c \lambda^n = c l^{-n}`: for inputs $`a_i` of degrees $`g_i`, the matrix
$`\varphi_n(a_1, \ldots, a_n)` from $`y` to $`y'` is a sum of elements of the degrees $`h` with
$`h \cdot gr' y' = c l^{-n} \cdot gr y \cdot (g_1 \cdots g_n)`, where $`u \cdot g = op g \cdot u`.
The operations of a graded type $`DA` bimodule form such a family of degree {lean}`l`
({forward}`TauCeti.TypeDAStructure.isGraded_iff_isHomogeneousFamily`); the coefficients of
homogeneous morphisms and homotopies are the others. -/
def IsHomogeneousFamily {Z Z' : Type*}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (Matrix Z Z' B))
    (Ag : GA → Submodule R A) (Bg : GB → Submodule R B) (gr : Z → U) (gr' : Z' → U)
    (l c : GB) : Prop :=
  ∀ (n : ℕ) (g : Fin n → GA) (a : Fin n → A), (∀ i, a i ∈ Ag (g i)) →
    φ n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
      (c * l ^ (-(n : ℤ)))

section IsHomogeneousFamily

variable {Z Z' : Type*}
  {φ ψ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (Matrix Z Z' B)}
  {gr : Z → U} {gr' : Z' → U} {l c : GB}

/-- The definition of a homogeneous family, unfolded. -/
theorem isHomogeneousFamily_iff : IsHomogeneousFamily φ Ag Bg gr gr' l c ↔
    ∀ (n : ℕ) (g : Fin n → GA) (a : Fin n → A), (∀ i, a i ∈ Ag (g i)) →
      φ n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
        (c * l ^ (-(n : ℤ))) :=
  Iff.rfl

namespace IsHomogeneousFamily

/-- The matrix $`\varphi_n(a_1, \ldots, a_n)` of a homogeneous family of degree {lean}`c` has degree
$`c l^{-n}`. -/
theorem coeff_mem (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c) {n : ℕ} {g : Fin n → GA}
    {a : Fin n → A} (ha : ∀ i, a i ∈ Ag (g i)) :
    φ n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr'
      (c * l ^ (-(n : ℤ))) :=
  hφ n g a ha

/-- The matrix $`\varphi_0` of a homogeneous family of degree {lean}`c` is homogeneous of degree
{lean}`c`, as a morphism of type $`D` structures. -/
theorem coeff_zero_mem (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c) (a : Fin 0 → A) :
    φ 0 a ∈ homogeneousMatrices Bg gr gr' c := by
  simpa using hφ.coeff_mem (g := Fin.elim0) (a := a) fun i ↦ i.elim0

/-- The sum of two families homogeneous of degree {lean}`c` is homogeneous of degree {lean}`c`. -/
theorem add (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c)
    (hψ : IsHomogeneousFamily ψ Ag Bg gr gr' l c) :
    IsHomogeneousFamily (fun n ↦ φ n + ψ n) Ag Bg gr gr' l c := fun _ _ _ ha ↦
  add_mem (hφ.coeff_mem ha) (hψ.coeff_mem ha)

end IsHomogeneousFamily

/-- The zero family is homogeneous of every degree. -/
theorem isHomogeneousFamily_zero : IsHomogeneousFamily (fun n ↦ (0 : MultilinearMap (RingHom.id R)
    (fun _ : Fin n ↦ A) (Matrix Z Z' B))) Ag Bg gr gr' l c := fun _ _ _ _ ↦ zero_mem _

end IsHomogeneousFamily

namespace TypeDAStructure

/-! ### Graded type $`DA` bimodules -/

/-- A type $`DA` bimodule $`{}^B P_A` is *graded* by $`gr : Y \to U`, over the gradings {lean}`Ag`
of {lean}`A` and {lean}`Bg` of {lean}`B`, with differentials of degree {lean}`l` ($`\lambda^{-1}` in
the bordered algebras), when its operation $`\delta^1_{n+1}` has degree $`\lambda^{n-1} = l^{1-n}`:
for inputs $`a_i` of degrees $`g_i`, the coefficient matrix $`\delta_n(a_1, \ldots, a_n)` from $`y`
to $`y'` is a sum of elements of the degrees $`h` with
$`h \cdot gr y' = l^{1-n} \cdot gr y \cdot (g_1 \cdots g_n)`, where the right action of $`G_A` is
the action of the opposite group, $`u \cdot g = op g \cdot u`.
-/
def IsGraded (P : TypeDAStructure dA dB ιB Y) (Ag : GA → Submodule R A)
    (Bg : GB → Submodule R B) (gr : Y → U) (l : GB) : Prop :=
  ∀ (n : ℕ) (g : Fin n → GA) (a : Fin n → A), (∀ i, a i ∈ Ag (g i)) →
    P.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr
      (l ^ (1 - (n : ℤ)))

variable {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {l : GB}

/-- The definition of a graded type $`DA` bimodule, unfolded. -/
theorem isGraded_iff : P.IsGraded Ag Bg gr l ↔
    ∀ (n : ℕ) (g : Fin n → GA) (a : Fin n → A), (∀ i, a i ∈ Ag (g i)) →
      P.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr
        (l ^ (1 - (n : ℤ))) :=
  Iff.rfl

/-- A type $`DA` bimodule is graded exactly when its operations form a homogeneous family of
degree {lean}`l`: the degree $`l^{1-n}` of $`\delta^1_{n+1}` is $`l l^{-n}`. -/
theorem isGraded_iff_isHomogeneousFamily :
    P.IsGraded Ag Bg gr l ↔ IsHomogeneousFamily P.coeff Ag Bg gr gr l l := by
  have h (n : ℕ) : l ^ (1 - (n : ℤ)) = l * l ^ (-(n : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add, zpow_one]
  simp only [isGraded_iff, isHomogeneousFamily_iff, h]

namespace IsGraded

/-- The operation $`\delta^1_{n+1}` of a graded type $`DA` bimodule has degree $`l^{1-n}`. -/
theorem coeff_mem (hP : P.IsGraded Ag Bg gr l) {n : ℕ} {g : Fin n → GA} {a : Fin n → A}
    (ha : ∀ i, a i ∈ Ag (g i)) :
    P.coeff n a ∈ homogeneousMatrices Bg (fun y ↦ op (List.ofFn g).prod • gr y) gr
      (l ^ (1 - (n : ℤ))) :=
  hP n g a ha

/-- The operation $`\delta^1_1` of a graded type $`DA` bimodule has degree {lean}`l`, as the
structure map of a graded type $`D` structure. -/
theorem coeff_zero_mem (hP : P.IsGraded Ag Bg gr l) (a : Fin 0 → A) :
    P.coeff 0 a ∈ homogeneousMatrices Bg gr gr l := by
  simpa using hP.coeff_mem (g := Fin.elim0) (a := a) fun i ↦ i.elim0

/-- The operation $`\delta^1_2` of a graded type $`DA` bimodule is graded: for an input of degree
{lean}`g`, the coefficients from $`y` to $`y'` are sums of elements of the degrees $`h` with
$`h \cdot gr y' = gr y \cdot g`. -/
theorem coeff_one_mem (hP : P.IsGraded Ag Bg gr l) {a : Fin 1 → A} {g : GA}
    (ha : a 0 ∈ Ag g) : P.coeff 1 a ∈ homogeneousMatrices Bg (fun y ↦ op g • gr y) gr 1 := by
  simpa using hP.coeff_mem (n := 1) (g := fun _ ↦ g) fun i ↦ by rwa [Subsingleton.elim i 0]

end IsGraded

/-! ### The identity bimodule -/

section Identity

variable {G : Type*} [Group G] {Ag : G → Submodule R A} {d : A →ₗ[R] A} {ι : S → A} [Fintype S]
  [CharP R 2]

/-- *The grading of the identity bimodule.* Let {lean}`A` be graded by {lean}`Ag`, with
$`Ag(g) \cdot Ag(h) \subseteq Ag(g h)` and idempotents of degree $`1`. Then the identity bimodule
$`[I]` is graded by the group {lean}`G`, with its left and right regular actions, every generator in
degree $`1`, for any degree {lean}`l` of the differentials: its only operation
$`\delta^1_2(s, a) = \sum_t \iota(s) \, a \, \iota(t) \otimes t` preserves degrees. -/
theorem isGraded_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hι1 : ∀ s, ι s ∈ Ag 1) (l : G) :
    (identity ι hd hι hιι hsum).IsGraded Ag Ag (fun _ ↦ (1 : G)) l := by
  intro n g a ha
  rcases eq_or_ne n 1 with rfl | hn
  · -- `ι s * a * ι t` has the degree `g 0` of `a`.
    refine mem_homogeneousMatrices_iff.mpr fun s t ↦ ?_
    rw [identity_coeff_one_apply]
    refine Submodule.mem_iSup_of_mem ⟨g 0, by simp⟩ ?_
    simpa using hA (hA (hι1 s) (ha 0)) (hι1 t)
  · rw [identity_coeff_eq_zero hd hι hιι hsum hn, zero_apply]
    exact zero_mem _

end Identity

/-! ### The box tensor product with a type $`D` structure -/

section BoxTypeD

variable {K : Type*} {ιA : K → A} {X : Type*} [Fintype X] [DecidableEq X] {T : Type*}
  [MulAction GA T] {V : Type*} [MulAction GB V]

/-- *The box tensor product of a homogeneous family with a graded type $`D` structure.* Let
{lean}`φ` be a family of coefficient matrices from {lean}`Z` to {lean}`Z'`, homogeneous of degree
{lean}`c` for gradings $`gr : Z \to U` and $`gr' : Z' \to U` with differentials of degree {lean}`l`,
and {lean}`N` a type $`D` structure over {lean}`A` whose structure map has central degree $`l_A` for
the grading {lean}`grN : X → T` by a left $`G_A`-set. Let $`\pi : U \to T \to V` into a left
$`G_B`-set be balanced, $`\pi (u \cdot g) t = \pi u (g \cdot t)`, $`G_B`-equivariant, and identify
$`l_A` with {lean}`l`, $`\pi u (l_A \cdot t) = l \cdot \pi u t`; for instance the quotient map to
the balanced product $`U \times_{G_A} T` when the actions on {lean}`U` commute and
$`u \cdot l_A = l \cdot u`. Then the box {name}`TauCeti.boxMatrix` of {lean}`φ` with {lean}`N` is
homogeneous of degree {lean}`c` for the gradings {lean}`fun (y, x) ↦ π (gr y) (grN x)` and
{lean}`fun (y', x) ↦ π (gr' y') (grN x)`. No boundedness is needed: an infinite sum is $`0` by the
convention of {name}`TauCeti.boxMatrix`. -/
theorem _root_.TauCeti.IsHomogeneousFamily.boxMatrix_mem_homogeneousMatrices {Z Z' : Type*}
    {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (Matrix Z Z' B)}
    {gr : Z → U} {gr' : Z' → U} {c : GB} (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c)
    {N : TypeDStructure dA ιA X} {lA : Subgroup.center GA} {grN : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA) {π : U → T → V}
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    boxMatrix φ N ∈ homogeneousMatrices Bg (fun p ↦ π (gr p.1) (grN p.2))
      (fun p ↦ π (gr' p.1) (grN p.2)) c := by
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  rw [boxMatrix_apply]
  refine finsum_induction (· ∈ _) (zero_mem _) (fun _ _ ↦ add_mem) fun k ↦ ?_
  rw [N.lift_iteratedCoeff, Matrix.sum_apply]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  obtain ⟨-, hr0, hrk⟩ := Finset.mem_filter.mp hr
  -- The coefficients along the path `r` are sums of homogeneous elements; by multilinearity it
  -- suffices to treat homogeneous coefficients.
  rw [← Matrix.entryLinearMap_apply R B p.1 q.1 (φ k _), ← LinearMap.compMultilinearMap_apply]
  refine MultilinearMap.map_mem_of_mem_homogeneousMatrices
    ((Matrix.entryLinearMap R B p.1 q.1).compMultilinearMap (φ k)) (F := fun _ ↦ N.coeff)
    (fun _ ↦ hN) r fun g a hg ha ↦ ?_
  refine Submodule.iSup_induction _ (motive := (· ∈ _))
    (mem_homogeneousMatrices_iff.mp (hφ.coeff_mem ha) p.1 q.1) ?_ (zero_mem _) fun _ _ ↦ add_mem
  rintro ⟨h, hh⟩ b hb
  refine Submodule.mem_iSup_of_mem ⟨h, ?_⟩ hb
  -- The degrees along the path multiply to `l_A ^ k`, which `π` turns into `l ^ k`, and
  -- `φₖ` contributes `c l ^ (-k)`.
  have hpath : (List.ofFn g).prod • grN (r (Fin.last k)) =
      (lA : GA) ^ k • grN (r 0) :=
    prod_ofFn_smul_eq_pow_smul (fun i ↦ Subgroup.mem_center_iff.mp lA.property (g i))
      (a := fun j ↦ grN (r j)) hg
  rw [← hπB, hh, hπB, hπA, ← hrk, hpath, ← zpow_natCast (lA : GA) k, apply_zpow_smul (hπl _),
    zpow_natCast l k, smul_smul, ← hr0]
  congr 1
  group

/-- *The box tensor product $`P \boxtimes N` of graded structures is graded.* Let {lean}`P` be a
type $`DA` bimodule graded by $`gr : Y \to U` with differentials of degree {lean}`l`, and {lean}`N`
a type $`D` structure over {lean}`A` whose structure map has central degree $`l_A` for the grading
{lean}`grN : X → T` by a left $`G_A`-set. Let $`\pi : U \to T \to V` into a left $`G_B`-set be
balanced, $`\pi (u \cdot g) t = \pi u (g \cdot t)`, $`G_B`-equivariant, and identify $`l_A` with
{lean}`l`, $`\pi u (l_A \cdot t) = l \cdot \pi u t`; for instance the quotient map to the balanced
product $`U \times_{G_A} T` when the actions on {lean}`U` commute and $`u \cdot l_A = l \cdot u`.
Then the structure map of $`P \boxtimes N` has degree {lean}`l` for the grading
{lean}`fun (y, x) ↦ π (gr y) (grN x)` of its generators. -/
theorem IsGraded.boxCoeff_mem_homogeneousMatrices (hP : P.IsGraded Ag Bg gr l)
    {N : TypeDStructure dA ιA X} {lA : Subgroup.center GA} {grN : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA) {π : U → T → V}
    (hπA : ∀ (g : GA) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u ((lA : GA) • t) = l • π u t) :
    P.boxCoeff N ∈ homogeneousMatrices Bg (fun p ↦ π (gr p.1) (grN p.2))
      (fun p ↦ π (gr p.1) (grN p.2)) l := by
  rw [boxCoeff_eq_boxMatrix]
  exact (isGraded_iff_isHomogeneousFamily.mp hP).boxMatrix_mem_homogeneousMatrices hN hπA hπB hπl

/-- *The box tensor product $`P \boxtimes N` is graded by the balanced product of the grading sets.*
Let {lean}`P` be a type $`DA` bimodule graded by $`gr : Y \to U` with differentials of degree
{lean}`l`, where the actions of $`G_B` and $`G_A` on {lean}`U` commute and
$`u \cdot l_A = l \cdot u`, and let {lean}`N` be a type $`D` structure over {lean}`A` whose
structure map has central degree $`l_A` for the grading {lean}`grN : X → T`. Then the structure map
of $`P \boxtimes N` has degree {lean}`l` for the grading $`(y, x) \mapsto [\![gr(y), grN(x)]\!]` of
its generators by the balanced product $`U \times_{G_A} T`. -/
theorem IsGraded.boxCoeff_mem_homogeneousMatrices_bisetProduct [SMulCommClass GB GAᵐᵒᵖ U]
    (hP : P.IsGraded Ag Bg gr l) {N : TypeDStructure dA ιA X} {lA : Subgroup.center GA}
    {grN : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hl : ∀ u : U, op (lA : GA) • u = l • u) :
    P.boxCoeff N ∈ homogeneousMatrices Bg (fun p ↦ BisetProduct.mk GA (gr p.1) (grN p.2))
      (fun p ↦ BisetProduct.mk GA (gr p.1) (grN p.2)) l :=
  hP.boxCoeff_mem_homogeneousMatrices hN BisetProduct.mk_op_smul
    (fun h u t ↦ (BisetProduct.smul_mk h u t).symm)
    fun u ↦ BisetProduct.mk_smul_of_op_smul_eq (hl u)

end BoxTypeD

section Identity

variable {G : Type*} [Group G] {Ag : G → Submodule R A} {d : A →ₗ[R] A} {ι : S → A} [Fintype S]
  [CharP R 2] {X : Type*} [Fintype X] [DecidableEq X] {T : Type*} [MulAction G T]

/-- *The grading of $`[I] \boxtimes N`.* If the structure map of {lean}`N` has central degree
{lean}`l` for a grading {lean}`grN` of its generators, then so does the structure map of
$`[I] \boxtimes N` for the grading $`(s, x) \mapsto grN(x)`: the action map $`G \times T \to T` is
balanced and equivariant. -/
theorem boxCoeff_identity_mem_homogeneousMatrices (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hι1 : ∀ s, ι s ∈ Ag 1) {N : TypeDStructure d ι X} {l : Subgroup.center G} {grN : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag grN grN l) :
    (identity ι hd hι hιι hsum).boxCoeff N ∈
      homogeneousMatrices Ag (fun p ↦ grN p.2) (fun p ↦ grN p.2) l := by
  simpa using (isGraded_identity hd hι hιι hsum hA hι1 l).boxCoeff_mem_homogeneousMatrices hN
    (π := fun u t ↦ u • t) (fun g u t ↦ by rw [op_smul_eq_mul, mul_smul])
    (fun h u t ↦ by rw [smul_eq_mul, mul_smul])
    fun u t ↦ by rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp l.property u]

end Identity

end TypeDAStructure

end TauCeti
