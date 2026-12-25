/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.LowDimTopology.Bordered.Grading.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.Homotopy
public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of type $`A` modules and of their box tensor products

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group $`G` with a
distinguished central element $`\lambda`, and their modules are graded by $`G`-sets. This file
grades the $`A_\infty` right modules of {module}`TauCeti.LowDimTopology.Bordered.TypeA.Basic`, the
type $`A` modules, and shows that their box tensor products with graded type $`D` structures are
graded by the balanced product of the two grading sets, with differential of degree $`\lambda^{-1}`.
It extends the gradings of {module}`TauCeti.LowDimTopology.Bordered.Grading.Basic`, which treat
differential modules, to modules with higher operations.

As there, the algebra $`A` is graded by a family of submodules
$`Ag : G \to \operatorname{Submodule}(R, A)`, a module $`M` by a family
$`Mg : S \to \operatorname{Submodule}(R, M)` over a $`G`-set $`S` on which the right action is
written through inverses, $`s \cdot g = g^{-1} \cdot s`, and the central element $`l` is the degree
of the differentials, $`\lambda^{-1}` in the bordered algebras.

* *Graded $`A_\infty` modules.* An $`A_\infty` right module is graded
  ({forward}`TauCeti.UngradedAInfinityRightModule.IsGraded`) when its operation $`m_{n+1}` has
  degree $`\lambda^{n-1} = l^{1-n}`: for $`m` of degree $`s` and $`a_i` of degree $`g_i`,
  $`m_{n+1}(m, a_1, \ldots, a_n)` has degree $`s \cdot l^{1-n} g_1 \cdots g_n`. So $`m_1` has degree
  $`l` and $`m_2` is the graded right action. A differential module is graded in this sense exactly
  when its differential has degree $`l` and its action is graded
  ({forward}`TauCeti.IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff`); in
  particular a graded differential algebra is a graded $`A_\infty` module over itself
  ({forward}`TauCeti.IsUngradedDGAlgebra.isGraded_toUngradedAInfinityRightModule`).
* *Box tensor products.* The operations of the matrix module of a graded $`A_\infty` module along
  matrices homogeneous of degree $`l` raise the degree in the balanced product $`S \times_G T` by
  $`l`, whatever their arity: the $`n` coefficients contribute $`l^n` and the operation $`l^{1-n}`
  ({forward}`TauCeti.UngradedAInfinityRightModule.IsGraded.matrixAct_mem_boxGradedPart`). Hence the
  box tensor differential
  $`\partial (m \otimes x) = \sum_k (m_{k+1} \otimes 1) (m \otimes \delta^k (x))` has degree $`l`
  ({forward}`TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart`). No boundedness
  hypothesis is needed, since an infinite sum is $`0` by the convention of
  {name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`. A morphism of type $`D`
  structures homogeneous of central degree $`c` induces a map of box tensor products of degree $`c`
  ({forward}`TauCeti.TypeDStructure.typeABoxMap_mem_boxGradedPart`). For morphisms of degrees $`c`
  and $`c'`, the construction {name}`TauCeti.TypeDStructure.typeABoxCompHomotopy` has degree
  $`l^{-1} c c'` ({forward}`TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_boxGradedPart`), one
  $`l` below the degree of the composite. Over a ring of characteristic two, for homomorphisms and a
  bounded module or bounded type $`D` structures, it is the homotopy comparing the composite of the
  induced maps with the map of the composite morphism, and this degree is the one its homotopy
  equation requires.
* *Morphisms and homotopies of type $`A` modules.* A morphism $`f` of $`A_\infty` modules graded
  over the same $`G`-set is homogeneous of degree $`c`
  ({forward}`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`) when $`f_{n+1}` has degree
  $`c \lambda^n = c l^{-n}`, so that $`f_1` has degree $`c`. Strict morphisms of graded modules, in
  particular identities, are homogeneous of degree $`1`, sums of morphisms of degree $`c` have
  degree $`c`, and composites of morphisms of degrees $`c` and $`c'` have degree $`c c'`
  ({forward}`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.comp`). A homotopy between
  morphisms of degree $`c` is homogeneous
  ({forward}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`) when $`h_{n+1}` has
  degree $`l^{-1} c \lambda^n`, the degree the relation $`\partial h = f + f'` requires. Along a
  type $`D` structure whose structure map has degree $`l`, the induced map
  $`T_f (m \otimes x) = \sum_k (f_{k+1} \otimes 1) (m \otimes \delta^k (x))` of box tensor products
  then has degree $`c` ({forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_boxGradedPart`), and
  the induced homotopy $`T_H` has degree $`l^{-1} c`
  ({forward}`TauCeti.TypeDStructure.typeABoxHomotopy_mem_boxGradedPart`). These are the graded
  refinements of the functoriality and homotopy invariance of the box tensor product in the type
  $`A` module ({module -checked}`TauCeti.LowDimTopology.Bordered.TypeA.Invariance`): a homotopy
  equivalence of graded type $`A` modules by homogeneous morphisms and homotopies of degree $`1`
  induces maps of box tensor products of degree $`1` and homotopies of degree $`l^{-1}`. Since only
  the components of $`f` and $`h` enter $`T_f` and $`T_H`, neither statement needs the operations of
  the modules to be graded.

## Main definitions

* {forward}`TauCeti.UngradedAInfinityRightModule.IsGraded`: an $`A_\infty` right module graded by a
  $`G`-set, with $`m_{n+1}` of degree $`\lambda^{n-1}`.
* {forward}`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`: a morphism of graded $`A_\infty`
  modules homogeneous of degree $`c`, with $`f_{n+1}` of degree $`c \lambda^n`.
* {forward}`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`: a homotopy with
  $`h_{n+1}` of degree $`l^{-1} c \lambda^n`.

## Main results

* {forward}`TauCeti.IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff`: the
  gradings of a differential module as an $`A_\infty` module.
* {forward}`TauCeti.UngradedAInfinityRightModule.IsGraded.matrixAct_mem_boxGradedPart`: the
  operations of the matrix module along homogeneous matrices.
* {forward}`TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart`: the box tensor
  differential of a graded $`A_\infty` module with a graded type $`D` structure is homogeneous of
  degree $`l`.
* {forward}`TauCeti.TypeDStructure.typeABoxMap_mem_boxGradedPart` and
  {forward}`TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_boxGradedPart`: the induced maps and the
  composition homotopies are homogeneous.
* {forward}`TauCeti.UngradedAInfinityRightModuleHom.isHomogeneous_id`,
  {forward}`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.add` and
  {forward}`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.comp`: identities, sums and
  composites of homogeneous morphisms.
* {forward}`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_boxGradedPart` and
  {forward}`TauCeti.TypeDStructure.typeABoxHomotopy_mem_boxGradedPart`: homogeneous morphisms and
  homotopies of type $`A` modules induce homogeneous maps and homotopies of box tensor products.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of $`A_\infty` modules by $`G`-sets, with $`m_{n+1}` of degree $`\lambda^{n-1}`, and of
  the box tensor product by the balanced product of the grading sets).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {M : Type*} [AddCommGroup M] [Module R M] {S : Type*} [MulAction G S]
  {Mg : S → Submodule R M} {d : A →ₗ[R] A}

/-! ### Graded $`A_\infty` modules -/

namespace UngradedAInfinityRightModule

/-- An $`A_\infty` right module is *graded* by {lean}`Mg : S → Submodule R M` over the grading
{lean}`Ag` of the algebra, with central degree {lean}`l` of the differentials ($`\lambda^{-1}` in
the bordered algebras), when its operation $`m_{n+1}` has degree $`\lambda^{n-1} = l^{1-n}`: for
$`m` of degree $`s` and inputs $`a_i` of degrees $`g_i`, $`m_{n+1}(m, a_1, \ldots, a_n)` has degree
$`s \cdot l^{1-n} g_1 \cdots g_n`, where the right action is $`s \cdot g = g^{-1} \cdot s`. -/
def IsGraded (Mm : UngradedAInfinityRightModule d M) (Ag : G → Submodule R A)
    (Mg : S → Submodule R M) (l : G) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s)

variable {Mm : UngradedAInfinityRightModule d M} {l : G}

/-- The definition of a graded $`A_\infty` module, unfolded. -/
theorem isGraded_iff : Mm.IsGraded Ag Mg l ↔
    ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
      m ∈ Mg s → Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s) :=
  Iff.rfl

namespace IsGraded

/-- The operation $`m_{n+1}` of a graded $`A_\infty` module has degree $`l^{1-n}`. -/
theorem act_mem (hMm : Mm.IsGraded Ag Mg l) {n : ℕ} {g : Fin n → G} {a : Fin n → A} {s : S}
    {m : M} (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s) :=
  hMm n g a s m ha hm

/-- The differential $`m_1` of a graded $`A_\infty` module has degree {lean}`l`. -/
theorem act_zero_mem (hMm : Mm.IsGraded Ag Mg l) (a : Fin 0 → A) {s : S} {m : M}
    (hm : m ∈ Mg s) : Mm.act 0 a m ∈ Mg (l⁻¹ • s) := by
  simpa using hMm.act_mem (g := Fin.elim0) (fun i ↦ i.elim0) hm

/-- The operation $`m_2` of a graded $`A_\infty` module is a graded right action. -/
theorem act_one_mem (hMm : Mm.IsGraded Ag Mg l) {a : Fin 1 → A} {g : G} (ha : a 0 ∈ Ag g)
    {s : S} {m : M} (hm : m ∈ Mg s) : Mm.act 1 a m ∈ Mg (g⁻¹ • s) := by
  simpa using hMm.act_mem (n := 1) (g := fun _ ↦ g) (fun i ↦ by rwa [Subsingleton.elim i 0]) hm

end IsGraded

end UngradedAInfinityRightModule

/-! ### Gradings concentrated in one degree -/

variable (R) in
/-- The grading of the module {lean}`R`, free on one generator, concentrated in degree {lean}`s₀`:
its part of degree {lean}`s₀` is all of {lean}`R`, and its other parts are zero. This grades a type
$`A` module with one generator in degree {lean}`s₀`. -/
def concentratedGradedPart (s₀ s : S) : Submodule R R :=
  ⨆ _ : s = s₀, ⊤

@[simp]
theorem concentratedGradedPart_self (s₀ : S) : concentratedGradedPart R s₀ s₀ = ⊤ :=
  iSup_pos rfl

theorem concentratedGradedPart_of_ne {s₀ s : S} (h : s ≠ s₀) :
    concentratedGradedPart R s₀ s = ⊥ :=
  iSup_neg h

@[simp]
theorem mem_concentratedGradedPart_iff {s₀ s : S} {r : R} :
    r ∈ concentratedGradedPart R s₀ s ↔ s = s₀ ∨ r = 0 := by
  by_cases h : s = s₀
  · simp [h]
  · simp [concentratedGradedPart_of_ne h, h]

/-- In a box tensor product with a module graded in the single degree {lean}`s₀`, the generator
{lean}`x` of the type $`D` structure, standing for $`1 \otimes x`, has the degree
{lean}`BalancedProduct.mk G s₀ (gr x)`. -/
theorem single_mem_boxGradedPart_concentratedGradedPart {T : Type*} [MulAction G T]
    {X : Type*} [DecidableEq X] (gr : X → T) (s₀ : S) (x : X) (r : R) :
    Pi.single x r ∈ boxGradedPart (concentratedGradedPart R s₀) gr (BalancedProduct.mk G s₀ (gr x))
      := by
  refine mem_boxGradedPart_iff.2 fun y ↦ ?_
  by_cases h : y = x
  · subst h
    exact Submodule.mem_iSup_of_mem ⟨s₀, rfl⟩ (by simp)
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

namespace IsUngradedDGRightModule

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M} {l : G}

/-- *The gradings of a differential module as an $`A_\infty` module.* A differential right module,
viewed as an $`A_\infty` module, is graded with differentials of degree {lean}`l` exactly when its
right action is graded, $`Mg(s) \cdot Ag(g) \subseteq Mg(g^{-1} \cdot s)`, and its differential has
degree {lean}`l`, $`dM(Mg(s)) \subseteq Mg(l^{-1} \cdot s)`: these are the hypotheses on
differential modules in {name}`TauCeti.TypeDStructure.boxDifferential_mem_boxGradedPart`. -/
theorem isGraded_toUngradedAInfinityRightModule_iff [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) :
    hM.toUngradedAInfinityRightModule.IsGraded Ag Mg l ↔
      (∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s)) ∧
        ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg (l⁻¹ • s) := by
  refine ⟨fun h ↦ ⟨fun {s g m a} hm ha ↦ ?_, fun {s m} hm ↦ ?_⟩, fun ⟨hact, hdM⟩ ↦ ?_⟩
  · simpa using h.act_one_mem (a := fun _ ↦ a) ha hm
  · simpa using h.act_zero_mem Fin.elim0 hm
  · intro n g a s m ha hm
    match n with
    | 0 => simpa using hdM hm
    | 1 => simpa using hact hm (ha 0)
    | n + 2 =>
      rw [toUngradedAInfinityRightModule_act_add_two]
      exact zero_mem _

end IsUngradedDGRightModule

/-- *A graded differential algebra is a graded type {lean}`A` module over itself.* Let {lean}`A` be
graded by {lean}`Ag`, with {lean}`∀ g h : G, Ag g * Ag h ≤ Ag (g * h)`, and let its differential
have central degree {lean}`l`. Then {lean}`A`, as an $`A_\infty` right module over itself, is graded
over the regular {lean}`G`-set by $`Mg(s) = Ag(s^{-1})`, with differentials of degree {lean}`l`. -/
theorem IsUngradedDGAlgebra.isGraded_toUngradedAInfinityRightModule [CharP R 2]
    (hd : IsUngradedDGAlgebra d)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    {l : Subgroup.center G} (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) :
    hd.isUngradedDGRightModule.toUngradedAInfinityRightModule.IsGraded Ag (fun s : G ↦ Ag s⁻¹)
      l := by
  refine (IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff _).2
    ⟨fun {s g m a} hm ha ↦ ?_, fun {s m} hm ↦ ?_⟩
  · rw [op_smul_eq_mul, smul_eq_mul, mul_inv_rev, inv_inv]
    exact hA hm ha
  · rw [smul_eq_mul, mul_inv_rev, inv_inv, Subgroup.mem_center_iff.mp l.property s⁻¹]
    exact hdl hm

/-! ### Homogeneous morphisms and homotopies of graded $`A_\infty` modules -/

namespace UngradedAInfinityRightModuleHom

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mg' : S → Submodule R M'} {Mg'' : S → Submodule R M''} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

/-- A morphism {lean}`f` of $`A_\infty` modules graded over the same {lean}`G`-set, with
differentials of central degree {lean}`l` ($`\lambda^{-1}` in the bordered algebras), is
*homogeneous of degree {lean}`c`* when its component $`f_{n+1}` has degree
$`c \lambda^n = c l^{-n}`: for $`m` of degree $`s` and inputs $`a_i` of degrees $`g_i`,
$`f_{n+1}(m, a_1, \ldots, a_n)` has degree $`s \cdot c l^{-n} g_1 \cdots g_n`, where the right
action is $`s \cdot g = g^{-1} \cdot s`. So $`f_1` has degree {lean}`c`, and a homomorphism of
graded modules is homogeneous of degree $`1`. -/
def IsHomogeneous (f : UngradedAInfinityRightModuleHom Mm Mm') (Ag : G → Submodule R A)
    (Mg : S → Submodule R M) (Mg' : S → Submodule R M') (l c : G) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s)

/-- The definition of a homogeneous morphism, unfolded. -/
theorem isHomogeneous_iff {f : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G} :
    f.IsHomogeneous Ag Mg Mg' l c ↔
      ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
        m ∈ Mg s → f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s) :=
  Iff.rfl

/-- The component $`f_{n+1}` of a morphism homogeneous of degree {lean}`c` has degree $`c l^{-n}`.
-/
theorem IsHomogeneous.map_mem {f : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) {n : ℕ} {g : Fin n → G} {a : Fin n → A} {s : S} {m : M}
    (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s) :=
  hf n g a s m ha hm

/-- The sum of two morphisms homogeneous of degree {lean}`c` is homogeneous of degree {lean}`c`. -/
theorem IsHomogeneous.add {f f' : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) (hf' : f'.IsHomogeneous Ag Mg Mg' l c) :
    (f + f').IsHomogeneous Ag Mg Mg' l c := fun n g a s m ha hm ↦ by
  rw [add_map, add_apply, LinearMap.add_apply]
  exact add_mem (hf.map_mem ha hm) (hf'.map_mem ha hm)

/-- *Strict morphisms of graded modules.* Over a ring of characteristic two, a linear map
preserving the gradings and commuting with the operations is a morphism homogeneous of degree
$`1`. -/
theorem isHomogeneous_ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m))
    (hLg : ∀ {s : S} {m : M}, m ∈ Mg s → L m ∈ Mg' s) (l : G) :
    (ofLinearMap Mm Mm' L hL).IsHomogeneous Ag Mg Mg' l 1 := by
  intro n g a s m ha hm
  match n with
  | 0 => simpa using hLg hm
  | n + 1 =>
    rw [ofLinearMap_map_add_one]
    exact zero_mem _

/-- The identity morphism of a graded module is homogeneous of degree $`1`. -/
theorem isHomogeneous_id [CharP R 2] (l : G) : (id Mm).IsHomogeneous Ag Mg Mg l 1 := by
  rw [id_eq_ofLinearMap]
  exact isHomogeneous_ofLinearMap LinearMap.id (fun _ _ _ ↦ rfl) _root_.id l

/-- The degree bookkeeping of a composite: the central factors $`l^j c'^{-1}` of the second
morphism move past the degree {lean}`P` of the inputs of the first. -/
private theorem inv_mul_pow_mul_inv_eq (P Q c : G) (l c' : Subgroup.center G) (i j : ℕ) :
    (P * Q)⁻¹ * ((l : G) ^ (i + j) * (c * c')⁻¹) =
      Q⁻¹ * ((l : G) ^ j * ((c' : G)⁻¹ * (P⁻¹ * ((l : G) ^ i * c⁻¹)))) := by
  have hz : ((l ^ j * c'⁻¹ : Subgroup.center G) : G) * P⁻¹ =
      P⁻¹ * ((l ^ j * c'⁻¹ : Subgroup.center G) : G) :=
    (Subgroup.mem_center_iff.mp (l ^ j * c'⁻¹).property P⁻¹).symm
  have hzw : (l ^ (i + j) * c'⁻¹ : Subgroup.center G) = l ^ j * c'⁻¹ * l ^ i := by
    rw [pow_add]
    ac_rfl
  have hzw' := congrArg (fun z : Subgroup.center G ↦ (z : G)) hzw
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at hz hzw'
  calc (P * Q)⁻¹ * ((l : G) ^ (i + j) * (c * c')⁻¹)
      = Q⁻¹ * P⁻¹ * ((l : G) ^ (i + j) * (c' : G)⁻¹ * c⁻¹) := by
        simp only [mul_inv_rev, mul_assoc]
    _ = Q⁻¹ * (P⁻¹ * ((l : G) ^ j * (c' : G)⁻¹)) * ((l : G) ^ i * c⁻¹) := by
        rw [hzw']
        simp only [mul_assoc]
    _ = Q⁻¹ * ((l : G) ^ j * ((c' : G)⁻¹ * (P⁻¹ * ((l : G) ^ i * c⁻¹)))) := by
        rw [← hz]
        simp only [mul_assoc]

/-- *Composites of homogeneous morphisms.* Over a ring of characteristic two, for central {lean}`l`
and {lean}`c'`, the composite of morphisms homogeneous of degrees {lean}`c` and {lean}`c'` is
homogeneous of degree $`c c'`: the component $`(f' \circ f)_{n+1}` is a sum of terms
$`f'_{j+1}(f_{i+1}(m, a_1, \ldots, a_i), a_{i+1}, \ldots, a_n)` of degree
$`s \cdot (c l^{-i} g_1 \cdots g_i) (c' l^{-j} g_{i+1} \cdots g_n) = s \cdot c c' l^{-n} g_1 \cdots g_n`.
-/
theorem IsHomogeneous.comp [CharP R 2] {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {f' : UngradedAInfinityRightModuleHom Mm' Mm''} {c : G} {l c' : Subgroup.center G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) (hf' : f'.IsHomogeneous Ag Mg' Mg'' l c') :
    (f'.comp f).IsHomogeneous Ag Mg Mg'' l (c * c') := by
  intro n g a s m ha hm
  rw [comp_map_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have h := hf'.map_mem (g := fun i : Fin (n - k) ↦ g ⟨k + i, by have := i.isLt; omega⟩)
    (fun i ↦ ha _) (hf.map_mem (g := fun i : Fin k ↦ g ⟨i, by have := i.isLt; omega⟩)
      (fun i ↦ ha _) hm)
  convert h using 2
  have hn : (k : ℕ) + (n - k) = n := by have := k.isLt; omega
  have hpow : (l : G) ^ n = (l : G) ^ ((k : ℕ) + (n - k)) := by rw [hn]
  simp only [← mul_smul]
  rw [← List.prod_ofFn_mul_prod_ofFn (k := k) (by omega) g, hpow, inv_mul_pow_mul_inv_eq]

/-- A homotopy {lean}`H` between two morphisms homogeneous of degree {lean}`c` is *homogeneous* when
its component $`h_{n+1}` has degree $`l^{-1} c \lambda^n = l^{-1} c l^{-n}`, one {lean}`l` below the
components of the morphisms: for $`m` of degree $`s` and inputs $`a_i` of degrees $`g_i`,
$`h_{n+1}(m, a_1, \ldots, a_n)` has degree $`s \cdot l^{-1} c l^{-n} g_1 \cdots g_n`. This is the
degree that the homotopy relation $`\partial h = f + f'` requires. -/
def Homotopy.IsHomogeneous {f f' : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f f')
    (Ag : G → Submodule R A) (Mg : S → Submodule R M) (Mg' : S → Submodule R M') (l c : G) :
    Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s)

/-- The definition of a homogeneous homotopy, unfolded. -/
theorem Homotopy.isHomogeneous_iff {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f f'} {l c : G} :
    H.IsHomogeneous Ag Mg Mg' l c ↔
      ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
        m ∈ Mg s → H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s) :=
  Iff.rfl

/-- The component $`h_{n+1}` of a homogeneous homotopy between morphisms of degree {lean}`c` has
degree $`l^{-1} c l^{-n}`. -/
theorem Homotopy.IsHomogeneous.map_mem {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f f'} {l c : G} (hH : H.IsHomogeneous Ag Mg Mg' l c) {n : ℕ} {g : Fin n → G}
    {a : Fin n → A} {s : S} {m : M} (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s) :=
  hH n g a s m ha hm

end UngradedAInfinityRightModuleHom

/-! ### Gradings of box tensor products -/

namespace UngradedAInfinityRightModule

variable {T : Type*} [MulAction G T] {X : Type*}

variable [Fintype X] [DecidableEq X] {Mm : UngradedAInfinityRightModule d M}

/-- Along the paths of matrices $`F_1, \ldots, F_n` homogeneous of degree {lean}`l`, a multilinear
map whose values shift degrees by $`l^n k^{-1}` on the left carries a row vector of degree {lean}`u`
to entries of degree $`k \cdot u`. -/
private theorem sum_ite_mem_boxGradedPart {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mg' : S → Submodule R M'} {n : ℕ}
    {Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] M')}
    {l k : Subgroup.center G}
    (hΦ : ∀ (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
      m ∈ Mg s → Φ a m ∈ Mg' ((List.ofFn g).prod⁻¹ • (l : G) ^ n • (k : G)⁻¹ • s))
    {gr : X → T} {F : Fin n → Matrix X X A} (hF : ∀ i, F i ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) (z : X) :
    (∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        Φ (fun i ↦ F i (x i.castSucc) (x i.succ)) (φ (x 0)) else 0) ∈
      ⨆ s : {s : S // BalancedProduct.mk G s (gr z) = k • u}, Mg' s :=
  sum_ite_mem_iSup_of_homogeneousMatrices hΦ hF (fun g x s hg hs ↦ by
    rw [BalancedProduct.mk_inv_prod_ofFn_pow_mul_inv_smul l k g (fun j ↦ gr (x j)) hg, hs])
    (by rwa [boxGradedPartAlong_mk]) z

/-- *The operations of the matrix module along homogeneous matrices.* Let {lean}`M` be a graded
$`A_\infty` module with differentials of central degree {lean}`l`, and let $`F_1, \ldots, F_n` be
matrices homogeneous of degree {lean}`l`. Then $`m_{n+1}(\varphi, F_1, \ldots, F_n)` maps row
vectors of degree $`u \in S \times_G T` to row vectors of degree $`l \cdot u`: the operation has
degree $`l^{1-n}` and the matrices contribute $`l^n`. -/
theorem IsGraded.matrixAct_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {gr : X → T} {n : ℕ} {F : Fin n → Matrix X X A}
    (hF : ∀ i, F i ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) : Mm.matrixAct X n F φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [mem_boxGradedPart_iff]
  intro z
  rw [matrixAct_apply]
  refine sum_ite_mem_boxGradedPart (k := l) (fun g a s m ha hm ↦ ?_) hF hφ z
  -- The operation has degree `l^{1-n} = l^n l⁻¹`.
  convert hMm.act_mem ha hm using 3
  rw [← mul_smul, zpow_sub_one, zpow_natCast]

/-- *The twisted differential of the matrix module along a homogeneous matrix.* For a graded
$`A_\infty` module with differentials of central degree {lean}`l` and a matrix {lean}`C` homogeneous
of degree {lean}`l`, the twisted differential $`\sum_n m_{n+1}(\cdot, C, \ldots, C)` of the matrix
module maps row vectors of degree {lean}`u` to row vectors of degree $`l \cdot u`. No boundedness is
needed: an infinite sum is $`0` by the convention of
{name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`. -/
theorem IsGraded.twistedDifferential_matrix_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {gr : X → T} {C : Matrix X X A}
    (hC : C ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    (Mm.matrix X).twistedDifferential C φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [twistedDifferential_def]
  refine finsum_induction (fun P : (X → M) →ₗ[R] X → M ↦ P φ ∈ boxGradedPart Mg gr (l • u))
    (zero_mem _) (fun P P' hP hP' ↦ add_mem hP hP') fun n ↦ ?_
  rw [matrix_act]
  exact hMm.matrixAct_mem_boxGradedPart (fun _ ↦ hC) hφ

end UngradedAInfinityRightModule

namespace TypeDStructure

variable {K : Type*} {ι : K → A} {T : Type*} [MulAction G T] {X X' X'' : Type*} [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] {Mm : UngradedAInfinityRightModule d M}

/-- *The box tensor differential of a graded $`A_\infty` module is homogeneous.* Let {lean}`M` be
graded with differentials of central degree {lean}`l`, and let the structure map of {lean}`N` have
degree {lean}`l`. Then the box tensor differential
$`\partial (m \otimes x) = \sum_k (m_{k+1} \otimes 1) (m \otimes \delta^k (x))` maps row vectors of
degree $`u \in S \times_G T` to row vectors of degree $`l \cdot u`. -/
theorem typeABoxDifferential_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {N : TypeDStructure d ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxDifferential Mm φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [typeABoxDifferential_def]
  exact hMm.twistedDifferential_matrix_mem_boxGradedPart hN hφ

/-- *Induced maps of graded box tensor products.* Let {lean}`M` be a graded $`A_\infty` module with
differentials of central degree {lean}`l`, let the structure maps of {lean}`N` and {lean}`N'` have
degree {lean}`l`, and let the morphism {lean}`F` from {lean}`N` to {lean}`N'` be homogeneous of
central degree {lean}`c`. Then the induced map $`T_F` from $`M \boxtimes N` to $`M \boxtimes N'`
maps row vectors of degree {lean}`u` to row vectors of degree $`c \cdot u`; homomorphisms of degree
$`1` induce graded maps. -/
theorem typeABoxMap_mem_boxGradedPart {l : Subgroup.center G} (hMm : Mm.IsGraded Ag Mg l)
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {gr : X → T} {gr' : X' → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    (hN' : N'.coeff ∈ homogeneousMatrices Ag gr' gr' l) {c : Subgroup.center G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) {u : BalancedProduct G S T}
    {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    typeABoxMap N N' Mm F φ ∈ boxGradedPart Mg gr' (c • u) := by
  -- Translating the grading of `X'` by `k = l c⁻¹` makes `fromBlocks δ F 0 δ'` homogeneous of
  -- degree `l`, so the induced map is a component of a homogeneous box tensor differential.
  set k : Subgroup.center G := l * c⁻¹
  have hF' : F ∈ homogeneousMatrices Ag gr (fun y ↦ (k : G) • gr' y) l := by
    simpa [k] using (mem_homogeneousMatrices_smul_right_iff k.property).2 hF
  have hC : Matrix.fromBlocks N.coeff F 0 N'.coeff ∈
      homogeneousMatrices Ag (Sum.elim gr fun y ↦ (k : G) • gr' y)
        (Sum.elim gr fun y ↦ (k : G) • gr' y) l :=
    fromBlocks_mem_homogeneousMatrices_iff.2
      ⟨hN, hF', zero_mem _, (mem_homogeneousMatrices_smul_smul_iff k.property).2 hN'⟩
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxMap_apply]
  have hk : k⁻¹ * l = c := by simp [k]
  rw [← hk, mul_smul]
  exact mem_iSup_mk_smul_iff.mp
    (hMm.twistedDifferential_matrix_mem_boxGradedPart hC
      (sumElim_zero_mem_boxGradedPart hφ) |> mem_boxGradedPart_iff.mp <| Sum.inr z)

/-- *The composition homotopies of graded box tensor products.* Let {lean}`M` be a graded
$`A_\infty` module with differentials of central degree {lean}`l`, let the structure maps of
{lean}`N`, {lean}`N'` and {lean}`N''` have degree {lean}`l`, and let the morphisms {lean}`F` from
{lean}`N` to {lean}`N'` and {lean}`G'` from {lean}`N'` to {lean}`N''` be homogeneous of central
degrees {lean}`c` and {lean}`c'`. Then $`K` = {name}`TauCeti.TypeDStructure.typeABoxCompHomotopy`
maps row vectors of degree {lean}`u` to row vectors of degree $`(l^{-1} \cdot c \cdot c') \cdot u`,
one {lean}`l` below the degree of the composite. Over a ring of characteristic two, when {lean}`F`
and {lean}`G'` are homomorphisms and {lean}`M`, or {lean}`N`, {lean}`N'` and {lean}`N''`, are
bounded, {lean}`K` satisfies $`T_{G'} \circ T_F + T_{F G'} = \partial'' \circ K + K \circ \partial`
({name}`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero` and
{name}`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_lt`), so this is the
degree that equation requires. -/
theorem typeABoxCompHomotopy_mem_boxGradedPart [Fintype X''] [DecidableEq X'']
    {l : Subgroup.center G} (hMm : Mm.IsGraded Ag Mg l) {N : TypeDStructure d ι X}
    {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''} {gr : X → T} {gr' : X' → T}
    {gr'' : X'' → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    (hN' : N'.coeff ∈ homogeneousMatrices Ag gr' gr' l)
    (hN'' : N''.coeff ∈ homogeneousMatrices Ag gr'' gr'' l) {c c' : Subgroup.center G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) {G' : Matrix X' X'' A}
    (hG' : G' ∈ homogeneousMatrices Ag gr' gr'' c') {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    typeABoxCompHomotopy N N' N'' Mm F G' φ ∈ boxGradedPart Mg gr'' ((l⁻¹ * c * c') • u) := by
  -- Translating the gradings of `X'` by `k = l c⁻¹` and of `X''` by `k' = l c'⁻¹ k` makes the
  -- block matrix with diagonal `δ, δ', δ''` and off-diagonal blocks `F`, `G'` homogeneous of
  -- degree `l`.
  set k : Subgroup.center G := l * c⁻¹
  set k' : Subgroup.center G := l * c'⁻¹ * k
  have hF' : F ∈ homogeneousMatrices Ag gr (fun y ↦ (k : G) • gr' y) l := by
    simpa [k] using (mem_homogeneousMatrices_smul_right_iff k.property).2 hF
  have hG'' : G' ∈ homogeneousMatrices Ag (fun y ↦ (k : G) • gr' y)
      (fun z ↦ (k' : G) • gr'' z) l := by
    have h := (mem_homogeneousMatrices_smul_right_iff (l * c'⁻¹ : Subgroup.center G).property
      (gr' := fun z ↦ (k : G) • gr'' z)).2 ((mem_homogeneousMatrices_smul_smul_iff k.property).2
          hG')
    simpa [k', mul_smul] using h
  have hC : Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
      (Matrix.fromBlocks N'.coeff G' 0 N''.coeff) ∈
      homogeneousMatrices Ag
        (Sum.elim gr (Sum.elim (fun y ↦ (k : G) • gr' y) fun z ↦ (k' : G) • gr'' z))
        (Sum.elim gr (Sum.elim (fun y ↦ (k : G) • gr' y) fun z ↦ (k' : G) • gr'' z)) l :=
    fromBlocks_mem_homogeneousMatrices_iff.2 ⟨hN,
      fromCols_mem_homogeneousMatrices_iff.2 ⟨hF', zero_mem _⟩, zero_mem _,
      fromBlocks_mem_homogeneousMatrices_iff.2 ⟨(mem_homogeneousMatrices_smul_smul_iff k.property).2
          hN',
        hG'', zero_mem _, (mem_homogeneousMatrices_smul_smul_iff k'.property).2 hN''⟩⟩
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxCompHomotopy_apply]
  have hk : k'⁻¹ * l = l⁻¹ * c * c' := by
    have hcomm (a b : Subgroup.center G) : a * b = b * a :=
      Subtype.ext (Subgroup.mem_center_iff.mp b.property a)
    rw [← hcomm c l⁻¹]
    simp only [k', k]
    group
  rw [← hk, mul_smul]
  exact mem_iSup_mk_smul_iff.mp
    (hMm.twistedDifferential_matrix_mem_boxGradedPart hC
      (sumElim_zero_mem_boxGradedPart hφ) |> mem_boxGradedPart_iff.mp <| Sum.inr (Sum.inr z))

/-! ### Maps and homotopies induced by homogeneous morphisms of type $`A` modules -/

section ModuleHom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
  {Mm' : UngradedAInfinityRightModule d M'}

/-- *Maps induced by homogeneous morphisms of graded type {lean}`A` modules.* Let the structure map
of {lean}`N` have central degree {lean}`l`, and let the morphism {lean}`f` of graded $`A_\infty`
modules be homogeneous of central degree {lean}`c`. Then the induced map
$`T_f (m \otimes x) = \sum_k (f_{k+1} \otimes 1) (m \otimes \delta^k (x))` from $`M \boxtimes N` to
$`M' \boxtimes N` maps row vectors of degree {lean}`u` to row vectors of degree $`c \cdot u`;
homomorphisms of degree $`1` induce graded maps. Only the components of {lean}`f` enter $`T_f`, so
no grading of the operations of {lean}`M` and {lean}`M'` is needed, and no boundedness, since an
infinite sum is $`0` by the convention of
{name}`TauCeti.UngradedAInfinityRightModule.twistedDifferential`. -/
theorem typeABoxMapOfHom_mem_boxGradedPart {l c : Subgroup.center G}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsHomogeneous Ag Mg Mg' l c)
    {N : TypeDStructure d ι X} {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxMapOfHom f φ ∈ boxGradedPart Mg' gr (c • u) := by
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxMapOfHom_apply, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_def]
  refine finsum_induction (fun P : (X → M × M') →ₗ[R] X → M × M' ↦
      (P (fun x ↦ (φ x, 0)) z).2 ∈ ⨆ s : {s : S // BalancedProduct.mk G s (gr z) = c • u}, Mg' s)
    ?_ (fun P P' hP hP' ↦ ?_) fun n ↦ ?_
  · simp
  · simpa using add_mem hP hP'
  -- Only the component of `f` survives on row vectors with values in `M`.
  rw [UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModuleHom.snd_matrixAct_cone_apply_inl]
  exact UngradedAInfinityRightModule.sum_ite_mem_boxGradedPart
    (fun g a s m ha hm ↦ hf.map_mem ha hm) (fun _ ↦ hN) hφ z

/-- *Homotopies induced by homogeneous homotopies of graded type {lean}`A` modules.* Over a ring of
characteristic two, let the structure map of {lean}`N` have central degree {lean}`l`, and let
{lean}`H` be a homogeneous homotopy between two morphisms of graded $`A_\infty` modules homogeneous
of central degree {lean}`c`. Then the induced homotopy
$`T_H (m \otimes x) = \sum_k (h_{k+1} \otimes 1) (m \otimes \delta^k (x))` maps row vectors of
degree {lean}`u` to row vectors of degree $`(l^{-1} \cdot c) \cdot u`, one {lean}`l` below the
degree of the maps it relates. This is the degree that the homotopy equation
$`T_f + T_{f'} = \partial' \circ T_H + T_H \circ \partial` requires
({name}`TauCeti.TypeDStructure.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded`). -/
theorem typeABoxHomotopy_mem_boxGradedPart [CharP R 2] {l c : Subgroup.center G}
    {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : UngradedAInfinityRightModuleHom.Homotopy f f'} (hH : H.IsHomogeneous Ag Mg Mg' l c)
    {N : TypeDStructure d ι X} {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxHomotopy H φ ∈ boxGradedPart Mg' gr ((l⁻¹ * c) • u) := by
  -- `T_H` is the second component of the map induced by `(id, h)`, into `M × M'` graded through
  -- its second factor.
  have hT := typeABoxMapOfHom_mem_boxGradedPart
    (Mg' := fun s ↦ (Mg' s).comap (LinearMap.snd R M M')) (f := H.toConeHom) (l := l)
    (c := l⁻¹ * c) (fun n g a s m ha hm ↦ ?_) hN hφ
  · rw [mem_boxGradedPart_iff] at hT ⊢
    intro z
    have h := Submodule.mem_map_of_mem (f := LinearMap.snd R M M') (hT z)
    rw [Submodule.map_iSup] at h
    rw [typeABoxHomotopy_apply]
    exact iSup_mono (fun s ↦ Submodule.map_comap_le _ _) h
  · rw [Submodule.mem_comap, UngradedAInfinityRightModuleHom.Homotopy.toConeHom_map_apply,
      LinearMap.snd_apply]
    convert hH.map_mem ha hm using 2
    have hcl : (c : G)⁻¹ * l = l * (c : G)⁻¹ := Subgroup.mem_center_iff.mp l.property _
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, hcl, pow_succ]
    simp only [mul_smul]

end ModuleHom

end TypeDStructure

end TauCeti
