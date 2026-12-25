/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels and cokernels under restriction of scalars

For a tower of scalars $`R \to S` and an $`S`-linear map $`f`, the kernel and cokernel of $`f`, with
their $`R`-module structures, are those of the underlying $`R`-linear map
({forward}`LinearMap.kerRestrictScalarsEquiv`, {forward}`LinearMap.cokerRestrictScalarsEquiv`). A
commuting square $`f' \circ e_1 = e_2 \circ f` of $`R`-linear isomorphisms between $`S`-modules
therefore induces $`R`-linear isomorphisms of the $`S`-kernels and $`S`-cokernels
({forward}`LinearMap.kerCongrOfComp`, {forward}`LinearMap.cokerCongrOfComp`). If $`e_1` and $`e_2`
send $`a \cdot x` to $`s \cdot e x`, so do the induced isomorphisms
({forward}`LinearMap.kerCongrOfComp_smul`, {forward}`LinearMap.cokerCongrOfComp_smul`). For the
tower $`\mathbb{R} \to \mathbb{C}` with $`a = I` and $`s = \pm I`, this says the induced
isomorphisms are complex linear or conjugate-linear.

For $`S`-linear maps $`f : M \to N` and $`g : N \to P`, the identifications of kernels and cokernels
commute with the maps of the kernel–cokernel sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker}(f) \to \operatorname{coker}(g \circ f) \to \operatorname{coker}(g) \to 0`
and of the corresponding sequence of the underlying $`R`-linear maps
({forward}`LinearMap.inclusion_comp_kerRestrictScalarsEquiv`,
{forward}`LinearMap.kerCompToKer_comp_kerRestrictScalarsEquiv`,
{forward}`LinearMap.kerToCoker_comp_kerRestrictScalarsEquiv`,
{forward}`LinearMap.cokerToCokerComp_comp_cokerRestrictScalarsEquiv_symm`,
{forward}`LinearMap.factor_comp_cokerRestrictScalarsEquiv_symm`), so the two sequences are
isomorphic.

When $`S` is a finite $`R`-module, the kernel and cokernel of the underlying $`R`-linear map are
finite over $`R` as soon as those of $`f` are finite over $`S`
({forward}`LinearMap.finite_ker_restrictScalars`,
{forward}`LinearMap.finite_quotient_range_restrictScalars`). Conversely, the kernel and cokernel of
$`f` are finite over $`S` as soon as those of the underlying $`R`-linear map are finite over $`R`
({forward}`LinearMap.finite_ker_of_restrictScalars`,
{forward}`LinearMap.finite_quotient_range_of_restrictScalars`).

When every $`R`-linear map $`M \to N` between two $`S`-modules automatically commutes with $`S`,
{forward}`LinearMap.restrictScalarsEquivOfMapSmul` upgrades {name}`LinearMap.restrictScalarsₗ` to an
$`R_1`-linear equivalence from $`S`-linear maps $`M \to N` to $`R`-linear maps $`M \to N`.
-/

public section

noncomputable section

namespace LinearMap

section GraphRestrictScalars

variable (R : Type*) {S M N : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The graph of the underlying {lean}`R`-linear map is the original graph with scalars restricted.
-/
@[simp]
theorem graph_restrictScalars (f : M →ₗ[S] N) :
    (f.restrictScalars R).graph = f.graph.restrictScalars R := by
  ext p
  simp only [Submodule.restrictScalars_mem, mem_graph_iff, restrictScalars_apply]

end GraphRestrictScalars

section Ker

variable (R : Type*) {S M N : Type*} [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[S] N)

/-- The kernel of an {lean}`S`-linear map, with its {lean}`R`-module structure, is the kernel of the
underlying {lean}`R`-linear map. -/
def kerRestrictScalarsEquiv : ker f ≃ₗ[R] ker (f.restrictScalars R) :=
  ((ker f).restrictScalarsEquiv R).symm.restrictScalars R

theorem coe_kerRestrictScalarsEquiv_apply (x : ker f) :
    (f.kerRestrictScalarsEquiv R x : M) = x :=
  (rfl)

theorem coe_kerRestrictScalarsEquiv_symm_apply (x : ker (f.restrictScalars R)) :
    ((f.kerRestrictScalarsEquiv R).symm x : M) = x :=
  (rfl)

variable {R} {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [Module S M']
  [IsScalarTower R S M'] [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {f' : M' →ₗ[S] N'} (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
  (h : f'.restrictScalars R ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f.restrictScalars R)

/-- The {lean}`R`-linear isomorphism of {lean}`S`-kernels induced by a commuting square
$`f' \circ e_1 = e_2 \circ f` of {lean}`R`-linear isomorphisms: the restriction of {lean}`e₁`. -/
def kerCongrOfComp : ker f ≃ₗ[R] ker f' :=
  (f.kerRestrictScalarsEquiv R).trans ((e₁.ofSubmodules _ _
    ((f.restrictScalars R).map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)).trans
      (f'.kerRestrictScalarsEquiv R).symm)

@[simp]
theorem coe_kerCongrOfComp_apply (x : ker f) : (kerCongrOfComp f e₁ e₂ h x : M') = e₁ x :=
  (rfl)

@[simp]
theorem coe_kerCongrOfComp_symm_apply (x : ker f') :
    ((kerCongrOfComp f e₁ e₂ h).symm x : M) = e₁.symm x := by
  obtain ⟨x, rfl⟩ := (kerCongrOfComp f e₁ e₂ h).surjective x
  simp

/-- If {lean}`e₁` sends $`a \cdot x` to {lean}`s • e₁ x`, so does the induced isomorphism of
kernels. -/
theorem kerCongrOfComp_smul {a s : S} (he₁ : ∀ x, e₁ (a • x) = s • e₁ x) (x : ker f) :
    kerCongrOfComp f e₁ e₂ h (a • x) = s • kerCongrOfComp f e₁ e₂ h x :=
  Subtype.ext (by simp [he₁])

end Ker

section Coker

variable (R : Type*) {S M N : Type*} [Ring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[S] N)

/-- The cokernel of an {lean}`S`-linear map, with its {lean}`R`-module structure, is the cokernel of
the underlying {lean}`R`-linear map. -/
def cokerRestrictScalarsEquiv : (N ⧸ range (f.restrictScalars R)) ≃ₗ[R] N ⧸ range f :=
  (Submodule.quotEquivOfEq _ _ (range_restrictScalars f)).trans
    (Submodule.Quotient.restrictScalarsEquiv R (range f))

@[simp]
theorem cokerRestrictScalarsEquiv_mk (y : N) :
    f.cokerRestrictScalarsEquiv R (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
  (rfl)

@[simp]
theorem cokerRestrictScalarsEquiv_symm_mk (y : N) :
    (f.cokerRestrictScalarsEquiv R).symm (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
  (rfl)

variable {R} {M' N' : Type*} [AddCommGroup M'] [Module R M'] [Module S M']
  [IsScalarTower R S M'] [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {f' : M' →ₗ[S] N'} (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
  (h : f'.restrictScalars R ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f.restrictScalars R)

/-- The {lean}`R`-linear isomorphism of {lean}`S`-cokernels induced by a commuting square
$`f' \circ e_1 = e_2 \circ f` of {lean}`R`-linear isomorphisms: the map of quotients induced by
{lean}`e₂`. -/
def cokerCongrOfComp : (N ⧸ range f) ≃ₗ[R] N' ⧸ range f' :=
  (f.cokerRestrictScalarsEquiv R).symm.trans ((Submodule.Quotient.equiv _ _ e₂
    ((f.restrictScalars R).map_range_eq_range_of_comp_eq e₁.surjective h)).trans
      (f'.cokerRestrictScalarsEquiv R))

@[simp]
theorem cokerCongrOfComp_mk (y : N) :
    cokerCongrOfComp f e₁ e₂ h (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e₂ y) :=
  (rfl)

@[simp]
theorem cokerCongrOfComp_symm_mk (y : N') :
    (cokerCongrOfComp f e₁ e₂ h).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (e₂.symm y) := by
  rw [LinearEquiv.symm_apply_eq, cokerCongrOfComp_mk, LinearEquiv.apply_symm_apply]

/-- If {lean}`e₂` sends $`a \cdot y` to $`s \cdot e_2 y`, so does the induced isomorphism of
cokernels. -/
theorem cokerCongrOfComp_smul {a s : S} (he₂ : ∀ y, e₂ (a • y) = s • e₂ y)
    (y : N ⧸ range f) :
    cokerCongrOfComp f e₁ e₂ h (a • y) = s • cokerCongrOfComp f e₁ e₂ h y := by
  induction y using Submodule.Quotient.induction_on with
  | H y => rw [← Submodule.Quotient.mk_smul, cokerCongrOfComp_mk, cokerCongrOfComp_mk, he₂,
      Submodule.Quotient.mk_smul]

end Coker

section KerCokerComp

/-! ## The kernel–cokernel sequences of a composite and of its restriction of scalars

The maps of the sequence
$`0 \to \ker f \to \ker(g \circ f) \to \ker g \to \operatorname{coker} f \to \operatorname{coker}(g \circ f) \to \operatorname{coker} g \to 0`
of the restricted maps commute with the identifications of the $`R`-kernels and cokernels with the
$`S`-kernels and cokernels. -/

-- The maps act on representatives, but the kernel and cokernel of the restriction of `g ∘ f`
-- agree with those of the composite of the restrictions only up to definitional unfolding, which
-- defeats rewriting, so each square is checked by an explicit chain of equations.

variable (R : Type*) {S M N P : Type*} [Ring R] [Ring S] [SMul R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  (f : M →ₗ[S] N) (g : N →ₗ[S] P)

/-- The inclusion of kernels commutes with the identifications of {lean}`R`-kernels and
{lean}`S`-kernels. -/
theorem inclusion_comp_kerRestrictScalarsEquiv :
    Submodule.inclusion (ker_le_ker_comp (f.restrictScalars R) (g.restrictScalars R)) ∘ₗ
    (f.kerRestrictScalarsEquiv R).toLinearMap =
      ((g ∘ₗ f).kerRestrictScalarsEquiv R).toLinearMap ∘ₗ
      (Submodule.inclusion (ker_le_ker_comp f g)).restrictScalars R :=
  LinearMap.ext fun x ↦ Subtype.ext ((coe_kerRestrictScalarsEquiv_apply R f x).trans
    (coe_kerRestrictScalarsEquiv_apply R (g ∘ₗ f)
      (Submodule.inclusion (ker_le_ker_comp f g) x)).symm)

/-- The map $`\ker (g \circ f) \to \ker g` commutes with the identifications of {lean}`R`-kernels
and {lean}`S`-kernels. -/
theorem kerCompToKer_comp_kerRestrictScalarsEquiv :
    (f.restrictScalars R).kerCompToKer (g.restrictScalars R) ∘ₗ
    ((g ∘ₗ f).kerRestrictScalarsEquiv R).toLinearMap =
      (g.kerRestrictScalarsEquiv R).toLinearMap ∘ₗ (f.kerCompToKer g).restrictScalars R :=
  LinearMap.ext fun x ↦ Subtype.ext ((coe_kerCompToKer_apply _ _ _).trans
    ((congrArg f (coe_kerRestrictScalarsEquiv_apply R (g ∘ₗ f) x)).trans
      ((coe_kerCompToKer_apply f g x).symm.trans
        (coe_kerRestrictScalarsEquiv_apply R g (f.kerCompToKer g x)).symm)))

/-- The map $`\ker g \to \operatorname{coker}(f)` commutes with the identifications of
{lean}`R`-kernels and cokernels with {lean}`S`-kernels and cokernels. -/
theorem kerToCoker_comp_kerRestrictScalarsEquiv :
    (f.restrictScalars R).kerToCoker (g.restrictScalars R) ∘ₗ
    (g.kerRestrictScalarsEquiv R).toLinearMap =
      (f.cokerRestrictScalarsEquiv R).symm.toLinearMap ∘ₗ (f.kerToCoker g).restrictScalars R :=
  LinearMap.ext fun x ↦ (kerToCoker_apply _ _ _).trans
    ((congrArg Submodule.Quotient.mk (coe_kerRestrictScalarsEquiv_apply R g x)).trans
      ((cokerRestrictScalarsEquiv_symm_mk R f _).symm.trans
        (congrArg _ (kerToCoker_apply f g x)).symm))

/-- The map $`\operatorname{coker}(f) \to \operatorname{coker}(g \circ f)` commutes with the
identifications of {lean}`R`-cokernels and {lean}`S`-cokernels. -/
theorem cokerToCokerComp_comp_cokerRestrictScalarsEquiv_symm :
    (f.restrictScalars R).cokerToCokerComp (g.restrictScalars R) ∘ₗ
    (f.cokerRestrictScalarsEquiv R).symm.toLinearMap =
      ((g ∘ₗ f).cokerRestrictScalarsEquiv R).symm.toLinearMap ∘ₗ
      (f.cokerToCokerComp g).restrictScalars R :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦
    (congrArg _ (cokerRestrictScalarsEquiv_symm_mk R f y)).trans
      ((cokerToCokerComp_mk (f.restrictScalars R) (g.restrictScalars R) y).trans
        ((cokerRestrictScalarsEquiv_symm_mk R (g ∘ₗ f) (g y)).symm.trans
          (congrArg _ (cokerToCokerComp_mk f g y)).symm))

/-- The quotient map $`\operatorname{coker}(g \circ f) \to \operatorname{coker}(g)` commutes with
the identifications of {lean}`R`-cokernels and {lean}`S`-cokernels. -/
theorem factor_comp_cokerRestrictScalarsEquiv_symm :
    Submodule.factor (range_comp_le_range (f.restrictScalars R) (g.restrictScalars R)) ∘ₗ
    ((g ∘ₗ f).cokerRestrictScalarsEquiv R).symm.toLinearMap =
      (g.cokerRestrictScalarsEquiv R).symm.toLinearMap ∘ₗ
      (Submodule.factor (range_comp_le_range f g)).restrictScalars R :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦
    (congrArg _ (cokerRestrictScalarsEquiv_symm_mk R (g ∘ₗ f) y)).trans
      ((Submodule.factor_mk
        (range_comp_le_range (f.restrictScalars R) (g.restrictScalars R)) y).trans
        ((cokerRestrictScalarsEquiv_symm_mk R g y).symm.trans
          (congrArg _ (Submodule.factor_mk (range_comp_le_range f g) y)).symm))

end KerCokerComp

section Finite

variable {R S M N : Type*}

/-- If {lean}`S` is a finite {lean}`R`-module, the kernel of an {lean}`S`-linear map with finite
{lean}`S`-kernel is finite over {lean}`R`, as the kernel of the underlying {lean}`R`-linear map. -/
instance finite_ker_restrictScalars [Semiring R] [Semiring S] [Module R S] [Module.Finite R S]
    [AddCommMonoid M] [Module R M] [Module S M]
    [IsScalarTower R S M] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[S] N) [Module.Finite S (ker f)] : Module.Finite R (ker (f.restrictScalars R)) :=
  have : Module.Finite R (ker f) := Module.Finite.trans S (ker f)
  Module.Finite.equiv (f.kerRestrictScalarsEquiv R)

/-- If {lean}`S` is a finite {lean}`R`-module, the cokernel of an {lean}`S`-linear map with finite
{lean}`S`-cokernel is finite over {lean}`R`, as the cokernel of the underlying {lean}`R`-linear map.
-/
instance finite_quotient_range_restrictScalars [Ring R] [Ring S] [Module R S]
    [Module.Finite R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (f : M →ₗ[S] N)
    [Module.Finite S (N ⧸ range f)] : Module.Finite R (N ⧸ range (f.restrictScalars R)) :=
  have : Module.Finite R (N ⧸ range f) := Module.Finite.trans S (N ⧸ range f)
  Module.Finite.equiv (f.cokerRestrictScalarsEquiv R).symm

variable (R) in
/-- The kernel of an {lean}`S`-linear map is finite over {lean}`S` if the kernel of the underlying
{lean}`R`-linear map is finite over {lean}`R`. -/
theorem finite_ker_of_restrictScalars [Semiring R] [Semiring S] [SMul R S] [AddCommMonoid M]
    [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[S] N) [Module.Finite R (ker (f.restrictScalars R))] :
    Module.Finite S (ker f) :=
  have : Module.Finite R (ker f) := Module.Finite.equiv (f.kerRestrictScalarsEquiv R).symm
  Module.Finite.of_restrictScalars_finite R S (ker f)

variable (R) in
/-- The cokernel of an {lean}`S`-linear map is finite over {lean}`S` if the cokernel of the
underlying {lean}`R`-linear map is finite over {lean}`R`. -/
theorem finite_quotient_range_of_restrictScalars [Ring R] [Ring S] [SMul R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[S] N) [Module.Finite R (N ⧸ range (f.restrictScalars R))] :
    Module.Finite S (N ⧸ range f) :=
  have : Module.Finite R (N ⧸ range f) := Module.Finite.equiv (f.cokerRestrictScalarsEquiv R)
  Module.Finite.of_restrictScalars_finite R S (N ⧸ range f)

end Finite

section Equiv

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] [Module S M] [Module S N] [LinearMap.CompatibleSMul M N R S]
  (R₁ : Type*) [Semiring R₁] [Module R₁ N] [SMulCommClass S R₁ N] [SMulCommClass R R₁ N]

/-- When every {lean}`R`-linear map $`M \to N` automatically commutes with {lean}`S`-scalar
multiplication, restriction of scalars gives an {lean}`R₁`-linear equivalence
{lean}`(M →ₗ[S] N) ≃ₗ[R₁] (M →ₗ[R] N)`. -/
def restrictScalarsEquivOfMapSmul
    (hsmul : ∀ (f : M →ₗ[R] N) (s : S) (x : M), f (s • x) = s • f x) :
    (M →ₗ[S] N) ≃ₗ[R₁] (M →ₗ[R] N) :=
  { LinearMap.restrictScalarsₗ R S M N R₁ with
    invFun := fun f ↦
      { toFun := f
        map_add' := f.map_add
        map_smul' := hsmul f }
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun _ ↦ by ext; rfl }

/-- The forward map of {name}`restrictScalarsEquivOfMapSmul` is restriction of scalars. -/
@[simp]
theorem restrictScalarsEquivOfMapSmul_apply
    (hsmul : ∀ (f : M →ₗ[R] N) (s : S) (x : M), f (s • x) = s • f x) (f : M →ₗ[S] N) :
    restrictScalarsEquivOfMapSmul R₁ hsmul f = f.restrictScalars R := by
  rfl

/-- The inverse of {name}`restrictScalarsEquivOfMapSmul` preserves underlying values. -/
@[simp]
theorem restrictScalarsEquivOfMapSmul_symm_apply
    (hsmul : ∀ (f : M →ₗ[R] N) (s : S) (x : M), f (s • x) = s • f x) (f : M →ₗ[R] N) (x : M) :
    (restrictScalarsEquivOfMapSmul R₁ hsmul).symm f x = f x := by
  rfl

end Equiv

end LinearMap
