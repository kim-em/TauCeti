/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.Algebra.Group.Action.Pi
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant symplectic modules and symplectic pairs

Let a monoid $`G` act on a commutative ring $`A` by ring endomorphisms ({name}`MulSemiringAction` of
$`G` on $`A`), for instance a group acting by ring automorphisms. A _$`G`-equivariant symplectic
$`A`-module_ is a triple $`(V, L, \omega)` where

* $`V` is a finite projective (that is, finite locally free) $`A`-module,
* $`L` is an $`A`-module free of rank one, the _similitude line_,
* $`\omega : V \times V \to L` is an $`A`-bilinear alternating pairing that is _perfect_:
  $`x \mapsto \omega(x, -)` is an isomorphism $`V \simeq \operatorname{Hom}_A(V, L)`,

and $`G` acts semilinearly on $`V` and $`L`
($`g \cdot (a \cdot x) = (g \cdot a) \cdot (g \cdot x)`), with $`\omega` equivariant:
$`g \cdot \omega(x, y) = \omega(g \cdot x, g \cdot y)`. The pair $`(A, V)`, with $`L` and $`\omega`
understood, is a _symplectic pair_.

The motivating case is that of Betts and Stix: $`G` is a profinite group, $`A` is a
finite-dimensional commutative $`\mathbb{Q}_p`-algebra with a continuous action of $`G` by
$`\mathbb{Q}_p`-algebra automorphisms, and $`V` and $`L` are continuous
$`\mathbb{Q}_p`-representations of $`G`. For a family $`X \to Y' \to Y` of polarised abelian
varieties over a finite étale cover and a point $`y \in Y(F)`, the pair
$`(H^0_{\text{ét}}(X_y, \mathbb{Q}_p), H^1_{\text{ét}}(X_y, \mathbb{Q}_p))` with the polarisation
pairing is a symplectic pair of representations of the absolute Galois group of $`F`; when $`Y' = Y`
it is the pair $`(\mathbb{Q}_p, H^1_{\text{ét}}(X_y, \mathbb{Q}_p))` with the Weil pairing to
$`\mathbb{Q}_p(-1)`. Neither continuity nor finite-dimensionality enters the definition here; they
are properties of the actions and of $`A` that applications impose separately. The algebra $`A` need
be neither reduced nor split. Its $`\mathbb{Q}_p`-points $`\Sigma_A`, the set of
$`\mathbb{Q}_p`-algebra maps from $`A` to $`\mathbb{Q}_p`, form a finite set
({name (scope := "Mathlib.LinearAlgebra.FreeModule.Finite.Matrix")}`Finite.algHom`) with the right
action of $`G` by precomposition
({name (scope := "TauCeti.Algebra.GroupAction.AlgHom")}`AlgHom.mulActionMulOpposite`); they count
$`\mathbb{Q}_p`-points only, so $`\Sigma_A` is empty for $`A = \mathbb{Q}_{p^2}` although $`A` is
étale of dimension two.

A morphism of symplectic pairs $`(A, V) \to (A', V')` over a base ring $`k` is a triple of
$`G`-equivariant maps: a $`k`-algebra map $`f_A : A \to A'`, and $`f_A`-semilinear maps
$`f_V : V \to V'` and $`f_L : L \to L'` with $`f_L (\omega(x, y)) = \omega'(f_V x, f_V y)`. These
compose, and a morphism is determined by its three components
({forward}`TauCeti.EquivariantSymplecticModule.Hom.ext`). A morphism has an inverse exactly when its
three components are bijective.

## Main definitions

* {forward}`TauCeti.EquivariantSymplecticModule` with parameters $`G`, $`A`, $`V`, $`L`: a
  $`G`-equivariant symplectic $`A`-module structure on $`V` with similitude line $`L`.
* {forward}`TauCeti.EquivariantSymplecticModule.formEquiv`: the $`A`-linear isomorphism
  $`V \cong \operatorname{Hom}_A(V, L)` given by a perfect pairing.
* {forward}`TauCeti.EquivariantSymplecticModule.restrict`: the restriction along a monoid
  homomorphism from $`H` to $`G`, for instance to a subgroup of $`G`.
* {forward}`TauCeti.EquivariantSymplecticModule.standardPlane`: the standard symplectic plane $`A^2`
  with $`\omega(x, y) = x_0 y_1 - x_1 y_0` and the coordinatewise action of $`G`.
* {forward}`TauCeti.EquivariantSymplecticModule.Hom`: morphisms of symplectic pairs, with
  {forward}`TauCeti.EquivariantSymplecticModule.Hom.id` and
  {forward}`TauCeti.EquivariantSymplecticModule.Hom.comp`.
* {forward}`TauCeti.EquivariantSymplecticModule.Hom.invOfBijective`: the inverse of a morphism whose
  three components are bijective.

## Main results

* {forward}`TauCeti.EquivariantSymplecticModule.form_swap`: $`\omega(y, x) = -\omega(x, y)`.
* {forward}`TauCeti.EquivariantSymplecticModule.nondegenerate`: a perfect pairing is nondegenerate.
* {forward}`TauCeti.EquivariantSymplecticModule.Hom.ext`: a morphism of symplectic pairs is
  determined by its algebra, module and line components.
* {forward}`TauCeti.EquivariantSymplecticModule.Hom.id_comp`,
  {forward}`TauCeti.EquivariantSymplecticModule.Hom.comp_id`,
  {forward}`TauCeti.EquivariantSymplecticModule.Hom.comp_assoc`: the category laws.
* {forward}`TauCeti.EquivariantSymplecticModule.Hom.exists_comp_eq_id_and_comp_eq_id_iff`: a
  morphism of symplectic pairs is an isomorphism exactly when its algebra, module and line
  components are bijective.

## References

* L. A. Betts and J. Stix, _Galois sections and p-adic period mappings_, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Definitions 4.3 and 4.4 and Example 4.5.
-/

public section

namespace TauCeti

/-- A *{lean}`G`-equivariant symplectic {lean}`A`-module* structure on {lean}`V` with similitude
line {lean}`L`, for a monoid {lean}`G` acting on the commutative ring {lean}`A` by ring
endomorphisms (by automorphisms when {lean}`G` is a group) and semilinearly on {lean}`V` and
{lean}`L`: an alternating {lean}`A`-bilinear pairing
{forward (full := TauCeti.EquivariantSymplecticModule.form)}`form` : {lean}`V → V → L` that is
perfect ($`x \mapsto \operatorname{form}(x)` is bijective onto {lean}`V →ₗ[A] L`) and
{lean}`G`-equivariant, with {lean}`V` finite projective and {lean}`L` free of rank one over
{lean}`A`. Together with {lean}`A` it is a _symplectic pair_ of Betts–Stix. -/
@[ext]
structure EquivariantSymplecticModule (G A V L : Type*) [Monoid G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup V] [Module A V] [DistribMulAction G V]
    [SMulDistribClass G A V] [AddCommGroup L] [Module A L] [DistribMulAction G L]
    [SMulDistribClass G A L] where
  /-- The symplectic pairing. -/
  form : V →ₗ[A] V →ₗ[A] L
  /-- The pairing is alternating. -/
  isAlt : form.IsAlt
  /-- The pairing is perfect: it identifies {lean}`V` with {lean}`V →ₗ[A] L`. -/
  form_bijective : Function.Bijective form
  /-- The pairing is {lean}`G`-equivariant. -/
  smul_form (g : G) (x y : V) : g • form x y = form (g • x) (g • y)
  /-- The module {lean}`V` is finitely generated. -/
  finite : Module.Finite A V
  /-- The module {lean}`V` is projective; together with
  {name (full := TauCeti.EquivariantSymplecticModule.finite)}`finite`, it is finite locally free. -/
  projective : Module.Projective A V
  /-- The similitude line {lean}`L` is free of rank one. -/
  nonempty_linearEquiv_self : Nonempty (L ≃ₗ[A] A)

namespace EquivariantSymplecticModule

variable {G A V L : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup V] [Module A V] [DistribMulAction G V] [SMulDistribClass G A V]
  [AddCommGroup L] [Module A L] [DistribMulAction G L] [SMulDistribClass G A L]

section Basic

variable (M : EquivariantSymplecticModule G A V L)

/-- A symplectic pairing vanishes on the diagonal. -/
@[simp]
theorem form_apply_self (x : V) : M.form x x = 0 :=
  M.isAlt x

/-- A symplectic pairing is antisymmetric: $`\omega(y, x) = -\omega(x, y)`. -/
theorem form_swap (x y : V) : M.form y x = -M.form x y :=
  (M.isAlt.neg x y).symm

/-- A perfect pairing is nondegenerate. -/
theorem nondegenerate : M.form.Nondegenerate :=
  M.isAlt.isRefl.nondegenerate_iff_separatingLeft.2 <|
    LinearMap.separatingLeft_iff_ker_eq_bot.2 <| LinearMap.ker_eq_bot.2 M.form_bijective.1

/-- The isomorphism {lean}`V ≃ₗ[A] (V →ₗ[A] L)`, $`x \mapsto \omega(x, -)`, given by a perfect
pairing. -/
noncomputable def formEquiv : V ≃ₗ[A] (V →ₗ[A] L) :=
  LinearEquiv.ofBijective M.form M.form_bijective

@[simp]
theorem formEquiv_apply (x : V) : M.formEquiv x = M.form x :=
  (rfl)

@[simp]
theorem form_formEquiv_symm_apply (φ : V →ₗ[A] L) : M.form (M.formEquiv.symm φ) = φ :=
  M.formEquiv.apply_symm_apply φ

@[simp]
theorem formEquiv_symm_form (x : V) : M.formEquiv.symm (M.form x) = x :=
  M.formEquiv.symm_apply_apply x

end Basic

section Restrict

variable {H : Type*} [Monoid H] [MulSemiringAction H A] [DistribMulAction H V]
  [SMulDistribClass H A V] [DistribMulAction H L] [SMulDistribClass H A L]

/-- The *restriction* of a {lean}`G`-equivariant symplectic module along a monoid homomorphism
{lean}`f : H →* G`, for actions of {lean}`H` on {lean}`V` and {lean}`L` through {lean}`f`, such as
the actions of a subgroup of {lean}`G`: the same pairing, regarded as {lean}`H`-equivariant. -/
def restrict (M : EquivariantSymplecticModule G A V L) (f : H →* G)
    (hV : ∀ (h : H) (x : V), h • x = f h • x) (hL : ∀ (h : H) (l : L), h • l = f h • l) :
    EquivariantSymplecticModule H A V L where
  form := M.form
  isAlt := M.isAlt
  form_bijective := M.form_bijective
  smul_form h x y := by rw [hL, hV, hV, M.smul_form]
  finite := M.finite
  projective := M.projective
  nonempty_linearEquiv_self := M.nonempty_linearEquiv_self

@[simp]
theorem restrict_form (M : EquivariantSymplecticModule G A V L) (f : H →* G)
    (hV : ∀ (h : H) (x : V), h • x = f h • x) (hL : ∀ (h : H) (l : L), h • l = f h • l) :
    (M.restrict f hV hL).form = M.form :=
  (rfl)

end Restrict

section StandardPlane

variable (G A)

/-- The *standard symplectic plane* over {lean}`A`: the free module $`A^2` with the pairing
$`\omega(x, y) = x_0 y_1 - x_1 y_0` of matrix {lean}`!![0, 1; -1, 0]`, similitude line {lean}`A`,
and {lean}`G` acting on each coordinate. -/
noncomputable def standardPlane : EquivariantSymplecticModule G A (Fin 2 → A) A where
  form := Matrix.toLinearMap₂' A !![0, 1; -1, 0]
  isAlt x := by simp [Matrix.toLinearMap₂'_apply_fin_two, mul_comm]
  form_bijective :=
    (Module.Basis.isPerfPair_of_isUnit_det (Pi.basisFun A (Fin 2)) (Pi.basisFun A (Fin 2)) _
      (by simp [LinearMap.toMatrix₂_basisFun, Matrix.det_fin_two_of])).bijective_left
  smul_form g x y := by simp [Matrix.toLinearMap₂'_apply_fin_two, smul_mul']
  finite := inferInstance
  projective := inferInstance
  nonempty_linearEquiv_self := ⟨LinearEquiv.refl A A⟩

theorem standardPlane_form : (standardPlane G A).form = Matrix.toLinearMap₂' A !![0, 1; -1, 0] :=
  (rfl)

variable {G A} in
@[simp]
theorem standardPlane_form_apply (x y : Fin 2 → A) :
    (standardPlane G A).form x y = x 0 * y 1 - x 1 * y 0 := by
  simp [standardPlane_form, Matrix.toLinearMap₂'_apply_fin_two, sub_eq_add_neg]

end StandardPlane

section Hom

variable (k : Type*) [CommSemiring k] [Algebra k A]
  {A' V' L' : Type*} [CommRing A'] [MulSemiringAction G A'] [Algebra k A']
  [AddCommGroup V'] [Module A' V'] [DistribMulAction G V'] [SMulDistribClass G A' V']
  [AddCommGroup L'] [Module A' L'] [DistribMulAction G L'] [SMulDistribClass G A' L']

/-- A *morphism of symplectic pairs* $`(A, V) \to (A', V')` over {lean}`k`: a {lean}`G`-equivariant
{lean}`k`-algebra map {forward (full := TauCeti.EquivariantSymplecticModule.Hom.algHom)}`algHom` :
{lean}`A → A'`, together with {lean}`G`-equivariant
{forward (full := TauCeti.EquivariantSymplecticModule.Hom.algHom)}`algHom`-semilinear maps
{forward (full := TauCeti.EquivariantSymplecticModule.Hom.moduleHom)}`moduleHom` : {lean}`V → V'`
and {forward (full := TauCeti.EquivariantSymplecticModule.Hom.lineHom)}`lineHom` : {lean}`L → L'`
carrying the pairing of {lean}`M` to that of {lean}`M'`.
-/
structure Hom (M : EquivariantSymplecticModule G A V L)
    (M' : EquivariantSymplecticModule G A' V' L') where
  /-- The map of coefficient algebras. -/
  algHom : A →ₐ[k] A'
  /-- The map of coefficient algebras is {lean}`G`-equivariant. -/
  algHom_smul (g : G) (a : A) : algHom (g • a) = g • algHom a
  /-- The map of modules, semilinear over
  {name (full := TauCeti.EquivariantSymplecticModule.Hom.algHom)}`algHom`. -/
  moduleHom : V →ₛₗ[(algHom : A →+* A')] V'
  /-- The map of similitude lines, semilinear over
  {name (full := TauCeti.EquivariantSymplecticModule.Hom.algHom)}`algHom`. -/
  lineHom : L →ₛₗ[(algHom : A →+* A')] L'
  /-- The map of modules is {lean}`G`-equivariant. -/
  moduleHom_smul (g : G) (x : V) : moduleHom (g • x) = g • moduleHom x
  /-- The map of similitude lines is {lean}`G`-equivariant. -/
  lineHom_smul (g : G) (l : L) : lineHom (g • l) = g • lineHom l
  /-- The maps carry one pairing to the other. -/
  lineHom_form (x y : V) : lineHom (M.form x y) = M'.form (moduleHom x) (moduleHom y)

namespace Hom

variable {k} {M : EquivariantSymplecticModule G A V L} {M' : EquivariantSymplecticModule G A' V' L'}

/-- A morphism of symplectic pairs is determined by its algebra, module and line components. -/
@[ext]
theorem ext {f f' : Hom k M M'} (hA : f.algHom = f'.algHom)
    (hV : ∀ x, f.moduleHom x = f'.moduleHom x) (hL : ∀ l, f.lineHom l = f'.lineHom l) :
    f = f' := by
  rcases f with ⟨fA, _, fV, fL, _, _, _⟩
  rcases f' with ⟨fA', _, fV', fL', _, _, _⟩
  simp only at hA hV hL
  subst hA
  obtain rfl : fV = fV' := LinearMap.ext hV
  obtain rfl : fL = fL' := LinearMap.ext hL
  rfl

variable (M) in
/-- The identity morphism of a symplectic pair. -/
def id : Hom k M M where
  algHom := AlgHom.id k A
  algHom_smul _ _ := rfl
  moduleHom := LinearMap.id
  lineHom := LinearMap.id
  moduleHom_smul _ _ := rfl
  lineHom_smul _ _ := rfl
  lineHom_form _ _ := rfl

@[simp]
theorem id_algHom : (id M : Hom k M M).algHom = AlgHom.id k A :=
  (rfl)

@[simp]
theorem id_moduleHom_apply (x : V) : (id M : Hom k M M).moduleHom x = x :=
  (rfl)

@[simp]
theorem id_lineHom_apply (l : L) : (id M : Hom k M M).lineHom l = l :=
  (rfl)

variable {A'' V'' L'' : Type*} [CommRing A''] [MulSemiringAction G A''] [Algebra k A'']
  [AddCommGroup V''] [Module A'' V''] [DistribMulAction G V''] [SMulDistribClass G A'' V'']
  [AddCommGroup L''] [Module A'' L''] [DistribMulAction G L''] [SMulDistribClass G A'' L'']
  {M'' : EquivariantSymplecticModule G A'' V'' L''}

/-- The composite of two morphisms of symplectic pairs. -/
def comp (f' : Hom k M' M'') (f : Hom k M M') : Hom k M M'' :=
  letI : RingHomCompTriple (f.algHom : A →+* A') (f'.algHom : A' →+* A'')
      ((f'.algHom.comp f.algHom : A →ₐ[k] A'') : A →+* A'') := ⟨rfl⟩
  { algHom := f'.algHom.comp f.algHom
    algHom_smul g a := by simp [f.algHom_smul, f'.algHom_smul]
    moduleHom := f'.moduleHom.comp f.moduleHom
    lineHom := f'.lineHom.comp f.lineHom
    moduleHom_smul g x := by simp [f.moduleHom_smul, f'.moduleHom_smul]
    lineHom_smul g l := by simp [f.lineHom_smul, f'.lineHom_smul]
    lineHom_form x y := by simp [f.lineHom_form, f'.lineHom_form] }

@[simp]
theorem comp_algHom (f' : Hom k M' M'') (f : Hom k M M') :
    (f'.comp f).algHom = f'.algHom.comp f.algHom :=
  (rfl)

@[simp]
theorem comp_moduleHom_apply (f' : Hom k M' M'') (f : Hom k M M') (x : V) :
    (f'.comp f).moduleHom x = f'.moduleHom (f.moduleHom x) :=
  (rfl)

@[simp]
theorem comp_lineHom_apply (f' : Hom k M' M'') (f : Hom k M M') (l : L) :
    (f'.comp f).lineHom l = f'.lineHom (f.lineHom l) :=
  (rfl)

/-- Composing with the identity on the left does not change a morphism of symplectic pairs. -/
@[simp]
theorem id_comp (f : Hom k M M') : (id M').comp f = f := by
  ext <;> simp

/-- Composing with the identity on the right does not change a morphism of symplectic pairs. -/
@[simp]
theorem comp_id (f : Hom k M M') : f.comp (id M) = f := by
  ext <;> simp

/-- Composition of morphisms of symplectic pairs is associative. -/
theorem comp_assoc {A''' V''' L''' : Type*} [CommRing A'''] [MulSemiringAction G A''']
    [Algebra k A'''] [AddCommGroup V'''] [Module A''' V'''] [DistribMulAction G V''']
    [SMulDistribClass G A''' V'''] [AddCommGroup L'''] [Module A''' L'''] [DistribMulAction G L''']
    [SMulDistribClass G A''' L'''] {M''' : EquivariantSymplecticModule G A''' V''' L'''}
    (f'' : Hom k M'' M''') (f' : Hom k M' M'') (f : Hom k M M') :
    (f''.comp f').comp f = f''.comp (f'.comp f) := by
  ext <;> simp

section Inverse

variable (f : Hom k M M') (hA : Function.Bijective f.algHom)
  (hV : Function.Bijective f.moduleHom) (hL : Function.Bijective f.lineHom)

/-- The *inverse* of a morphism of symplectic pairs whose algebra, module and line components are
bijective: the componentwise inverse maps. -/
noncomputable def invOfBijective : Hom k M' M :=
  letI := AlgEquiv.ringHomInvPair_ofBijective f.algHom hA
  letI := AlgEquiv.ringHomInvPair_ofBijective_symm f.algHom hA
  { algHom := (AlgEquiv.ofBijective f.algHom hA).symm
    algHom_smul g a := hA.1 <| by simp [AlgEquiv.ofBijective_apply_symm_apply, f.algHom_smul]
    moduleHom := (LinearEquiv.ofBijective f.moduleHom hV).symm.toLinearMap
    lineHom := (LinearEquiv.ofBijective f.lineHom hL).symm.toLinearMap
    moduleHom_smul g x := hV.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.moduleHom_smul]
    lineHom_smul g l := hL.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.lineHom_smul]
    lineHom_form x y := hL.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.lineHom_form] }

@[simp]
theorem algHom_invOfBijective_algHom_apply (a : A') :
    f.algHom ((f.invOfBijective hA hV hL).algHom a) = a :=
  AlgEquiv.ofBijective_apply_symm_apply f.algHom hA a

@[simp]
theorem invOfBijective_algHom_algHom_apply (a : A) :
    (f.invOfBijective hA hV hL).algHom (f.algHom a) = a :=
  AlgEquiv.ofBijective_symm_apply_apply f.algHom hA a

@[simp]
theorem moduleHom_invOfBijective_moduleHom_apply (x : V') :
    f.moduleHom ((f.invOfBijective hA hV hL).moduleHom x) = x :=
  letI := AlgEquiv.ringHomInvPair_ofBijective f.algHom hA
  letI := AlgEquiv.ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.apply_ofBijective_symm_apply f.moduleHom x

@[simp]
theorem invOfBijective_moduleHom_moduleHom_apply (x : V) :
    (f.invOfBijective hA hV hL).moduleHom (f.moduleHom x) = x :=
  letI := AlgEquiv.ringHomInvPair_ofBijective f.algHom hA
  letI := AlgEquiv.ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.ofBijective_symm_apply_apply f.moduleHom x

@[simp]
theorem lineHom_invOfBijective_lineHom_apply (l : L') :
    f.lineHom ((f.invOfBijective hA hV hL).lineHom l) = l :=
  letI := AlgEquiv.ringHomInvPair_ofBijective f.algHom hA
  letI := AlgEquiv.ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.apply_ofBijective_symm_apply f.lineHom l

@[simp]
theorem invOfBijective_lineHom_lineHom_apply (l : L) :
    (f.invOfBijective hA hV hL).lineHom (f.lineHom l) = l :=
  letI := AlgEquiv.ringHomInvPair_ofBijective f.algHom hA
  letI := AlgEquiv.ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.ofBijective_symm_apply_apply f.lineHom l

@[simp]
theorem comp_invOfBijective : f.comp (f.invOfBijective hA hV hL) = id M' := by
  ext <;> simp

@[simp]
theorem invOfBijective_comp : (f.invOfBijective hA hV hL).comp f = id M := by
  ext <;> simp

end Inverse

/-- A morphism of symplectic pairs is an isomorphism exactly when its algebra, module and line
components are bijective. -/
theorem exists_comp_eq_id_and_comp_eq_id_iff (f : Hom k M M') :
    (∃ f' : Hom k M' M, f'.comp f = id M ∧ f.comp f' = id M') ↔
      Function.Bijective f.algHom ∧ Function.Bijective f.moduleHom ∧
        Function.Bijective f.lineHom := by
  refine ⟨fun ⟨f', h, h'⟩ ↦ ?_, fun ⟨hA, hV, hL⟩ ↦
    ⟨f.invOfBijective hA hV hL, invOfBijective_comp f hA hV hL, comp_invOfBijective f hA hV hL⟩⟩
  simp only [Hom.ext_iff, AlgHom.ext_iff, comp_algHom, AlgHom.comp_apply, id_algHom,
    AlgHom.id_apply, comp_moduleHom_apply, id_moduleHom_apply, comp_lineHom_apply,
    id_lineHom_apply] at h h'
  exact ⟨Function.bijective_iff_has_inverse.2 ⟨_, h.1, h'.1⟩,
    Function.bijective_iff_has_inverse.2 ⟨_, h.2.1, h'.2.1⟩,
    Function.bijective_iff_has_inverse.2 ⟨_, h.2.2, h'.2.2⟩⟩

end Hom

end Hom

end EquivariantSymplecticModule

end TauCeti
