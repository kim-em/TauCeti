/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Functor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
public import Mathlib.CategoryTheory.Core
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor powers of line bundles

For a line bundle $`L` on a scheme $`X` and $`n : \mathbb{N}`, the tensor power $`L^{\otimes n}` is
the line bundle given by {name}`TauCeti.tensorPow`, with $`L^{\otimes0} = \mathcal{O}_X` and
$`L^{\otimes(n+1)} = L \otimes L^{\otimes n}`. These powers retain invertibility as bundled line
bundles and provide the objects used in global generation and ample twisting. The invertible sheaf
{forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPow` of $`L` and $`n` packages the
power formed in {name}`AlgebraicGeometry.Scheme.Modules` of $`X`, so its sections are definitionally
those of the module tensor power, as used in the projective embedding construction. An isomorphism
$`e : L \cong K` induces the isomorphism {name}`TauCeti.tensorPowMapIso` of $`e` and $`n` between
the tensor powers, functorial in $`e`, and the powers of the trivial line bundle are trivial by a
specified isomorphism. These are the operations on tensor powers needed to compare
$`n`-th roots $`M^{\otimes n} \cong L` of a line bundle.

For $`n : \mathbb{Z}`,
{forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundle)}`InvertibleSheaf.tensorZPow L n` extends
these objects using tensor powers of the internal-Hom dual at negative exponents. Transport through
isomorphisms is functorial, and
{forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorZPow)}`LineBundleClass.mk_tensorZPow`
identifies their classes with integer powers in the Picard group. The specified addition comparison
{forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowAddIso)}`InvertibleSheaf.tensorZPowAddIso`
is built from associators, unitors and evaluation against the dual; it also covers exponents of
opposite signs. Integer powers commute with pullback through
{forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorZPowIso)}`InvertibleSheaf.pullbackTensorZPowIso`,
obtained from the natural-power comparison and the internal-Hom dual pullback comparison. This
allows the same line bundle to be used with positive and negative twists over an arbitrary base.

Since pullback of line bundles is strong monoidal
({name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackBraided)}`InvertibleSheaf.pullbackBraided`),
pullback commutes with tensor powers by the specified isomorphism
$`f^*(L^{\otimes n}) \cong (f^*L)^{\otimes n}` of {name}`CategoryTheory.Functor.mapTensorPowIso`. It
is natural in $`L` ({name}`CategoryTheory.Functor.mapTensorPowIso_hom_naturality`), and compatible
with the identity and composition comparisons
{name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId)}`InvertibleSheaf.pullbackId`
and
{name (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp)}`InvertibleSheaf.pullbackComp`,
because these are monoidal natural isomorphisms. These naturality and coherence results here concern
the natural-power comparison; the integer-power pullback comparison is specified by its two cases.

Ported from [roed-math/TauCeti-w2-fresh](https://github.com/roed-math/TauCeti-w2-fresh), branch
lookahead/StableReduction/relative-ampleness, commit efa6fc8f3735.

## Main declarations

* {name}`TauCeti.tensorPow` of $`L` and $`n`: the tensor power $`L^{\otimes n}`.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPow`: the module tensor power bundled
  as an invertible sheaf.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIso`: the comparison with the
  tensor power in {forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundle)}`InvertibleSheaf X`.
* {forward}`TauCeti.AlgebraicGeometry.LineBundle.powerFunctor`: tensor powers as a functor on the
  core of invertible sheaves.
* {forward}`TauCeti.AlgebraicGeometry.LineBundle.pullbackCompPowerFunctorIso`: the tensor-power
  functors commute with pullback of line bundles.
* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow`: the class of $`L^{\otimes n}`
  is the $`n`-th power of the class of $`L` in the Picard group.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_obj_iso`: tensor powers of
  isomorphic line bundles are isomorphic, via {name}`TauCeti.tensorPowMapIso`.
* {forward_lean}`TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPowTrivialIso X n`: the isomorphism
  $`\mathcal{O}_X^{\otimes n} \cong \mathcal{O}_X`.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_add_iso` and
  {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_tensorPow_iso`: the
  exponent laws $`L^{\otimes(m + n)} \cong L^{\otimes m} \otimes L^{\otimes n}` and
  $`(L^{\otimes m})^{\otimes n} \cong L^{\otimes(m \cdot n)}`.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId_hom_app_tensorPow` and
  {forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom)}`InvertibleSheaf.pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom`:
  the comparison $`f^*(L^{\otimes n}) \cong (f^*L)^{\otimes n}` is compatible with the identity and
  composition comparisons of pullback.
  {forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId_app_tensorPow)}`InvertibleSheaf.pullbackId_app_tensorPow`
  and
  {forward (full := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp_app_tensorPow_trans_mapTensorPowIso)}`InvertibleSheaf.pullbackComp_app_tensorPow_trans_mapTensorPowIso`
  are the same statements as equalities of isomorphisms.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.mapTensorPowIso_trivial_trans_tensorPowTrivialIso`:
  pullback carries
  {forward_lean (ns := TauCeti.AlgebraicGeometry.InvertibleSheaf)}`tensorPowTrivialIso Y n` to
  {forward_lean (ns := TauCeti.AlgebraicGeometry.InvertibleSheaf)}`tensorPowTrivialIso X n`.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPow`: integer tensor powers as line
  bundles.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowMapIso`: functorial transport of
  integer powers through isomorphisms.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowAddIso`: the specified comparison
  $`L^m \otimes L^n \cong L^{m + n}` for integer exponents.
* {forward}`TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorZPowIso`: the specified
  comparison $`f^*(L^n) \cong (f^*L)^n` for integer exponents.

## References

* R. Hartshorne, _Algebraic Geometry_, Section II.6 (the Picard group).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace LineBundle

noncomputable section

/-- The tensor-power functor on the core of invertible sheaves. Its objects use the
right-associated tensor-power convention {name}`TauCeti.tensorPow`. -/
abbrev powerFunctor (X : Scheme.{u}) (n : ℕ) :
    Core (InvertibleSheaf X) ⥤ Core (InvertibleSheaf X) :=
  ((Functor.pi' (fun _ : Fin n ↦ 𝟭 (InvertibleSheaf X)) ⋙
    (𝟭 (InvertibleSheaf X)).tensorPow n).copyObj
      (fun M ↦ TauCeti.tensorPow M n)
      (fun M ↦ eqToIso ((𝟭 (InvertibleSheaf X)).tensorPow_obj_const M n))).core

@[simp]
lemma powerFunctor_obj (n : ℕ) (M : Core (InvertibleSheaf X)) :
    (powerFunctor X n).obj M = ⟨TauCeti.tensorPow M.of n⟩ := (rfl)

/-- The power functor acts on arrows by the specified tensor power of an isomorphism. -/
@[simp]
lemma powerFunctor_map_iso (n : ℕ) {M N : Core (InvertibleSheaf X)} (e : M ⟶ N) :
    ((powerFunctor X n).map e).iso = TauCeti.tensorPowMapIso e.iso n := by
  apply Iso.ext
  dsimp [powerFunctor, Functor.core, Core.functorToCore, Functor.copyObj]
  symm
  apply (conj_eqToHom_iff_heq' ..).mpr
  · simpa only [TauCeti.tensorPowMapIso_hom, Functor.pi', Functor.id_map, Functor.id_obj] using
      ((𝟭 (InvertibleSheaf X)).tensorPow_map_const e.iso.hom n).symm

/-- Pullback of line bundles commutes with the tensor-power functors on the cores, by the
specified comparison $`(f^*M)^{\otimes n} \cong f^*(M^{\otimes n})`, the inverse of
{forward_lean}`(InvertibleSheaf.pullback f).mapTensorPowIso M n`. -/
def pullbackCompPowerFunctorIso (f : X ⟶ Y) (n : ℕ) :
    (InvertibleSheaf.pullback f).core ⋙ powerFunctor X n ≅
      powerFunctor Y n ⋙ (InvertibleSheaf.pullback f).core :=
  NatIso.ofComponents
    (fun M ↦ Core.isoMk ((InvertibleSheaf.pullback f).mapTensorPowIso M.of n).symm) (by
      intro M N e
      apply CoreHom.ext
      rw [coreCategory_comp_iso, Functor.comp_map, powerFunctor_map_iso]
      -- Both functors act on arrows by `Functor.mapIso`.
      exact ((InvertibleSheaf.pullback f).mapTensorPowIso_symm_naturality e.iso n).trans
        (congrArg (_ ≪≫ (InvertibleSheaf.pullback f).mapIso ·) (powerFunctor_map_iso n e).symm))

@[simp]
lemma pullbackCompPowerFunctorIso_hom_app_iso (f : X ⟶ Y) (n : ℕ)
    (M : Core (InvertibleSheaf Y)) :
    ((pullbackCompPowerFunctorIso f n).hom.app M).iso =
      ((InvertibleSheaf.pullback f).mapTensorPowIso M.of n).symm := (rfl)

@[simp]
lemma pullbackCompPowerFunctorIso_inv_app_iso (f : X ⟶ Y) (n : ℕ)
    (M : Core (InvertibleSheaf Y)) :
    ((pullbackCompPowerFunctorIso f n).inv.app M).iso =
      (InvertibleSheaf.pullback f).mapTensorPowIso M.of n := (rfl)

end

end LineBundle

namespace InvertibleSheaf

noncomputable section

open MonoidalCategory

/-- The tensor power of {lean}`L.obj` taken in {lean}`X.Modules` and packaged as an invertible
sheaf. Its sections are definitionally those of {lean}`TauCeti.tensorPow L.obj n`. The isomorphism
{forward}`objTensorPowIso` compares this construction with the tensor power in
{lean}`InvertibleSheaf X`. -/
@[expose, reducible]
def objTensorPow (L : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  ⟨TauCeti.tensorPow L.obj n, inferInstance⟩

/-- The underlying sheaf of {lean}`L.objTensorPow n` is invertible. -/
instance isInvertible_objTensorPow_obj (L : InvertibleSheaf X) (n : ℕ) :
    SheafOfModules.isInvertible X (L.objTensorPow n).obj :=
  (L.objTensorPow n).property

/-- The underlying sheaf of {lean}`L.objTensorPow n` is the tensor power of {lean}`L.obj` in
{lean}`X.Modules`. -/
@[simp]
theorem objTensorPow_obj (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPow n).obj = TauCeti.tensorPow L.obj n := rfl

/-- The bundled tensor power formed in {lean}`X.Modules` is canonically isomorphic to the tensor
power formed in {lean}`InvertibleSheaf X`. -/
def objTensorPowIso (L : InvertibleSheaf X) (n : ℕ) :
    L.objTensorPow n ≅ TauCeti.tensorPow L n :=
  ObjectProperty.isoMk _ (eqToIso (tensorPow_obj L n).symm)

end

variable (X) in
/-- The {lean}`n`-th tensor power of the trivial line bundle is the trivial line bundle: transport
to the monoidal unit and remove its tensor powers with {name}`TauCeti.tensorPowUnitIso`. -/
noncomputable def tensorPowTrivialIso (n : ℕ) : TauCeti.tensorPow (trivial X) n ≅ trivial X :=
  TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n ≪≫ TauCeti.tensorPowUnitIso n ≪≫
    (trivialIsoTensorUnit X).symm

variable (X) in
/-- The isomorphism $`\mathcal{O}_X^{\otimes n} \cong \mathcal{O}_X` is
{name}`TauCeti.tensorPowUnitIso` at {lean}`n` transported along the identification
{lean}`trivialIsoTensorUnit X` of $`\mathcal{O}_X` with the monoidal unit. -/
theorem tensorPowTrivialIso_def (n : ℕ) :
    tensorPowTrivialIso X n = TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n ≪≫
      TauCeti.tensorPowUnitIso n ≪≫ (trivialIsoTensorUnit X).symm :=
  (rfl)

end InvertibleSheaf

namespace LineBundleClass

/-- The class of the tensor power $`L^{\otimes n}` is the {lean}`n`-th power of the class of
{lean}`L`. -/
@[simp]
lemma mk_tensorPow (L : InvertibleSheaf X) (n : ℕ) : mk (TauCeti.tensorPow L n) = mk L ^ n := by
  induction n with
  | zero => exact mk_tensorUnit X
  | succ n ih => simp [ih, pow_succ, mul_comm]

/-- The class of the tensor power $`L^{\otimes n}` formed in {lean}`X.Modules` is the {lean}`n`-th
power of the class of {lean}`L`. -/
@[simp]
lemma mk_objTensorPow (L : InvertibleSheaf X) (n : ℕ) : mk (L.objTensorPow n) = mk L ^ n := by
  rw [← mk_tensorPow, mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (L.objTensorPowIso n)⟩

end LineBundleClass

namespace InvertibleSheaf

/-- The underlying sheaves of $`L^{\otimes n}` and $`K^{\otimes n}` are isomorphic whenever the
underlying sheaves of {lean}`L` and {lean}`K` are. -/
theorem nonempty_tensorPow_obj_iso {L K : InvertibleSheaf X} (h : Nonempty (L.obj ≅ K.obj))
    (n : ℕ) : Nonempty ((TauCeti.tensorPow L n).obj ≅ (TauCeti.tensorPow K n).obj) :=
  h.map fun e ↦ (SheafOfModules.isInvertible X).ι.mapIso
    (TauCeti.tensorPowMapIso (ObjectProperty.isoMk _ e) n)

/-- The tensor power $`L^{\otimes(m + n)}` is isomorphic to $`L^{\otimes m} \otimes L^{\otimes n}`.
-/
theorem nonempty_tensorPow_add_iso (L : InvertibleSheaf X) (m n : ℕ) :
    Nonempty ((TauCeti.tensorPow L (m + n)).obj ≅
      (tensorProduct (TauCeti.tensorPow L m) (TauCeti.tensorPow L n)).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff]
  simp [pow_add]

/-- The tensor power $`(L^{\otimes m})^{\otimes n}` is isomorphic to $`L^{\otimes(m \cdot n)}`. -/
theorem nonempty_tensorPow_tensorPow_iso (L : InvertibleSheaf X) (m n : ℕ) :
    Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow L m) n).obj ≅
      (TauCeti.tensorPow L (m * n)).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff]
  simp [pow_mul]

/-- Along the identity, the comparison
$`(\mathbb{1}_X)^*(L^{\otimes n}) \cong ((\mathbb{1}_X)^*L)^{\otimes n}` followed by the
{lean}`n`-th tensor power of the identity comparison $`(\mathbb{1}_X)^*L \cong L` is the identity
comparison of $`L^{\otimes n}`. -/
theorem pullbackId_hom_app_tensorPow (L : InvertibleSheaf X) (n : ℕ) :
    (pullbackId X).hom.app (TauCeti.tensorPow L n) =
      ((pullback (𝟙 X)).mapTensorPowIso L n).hom ≫
        TauCeti.tensorPowMap ((pullbackId X).hom.app L) n := by
  simpa using NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackId X).hom L n

/-- The comparison $`f^*(L^{\otimes n}) \cong (f^*L)^{\otimes n}` is compatible with composition:
the composition comparison of $`L^{\otimes n}` followed by the comparison for $`f \gg g` is the
pullback along {lean}`f` of the comparison for {lean}`g`, followed by the comparison for {lean}`f`
and the {lean}`n`-th tensor power of the composition comparison of {lean}`L`. -/
@[reassoc]
theorem pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) (n : ℕ) :
    (pullbackComp f g).hom.app (TauCeti.tensorPow L n) ≫
        ((pullback (f ≫ g)).mapTensorPowIso L n).hom =
      (pullback f).map ((pullback g).mapTensorPowIso L n).hom ≫
        ((pullback f).mapTensorPowIso ((pullback g).obj L) n).hom ≫
          TauCeti.tensorPowMap ((pullbackComp f g).hom.app L) n := by
  rw [NatTrans.app_tensorPow_comp_mapTensorPowIso_hom, Functor.mapTensorPowIso_comp,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- The compatibility {name}`pullbackId_hom_app_tensorPow` of the comparison
$`(\mathbb{1}_X)^*(L^{\otimes n}) \cong ((\mathbb{1}_X)^*L)^{\otimes n}` with {name}`pullbackId`, as
an equality of isomorphisms. -/
theorem pullbackId_app_tensorPow (L : InvertibleSheaf X) (n : ℕ) :
    (pullbackId X).app (TauCeti.tensorPow L n) =
      (pullback (𝟙 X)).mapTensorPowIso L n ≪≫
        TauCeti.tensorPowMapIso ((pullbackId X).app L) n := by
  simpa using NatIso.app_tensorPow_trans_mapTensorPowIso (pullbackId X) L n

/-- The compatibility {name}`pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom` of the
comparison $`f^*(L^{\otimes n}) \cong (f^*L)^{\otimes n}` with {name}`pullbackComp`, as an equality
of isomorphisms. -/
@[reassoc]
theorem pullbackComp_app_tensorPow_trans_mapTensorPowIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) (n : ℕ) :
    (pullbackComp f g).app (TauCeti.tensorPow L n) ≪≫ (pullback (f ≫ g)).mapTensorPowIso L n =
      (pullback f).mapIso ((pullback g).mapTensorPowIso L n) ≪≫
        (pullback f).mapTensorPowIso ((pullback g).obj L) n ≪≫
          TauCeti.tensorPowMapIso ((pullbackComp f g).app L) n := by
  rw [NatIso.app_tensorPow_trans_mapTensorPowIso, Functor.mapTensorPowIso_comp, Iso.trans_assoc]

/-- Pullback carries the trivialization $`\mathcal{O}_Y^{\otimes n} \cong \mathcal{O}_Y` to the
trivialization $`\mathcal{O}_X^{\otimes n} \cong \mathcal{O}_X`, after the comparisons
$`f^*(\mathcal{O}_Y^{\otimes n}) \cong (f^*\mathcal{O}_Y)^{\otimes n}` and
$`f^*\mathcal{O}_Y \cong \mathcal{O}_X`. -/
theorem mapTensorPowIso_trivial_trans_tensorPowTrivialIso (f : X ⟶ Y) (n : ℕ) :
    (pullback f).mapTensorPowIso (trivial Y) n ≪≫
        TauCeti.tensorPowMapIso (pullbackTrivialIso f) n ≪≫ tensorPowTrivialIso X n =
      (pullback f).mapIso (tensorPowTrivialIso Y n) ≪≫ pullbackTrivialIso f := by
  have h := congrArg Iso.hom ((pullback f).mapTensorPowIso_unit_trans_tensorPowUnitIso n)
  have N := (pullback f).mapTensorPowIso_hom_naturality (trivialIsoTensorUnit Y).hom n
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv] at h
  have I := (TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n).inv_hom_id
  simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMapIso_inv] at I
  apply Iso.ext
  simp [tensorPowTrivialIso_def, pullbackTrivialIso_def, reassoc_of% I, ← reassoc_of% N,
    reassoc_of% h]

noncomputable section

open MonoidalCategory

-- As for `TauCeti.tensorPow`, concrete exponents must compute in the endpoints of the
-- comparison isomorphisms, including when an exponent crosses zero.
/-- The integer tensor powers of a line bundle. Nonnegative exponents use {name}`TauCeti.tensorPow`;
the power of exponent $`-(n + 1)` is the $`(n + 1)`-st tensor power of the internal-Hom dual. -/
@[expose, reducible]
def tensorZPow (L : InvertibleSheaf X) : ℤ → InvertibleSheaf X
  | (n : ℕ) => TauCeti.tensorPow L n
  | Int.negSucc n => TauCeti.tensorPow L.dual (n + 1)

/-- A nonnegative integer tensor power is the existing natural tensor power. -/
theorem tensorZPow_natCast (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (n : ℤ) = TauCeti.tensorPow L n := (rfl)

/-- A negative integer tensor power is a positive tensor power of the dual. -/
theorem tensorZPow_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (Int.negSucc n) = TauCeti.tensorPow L.dual (n + 1) := (rfl)

/-- The zeroth integer tensor power is the monoidal unit. -/
theorem tensorZPow_zero (L : InvertibleSheaf X) :
    L.tensorZPow 0 = 𝟙_ (InvertibleSheaf X) := (rfl)

/-- Negating a natural exponent gives the corresponding tensor power of the dual, including
exponent zero. -/
theorem tensorZPow_neg_natCast (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (-(n : ℤ)) = TauCeti.tensorPow L.dual n := by
  cases n <;> rfl

/-- The integer tensor powers of an isomorphism of line bundles. At a negative exponent this
uses the dual of its inverse, so it has the same direction as the original isomorphism. -/
def tensorZPowMapIso {L K : InvertibleSheaf X} (e : L ≅ K) :
    (n : ℤ) → L.tensorZPow n ≅ K.tensorZPow n
  | (n : ℕ) => TauCeti.tensorPowMapIso e n
  | Int.negSucc n => TauCeti.tensorPowMapIso (dualCongr e) (n + 1)

/-- At a nonnegative exponent, transport is the existing natural tensor power. -/
@[simp]
theorem tensorZPowMapIso_natCast {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℕ) :
    tensorZPowMapIso e (n : ℤ) = TauCeti.tensorPowMapIso e n := (rfl)

/-- At a negative exponent, transport is the tensor power of the induced isomorphism of duals. -/
@[simp]
theorem tensorZPowMapIso_negSucc {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℕ) :
    tensorZPowMapIso e (Int.negSucc n) = TauCeti.tensorPowMapIso (dualCongr e) (n + 1) := (rfl)

/-- Integer tensor powers preserve identity isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_refl (L : InvertibleSheaf X) (n : ℤ) :
    tensorZPowMapIso (Iso.refl L) n = Iso.refl (L.tensorZPow n) := by
  cases n <;> simp

/-- Integer tensor powers preserve composition of isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_trans {L K M : InvertibleSheaf X} (e : L ≅ K) (e' : K ≅ M) (n : ℤ) :
    tensorZPowMapIso (e ≪≫ e') n = tensorZPowMapIso e n ≪≫ tensorZPowMapIso e' n := by
  cases n <;> apply Iso.ext <;> simp [TauCeti.tensorPowMap_comp]

/-- Integer tensor powers preserve inverse isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_symm {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℤ) :
    tensorZPowMapIso e.symm n = (tensorZPowMapIso e n).symm := by
  apply Iso.ext
  apply (cancel_mono (tensorZPowMapIso e n).hom).mp
  rw [← Iso.trans_hom, ← tensorZPowMapIso_trans, Iso.symm_self_id, tensorZPowMapIso_refl]
  simp

/-- Multiplication by {lean}`L` increases its integer tensor exponent by one. On negative powers
this cancels one factor of the dual by evaluation. -/
def tensorZPowSuccIso (L : InvertibleSheaf X) :
    (n : ℤ) → L ⊗ L.tensorZPow n ≅ L.tensorZPow (n + 1)
  | (n : ℕ) => Iso.refl _
  | Int.negSucc n =>
    (α_ L L.dual (TauCeti.tensorPow L.dual n)).symm ≪≫
      whiskerRightIso
        ((tensorProductIsoTensor L L.dual).symm ≪≫ tensorDualIso L ≪≫
          trivialIsoTensorUnit X) _ ≪≫
      λ_ _ ≪≫ eqToIso (tensorZPow_neg_natCast L n).symm ≪≫
        eqToIso (congrArg L.tensorZPow (by omega))

/-- On nonnegative powers, the successor comparison is the identity. -/
@[simp]
theorem tensorZPowSuccIso_natCast (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowSuccIso L (n : ℤ) = Iso.refl _ := (rfl)

/-- On negative powers, the successor comparison evaluates the first dual factor. -/
theorem tensorZPowSuccIso_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowSuccIso L (Int.negSucc n) =
      (α_ L L.dual (TauCeti.tensorPow L.dual n)).symm ≪≫
        whiskerRightIso
          ((tensorProductIsoTensor L L.dual).symm ≪≫ tensorDualIso L ≪≫
            trivialIsoTensorUnit X) _ ≪≫
        λ_ _ ≪≫ eqToIso (tensorZPow_neg_natCast L n).symm ≪≫
          eqToIso (congrArg L.tensorZPow (by omega)) := (rfl)

/-- Multiplication by the dual decreases the integer tensor exponent by one. On positive powers
this cancels one factor of {lean}`L` by evaluation after exchanging the two factors. -/
def tensorZPowPredIso (L : InvertibleSheaf X) :
    (n : ℤ) → L.dual ⊗ L.tensorZPow n ≅ L.tensorZPow (n - 1)
  | (0 : ℕ) => Iso.refl _
  | ((n + 1 : ℕ) : ℤ) =>
    (α_ L.dual L (TauCeti.tensorPow L n)).symm ≪≫
      whiskerRightIso
        (β_ L.dual L ≪≫ (tensorProductIsoTensor L L.dual).symm ≪≫ tensorDualIso L ≪≫
          trivialIsoTensorUnit X) _ ≪≫
      λ_ _ ≪≫ eqToIso (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])
  | Int.negSucc n => Iso.refl _

/-- At exponent zero, the predecessor comparison is the identity. -/
@[simp]
theorem tensorZPowPredIso_zero (L : InvertibleSheaf X) :
    tensorZPowPredIso L 0 = Iso.refl _ := (rfl)

/-- On positive powers, the predecessor comparison exchanges and evaluates the first factors. -/
theorem tensorZPowPredIso_natCast_add_one (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowPredIso L ((n + 1 : ℕ) : ℤ) =
      (α_ L.dual L (TauCeti.tensorPow L n)).symm ≪≫
        whiskerRightIso
          (β_ L.dual L ≪≫ (tensorProductIsoTensor L L.dual).symm ≪≫ tensorDualIso L ≪≫
            trivialIsoTensorUnit X) _ ≪≫
        λ_ _ ≪≫ eqToIso (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]) := (rfl)

/-- On negative powers, the predecessor comparison is the identity. -/
@[simp]
theorem tensorZPowPredIso_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowPredIso L (Int.negSucc n) = Iso.refl _ := (rfl)

/-- The addition comparison $`L^m \otimes L^n \cong L^{m + n}` for integer tensor powers. It is
built from associators, unitors and evaluation against the internal-Hom dual by induction on
{lean}`m`, using {name}`tensorZPowSuccIso` and {name}`tensorZPowPredIso` to cross exponent zero. -/
def tensorZPowAddIso (L : InvertibleSheaf X) (m n : ℤ) :
    L.tensorZPow m ⊗ L.tensorZPow n ≅ L.tensorZPow (m + n) := by
  refine Int.inductionOn' m 0 ?_ (fun m _ ih ↦ ?_) (fun m _ ih ↦ ?_)
  · exact λ_ _ ≪≫ eqToIso (congrArg L.tensorZPow (zero_add n).symm)
  · exact whiskerRightIso (tensorZPowSuccIso L m).symm _ ≪≫
      α_ L (L.tensorZPow m) (L.tensorZPow n) ≪≫ whiskerLeftIso L ih ≪≫
        tensorZPowSuccIso L (m + n) ≪≫ eqToIso (congrArg L.tensorZPow (by omega))
  · exact whiskerRightIso (tensorZPowPredIso L m).symm _ ≪≫
      α_ L.dual (L.tensorZPow m) (L.tensorZPow n) ≪≫ whiskerLeftIso L.dual ih ≪≫
        tensorZPowPredIso L (m + n) ≪≫ eqToIso (congrArg L.tensorZPow (by omega))

/-- The addition comparison at exponent zero on the left is the left unitor. -/
@[simp]
theorem tensorZPowAddIso_zero_left (L : InvertibleSheaf X) (n : ℤ) :
    tensorZPowAddIso L 0 n = λ_ (L.tensorZPow n) ≪≫
      eqToIso (congrArg L.tensorZPow (zero_add n).symm) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_self

/-- The upward recursion for the addition comparison at a nonnegative first exponent. -/
theorem tensorZPowAddIso_natCast_add_one (L : InvertibleSheaf X) (m : ℕ) (n : ℤ) :
    tensorZPowAddIso L ((m : ℤ) + 1) n =
      whiskerRightIso (tensorZPowSuccIso L (m : ℤ)).symm _ ≪≫
        α_ L (L.tensorZPow (m : ℤ)) (L.tensorZPow n) ≪≫
          whiskerLeftIso L (tensorZPowAddIso L (m : ℤ) n) ≪≫
            tensorZPowSuccIso L ((m : ℤ) + n) ≪≫
              eqToIso (congrArg L.tensorZPow (by omega)) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_add_one (Int.natCast_nonneg m)

/-- The downward recursion for the addition comparison at a nonpositive first exponent. -/
theorem tensorZPowAddIso_neg_natCast_sub_one (L : InvertibleSheaf X) (m : ℕ) (n : ℤ) :
    tensorZPowAddIso L (-(m : ℤ) - 1) n =
      whiskerRightIso (tensorZPowPredIso L (-(m : ℤ))).symm _ ≪≫
        α_ L.dual (L.tensorZPow (-(m : ℤ))) (L.tensorZPow n) ≪≫
          whiskerLeftIso L.dual (tensorZPowAddIso L (-(m : ℤ)) n) ≪≫
            tensorZPowPredIso L (-(m : ℤ) + n) ≪≫
              eqToIso (congrArg L.tensorZPow (by omega)) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_sub_one (neg_nonpos.mpr (Int.natCast_nonneg m))

/-- Pullback commutes with integer tensor powers. On negative powers this is the natural-power
comparison followed by the tensor power of the internal-Hom dual pullback comparison. -/
def pullbackTensorZPowIso (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (n : ℤ) → (pullback f).obj (L.tensorZPow n) ≅ ((pullback f).obj L).tensorZPow n
  | (n : ℕ) => (pullback f).mapTensorPowIso L n
  | Int.negSucc n =>
    (pullback f).mapTensorPowIso L.dual (n + 1) ≪≫
      TauCeti.tensorPowMapIso (pullbackDualIso f L) (n + 1)

/-- At a nonnegative exponent, the pullback comparison is the natural-power comparison. -/
@[simp]
theorem pullbackTensorZPowIso_natCast (f : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    pullbackTensorZPowIso f L (n : ℤ) = (pullback f).mapTensorPowIso L n := (rfl)

/-- At a negative exponent, the pullback comparison uses pullback of the dual. -/
@[simp]
theorem pullbackTensorZPowIso_negSucc (f : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    pullbackTensorZPowIso f L (Int.negSucc n) =
      (pullback f).mapTensorPowIso L.dual (n + 1) ≪≫
        TauCeti.tensorPowMapIso (pullbackDualIso f L) (n + 1) := (rfl)

end

end InvertibleSheaf

namespace LineBundleClass

/-- Integer tensor powers of line bundles represent the integer powers in the Picard group. -/
@[simp]
theorem mk_tensorZPow (L : InvertibleSheaf X) (n : ℤ) :
    mk (L.tensorZPow n) = mk L ^ n := by
  cases n with
  | ofNat n => exact mk_tensorPow L n
  | negSucc n =>
    rw [InvertibleSheaf.tensorZPow_negSucc, mk_tensorPow, ← inv_mk, inv_pow, zpow_negSucc]

end LineBundleClass

end AlgebraicGeometry

end TauCeti
