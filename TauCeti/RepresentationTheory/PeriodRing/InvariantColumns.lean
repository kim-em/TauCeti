/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.LinearAlgebra.TensorProduct.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices with invariant columns for representations over period rings

For a representation $`\rho` of a monoid $`G` on a module $`T` with finite basis
$`e : \operatorname{Basis}(\iota, R, T)` over a commutative semiring $`R`, a matrix
$`M : \operatorname{Matrix}(\iota, \kappa, B)` over an $`R`-algebra $`B` with a $`G`-action has
*invariant columns* ({forward}`Representation.HasInvariantColumns`) when
$`\operatorname{map}(\operatorname{toMatrix}(e, e, \rho(g)), \operatorname{algebraMap}(R, B)) \cdot \operatorname{map}(M, g \cdot) = M`
for every $`g : G`.

Geometrically, when $`B` is a commutative semiring with a {name}`MulSemiringAction` of $`G` on $`B`
commuting with $`R` ({name}`SMulCommClass` for $`G`, $`R` and $`B`), this matrix equation means that
the columns $`\sum_i M_{ij} \cdot (1 \otimes e_i)` in $`B \otimes_{R} T` are fixed by the diagonal
$`G`-action $`g \otimes \rho g`, implemented as $`g \otimes \rho(g)`
({forward}`Representation.hasInvariantColumns_iff_tensorProduct_map`), which agrees directly with
{name}`Representation.periodAction` in {module}`TauCeti.RepresentationTheory.PeriodRing.Admissible`
({name}`Representation.periodAction_apply`,
{forward}`Representation.hasInvariantColumns_iff_mem_periodInvariants`). Thus an invertible matrix
$`M : \operatorname{GL} \iota B` with invariant columns is a period matrix expressing a $`B`-basis
of $`G`-invariant vectors of $`B \otimes_{R} T` in the base-changed basis
{name}`Module.Basis.baseChange` of $`e` to $`B`; its existence is equivalent to having such a
$`B`-basis of invariants and, when $`B` is a commutative ring and the $`E`-module of period
invariants is free, holds in particular whenever $`\rho` is $`B`-admissible (bijectivity of
{name}`Representation.periodComparison` of $`\rho` for $`B` and $`E`). Given an invertible period
matrix $`M`, the equivariance of an $`R`-linear functional $`f` from $`T` to $`B` reduces to
$`G`-invariance of its frame-coordinate row $`(f \circ e) \cdot M`, and the rows of $`M^{-1}` yield
a dual frame of $`G`-equivariant functionals.

## Main definitions and results

* {forward}`Representation.HasInvariantColumns`, {forward}`Representation.hasInvariantColumns_iff`:
  the invariant-columns predicate $`(\rho(g)) \cdot (g \cdot M) = M` and its characterization.
* {forward}`Representation.HasInvariantColumns.map`,
  {forward}`Representation.HasInvariantColumns.mul_right`: stability under $`G`-equivariant
  $`R`-algebra homomorphisms and right multiplication by $`G`-fixed matrices.
* {forward}`Representation.baseChange_equivFun_tensorProduct_map_sum_smul` and
  {forward}`Representation.hasInvariantColumns_iff_tensorProduct_map`: coordinate action of
  $`g \otimes \rho g` on columns $`\sum_i M_{ij} \cdot (1 \otimes e_i)` and the resulting
  equivalence with {forward (full := Representation.HasInvariantColumns)}`HasInvariantColumns`.
* {forward}`Representation.exists_gl_hasInvariantColumns_of_basis`,
  {forward}`Representation.HasInvariantColumns.exists_invariant_basis`: equivalence between
  invertible invariant-column matrices $`M : \operatorname{GL} \iota B` and $`B`-bases $`u` of
  $`G`-invariant vectors of $`B \otimes_{R} T` satisfying
  $`u_j = \sum_i M_{ij} \cdot (1 \otimes e_i)`.
* {forward}`Representation.forall_apply_eq_smul_iff_vecMul_eq`,
  {forward}`Representation.HasInvariantColumns.forall_apply_eq_smul_iff`,
  {forward}`Representation.HasInvariantColumns.constr_inv_apply_smul`: equivariance of functionals
  $`R`-linear maps from $`T` to $`B` via frame coordinates $`(f \circ e) \cdot M`, and
  $`G`-equivariance of the dual-frame functionals defined by rows of $`M^{-1}`.
* {forward}`Representation.hasInvariantColumns_iff_mem_periodInvariants`,
  {forward}`Representation.exists_gl_hasInvariantColumns_of_periodComparison_bijective`: link to
  {name}`Representation.periodAction` and {name}`Representation.periodInvariants`, and, over a
  commutative ring $`B`, existence of an invertible period matrix with its invariant $`B`-basis
  whenever $`\rho` is $`B`-admissible and its $`E`-module of period invariants is free.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994), 113–184.
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Section 5.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean][PeriodMatrixBasis] (the source's
invariant-columns predicate, the source's existence lemma for crystalline representations, the
source's Frobenius-twist lemma) and [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem] (the
source's equivariance criterion via basis values, the source's membership criterion for forms, and
the inverse-row functional construction in the source's auxiliary lemma on crystalline forms).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodMatrixBasis]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
-/

public section

open Module TensorProduct
open scoped TensorProduct Matrix

namespace Representation

section Basic

variable {R G T ι : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid T] [Module R T]
  [Fintype ι] [DecidableEq ι]

/-- A matrix {lean}`M : Matrix ι κ B` has *invariant columns* for {lean}`ρ` in a finite basis
{lean}`e : Basis ι R T` if
$`\operatorname{map}(\operatorname{toMatrix}(e, e, \rho(g)), \operatorname{algebraMap}(R, B)) \cdot \operatorname{map}(M, g \cdot) = M`
for every $`g : G`.

Equivalently, when {lean}`B` is a commutative semiring with a {lean}`MulSemiringAction G B`
satisfying {lean}`SMulCommClass G R B`, the columns $`\sum_i M_{ij} \cdot (1 \otimes e_i)` are fixed
by the map {name}`TensorProduct.map` of {name}`MulSemiringAction.toAlgHom` for $`R`, $`B`, $`g` (as
a linear map, {name}`AlgHom.toLinearMap`) and $`\rho(g)` on $`B \otimes_{R} T`
({forward}`hasInvariantColumns_iff_tensorProduct_map`), which agrees with
{name}`Representation.periodAction` ({name}`periodAction_apply`,
{forward}`hasInvariantColumns_iff_mem_periodInvariants`). Thus an invertible {lean}`M : GL ι B` is a
period matrix for a {lean}`B`-basis of {lean}`G`-invariant vectors (existing in particular over a
commutative ring {lean}`B` for any {lean}`B`-admissible representation whose $`E`-module of period
invariants is free, via {name}`Representation.periodComparison`) and yields a dual frame of
{lean}`G`-equivariant functionals. -/
def HasInvariantColumns (ρ : Representation R G T) (e : Basis ι R T)
    {κ B : Type*} [Semiring B] [Algebra R B] [SMul G B] (M : Matrix ι κ B) : Prop :=
  ∀ g : G, (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M

/-- {lean}`M` has invariant columns for $`(\rho, e)` iff
$`\operatorname{map}(\operatorname{toMatrix}(e, e, \rho(g)), \operatorname{algebraMap}(R, B)) \cdot \operatorname{map}(M, g \cdot) = M`
for every $`g : G`. -/
theorem hasInvariantColumns_iff {ρ : Representation R G T} {e : Basis ι R T}
    {κ B : Type*} [Semiring B] [Algebra R B] [SMul G B] {M : Matrix ι κ B} :
    ρ.HasInvariantColumns e M ↔
      ∀ g : G, (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·) = M :=
  Iff.rfl

/-- An {lean}`R`-algebra homomorphism commuting with the {lean}`G`-action preserves
{name}`HasInvariantColumns`. -/
theorem HasInvariantColumns.map {ρ : Representation R G T} {e : Basis ι R T}
    {κ B B' : Type*} [Semiring B] [Algebra R B] [SMul G B]
    [Semiring B'] [Algebra R B'] [SMul G B'] {M : Matrix ι κ B}
    (hM : ρ.HasInvariantColumns e M) (φ : B →ₐ[R] B')
    (hφ : ∀ (g : G) (b : B), φ (g • b) = g • φ b) :
    ρ.HasInvariantColumns e (M.map φ) := fun g ↦ by
  have h := congrArg (Matrix.map · φ) (hM g)
  rw [Matrix.map_mul (f := φ)] at h
  simpa only [Matrix.map_map, Function.comp_def, AlgHom.commutes, hφ] using h

/-- Right multiplication by a {lean}`G`-fixed matrix preserves {name}`HasInvariantColumns`. -/
theorem HasInvariantColumns.mul_right {ρ : Representation R G T} {e : Basis ι R T}
    {κ μ B : Type*} [Fintype κ] [Semiring B] [Algebra R B] [MulSemiringAction G B]
    {M : Matrix ι κ B} {Y : Matrix κ μ B}
    (hM : ρ.HasInvariantColumns e M) (hY : ∀ g : G, Y.map (g • ·) = Y) :
    ρ.HasInvariantColumns e (M * Y) := fun g ↦ by
  have hmul : (M * Y).map (g • ·) = M.map (g • ·) * Y.map (g • ·) := by
    have hg : ⇑(MulSemiringAction.toRingHom G B g) = (g • ·) :=
      funext (MulSemiringAction.toRingHom_apply G B g)
    rw [← hg, Matrix.map_mul (f := MulSemiringAction.toRingHom G B g)]
  rw [hmul, hY g, ← Matrix.mul_assoc, hM g]

end Basic

section Action

variable {R G T ι B : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid T] [Module R T]
  [Fintype ι] [DecidableEq ι] [CommSemiring B] [Algebra R B] [MulSemiringAction G B]
  [SMulCommClass G R B]

/-- Applying $`g \otimes \rho g` to the {lean}`j`-th column $`\sum_i M_{ij} \cdot (1 \otimes e_i)`
produces the {lean}`j`-th column of
{lean}`(LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·)` in
{lean}`e.baseChange B`. -/
theorem baseChange_equivFun_tensorProduct_map_sum_smul {κ : Type*} (ρ : Representation R G T)
    (e : Basis ι R T) (M : Matrix ι κ B) (g : G) (j : κ) :
    (e.baseChange B).equivFun
        (TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
          (∑ i, M i j • ((1 : B) ⊗ₜ[R] e i))) =
      fun k ↦ ((LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * M.map (g • ·)) k j := by
  rw [e.baseChange_equivFun_map, e.baseChange_equivFun_sum_smul]
  ext k
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, MulSemiringAction.toAlgHom_apply]

/-- {lean}`M` has invariant columns for $`(\rho, e)` iff each column vector
$`\sum_i M_{ij} \cdot (1 \otimes e_i)` in $`B \otimes_{R} T` is fixed by $`g \otimes \rho g`. -/
theorem hasInvariantColumns_iff_tensorProduct_map {κ : Type*} (ρ : Representation R G T)
    (e : Basis ι R T) (M : Matrix ι κ B) :
    ρ.HasInvariantColumns e M ↔
      ∀ (g : G) (j : κ),
        TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g)
          (∑ i, M i j • ((1 : B) ⊗ₜ[R] e i)) = ∑ i, M i j • ((1 : B) ⊗ₜ[R] e i) := by
  simp_rw [hasInvariantColumns_iff, ← (e.baseChange B).equivFun.injective.eq_iff,
    baseChange_equivFun_tensorProduct_map_sum_smul, e.baseChange_equivFun_sum_smul, funext_iff]
  exact ⟨fun h g j k ↦ congrFun₂ (h g) k j, fun h g ↦ Matrix.ext fun k j ↦ h g j k⟩

/-- A {lean}`B`-basis {lean}`u` of {lean}`G`-invariant vectors of $`B \otimes_{R} T` indexed by
{lean}`ι` yields $`M : \operatorname{GL} \iota B` with invariant columns representing {lean}`u` in
{lean}`e.baseChange B`. -/
theorem exists_gl_hasInvariantColumns_of_basis (ρ : Representation R G T) (e : Basis ι R T)
    (u : Basis ι B (B ⊗[R] T))
    (hu : ∀ (g : G) (j : ι),
      TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g) (u j) = u j) :
    ∃ M : Matrix.GeneralLinearGroup ι B,
      ρ.HasInvariantColumns e M.val ∧ ∀ j : ι, ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) = u j := by
  -- `Basis.invertibleToMatrix` requires `CommRing`; here `B` is only a `CommSemiring`.
  let M : Matrix.GeneralLinearGroup ι B :=
    ⟨(e.baseChange B).toMatrix u, u.toMatrix (e.baseChange B),
      (e.baseChange B).toMatrix_mul_toMatrix_flip u,
      u.toMatrix_mul_toMatrix_flip (e.baseChange B)⟩
  have hvec (j : ι) : ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) = u j := by
    simpa only [M, Basis.baseChange_apply] using (e.baseChange B).sum_toMatrix_smul_self u j
  refine ⟨M, (hasInvariantColumns_iff_tensorProduct_map ρ e _).mpr fun g j ↦ ?_, hvec⟩
  rw [hvec]
  exact hu g j

/-- Conversely, {lean}`M : GL ι B` with invariant columns yields a {lean}`B`-basis $`u` of
{lean}`G`-invariant vectors whose elements are the columns $`\sum_i M_{ij} \cdot (1 \otimes e_i)`.
-/
theorem HasInvariantColumns.exists_invariant_basis {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix.GeneralLinearGroup ι B} (hM : ρ.HasInvariantColumns e M.val) :
    ∃ u : Basis ι B (B ⊗[R] T),
      (∀ j : ι, u j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i)) ∧
      ∀ (g : G) (j : ι),
        TensorProduct.map (MulSemiringAction.toAlgHom R B g).toLinearMap (ρ g) (u j) = u j := by
  let eB : Basis ι B (B ⊗[R] T) := e.baseChange B
  let L : (B ⊗[R] T) ≃ₗ[B] (B ⊗[R] T) :=
    Matrix.toLinOfInv eB eB (Units.mul_inv M) (Units.inv_mul M)
  have hcol (j : ι) : eB.map L j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[R] e i) := by
    rw [Basis.map_apply]
    simpa only [L, Matrix.toLinOfInv_apply, eB, Basis.baseChange_apply] using
      Matrix.toLin_self eB eB M.val j
  refine ⟨eB.map L, hcol, fun g j ↦ ?_⟩
  rw [hcol]
  exact (hasInvariantColumns_iff_tensorProduct_map ρ e M.val).mp hM g j

/-- For a unit matrix {lean}`A` with $`(\rho(g)) \cdot (g \cdot A) = A`, two functionals $`f, f'`,
$`R`-linear maps from $`T` to $`B`, satisfy $`f'(\rho(g)(t)) = g \cdot f(t)` for all $`t` iff
{lean}`(f' ∘ e) ᵥ* A = g • ((f ∘ e) ᵥ* A)`. -/
theorem forall_apply_eq_smul_iff_vecMul_eq (ρ : Representation R G T) (e : Basis ι R T)
    (g : G) {A : Matrix ι ι B} (hA : IsUnit A)
    (hcol : (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B) * A.map (g • ·) = A)
    (f f' : T →ₗ[R] B) :
    (∀ t : T, f' (ρ g t) = g • f t) ↔ (f' ∘ e) ᵥ* A = g • ((f ∘ e) ᵥ* A) := by
  set P := (LinearMap.toMatrix e e (ρ g)).map (algebraMap R B)
  set gA := A.map (g • ·)
  have hleft : (f' ∘ e) ᵥ* A = ((f' ∘ e) ᵥ* P) ᵥ* gA := by rw [Matrix.vecMul_vecMul, hcol]
  have hvec : (g • ·) ∘ (f ∘ e) = g • (f ∘ e) :=
    funext fun i ↦ by rw [Function.comp_apply, Pi.smul_apply]
  have hg : ⇑(MulSemiringAction.toRingHom G B g) = (g • ·) :=
    funext (MulSemiringAction.toRingHom_apply G B g)
  have hright : g • ((f ∘ e) ᵥ* A) = (g • (f ∘ e)) ᵥ* gA := by
    ext l
    simpa only [Pi.smul_apply, hg, hvec, gA] using
      (MulSemiringAction.toRingHom G B g).map_vecMul A (f ∘ e) l
  have hunit : IsUnit gA := by
    simpa only [RingHom.mapMatrix_apply, hg, gA] using
      hA.map (MulSemiringAction.toRingHom G B g).mapMatrix
  have hentry (l : ι) : ((f' ∘ e) ᵥ* P) l = f' (ρ g (e l)) := by
    have hsum : ρ g (e l) = ∑ i, LinearMap.toMatrix e e (ρ g) i l • e i := by
      simpa only [LinearMap.toMatrix_apply] using (e.sum_repr (ρ g (e l))).symm
    rw [hsum, map_sum]
    simp only [Matrix.vecMul, dotProduct, Function.comp_apply, P, Matrix.map_apply,
      LinearMap.map_smul, Algebra.smul_def, mul_comm]
  rw [hleft, hright, (Matrix.vecMul_injective_of_isUnit hunit).eq_iff, funext_iff]
  simp only [hentry, Pi.smul_apply, Function.comp_apply]
  refine ⟨fun h l ↦ h (e l), fun h t ↦ ?_⟩
  have heq : f' ∘ₗ ρ g = (MulSemiringAction.toAlgHom R B g).toLinearMap ∘ₗ f :=
    e.ext fun l ↦ by
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        MulSemiringAction.toAlgHom_apply] using h l
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply] using LinearMap.congr_fun heq t

/-- For a unit matrix {lean}`M` with invariant columns, {lean}`f : T →ₗ[R] B` is
{lean}`G`-equivariant iff its frame-coordinate row {lean}`(f ∘ e) ᵥ* M` is fixed by every $`g : G`.
-/
theorem HasInvariantColumns.forall_apply_eq_smul_iff {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix ι ι B} (hM : ρ.HasInvariantColumns e M) (hM_unit : IsUnit M) (f : T →ₗ[R] B) :
    (∀ (g : G) (t : T), f (ρ g t) = g • f t) ↔ ∀ g : G, g • ((f ∘ e) ᵥ* M) = (f ∘ e) ᵥ* M :=
  forall_congr' fun g ↦ (forall_apply_eq_smul_iff_vecMul_eq ρ e g hM_unit (hM g) f f).trans eq_comm

/-- For {lean}`M : GL ι B` with invariant columns and $`\nu : \iota`, the dual-frame functional
{lean}`e.constr R (M⁻¹.val ν)` is {lean}`G`-equivariant. -/
theorem HasInvariantColumns.constr_inv_apply_smul {ρ : Representation R G T} {e : Basis ι R T}
    {M : Matrix.GeneralLinearGroup ι B} (hM : ρ.HasInvariantColumns e M.val) (ν : ι) (g : G)
    (t : T) :
    e.constr R (M⁻¹.val ν) (ρ g t) = g • e.constr R (M⁻¹.val ν) t := by
  refine (hM.forall_apply_eq_smul_iff M.isUnit _).mpr (fun g' ↦ ?_) g t
  have hsingle : (e.constr R (M⁻¹.val ν) ∘ e) ᵥ* M.val = Pi.single ν 1 := by
    have hcomp : (e.constr R (M⁻¹.val ν) ∘ e) = M⁻¹.val ν :=
      funext (e.constr_basis R (M⁻¹.val ν))
    rw [hcomp, ← Matrix.mul_apply_eq_vecMul, Units.inv_mul]
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hsingle]
  ext l
  by_cases hl : l = ν <;> simp [hl]

end Action

/-- {lean}`M : Matrix ι κ B` has invariant columns for $`(\rho, e)` iff each column
$`\sum_i M_{ij} \cdot (1 \otimes e_i)` lies in {lean}`ρ.periodInvariants B E`. -/
theorem hasInvariantColumns_iff_mem_periodInvariants {F E G V ι κ B : Type*} [CommSemiring F]
    [CommSemiring E] [Monoid G] [AddCommMonoid V] [Module F V] [Fintype ι] [DecidableEq ι]
    [CommSemiring B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [Algebra E B]
    [SMulCommClass G E B] (ρ : Representation F G V) (e : Basis ι F V) (M : Matrix ι κ B) :
    ρ.HasInvariantColumns e M ↔
      ∀ j : κ, ∑ i, M i j • ((1 : B) ⊗ₜ[F] e i) ∈ ρ.periodInvariants B E := by
  rw [hasInvariantColumns_iff_tensorProduct_map]
  simp only [mem_periodInvariants_iff, periodAction_apply]
  exact forall_comm

/-- A {lean}`B`-admissible representation ({lean}`Function.Bijective (ρ.periodComparison B E)`) with
finite basis {lean}`e : Basis ι F V` and free {lean}`E`-module of invariants
{lean}`ρ.periodInvariants B E` admits an invertible matrix $`M : \operatorname{GL} \iota B` with
invariant columns together with the {lean}`B`-basis $`u` of {lean}`ρ.periodInvariants B E`-elements
that its columns represent. -/
theorem exists_gl_hasInvariantColumns_of_periodComparison_bijective
    {F E G V ι B : Type*} [CommSemiring F] [CommSemiring E] [Monoid G] [AddCommMonoid V]
    [Module F V] [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [Algebra E B] [SMulCommClass G E B]
    {ρ : Representation F G V} [Module.Free E (ρ.periodInvariants B E)] (e : Basis ι F V)
    (hbij : Function.Bijective (ρ.periodComparison B E)) :
    ∃ (M : Matrix.GeneralLinearGroup ι B) (u : Basis ι B (B ⊗[F] V)),
      ρ.HasInvariantColumns e M.val ∧
      (∀ j : ι, u j = ∑ i, M.val i j • ((1 : B) ⊗ₜ[F] e i)) ∧
      ∀ j : ι, u j ∈ ρ.periodInvariants B E := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · refine ⟨1, e.baseChange B, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ (mem_periodInvariants_iff ρ).mpr fun _ ↦
        Subsingleton.elim _ _⟩
  let bD := Module.Free.chooseBasis E (ρ.periodInvariants B E)
  let u₀ := (bD.baseChange B).map (LinearEquiv.ofBijective (ρ.periodComparison B E) hbij)
  let u : Basis ι B (B ⊗[F] V) := u₀.reindex (u₀.indexEquiv (e.baseChange B))
  have hu_mem (j : ι) : u j ∈ ρ.periodInvariants B E := by
    have huj : u j = (bD ((u₀.indexEquiv (e.baseChange B)).symm j) : B ⊗[F] V) := by
      simp [u, u₀, Basis.reindex_apply, Basis.map_apply, Basis.baseChange_apply,
        LinearEquiv.ofBijective_apply]
    rw [huj]
    exact (bD ((u₀.indexEquiv (e.baseChange B)).symm j)).property
  obtain ⟨M, hM, hvec⟩ := exists_gl_hasInvariantColumns_of_basis ρ e u fun g j ↦ by
    rw [← periodAction_apply]
    exact (mem_periodInvariants_iff ρ).mp (hu_mem j) g
  exact ⟨M, u, hM, fun j ↦ (hvec j).symm, hu_mem⟩

end Representation
