/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CharacterLattice
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The character–cocharacter perfect pairing of a split torus

{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter` builds, for the diagonalizable group $`D(M)`,
the $`\mathbb{Z}`-valued character–cocharacter pairing
{forward_lean (ns := TauCeti)}`DiagonalizableGroup.pairing m ψ = (ψ m).toAdd`, whose value is
the exponent of the power endomorphism of $`\mathbb{G}_m` that realizes it on points
({name (full := TauCeti.DiagonalizableGroup.charPoints_comp_cocharPoints)}`charPoints_comp_cocharPoints`),
and computes it in the rank-$`1` case $`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))`
as multiplication of integers
({name (full := TauCeti.DiagonalizableGroup.pairing_ofAdd)}`pairing_ofAdd`). This file does the
arbitrary-rank case, the *split torus*
$`T = D(\operatorname{Multiplicative}(\sigma \to_0 \mathbb{Z}))` of
{module}`TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic`, whose character lattice is
$`X^*(T) = \sigma \to_0 \mathbb{Z}` (the free $`\mathbb{Z}`-module on $`\sigma`).

* The *cocharacter lattice* $`X_*(T)` is identified with $`\sigma \to \mathbb{Z}` by
  {forward (full := TauCeti.SplitTorus.cocharEquiv)}`SplitTorus.cocharEquiv`, reading a cocharacter
  $`\psi` of type {forward_lean}`Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ` off on the standard
  generators; this is {name}`TauCeti.freeAbelianCharEquiv` composed with
  {name}`Multiplicative.toAdd`.
* The *pairing is the dot product*:
  {forward (full := TauCeti.SplitTorus.pairing_ofAdd_eq)}`SplitTorus.pairing_ofAdd_eq` computes
  $`\langle\operatorname{ofAdd}(m), \psi\rangle = \sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`,
  so that $`X^*(T) \times X_*(T) \to \mathbb{Z}` is the canonical evaluation pairing between
  {forward_lean}`σ →₀ ℤ` and $`\sigma \to \mathbb{Z}`. It is realized on the group as the
  corresponding power endomorphism of $`\mathbb{G}_m`
  ({forward (full := TauCeti.SplitTorus.charPoints_comp_cocharPoints_ofAdd)}`SplitTorus.charPoints_comp_cocharPoints_ofAdd`).
* The pairing is *non-degenerate* in each slot for arbitrary $`\sigma`:
  {forward (full := TauCeti.SplitTorus.eq_zero_of_forall_pairing_eq_zero)}`SplitTorus.eq_zero_of_forall_pairing_eq_zero`
  and
  {forward (full := TauCeti.SplitTorus.eq_one_of_forall_pairing_eq_zero)}`SplitTorus.eq_one_of_forall_pairing_eq_zero`
  — a character pairing to $`0` against every cocharacter is trivial, and vice versa.
* For a *finite-rank* split torus ({forward_lean}`Finite σ`) the pairing is genuinely *perfect*:
  {forward (full := TauCeti.SplitTorus.instIsPerfPair)}`SplitTorus.instIsPerfPair` gives Mathlib's
  {name}`LinearMap.IsPerfPair` for the dot-product bilinear map
  {forward (full := TauCeti.SplitTorus.dotPairing)}`SplitTorus.dotPairing`, i.e. both induced maps
  to the $`\mathbb{Z}`-duals are isomorphisms. Transported along the bundled identification
  {forward (full := TauCeti.SplitTorus.cocharAddEquiv)}`SplitTorus.cocharAddEquiv` of the
  cocharacter lattice with $`\sigma \to \mathbb{Z}`, this is
  {forward (full := TauCeti.SplitTorus.latticePairing)}`SplitTorus.latticePairing`, the perfect
  pairing between the genuine character lattice $`X^*(T) = \sigma \to_0 \mathbb{Z}` and cocharacter
  lattice $`X_*(T) =` {forward_lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`. We
  prove perfectness only in finite rank, the case relevant to root data.
* For a finite-rank split torus over a field $`k`, the pairing agrees with the geometric
  character–cocharacter pairing of
  {forward_lean (ns := TauCeti.SplitTorus)}`MultiplicativeTypeCommHopfAlgCat`:
  {forward (full := TauCeti.SplitTorus.toTorusCommHopfAlgCat)}`SplitTorus.toTorusCommHopfAlgCat` and
  {forward (full := TauCeti.SplitTorus.toMultiplicativeTypeCommHopfAlgCat)}`SplitTorus.toMultiplicativeTypeCommHopfAlgCat`
  bundle the coordinate Hopf algebra of the standard split torus in
  $`\operatorname{TorusCommHopfAlgCat}(k)` and $`\operatorname{MultiplicativeTypeCommHopfAlgCat}(k)`
  (the categories of torus and multiplicative-type coordinate Hopf algebras),
  {forward (full := TauCeti.SplitTorus.cocharacterLatticeEquiv)}`SplitTorus.cocharacterLatticeEquiv`
  identifies its geometric cocharacter lattice with the lattice of genuine cocharacters (through the
  coordinate form
  {forward (full := TauCeti.SplitTorus.cocharacterLatticeCoordEquiv)}`SplitTorus.cocharacterLatticeCoordEquiv`),
  and
  {forward (full := TauCeti.SplitTorus.characterCocharacterPairing_eq_latticePairing)}`SplitTorus.characterCocharacterPairing_eq_latticePairing`
  compares the geometric pairing with
  {forward (full := TauCeti.SplitTorus.latticePairing)}`latticePairing` along
  {name (full := TauCeti.SplitTorus.characterLatticeEquiv)}`SplitTorus.characterLatticeEquiv` and
  {forward (full := TauCeti.SplitTorus.cocharacterLatticeEquiv)}`SplitTorus.cocharacterLatticeEquiv`.
  The absolute Galois group acts trivially on this cocharacter lattice
  ({forward (full := TauCeti.SplitTorus.cocharacterGaloisRepresentation_apply_eq_self)}`SplitTorus.cocharacterGaloisRepresentation_apply_eq_self`).

This extends the rank-$`1` pairing of
{name (full := TauCeti.DiagonalizableGroup.pairing_ofAdd)}`DiagonalizableGroup.pairing_ofAdd` to the
finite-rank split torus.

## Main declarations

* {forward}`TauCeti.SplitTorus.cocharEquiv`: the identification of the cocharacter lattice $`X_*(T)`
  of the rank-$`\sigma` split torus with $`\sigma \to \mathbb{Z}`, and
  {forward}`TauCeti.SplitTorus.cocharAddEquiv` its bundled additive form
  {forward_lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃+ (σ → ℤ)`.
* {forward}`TauCeti.SplitTorus.pairing_ofAdd_eq`: the character–cocharacter pairing is the dot
  product
  $`\langle\operatorname{ofAdd}(m), \psi\rangle = \sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`;
  in finite rank, the pairing with the cocharacter of coordinates $`c` is $`\sum_i m_i c_i`
  ({forward}`TauCeti.SplitTorus.pairing_ofAdd_cocharEquiv_symm`).
* {forward}`TauCeti.SplitTorus.charPoints_comp_cocharPoints_ofAdd`: the dot-product pairing is
  realized on points as the corresponding power endomorphism of $`\mathbb{G}_m`.
* {forward}`TauCeti.SplitTorus.eq_zero_of_forall_pairing_eq_zero`,
  {forward}`TauCeti.SplitTorus.eq_one_of_forall_pairing_eq_zero`: the pairing is non-degenerate in
  each slot, for arbitrary $`\sigma`.
* {forward}`TauCeti.SplitTorus.dotPairing`: the pairing as a $`\mathbb{Z}`-bilinear map between
  $`X^*(T) = \sigma \to_0 \mathbb{Z}` and the coordinate model $`\sigma \to \mathbb{Z}`, with
  {forward}`TauCeti.SplitTorus.instIsPerfPair` proving it perfect ({name}`LinearMap.IsPerfPair`) for
  a finite-rank split torus ({forward_lean}`Finite σ`).
* {forward}`TauCeti.SplitTorus.latticePairing`: the same pairing between $`X\cdot(T)` and the
  genuine cocharacter lattice
  {forward_lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`, perfect in finite rank
  ({forward (full := TauCeti.SplitTorus.instLatticePairingIsPerfPair)}`instLatticePairingIsPerfPair`).
* {forward}`TauCeti.SplitTorus.toTorusCommHopfAlgCat`,
  {forward}`TauCeti.SplitTorus.toMultiplicativeTypeCommHopfAlgCat`: the coordinate Hopf algebra of
  the standard split torus, bundled in $`\operatorname{TorusCommHopfAlgCat}(k)`, respectively
  $`\operatorname{MultiplicativeTypeCommHopfAlgCat}(k)`.
* {forward}`TauCeti.SplitTorus.cocharacterLatticeCoordEquiv`,
  {forward}`TauCeti.SplitTorus.cocharacterLatticeEquiv`: the geometric cocharacter lattice of the
  standard split torus in coordinates $`\sigma \to \mathbb{Z}`, and as the lattice of genuine
  cocharacters.
* {forward}`TauCeti.SplitTorus.cocharAddEquiv_cocharacterLatticeEquiv_apply`: the coordinates of a
  cocharacter under this identification are obtained by applying the functional to the standard
  characters.
* {forward}`TauCeti.SplitTorus.characterCocharacterPairing_eq_latticePairing`: the geometric
  character–cocharacter pairing agrees with
  {forward (full := TauCeti.SplitTorus.latticePairing)}`latticePairing` along
  {name (full := TauCeti.SplitTorus.characterLatticeEquiv)}`SplitTorus.characterLatticeEquiv` and
  {forward (full := TauCeti.SplitTorus.cocharacterLatticeEquiv)}`SplitTorus.cocharacterLatticeEquiv`.
* {forward}`TauCeti.SplitTorus.cocharacterGaloisRepresentation_apply_eq_self`: the absolute Galois
  group acts trivially on the cocharacter lattice of a standard split torus.

## References

The abstract diagonalizable-group character–cocharacter pairing is Tau Ceti's
{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter`, and the free-abelian-group character
identification {name}`TauCeti.freeAbelianCharEquiv` is
{module}`TauCeti.Algebra.Group.FreeAbelianCharacter`. The dot-product form reuses Mathlib's
{name}`Finsupp.linearCombination` and the additive/multiplicative type-tag adjunction
{name}`AddMonoidHom.toMultiplicative`; the bilinear packaging
{forward (full := TauCeti.SplitTorus.dotPairing)}`dotPairing` and its perfectness use Mathlib's
free-forgetful adjunction {name}`Finsupp.llift` and {name}`LinearMap.IsPerfPair`.
-/

public section

namespace TauCeti

namespace SplitTorus

universe u v w

variable {σ : Type w}

/-- The *cocharacter lattice $`X_*(T)`* of the rank-{lean}`σ` split torus
$`T = D(\operatorname{Multiplicative}(\sigma \to_0 \mathbb{Z}))`, identified with
$`\sigma \to \mathbb{Z}`. A cocharacter $`\psi` of type
{forward_lean}`Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ` is read off on the standard generators
$`\operatorname{ofAdd}(\operatorname{single}(i, 1))`, its coordinate at $`i` being
$`\operatorname{toAdd}(\psi(\operatorname{ofAdd}(\operatorname{single}(i, 1))))`. This is
{name}`TauCeti.freeAbelianCharEquiv` (with target {lean}`Multiplicative ℤ`) followed by
{name}`Multiplicative.toAdd` in each coordinate. -/
noncomputable def cocharEquiv :
    (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃ (σ → ℤ) :=
  freeAbelianCharEquiv.toEquiv.trans (Equiv.piCongrRight fun _ => Multiplicative.toAdd)

/-- The {lean}`i`-th coordinate of a cocharacter is its value on the standard generator
$`\operatorname{ofAdd}(\operatorname{single}(i, 1))`, read as an integer through
{name}`Multiplicative.toAdd`. -/
@[simp]
theorem cocharEquiv_apply (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    cocharEquiv ψ i = (ψ (Multiplicative.ofAdd (Finsupp.single i 1))).toAdd := by
  simp [cocharEquiv, Equiv.piCongrRight_apply]

/-- The coordinate evaluation cocharacter corresponds to the standard coordinate vector. -/
@[simp]
theorem cocharEquiv_applyAddHom [DecidableEq σ] (i : σ) :
    cocharEquiv (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative =
      (Pi.single i 1 : σ → ℤ) := by
  ext j
  simp [cocharEquiv_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Reading off cocharacter coordinates is additive: the trivial cocharacter has zero
coordinates. -/
@[simp]
theorem cocharEquiv_one : cocharEquiv (1 : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) = 0 := by
  ext i
  simp

/-- Reading off cocharacter coordinates is additive: the product of cocharacters (the group
operation on the cocharacter lattice) corresponds to pointwise addition of coordinates. -/
@[simp]
theorem cocharEquiv_mul (ψ φ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    cocharEquiv (ψ * φ) = cocharEquiv ψ + cocharEquiv φ := by
  ext i
  simp [MonoidHom.mul_apply, toAdd_mul]

/-- The *cocharacter lattice $`X_*(T)`* as a $`\mathbb{Z}`-module, bundled: the additive form of
{name}`cocharEquiv`, identifying {lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)` (the
cocharacter group with its natural additive structure) with $`\sigma \to \mathbb{Z}` as an
{name}`AddEquiv`. This carries the algebraic compatibility that {name}`cocharEquiv` reads off
pointwise ({name}`cocharEquiv_one`, {name}`cocharEquiv_mul`), so it transports the natural
$`\mathbb{Z}`-module structure. -/
noncomputable def cocharAddEquiv :
    Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) ≃+ (σ → ℤ) :=
  (MulEquiv.toAdditive freeAbelianCharEquiv).trans <|
    (AddEquiv.funAdditive σ (Multiplicative ℤ)).trans <|
      AddEquiv.piCongrRight fun _ => AddEquiv.additiveMultiplicative ℤ

/-- {name}`cocharAddEquiv` agrees coordinatewise with the unbundled {name}`cocharEquiv`. -/
@[simp]
theorem cocharAddEquiv_apply (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (i : σ) :
    cocharAddEquiv (Additive.ofMul ψ) i = cocharEquiv ψ i := by
  simp [cocharAddEquiv, cocharEquiv]

/-- *The split-torus character–cocharacter pairing is the dot product.* For a character
$`\operatorname{ofAdd}(m)` of $`T` ({lean}`(m : σ →₀ ℤ)` $`= X^*(T)`) and a cocharacter {lean}`ψ`
(with coordinates {lean}`(cocharEquiv ψ : σ → ℤ)` $`= X_*(T)`), the pairing
$`\langle\operatorname{ofAdd}(m), \psi\rangle` of
{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter` is
$`\sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`. This is the canonical evaluation pairing
between the free $`\mathbb{Z}`-module {lean}`σ →₀ ℤ` and its dual $`\sigma \to \mathbb{Z}`,
extending the rank-$`1` {name}`DiagonalizableGroup.pairing_ofAdd` to arbitrary rank. -/
theorem pairing_ofAdd_eq (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (m : σ →₀ ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ =
      m.sum fun i c => c * cocharEquiv ψ i := by
  -- Extend `ψ` off the standard generators via the free-abelian universal property
  -- `freeAbelianCharEquiv`, then read `toAdd` of the resulting product of powers as a sum.
  rw [DiagonalizableGroup.pairing_def]
  conv_lhs => rw [← freeAbelianCharEquiv.symm_apply_apply ψ, freeAbelianCharEquiv_symm_apply_ofAdd]
  rw [Finsupp.prod, Finsupp.sum, toAdd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toAdd_zpow, cocharEquiv_apply, freeAbelianCharEquiv_apply, smul_eq_mul]

/-- For a finite-rank split torus, the pairing of the character $`\operatorname{ofAdd}(m)` with the
cocharacter of coordinates $`c : \sigma \to \mathbb{Z}` is the dot product $`\sum_i m_i c_i`. -/
theorem pairing_ofAdd_cocharEquiv_symm [Fintype σ] (m : σ →₀ ℤ) (c : σ → ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) (cocharEquiv.symm c) =
      ∑ i, m i * c i := by
  rw [pairing_ofAdd_eq, Equiv.apply_symm_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]

/-- *The split-torus character–cocharacter pairing as a $`\mathbb{Z}`-bilinear map.* On the
character lattice $`X^*(T) = \sigma \to_0 \mathbb{Z}` and the cocharacter lattice
$`X_*(T) = \sigma \to \mathbb{Z}` (via {name}`cocharEquiv`) the pairing is the evaluation/dot
product $`\langle m, v\rangle = \sum_i m_i v_i`, packaged from Mathlib's {name}`Finsupp.llift`. It
agrees with the character–cocharacter pairing of
{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter` through {name}`cocharEquiv`
({forward}`pairing_eq_dotPairing`). -/
noncomputable def dotPairing : (σ →₀ ℤ) →ₗ[ℤ] (σ → ℤ) →ₗ[ℤ] ℤ :=
  (Finsupp.llift ℤ ℤ ℤ σ).toLinearMap.flip

/-- The dot-product pairing of a finitely supported {lean}`m` with a function {lean}`v` is the
finite sum $`\sum_i m_i v_i` over the support of {lean}`m`. -/
@[simp]
theorem dotPairing_apply (m : σ →₀ ℤ) (v : σ → ℤ) :
    dotPairing m v = m.sum fun i c => c * v i := by
  simp only [dotPairing, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap, Finsupp.llift_apply,
    Finsupp.lift_apply, smul_eq_mul]

/-- The dot-product pairing of {lean}`m` with the coordinate vector
{lean}`(Pi.single i n : σ → ℤ)` is $`m_i n`. -/
theorem dotPairing_single [DecidableEq σ] (m : σ →₀ ℤ) (i : σ) (n : ℤ) :
    dotPairing m (Pi.single i n) = m i * n := by
  simp +contextual [Pi.single_apply]

/-- *The dot-product pairing computes the character–cocharacter pairing.* For a character
$`\operatorname{ofAdd}(m)` and a cocharacter {lean}`ψ` (with coordinates {lean}`cocharEquiv ψ`), the
pairing $`\langle\operatorname{ofAdd}(m), \psi\rangle` of
{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter` is {lean}`dotPairing m (cocharEquiv ψ)`. -/
@[simp]
theorem pairing_eq_dotPairing (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) (m : σ →₀ ℤ) :
    DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = dotPairing m (cocharEquiv ψ) := by
  rw [pairing_ofAdd_eq, dotPairing_apply]

/-- *The split-torus character–cocharacter pairing is perfect (finite rank).* For a finite-rank
split torus ({lean}`Finite σ`), the dot-product pairing {name}`dotPairing` between the character
lattice $`X^*(T) = \sigma \to_0 \mathbb{Z}` and the cocharacter lattice
$`X_*(T) = \sigma \to \mathbb{Z}` is a perfect pairing in the sense of Mathlib's
{name}`LinearMap.IsPerfPair`: both induced maps to the $`\mathbb{Z}`-duals are isomorphisms. This is
the split-torus perfect pairing that is the input to root data. (For arbitrary {lean}`σ` the pairing
stays non-degenerate in each slot — {forward}`eq_zero_of_forall_pairing_eq_zero`,
{forward}`eq_one_of_forall_pairing_eq_zero` — while perfectness is proved only in finite rank.) -/
instance instIsPerfPair [Finite σ] : (dotPairing (σ := σ)).IsPerfPair := by
  -- `dotPairing` is the flip of the linear equivalence `Finsupp.llift`, so it is perfect by
  -- Mathlib's `LinearEquiv.instIsPerfPair` (for the reflexive finite free module `σ →₀ ℤ`) and
  -- `LinearMap.flip.instIsPerfPair`.
  unfold dotPairing
  infer_instance

/-- *The split-torus character–cocharacter pairing on the genuine lattices.* The dot-product pairing
{name}`dotPairing`, with its coordinate model $`\sigma \to \mathbb{Z}` of the cocharacter lattice
transported back along {name}`cocharAddEquiv` to the genuine cocharacter lattice $`X_*(T) =`
{forward_lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)`. On a cocharacter $`\psi` it
is still
$`\langle\operatorname{ofAdd}(m), \psi\rangle = \sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`
({forward}`latticePairing_ofMul`). -/
noncomputable def latticePairing :
    (σ →₀ ℤ) →ₗ[ℤ]
      Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) →ₗ[ℤ] ℤ :=
  dotPairing.compl₁₂ (LinearEquiv.refl ℤ (σ →₀ ℤ)).toLinearMap
    cocharAddEquiv.toIntLinearEquiv.toLinearMap

/-- {name}`latticePairing` evaluated on a cocharacter is the character–cocharacter pairing, the dot
product
$`\langle\operatorname{ofAdd}(m), \psi\rangle = \sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`.
-/
@[simp]
theorem latticePairing_ofMul (m : σ →₀ ℤ)
    (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    latticePairing m (Additive.ofMul ψ) =
      DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ := by
  rw [pairing_ofAdd_eq]
  simp [latticePairing]

/-- *The split-torus character–cocharacter pairing is perfect (finite rank), on the genuine
cocharacter lattice.* For a finite-rank split torus ({lean}`Finite σ`), {name}`latticePairing`
between the character lattice $`X^*(T) = \sigma \to_0 \mathbb{Z}` and the genuine cocharacter
lattice $`X_*(T) =` {forward_lean}`Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ)` is a
perfect pairing in the sense of Mathlib's {name}`LinearMap.IsPerfPair`, transported from
{name}`instIsPerfPair` along {name}`cocharAddEquiv`. -/
instance instLatticePairingIsPerfPair [Finite σ] : (latticePairing (σ := σ)).IsPerfPair := by
  unfold latticePairing
  infer_instance

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- *The dot-product pairing is realized on points as a power endomorphism of $`\mathbb{G}_m`.*
Composing the character $`\operatorname{ofAdd}(m)` after the cocharacter {lean}`ψ` is the power
endomorphism of $`\mathbb{G}_m` with exponent the dot product
$`\sum_i m_i \cdot \operatorname{cocharEquiv}(\psi)(i)`, so on points it raises a unit to that
power. This is the split-torus instance of {name}`DiagonalizableGroup.charPoints_comp_cocharPoints`.
-/
theorem charPoints_comp_cocharPoints_ofAdd
    (m : σ →₀ ℤ) (ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :
    (DiagonalizableGroup.charPoints (R := R) (A := A) (Multiplicative.ofAdd m)).comp
        (DiagonalizableGroup.cocharPoints ψ) =
      DiagonalizableGroup.powEnd (m.sum fun i c => c * cocharEquiv ψ i) := by
  rw [DiagonalizableGroup.charPoints_comp_cocharPoints, pairing_ofAdd_eq]

/-- *Left non-degeneracy of the split-torus pairing.* A character $`\operatorname{ofAdd}(m)` pairing
to $`0` against every cocharacter is trivial: $`m = 0`. This holds for arbitrary {lean}`σ`; for
finite {lean}`σ` the pairing is moreover perfect ({name}`instIsPerfPair`). -/
theorem eq_zero_of_forall_pairing_eq_zero {m : σ →₀ ℤ}
    (h : ∀ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ,
      DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = 0) :
    m = 0 := by
  ext j
  -- Pair against the coordinate cocharacter `m ↦ ofAdd (m j)`.
  have hj := h (AddMonoidHom.toMultiplicative (FunLike.evalAddMonoidHom (σ →₀ ℤ) j))
  rw [DiagonalizableGroup.pairing_def] at hj
  simpa [AddMonoidHom.coe_toMultiplicative] using hj

/-- *Right non-degeneracy of the split-torus pairing.* A cocharacter {lean}`ψ` pairing to $`0`
against every character is trivial: $`\psi = 1`. This holds for arbitrary {lean}`σ`; for finite
{lean}`σ` the pairing is moreover perfect ({name}`instIsPerfPair`). -/
theorem eq_one_of_forall_pairing_eq_zero {ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ}
    (h : ∀ m : σ →₀ ℤ, DiagonalizableGroup.pairing (Multiplicative.ofAdd m) ψ = 0) :
    ψ = 1 := by
  refine freeAbelianCharEquiv.injective ?_
  ext j
  rw [freeAbelianCharEquiv_apply, map_one, Pi.one_apply]
  have hj := h (Finsupp.single j 1)
  rw [DiagonalizableGroup.pairing_def] at hj
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_one]
  exact hj

/-- The coordinate Hopf algebra of the standard rank-{lean}`σ` split torus, bundled in
{lean}`TorusCommHopfAlgCat k`, the category of torus coordinate Hopf algebras. -/
noncomputable abbrev toTorusCommHopfAlgCat
    (k : Type u) [Field k] (σ : Type u) [Finite σ] : TorusCommHopfAlgCat k :=
  ⟨DiagonalizableGroup.coordinateRing k (characterGroup σ),
    (splitTorus_coordinateRing k σ).torus k _⟩

/-- The coordinate Hopf algebra of the standard rank-{lean}`σ` split torus, bundled in
{lean}`MultiplicativeTypeCommHopfAlgCat k`, the category of multiplicative-type coordinate Hopf
algebras. -/
noncomputable abbrev toMultiplicativeTypeCommHopfAlgCat
    (k : Type u) [Field k] (σ : Type u) [Finite σ] : MultiplicativeTypeCommHopfAlgCat k :=
  TorusCommHopfAlgCat.toMultiplicativeTypeCommHopfAlgCat (toTorusCommHopfAlgCat k σ)

-- The `cocharacterLattice` abbreviation erases the property witness indexing the generic
-- transported instances, so instance search cannot reconstruct this specialized object.
/-- The transported additive group structure specialized to the standard split torus. -/
noncomputable local instance cocharacterLatticeAddCommGroup
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    AddCommGroup (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :=
  MultiplicativeTypeCommHopfAlgCat.instCocharacterLatticeAddCommGroup _

/-- The dual comparison for a standard split torus, expressed in coordinates
$`\sigma \to \mathbb{Z}`. -/
noncomputable def cocharacterLatticeCoordEquiv
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        (toMultiplicativeTypeCommHopfAlgCat k σ) ≃ₗ[ℤ] (σ → ℤ) :=
  (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
      (toMultiplicativeTypeCommHopfAlgCat k σ)).trans <|
    (characterLatticeEquiv k σ).toIntLinearEquiv.symm.dualMap |>.trans
      (Finsupp.llift ℤ ℤ ℤ σ).symm

/-- The dual comparison for a standard split torus, expressed in its existing group of genuine
cocharacters {lean}`Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ`. -/
noncomputable def cocharacterLatticeEquiv
    (k : Type u) [Field k] (σ : Type u) [Finite σ] :
    MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
        (toMultiplicativeTypeCommHopfAlgCat k σ) ≃ₗ[ℤ]
      Additive (Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ) :=
  (cocharacterLatticeCoordEquiv k σ).trans cocharAddEquiv.toIntLinearEquiv.symm

/-- Under the split-torus cocharacter equivalence, the usual cocharacter coordinates are
obtained by applying the functional to the corresponding standard characters. -/
@[simp]
theorem cocharAddEquiv_cocharacterLatticeEquiv_apply
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) (i : σ) :
    cocharAddEquiv (cocharacterLatticeEquiv k σ f) i =
      MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
        (toMultiplicativeTypeCommHopfAlgCat k σ) f
          ((characterLatticeEquiv k σ).symm (Finsupp.single i 1)) := by
  simp [cocharacterLatticeEquiv, cocharacterLatticeCoordEquiv, Finsupp.llift_symm_apply]

/-- For a standard split torus, the pairing transported through the comparison agrees with the
existing pairing on the explicit character and cocharacter lattices. -/
theorem characterCocharacterPairing_eq_latticePairing
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (x : CommHopfAlgCat.additiveCharacterGroup
      (DiagonalizableGroup.coordinateRing k (characterGroup σ)).obj)
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :
    MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing
        (toMultiplicativeTypeCommHopfAlgCat k σ) x f =
      latticePairing (characterLatticeEquiv k σ x) (cocharacterLatticeEquiv k σ f) := by
  rw [MultiplicativeTypeCommHopfAlgCat.characterCocharacterPairing_apply,
    ← ofMul_toMul (cocharacterLatticeEquiv k σ f), latticePairing_ofMul,
    pairing_eq_dotPairing, dotPairing_apply]
  simp_rw [← cocharAddEquiv_apply]
  simp only [ofMul_toMul, ← smul_eq_mul]
  rw [← Finsupp.lift_apply,
    ← Finsupp.llift_apply (M := ℤ) (R := ℤ) (X := σ) (S := ℤ)]
  simp [cocharacterLatticeEquiv, cocharacterLatticeCoordEquiv]

/-- The absolute-Galois representation on the geometric cocharacter lattice of a standard split
torus is trivial. -/
@[simp]
theorem cocharacterGaloisRepresentation_apply_eq_self
    (k : Type u) [Field k] (σ : Type u) [Finite σ]
    (γ : Field.absoluteGaloisGroup k)
    (f : MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat k σ)) :
    MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation
      (toMultiplicativeTypeCommHopfAlgCat k σ) γ f = f := by
  apply (MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual
    (toMultiplicativeTypeCommHopfAlgCat k σ)).injective
  ext x
  rw [MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation_apply_apply,
    smul_characterLattice_eq_self]

end SplitTorus

end TauCeti
