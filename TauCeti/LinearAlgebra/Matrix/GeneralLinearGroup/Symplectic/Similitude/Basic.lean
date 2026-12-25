/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic similitude group {forward (full := TauCeti.GSp)}`GSp`

For a commutative ring $`R` and a finite index type $`l`, the *symplectic similitude group* (general
symplectic group) $`\operatorname{GSp}(l \oplus l, R)` is the subgroup of
$`\operatorname{GL} (l \oplus l) R` of the invertible matrices $`\gamma` that scale the standard
alternating form $`J`, which is {name}`Matrix.J` for $`l` and $`R` by a unit:

```
γ J γᵀ = c • J      for some c ∈ Rˣ.
```

When $`l` is nonempty the unit $`c` is determined by $`\gamma`; it is the *similitude multiplier*
$`\operatorname{multiplier}(\gamma)`, and {forward}`TauCeti.GSp.multiplier` is a group morphism
$`\operatorname{GSp}(l, R) \to R^\times` whose kernel is the symplectic group
{name}`TauCeti.GLSymplectic` of $`l` and $`R`. The
Siegel cocharacter $`\mu(c) = \operatorname{diag}(1, c)` ({forward}`TauCeti.GSp.siegelCocharacter`)
is a section of the multiplier, so the multiplier is surjective and every similitude is a symplectic
matrix times $`\mu(c)`. Together with Mathlib's
{name (scope := "Mathlib.LinearAlgebra.SymplecticGroup")}`Matrix.SymplecticGroup.det_eq_one` this
computes the determinant: $`\det \gamma = c(\gamma)^g`, where $`g` is the cardinality of $`l`
({forward}`TauCeti.GSp.det_eq_multiplier_pow`). For $`g > 1` the determinant therefore need not
determine the multiplier: for even $`g`, the multipliers $`1` and $`-1` give the same determinant.

In genus one ($`l` a singleton) every invertible matrix is a similitude, with multiplier its
determinant: $`\gamma^T J \gamma = \det(\gamma) \cdot J`
({name}`Matrix.transpose_mul_J_mul_eq_det_smul`), so $`\operatorname{GSp}(2) = \operatorname{GL}_2`.

The multiplier condition can be written as $`\gamma J \gamma^T = c \cdot J` or as
$`\gamma^T J \gamma = c \cdot J` ({forward}`TauCeti.GSp.mem_iff'`); the inverse of a similitude is
$`-c^{-1} \cdot J \gamma^T J` ({forward}`TauCeti.GSp.coe_inv_eq_neg_smul_J_mul_transpose_mul_J`),
and the entries of $`J \gamma^T J` are those of $`\gamma` at the swapped and transposed positions up
to sign ({forward}`Matrix.J_mul_transpose_mul_J_apply`). A ring morphism $`f` from $`R` to $`S`
induces {forward}`TauCeti.GSp.map` applied to $`l` and $`f`, the restriction of
{name}`Matrix.GeneralLinearGroup.map`, and the multiplier commutes with it; this is the reduction
map used to define congruence level subgroups.

## Main definitions

* {forward}`TauCeti.GSp` of $`l` and $`R`: the symplectic similitude group, as a subgroup of
  $`\operatorname{GL} (l \oplus l) R`.
* {forward}`TauCeti.GSp.ofMatrix`: the similitude given by a matrix $`A` with
  $`A J A^T = c \cdot J`.
* {forward}`TauCeti.GSp.multiplier`: the similitude multiplier a group morphism from
  $`\operatorname{GSp}(l, R)` to $`R^\times`, for nonempty $`l`.
* {forward}`TauCeti.GSp.siegelCocharacter`: the cocharacter $`c \mapsto \operatorname{diag}(1, c)`,
  a section of the multiplier; {forward}`TauCeti.GSp.siegelCocharacterFin` is the same cocharacter
  in {forward_lean}`Fin (m + m)` coordinates, scaling {name}`TauCeti.JFin` by $`c`
  ({forward}`TauCeti.GSp.siegelCocharacterFin_mul_JFin_mul_transpose`).
* {forward}`TauCeti.GSp.scalar`: the central scalar inclusion, with multiplier equal to the scalar
  squared.
* {forward}`TauCeti.GSp.map`: the morphism induced by a ring morphism of value rings.
* {forward}`TauCeti.GSp.ofSymplecticGroup`: Mathlib's symplectic group, read into the similitude
  group.

## Main results

* {forward}`Matrix.J_mul_transpose_mul_J_apply`: the entries of $`J A^T J`, those of $`A` at the
  swapped and transposed positions up to sign.
* {forward}`TauCeti.GSp.mul_J_mul_transpose` and {forward}`TauCeti.GSp.transpose_mul_J_mul`: the
  defining identities $`\gamma J \gamma^T = c(\gamma) \cdot J` and
  $`\gamma^T J \gamma = c(\gamma) \cdot J`.
* {forward}`TauCeti.GSp.mem_iff_exists_smul`: an invertible matrix scaling $`J` by any scalar is a
  similitude; {forward}`TauCeti.GSp.mem_iff_mul_J_mul_transpose_eq_neg_apply_smul` reads that scalar
  off an entry of $`\gamma J \gamma^T`.
* {forward}`TauCeti.GSp.map_mem_iff`: along an injective ring morphism, similitudes are detected
  after change of value ring.
* {forward}`TauCeti.GSp.ker_multiplier`: the kernel of the multiplier is the symplectic group;
  {forward}`TauCeti.GSp.range_ofSymplecticGroup` states the same for
  {forward}`TauCeti.GSp.ofSymplecticGroup`.
* {forward}`TauCeti.GSp.multiplier_surjective`: the multiplier is surjective.
* {forward}`TauCeti.GSp.det_eq_multiplier_pow`: $`\det \gamma = c(\gamma)^g`.
* {forward}`TauCeti.GSp.eq_top_of_unique` and {forward}`TauCeti.GSp.multiplier_eq_det`: in genus one
  every invertible matrix is a similitude and the multiplier is the determinant.

## References

* P. Scholze, _On torsion in the cohomology of locally symmetric varieties_, Ann. of Math. 182
  (2015), §3.1: the group $`\operatorname{GSp}_{2g}` and its similitude factor.
* J. S. Milne, _Introduction to Shimura varieties_ (2005), §6: the group
  $`\operatorname{GSp}(V, \psi)` of symplectic similitudes and its multiplier $`\nu`.
-/

public section

open Matrix

namespace Matrix

variable {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]

/-- *The entries of $`J A^T J`*: the $`(a, b)` entry is
$`-\operatorname{sgn}(a) \operatorname{sgn}(b) A_{\operatorname{swap}(b), \operatorname{swap}(a)}`,
where {lean}`b.swap` and {lean}`a.swap` are the coordinates paired with {lean}`b` and {lean}`a` and
the signs are those of {name}`TauCeti.Symplectic.coordSign`. This is the entrywise form of
{name}`Matrix.J_mul_transpose_single_mul_J`. -/
theorem J_mul_transpose_mul_J_apply (A : Matrix (l ⊕ l) (l ⊕ l) R) (a b : l ⊕ l) :
    (J l R * Aᵀ * J l R) a b =
      -((TauCeti.Symplectic.coordSign a * TauCeti.Symplectic.coordSign b : ℤ) : R) *
        A b.swap a.swap := by
  rcases a with x | x <;> rcases b with y | y <;>
    simp [Matrix.mul_apply, J, Fintype.sum_sum_type, Matrix.one_apply]

end Matrix

namespace TauCeti

universe u

variable (l : Type*) [DecidableEq l] [Fintype l] (R : Type u) [CommRing R]

/-- The *symplectic similitude group* $`\operatorname{GSp}(l \oplus l, R)`: the invertible matrices
$`\gamma` with $`\gamma J \gamma^T = c \cdot J` for some unit $`c`, where
$`J = \operatorname{J}(l, R)` is the standard alternating form. -/
def GSp : Subgroup (GL (l ⊕ l) R) where
  carrier := {M | ∃ c : Rˣ,
    (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = (c : R) • J l R}
  mul_mem' := by
    rintro M N ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by
      simpa only [Units.val_mul] using mul_mul_J_mul_transpose_eq_mul_smul ha hb⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro M ⟨c, hc⟩
    exact ⟨c⁻¹, mul_J_mul_transpose_eq_inv_smul_of_mul_eq_one (Units.inv_mul M) hc⟩

namespace GSp

variable {l R}

/-- Membership in the similitude group, in the form $`\gamma J \gamma^T = c \cdot J`. -/
theorem mem_iff {M : GL (l ⊕ l) R} :
    M ∈ GSp l R ↔ ∃ c : Rˣ,
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
        (c : R) • J l R :=
  Iff.rfl

/-- Membership in the similitude group, in the transposed form $`\gamma^T J \gamma = c \cdot J`. -/
theorem mem_iff' {M : GL (l ⊕ l) R} :
    M ∈ GSp l R ↔ ∃ c : Rˣ,
      (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R) =
        (c : R) • J l R := by
  simp only [mem_iff, GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff]

/-- The similitude group is closed under transposition, written {name}`star` on the units of a
matrix ring over a ring with trivial star. -/
theorem star_mem [StarRing R] [TrivialStar R] {M : GL (l ⊕ l) R} (hM : M ∈ GSp l R) :
    star M ∈ GSp l R := by
  obtain ⟨c, hc⟩ := mem_iff'.1 hM
  refine ⟨c, ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, hc]

/-- *Membership with a scalar multiplier*: an invertible matrix is a similitude as soon as it scales
{name}`J` by some scalar $`d`, which is then automatically a unit when {lean}`l` is nonempty. -/
theorem mem_iff_exists_smul {M : GL (l ⊕ l) R} :
    M ∈ GSp l R ↔ ∃ d : R,
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = d • J l R := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  obtain _ | _ := isEmpty_or_nonempty l
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- Taking determinants, `d ^ (2g) * det J = (det γ) ^ 2 * det J`, and `det J` is a unit.
  have hJ : IsUnit (J l R).det := .of_mul_eq_one _ (J_det_mul_J_det l R)
  have hM : IsUnit (M : Matrix (l ⊕ l) (l ⊕ l) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have hpow : IsUnit (d ^ Fintype.card (l ⊕ l)) := by
    have h := congrArg Matrix.det hd
    rw [det_smul, det_mul, det_mul, det_transpose] at h
    exact isUnit_of_mul_isUnit_left (h ▸ (hM.mul hJ).mul hM)
  obtain ⟨u, hu⟩ := (isUnit_pow_iff Fintype.card_ne_zero).1 hpow
  exact ⟨u, hu ▸ hd⟩

/-- *Membership with the multiplier read off an entry*: an invertible matrix $`\gamma` is a
similitude exactly when $`\gamma J \gamma^T` is the multiple of {name}`J` by minus its
$`(\operatorname{inl}(i), \operatorname{inr}(i))` entry. -/
theorem mem_iff_mul_J_mul_transpose_eq_neg_apply_smul (i : l) {M : GL (l ⊕ l) R} :
    M ∈ GSp l R ↔
      (M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
        (-((M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ)
          (Sum.inl i) (Sum.inr i)) • J l R := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hM ↦ mem_iff_exists_smul.2 ⟨_, hM⟩⟩
  rw [hc]
  simp [Matrix.J]

/-- *A similitude from a matrix*: a matrix {lean}`A` with $`A J A^T = c \cdot J` for a unit
{lean}`c` is invertible, with inverse $`-c^{-1} \cdot J A^T J`, so it is an element of the
similitude group. -/
noncomputable def ofMatrix (A : Matrix (l ⊕ l) (l ⊕ l) R) (c : Rˣ)
    (h : A * J l R * Aᵀ = (c : R) • J l R) : GSp l R :=
  ⟨GeneralLinearGroup.mk'' A <| isUnit_det_of_right_inverse
    (B := -((c⁻¹ : Rˣ) : R) • (J l R * Aᵀ * J l R)) (by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, J_squared,
        smul_smul]
      simp), c, h⟩

/-- The underlying matrix of {lean}`TauCeti.GSp.ofMatrix A c h` is {lean}`A`. -/
@[simp]
theorem coe_ofMatrix (A : Matrix (l ⊕ l) (l ⊕ l) R) (c : Rˣ)
    (h : A * J l R * Aᵀ = (c : R) • J l R) :
    ((ofMatrix A c h : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = A :=
  (rfl)

variable (l R) in
/-- Every symplectic matrix is a similitude, with multiplier $`1`. -/
theorem GLSymplectic_le_GSp : GLSymplectic l R ≤ GSp l R :=
  fun _ hM ↦ ⟨1, by rw [Units.val_one, one_smul]; exact GLSymplectic.mem_iff.1 hM⟩

variable (l R) in
/-- Mathlib's symplectic group, read into the similitude group: the corestriction of
{name}`TauCeti.GLSymplectic.ofSymplecticGroup` along {name}`TauCeti.GSp.GLSymplectic_le_GSp`. -/
def ofSymplecticGroup : Matrix.symplecticGroup l R →* GSp l R :=
  (GLSymplectic.ofSymplecticGroup l R).codRestrict _ fun S ↦
    GLSymplectic_le_GSp l R (GLSymplectic.ofSymplecticGroup_mem l R S)

/-- A symplectic matrix, read into the similitude group, has itself as underlying matrix. -/
@[simp]
theorem coe_ofSymplecticGroup (S : Matrix.symplecticGroup l R) :
    ((ofSymplecticGroup l R S : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (S : Matrix (l ⊕ l) (l ⊕ l) R) :=
  GLSymplectic.coe_ofSymplecticGroup l R S

section Multiplier

variable [Nonempty l]

variable (l R) in
/-- The *similitude multiplier* $`c`, a group morphism from {lean}`GSp l R` to {lean}`Rˣ`,
characterized by $`\gamma J \gamma^T = c(\gamma) \cdot J`
({forward}`TauCeti.GSp.mul_J_mul_transpose`). Its kernel is the symplectic group
({forward}`TauCeti.GSp.ker_multiplier`). -/
noncomputable def multiplier : GSp l R →* Rˣ where
  toFun M := (mem_iff.1 M.property).choose
  map_one' := Units.ext <|
    eq_of_mul_J_mul_transpose_eq (mem_iff.1 (1 : GSp l R).property).choose_spec (by simp)
  map_mul' M N := Units.ext <|
    eq_of_mul_J_mul_transpose_eq (mem_iff.1 (M * N).property).choose_spec <| by
      simpa only [Subgroup.coe_mul, Units.val_mul] using
        mul_mul_J_mul_transpose_eq_mul_smul (mem_iff.1 M.property).choose_spec
          (mem_iff.1 N.property).choose_spec

/-- *The defining identity of the multiplier*: $`\gamma J \gamma^T = c(\gamma) \cdot J`. -/
theorem mul_J_mul_transpose (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
      (multiplier l R M : R) • J l R :=
  (mem_iff.1 M.property).choose_spec

/-- The transposed defining identity of the multiplier: $`\gamma^T J \gamma = c(\gamma) \cdot J`. -/
theorem transpose_mul_J_mul (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R *
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      (multiplier l R M : R) • J l R :=
  (GeneralLinearGroup.mul_J_mul_transpose_eq_smul_iff _ _).1 (mul_J_mul_transpose M)

/-- The multiplier is the unit by which a similitude scales {name}`J`. -/
theorem multiplier_eq_iff {M : GSp l R} {c : Rˣ} :
    multiplier l R M = c ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
          ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ = (c : R) • J l R := by
  refine ⟨fun h ↦ h ▸ mul_J_mul_transpose M, fun h ↦ Units.ext ?_⟩
  exact eq_of_mul_J_mul_transpose_eq (mul_J_mul_transpose M) h

/-- The multiplier of {lean}`TauCeti.GSp.ofMatrix A c h` is {lean}`c`. -/
@[simp]
theorem multiplier_ofMatrix (A : Matrix (l ⊕ l) (l ⊕ l) R) (c : Rˣ)
    (h : A * J l R * Aᵀ = (c : R) • J l R) :
    multiplier l R (ofMatrix A c h) = c :=
  multiplier_eq_iff.2 h

/-- *The inverse of a similitude*: $`\gamma^{-1} = -c(\gamma)^{-1} \cdot J \gamma^T J`. -/
theorem coe_inv_eq_neg_smul_J_mul_transpose_mul_J (M : GSp l R) :
    ((M⁻¹ : GSp l R) : GL (l ⊕ l) R).val =
      -(((multiplier l R M)⁻¹ : Rˣ) : R) •
        (J l R * ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R) := by
  rw [Subgroup.coe_inv, Matrix.coe_units_inv]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_J_mul_transpose,
    Matrix.smul_mul, J_squared, smul_smul]
  simp

/-- A similitude is symplectic exactly when its multiplier is $`1`. -/
theorem mem_GLSymplectic_iff (M : GSp l R) :
    (M : GL (l ⊕ l) R) ∈ GLSymplectic l R ↔ multiplier l R M = 1 := by
  rw [GLSymplectic.mem_iff, multiplier_eq_iff, Units.val_one, one_smul]

variable (l R) in
/-- *The kernel of the multiplier is the symplectic group.* -/
theorem ker_multiplier :
    (multiplier l R).ker = (GLSymplectic l R).subgroupOf (GSp l R) := by
  ext M
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_GLSymplectic_iff]

/-- A symplectic matrix, read into the similitude group, has multiplier $`1`. -/
@[simp]
theorem multiplier_ofSymplecticGroup (S : Matrix.symplecticGroup l R) :
    multiplier l R (ofSymplecticGroup l R S) = 1 :=
  (mem_GLSymplectic_iff _).1 (GLSymplectic.ofSymplecticGroup_mem l R S)

/-- A symplectic matrix, read as a similitude, has multiplier $`1`. -/
@[simp]
theorem multiplier_inclusion (M : GLSymplectic l R) :
    multiplier l R (Subgroup.inclusion (GLSymplectic_le_GSp l R) M) = 1 :=
  (mem_GLSymplectic_iff _).1 M.property

variable (l R) in
/-- *The symplectic group is the kernel of the multiplier*: the image of Mathlib's symplectic
group in the similitude group is the kernel of the multiplier. -/
@[simp]
theorem range_ofSymplecticGroup : (ofSymplecticGroup l R).range = (multiplier l R).ker := by
  ext M
  rw [MonoidHom.mem_range, MonoidHom.mem_ker, ← mem_GLSymplectic_iff,
    ← GLSymplectic.range_ofSymplecticGroup, MonoidHom.mem_range]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, congrArg Subtype.val hS⟩, fun ⟨S, hS⟩ ↦ ⟨S, Subtype.ext hS⟩⟩

end Multiplier

/-! ### The Siegel cocharacter -/

section SiegelCocharacter

variable (l R) in
/-- The *Siegel cocharacter* $`\mu(c) = \operatorname{diag}(1, c)`, the block-diagonal matrix with
blocks $`1` and $`c \cdot 1`, as a morphism {lean}`Rˣ →* GSp l R`. It scales {name}`J` by $`c`, so
it is a section of the multiplier ({forward}`TauCeti.GSp.multiplier_siegelCocharacter`). -/
def siegelCocharacter : Rˣ →* GSp l R where
  toFun c := ⟨⟨fromBlocks 1 0 0 ((c : R) • 1), fromBlocks 1 0 0 (((c⁻¹ : Rˣ) : R) • 1),
    by simp [fromBlocks_multiply, smul_smul], by simp [fromBlocks_multiply, smul_smul]⟩,
    c, fromBlocks_one_smul_one_mul_J_mul_transpose (c : R)⟩
  map_one' := Subtype.ext <| Units.ext <| by simp [fromBlocks_one]
  map_mul' c d := Subtype.ext <| Units.ext <| by
    simp [fromBlocks_multiply, smul_smul, mul_comm]

/-- The underlying matrix of $`\mu(c)` is $`\operatorname{diag}(1, c \cdot 1)`. -/
@[simp]
theorem coe_siegelCocharacter (c : Rˣ) :
    ((siegelCocharacter l R c : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks 1 0 0 ((c : R) • 1) :=
  (rfl)

/-- The determinant of $`\mu(c)` is $`c^g`. -/
theorem det_siegelCocharacter (c : Rˣ) :
    ((siegelCocharacter l R c : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).det =
      (c : R) ^ Fintype.card l := by
  rw [coe_siegelCocharacter, det_fromBlocks_zero₂₁, det_one, one_mul, det_smul, det_one, mul_one]

variable [Nonempty l]

/-- *The Siegel cocharacter is a section of the multiplier*: $`c(\mu(c)) = c`. -/
@[simp]
theorem multiplier_siegelCocharacter (c : Rˣ) :
    multiplier l R (siegelCocharacter l R c) = c :=
  multiplier_eq_iff.2 (fromBlocks_one_smul_one_mul_J_mul_transpose (c : R))

variable (l R) in
/-- The multiplier is surjective. -/
theorem multiplier_surjective : Function.Surjective (multiplier l R) :=
  fun c ↦ ⟨siegelCocharacter l R c, multiplier_siegelCocharacter c⟩

/-- Dividing a similitude by the Siegel cocharacter of its multiplier gives a symplectic matrix. -/
theorem mul_siegelCocharacter_inv_mem_GLSymplectic (M : GSp l R) :
    ((M * (siegelCocharacter l R (multiplier l R M))⁻¹ : GSp l R) : GL (l ⊕ l) R) ∈
      GLSymplectic l R := by
  rw [mem_GLSymplectic_iff, map_mul, map_inv, multiplier_siegelCocharacter, mul_inv_cancel]

/-- *The determinant of a similitude* is the $`g`-th power of its multiplier, where $`g` is the
cardinality of {lean}`l`. -/
theorem det_eq_multiplier_pow (M : GSp l R) :
    ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).det =
      (multiplier l R M : R) ^ Fintype.card l := by
  set μ := siegelCocharacter l R (multiplier l R M)
  have hM : M = (M * μ⁻¹) * μ := by group
  have hS : (((M * μ⁻¹ : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).det = 1 :=
    SymplecticGroup.det_eq_one
      (GLSymplectic.mem_iff_mem_symplecticGroup.1 (mul_siegelCocharacter_inv_mem_GLSymplectic M))
  conv_lhs => rw [hM]
  rw [Subgroup.coe_mul, Units.val_mul, det_mul, hS, one_mul, det_siegelCocharacter]

end SiegelCocharacter

/-! ### Central scalar matrices -/

section Scalar

/-- A scalar matrix scales the standard alternating form by the square of its scalar. -/
theorem scalar_mul_J_mul_transpose (θ : Rˣ) :
    (GeneralLinearGroup.scalar (l ⊕ l) θ : Matrix (l ⊕ l) (l ⊕ l) R) * J l R *
        (GeneralLinearGroup.scalar (l ⊕ l) θ : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ =
      ((θ ^ 2 : Rˣ) : R) • J l R := by
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    smul_smul, pow_two]

/-- A scalar matrix is a symplectic similitude. -/
theorem scalar_mem (θ : Rˣ) : GeneralLinearGroup.scalar (l ⊕ l) θ ∈ GSp l R :=
  mem_iff.2 ⟨θ ^ 2, scalar_mul_J_mul_transpose θ⟩

/-- The central scalar homomorphism into the symplectic similitude group. -/
def scalar : Rˣ →* GSp l R :=
  (GeneralLinearGroup.scalar (l ⊕ l)).codRestrict (GSp l R) scalar_mem

/-- The scalar homomorphism has the usual scalar matrix as its underlying value. -/
@[simp]
theorem coe_scalar (θ : Rˣ) :
    ((scalar θ : GSp l R) : GL (l ⊕ l) R) = GeneralLinearGroup.scalar (l ⊕ l) θ :=
  (rfl)

/-- Scalar similitudes are central. -/
theorem scalar_commute (θ : Rˣ) (M : GSp l R) : scalar θ * M = M * scalar θ :=
  Subtype.ext (GeneralLinearGroup.scalar_commute θ M.val)

/-- The multiplier of a scalar matrix is its scalar squared. -/
@[simp]
theorem multiplier_scalar [Nonempty l] (θ : Rˣ) :
    multiplier l R (scalar θ : GSp l R) = θ ^ 2 :=
  multiplier_eq_iff.2 (scalar_mul_J_mul_transpose θ)

end Scalar

/-! ### Change of value ring -/

section Map

variable {S : Type*} [CommRing S]

/-- A ring morphism of value rings carries similitudes to similitudes, with the image
multiplier. -/
theorem map_mem (f : R →+* S) {M : GL (l ⊕ l) R} (hM : M ∈ GSp l R) :
    Matrix.GeneralLinearGroup.map f M ∈ GSp l S := by
  obtain ⟨c, hc⟩ := hM
  exact ⟨Units.map (f : R →* S) c, map_mul_J_mul_transpose_map_eq_smul f hc⟩

/-- *Similitudes are detected after an injective change of value ring*: for injective {lean}`f`, an
invertible matrix over {lean}`R` is a similitude exactly when its image over {lean}`S` is. -/
theorem map_mem_iff {f : R →+* S} (hf : Function.Injective f) {M : GL (l ⊕ l) R} :
    Matrix.GeneralLinearGroup.map f M ∈ GSp l S ↔ M ∈ GSp l R := by
  refine ⟨fun hM ↦ ?_, map_mem f⟩
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty l
  · exact ⟨1, Subsingleton.elim _ _⟩
  -- Entrywise, `f` carries `γ J γᵀ` to the corresponding product over `S`.
  have hN : ((M : Matrix (l ⊕ l) (l ⊕ l) R) * J l R * (M : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ).map f =
      (Matrix.GeneralLinearGroup.map f M : Matrix (l ⊕ l) (l ⊕ l) S) * J l S *
        (Matrix.GeneralLinearGroup.map f M : Matrix (l ⊕ l) (l ⊕ l) S)ᵀ := by
    simp [Matrix.map_mul, Matrix.transpose_map]
  rw [mem_iff_mul_J_mul_transpose_eq_neg_apply_smul i, ← hN] at hM
  refine (mem_iff_mul_J_mul_transpose_eq_neg_apply_smul i).2 (Matrix.map_injective hf ?_)
  dsimp only
  rw [hM, Matrix.map_smul' _ _ _ (map_mul f), map_J, Matrix.map_apply, map_neg]

variable (l) in
/-- The group morphism between similitude groups induced by a ring morphism of value rings: the
restriction of {name}`Matrix.GeneralLinearGroup.map`, which acts entrywise. -/
def map (f : R →+* S) : GSp l R →* GSp l S where
  toFun M := ⟨Matrix.GeneralLinearGroup.map f M, map_mem f M.property⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' M N := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) M.val N.val)

/-- The underlying general-linear value of the induced morphism is
{name}`Matrix.GeneralLinearGroup.map`. -/
@[simp]
theorem coe_map (f : R →+* S) (M : GSp l R) :
    ((map l f M : GSp l S) : GL (l ⊕ l) S) =
      Matrix.GeneralLinearGroup.map f (M : GL (l ⊕ l) R) :=
  (rfl)

/-- The map induced by the identity ring morphism is the identity. -/
@[simp]
theorem map_id : map l (RingHom.id R) = MonoidHom.id (GSp l R) := by
  refine MonoidHom.ext fun M ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_)
  simp

/-- The map induced by a composite of ring morphisms is the composite of the induced maps. -/
@[simp]
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    map l (g.comp f) = (map l g).comp (map l f) := by
  refine MonoidHom.ext fun M ↦ Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_)
  simp

/-- The multiplier commutes with change of value ring. -/
@[simp]
theorem multiplier_map [Nonempty l] (f : R →+* S) (M : GSp l R) :
    multiplier l S (map l f M) = Units.map f (multiplier l R M) :=
  multiplier_eq_iff.2 (map_mul_J_mul_transpose_map_eq_smul f (mul_J_mul_transpose M))

/-- The Siegel cocharacter commutes with change of value ring. -/
@[simp]
theorem map_siegelCocharacter (f : R →+* S) (c : Rˣ) :
    map l f (siegelCocharacter l R c) = siegelCocharacter l S (Units.map f c) := by
  refine Subtype.ext (Units.ext ?_)
  simp [fromBlocks_map, Matrix.map_smul', Matrix.map_one]

end Map

/-! ### Genus one -/

section GenusOne

variable [Unique l]

variable (l R)

/-- In genus one every invertible matrix is a similitude:
$`\operatorname{GSp}(2) = \operatorname{GL}_2`. -/
theorem eq_top_of_unique : GSp l R = ⊤ :=
  eq_top_iff.2 fun M _ ↦ mem_iff'.2 ⟨Matrix.GeneralLinearGroup.det M, by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact Matrix.transpose_mul_J_mul_eq_det_smul _⟩

variable {l R}

/-- In genus one the multiplier is the determinant. -/
theorem multiplier_eq_det (M : GSp l R) :
    multiplier l R M = Matrix.GeneralLinearGroup.det (M : GL (l ⊕ l) R) := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact (Matrix.transpose_mul_J_mul_eq_smul_iff.1 (transpose_mul_J_mul M)).symm

end GenusOne

/-! ### The {name}`Fin`-indexed presentation

The coordinate ring of $`\operatorname{GL}_n` is indexed by {forward_lean}`Fin n`, so the symplectic
similitude group scheme cuts its points out of $`\operatorname{GL}(\operatorname{Fin}(m + m), R)`,
with the alternating form {name}`TauCeti.JFin`. This section transports the Siegel cocharacter there
along {name}`finSumFinEquiv`. -/

section FinIndex

variable (m : ℕ)

/-- *The Siegel cocharacter in {lean}`Fin (m + m)` coordinates*:
{name}`TauCeti.GSp.siegelCocharacter`, $`c \mapsto \operatorname{diag}(1, c)` with blocks $`1` and
$`c \cdot 1`, reindexed along {name}`finSumFinEquiv` as {name}`TauCeti.JFin` is. Its matrix is
$`\operatorname{diag}(1, \ldots, 1, c, \ldots, c)`, with {lean}`m` entries $`1` followed by
{lean}`m` entries $`c`. -/
def siegelCocharacterFin : Rˣ →* GL (Fin (m + m)) R :=
  (Matrix.GeneralLinearGroup.reindex R finSumFinEquiv).toMonoidHom.comp
    ((GSp (Fin m) R).subtype.comp (siegelCocharacter (Fin m) R))

variable {m}

/-- The matrix of the Siegel cocharacter is the reindexed block matrix
$`\operatorname{diag}(1, c \cdot 1)`. -/
@[simp]
theorem coe_siegelCocharacterFin (c : Rˣ) :
    (siegelCocharacterFin m c : Matrix (Fin (m + m)) (Fin (m + m)) R) =
      (fromBlocks 1 0 0 ((c : R) • 1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  simp only [siegelCocharacterFin, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_ofClass, Subgroup.coe_subtype, Function.comp_apply,
    GeneralLinearGroup.reindex_apply, Units.coe_map, coe_siegelCocharacter,
    MulEquiv.coe_toMulEquiv, coe_reindexRingEquiv, reindex_apply]

/-- *The Siegel cocharacter scales $`J_m` by {lean}`c`*: $`\mu(c) J_m \mu(c)^T = c J_m`. -/
theorem siegelCocharacterFin_mul_JFin_mul_transpose (c : Rˣ) :
    (siegelCocharacterFin m c : Matrix (Fin (m + m)) (Fin (m + m)) R) * JFin m R *
        (siegelCocharacterFin m c : Matrix (Fin (m + m)) (Fin (m + m)) R)ᵀ =
      (c : R) • JFin m R := by
  rw [coe_siegelCocharacterFin, JFin_eq_submatrix, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, fromBlocks_one_smul_one_mul_J_mul_transpose]
  -- `(c • X).submatrix e e` is `c • X.submatrix e e`.
  exact congrFun (congrFun (submatrix_smul (c : R) (J (Fin m) R)) _) _

/-- The Siegel cocharacter in {lean}`Fin (m + m)` coordinates commutes with change of value ring. -/
@[simp]
theorem map_siegelCocharacterFin {S : Type*} [CommRing S] (f : R →+* S) (c : Rˣ) :
    Matrix.GeneralLinearGroup.map f (siegelCocharacterFin m c) =
      siegelCocharacterFin m (Units.map (f : R →* S) c) := by
  simp only [siegelCocharacterFin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← Matrix.GeneralLinearGroup.reindex_map, Subgroup.coe_subtype, ← coe_map,
    map_siegelCocharacter]

end FinIndex

end GSp

end TauCeti
