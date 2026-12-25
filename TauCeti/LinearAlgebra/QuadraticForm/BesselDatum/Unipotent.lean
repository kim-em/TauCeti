/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import TauCeti.LinearAlgebra.QuadraticForm.BesselDatum
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bessel unipotent subgroup and the Bessel character

Let $`D` be an orthogonal Bessel datum of index $`\mathcal{l}` for a quadratic form $`Q` over a ring
in which $`2` is invertible, with isotropic vectors $`e_1, \ldots, e_{\mathcal{l}}`, dual vectors
$`e_{-1}, \ldots, e_-\mathcal{l}` and anisotropic vector $`w`, and write $`B` =
{name}`QuadraticMap.associated` $`Q` and $`X = \langle e_1, \ldots, e_{\mathcal{l}}\rangle`. The
Bessel coefficient attached to $`D` integrates an automorphic form over the unipotent group
$`N_{\mathcal{l}}` of special orthogonal transformations acting trivially on the successive
quotients of the flag $`0 \subset \langle e_1\rangle \subset \cdots \subset X` and on
$`X^\perp / X`, against the character

$`n \mapsto \psi(B(n(e_2), e_{-1}) + \cdots + B(n(e_{\mathcal{l}}), e_{-(\mathcal{l}-1)}) + B(n(w), e_{-\mathcal{l}}))`

built from the adjacent flag coordinates and the pairing of $`w` with the last dual vector. This
file defines $`N_{\mathcal{l}}` and the additive homomorphism inside $`\psi`, and proves the
properties of this character that the Bessel coefficient relies on.

## Main definitions

* {forward}`TauCeti.OrthogonalBesselDatum.besselUnipotent`: the subgroup $`N_{\mathcal{l}}` of
  $`\operatorname{SO}(Q)`.
* {forward}`TauCeti.OrthogonalBesselDatum.characterVector`: the vectors
  $`e_2, \ldots, e_{\mathcal{l}}, w` whose images under $`n` are paired with
  $`e_{-1}, \ldots, e_-\mathcal{l}` in the character.
* {forward}`TauCeti.OrthogonalBesselDatum.besselCoordinate`: the homomorphism
  $`n \mapsto \sum_i B(n(\operatorname{characterVector}(i)), e_{-i})` from $`N_{\mathcal{l}}` to the
  additive group of scalars.
* {forward}`TauCeti.OrthogonalBesselDatum.besselCharacter`: its composite with an additive character
  $`\psi`.

## Main results

* {forward}`TauCeti.OrthogonalBesselDatum.besselUnipotent_eq_bot`: for $`\mathcal{l} = 0` the group
  $`N_0` is trivial.
* {forward}`TauCeti.OrthogonalBesselDatum.map_spanFlag_of_mem_besselUnipotent`: $`N_{\mathcal{l}}`
  stabilizes the flag.
* {forward}`TauCeti.OrthogonalBesselDatum.mul_mul_inv_mem_besselUnipotent`: every special orthogonal
  transformation stabilizing the flag normalizes $`N_{\mathcal{l}}`.
* {forward}`TauCeti.OrthogonalBesselDatum.besselCoordinate_mul_mul_inv`: conjugation by a special
  orthogonal transformation fixing every $`e_i`, every $`e_{-i}` and $`w` preserves the character.
* {forward}`TauCeti.OrthogonalBesselDatum.besselUnipotent_map_isometryEquiv`,
  {forward}`TauCeti.OrthogonalBesselDatum.besselCoordinate_map_isometryEquiv`: transporting the
  datum along an isometric equivalence transports $`N_{\mathcal{l}}` and the character by
  conjugation.
* {forward}`TauCeti.OrthogonalBesselDatum.transvection_mem_besselUnipotent`,
  {forward}`TauCeti.OrthogonalBesselDatum.besselCoordinate_transvection`: for $`x` orthogonal to
  every $`e_i`, the Eichler transvections $`E_{e_i, x}` lie in $`N_{\mathcal{l}}`, and
  $`E_{e_{\mathcal{l}}, x}` has coordinate $`-\operatorname{polar}(Q, w, x)`.
* {forward}`TauCeti.OrthogonalBesselDatum.besselCoordinate_surjective`,
  {forward}`TauCeti.OrthogonalBesselDatum.besselCharacter_eq_one_iff`: when $`\mathcal{l} \ne 0` and
  $`Q(w)` is a unit, the coordinate is surjective, so the Bessel character is trivial only for
  trivial $`\psi`.

## References

* D. Jiang, L. Zhang, _Arthur parameters and cuspidal automorphic modules of classical groups_,
  Ann. of Math. 191 (2020), §2.4 (the unipotent group $`N_{\mathcal{l}}` and its character).
-/

public section

open Module QuadraticMap TauCeti.QuadraticMap

namespace TauCeti

namespace OrthogonalBesselDatum

universe u v w

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-! ### Vectors orthogonal to the flag -/

/-- A vector orthogonal to every $`e_i` is orthogonal to the whole flag. -/
theorem associated_eq_zero_of_mem_spanFlag {v : M} (hv : ∀ i, associated Q (D.e i) v = 0) {j : ℕ}
    {x : M} (hx : x ∈ spanFlag R D.e j) : associated Q x v = 0 := by
  have hle : spanFlag R D.e j ≤ LinearMap.ker ((associated Q).flip v) :=
    spanFlag_le_iff.mpr fun i _ ↦ by simpa using hv i
  simpa using hle hx

/-- The dual vector $`e_{-i}` is orthogonal to $`\langle e_1, \ldots, e_{i-1}\rangle`, the
{lean}`i`-th subspace of the flag (counting {lean}`i : Fin ℓ` from $`0`). -/
theorem associated_f_eq_zero_of_mem_spanFlag {i : Fin ℓ} {x : M} (hx : x ∈ spanFlag R D.e i) :
    associated Q x (D.f i) = 0 := by
  have hle : spanFlag R D.e i ≤ LinearMap.ker ((associated Q).flip (D.f i)) :=
    spanFlag_le_iff.mpr fun k hk ↦ by simp [Fin.ne_of_lt (Fin.lt_def.mpr hk)]
  simpa using hle hx

/-! ### The Bessel unipotent subgroup -/

/-- The _Bessel unipotent subgroup_ $`N_{\mathcal{l}}` of a Bessel datum: the special orthogonal
transformations $`n` with $`n e_i - e_i \in \langle e_1, \ldots, e_{i-1}\rangle` for every $`i`
(that is,
{lean}`∀ (n : specialOrthogonalGroup Q) (i : Fin ℓ), (n : M ≃ₗ[R] M) (D.e i) - D.e i ∈ spanFlag R D.e i`
for $`i` of type {lean}`Fin ℓ`), and $`n v - v \in X = \langle e_1, \ldots, e_{\mathcal{l}}\rangle`
for every $`v` orthogonal to all of the $`e_i`. These conditions say that $`n` acts trivially on the
successive quotients of the flag $`0 \subset \langle e_1\rangle \subset \cdots \subset X` and on
$`X^\perp / X`; they describe the unipotent radical of the stabilizer of the flag. -/
def besselUnipotent : Subgroup (specialOrthogonalGroup Q) where
  carrier := {n | (∀ i : Fin ℓ, (n : M ≃ₗ[R] M) (D.e i) - D.e i ∈ spanFlag R D.e i) ∧
    ∀ v, (∀ i, associated Q (D.e i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R D.e ℓ}
  one_mem' := ⟨fun i ↦ by simp, fun v _ ↦ by simp⟩
  mul_mem' := by
    rintro n m ⟨hne, hnv⟩ ⟨hme, hmv⟩
    -- `(n * m) x - x = n (m x - x) + (n x - x)`, and `n` preserves each subspace of the flag.
    have key : ∀ x : M, ((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x - x =
        (n : M ≃ₗ[R] M) ((m : M ≃ₗ[R] M) x - x) + ((n : M ≃ₗ[R] M) x - x) := fun x ↦ by
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
      abel
    refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
    · rw [key]
      exact add_mem (apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hme i)) (hne i)
    · rw [key]
      exact add_mem (apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap)
        (fun k _ ↦ hne k) (hmv v hv)) (hnv v hv)
  inv_mem' := by
    rintro n ⟨hne, hnv⟩
    -- `n⁻¹` moves each vector only within the subspace of the flag within which `n` moves it.
    exact ⟨fun i ↦ by simpa using symm_apply_sub_mem_spanFlag hne (hne i),
      fun v hv ↦ by simpa using symm_apply_sub_mem_spanFlag hne (hnv v hv)⟩

@[simp]
theorem mem_besselUnipotent_iff {n : specialOrthogonalGroup Q} :
    n ∈ D.besselUnipotent ↔ (∀ i : Fin ℓ, (n : M ≃ₗ[R] M) (D.e i) - D.e i ∈ spanFlag R D.e i) ∧
      ∀ v, (∀ i, associated Q (D.e i) v = 0) → (n : M ≃ₗ[R] M) v - v ∈ spanFlag R D.e ℓ :=
  Iff.rfl

/-- An element of $`N_{\mathcal{l}}` moves every vector of the $`(j + 1)`-st subspace of the flag
only within the {lean}`j`-th one. -/
theorem apply_sub_mem_spanFlag_of_mem_besselUnipotent {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) {j : ℕ} {x : M} (hx : x ∈ spanFlag R D.e (j + 1)) :
    (n : M ≃ₗ[R] M) x - x ∈ spanFlag R D.e j :=
  apply_sub_mem_spanFlag (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hx

/-- The group $`N_{\mathcal{l}}` stabilizes every subspace of the flag. -/
theorem map_spanFlag_of_mem_besselUnipotent {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (j : ℕ) :
    (spanFlag R D.e j).map ((n : M ≃ₗ[R] M) : M →ₗ[R] M) = spanFlag R D.e j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx ↦
    apply_mem_spanFlag_of_sub_mem (g := (n : M ≃ₗ[R] M).toLinearMap) (fun i _ ↦ hn.1 i) hx)
    fun x hx ↦ ⟨(n : M ≃ₗ[R] M).symm x, symm_apply_mem_spanFlag hn.1 hx, by simp⟩

/-- For a Bessel datum of index $`0` the group $`N_0` is trivial. -/
@[simp]
theorem besselUnipotent_eq_bot (D : OrthogonalBesselDatum Q 0) : D.besselUnipotent = ⊥ := by
  refine eq_bot_iff.mpr fun n hn ↦ ?_
  have h := hn.2
  simp only [IsEmpty.forall_iff, forall_const, spanFlag_zero, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.mpr (Subtype.ext (LinearEquiv.ext h))

/-- Every special orthogonal transformation stabilizing each subspace of the flag normalizes the
group $`N_{\mathcal{l}}`. -/
theorem mul_mul_inv_mem_besselUnipotent {g n : specialOrthogonalGroup Q}
    (hg : ∀ j, (spanFlag R D.e j).map ((g : M ≃ₗ[R] M) : M →ₗ[R] M) = spanFlag R D.e j)
    (hn : n ∈ D.besselUnipotent) : g * n * g⁻¹ ∈ D.besselUnipotent := by
  set G : M ≃ₗ[R] M := ↑g
  -- `g` and `g⁻¹` both preserve each subspace of the flag.
  have hG : ∀ {j x}, x ∈ spanFlag R D.e j → G x ∈ spanFlag R D.e j := fun {j} x hx ↦ by
    rw [← hg j]
    exact Submodule.mem_map_of_mem hx
  have hGsymm : ∀ {j x}, x ∈ spanFlag R D.e j → G.symm x ∈ spanFlag R D.e j := fun {j} x hx ↦ by
    rw [← hg j] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have key : ∀ x : M, ((g * n * g⁻¹ : specialOrthogonalGroup Q) : M ≃ₗ[R] M) x - x =
      G ((n : M ≃ₗ[R] M) (G.symm x) - G.symm x) := fun x ↦ by
    simp [G, map_sub]
  have hGorth : ∀ x y, associated Q (G x) (G y) = associated Q x y :=
    associated_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.prop)
  refine ⟨fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [key]
    exact hG (D.apply_sub_mem_spanFlag_of_mem_besselUnipotent hn
      (hGsymm (apply_mem_spanFlag (Nat.lt_succ_self i))))
  · rw [key]
    refine hG (hn.2 _ fun i ↦ ?_)
    -- `G⁻¹ v` is orthogonal to `eᵢ`, since `G eᵢ` lies in `X` and `v` is orthogonal to `X`.
    rw [← hGorth, LinearEquiv.apply_symm_apply]
    exact D.associated_eq_zero_of_mem_spanFlag hv (hG (apply_mem_spanFlag (j := ℓ) i.isLt))

/-! ### The Bessel character -/

/-- The vectors paired with the dual vectors in the Bessel character: {lean}`D.characterVector i` is
the next vector $`e_{i+1}` of the flag when $`i + 1 < \mathcal{l}`, and the anisotropic vector
{lean}`D.w` for the last index. In the usual numbering these are $`e_2, \ldots, e_{\mathcal{l}}, w`.
-/
def characterVector (i : Fin ℓ) : M :=
  if h : (i : ℕ) + 1 < ℓ then D.e ⟨i + 1, h⟩ else D.w

@[simp]
theorem characterVector_of_lt {i : Fin ℓ} (h : (i : ℕ) + 1 < ℓ) :
    D.characterVector i = D.e ⟨i + 1, h⟩ := by
  simp [characterVector, h]

@[simp]
theorem characterVector_of_add_one_eq {i : Fin ℓ} (h : (i : ℕ) + 1 = ℓ) :
    D.characterVector i = D.w := by
  simp [characterVector, h]

/-- {lean}`D.characterVector i` is orthogonal to the dual vector it is paired with. -/
@[simp]
theorem associated_characterVector_f (i : Fin ℓ) :
    associated Q (D.characterVector i) (D.f i) = 0 := by
  unfold characterVector
  split_ifs with h
  · simp [Fin.ext_iff]
  · simp

@[simp]
theorem characterVector_map {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') (i : Fin ℓ) :
    (D.map φ).characterVector i = φ (D.characterVector i) := by
  simp only [characterVector]
  split_ifs <;> simp

/-- An element of $`N_{\mathcal{l}}` moves {lean}`D.characterVector i` only within the $`(i + 1)`-st
subspace of the flag. -/
theorem apply_characterVector_sub_mem_spanFlag {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (i : Fin ℓ) :
    (n : M ≃ₗ[R] M) (D.characterVector i) - D.characterVector i ∈ spanFlag R D.e (i + 1) := by
  by_cases h : (i : ℕ) + 1 < ℓ
  · rw [D.characterVector_of_lt h]
    exact hn.1 ⟨i + 1, h⟩
  · have h' : (i : ℕ) + 1 = ℓ := by omega
    rw [D.characterVector_of_add_one_eq h', h']
    exact hn.2 _ D.associated_e_w

/-- Each term of the Bessel character is additive on $`N_{\mathcal{l}}`. -/
private theorem associated_mul_apply_characterVector {n m : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) (hm : m ∈ D.besselUnipotent) (i : Fin ℓ) :
    associated Q (((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i) =
      associated Q ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) +
        associated Q ((m : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) := by
  -- With `x = m v - v ∈ ⟨e₁, …, e_{i+1}⟩`, `n x - x` lies in `⟨e₁, …, e_i⟩`, which `e₋ᵢ` pairs
  -- trivially, so `B ((n * m) v) e₋ᵢ = B (n v) e₋ᵢ + B x e₋ᵢ`.
  set v := D.characterVector i
  set x := (m : M ≃ₗ[R] M) v - v
  have hx : (n : M ≃ₗ[R] M) x - x ∈ spanFlag R D.e i :=
    D.apply_sub_mem_spanFlag_of_mem_besselUnipotent hn
      (D.apply_characterVector_sub_mem_spanFlag hm i)
  have heq : ((n * m : specialOrthogonalGroup Q) : M ≃ₗ[R] M) v =
      (n : M ≃ₗ[R] M) v + ((n : M ≃ₗ[R] M) x - x) + ((m : M ≃ₗ[R] M) v - v) := by
    simp only [x, Subgroup.coe_mul, mul_apply_eq_comp, map_sub]
    abel
  rw [heq]
  simp only [map_add, LinearMap.add_apply, D.associated_f_eq_zero_of_mem_spanFlag hx]
  simp [v]

/-- The _Bessel coordinate_ of a Bessel datum: the homomorphism
$`n \mapsto \sum_i B(n(\operatorname{characterVector}(i)), e_{-i})` from $`N_{\mathcal{l}}` to the
additive group of scalars, that is,
$`n \mapsto B(n(e_2), e_{-1}) + \cdots + B(n(e_{\mathcal{l}}), e_{-(\mathcal{l}-1)}) + B(n(w), e_{-\mathcal{l}})`.
The Bessel character is its composite with an additive character ({forward}`besselCharacter`). -/
noncomputable def besselCoordinate : D.besselUnipotent →* Multiplicative R where
  toFun n := Multiplicative.ofAdd
    (∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
      (D.f i))
  map_one' := by simp
  map_mul' n m := by
    rw [← ofAdd_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact D.associated_mul_apply_characterVector n.prop m.prop i

@[simp]
theorem toAdd_besselCoordinate (n : D.besselUnipotent) :
    (D.besselCoordinate n).toAdd =
      ∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i) :=
  (rfl)

/-- The _Bessel character_ of a Bessel datum attached to an additive character {lean}`ψ`:
$`n \mapsto \psi(B(n(e_2), e_{-1}) + \cdots + B(n(e_{\mathcal{l}}), e_{-(\mathcal{l}-1)}) + B(n(w), e_{-\mathcal{l}}))`
on $`N_{\mathcal{l}}`. -/
noncomputable def besselCharacter {A : Type*} [CommMonoid A] (ψ : AddChar R A) :
    D.besselUnipotent →* A :=
  ψ.toMonoidHom.comp D.besselCoordinate

@[simp]
theorem besselCharacter_apply {A : Type*} [CommMonoid A] (ψ : AddChar R A)
    (n : D.besselUnipotent) :
    D.besselCharacter ψ n =
      ψ (∑ i, associated Q (((n : specialOrthogonalGroup Q) : M ≃ₗ[R] M) (D.characterVector i))
        (D.f i)) :=
  (rfl)

/-- Conjugation by a special orthogonal transformation fixing every $`e_i`, every $`e_{-i}` and
{name}`w` preserves the Bessel coordinate. Such a transformation stabilizes the flag
({name}`TauCeti.map_spanFlag_of_apply_eq`), so it normalizes $`N_{\mathcal{l}}`
({name}`mul_mul_inv_mem_besselUnipotent`). -/
theorem besselCoordinate_mul_mul_inv {g n : specialOrthogonalGroup Q}
    (he : ∀ i, (g : M ≃ₗ[R] M) (D.e i) = D.e i) (hf : ∀ i, (g : M ≃ₗ[R] M) (D.f i) = D.f i)
    (hw : (g : M ≃ₗ[R] M) D.w = D.w) (hn : n ∈ D.besselUnipotent) :
    D.besselCoordinate
        ⟨g * n * g⁻¹, D.mul_mul_inv_mem_besselUnipotent (map_spanFlag_of_apply_eq he) hn⟩ =
      D.besselCoordinate ⟨n, hn⟩ := by
  set G : M ≃ₗ[R] M := ↑g
  have hGorth : ∀ x y, associated Q (G x) (G y) = associated Q x y :=
    associated_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.prop)
  have hv : ∀ i, G.symm (D.characterVector i) = D.characterVector i := fun i ↦ by
    rw [LinearEquiv.symm_apply_eq]
    unfold characterVector
    split_ifs
    exacts [(he _).symm, hw.symm]
  refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_apply_eq_comp, LinearEquiv.coe_inv]
  calc associated Q (G ((n : M ≃ₗ[R] M) (G.symm (D.characterVector i)))) (D.f i)
      = associated Q (G ((n : M ≃ₗ[R] M) (G.symm (D.characterVector i)))) (G (D.f i)) := by
        rw [hf i]
    _ = associated Q ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i) := by rw [hGorth, hv]

/-! ### Transport along isometric equivalences -/

section Transport

variable {Q' : QuadraticForm R N} (φ : Q.IsometryEquiv Q')

/-- Transporting a Bessel datum along an isometric equivalence {lean}`φ` transports
$`N_{\mathcal{l}}` by conjugation with {lean}`φ`. -/
theorem besselUnipotent_map_isometryEquiv :
    (D.map φ.toIsometry).besselUnipotent =
      D.besselUnipotent.map φ.specialOrthogonalGroupCongr.toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, mem_besselUnipotent_iff, mem_besselUnipotent_iff]
  have hflag : ∀ j y, y ∈ spanFlag R (D.map φ.toIsometry).e j ↔ φ.symm y ∈ spanFlag R D.e j :=
      fun j y ↦ by
    rw [spanFlag_map_e]
    refine ⟨?_, fun h ↦ ⟨φ.symm y, h, by simp⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa using hz
  simp only [hflag, map_e, map_sub,
    QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_symm_apply,
    QuadraticMap.IsometryEquiv.toIsometry_apply, QuadraticMap.IsometryEquiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h (φ u) fun i ↦ (φ.toIsometry.associated_apply (D.e i) u).trans (hu i)
  · obtain ⟨u, rfl⟩ := φ.surjective v
    simpa using h u fun i ↦ (φ.toIsometry.associated_apply (D.e i) u).symm.trans (hv i)

/-- Transporting a Bessel datum along an isometric equivalence {lean}`φ` transports its Bessel
coordinate: the coordinate of $`\varphi n \varphi^{-1}` for the transported datum is the coordinate
of {lean}`n`. -/
theorem besselCoordinate_map_isometryEquiv {n : specialOrthogonalGroup Q}
    (hn : n ∈ D.besselUnipotent) :
    (D.map φ.toIsometry).besselCoordinate
        ⟨_, (D.besselUnipotent_map_isometryEquiv φ).ge (Subgroup.mem_map_of_mem _ hn)⟩ =
      D.besselCoordinate ⟨n, hn⟩ := by
  refine congrArg Multiplicative.ofAdd (Finset.sum_congr rfl fun i _ ↦ ?_)
  simpa using φ.toIsometry.associated_apply ((n : M ≃ₗ[R] M) (D.characterVector i)) (D.f i)

end Transport

/-! ### Nontriviality of the Bessel character -/

section Transvection

variable {x : M}

/-- For a flag vector $`e_i` and a vector {lean}`x` orthogonal to every $`e_k`, the Eichler
transvection $`E_{e_i, x}` lies in $`N_{\mathcal{l}}`: it fixes every $`e_k` and moves each $`v`
orthogonal to the $`e_k` by a multiple of $`e_i`. -/
theorem transvection_mem_besselUnipotent (i : Fin ℓ) (hx : ∀ k, polar Q (D.e k) x = 0) :
    (⟨transvection Q (D.apply_e i) (hx i), transvection_mem_specialOrthogonalGroup _ _⟩ :
      specialOrthogonalGroup Q) ∈ D.besselUnipotent := by
  refine ⟨fun k ↦ ?_, fun v hv ↦ ?_⟩
  · have hk : polar Q (D.e k) (D.e i) = 0 := by
      simp [polar_eq_two_nsmul_associated]
    simp [hk, hx k]
  · have hvi : polar Q v (D.e i) = 0 := by
      rw [polar_comm, polar_eq_two_nsmul_associated, hv i, smul_zero]
    simpa [transvection_apply, hvi] using
      neg_mem (Submodule.smul_mem _ (polar Q v x)
        (apply_mem_spanFlag (R := R) (x := D.e) (j := ℓ) i.isLt))

/-- The Bessel coordinate of the Eichler transvection $`E_{e_{\mathcal{l}}, x}` attached to the last
flag vector, for {lean}`x` orthogonal to every $`e_i`, is $`-\operatorname{polar}(Q, w, x)`. -/
theorem besselCoordinate_transvection {i : Fin ℓ} (hi : (i : ℕ) + 1 = ℓ)
    (hx : ∀ k, polar Q (D.e k) x = 0) :
    D.besselCoordinate ⟨_, D.transvection_mem_besselUnipotent i hx⟩ =
      Multiplicative.ofAdd (-polar Q D.w x) := by
  refine congrArg Multiplicative.ofAdd ?_
  have hwi : polar Q D.w (D.e i) = 0 := by
    simp [polar_eq_two_nsmul_associated]
  rw [Finset.sum_eq_single i]
  · simp [D.characterVector_of_add_one_eq hi, transvection_apply, hwi]
  · intro k _ hk
    have hk' : (k : ℕ) + 1 < ℓ := by
      have := Fin.val_ne_of_ne hk
      omega
    have h₁ : polar Q (D.e ⟨k + 1, hk'⟩) (D.e i) = 0 := by
      simp [polar_eq_two_nsmul_associated]
    simp [D.characterVector_of_lt hk', h₁, hx, Fin.ext_iff]
  · simp

/-- When $`\mathcal{l} \ne 0` and $`Q(w)` is a unit (for instance over a field), the Bessel
coordinate is surjective. -/
theorem besselCoordinate_surjective (hℓ : ℓ ≠ 0) (hw : IsUnit (Q D.w)) :
    Function.Surjective D.besselCoordinate := by
  intro r
  obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective r
  let i : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hi : (i : ℕ) + 1 = ℓ := by simp only [i]; omega
  -- Take `x = c • w` with `c = -r / (2 Q w)`, so that `-polar Q w x = r`.
  set c : R := -(r * ⅟2 * hw.unit⁻¹)
  have hx : ∀ k, polar Q (D.e k) (c • D.w) = 0 := fun k ↦ by
    simp [polar_eq_two_nsmul_associated]
  refine ⟨_, (D.besselCoordinate_transvection hi hx).trans (congrArg Multiplicative.ofAdd ?_)⟩
  rw [polar_smul_right, polar_self, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  calc -(c * (2 * Q D.w)) = r * (⅟2 * 2) * (↑hw.unit⁻¹ * Q D.w) := by simp only [c]; ring
    _ = r := by simp

/-- When $`\mathcal{l} \ne 0` and $`Q(w)` is a unit, the Bessel character attached to {lean}`ψ` is
trivial only when {lean}`ψ` is. -/
theorem besselCharacter_eq_one_iff {A : Type*} [CommMonoid A] (ψ : AddChar R A) (hℓ : ℓ ≠ 0)
    (hw : IsUnit (Q D.w)) : D.besselCharacter ψ = 1 ↔ ψ = 1 := by
  refine ⟨fun h ↦ AddChar.eq_one_iff.mpr fun r ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := D.besselCoordinate_surjective hℓ hw (Multiplicative.ofAdd r)
    simpa [besselCharacter, hn] using DFunLike.congr_fun h n
  · ext n
    simp [h]

end Transvection

end OrthogonalBesselDatum

end TauCeti
