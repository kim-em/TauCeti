/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The congruence subgroup `TauCeti.GL2K0` and its bottom-row criterion.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
-- `GL₂(A)` acts on `A²` through `Matrix.mulVec`, and so on its submodules.
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.Algebra.Module.Submodule.Pointwise
-- `Subalgebra`, `Submonoid.units` and quotient modules occur in the statements below.
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
-- Non-public: the prime-power count and the lifting of unimodular rows.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index.Local
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard order $`O_0(I)` and the lattices of $`K_0(I)`

Let $`A` be a commutative ring and $`I` an ideal of $`A`. The *standard order of level $`I`* is the
subalgebra

```
O₀(I) = {(a b; c d) ∈ M₂(A) : c ∈ I}
```

of $`M_2(A)` ({forward}`TauCeti.M2O0`). When $`A` is the valuation ring of a nonarchimedean local
field and $`I = \mathfrak{p}^e`, it is the local form of an Eichler order of level
$`\mathfrak{p}^e`. Its unit group is the congruence level $`K_0(I)` of {name}`TauCeti.GL2K0`, and as
an additive group it has index $`\#(A / I)` in $`M_2(A)`, the lower-left entry modulo $`I` being the
only condition.

The level $`K_0(I)` is also the stabilizer in $`\operatorname{GL}_2(A)` of the column lattice

```
A ⊕ I = {x ∈ A² : x₁ ∈ I}
```

({forward}`TauCeti.GL2K0.lattice`), whose quotient $`A^2 / (A \oplus I)` is $`A / I`. Over a local
ring, every submodule $`L \subseteq A^2` with $`A^2 / L \cong A / I` is a translate
$`\gamma (A \oplus I)` with $`\gamma \in \operatorname{GL}_2(A)`: the quotient map $`A^2 \to A / I`
is given by a unimodular row of $`(A / I)^2`, which lifts to the bottom row of some $`\gamma^{-1}`
by {name}`TauCeti.exists_bottomRowMod_eq_of_hasStableRangeLE`. So
$`\gamma \mapsto \gamma (A \oplus I)` identifies the left cosets $`\operatorname{GL}_2(A) / K_0(I)`
with these submodules. For a discrete valuation ring with residue field of size $`q` and $`e \ge 1`
there are $`q^{e-1} (q + 1)` of them, while the additive index of $`O_0(\mathfrak{p}^e)` is $`q^e`.
For $`e = 1` these are the $`q + 1` sublattices of $`A^2` with quotient the residue field, which
index the neighbours of $`A^2` in the tree of homothety classes of lattices.

## Main definitions

* {forward}`TauCeti.M2O0` $`I`: the standard order $`O_0(I)` of $`M_2(A)`.
* {forward}`TauCeti.GL2K0.lattice` $`I`: the column lattice $`A \oplus I` of $`A^2`.
* {forward}`TauCeti.GL2K0.quotientLatticeEquiv` $`I`: the isomorphism
  $`A^2 / (A \oplus I) \simeq A / I`.
* {forward}`TauCeti.GL2K0.quotientEquivLattices` $`I`: over a local ring,
  $`\gamma K_0(I) \mapsto \gamma (A \oplus I)` is a bijection from
  $`\operatorname{GL}_2(A) / K_0(I)` onto the submodules $`L \subseteq A^2` with
  $`A^2 / L \cong A / I`.

## Main results

* {forward}`TauCeti.GL2K0.eq_units_M2O0`: $`K_0(I)` is the unit group of $`O_0(I)`.
* {forward}`TauCeti.mem_map_M2O0_iff`: the image of $`O_0(I)` in $`M_2(K)`, for an $`A`-algebra
  $`K`, consists of the matrices with entries in $`A` and lower-left entry in $`I`.
* {forward}`TauCeti.M2O0.index_toAddSubgroup`: $`[M_2(A) : O_0(I)] = \#(A / I)` as additive groups,
  and {forward}`TauCeti.M2O0.index_toAddSubgroup_maximalIdeal_pow`:
  $`[M_2(A) : O_0(\mathfrak{p}^e)] = q^e` over a discrete valuation ring.
* {forward}`TauCeti.GL2K0.stabilizer_lattice`: over every commutative ring, $`K_0(I)` is the
  stabilizer of $`A \oplus I` in $`\operatorname{GL}_2(A)`.
* {forward}`TauCeti.GL2K0.mem_orbit_lattice_iff`: over a local ring, the translates of $`A \oplus I`
  are exactly the submodules $`L \subseteq A^2` with $`A^2 / L \cong A / I`.
* {forward}`TauCeti.GL2K0.natCard_lattices` and
  {forward}`TauCeti.GL2K0.natCard_lattices_maximalIdeal_pow`: there are
  $`[\operatorname{GL}_2(A) : K_0(I)]` such submodules, which is $`q^{e-1} (q + 1)` for
  $`I = \mathfrak{p}^e` with $`e \ge 1` over a discrete valuation ring.

## References

* J. Voight, _Quaternion Algebras_, GTM 288, 23.4.1–23.4.3 (pp. 382–383) for the standard Eichler
  order $`O_0(\mathfrak{p}^e)`, and Lemma 26.4.1 and 26.4.3 (pp. 438–440) for the projective line of
  $`A / I`.
-/

public section

namespace TauCeti

open Matrix
open scoped Pointwise

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-! ### The standard order $`O_0(I)` -/

/-- The *standard order of level {lean}`I`*,
$`O_0(I) = \left\{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in M_2(A) : c \in I\right\}`: the
matrices whose lower-left entry lies in {lean}`I`. Its unit group is the congruence level $`K_0(I)`
({forward}`TauCeti.GL2K0.eq_units_M2O0`). -/
def M2O0 : Subalgebra A (Matrix (Fin 2) (Fin 2) A) where
  carrier := {M | M 1 0 ∈ I}
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at hM hN ⊢
    exact I.add_mem (I.mul_mem_right _ hM) (I.mul_mem_left _ hN)
  add_mem' hM hN := I.add_mem hM hN
  algebraMap_mem' r := by
    simp [Matrix.algebraMap_matrix_apply]

/-- $`M \in O_0(I)` exactly when its lower-left entry lies in {lean}`I`. -/
@[simp]
theorem mem_M2O0 {M : Matrix (Fin 2) (Fin 2) A} : M ∈ M2O0 I ↔ M 1 0 ∈ I :=
  Iff.rfl

/-- An invertible matrix lies in $`K_0(I)` exactly when it lies in $`O_0(I)`. -/
theorem GL2K0.mem_iff_val_mem_M2O0 {g : GL (Fin 2) A} :
    g ∈ GL2K0 I ↔ (g : Matrix (Fin 2) (Fin 2) A) ∈ M2O0 I := by
  rw [GL2K0.mem_iff, mem_M2O0]

/-- *$`K_0(I)` is the unit group of the standard order $`O_0(I)`*: an invertible matrix lies in
$`K_0(I)` exactly when it and its inverse lie in $`O_0(I)`. -/
theorem GL2K0.eq_units_M2O0 : GL2K0 I = (M2O0 I).toSubmonoid.units := by
  ext g
  simp only [Submonoid.mem_units_iff, Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring,
    ← GL2K0.mem_iff_val_mem_M2O0]
  exact ⟨fun hg ↦ ⟨hg, inv_mem hg⟩, And.left⟩

variable {I} in
/-- A matrix over an {lean}`A`-algebra {lean}`K` lies in the image of the standard order $`O_0(I)`
of $`M_2(A)` exactly when its entries come from {lean}`A` and its lower-left entry comes from
{lean}`I`. -/
theorem mem_map_M2O0_iff {K : Type*} [CommRing K] [Algebra A K] {x : Matrix (Fin 2) (Fin 2) K} :
    x ∈ (M2O0 I).map (Algebra.ofId A K).mapMatrix ↔
      x ∈ (⊥ : Subalgebra A K).matrix ∧ x 1 0 ∈ Submodule.map (Algebra.linearMap A K) I := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i j => Algebra.mem_bot.2 ⟨y i j, by simp [AlgHom.mapMatrix_apply]⟩,
      ⟨y 1 0, (mem_M2O0 I).1 hy, by simp [AlgHom.mapMatrix_apply]⟩⟩
  · rintro ⟨hx, c, hc, hcx⟩
    choose z hz using fun i j => Algebra.mem_bot.1 (hx i j)
    refine ⟨!![z 0 0, z 0 1; c, z 1 1], by simpa using hc, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz, ← hcx]

/-- *The additive index of $`O_0(I)`*: $`[M_2(A) : O_0(I)] = \#(A / I)`, the lower-left entry modulo
{lean}`I` identifying the quotient with $`A / I`. When $`A / I` is infinite both sides are $`0`. -/
theorem M2O0.index_toAddSubgroup :
    (M2O0 I).toSubmodule.toAddSubgroup.index = Nat.card (A ⧸ I) := by
  -- The lower-left entry modulo `I` is a surjective additive map with kernel `O₀(I)`.
  let φ : Matrix (Fin 2) (Fin 2) A →+ A ⧸ I :=
    (Ideal.Quotient.mk I).toAddMonoidHom.comp (Matrix.entryAddMonoidHom A 1 0)
  have hker : φ.ker = (M2O0 I).toSubmodule.toAddSubgroup := by
    ext M
    simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  have hφ : Function.Surjective φ := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Matrix.single 1 0 a, by simp [φ]⟩
  rw [← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective _ hφ,
    AddSubgroup.card_top]

/-- *$`[M_2(A) : O_0(\mathfrak{p}^e)] = q^e`* as additive groups, for a discrete valuation ring
whose residue field has $`q` elements. -/
theorem M2O0.index_toAddSubgroup_maximalIdeal_pow [IsDomain A] [IsDiscreteValuationRing A]
    (e : ℕ) :
    (M2O0 (IsLocalRing.maximalIdeal A ^ e)).toSubmodule.toAddSubgroup.index =
      Nat.card (IsLocalRing.ResidueField A) ^ e := by
  rw [M2O0.index_toAddSubgroup,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-! ### The lattice $`A \oplus I` and its stabilizer -/

namespace GL2K0

/-- The *column lattice $`A \oplus I`* of $`A^2`: the vectors whose second coordinate lies in
{lean}`I`. Its stabilizer in $`\operatorname{GL}_2(A)` is $`K_0(I)`
({forward}`TauCeti.GL2K0.stabilizer_lattice`). -/
def lattice : Submodule A (Fin 2 → A) :=
  Submodule.comap (LinearMap.proj (R := A) (φ := fun _ : Fin 2 ↦ A) 1) I

variable {I}

@[simp]
theorem mem_lattice {x : Fin 2 → A} : x ∈ lattice I ↔ x 1 ∈ I :=
  Iff.rfl

/-- $`x \in \gamma (A \oplus I)` exactly when the second coordinate of $`\gamma^{-1} x` lies in
{lean}`I`. -/
theorem mem_smul_lattice_iff {g : GL (Fin 2) A} {x : Fin 2 → A} :
    x ∈ g • lattice I ↔ (((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) *ᵥ x) 1 ∈ I :=
  -- `g⁻¹ • x` is `g⁻¹ *ᵥ x` by `Units.smul_def` and `Matrix.smul_eq_mulVec`, both `rfl`; the
  -- action of `g` on submodules is that of the matrix `g`, unfolded by the elaborator here.
  Submodule.mem_pointwise_smul_iff_inv_smul_mem

/-- Every element of $`K_0(I)` carries $`A \oplus I` into itself. -/
theorem smul_lattice_le {g : GL (Fin 2) A} (hg : g ∈ GL2K0 I) : g • lattice I ≤ lattice I := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  rw [mem_iff] at hg
  rw [mem_lattice] at hx
  rw [mem_lattice, Units.smul_def, Matrix.smul_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact I.add_mem (I.mul_mem_right _ hg) (I.mul_mem_left _ hx)

variable (I)

/-- *$`K_0(I)` is the stabilizer of the lattice $`A \oplus I`* in $`\operatorname{GL}_2(A)`, over
every commutative ring. -/
theorem stabilizer_lattice : MulAction.stabilizer (GL (Fin 2) A) (lattice I) = GL2K0 I := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ Submodule.mem_stabilizer_iff_smul_le.mpr
    ⟨smul_lattice_le hg, smul_lattice_le (inv_mem hg)⟩⟩
  -- `g • (1, 0) ∈ g • (A ⊕ I) = A ⊕ I` is the first column of `g`.
  have h : g • (Pi.single 0 1 : Fin 2 → A) ∈ g • lattice I :=
    Submodule.smul_mem_pointwise_smul _ _ _ (mem_lattice.mpr (by simp))
  rw [MulAction.mem_stabilizer_iff.mp hg, mem_lattice, Units.smul_def, Matrix.smul_eq_mulVec,
    Matrix.mulVec_single_one] at h
  simpa using h

/-! ### The quotient $`A^2 / (A \oplus I)` -/

/-- The second coordinate modulo {lean}`I`, a surjective linear map $`A^2 \to A / I` with kernel
$`A \oplus I`. -/
private theorem ker_mkQ_comp_proj :
    LinearMap.ker (I.mkQ ∘ₗ LinearMap.proj (R := A) (φ := fun _ : Fin 2 ↦ A) 1) = lattice I := by
  rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  -- `lattice I` is defined as this preimage of `I`.
  rfl

/-- *$`A^2 / (A \oplus I) \simeq A / I`*, through the second coordinate modulo {lean}`I`. -/
noncomputable def quotientLatticeEquiv : ((Fin 2 → A) ⧸ lattice I) ≃ₗ[A] A ⧸ I :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_proj I).symm).trans <|
    -- Stated as `Function.Surjective` so that `quotKerEquivOfSurjective_apply_mk` applies.
    LinearMap.quotKerEquivOfSurjective _ <| show Function.Surjective _ from fun y ↦ by
      obtain ⟨a, rfl⟩ := I.mkQ_surjective y
      exact ⟨Pi.single 1 a, by simp⟩

@[simp]
theorem quotientLatticeEquiv_mk (x : Fin 2 → A) :
    quotientLatticeEquiv I (Submodule.Quotient.mk x) = Ideal.Quotient.mk I (x 1) := by
  simp [quotientLatticeEquiv]

/-- *Every translate of $`A \oplus I` has quotient $`A / I`*, over every commutative ring:
$`A^2 / \gamma (A \oplus I) \simeq A / I` through $`\gamma^{-1}` and
{name}`TauCeti.GL2K0.quotientLatticeEquiv`. -/
theorem nonempty_quotient_smul_lattice_equiv (g : GL (Fin 2) A) :
    Nonempty (((Fin 2 → A) ⧸ g • lattice I) ≃ₗ[A] A ⧸ I) := by
  refine ⟨(Submodule.Quotient.equiv _ _ (DistribMulAction.toLinearEquiv A (Fin 2 → A) g⁻¹)
    ?_).trans (quotientLatticeEquiv I)⟩
  -- The image of `g • (A ⊕ I)` under `g⁻¹` is `A ⊕ I`.
  ext x
  rw [Submodule.mem_map_equiv, mem_smul_lattice_iff]
  simp [Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_mulVec]

/-! ### The submodules with quotient $`A / I` -/

variable {I} in
/-- *Every submodule $`L \subseteq A^2` with $`A^2 / L \cong A / I` is a translate
$`\gamma (A \oplus I)`*, over a local ring. -/
theorem exists_eq_smul_lattice [IsLocalRing A] {L : Submodule A (Fin 2 → A)}
    (e : ((Fin 2 → A) ⧸ L) ≃ₗ[A] A ⧸ I) : ∃ g : GL (Fin 2) A, L = g • lattice I := by
  -- The quotient map `f : A² → A ⧸ I` has kernel `L` and sends `x` to `∑ⱼ xⱼ vⱼ`, where `v` is its
  -- row of values on the standard basis.
  let f : (Fin 2 → A) →ₗ[A] A ⧸ I := e.toLinearMap ∘ₗ L.mkQ
  let v : Fin 2 → A ⧸ I := fun j ↦ f (Pi.single j 1)
  have hf (x : Fin 2 → A) : f x = ∑ j, Ideal.Quotient.mk I (x j) * v j := by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    congr 2
    ext k
    simp [Pi.single_apply, eq_comm]
  have hL (x : Fin 2 → A) : x ∈ L ↔ f x = 0 := by
    rw [← LinearMap.mem_ker, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  -- `f` is onto, so `v` is unimodular, and it is the bottom row of some `γ` modulo `I`.
  have hv : Module.IsUnimodular (A ⧸ I) v := by
    obtain ⟨x, hx⟩ := (e.surjective.comp L.mkQ_surjective) 1
    refine TauCeti.Module.isUnimodular_pi_iff.mpr ⟨fun j ↦ Ideal.Quotient.mk I (x j), ?_⟩
    have hx' : f x = 1 := by simpa [f] using hx
    rw [hf] at hx'
    simpa [mul_comm] using hx'
  have hstable := (hasStableRangeLE_one_of_isLocalRing A).of_surjective
    (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨γ, hγ⟩ := exists_bottomRowMod_eq_of_hasStableRangeLE I hstable hv
  have hγv (j : Fin 2) : v j = Ideal.Quotient.mk I ((γ : Matrix (Fin 2) (Fin 2) A) 1 j) :=
    (congrFun hγ j).symm.trans (bottomRowMod_apply I γ j)
  -- So `x ∈ L ↔ f x = 0 ↔ (γ x)₁ ∈ I ↔ x ∈ γ⁻¹ (A ⊕ I)`.
  refine ⟨γ⁻¹, SetLike.ext fun x ↦ ?_⟩
  rw [hL, hf, mem_smul_lattice_iff, inv_inv, ← Ideal.Quotient.eq_zero_iff_mem]
  simp [hγv, Matrix.mulVec, dotProduct, mul_comm]

/-- *The translates of $`A \oplus I` are the submodules with quotient $`A / I`*: over a local ring,
a submodule $`L \subseteq A^2` lies in the $`\operatorname{GL}_2(A)`-orbit of $`A \oplus I` exactly
when $`A^2 / L \cong A / I`. -/
theorem mem_orbit_lattice_iff [IsLocalRing A] {L : Submodule A (Fin 2 → A)} :
    L ∈ MulAction.orbit (GL (Fin 2) A) (lattice I) ↔
      Nonempty (((Fin 2 → A) ⧸ L) ≃ₗ[A] A ⧸ I) := by
  refine ⟨?_, fun ⟨e⟩ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact nonempty_quotient_smul_lattice_equiv I g
  · obtain ⟨g, rfl⟩ := exists_eq_smul_lattice e
    exact ⟨g, rfl⟩

/-- *$`\operatorname{GL}_2(A) / K_0(I)` is the set of submodules of $`A^2` with quotient $`A / I`*:
over a local ring, $`\gamma K_0(I) \mapsto \gamma (A \oplus I)` is a bijection. For a discrete
valuation ring and $`I = \mathfrak{p}^e` these are the sublattices $`L \subseteq A^2` with cyclic
quotient $`A^2 / L \cong A / \mathfrak{p}^e`. -/
noncomputable def quotientEquivLattices [IsLocalRing A] :
    GL (Fin 2) A ⧸ GL2K0 I ≃
      {L : Submodule A (Fin 2 → A) // Nonempty (((Fin 2 → A) ⧸ L) ≃ₗ[A] A ⧸ I)} :=
  (Subgroup.quotientEquivOfEq (stabilizer_lattice I).symm).trans <|
    (MulAction.orbitEquivQuotientStabilizer _ (lattice I)).symm.trans <|
      Equiv.subtypeEquivRight fun _ ↦ mem_orbit_lattice_iff I

@[simp]
theorem coe_quotientEquivLattices_mk [IsLocalRing A] (g : GL (Fin 2) A) :
    (quotientEquivLattices I (QuotientGroup.mk g) : Submodule A (Fin 2 → A)) = g • lattice I := by
  simp [quotientEquivLattices, Subgroup.quotientEquivOfEq_mk]

/-- *The number of submodules of $`A^2` with quotient $`A / I`* is the index
$`[\operatorname{GL}_2(A) : K_0(I)]`, over a local ring. -/
theorem natCard_lattices [IsLocalRing A] :
    Nat.card {L : Submodule A (Fin 2 → A) // Nonempty (((Fin 2 → A) ⧸ L) ≃ₗ[A] A ⧸ I)} =
      (GL2K0 I).index := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientEquivLattices I)]

open _root_.IsLocalRing in
/-- *There are $`q^{e-1} (q + 1)` sublattices of $`A^2` with quotient $`A / \mathfrak{p}^e`*, for a
discrete valuation ring whose residue field has $`q` elements and $`e \ge 1`. For $`e = 1` these are
the $`q + 1` sublattices with quotient the residue field. -/
theorem natCard_lattices_maximalIdeal_pow [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] {e : ℕ} (he : e ≠ 0) :
    Nat.card {L : Submodule A (Fin 2 → A) //
        Nonempty (((Fin 2 → A) ⧸ L) ≃ₗ[A] A ⧸ maximalIdeal A ^ e)} =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) + 1) := by
  rw [natCard_lattices, GL2K0.index_maximalIdeal_pow he]

end GL2K0

end TauCeti
