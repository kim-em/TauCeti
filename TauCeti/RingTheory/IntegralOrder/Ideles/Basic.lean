/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite ideles of an order and the lattices they define

Let $`A` be a Dedekind domain with fraction field $`F`, let $`B` be an $`F`-algebra (not necessarily
commutative), and let $`\Lambda` be an $`A`-subalgebra of $`B` spanning $`B` over $`F`, for instance
an $`A`-order in $`B`. For a height-one prime $`v` of $`A` write $`\mathcal{O}_v` for the ring of
integers of the completion $`F_v`. We take $`B_v = \mathcal{O}_v \otimes_{A} B` as the completion of
$`B` at $`v`: since every nonzero element of $`A` acts invertibly on $`B`, it is canonically
$`F_v \otimes_{F} B`. The completion of $`\Lambda` is its image $`\Lambda_v = \mathcal{O}_v \Lambda`
in $`B_v`, the $`\mathcal{O}_v`-subalgebra the base change of $`\Lambda` to $`\mathcal{O}_v`.

The finite idele group $`J_f(\Lambda)` is the restricted product of the unit groups $`B_v^x` with
respect to the unit groups $`\Lambda_v^x`, and $`U_f(\Lambda) \subseteq J_f(\Lambda)` is the
subgroup of ideles with every component in $`\Lambda_v^x`. Units of $`B` map diagonally to
$`J_f(\Lambda)`.

To a finite idele $`\alpha` we attach the $`A`-submodule
$`I(\alpha) = B \cap \prod_v \alpha_v \Lambda_v` of $`B` ({forward}`TauCeti.OrderIdeles.lattice`), a
right $`\Lambda`-module glued from the local lattices $`\alpha_v \Lambda_v` with
{name}`TauCeti.glueCompletions`. Since $`\Lambda` spans $`B`, $`I(\alpha)` spans $`B` over $`F`, its
completion at every $`v` is exactly $`\alpha_v \Lambda_v`, $`I(\alpha) = I(\beta)` exactly when
$`\alpha U_f(\Lambda) = \beta U_f(\Lambda)`, and left multiplication by a unit $`b` of $`B` carries
$`I(\alpha)` onto $`I(b\alpha)`. The identity idele recovers $`\Lambda`. Whenever $`\Lambda` is an
order, every $`I(\alpha)` is finitely generated over $`A` and hence a full $`A`-lattice in $`B`.
Restricted ideles thus act on full lattices by prescribing all their completions; this is the input
for describing locally free lattices over an order by idele double cosets. The local lattices
$`\alpha_v \Lambda_v` are pointwise translates $`\alpha_v \cdot \Lambda_v` of submodules.

Left $`\Lambda`-lattices are obtained by applying the construction to
$`\Lambda^{\mathrm{op}} \subseteq B^{mop}`: a right $`\Lambda^{\mathrm{op}}`-lattice in $`B^{mop}`
is the same as a left $`\Lambda`-lattice in $`B`, with the same $`A`-module structure. For a finite
idele $`\alpha` of $`\Lambda^{\mathrm{op}}`, the left lattice
{forward}`TauCeti.OrderIdeles.leftLattice` is $`I(\alpha)` read in $`B`; left multiplication by
$`\Lambda` preserves it and principal ideles of $`B^{mop}` act on it by right multiplication.

When $`F = K` is a number field and $`A = \mathcal{O}_K`, the full idele group $`J(\Lambda)` adjoins
the archimedean factors: it is the product of $`\prod_{v \mid \infty} (K_v \otimes_{K} B)^x` with
$`J_f(\Lambda)`, and its unit subgroup $`U(\Lambda)` is all of $`(K_v \otimes_{K} B)^x` at every
infinite place. The lattice of a full idele is that of its finite part, so $`U(\Lambda)` is exactly
the stabiliser of the lattices: $`I(\alpha) = I(\beta)` if and only if
$`\alpha U(\Lambda) = \beta U(\Lambda)`.

## Main definitions

* {forward}`TauCeti.OrderIdeles.FiniteIdeles` of $`F` and $`\Lambda`: the finite idele group
  $`J_f(\Lambda)`.
* {forward}`TauCeti.OrderIdeles.unitIdeles` of $`F` and $`\Lambda`: the subgroup $`U_f(\Lambda)` of
  unit ideles.
* {forward}`TauCeti.OrderIdeles.principal` of $`F`, $`\Lambda` and a spanning hypothesis: the
  diagonal map a monoid homomorphism from $`B^\times` to $`J_f(\Lambda)`.
* {forward}`TauCeti.OrderIdeles.lattice` of $`F`, $`\Lambda` and $`\alpha`: the lattice
  $`I(\alpha) = B \cap \prod_v \alpha_v \Lambda_v`.
* {forward}`TauCeti.OrderIdeles.leftLattice` of $`F`, $`\Lambda` and $`\alpha`: the left
  $`\Lambda`-lattice of a finite idele $`\alpha` of $`\Lambda^{\mathrm{op}}`.
* {forward}`TauCeti.OrderIdeles.Ideles` of $`K` and $`\Lambda`: the idele group $`J(\Lambda)` over
  a number field $`K`, with its unit subgroup {forward}`TauCeti.OrderIdeles.Ideles.unitIdeles` and
  principal ideles {forward}`TauCeti.OrderIdeles.Ideles.principal`.

## Main results

* {forward}`TauCeti.OrderIdeles.baseChange_lattice`: the completion of $`I(\alpha)` at $`v` is
  $`\alpha_v \Lambda_v`.
* {forward}`TauCeti.OrderIdeles.lattice_eq_lattice_iff`: $`I(\alpha) = I(\beta)` if and only if
  $`\alpha^{-1} \beta \in U_f(\Lambda)`.
* {forward}`TauCeti.OrderIdeles.lattice_principal_mul`: $`I(b\alpha) = b I(\alpha)` for a unit $`b`
  of $`B`.
* {forward}`TauCeti.OrderIdeles.lattice_one`: $`I(1) = \Lambda` when $`A` is not a field.
* {forward}`TauCeti.OrderIdeles.lattice_one_of_span`: $`I(1) = \Lambda` whenever $`\Lambda` spans
  $`B` over $`F`.
* {forward}`TauCeti.OrderIdeles.lattice_mul`: $`I(\alpha\beta) = I(\alpha) I(\beta)` when $`B` is
  commutative and $`\Lambda` spans it.
* {forward}`TauCeti.OrderIdeles.lattice_mulSingle_principal`: an idele equal to a unit $`b` of $`B`
  at one place and to $`1` elsewhere has lattice $`b \Lambda`, provided $`b` is a unit of
  $`\Lambda_v` at every other place.
* {forward}`TauCeti.OrderIdeles.mul_mem_lattice`: $`I(\alpha)` is a right $`\Lambda`-module.
* {forward}`TauCeti.OrderIdeles.isFullLattice_lattice`: when $`\Lambda` is an order, $`I(\alpha)` is
  a full $`A`-lattice in $`B`.
* {forward}`TauCeti.OrderIdeles.map_op_leftLattice`: the left lattice of $`\alpha`, carried to
  $`B^{mop}`, is the right $`\Lambda^{\mathrm{op}}`-lattice $`I(\alpha)`.
* {forward}`TauCeti.OrderIdeles.mul_mem_leftLattice`,
  {forward}`TauCeti.OrderIdeles.isFullLattice_leftLattice`: it is a left $`\Lambda`-module, and a
  full $`A`-lattice when $`\Lambda` is an order.
* {forward}`TauCeti.OrderIdeles.leftLattice_eq_leftLattice_iff`,
  {forward}`TauCeti.OrderIdeles.leftLattice_principal_mul`: unit and principal change for left
  lattices.
* {forward}`TauCeti.OrderIdeles.Ideles.lattice_eq_lattice_iff`: for full ideles,
  $`I(\alpha) = I(\beta)` if and only if $`\alpha^{-1} \beta \in U(\Lambda)`.
* {forward}`TauCeti.OrderIdeles.Ideles.lattice_principal_mul`: $`I(b\alpha) = b I(\alpha)` for full
  ideles.

## References

* A. Fröhlich, _Locally free modules over arithmetic orders_, J. Reine Angew. Math. 274/275
  (1975), 112–138, §2, (2.2), and §5.
* J. Voight, _Quaternion Algebras_, Graduate Texts in Mathematics 288, Springer, 2021,
  Chapter 9 (the local–global dictionary for lattices).
-/

public section

open TensorProduct IsDedekindDomain Submodule
open scoped RestrictedProduct Pointwise

namespace TauCeti.OrderIdeles

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] (Λ : Subalgebra A B)

/-- The *finite idele group* $`J_f(\Lambda)` of {lean}`B` relative to {lean}`Λ`: the restricted
product of the unit groups $`(\mathcal{O}_v \otimes_{A} B)^x` with respect to the unit groups of the
completions $`\Lambda_v`. -/
abbrev FiniteIdeles : Type _ :=
  Πʳ v : HeightOneSpectrum A,
    [(v.adicCompletionIntegers F ⊗[A] B)ˣ,
      (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units]

/-- In a commutative algebra the finite idele group is commutative, so every subgroup is normal. -/
instance {E : Type*} [CommRing E] [Algebra A E] {S : Subalgebra A E} :
    IsMulCommutative (FiniteIdeles F S) :=
  -- Inference sees the restricted product's own multiplication instead of `CommMagma.toMul`.
  @CommMagma.to_isCommutative (FiniteIdeles F S) inferInstance

/-- The subgroup $`U_f(\Lambda)` of *unit ideles*: the finite ideles with every component a unit of
$`\Lambda_v`. -/
def unitIdeles : Subgroup (FiniteIdeles F Λ) where
  carrier := {α | ∀ v, α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units}
  mul_mem' hα hβ v := mul_mem (hα v) (hβ v)
  one_mem' _ := one_mem _
  inv_mem' hα v := inv_mem (hα v)

variable {F Λ}

@[simp]
theorem mem_unitIdeles {α : FiniteIdeles F Λ} :
    α ∈ unitIdeles F Λ ↔ ∀ v, α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units :=
  Iff.rfl

variable (F Λ) in
/-- The *lattice of a finite idele*: $`I(\alpha) = B \cap \prod_v \alpha_v \Lambda_v`, the elements
of {lean}`B` whose image in $`\mathcal{O}_v \otimes_{A} B` lies in $`\alpha_v \Lambda_v` for every
$`v`. -/
noncomputable def lattice (α : FiniteIdeles F Λ) : Submodule A B :=
  glueCompletions F fun v ↦ α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))

@[simp]
theorem mem_lattice_iff {α : FiniteIdeles F Λ} {x : B} :
    x ∈ lattice F Λ α ↔
      ∀ v : HeightOneSpectrum A, ↑(α v)⁻¹ * ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] x) ∈
        Λ.baseChange (v.adicCompletionIntegers F) := by
  simp only [lattice, mem_glueCompletions]
  exact forall_congr' fun v ↦ Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := α v)

/-- *$`I(\alpha)` is a right {lean}`Λ`-module.* -/
theorem mul_mem_lattice {α : FiniteIdeles F Λ} {x y : B} (hx : x ∈ lattice F Λ α) (hy : y ∈ Λ) :
    x * y ∈ lattice F Λ α := by
  rw [mem_lattice_iff] at hx ⊢
  intro v
  have := mul_mem (hx v) (Subalgebra.tmul_mem_baseChange hy 1)
  rwa [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at this

/-- If {lean}`A` is a field, it has no height-one primes and every idele lattice is all of
{lean}`B`. -/
theorem lattice_eq_top_of_isField (hA : IsField A) (γ : FiniteIdeles F Λ) :
    lattice F Λ γ = ⊤ := by
  have : IsEmpty (HeightOneSpectrum A) :=
    ⟨fun v ↦ Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA⟩
  ext x
  simp [mem_lattice_iff]

/-- *The identity idele gives {lean}`Λ`* when {lean}`A` is not a field. -/
@[simp]
theorem lattice_one (hA : ¬IsField A) : lattice F Λ 1 = Subalgebra.toSubmodule Λ := by
  conv_rhs => rw [← glueCompletions_baseChange (K := F) hA (Subalgebra.toSubmodule Λ)]
  ext x
  simp [mem_lattice_iff, mem_glueCompletions, ← Subalgebra.toSubmodule_baseChange]

variable [Algebra F B] [IsScalarTower A F B]

/-- The identity idele recovers any subalgebra spanning {lean}`B` over {lean}`F`, even if {lean}`A`
is a field. -/
theorem lattice_one_of_span (hΛ : span F (Λ : Set B) = ⊤) :
    lattice F Λ 1 = Λ.toSubmodule := by
  by_cases hA : IsField A
  · have hs := (IsFractionRing.surjective_iff_isField (R := A) (K := F)).mpr hA
    have ht := restrictScalars_span A F hs (Λ.toSubmodule : Set B)
    rw [span_eq, Subalgebra.coe_toSubmodule, hΛ, restrictScalars_top] at ht
    rw [lattice_eq_top_of_isField hA, ht]
  exact lattice_one hA

variable (F Λ) in
/-- The *principal ideles*: a unit $`b` of {lean}`B` has components $`1 \otimes b`, which are units
of $`\Lambda_v` for all but finitely many $`v` when {lean}`Λ` spans {lean}`B`. -/
noncomputable def principal (hΛ : span F (Λ : Set B) = ⊤) : Bˣ →* FiniteIdeles F Λ where
  toFun b := .mk (fun v ↦ Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[A] v.adicCompletionIntegers F ⊗[A] B).toMonoidHom b) <| by
    filter_upwards [eventually_one_tmul_mem_baseChange (N := Subalgebra.toSubmodule Λ) hΛ (b : B),
      eventually_one_tmul_mem_baseChange (N := Subalgebra.toSubmodule Λ) hΛ (↑b⁻¹ : B)]
      with v h₁ h₂
    exact ⟨h₁, h₂⟩
  map_one' := RestrictedProduct.ext _ _ fun _ ↦ Units.ext (by simp)
  map_mul' _ _ := RestrictedProduct.ext _ _ fun _ ↦ Units.ext (by simp)

@[simp]
theorem coe_principal_apply (hΛ : span F (Λ : Set B) = ⊤) (b : Bˣ) (v : HeightOneSpectrum A) :
    ((principal F Λ hΛ b v : (v.adicCompletionIntegers F ⊗[A] B)ˣ) :
      v.adicCompletionIntegers F ⊗[A] B) = 1 ⊗ₜ (b : B) :=
  (rfl)

/-- A single nonzero $`a \in A` makes $`a \cdot \alpha_v^{-1}` integral at every $`v`. -/
theorem exists_ne_zero_forall_smul_inv_mem_baseChange (hΛ : span F (Λ : Set B) = ⊤)
    (α : FiniteIdeles F Λ) :
    ∃ a : A, a ≠ 0 ∧
      ∀ v, a • (↑(α v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B) ∈
        Λ.baseChange (v.adicCompletionIntegers F) := by
  classical
  -- Off a finite set `S` of places the components are units of `Λ_v`; take the product of
  -- denominators of `α_v⁻¹` over `S`.
  have hS := Filter.eventually_cofinite.1 α.eventually
  set S := hS.toFinset
  choose c hc0 hc using fun v ↦
    (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange F hΛ
      (↑(α v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B)
  refine ⟨∏ v ∈ S, c v, Finset.prod_ne_zero_iff.2 fun v _ ↦ hc0 v, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [← Finset.mul_prod_erase S c hv, mul_comm, mul_smul]
    exact (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ (hc v)
  · refine (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ ?_
    have : α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
      simpa [S] using hv
    exact this.2

/-- $`I(\alpha)` spans {lean}`B` over {lean}`F`. -/
theorem span_lattice (hΛ : span F (Λ : Set B) = ⊤) (α : FiniteIdeles F Λ) :
    span F (lattice F Λ α : Set B) = ⊤ := by
  obtain ⟨a, ha, hav⟩ := exists_ne_zero_forall_smul_inv_mem_baseChange hΛ α
  have ha' : algebraMap A F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha
  refine eq_top_iff.2 (hΛ.ge.trans (span_le.2 fun x hx ↦ ?_))
  -- `a • x ∈ I(α)`, and `x = a⁻¹ • (a • x)`.
  have hmem : a • x ∈ lattice F Λ α := by
    refine mem_lattice_iff.2 fun v ↦ ?_
    have := mul_mem (hav v) (Subalgebra.tmul_mem_baseChange hx 1)
    rwa [smul_mul_assoc, ← mul_smul_comm, ← tmul_smul] at this
  rw [← algebraMap_smul F a x] at hmem
  exact (smul_mem_iff _ ha').1 (subset_span (R := F) hmem)

/-- *The completions of $`I(\alpha)`.* The completion of $`I(\alpha)` at every {lean}`v` is
$`\alpha_v \Lambda_v`. -/
theorem baseChange_lattice (hΛ : span F (Λ : Set B) = ⊤) (α : FiniteIdeles F Λ)
    (v : HeightOneSpectrum A) :
    (lattice F Λ α).baseChange (v.adicCompletionIntegers F) =
      α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)) :=
  baseChange_glueCompletions (span_lattice hΛ α) v

/-- *Unit change.* $`I(\alpha) = I(\beta)` exactly when $`\alpha U_f(\Lambda) = \beta U_f(\Lambda)`,
that is, when $`\alpha^{-1} \beta` is a unit idele. -/
theorem lattice_eq_lattice_iff (hΛ : span F (Λ : Set B) = ⊤) {α β : FiniteIdeles F Λ} :
    lattice F Λ α = lattice F Λ β ↔ α⁻¹ * β ∈ unitIdeles F Λ := by
  simp only [mem_unitIdeles, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
    ← Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← baseChange_lattice hΛ, ← baseChange_lattice hΛ, h]
  · simp only [lattice, h]

/-- *Principal change.* Left multiplication by a unit {lean}`b` of {lean}`B` carries $`I(\alpha)`
onto $`I(b\alpha)`. -/
theorem lattice_principal_mul (hΛ : span F (Λ : Set B) = ⊤) (b : Bˣ) (α : FiniteIdeles F Λ) :
    lattice F Λ (principal F Λ hΛ b * α) =
      b • lattice F Λ α := by
  ext x
  refine Iff.trans ?_ (Submodule.mem_pointwise_smul_iff_inv_smul_mem
    (N := lattice F Λ α) (g := b) (x := x)).symm
  rw [mem_lattice_iff, mem_lattice_iff]
  simp only [Units.smul_def, smul_eq_mul]
  refine forall_congr' fun v ↦ ?_
  have hb : (↑(principal F Λ hΛ b v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B) = 1 ⊗ₜ ↑b⁻¹ := by
    rw [← RestrictedProduct.inv_apply, ← map_inv, coe_principal_apply]
  rw [RestrictedProduct.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc, hb,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Multiplication of finite ideles induces multiplication of their intersection lattices. -/
theorem lattice_mul {E : Type*} [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
    {Λ : Subalgebra A E} (hΛ : span F (Λ : Set E) = ⊤) (α β : FiniteIdeles F Λ) :
    lattice F Λ (α * β) = lattice F Λ α * lattice F Λ β := by
  by_cases hA : IsField A
  · simp only [lattice_eq_top_of_isField hA]
    exact (Subalgebra.isIdempotentElem_toSubmodule (⊤ : Subalgebra A E)).symm
  rw [eq_iff_forall_baseChange_adicCompletionIntegers_eq F hA]
  intro v
  simp only [baseChange_mul, baseChange_lattice hΛ, RestrictedProduct.mul_apply, Units.smul_def,
    Units.val_mul, smul_mul_smul_comm,
    (Subalgebra.isIdempotentElem_toSubmodule _).eq]

/-- *Ideles concentrated at one place.* Let {lean}`b` be a unit of {lean}`B` whose image is a unit
of $`\Lambda_v` at every place $`v \ne w`. The idele which is {lean}`b` at {lean}`w` and $`1`
elsewhere has lattice $`b \Lambda`. -/
theorem lattice_mulSingle_principal [DecidableEq (HeightOneSpectrum A)]
    (hΛ : span F (Λ : Set B) = ⊤) {w : HeightOneSpectrum A} {b : Bˣ}
    (hb : ∀ v ≠ w, principal F Λ hΛ b v ∈
      (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units) :
    lattice F Λ (.mulSingle _ w (principal F Λ hΛ b w)) = b • Subalgebra.toSubmodule Λ := by
  rw [← lattice_one_of_span hΛ,
    ← lattice_principal_mul hΛ, mul_one, lattice_eq_lattice_iff hΛ]
  intro v
  rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
  rcases eq_or_ne v w with rfl | hv
  · rw [RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
    exact one_mem _
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hv, inv_one, one_mul]
    exact hb v hv

/-- *$`I(\alpha)` is a full lattice.* When {lean}`Λ` is an {lean}`A`-order in {lean}`B`,
$`I(\alpha)` is finitely generated over {lean}`A` and spans {lean}`B` over {lean}`F`. -/
theorem isFullLattice_lattice (hΛ : IntegralOrder.IsOrder F Λ)
    (α : FiniteIdeles F Λ) : (lattice F Λ α).IsFullLattice F := by
  refine { toIsLattice := IsLattice.of_fg F ?_, span_eq_top := span_lattice hΛ.span_eq_top α }
  have hfg := (IntegralOrder.isOrder_iff_isFullLattice.1 hΛ).fg
  -- Some nonzero `a ∈ A` makes every `a • α_v` integral, so that `a • I(α) ⊆ I(1) = Λ`.
  obtain ⟨a, ha, hav⟩ := exists_ne_zero_forall_smul_inv_mem_baseChange hΛ.span_eq_top α⁻¹
  have ha' : algebraMap A F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha
  have hinj : Function.Injective (LinearMap.lsmul A B a) := by
    intro x y hxy
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, ← algebraMap_smul F a x,
      ← algebraMap_smul F a y] at hxy
    exact smul_right_injective B ha' hxy
  refine fg_of_fg_map_injective _ hinj (hfg.of_le ?_)
  rw [← lattice_one_of_span hΛ.span_eq_top]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_lattice_iff.2 fun v ↦ ?_
  have := mul_mem (hav v) (mem_lattice_iff.1 hx v)
  simpa [smul_mul_assoc, tmul_smul] using this

end TauCeti.OrderIdeles

/-! ### Left lattices through the opposite algebra -/

namespace TauCeti.OrderIdeles

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] (Λ : Subalgebra A B)

/-- The *left lattice of a finite idele of $`\Lambda^{\mathrm{op}}`*: the lattice
$`I(\alpha) \subseteq B^{mop}` of a finite idele {lean}`α` of the opposite subalgebra
$`\Lambda^{\mathrm{op}} \subseteq B^{mop}`, read in {lean}`B`. A right
$`\Lambda^{\mathrm{op}}`-lattice in $`B^{mop}` is a left {lean}`Λ`-lattice in {lean}`B`, so this is
how ideles describe left {lean}`Λ`-lattices. -/
noncomputable def leftLattice (α : FiniteIdeles F Λ.op) : Submodule A B :=
  (lattice F Λ.op α).comap ((MulOpposite.opLinearEquiv A : B ≃ₗ[A] Bᵐᵒᵖ) : B →ₗ[A] Bᵐᵒᵖ)

variable {F Λ}

@[simp]
theorem mem_leftLattice_iff {α : FiniteIdeles F Λ.op} {x : B} :
    x ∈ leftLattice F Λ α ↔ MulOpposite.op x ∈ lattice F Λ.op α :=
  Iff.rfl

/-- *Opposite convention.* The left lattice of {lean}`α`, carried to $`B^{mop}`, is the right
$`\Lambda^{\mathrm{op}}`-lattice $`I(\alpha)`; in particular its completion at $`v` is
$`\alpha_v \Lambda^{\mathrm{op}}_v` by {name}`TauCeti.OrderIdeles.baseChange_lattice`. -/
theorem map_op_leftLattice (α : FiniteIdeles F Λ.op) :
    (leftLattice F Λ α).map ((MulOpposite.opLinearEquiv A : B ≃ₗ[A] Bᵐᵒᵖ) : B →ₗ[A] Bᵐᵒᵖ) =
      lattice F Λ.op α :=
  Submodule.map_comap_eq_of_surjective (MulOpposite.opLinearEquiv A).surjective _

/-- *The left lattice is a left {lean}`Λ`-module.* -/
theorem mul_mem_leftLattice {α : FiniteIdeles F Λ.op} {x y : B} (hy : y ∈ Λ)
    (hx : x ∈ leftLattice F Λ α) : y * x ∈ leftLattice F Λ α :=
  mul_mem_lattice (Λ := Λ.op) hx hy

/-- *The identity idele of $`\Lambda^{\mathrm{op}}` gives {lean}`Λ`* when {lean}`A` is not a field.
-/
@[simp]
theorem leftLattice_one (hA : ¬IsField A) : leftLattice F Λ 1 = Subalgebra.toSubmodule Λ := by
  ext x
  simp [lattice_one hA]

/-- *The left lattice is a full lattice.* When {lean}`Λ` is an {lean}`A`-order in {lean}`B`, the
left lattice of every finite idele of $`\Lambda^{\mathrm{op}}` is a full {lean}`A`-lattice in
{lean}`B`. -/
theorem isFullLattice_leftLattice [Algebra F B] [IsScalarTower A F B]
    (hΛ : IntegralOrder.IsOrder F Λ) (α : FiniteIdeles F Λ.op) :
    (leftLattice F Λ α).IsFullLattice F := by
  have := isFullLattice_lattice (IntegralOrder.isOrder_op_iff.2 hΛ) α
  convert Submodule.isFullLattice_map (lattice F Λ.op α)
    (MulOpposite.opLinearEquiv F : B ≃ₗ[F] Bᵐᵒᵖ).symm.toLinearMap
    (MulOpposite.opLinearEquiv F).symm.surjective
  ext x
  simp [Submodule.mem_map, MulOpposite.op_surjective.exists]

variable [Algebra F B] [IsScalarTower A F B]

/-- *Unit change for left lattices.* The left lattices of {lean}`α` and {lean}`β` agree exactly when
$`\alpha^{-1} \beta` is a unit idele of $`\Lambda^{\mathrm{op}}`. -/
theorem leftLattice_eq_leftLattice_iff (hΛ : span F (Λ.op : Set Bᵐᵒᵖ) = ⊤)
    {α β : FiniteIdeles F Λ.op} :
    leftLattice F Λ α = leftLattice F Λ β ↔ α⁻¹ * β ∈ unitIdeles F Λ.op := by
  rw [← lattice_eq_lattice_iff hΛ]
  exact (Submodule.comap_injective_of_surjective (MulOpposite.opLinearEquiv A).surjective).eq_iff

/-- *Principal change for left lattices.* A unit {lean}`b` of $`B^{mop}` carries the left lattice of
{lean}`α` onto that of $`b\alpha` by right multiplication with {lean}`b` read in {lean}`B`. -/
theorem leftLattice_principal_mul (hΛ : span F (Λ.op : Set Bᵐᵒᵖ) = ⊤) (b : (Bᵐᵒᵖ)ˣ)
    (α : FiniteIdeles F Λ.op) :
    leftLattice F Λ (principal F Λ.op hΛ b * α) =
      (leftLattice F Λ α).map (LinearMap.mulRight A (b : Bᵐᵒᵖ).unop) := by
  ext x
  rw [mem_leftLattice_iff, lattice_principal_mul]
  refine (Submodule.mem_pointwise_smul_iff_inv_smul_mem (N := lattice F Λ.op α) (g := b)).trans ?_
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨x * (↑b⁻¹ : Bᵐᵒᵖ).unop, hx, ?_⟩
    simp [mul_assoc, ← MulOpposite.unop_mul]
  · rintro ⟨y, hy, rfl⟩
    simpa [Units.smul_def, mul_assoc] using hy

end TauCeti.OrderIdeles

/-! ### Ideles of an order in an algebra over a number field -/

namespace TauCeti.OrderIdeles

open NumberField

variable (K : Type*) [Field K] [NumberField K] {B : Type*} [Ring B] [Algebra K B]
  [Algebra (𝓞 K) B] (Λ : Subalgebra (𝓞 K) B)

/-- The *idele group* $`J(\Lambda)` of a {lean}`K`-algebra {lean}`B` relative to an
$`\mathcal{O}_K`-subalgebra {lean}`Λ`, for a number field {lean}`K`: the product of the units
$`(K_v \otimes_{K} B)^x` over the infinite places $`v` of {lean}`K` with the finite idele group
$`J_f(\Lambda)`. -/
abbrev Ideles : Type _ :=
  (Π v : InfinitePlace K, (v.Completion ⊗[K] B)ˣ) × FiniteIdeles K Λ

namespace Ideles

/-- The subgroup $`U(\Lambda)` of *unit ideles* of $`J(\Lambda)`: all of $`(K_v \otimes_{K} B)^x` at
the infinite places, and the units of $`\Lambda_v` at every finite place. -/
noncomputable def unitIdeles : Subgroup (Ideles K Λ) :=
  (⊤ : Subgroup _).prod (OrderIdeles.unitIdeles K Λ)

variable {K Λ}

@[simp]
theorem mem_unitIdeles {α : Ideles K Λ} :
    α ∈ unitIdeles K Λ ↔ α.2 ∈ OrderIdeles.unitIdeles K Λ := by
  simp [unitIdeles, Subgroup.mem_prod]

variable [IsScalarTower (𝓞 K) K B]

variable (K Λ) in
/-- The *principal ideles* of $`J(\Lambda)`: a unit $`b` of {lean}`B` has components $`1 \otimes b`
at the infinite places and the finite principal idele {lean}`TauCeti.OrderIdeles.principal K Λ hΛ`
applied to $`b`. -/
noncomputable def principal (hΛ : span K (Λ : Set B) = ⊤) : Bˣ →* Ideles K Λ :=
  .prod (MonoidHom.pi fun v ↦ Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[K] v.Completion ⊗[K] B).toMonoidHom) (OrderIdeles.principal K Λ hΛ)

@[simp]
theorem coe_principal_fst_apply (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) (v : InfinitePlace K) :
    (((principal K Λ hΛ b).1 v : (v.Completion ⊗[K] B)ˣ) : v.Completion ⊗[K] B) = 1 ⊗ₜ (b : B) :=
  (rfl)

@[simp]
theorem principal_snd (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) :
    (principal K Λ hΛ b).2 = OrderIdeles.principal K Λ hΛ b :=
  (rfl)

/-- *Unit change for full ideles.* The lattice $`I(\alpha)` of a full idele is that of its finite
part, and $`I(\alpha) = I(\beta)` exactly when $`\alpha U(\Lambda) = \beta U(\Lambda)`, that is,
when $`\alpha^{-1} \beta` is a unit idele. -/
theorem lattice_eq_lattice_iff (hΛ : span K (Λ : Set B) = ⊤) {α β : Ideles K Λ} :
    lattice K Λ α.2 = lattice K Λ β.2 ↔ α⁻¹ * β ∈ unitIdeles K Λ := by
  simp [OrderIdeles.lattice_eq_lattice_iff hΛ]

/-- *Principal change for full ideles.* Left multiplication by a unit {lean}`b` of {lean}`B` carries
$`I(\alpha)` onto $`I(b\alpha)`. -/
theorem lattice_principal_mul (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) (α : Ideles K Λ) :
    lattice K Λ (principal K Λ hΛ b * α).2 = b • lattice K Λ α.2 := by
  simp [OrderIdeles.lattice_principal_mul]

end Ideles

end TauCeti.OrderIdeles
