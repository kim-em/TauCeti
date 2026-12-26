/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.QuasiIdempotent
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Ideal.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

-- Non-public: `TauCeti.tmul_ne_zero` is used only inside the proof of injectivity below.
import TauCeti.LinearAlgebra.TensorProduct.Separation
import Mathlib.LinearAlgebra.DirectSum.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The Young-symmetrizer decomposition of a representation of the symmetric group

Let $`k` be a field of characteristic zero and $`M` a finite-dimensional representation of the
symmetric group $`S_d` over $`k`. For each partition $`\mu` of $`d`, let $`c_{\mu} \in k[S_d]` be
the Young symmetrizer of the row-superstandard tableau of $`\mu`
({name}`Nat.Partition.youngSymmetrizer`). This file proves that $`M` decomposes along these elements
as

$`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M \cong M`,   $`a \otimes w \mapsto a \cdot w`,

an isomorphism of representations of $`S_d` acting on the left factors
({forward}`Representation.youngSymmetrizerEquiv`). The left factor $`k[S_d] c_{\mu}` is the Specht
module of $`\mu` in its ideal presentation, of dimension $`f^{\mu} = \dim S^{\mu}`
({name}`Nat.Partition.finrank_span_youngSymmetrizer`), and the right factor $`c_{\mu} M` is its
multiplicity space: the intertwining maps $`k[S_d] c_{\mu} \to M` are identified with $`c_{\mu} M`
by evaluation at $`c_{\mu}` ({name}`Representation.spanSingletonHomEquivRange`). Applied to the
tensor power $`(k^n)^{\otimes d}`, where $`c_{\mu} (k^n)^{\otimes d}` is the Weyl module of $`\mu`,
this is the Schur-Weyl decomposition of
{module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition`.

## The argument

Nothing beyond the existing character theory of $`S_d` is used; in particular the decomposition
does not go through a classification of the simple $`k[S_d]`-modules, and $`k` need not be a
splitting field.

* *The dimension count.* The Young symmetrizer satisfies $`c_{\mu}^2 = (d! / f^{\mu}) c_{\mu}`, so
  its action on $`M` is a scaled projection onto $`c_{\mu} M` and
  $`(d! / f^{\mu}) \dim (c_{\mu} M) = tr (c_{\mu} | M)`. Pairing $`c_{\mu}` with the class function
  $`\chi_M` is pairing the Specht character $`\chi^{\mu}` with it, up to the factor $`f^{\mu}`, so
  $`d! \dim(c_{\mu} M) = \sum_{\sigma} \chi^{\mu}(\sigma) \chi_M(\sigma)`
  ({forward}`Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer`). Summing
  against the degrees and using column orthogonality
  $`\sum_{\mu} f^{\mu} \chi^{\mu}(\sigma) = d! [\sigma = 1]` gives
  $`\dim M = \sum_{\mu} f^{\mu} \dim(c_{\mu} M)`
  ({forward}`Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range`).
* *Generation.* The image $`N` of the evaluation map contains every $`c_{\mu} M`, because
  $`c_{\mu} m = c_{\mu} \cdot ((f^{\mu} / d!) c_{\mu} m)`, and it is $`S_d`-stable. Every Young
  symmetrizer therefore acts as zero on $`M / N`, and the dimension count applied to $`M / N` gives
  $`M / N = 0`.
* *Injectivity.* The source has dimension $`\sum_{\mu} f^{\mu} \dim(c_{\mu} M) = \dim M`, so the
  surjective evaluation map is bijective.

## Representations with a Specht character

When the character of $`M` is a single Specht character $`\chi^{\mu}`, row orthogonality
({name}`TauCeti.sum_perm_spechtChar_mul_spechtChar`) makes $`c_{\mu} M` a line and kills
$`c_{\nu} M` for every other partition $`\nu`. For any nonzero $`w \in c_{\mu} M`, the intertwining
map $`k[S_d] c_{\mu} \to M`, $`r c_{\mu} \mapsto r w`, is injective: $`c_{\mu}` acts on $`w` as the
unit $`d! / f^{\mu}`, so $`r w` is a unit multiple of $`(r c_{\mu}) \cdot w`, the image of the
summand $`r c_{\mu} \otimes w` under the injective evaluation map of the finite-dimensional image of
$`k[S_d] c_{\mu}`, so $`M` itself need not be finite-dimensional. It is bijective as soon as $`M`
has dimension $`f^{\mu}`, as it does when its character is $`\chi^{\mu}`. Over $`\mathbb{C}` this
identifies the ideal $`\mathbb{C}[S_d] c_{\mu}` with the complex Specht module
{forward_lean}`TauCeti.spechtModuleℂ μ`, the form in which the Schur-Weyl decomposition is stated in
{module -checked}`TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition`.

## Main definitions

* {forward}`Representation.youngSymmetrizerEval`: the evaluation map
  $`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M \to M`.
* {forward}`Representation.youngSymmetrizerEquiv`: the evaluation map as an equivalence of
  representations of $`S_d`.
* {forward}`Representation.spanYoungSymmetrizerEquivOfFinrankEq`: a representation $`M` of dimension
  $`f^{\mu}` on which $`c_{\mu}` is nonzero is $`k[S_d] c_{\mu}`, via a given nonzero vector of
  $`c_{\mu} M`.
* {forward}`Nat.Partition.spechtModuleℂYoungSymmetrizerVector`: a chosen nonzero vector of
  $`c_{\mu} S^{\mu}_{\mathbb{C}}`.
* {forward}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ`: the complex Specht module is
  $`\mathbb{C}[S_d] c_{\mu}`, via that vector.

## Main results

* {forward}`Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer`:
  $`d! \dim(c_{\mu} M) = \sum_{\sigma} \chi^{\mu}(\sigma) \chi_M(\sigma)`, so $`\dim(c_{\mu}(M))` is
  the multiplicity of $`\chi^{\mu}` in $`\chi_M`.
* {forward}`Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range`:
  $`\dim M = \sum_{\mu} f^{\mu} \dim(c_{\mu} M)`.
* {forward}`Representation.youngSymmetrizerEval_surjective` and
  {forward}`Representation.youngSymmetrizerEval_bijective`: the Young-symmetrizer images generate
  $`M`, and the evaluation map is an isomorphism.
* {forward}`Representation.finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq`: if $`M` has
  the character $`\chi^{\mu}`, then $`\dim(c_{\nu}(M))` is $`1` for $`\nu = \mu` and $`0` otherwise.
* {forward}`Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq` and
  {forward}`Representation.finrank_eq_finrank_spechtModule_of_character_eq`: such an $`M` has a
  nonzero vector in $`c_{\mu} M` and dimension $`f^{\mu}`.
* {forward}`Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective` and
  {forward}`Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq`:
  the intertwining map $`k[S_d] c_{\mu} \to M` attached to a nonzero vector of $`c_{\mu} M` is
  injective, and bijective when $`M` has dimension $`f^{\mu}`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4 (Young
  symmetrizers) and Lecture 6, §6.1 (the decomposition of a tensor power under
  $`S_d \times \operatorname{GL}(V)`).
* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7.
-/

public section

open Module
open scoped DirectSum TensorProduct

namespace Representation

open TauCeti

variable {k : Type*} [Field k] [CharZero k] {d : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
  (ρ : Representation k (Equiv.Perm (Fin d)) M)

/-- *The dimension of the image of a Young symmetrizer.* For a partition {lean}`μ` of {lean}`d` and
a finite-dimensional representation {lean}`M` of $`S_d`,
$`d! \cdot \dim(c_{\mu} M) = \sum_{\sigma} \chi^{\mu}(\sigma) \chi_M(\sigma)`: the dimension of
$`c_{\mu} M` is the multiplicity of the Specht character $`\chi^{\mu}` in the character of
{lean}`M`. -/
theorem factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer [FiniteDimensional k M]
    (μ : d.Partition) :
    (d.factorial : k) * finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) =
      ∑ σ, (spechtChar μ σ : k) * ρ.character σ := by
  have hd : ((YoungDiagram.ofPartition μ).card.factorial : k) = d.factorial := by
    rw [YoungDiagram.card_ofPartition]
  rw [Nat.Partition.youngSymmetrizer_def, asAlgebraHom_domCongr, ← hd,
    factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizerOver]
  -- reindex the sum from the labels of the diagram to `Fin d`
  refine Fintype.sum_equiv (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toEquiv _ _
    fun τ => ?_
  have hτ : (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr
      ((finCongr (YoungDiagram.card_ofPartition μ)).permCongr τ) = τ := by
    ext i
    simp
  rw [← map_intCast (algebraMap ℚ k), spechtChar_cast, character_spechtModule_apply,
    ← Algebra.smul_def]
  simp [character, hτ]

/-- *The dimension count.* A finite-dimensional representation {lean}`M` of $`S_d` has dimension
$`\sum_{\mu} f^{\mu} \dim(c_{\mu} M)`, the sum over the partitions $`\mu` of {lean}`d` of the
dimension of the Specht module $`S^{\mu}` times the dimension of the image of its Young symmetrizer.
-/
theorem finrank_eq_sum_finrank_spechtModule_mul_finrank_range [FiniteDimensional k M] :
    finrank k M = ∑ μ : d.Partition, finrank ℚ (spechtModule (R := ℚ) μ) *
      finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) := by
  have hd : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  apply Nat.cast_injective (R := k)
  refine mul_left_cancel₀ hd ?_
  push_cast
  simp_rw [Finset.mul_sum, mul_left_comm (d.factorial : k),
    factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  -- column orthogonality leaves only the identity permutation
  have h (σ : Equiv.Perm (Fin d)) := congrArg (Int.cast : ℤ → k)
    (sum_finrank_spechtModule_mul_spechtChar (R := ℚ) σ)
  push_cast at h
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, char_one]

/-- *The Young-symmetrizer evaluation map*
$`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M \to M`, sending $`a \otimes w` in the summand of
$`\mu` to $`a \cdot w`. It is an isomorphism
({forward}`Representation.youngSymmetrizerEval_bijective`). -/
noncomputable def youngSymmetrizerEval :
    (⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) →ₗ[k] M :=
  DirectSum.toModule k d.Partition M fun μ => TensorProduct.lift
    (ρ.asAlgebraHom.toLinearMap.compl₁₂
      ((Ideal.span {μ.youngSymmetrizer k}).subtype.restrictScalars k)
      (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))).subtype)

/-- The evaluation map sends $`a \otimes w` in the summand of {lean}`μ` to $`a \cdot w`. -/
@[simp]
theorem youngSymmetrizerEval_lof_tmul (μ : d.Partition)
    (a : (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :
    ρ.youngSymmetrizerEval (DirectSum.lof k d.Partition _ μ (a ⊗ₜ w)) =
      ρ.asAlgebraHom (a : MonoidAlgebra k (Equiv.Perm (Fin d))) w := by
  simp [youngSymmetrizerEval]

/-- The image of the Young symmetrizer $`c_{\mu}` lies in the image of the evaluation map. -/
private theorem asAlgebraHom_youngSymmetrizer_mem_range_youngSymmetrizerEval (μ : d.Partition)
    (m : M) :
    ρ.asAlgebraHom (μ.youngSymmetrizer k) m ∈ LinearMap.range ρ.youngSymmetrizerEval := by
  have hκ := (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k).ne_zero
  set κ := algebraMap ℚ k ((d.factorial : ℚ) / finrank ℚ (spechtModule (R := ℚ) μ))
  set c := ρ.asAlgebraHom (μ.youngSymmetrizer k)
  refine ⟨DirectSum.lof k d.Partition _ μ
    (spanSingletonGenerator (μ.youngSymmetrizer k) ⊗ₜ ⟨κ⁻¹ • c m, κ⁻¹ • m, map_smul c _ _⟩), ?_⟩
  rw [youngSymmetrizerEval_lof_tmul, coe_spanSingletonGenerator, map_smul, ← mul_apply_eq_comp,
    ← map_mul, μ.youngSymmetrizer_mul_self k, map_smul, LinearMap.smul_apply, smul_smul,
    inv_mul_cancel₀ hκ, one_smul]

/-- *The evaluation map is $`S_d`-equivariant*, for the action of $`S_d` on the left factors
$`k[S_d] c_{\mu}` by left multiplication. -/
theorem youngSymmetrizerEval_comp (σ : Equiv.Perm (Fin d)) :
    ρ.youngSymmetrizerEval ∘ₗ (Representation.directSum fun μ : d.Partition =>
      (ofModule' (k := k) (G := Equiv.Perm (Fin d))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).tprod
      (trivial k (Equiv.Perm (Fin d)) (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)))))
        σ = ρ σ ∘ₗ ρ.youngSymmetrizerEval := by
  refine DirectSum.linearMap_ext k fun μ => TensorProduct.ext' fun a w => ?_
  simp [TauCeti.Representation.ofModule'_apply, smul_eq_mul, map_mul]

/-- *The images of the Young symmetrizers generate.* Every vector of a finite-dimensional
representation of $`S_d` is a sum of vectors $`a \cdot w` with $`a \in k[S_d] c_{\mu}` and
$`w \in c_{\mu} M`. -/
theorem youngSymmetrizerEval_surjective [FiniteDimensional k M] :
    Function.Surjective ρ.youngSymmetrizerEval := by
  set N := LinearMap.range ρ.youngSymmetrizerEval
  have hN : ∀ σ, N ≤ N.comap (ρ σ) := by
    rintro σ _ ⟨x, rfl⟩
    exact ⟨_, LinearMap.congr_fun (ρ.youngSymmetrizerEval_comp σ) x⟩
  -- every Young symmetrizer kills the quotient by the image, which therefore has dimension zero
  have hzero : finrank k (M ⧸ N) = 0 := by
    rw [(ρ.quotient N hN).finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
    refine Finset.sum_eq_zero fun μ _ => ?_
    suffices h : (ρ.quotient N hN).asAlgebraHom (μ.youngSymmetrizer k) = 0 by
      rw [h, LinearMap.range_zero, finrank_bot, mul_zero]
    refine LinearMap.ext fun q => ?_
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    rw [Submodule.mkQ_apply, asAlgebraHom_quotient_mk, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ρ.asAlgebraHom_youngSymmetrizer_mem_range_youngSymmetrizerEval μ m
  have hfin := N.finrank_quotient_add_finrank
  rw [hzero, zero_add] at hfin
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin)

/-- The source of the evaluation map has the dimension of {lean}`M`, by the dimension count. -/
private theorem finrank_directSum_span_youngSymmetrizer_tensorProduct_range
    [FiniteDimensional k M] :
    finrank k (⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) = finrank k M := by
  rw [Module.finrank_directSum, ρ.finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Module.finrank_tensorProduct, Nat.Partition.finrank_span_youngSymmetrizer]

/-- *The Young-symmetrizer evaluation map is bijective*: every finite-dimensional
representation {lean}`M` of $`S_d` is $`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M`. -/
theorem youngSymmetrizerEval_bijective [FiniteDimensional k M] :
    Function.Bijective ρ.youngSymmetrizerEval := by
  refine ⟨?_, ρ.youngSymmetrizerEval_surjective⟩
  -- Rank-nullity needs an additive group structure on the source. Instance search does not find
  -- one through the tensor product with the ideal `k[S_d] c_μ` as left factor, so supply the one
  -- coming from the field of scalars, which extends the existing additive monoid structure.
  let := Module.addCommMonoidToAddCommGroup k (M := ⨁ μ : d.Partition,
    (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
      LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ρ.finrank_directSum_span_youngSymmetrizer_tensorProduct_range).mpr
    ρ.youngSymmetrizerEval_surjective

/-- *The Young-symmetrizer decomposition of a representation of $`S_d`*: the evaluation map as an
equivalence $`\bigoplus_{\mu} k[S_d] c_{\mu} \otimes c_{\mu} M \cong M` of representations of
$`S_d`, which acts on the source by left multiplication on the factors $`k[S_d] c_{\mu}` and
trivially on the multiplicity spaces $`c_{\mu} M`. -/
noncomputable def youngSymmetrizerEquiv [FiniteDimensional k M] :
    (Representation.directSum fun μ : d.Partition =>
      (ofModule' (k := k) (G := Equiv.Perm (Fin d))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).tprod
      (trivial k (Equiv.Perm (Fin d))
        (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))))).Equiv ρ :=
  .mk (LinearEquiv.ofBijective ρ.youngSymmetrizerEval ρ.youngSymmetrizerEval_bijective)
    ρ.youngSymmetrizerEval_comp

/-- The decomposition is the evaluation map. -/
@[simp]
theorem youngSymmetrizerEquiv_apply [FiniteDimensional k M]
    (x : ⨁ μ : d.Partition,
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) ⊗[k]
        LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :
    ρ.youngSymmetrizerEquiv x = ρ.youngSymmetrizerEval x :=
  (rfl)

/-! ### Representations with the character of a Specht module -/

/-- *The images of the Young symmetrizers on a representation with a Specht character.* If {lean}`M`
has the character $`\chi^{\mu}` of the Specht module $`S^{\mu}`, then $`c_{\nu} M` is a line for
$`\nu = \mu` and is zero for every other partition {lean}`ν`. -/
theorem finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq [FiniteDimensional k M]
    {μ : d.Partition} (h : ∀ σ, ρ.character σ = spechtChar μ σ) (ν : d.Partition) :
    finrank k (LinearMap.range (ρ.asAlgebraHom (ν.youngSymmetrizer k))) =
      if ν = μ then 1 else 0 := by
  apply Nat.cast_injective (R := k)
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr d.factorial_ne_zero : (d.factorial : k) ≠ 0) ?_
  have horth := congrArg (Int.cast : ℤ → k) (sum_perm_spechtChar_mul_spechtChar ν μ)
  push_cast at horth
  simp_rw [ρ.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer ν, h, horth]
  split_ifs <;> simp

/-- *A representation with a Specht character has a nonzero Young-symmetrizer vector.* If {lean}`M`
has the character $`\chi^{\mu}`, then the line $`c_{\mu} M` has a nonzero vector. -/
theorem exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq [FiniteDimensional k M]
    {μ : d.Partition} (h : ∀ σ, ρ.character σ = spechtChar μ σ) :
    ∃ w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)), w ≠ 0 := by
  have hμ := ρ.finrank_range_asAlgebraHom_youngSymmetrizer_of_character_eq h μ
  simp only [ite_true] at hμ
  exact Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hμ]; exact Nat.one_pos)

/-- A representation with the character $`\chi^{\mu}` has the dimension $`f^{\mu}` of the Specht
module. -/
theorem finrank_eq_finrank_spechtModule_of_character_eq [FiniteDimensional k M] {μ : d.Partition}
    (h : ∀ σ, ρ.character σ = spechtChar μ σ) :
    finrank k M = finrank ℚ (spechtModule (R := ℚ) μ) := by
  have h1 := h 1
  rw [char_one, spechtChar_one] at h1
  exact_mod_cast h1

/-- The finite-dimensional case of
{forward}`Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective`. Since
$`c_{\mu}` acts on {lean}`w` as the unit {lean}`κ`, the image $`r w` of $`r c_{\mu}` is a unit
multiple of $`(r c_{\mu}) \cdot w`, the image of the summand $`r c_{\mu} \otimes w` under the
injective evaluation map {name}`Representation.youngSymmetrizerEval`. -/
private theorem
    spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective_of_finiteDimensional
    [FiniteDimensional k M] {μ : d.Partition} {κ : k} (hκ : IsUnit κ)
    (ha : μ.youngSymmetrizer k * μ.youngSymmetrizer k = κ • μ.youngSymmetrizer k)
    {w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))} (hw : w ≠ 0) :
    Function.Injective ((spanSingletonHomEquivRange ρ hκ ha).symm w) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨r, rfl⟩ := exists_smul_spanSingletonGenerator x
  -- `(r c_μ) · w = κ • (r · w)`, and `r · w = 0` is the image of `r c_μ`
  have hfx : ρ.asAlgebraHom r w = 0 := by
    rw [← spanSingletonHomEquivRange_symm_apply_smul_generator]
    exact hx
  have hcw : ρ.asAlgebraHom (μ.youngSymmetrizer k) w = κ • (w : M) := by
    obtain ⟨m, hm⟩ := w.property
    rw [← hm, ← mul_apply_eq_comp, ← map_mul, ha, map_smul, LinearMap.smul_apply]
  -- so the evaluation of `r c_μ ⊗ w` vanishes, and evaluation is injective
  have heval : ρ.youngSymmetrizerEval (DirectSum.lof k d.Partition _ μ
      ((r • spanSingletonGenerator (μ.youngSymmetrizer k)) ⊗ₜ w)) = 0 := by
    rw [youngSymmetrizerEval_lof_tmul, Submodule.coe_smul, smul_eq_mul,
      coe_spanSingletonGenerator, map_mul, mul_apply_eq_comp, hcw, map_smul, hfx, smul_zero]
  rw [← map_zero ρ.youngSymmetrizerEval, DirectSum.lof_eq_of, ← map_zero (DirectSum.of _ μ)]
    at heval
  by_contra hr
  exact tmul_ne_zero hr hw (DirectSum.of_injective μ (ρ.youngSymmetrizerEval_bijective.1 heval))

/-- *The intertwining map $`k[S_d] c_{\mu} \to M` attached to a nonzero vector of $`c_{\mu} M` is
injective.* It sends $`r c_{\mu}` to $`r w` ({name}`Representation.spanSingletonHomEquivRange`). Its
image is finite-dimensional, being the image of $`k[S_d] c_{\mu}`, and contains {lean}`w`; on that
image the injectivity of the Young-symmetrizer evaluation map
{name}`Representation.youngSymmetrizerEval` applies. -/
theorem spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective {μ : d.Partition} {κ : k}
    (hκ : IsUnit κ) (ha : μ.youngSymmetrizer k * μ.youngSymmetrizer k = κ • μ.youngSymmetrizer k)
    {w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))} (hw : w ≠ 0) :
    Function.Injective ((spanSingletonHomEquivRange ρ hκ ha).symm w) := by
  set f := (spanSingletonHomEquivRange ρ hκ ha).symm w
  have : FiniteDimensional k f.range.toSubmodule := LinearMap.finiteDimensional_range _
  -- corestrict `f` to its image, where it is the intertwining map attached to `w`
  have hf (x) : f x ∈ f.range.toSubmodule := ⟨x, rfl⟩
  set g := f.codRestrict f.range hf
  have hg : spanSingletonHomEquivRange f.range.toRepresentation hκ ha g ≠ 0 := by
    refine fun h => hw (Subtype.ext ?_)
    have h' := congrArg Subtype.val (congrArg Subtype.val h)
    rwa [coe_spanSingletonHomEquivRange_apply, IntertwiningMap.codRestrict_apply_coe,
      spanSingletonHomEquivRange_symm_apply_generator] at h'
  have hinj :=
    spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective_of_finiteDimensional
      f.range.toRepresentation hκ ha hg
  rw [LinearEquiv.symm_apply_apply] at hinj
  refine fun x y hxy => hinj (Subtype.ext ?_)
  rwa [IntertwiningMap.codRestrict_apply_coe, IntertwiningMap.codRestrict_apply_coe]

/-- *The intertwining map $`k[S_d] c_{\mu} \to M` attached to a nonzero vector of $`c_{\mu} M` is
bijective when {lean}`M` has dimension $`f^{\mu}`.* If {lean}`M` has the dimension $`f^{\mu}` of the
Specht module, then for every nonzero vector {lean}`w` of $`c_{\mu} M` the injective intertwining
map $`k[S_d] c_{\mu} \to M` attached to {lean}`w`
({name}`Representation.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective`) is
bijective, both sides having dimension $`f^{\mu}`. -/
theorem spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq
    {μ : d.Partition}
    (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ)) {κ : k} (hκ : IsUnit κ)
    (ha : μ.youngSymmetrizer k * μ.youngSymmetrizer k = κ • μ.youngSymmetrizer k)
    {w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))} (hw : w ≠ 0) :
    Function.Bijective ((spanSingletonHomEquivRange ρ hκ ha).symm w) := by
  have : FiniteDimensional k M := .of_finrank_pos (hM ▸ finrank_spechtModule_pos μ)
  have hinj := ρ.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_injective hκ ha hw
  have hdim : finrank k (Ideal.span {μ.youngSymmetrizer k} :
      Ideal (MonoidAlgebra k (Equiv.Perm (Fin d)))) = finrank k M := by
    rw [Nat.Partition.finrank_span_youngSymmetrizer, hM]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- *A representation of dimension $`f^{\mu}` on which $`c_{\mu}` is nonzero is the left ideal
$`k[S_d] c_{\mu}`*, as an equivalence of representations of $`S_d`, attached to a nonzero vector
{lean}`w` of $`c_{\mu} M`. It sends $`r c_{\mu}` to $`r w`
({forward}`Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator`). A
representation with the character $`\chi^{\mu}` has the dimension $`f^{\mu}`
({name}`Representation.finrank_eq_finrank_spechtModule_of_character_eq`) and a nonzero vector in
$`c_{\mu} M`
({name}`Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq`). -/
noncomputable def spanYoungSymmetrizerEquivOfFinrankEq
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    (ofModule' (k := k) (G := Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin d))))).Equiv ρ :=
  ((spanSingletonHomEquivRange ρ (μ.isUnit_algebraMap_factorial_div_finrank_spechtModule k)
    (μ.youngSymmetrizer_mul_self k)).symm w).ofBijective
    (ρ.spanSingletonHomEquivRange_youngSymmetrizer_symm_apply_bijective_of_finrank_eq hM _ _ hw)

/-- The equivalence {name}`Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends $`r c_{\mu}`
to $`r w`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0)
    (r : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw
        (r • spanSingletonGenerator (μ.youngSymmetrizer k)) = ρ.asAlgebraHom r w :=
  spanSingletonHomEquivRange_symm_apply_smul_generator ρ _ _ w r

/-- The equivalence {name}`Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends $`c_{\mu}` to
{lean}`w`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_apply_generator
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw (spanSingletonGenerator (μ.youngSymmetrizer k)) =
      w :=
  spanSingletonHomEquivRange_symm_apply_generator ρ _ _ w

/-- The inverse of {name}`Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends $`r w` to
$`r c_{\mu}`. -/
theorem spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_asAlgebraHom
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0)
    (r : MonoidAlgebra k (Equiv.Perm (Fin d))) :
    (ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw).symm (ρ.asAlgebraHom r w) =
      r • spanSingletonGenerator (μ.youngSymmetrizer k) := by
  rw [← spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator ρ hM w hw r,
    Equiv.symm_apply_apply]

/-- The inverse of {name}`Representation.spanYoungSymmetrizerEquivOfFinrankEq` sends {lean}`w` to
$`c_{\mu}`. -/
@[simp]
theorem spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_self
    {μ : d.Partition} (hM : finrank k M = finrank ℚ (spechtModule (R := ℚ) μ))
    (w : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) (hw : w ≠ 0) :
    (ρ.spanYoungSymmetrizerEquivOfFinrankEq hM w hw).symm w =
      spanSingletonGenerator (μ.youngSymmetrizer k) := by
  rw [← spanYoungSymmetrizerEquivOfFinrankEq_apply_generator ρ hM w hw, Equiv.symm_apply_apply]

end Representation

namespace Nat.Partition

open TauCeti

variable {d : ℕ}

/-- A nonzero vector of the line $`c_{\mu} S^{\mu}_{\mathbb{C}}`, chosen once and for all. It is the
image of $`c_{\mu}` under {forward}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ`; any two
choices differ by a nonzero scalar. -/
noncomputable def spechtModuleℂYoungSymmetrizerVector (μ : d.Partition) :
    LinearMap.range (Representation.asAlgebraHom (spechtModuleℂ μ).ρ (μ.youngSymmetrizer ℂ)) :=
  (Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq
    (spechtModuleℂ μ).ρ (character_spechtModuleℂ_intCast μ)).choose

/-- The chosen vector {name}`Nat.Partition.spechtModuleℂYoungSymmetrizerVector` of
$`c_{\mu} S^{\mu}_{\mathbb{C}}` is nonzero. -/
@[simp]
theorem spechtModuleℂYoungSymmetrizerVector_ne_zero (μ : d.Partition) :
    μ.spechtModuleℂYoungSymmetrizerVector ≠ 0 :=
  (Representation.exists_ne_zero_range_asAlgebraHom_youngSymmetrizer_of_character_eq
    (spechtModuleℂ μ).ρ (character_spechtModuleℂ_intCast μ)).choose_spec

/-- *The complex Specht module is the left ideal $`\mathbb{C}[S_d] c_{\mu}`*, as an equivalence of
representations of $`S_d`. It sends $`r c_{\mu}` to $`r w`, for the chosen nonzero vector
$`w` = {lean}`Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of the line
$`c_{\mu} S^{\mu}_{\mathbb{C}}`
({forward}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ_apply_smul_generator`); any other
choice rescales the equivalence. -/
noncomputable def spanYoungSymmetrizerEquivSpechtModuleℂ (μ : d.Partition) :
    (Representation.ofModule' (k := ℂ) (G := Equiv.Perm (Fin d))
      (Ideal.span {μ.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin d))))).Equiv
      (spechtModuleℂ μ).ρ :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq (spechtModuleℂ μ).ρ
    (finrank_spechtModuleℂ μ) _ μ.spechtModuleℂYoungSymmetrizerVector_ne_zero

/-- The equivalence {name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends $`r c_{\mu}`
to $`r w`, for the chosen vector $`w` of $`c_{\mu} S^{\mu}_{\mathbb{C}}`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_apply_smul_generator (μ : d.Partition)
    (r : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ (r • spanSingletonGenerator (μ.youngSymmetrizer ℂ)) =
      Representation.asAlgebraHom (spechtModuleℂ μ).ρ r μ.spechtModuleℂYoungSymmetrizerVector :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_smul_generator _ _ _ _ r

/-- The equivalence {name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends $`c_{\mu}` to
the chosen vector {lean}`Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of
$`c_{\mu} S^{\mu}_{\mathbb{C}}`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_apply_generator (μ : d.Partition) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ (spanSingletonGenerator (μ.youngSymmetrizer ℂ)) =
      μ.spechtModuleℂYoungSymmetrizerVector :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_apply_generator _ _ _ _

/-- The inverse of {name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends $`r w` to
$`r c_{\mu}`, for the chosen vector $`w` of $`c_{\mu} S^{\mu}_{\mathbb{C}}`. -/
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_symm_apply_asAlgebraHom (μ : d.Partition)
    (r : MonoidAlgebra ℂ (Equiv.Perm (Fin d))) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ.symm
        (Representation.asAlgebraHom (spechtModuleℂ μ).ρ r μ.spechtModuleℂYoungSymmetrizerVector) =
      r • spanSingletonGenerator (μ.youngSymmetrizer ℂ) :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_asAlgebraHom _ _ _ _ r

/-- The inverse of {name}`Nat.Partition.spanYoungSymmetrizerEquivSpechtModuleℂ` sends the chosen
vector {lean}`Nat.Partition.spechtModuleℂYoungSymmetrizerVector μ` of
$`c_{\mu} S^{\mu}_{\mathbb{C}}` to $`c_{\mu}`. -/
@[simp]
theorem spanYoungSymmetrizerEquivSpechtModuleℂ_symm_apply_spechtModuleℂYoungSymmetrizerVector
    (μ : d.Partition) :
    μ.spanYoungSymmetrizerEquivSpechtModuleℂ.symm μ.spechtModuleℂYoungSymmetrizerVector =
      spanSingletonGenerator (μ.youngSymmetrizer ℂ) :=
  Representation.spanYoungSymmetrizerEquivOfFinrankEq_symm_apply_self _ _ _ _

end Nat.Partition
