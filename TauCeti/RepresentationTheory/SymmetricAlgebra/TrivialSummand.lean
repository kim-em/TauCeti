/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial invariants in the presence of fixed directions

Let $`\rho` be a representation of a group $`G` on an $`R`-module $`M`, and let $`N` be an
$`R`-module on which $`G` acts trivially. The group then acts on $`N \times M` by
$`\operatorname{trivial}(R, G, N) \times \rho`. Under the canonical equivalence
$`\operatorname{Sym} (N \times M) \simeq \operatorname{Sym} N \otimes_{R} \operatorname{Sym} M`
({name}`SymmetricAlgebra.prodEquiv`), this action becomes the identity on the first factor and the
induced action on the second, that is, the scalar extension of the induced representation on
$`\operatorname{Sym} M` to the $`R`-algebra $`\operatorname{Sym} N`.

For a finite group, and when $`\operatorname{Sym} N` is flat over $`R` (for instance when $`N` is
free, or over a field), taking invariants commutes with this scalar extension
({name}`Representation.exists_lTensor_val_eq_of_mem_invariants_baseChange`). Hence the invariant
algebra of $`N \times M` is

$`\operatorname{Sym} (N \times M)^G \simeq \operatorname{Sym} N \otimes_{R} \operatorname{Sym}(M)^G`.

In particular, if $`\operatorname{Sym}(M)^G` is a polynomial algebra on invariants $`f_i`, and $`N`
has a basis $`b_j`, then $`\operatorname{Sym} (N \times M)^G` is a polynomial algebra on the
degree-one invariants $`b_j` together with the $`f_i`, read in $`\operatorname{Sym} (N \times M)`
through the inclusion $`M \to N \times M`. So fixed directions contribute exactly one basic
invariant of degree one each, and leave the other basic invariants and their degrees unchanged. This
applies to polynomial functions on a space $`V = V^W \oplus E` with a group $`W` acting trivially on
$`V^W`, taking $`M = E^*` and $`N = (V^W)^*`: the fixed space $`V^W` contributes degree-one
generators, and only the complement $`E` carries the nontrivial invariants.

## Main definitions

* {forward}`Representation.symmetricAlgebraInvariantsTrivialProdEquiv`: the algebra equivalence
  $`\operatorname{Sym} (N \times M)^G \simeq \operatorname{Sym} N \otimes_{R} \operatorname{Sym}(M)^G`.

## Main results

* {forward}`Representation.prodEquiv_symmetricAlgebra_trivial_prod`: the equivalence
  $`\operatorname{Sym} (N \times M) \simeq \operatorname{Sym} N \otimes_{R} \operatorname{Sym} M`
  carries the induced action of $`\operatorname{trivial}(R, G, N) \times \rho` to the scalar
  extension of the induced action of $`\rho`.
* {forward}`Representation.coe_symmetricAlgebraInvariantsTrivialProdEquiv_symm`: the inverse
  equivalence is the inverse of {name}`SymmetricAlgebra.prodEquiv` on
  $`\operatorname{Sym} N \otimes_{R} \operatorname{Sym}(M)^G`.
* {forward}`Representation.bijective_aeval_symmetricAlgebraInvariants_trivial_prod`: polynomial
  generators of $`\operatorname{Sym}(M)^G`, together with a basis of $`N`, are polynomial generators
  of $`\operatorname{Sym} (N \times M)^G`.

## References

* R. Kane, _Reflection Groups and Invariant Theory_, CMS Books in Mathematics, Springer (2001).
* L. Smith, _Polynomial Invariants of Finite Groups_, A K Peters (1995).
-/

public section

open TensorProduct

namespace Representation

variable {R G M N : Type*}

section CommSemiring

variable [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable (ρ : Representation R G M)

/-- The equivalence
$`\operatorname{Sym} (N \times M) \simeq \operatorname{Sym} N \otimes_{R} \operatorname{Sym} M`
carries the action induced by {lean}`(trivial R G N).prod ρ` to the identity on {lean}`Sym N`
tensored with the action induced by {lean}`ρ`, that is, to the scalar extension of
{lean}`ρ.symmetricAlgebra` to the {lean}`R`-algebra {lean}`Sym N`. -/
theorem prodEquiv_symmetricAlgebra_trivial_prod (g : G) (p : SymmetricAlgebra R (N × M)) :
    SymmetricAlgebra.prodEquiv R N M (((trivial R G N).prod ρ).symmetricAlgebra g p) =
      ρ.symmetricAlgebra.baseChange (SymmetricAlgebra R N) g
        (SymmetricAlgebra.prodEquiv R N M p) := by
  have hg : ((trivial R G N).prod ρ) g = LinearMap.id.prodMap (ρ g) := by ext <;> simp
  rw [symmetricAlgebra_apply, hg, SymmetricAlgebra.prodEquiv_map_prodMap, SymmetricAlgebra.map_id]
  induction SymmetricAlgebra.prodEquiv R N M p with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul q r => simp

end CommSemiring

section Invariants

variable [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ρ : Representation R G M)

/-- The scalar extension of the inclusion of the invariants, read in {lean}`Sym (N × M)`, lands in
the invariants of {lean}`(trivial R G N).prod ρ`. -/
private theorem prodEquiv_symm_lTensor_val_mem_symmetricAlgebraInvariants
    (x : SymmetricAlgebra R N ⊗[R] ρ.symmetricAlgebraInvariants) :
    (SymmetricAlgebra.prodEquiv R N M).symm
        (Algebra.TensorProduct.lTensor (S := SymmetricAlgebra R N) (SymmetricAlgebra R N)
          ρ.symmetricAlgebraInvariants.val x) ∈
      ((trivial R G N).prod ρ).symmetricAlgebraInvariants := by
  refine (((trivial R G N).prod ρ).mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
  apply (SymmetricAlgebra.prodEquiv R N M).injective
  rw [prodEquiv_symmetricAlgebra_trivial_prod, AlgEquiv.apply_symm_apply]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul q a => simp [(ρ.mem_symmetricAlgebraInvariants a).1 a.property g]

variable [Finite G] [Module.Flat R (SymmetricAlgebra R N)]

/-- Every invariant of {lean}`(trivial R G N).prod ρ` comes from
$`\operatorname{Sym} N \otimes_{R} \operatorname{Sym}(M)^G`, when {lean}`Sym N` is flat over
{lean}`R`. -/
private theorem exists_prodEquiv_symm_lTensor_val_eq {p : SymmetricAlgebra R (N × M)}
    (hp : p ∈ ((trivial R G N).prod ρ).symmetricAlgebraInvariants) :
    ∃ x : SymmetricAlgebra R N ⊗[R] ρ.symmetricAlgebraInvariants,
      (SymmetricAlgebra.prodEquiv R N M).symm
        (Algebra.TensorProduct.lTensor (S := SymmetricAlgebra R N) (SymmetricAlgebra R N)
          ρ.symmetricAlgebraInvariants.val x) = p := by
  -- The image of `p` in `Sym N ⊗[R] Sym M` is an invariant of the scalar extension of the
  -- induced representation, hence the scalar extension of an invariant by flatness.
  obtain ⟨x, hx⟩ := ρ.exists_lTensor_val_eq_of_mem_invariants_baseChange
    (y := SymmetricAlgebra.prodEquiv R N M p) fun g ↦ by
      rw [← prodEquiv_symmetricAlgebra_trivial_prod,
        (((trivial R G N).prod ρ).mem_symmetricAlgebraInvariants p).1 hp g]
  exact ⟨x, by rw [hx, AlgEquiv.symm_apply_apply]⟩

/-- *Fixed directions split off the polynomial invariants.* Let a finite group act on $`N \times M`
by {lean}`ρ` on {lean}`M` and trivially on {lean}`N`, with {lean}`Sym N` flat over {lean}`R`. Then
the invariant subalgebra of {lean}`Sym (N × M)` is
$`\operatorname{Sym} N \otimes_{R} \operatorname{Sym}(M)^G`: the inverse equivalence is the
inclusion of the invariants of {lean}`M`, tensored with {lean}`Sym N`, followed by
$`\operatorname{Sym} N \otimes_{R} \operatorname{Sym} M \simeq \operatorname{Sym} (N \times M)`. -/
noncomputable def symmetricAlgebraInvariantsTrivialProdEquiv :
    ((trivial R G N).prod ρ).symmetricAlgebraInvariants ≃ₐ[R]
      SymmetricAlgebra R N ⊗[R] ρ.symmetricAlgebraInvariants :=
  ((AlgEquiv.ofInjective
    ((SymmetricAlgebra.prodEquiv R N M).symm.toAlgHom.comp
      ((Algebra.TensorProduct.lTensor (S := SymmetricAlgebra R N) (SymmetricAlgebra R N)
        ρ.symmetricAlgebraInvariants.val).restrictScalars R))
    ((SymmetricAlgebra.prodEquiv R N M).symm.injective.comp <|
      Module.Flat.lTensor_preserves_injective_linearMap
        ρ.symmetricAlgebraInvariants.val.toLinearMap Subtype.val_injective)).trans <|
    Subalgebra.equivOfEq _ _ <| le_antisymm
      (fun _ ⟨x, hx⟩ ↦ hx ▸ ρ.prodEquiv_symm_lTensor_val_mem_symmetricAlgebraInvariants x)
      fun _ hp ↦ ρ.exists_prodEquiv_symm_lTensor_val_eq hp).symm

/-- The inverse of {name}`Representation.symmetricAlgebraInvariantsTrivialProdEquiv` is the
inclusion of the invariants of {lean}`M`, tensored with {lean}`Sym N`, followed by the inverse of
{name}`SymmetricAlgebra.prodEquiv`. -/
@[simp]
theorem coe_symmetricAlgebraInvariantsTrivialProdEquiv_symm
    (x : SymmetricAlgebra R N ⊗[R] ρ.symmetricAlgebraInvariants) :
    ((ρ.symmetricAlgebraInvariantsTrivialProdEquiv (N := N)).symm x :
        SymmetricAlgebra R (N × M)) =
      (SymmetricAlgebra.prodEquiv R N M).symm
        (Algebra.TensorProduct.lTensor (S := SymmetricAlgebra R N) (SymmetricAlgebra R N)
          ρ.symmetricAlgebraInvariants.val x) :=
  (rfl)

/-- The equivalence {name}`Representation.symmetricAlgebraInvariantsTrivialProdEquiv`, followed by
the inclusion of the invariants of {lean}`M` tensored with {lean}`Sym N`, is the restriction of
{name}`SymmetricAlgebra.prodEquiv` to the invariants of $`N \times M`. -/
@[simp]
theorem lTensor_val_symmetricAlgebraInvariantsTrivialProdEquiv
    (p : ((trivial R G N).prod ρ).symmetricAlgebraInvariants) :
    Algebra.TensorProduct.lTensor (S := SymmetricAlgebra R N) (SymmetricAlgebra R N)
        ρ.symmetricAlgebraInvariants.val (ρ.symmetricAlgebraInvariantsTrivialProdEquiv p) =
      SymmetricAlgebra.prodEquiv R N M p := by
  apply (SymmetricAlgebra.prodEquiv R N M).symm.injective
  rw [← coe_symmetricAlgebraInvariantsTrivialProdEquiv_symm, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

omit [Module.Flat R (SymmetricAlgebra R N)] in
/-- *Fixed directions contribute degree-one basic invariants.* Let a finite group act on
$`N \times M` by {lean}`ρ` on {lean}`M` and trivially on {lean}`N`. If invariants $`f_i` are
polynomial generators of $`\operatorname{Sym}(M)^G`, and $`b_j` is a basis of {lean}`N`, then the
degree-one invariants $`b_j` together with the $`f_i`, read in {lean}`Sym (N × M)` through the
inclusion $`M \to N \times M`, are polynomial generators of $`\operatorname{Sym} (N \times M)^G`. -/
theorem bijective_aeval_symmetricAlgebraInvariants_trivial_prod {κ ι : Type*}
    (b : Module.Basis κ R N) {f : ι → ρ.symmetricAlgebraInvariants}
    (hf : Function.Bijective (MvPolynomial.aeval (R := R) f))
    {F : κ ⊕ ι → ((trivial R G N).prod ρ).symmetricAlgebraInvariants}
    (hF₁ : ∀ j, (F (.inl j) : SymmetricAlgebra R (N × M)) =
      SymmetricAlgebra.ι R (N × M) (b j, 0))
    (hF₂ : ∀ i, (F (.inr i) : SymmetricAlgebra R (N × M)) =
      SymmetricAlgebra.map R (LinearMap.inr R N M) (f i)) :
    Function.Bijective (MvPolynomial.aeval (R := R) F) := by
  have : Module.Free R N := .of_basis b
  -- Identify `aeval F` with the composite of the equivalences
  -- `R[κ ⊕ ι] ≃ R[κ] ⊗ R[ι] ≃ Sym N ⊗ Sym(M)^G ≃ Sym (N × M)^G`.
  let e : MvPolynomial (κ ⊕ ι) R ≃ₐ[R] ((trivial R G N).prod ρ).symmetricAlgebraInvariants :=
    (MvPolynomial.tensorEquivSum R κ ι R).symm.trans <|
      (Algebra.TensorProduct.congr (SymmetricAlgebra.equivMvPolynomial b).symm
        (AlgEquiv.ofBijective _ hf)).trans
      (ρ.symmetricAlgebraInvariantsTrivialProdEquiv (N := N)).symm
  have he : MvPolynomial.aeval (R := R) F = e.toAlgHom := by
    refine MvPolynomial.algHom_ext fun k ↦ Subtype.ext ?_
    rcases k with j | i
    · have : (MvPolynomial.tensorEquivSum R κ ι R).symm (.X (.inl j)) = .X j ⊗ₜ 1 := by
        rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_X_tmul_one]
      simp [e, this, hF₁]
    · have : (MvPolynomial.tensorEquivSum R κ ι R).symm (.X (.inr i)) = 1 ⊗ₜ .X i := by
        rw [AlgEquiv.symm_apply_eq, MvPolynomial.tensorEquivSum_one_tmul_X]
      simp [e, this, hF₂]
  rw [he]
  exact e.bijective

end Invariants

end Representation
