/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Basis.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Completing a unimodular vector to a basis over a PID or a local ring

A vector $`v` of an $`R`-module $`M` is unimodular when some linear functional $`f` takes the value
one at $`v`. Then $`M` is the internal direct sum of the line $`R \cdot v` and the kernel of $`f`
({name}`LinearMap.isCompl_span_singleton_ker`), so the quotient $`M / R \cdot v` is a direct summand
of $`M`. In particular it is projective when $`M` is
({forward}`Module.IsUnimodular.projective_quotient`).

Over a local ring or a principal ideal domain, finite projective modules are free, so for $`M`
finite and free the quotient $`M / R \cdot v` is free as well
({forward}`Module.IsUnimodular.free_quotient_of_isLocalRing`,
{forward}`Module.IsUnimodular.free_quotient_of_isPrincipalIdealRing`). Whenever the quotient is
free, $`v` followed by lifts of a basis of the quotient is a basis of $`M`: the quotient has rank
one less than $`M`, and $`v` is the first vector of a basis of $`M` indexed by
{forward_lean}`Fin (n + 1)`. Mathlib proves the last statement in rank two over every commutative
ring ({name}`Module.IsUnimodular.exists_basis_zero_eq`); over a general commutative ring it fails in
higher rank, because a stably free module need not be free.

The main application is to an $`R`-algebra $`A` which is free of finite rank as an $`R`-module. Its
unit is unimodular ({name}`Module.Free.isUnimodular_one`), and the scalar map $`r \mapsto r \cdot 1`
is injective when $`A` is nonzero ({name}`FaithfulSMul.algebraMap_injective`). Over a local ring or
a principal ideal domain, the quotient of $`A` by its scalars $`1 = R \cdot 1` (the submodule $`1`
of $`A`, as a submodule over $`R`) is free, its rank is one less than that of $`A`
({forward}`Module.Free.finrank_quotient_one_add_one`), and $`1` is the first vector of a basis of
$`A` ({forward}`Module.Free.exists_basis_zero_eq_one`). For a cubic ring over $`\mathbb{Z}` or
$`\mathbb{Z}_p` these are the bases $`\langle1, \omega, \theta\rangle` through which a binary cubic
form is attached to the ring.

## Main results

* {forward}`LinearMap.quotientSpanSingletonEquivKer`: if $`f(v) = 1`, then $`M / R \cdot v` is
  isomorphic to $`\ker f`, the class of $`x` corresponding to $`x - f x \cdot v`.
* {forward}`Module.IsUnimodular.projective_quotient`: the quotient of a projective module by the
  line through a unimodular vector is projective.
* {forward}`Module.IsUnimodular.free_quotient_of_isLocalRing`,
  {forward}`Module.IsUnimodular.free_quotient_of_isPrincipalIdealRing`: over a local ring or a
  principal ideal domain, that quotient of a finite free module is free.
* {forward}`Module.IsUnimodular.finrank_quotient_add_one`,
  {forward}`Module.IsUnimodular.exists_basis_zero_eq_of_free_quotient`: when the quotient is free,
  it has rank one less, and the unimodular vector is the first vector of a basis.
* {forward}`Module.free_quotient_one_of_isLocalRing`,
  {forward}`Module.free_quotient_one_of_isPrincipalIdealRing`: over a local ring or a principal
  ideal domain, the quotient of a finite free algebra by its scalars is free.
* {forward}`Module.free_quotient_one_iff`: the quotients $`A / 1` (by the unit submodule $`1` of
  $`A` over $`R`) and $`A / R \cdot 1` are free together.
* {forward}`Module.Free.finrank_quotient_one_add_one`,
  {forward}`Module.Free.exists_basis_zero_eq_one`: when that quotient is free, it has rank one less
  than the algebra, and $`1` is the first vector of a basis.

## References

* B. H. Gross and M. Lucianovic, _On cubic rings and quaternion rings_, J. Number Theory 129
  (2009), 1468–1478, Lemma 1.1 and its proof: over a principal ideal domain or a local ring, the
  quotient of a free algebra of finite rank by its scalars is free.
-/

public section

open Module

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a linear functional {lean}`f` takes the value one at {lean}`v`, then the quotient
$`M / R \cdot v` is isomorphic to the kernel of {lean}`f`: the class of $`x` corresponds to
$`x - f x \cdot v`, and the inverse is induced by the inclusion of the kernel. -/
noncomputable def LinearMap.quotientSpanSingletonEquivKer {f : M →ₗ[R] R} {v : M} (hf : f v = 1) :
    (M ⧸ R ∙ v) ≃ₗ[R] LinearMap.ker f :=
  Submodule.quotientEquivOfIsCompl _ _ (LinearMap.isCompl_span_singleton_ker hf)

/-- The vector of $`\ker f` attached to a class of $`M / R \cdot v` lies in that class. -/
@[simp]
theorem LinearMap.mk_quotientSpanSingletonEquivKer_apply {f : M →ₗ[R] R} {v : M} (hf : f v = 1)
    (x : M ⧸ R ∙ v) : Submodule.Quotient.mk (quotientSpanSingletonEquivKer hf x : M) = x :=
  Submodule.mk_quotientEquivOfIsCompl_apply _ x

/-- The class of {lean}`x` in $`M / R \cdot v` corresponds to the vector {lean}`x - f x • v` of
$`\ker f`. -/
@[simp]
theorem LinearMap.quotientSpanSingletonEquivKer_apply_mk {f : M →ₗ[R] R} {v : M} (hf : f v = 1)
    (x : M) : (quotientSpanSingletonEquivKer hf (Submodule.Quotient.mk x) : M) = x - f x • v := by
  rw [quotientSpanSingletonEquivKer, Submodule.quotientEquivOfIsCompl_apply_mk,
    Submodule.coe_projectionOnto_apply, Submodule.projection_ker_span_singleton_apply hf]

/-- The inverse of {name}`LinearMap.quotientSpanSingletonEquivKer` sends a vector of $`\ker f` to
its class in $`M / R \cdot v`. -/
@[simp]
theorem LinearMap.quotientSpanSingletonEquivKer_symm_apply {f : M →ₗ[R] R} {v : M}
    (hf : f v = 1) (y : LinearMap.ker f) :
    (quotientSpanSingletonEquivKer hf).symm y = Submodule.Quotient.mk (y : M) :=
  Submodule.quotientEquivOfIsCompl_symm_apply _ _ _ y

end Ring

namespace Module.IsUnimodular

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {v : M}

/-- The quotient of a projective module by the line through a unimodular vector is projective:
it is isomorphic to the kernel of a functional taking the value one at the vector, which is a
direct summand. -/
theorem projective_quotient [Module.Projective R M] (hv : IsUnimodular R v) :
    Module.Projective R (M ⧸ R ∙ v) := by
  obtain ⟨f, hf⟩ := isUnimodular_iff.mp hv
  exact .of_split
    ((LinearMap.ker f).subtype ∘ₗ (LinearMap.quotientSpanSingletonEquivKer hf).toLinearMap)
    (R ∙ v).mkQ (LinearMap.ext fun x ↦ by simp)

/-- A unimodular vector {lean}`v` followed by lifts of the vectors of any basis {lean}`b` of
$`M / R \cdot v` is a basis of {lean}`M`. -/
theorem exists_basis_finCons (hv : IsUnimodular R v) {m : ℕ} (b : Basis (Fin m) R (M ⧸ R ∙ v)) :
    ∃ e : Basis (Fin (m + 1)) R M, e 0 = v ∧ ∀ i, (R ∙ v).mkQ (e i.succ) = b i := by
  obtain ⟨f, hf⟩ := isUnimodular_iff.mp hv
  obtain ⟨e, he0, he⟩ := Basis.exists_basis_finCons_of_apply_eq_one hf
    (b.map (LinearMap.quotientSpanSingletonEquivKer hf))
  refine ⟨e, he0, fun i ↦ ?_⟩
  rw [he, Basis.map_apply, Submodule.mkQ_apply, LinearMap.mk_quotientSpanSingletonEquivKer_apply]

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : M}

/-- Over a local ring, the quotient of a finite projective module by the line through a
unimodular vector is free. -/
theorem free_quotient_of_isLocalRing [IsLocalRing R] [Module.Finite R M] [Module.Projective R M]
    (hv : IsUnimodular R v) : Module.Free R (M ⧸ R ∙ v) :=
  have := hv.projective_quotient
  free_of_flat_of_isLocalRing

/-- Over a principal ideal domain, the quotient of a finite free module by the line through a
unimodular vector is free. -/
theorem free_quotient_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] [Module.Free R M] (hv : IsUnimodular R v) :
    Module.Free R (M ⧸ R ∙ v) := by
  obtain ⟨f, hf⟩ := isUnimodular_iff.mp hv
  -- The quotient is isomorphic to the kernel of `f`, a submodule of a finite free module.
  exact .of_equiv (LinearMap.quotientSpanSingletonEquivKer hf).symm

/-- If the quotient of a finite module by the line through a unimodular vector is free, its rank
is one less than that of the module. -/
theorem finrank_quotient_add_one [Nontrivial R] [Module.Finite R M] [Module.Free R (M ⧸ R ∙ v)]
    (hv : IsUnimodular R v) : finrank R (M ⧸ R ∙ v) + 1 = finrank R M := by
  obtain ⟨e, -, -⟩ := hv.exists_basis_finCons (finBasis R (M ⧸ R ∙ v))
  rw [finrank_eq_card_basis e, Fintype.card_fin]

/-- If the quotient of a finite module of rank $`n + 1` by the line through a unimodular vector
{lean}`v` is free, then {lean}`v` is the first vector of a basis indexed by {lean}`Fin (n + 1)`.
Over a local ring or a principal ideal domain the quotient is free
({name}`Module.IsUnimodular.free_quotient_of_isLocalRing`,
{name}`Module.IsUnimodular.free_quotient_of_isPrincipalIdealRing`); in rank two {lean}`v` is the
first vector of a basis over every commutative ring
({name}`Module.IsUnimodular.exists_basis_zero_eq`). -/
theorem exists_basis_zero_eq_of_free_quotient [Module.Finite R M] [Module.Free R (M ⧸ R ∙ v)]
    {n : ℕ} (hM : finrank R M = n + 1) (hv : IsUnimodular R v) :
    ∃ e : Basis (Fin (n + 1)) R M, e 0 = v := by
  -- Over the zero ring every module is zero, and has a basis indexed by any type.
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R M
    exact ⟨.ofRepr (.ofSubsingleton _ _), Subsingleton.elim _ _⟩
  have hn : finrank R (M ⧸ R ∙ v) = n := by
    have := hv.finrank_quotient_add_one
    omega
  obtain ⟨e, he0, -⟩ := hv.exists_basis_finCons (finBasisOfFinrankEq R _ hn)
  exact ⟨e, he0⟩

end CommRing

end Module.IsUnimodular

/-! ### The quotient of a free algebra by its scalars -/

namespace Module

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The scalars {lean}`(1 : Submodule R A)` are the line $`R \cdot 1`, so the two quotients are free
together. This moves the freeness instances below to $`A / R \cdot 1`, the quotient in which
{name}`Module.IsUnimodular.exists_basis_finCons` places the images of a basis. -/
theorem free_quotient_one_iff :
    Module.Free R (A ⧸ (1 : Submodule R A)) ↔ Module.Free R (A ⧸ R ∙ (1 : A)) := by
  rw [Submodule.one_eq_span]

/-- Over a local ring, the quotient of a finite free algebra by its scalars is free. -/
instance free_quotient_one_of_isLocalRing [IsLocalRing R] [Module.Finite R A] [Module.Free R A] :
    Module.Free R (A ⧸ (1 : Submodule R A)) := by
  cases subsingleton_or_nontrivial A
  · infer_instance
  exact free_quotient_one_iff.2 Module.Free.isUnimodular_one.free_quotient_of_isLocalRing

/-- Over a principal ideal domain, the quotient of a finite free algebra by its scalars is free. -/
instance free_quotient_one_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R A] [Module.Free R A] : Module.Free R (A ⧸ (1 : Submodule R A)) := by
  cases subsingleton_or_nontrivial A
  · infer_instance
  exact free_quotient_one_iff.2 Module.Free.isUnimodular_one.free_quotient_of_isPrincipalIdealRing

namespace Free

variable [Module.Free R A] [Module.Free R (A ⧸ (1 : Submodule R A))]

/-- The quotient of a nonzero finite free algebra by its scalars, when free (for instance over a
local ring or a principal ideal domain), has rank one less than the algebra. -/
theorem finrank_quotient_one_add_one [Module.Finite R A] [Nontrivial A] :
    finrank R (A ⧸ (1 : Submodule R A)) + 1 = finrank R A := by
  have : Nontrivial R := Module.nontrivial R A
  have : Module.Free R (A ⧸ R ∙ (1 : A)) := free_quotient_one_iff.1 ‹_›
  rw [Submodule.one_eq_span]
  exact isUnimodular_one.finrank_quotient_add_one

/-- In a free algebra of rank $`n + 1` whose quotient by the scalars is free (for instance over a
local ring or a principal ideal domain), $`1` is the first vector of a basis indexed by
{lean}`Fin (n + 1)`. -/
theorem exists_basis_zero_eq_one {n : ℕ} (hA : finrank R A = n + 1) :
    ∃ b : Basis (Fin (n + 1)) R A, b 0 = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R A
    exact ⟨.ofRepr (.ofSubsingleton _ _), Subsingleton.elim _ _⟩
  have := Module.finite_of_finrank_eq_succ hA
  have : Nontrivial A := Module.nontrivial_of_finrank_eq_succ hA
  have : Module.Free R (A ⧸ R ∙ (1 : A)) := free_quotient_one_iff.1 ‹_›
  exact isUnimodular_one.exists_basis_zero_eq_of_free_quotient hA

end Free

end Module
