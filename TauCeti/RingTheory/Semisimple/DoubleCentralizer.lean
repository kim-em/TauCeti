/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.SimpleRing.Basic
public import TauCeti.LinearAlgebra.End.Centralizer.Basic
public import TauCeti.RingTheory.SimpleModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The double centralizer theorem

Mathlib's Jacobson density theorem ({name}`Module.Finite.toModuleEnd_moduleEnd_surjective`) says
that for a semisimple $`R`-module $`M` which is finite over its endomorphism ring
$`D = \operatorname{End}_R(M)` ({name}`Module.End`), the natural map
$`R \to \operatorname{End}_D(M)` is *surjective*. This file sharpens that to a *bijection* for a
faithful such $`M`, so that $`R` is recovered from its action:
$`R \simeq_{+*} \operatorname{End}_D(M)`.

The half that is missing upstream is injectivity, and injectivity is exactly faithfulness of $`M`.
Faithfulness is not automatic, but it is automatic in the case the structure theory cares about:
a nontrivial module over a *simple* ring is faithful, because the elements killing $`M` form a
two-sided ideal not containing $`1`. So over a simple ring every nontrivial semisimple module finite
over $`D` gives $`R \simeq_{+*} \operatorname{End}_D(M)`. When $`M` is simple, this is the
Wedderburn presentation in module-internal form: no ambient base field is involved, only finiteness
over $`D`.

The last section restates the theorem in the form a representation uses: for a subalgebra $`A` of
$`\operatorname{End}_K(N)` over which $`N` is semisimple, the double centralizer of $`A` _inside_
$`\operatorname{End}_K(N)` is $`A` itself. Here faithfulness is automatic, $`A` being a set of
endomorphisms, so only Mathlib's surjectivity is needed; the centralizer $`A'` is the ring of
$`A`-linear endomorphisms of $`N`, and an element of $`A''` is exactly an $`A'`-linear
endomorphism. This is a different theorem from
{name (scope := "TauCeti.Algebra.CentralSimple.Centralizer.Simple")}`Subalgebra.centralizer_centralizer_of_isSimpleRing`
of {module -checked}`TauCeti.Algebra.CentralSimple.Centralizer.Simple`, which computes the double
centralizer of a _simple_ subalgebra of a central simple algebra by a dimension count; neither
hypothesis implies the other.

## Main results

* {forward}`TauCeti.faithfulSMul_of_isSimpleRing`: a nontrivial module over a simple ring is
  faithful.
* {forward}`TauCeti.toModuleEnd_moduleEnd_bijective`: *the double centralizer theorem*. For a
  faithful semisimple module $`M` finite over $`D = \operatorname{End}_R(M)`, the map
  $`R \to \operatorname{End}_D(M)` is bijective; {forward}`TauCeti.ringEquivEndEnd` packages it
  as a ring isomorphism, and {forward}`TauCeti.algEquivEndEnd` as an algebra isomorphism over a
  compatible base ring.
* {forward}`TauCeti.toModuleEnd_moduleEnd_bijective_of_isSimpleRing`: the specialization to a
  nontrivial semisimple module over a simple ring, where faithfulness is automatic.
* {forward}`LinearIndependent.exists_smul_eq`: the Jacobson-Chevalley form of density. Over a
  simple module, a single element of $`R` carries any finite $`D`-linearly independent family
  to an arbitrary family of targets.
* {forward}`Algebra.lsmul_surjective_of_forall_end_eq_smul`: a finite semisimple module with scalar
  commuting endomorphisms has full endomorphism algebra as the image of its action.
* {forward}`TauCeti.algEquivEndEndOfIsSimpleRing`: the finite-dimensional-algebra form, where the
  finiteness hypothesis is supplied by finiteness over a commutative base ring acting compatibly.
* {forward}`Subalgebra.centralizer_centralizer_of_isSemisimpleModule`: the *subalgebra form*. A
  subalgebra $`A` of $`\operatorname{End}_K(N)` over which $`N` is semisimple, $`N` finite over
  $`\operatorname{End}_A(N)`, is its own double centralizer inside $`\operatorname{End}_K(N)`.
* {forward}`AlgHom.centralizer_centralizer_range`: the same statement for the image of a semisimple
  algebra, the form a representation supplies. The image, not the algebra itself, is what the
  double centralizer returns, since the representation need not be faithful.
* {forward}`Subalgebra.exists_mem_centralizer_apply_eq_iff_of_isSemisimpleModule` and
  {forward}`AlgHom.exists_mem_centralizer_range_apply_eq_iff`: an endomorphism commuting with $`A`
  (respectively with the image of a semisimple algebra) carries $`w` to $`x` exactly when everything
  in $`A` killing $`w` kills $`x`.

## Implementation notes

The finiteness hypothesis is {name}`Module.Finite` of $`M` over $`\operatorname{End}_R(M)`,
finiteness over the endomorphism ring itself, rather than finite-dimensionality over an unrelated
base ring. That is the hypothesis surjectivity of the action needs. When a base ring $`K` acts
compatibly, its scalars are $`R`-linear endomorphisms, so {name}`Module.Finite` of $`M` over $`K`
gives it by {name}`Module.Finite.of_restrictScalars_finite`.

The scalar-commutant form {forward}`Algebra.lsmul_surjective_of_forall_end_eq_smul` factors the
density argument used for monoid representations in
{module -checked}`TauCeti.RepresentationTheory.Irreducible`. It separates the density input from any
particular version of Schur's lemma.

A faithful simple module makes $`R` a _primitive_ ring, not necessarily a simple one, so
{forward}`TauCeti.toModuleEnd_moduleEnd_bijective` is genuinely more general than its simple-ring
corollary. It is also stated for a merely semisimple $`M`, which is all that Mathlib's surjectivity
needs.

The main theorem is named after the Mathlib lemma it sharpens,
{name}`Module.Finite.toModuleEnd_moduleEnd_surjective`, keeping the surjective/bijective pair in
step.

## References

See T. Y. Lam, _A First Course in Noncommutative Rings_, GTM 131, Chapter 4, and N. Jacobson,
_Basic Algebra II_, Chapter 4.
-/

public section

open Module

namespace TauCeti

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-! ### Faithfulness over a simple ring -/

/-- A nontrivial module over a simple ring is faithful: the elements of {lean}`R` killing {lean}`M`
are the kernel of a ring homomorphism out of {lean}`R`, a two-sided ideal not containing $`1`, hence
{lean}`(⊥ : TwoSidedIdeal R)`. -/
theorem faithfulSMul_of_isSimpleRing [IsSimpleRing R] [Nontrivial M] : FaithfulSMul R M where
  eq_of_smul_eq_smul {_ _} h :=
    (Module.toModuleEnd (Module.End R M) M (S := R)).injective (LinearMap.ext h)

/-! ### The double centralizer theorem -/

section Density

variable (R M)

/-- *The double centralizer theorem.* Let {lean}`M` be a faithful semisimple {lean}`R`-module which
is finite over its endomorphism ring $`D` = {lean}`Module.End R M`. Then the natural map
{lean}`R → Module.End (Module.End R M) M` is bijective: {lean}`R` is exactly the ring of
$`D`-linear endomorphisms of {lean}`M`.

This sharpens Mathlib's {name}`Module.Finite.toModuleEnd_moduleEnd_surjective` from surjectivity to
bijectivity; the extra input is faithfulness, which is what makes the map injective. -/
theorem toModuleEnd_moduleEnd_bijective [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] :
    Function.Bijective (Module.toModuleEnd (Module.End R M) M (S := R)) :=
  ⟨fun _ _ h ↦ eq_of_smul_eq_smul (α := M) fun m ↦ LinearMap.congr_fun h m,
    Module.Finite.toModuleEnd_moduleEnd_surjective⟩

/-- The double centralizer theorem as a ring isomorphism: a faithful semisimple module finite over
its endomorphism ring $`D` identifies {lean}`R` with
{lean}`Module.End (Module.End R M) M`. -/
noncomputable def ringEquivEndEnd [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] :
    R ≃+* Module.End (Module.End R M) M :=
  RingEquiv.ofBijective _ (toModuleEnd_moduleEnd_bijective R M)

variable {R M}

@[simp]
theorem ringEquivEndEnd_apply [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] (r : R) (m : M) :
    ringEquivEndEnd R M r m = r • m := by
  simp [ringEquivEndEnd]

@[simp]
theorem ringEquivEndEnd_symm_smul [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] (f : Module.End (Module.End R M) M) (m : M) :
    (ringEquivEndEnd R M).symm f • m = f m := by
  rw [← ringEquivEndEnd_apply ((ringEquivEndEnd R M).symm f) m, RingEquiv.apply_symm_apply]

variable (R M)

/-- The double centralizer isomorphism as an isomorphism of {lean}`K`-algebras, for a commutative
base ring {lean}`K` acting on {lean}`M` compatibly with {lean}`R`. -/
noncomputable def algEquivEndEnd (K : Type*) [CommSemiring K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] :
    R ≃ₐ[K] Module.End (Module.End R M) M :=
  AlgEquiv.ofCommutes (e := ringEquivEndEnd R M) fun k ↦ by
    ext m
    rw [ringEquivEndEnd_apply, algebraMap_smul, Module.algebraMap_end_apply]

variable {R M}

@[simp]
theorem algEquivEndEnd_apply (K : Type*) [CommSemiring K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] (r : R) (m : M) :
    algEquivEndEnd R M K r m = r • m :=
  ringEquivEndEnd_apply r m

@[simp]
theorem algEquivEndEnd_symm_smul (K : Type*) [CommSemiring K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [IsSemisimpleModule R M] [FaithfulSMul R M]
    [Module.Finite (Module.End R M) M] (f : Module.End (Module.End R M) M) (m : M) :
    (algEquivEndEnd R M K).symm f • m = f m := by
  rw [← algEquivEndEnd_apply K ((algEquivEndEnd R M K).symm f) m, AlgEquiv.apply_symm_apply]

variable (R M)

/-- *The double centralizer theorem for a simple ring.* A nontrivial semisimple module over a
simple ring is automatically faithful. If it is finite over its endomorphism ring $`D`, it presents
{lean}`R` as {lean}`Module.End (Module.End R M) M`. -/
theorem toModuleEnd_moduleEnd_bijective_of_isSimpleRing [IsSimpleRing R]
    [IsSemisimpleModule R M] [Nontrivial M] [Module.Finite (Module.End R M) M] :
    Function.Bijective (Module.toModuleEnd (Module.End R M) M (S := R)) :=
  have := faithfulSMul_of_isSimpleRing (R := R) (M := M)
  toModuleEnd_moduleEnd_bijective R M

end Density

/-! ### Jacobson-Chevalley density -/

/-- *Jacobson-Chevalley density.* For a simple module {lean}`M`, a finite linearly independent
family over $`D` = {lean}`Module.End R M` can be carried to an arbitrary family of targets by a
single scalar from {lean}`R`. No finiteness assumption on {lean}`M` is needed.

Linear independence is essential: a $`D`-linear relation among the $`v(i)` is inherited by the
$`r \cdot v i`, so the targets could not be arbitrary. -/
theorem _root_.LinearIndependent.exists_smul_eq [IsSimpleModule R M]
    {ι : Type*} [Finite ι] {v : ι → M}
    (hv : LinearIndependent (Module.End R M) v) (w : ι → M) :
    ∃ r : R, ∀ i, r • v i = w i := by
  classical
  -- `v` is a basis of its span, so it has the prescribed values under some `D`-linear map on that
  -- span; extend that map to all of `M` and let density realize the extension by a scalar.
  obtain ⟨f, hf⟩ := ((Basis.span hv).constr ℕ w).exists_extend
  obtain ⟨r, hr⟩ := jacobson_density (R := R) f (Set.finite_range v).toFinset
  refine ⟨r, fun i ↦ ?_⟩
  have hvi : f (v i) = w i := by
    -- `f` agrees on the span with `(Basis.span hv).constr ℕ w`, which sends the `i`-th basis
    -- vector to `w i`; that basis vector is `v i` viewed inside the span.
    have h := LinearMap.congr_fun hf ((Basis.span hv) i)
    rw [Basis.constr_basis] at h
    simpa using h
  exact (hr (v i) (by simp)).symm.trans hvi

/-! ### The finite-dimensional algebra case -/

/-- *Density with scalar commutant.* If a finite semisimple module has only scalar commuting
endomorphisms, its acting algebra realizes every linear endomorphism over the base ring.
Neither algebraic closedness nor faithfulness of the action is required. -/
theorem _root_.Algebra.lsmul_surjective_of_forall_end_eq_smul
    {K : Type*} [CommSemiring K] [Algebra K R] [Module K M] [IsScalarTower K R M]
    [Module.Finite K M] [IsSemisimpleModule R M]
    (h : ∀ g : Module.End R M, ∃ c : K, ∀ m : M, g m = c • m) :
    Function.Surjective (Algebra.lsmul K K M : R →ₐ[K] Module.End K M) := by
  have : Module.Finite (Module.End R M) M :=
    Module.Finite.of_restrictScalars_finite K (Module.End R M) M
  intro f
  -- Scalar commutants make every K-linear map linear over the whole commutant.
  let f' : Module.End (Module.End R M) M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g m => by
        obtain ⟨c, hc⟩ := h g
        simpa only [Module.End.smul_def, RingHom.id_apply, hc] using f.map_smul c m }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) f'
  exact ⟨r, LinearMap.ext fun m => LinearMap.congr_fun hr m⟩

variable (R M)

/-- *The double centralizer theorem for a finite module over a simple algebra.* If {lean}`R` is a
simple {lean}`K`-algebra and {lean}`M` a nontrivial semisimple {lean}`R`-module finite as a
{lean}`K`-module, then {lean}`M` presents {lean}`R` as the algebra of $`D`-linear endomorphisms of
{lean}`M`, where $`D` = {lean}`Module.End R M`. -/
noncomputable def algEquivEndEndOfIsSimpleRing (K : Type*) [CommSemiring K] [Algebra K R]
    [Module K M] [IsScalarTower K R M] [Module.Finite K M] [IsSimpleRing R]
    [IsSemisimpleModule R M] [Nontrivial M] :
    R ≃ₐ[K] Module.End (Module.End R M) M :=
  have := faithfulSMul_of_isSimpleRing (R := R) (M := M)
  have := Module.Finite.of_restrictScalars_finite K (Module.End R M) M
  algEquivEndEnd R M K

variable {R M}

@[simp]
theorem algEquivEndEndOfIsSimpleRing_apply (K : Type*) [CommSemiring K] [Algebra K R] [Module K M]
    [IsScalarTower K R M] [Module.Finite K M] [IsSimpleRing R]
    [IsSemisimpleModule R M] [Nontrivial M] (r : R) (m : M) :
    algEquivEndEndOfIsSimpleRing R M K r m = r • m :=
  have := faithfulSMul_of_isSimpleRing (R := R) (M := M)
  have := Module.Finite.of_restrictScalars_finite K (Module.End R M) M
  algEquivEndEnd_apply K r m

@[simp]
theorem algEquivEndEndOfIsSimpleRing_symm_smul (K : Type*) [CommSemiring K] [Algebra K R]
    [Module K M] [IsScalarTower K R M] [Module.Finite K M] [IsSimpleRing R]
    [IsSemisimpleModule R M] [Nontrivial M]
    (f : Module.End (Module.End R M) M) (m : M) :
    (algEquivEndEndOfIsSimpleRing R M K).symm f • m = f m := by
  rw [← algEquivEndEndOfIsSimpleRing_apply K ((algEquivEndEndOfIsSimpleRing R M K).symm f) m,
    AlgEquiv.apply_symm_apply]

/-! ### The double centralizer of a subalgebra of an endomorphism algebra -/

section EndSubalgebra

variable {K : Type*} [CommRing K] {N : Type*} [AddCommGroup N] [Module K N]
  (A : Subalgebra K (Module.End K N))

/-- *The double centralizer theorem inside an endomorphism algebra.* Let {lean}`A` be a
{lean}`K`-subalgebra of {lean}`Module.End K N`, and suppose {lean}`N` is semisimple as an
{lean}`A`-module and finite over {lean}`Module.End A N`. Then {lean}`A` is its own double
centralizer: an endomorphism commuting with everything that commutes with {lean}`A` already lies in
{lean}`A`.

The inclusion $`A \le A''` is formal ({name}`Subalgebra.le_centralizer_centralizer`); the content is
the reverse one, which is Jacobson density. The centralizer $`A'` is the ring of {lean}`A`-linear
endomorphisms of {lean}`N`, so an element of $`A''` is an $`A'`-linear endomorphism, and density
writes every such endomorphism as the action of an element of {lean}`A`.

Finiteness is over {lean}`Module.End A N`, the hypothesis density actually needs; a caller with a
finite {lean}`K`-module {lean}`N` gets it from {name}`Module.Finite.of_restrictScalars_finite`. -/
theorem _root_.Subalgebra.centralizer_centralizer_of_isSemisimpleModule
    [Module.Finite (Module.End A N) N] [IsSemisimpleModule A N] :
    Subalgebra.centralizer K
        (Subalgebra.centralizer K (A : Set (Module.End K N)) : Set (Module.End K N)) = A := by
  refine le_antisymm (fun x hx => ?_) (Subalgebra.le_centralizer_centralizer K)
  rw [Subalgebra.mem_centralizer_iff] at hx
  -- `x` commutes with every `A`-linear endomorphism, so it is `A'`-linear.
  let f : Module.End (Module.End A N) N :=
    { toFun := x
      map_add' := x.map_add
      map_smul' := fun g m => by
        -- Evaluating the commutation of `x` with `g.restrictScalars K` at `m` gives
        -- `x (g m) = g (x m)`, which is the required `A'`-linearity once the scalar action of
        -- `Module.End ↥A N` on `N` is `Module.End.smul_def` and the restriction of scalars is
        -- `LinearMap.coe_restrictScalars`.
        have h := congrArg (fun t : Module.End K N => t m)
          (hx _ (A.restrictScalars_mem_centralizer g))
        simpa only [Module.End.smul_def, RingHom.id_apply, _root_.mul_apply_eq_comp,
          LinearMap.coe_restrictScalars] using h.symm }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := N) f
  have hx' : x = (a : Module.End K N) := by
    ext m
    exact (congrArg (fun t : Module.End (Module.End A N) N => t m) ha).symm
  exact hx' ▸ a.property

/-- *The double centralizer theorem for the image of a semisimple algebra.* The image of a
semisimple {lean}`K`-algebra {lean}`S` in {lean}`Module.End K N` is its own double centralizer when
{lean}`N` is finite over the endomorphism ring of the image's action.

The image is a quotient of {lean}`S`, hence semisimple, so {lean}`N` is a semisimple module over it
and {name}`Subalgebra.centralizer_centralizer_of_isSemisimpleModule` applies. A caller with a finite
{lean}`K`-module gets the required finiteness from {name}`Module.Finite.of_restrictScalars_finite`.
It is the image and not {lean}`S` that is recovered: the representation {lean}`S → Module.End K N`
need not be injective. -/
theorem _root_.AlgHom.centralizer_centralizer_range
    {S : Type*} [Ring S] [Algebra K S] [IsSemisimpleRing S] (ρ : S →ₐ[K] Module.End K N)
    [Module.Finite (Module.End ρ.range N) N] :
    Subalgebra.centralizer K
        (Subalgebra.centralizer K (ρ.range : Set (Module.End K N)) : Set (Module.End K N)) =
      ρ.range := by
  have : IsSemisimpleRing ρ.range :=
    RingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict.toRingHom
      (AlgHom.rangeRestrict_surjective _)
  have : IsSemisimpleModule ρ.range N := IsSemisimpleRing.isSemisimpleModule
  exact Subalgebra.centralizer_centralizer_of_isSemisimpleModule _

/-- *The centralizer moves vectors as freely as annihilators allow.* Let {lean}`A` be a
{lean}`K`-subalgebra of {lean}`Module.End K N` over which {lean}`N` is semisimple. Some endomorphism
commuting with {lean}`A` sends {lean}`w` to {lean}`x` if and only if every element of {lean}`A`
annihilating {lean}`w` also annihilates {lean}`x`. -/
theorem _root_.Subalgebra.exists_mem_centralizer_apply_eq_iff_of_isSemisimpleModule
    [IsSemisimpleModule A N] {w x : N} :
    (∃ f ∈ Subalgebra.centralizer K (A : Set (Module.End K N)), f w = x) ↔
      ∀ a ∈ A, a w = 0 → a x = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨f, hf, rfl⟩ a ha haw
    rw [← _root_.mul_apply_eq_comp, (Subalgebra.mem_centralizer_iff K).1 hf a ha,
      _root_.mul_apply_eq_comp, haw, map_zero]
  obtain ⟨f, hf⟩ := (IsSemisimpleModule.exists_apply_eq_iff (R := A)).mpr
    fun a ha => h a a.property ha
  exact ⟨f.restrictScalars K, A.restrictScalars_mem_centralizer f, hf⟩

/-- *The centralizer of a semisimple image moves vectors as freely as annihilators allow.* For a
semisimple {lean}`K`-algebra {lean}`S` acting on {lean}`N` through {lean}`ρ`, some endomorphism
commuting with the image of {lean}`ρ` sends {lean}`w` to {lean}`x` if and only if every $`s` with
$`\rho s w = 0` also has $`\rho s x = 0`. -/
theorem _root_.AlgHom.exists_mem_centralizer_range_apply_eq_iff {S : Type*} [Ring S] [Algebra K S]
    [IsSemisimpleRing S] (ρ : S →ₐ[K] Module.End K N) {w x : N} :
    (∃ f ∈ Subalgebra.centralizer K (Set.range ρ), f w = x) ↔ ∀ s, ρ s w = 0 → ρ s x = 0 := by
  have : IsSemisimpleRing ρ.range :=
    RingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict.toRingHom
      (AlgHom.rangeRestrict_surjective _)
  have : IsSemisimpleModule ρ.range N := IsSemisimpleRing.isSemisimpleModule
  rw [← AlgHom.coe_range, Subalgebra.exists_mem_centralizer_apply_eq_iff_of_isSemisimpleModule]
  exact ⟨fun h s => h _ ⟨s, rfl⟩, by rintro h _ ⟨s, rfl⟩; exact h s⟩

end EndSubalgebra

end TauCeti
