/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Lie.Solvable.Basic
public import TauCeti.Algebra.Lie.Subalgebra.Normalizer
import TauCeti.LinearAlgebra.Projection.ProdEquiv
import TauCeti.LinearAlgebra.Submodule.Compl
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognising a semidirect sum from an ideal and a complementary subalgebra

Mathlib's {name}`LieAlgebra.SemiDirectSum` $`K\,L\,\psi`, written $`K \rtimes_{\psi} L`, is the
_external_ semidirect sum of two Lie algebras twisted by a Lie homomorphism $`\psi` over $`R` from
$`L` to the Lie derivations {name}`LieDerivation` $`R\,K\,K`.
A Lie algebra $`L` is presented _internally_ as a semidirect sum by an ideal $`S`, a Lie subalgebra
$`H`, and the requirement that the two underlying submodules be complementary. This file connects
the two descriptions.

The twisting homomorphism is the adjoint action. An ideal $`S` of $`L` is stable under $`[x, -]` for
every $`x : L`, and the Jacobi identity says exactly that the resulting endomorphism of $`S` is a
Lie derivation; the assignment is itself a homomorphism of Lie algebras, so it gives the adjoint map
$`\operatorname{ad}(S)`, a Lie homomorphism over $`R` from $`L` to the Lie derivations of $`S`.
Restricting it along the inclusion of a Lie subalgebra $`H` produces the $`\psi` that a semidirect
sum needs, and when $`S` and $`H` are complementary as submodules, $`(s, h) \mapsto s + h` is an
isomorphism of Lie algebras over $`R` from $`S \rtimes_{\psi} H` to $`L`.

In the converse direction, an external semidirect sum $`K \rtimes_{\psi} L` carries such internal
data tautologically: the kernel of the projection to $`L` is an ideal, the range of the inclusion of
$`L` is a Lie subalgebra, and the two are complementary. So neither presentation is more general
than the other, and a theorem may be stated against the external form without loss.

The file also records two closure properties of the external semidirect sum. It is module-finite
when both factors are, by transport along the linear equivalence
{name (full := LieAlgebra.SemiDirectSum.toProdl)}`toProdl` with the product, and solvable when both
factors are, because it is an extension of $`L` by $`K`: the range of
{name (full := LieAlgebra.SemiDirectSum.inl)}`inl` is the kernel of the surjection
{name (full := LieAlgebra.SemiDirectSum.projr)}`projr`.

## Main definitions

* {forward}`LieIdeal.ad`: the adjoint action of $`L` on an ideal $`S`, as a Lie homomorphism over
  $`R` from $`L` to {name}`LieDerivation` of $`R`, $`S`, $`S`. The $`\psi` attached to a Lie
  subalgebra $`H` is the composite {name}`LieHom.comp` of {forward}`LieIdeal.ad` $`S` with
  {name}`LieSubalgebra.incl` of $`H`.
* {forward}`LieIdeal.semiDirectSumHom`: the Lie homomorphism from $`S \rtimes_{\psi} H` to $`L`
  given by $`(s, h) \mapsto s + h`.
* {forward}`LieIdeal.semiDirectSumEquiv`: that homomorphism as an isomorphism, when the underlying
  submodules of $`S` and $`H` are complementary.
* {forward}`LieDerivation.lineHom`: a single derivation $`D`, as the Lie homomorphism
  $`t \mapsto t \cdot D` out of the one-dimensional abelian Lie algebra $`R`. The semidirect sum
  $`L \rtimes R` twisted by {forward}`LieDerivation.lineHom` of $`D` adjoins $`D` to $`L` as an
  element {name (full := LieAlgebra.SemiDirectSum.inr)}`inr` of $`1` whose bracket with
  $`\operatorname{inl}(x)` is $`\operatorname{inl}(D(x))`
  ({forward}`LieDerivation.lie_inr_lineHom_one_inl`).

## Main statements

* {forward}`LieIdeal.nonempty_lieEquiv_semiDirectSum` and
  {forward}`LieIdeal.exists_lieEquiv_semiDirectSum`: *the recognition theorem*, in the
  existence-of-a-Lie-isomorphism (over $`R`, from $`L` to $`S \rtimes_{\psi} H`) form that consumers
  of a splitting hypothesis take as input.
* {forward}`LieSubalgebra.isCompl_idealOfLeNormalizer_comap_incl`: the ideal
  {name}`LieSubalgebra.idealOfLeNormalizer` of a subalgebra $`T'` normalizing $`T` is complemented
  by $`H` when $`T'` is the sum of $`T` and a subalgebra $`H` disjoint from $`T`, the input that the
  recognition isomorphism consumes.
* {forward}`LieIdeal.semiDirectSumEquiv_symm_apply_right_eq_zero_iff` and
  {forward}`LieIdeal.semiDirectSumEquiv_symm_apply_left_eq_zero_iff`: the recognition isomorphism
  carries $`S` and $`H` onto the two factors, which is what lets a statement about the left factor
  be read back as a statement about the ideal.
* {forward}`LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr`: the converse, that an external
  semidirect sum is internally presented by the kernel of
  {name (full := LieAlgebra.SemiDirectSum.projr)}`projr` and the range of
  {name (full := LieAlgebra.SemiDirectSum.inr)}`inr`, with
  {forward}`LieAlgebra.SemiDirectSum.exists_lieEquiv_semiDirectSum_ker_projr` the resulting
  reconstruction.
* {forward}`LieIdeal.projection_lie` and {forward}`LieIdeal.projectionOnto_lie`: the projection onto
  the ideal along the complementary subalgebra is a map of modules over that subalgebra.
* Instances for module-finiteness over $`R` of $`K \rtimes_{\psi} L` and for solvability of
  $`K \rtimes_{\psi} L`: an external semidirect sum of module-finite, resp. solvable, Lie algebras
  is module-finite, resp. solvable.

## References

* {cite "fulton-harris1991"}[W. Fulton and J. Harris, _Representation Theory: A First Course_],
  Appendix E, §E.2, where Ado's theorem extends a representation of a solvable ideal across a
  complementary subalgebra.
-/

public section

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Ad

variable (S : LieIdeal R L)

/-- The adjoint action of a Lie algebra on one of its ideals, as a homomorphism into the Lie algebra
of Lie derivations of that ideal. The ideal is stable under $`[x, -]`, and the Jacobi identity is
both the Leibniz rule for each $`[x, -]` and the statement that $`x \mapsto [x, -]` preserves
brackets. -/
def ad : L →ₗ⁅R⁆ LieDerivation R S S where
  toFun x :=
    { toLinearMap := LieModule.toEnd R L S x
      leibniz' := fun a b => by
        simp only [LieModule.toEnd_apply_apply]
        rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
        abel_nf }
  map_add' x y := by ext a; simp
  map_smul' t x := by ext a; simp
  map_lie' {x y} := by
    ext a
    rw [LieDerivation.commutator_apply]
    simp only [LieDerivation.mk_coe, LieModule.toEnd_apply_apply]
    rw [leibniz_lie]
    abel_nf

@[simp]
theorem ad_apply_apply (x : L) (a : S) : ad S x a = ⁅x, a⁆ := (rfl)

end Ad

section Internal

variable (S : LieIdeal R L) (H : LieSubalgebra R L)

/-- The canonical map from the semidirect sum of an ideal {lean}`S` and a Lie subalgebra {lean}`H`
of {lean}`L`, twisted by the adjoint action of {lean}`H` on {lean}`S`, back to {lean}`L`: it adds
the two components. It is a homomorphism of Lie algebras because the twist is the adjoint action. -/
def semiDirectSumHom : (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) →ₗ⁅R⁆ L where
  toFun z := (z.left : L) + (z.right : L)
  map_add' z w := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk]
    push_cast
    abel
  map_smul' t z := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, RingHom.id_apply, smul_add]
    push_cast
    rfl
  map_lie' {z w} := by
    simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieHom.comp_apply, LieSubalgebra.coe_incl,
      ad_apply_apply, LieIdeal.coe_bracket_of_module, LieSubmodule.coe_add,
      LieSubmodule.coe_sub, LieSubmodule.coe_bracket, LieSubalgebra.coe_bracket]
    rw [add_lie, lie_add, lie_add, ← lie_skew (z.left : L) (w.right : L)]
    abel_nf

@[simp]
theorem semiDirectSumHom_apply (z : ↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) :
    semiDirectSumHom S H z = (z.left : L) + (z.right : L) := (rfl)

variable {S H}

theorem semiDirectSumHom_injective (h : Disjoint S.toSubmodule H.toSubmodule) :
    Function.Injective (semiDirectSumHom S H) := by
  intro z w hzw
  apply (LieAlgebra.SemiDirectSum.toProdl ((ad S).comp H.incl)).injective
  apply (S.toSubmodule.prodEquivSupOfDisjoint H.toSubmodule h).injective
  apply Subtype.val_injective
  simpa only [Submodule.coe_prodEquivSupOfDisjoint_apply, LieAlgebra.SemiDirectSum.toProdl_coe,
    LieAlgebra.SemiDirectSum.toProd_apply, semiDirectSumHom_apply] using hzw

theorem semiDirectSumHom_surjective (h : Codisjoint S.toSubmodule H.toSubmodule) :
    Function.Surjective (semiDirectSumHom S H) := by
  have hcoprod : Function.Surjective (S.toSubmodule.subtype.coprod H.toSubmodule.subtype) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.range_subtype]
    exact h.eq_top
  exact hcoprod.comp (LieAlgebra.SemiDirectSum.toProdl ((ad S).comp H.incl)).surjective

theorem semiDirectSumHom_bijective (h : IsCompl S.toSubmodule H.toSubmodule) :
    Function.Bijective (semiDirectSumHom S H) :=
  ⟨semiDirectSumHom_injective h.disjoint, semiDirectSumHom_surjective h.codisjoint⟩

variable (S H)

/-- *Internal recognition of a semidirect sum.* An ideal {lean}`S` and a Lie subalgebra {lean}`H` of
{lean}`L` whose underlying submodules are complementary exhibit {lean}`L` as the semidirect sum of
{lean}`S` and {lean}`H`, twisted by the adjoint action of {lean}`H` on {lean}`S`. -/
noncomputable def semiDirectSumEquiv (h : IsCompl S.toSubmodule H.toSubmodule) :
    (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) ≃ₗ⁅R⁆ L :=
  LieEquiv.ofBijective _ (semiDirectSumHom_bijective h)

@[simp]
theorem semiDirectSumEquiv_apply (h : IsCompl S.toSubmodule H.toSubmodule)
    (z : ↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) :
    semiDirectSumEquiv S H h z = (z.left : L) + (z.right : L) :=
  (LieEquiv.ofBijective_apply _ (semiDirectSumHom_bijective h) z).trans
    (semiDirectSumHom_apply S H z)

theorem semiDirectSumEquiv_inl (h : IsCompl S.toSubmodule H.toSubmodule) (s : S) :
    semiDirectSumEquiv S H h (LieAlgebra.SemiDirectSum.inl _ s) = (s : L) := by
  simp

theorem semiDirectSumEquiv_inr (h : IsCompl S.toSubmodule H.toSubmodule) (t : H) :
    semiDirectSumEquiv S H h (LieAlgebra.SemiDirectSum.inr _ t) = (t : L) := by
  simp

@[simp]
theorem semiDirectSumEquiv_symm_coe_left (h : IsCompl S.toSubmodule H.toSubmodule) (s : S) :
    (semiDirectSumEquiv S H h).symm (s : L) = LieAlgebra.SemiDirectSum.inl _ s := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_inl]

@[simp]
theorem semiDirectSumEquiv_symm_coe_right (h : IsCompl S.toSubmodule H.toSubmodule) (t : H) :
    (semiDirectSumEquiv S H h).symm (t : L) = LieAlgebra.SemiDirectSum.inr _ t := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_inr]

theorem semiDirectSumEquiv_symm_of_mem_left (h : IsCompl S.toSubmodule H.toSubmodule) {x : L}
    (hx : x ∈ S) :
    (semiDirectSumEquiv S H h).symm x = LieAlgebra.SemiDirectSum.inl _ ⟨x, hx⟩ :=
  semiDirectSumEquiv_symm_coe_left S H h ⟨x, hx⟩

theorem semiDirectSumEquiv_symm_of_mem_right (h : IsCompl S.toSubmodule H.toSubmodule) {x : L}
    (hx : x ∈ H) :
    (semiDirectSumEquiv S H h).symm x = LieAlgebra.SemiDirectSum.inr _ ⟨x, hx⟩ :=
  semiDirectSumEquiv_symm_coe_right S H h ⟨x, hx⟩

/-- The inverse of the recognition isomorphism is Mathlib's decomposition of an element of {lean}`L`
along the complementary pair {lean}`S.toSubmodule`, {lean}`H.toSubmodule`, read as an element of the
semidirect sum. -/
theorem semiDirectSumEquiv_symm_apply (h : IsCompl S.toSubmodule H.toSubmodule) (x : L) :
    (semiDirectSumEquiv S H h).symm x =
      ⟨((Submodule.prodEquivOfIsCompl _ _ h).symm x).1,
        ((Submodule.prodEquivOfIsCompl _ _ h).symm x).2⟩ := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_apply]
  exact ((Submodule.prodEquivOfIsCompl S.toSubmodule H.toSubmodule h).apply_symm_apply x).symm

/-- The recognition isomorphism identifies the ideal {lean}`S` with the left factor: an element of
{lean}`L` lies in {lean}`S` exactly when its preimage has vanishing right component. -/
@[simp]
theorem semiDirectSumEquiv_symm_apply_right_eq_zero_iff (h : IsCompl S.toSubmodule H.toSubmodule)
    {x : L} : ((semiDirectSumEquiv S H h).symm x).right = 0 ↔ x ∈ S := by
  rw [semiDirectSumEquiv_symm_apply]
  exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ h

/-- The recognition isomorphism identifies the Lie subalgebra {lean}`H` with the right factor: an
element of {lean}`L` lies in {lean}`H` exactly when its preimage has vanishing left component. -/
@[simp]
theorem semiDirectSumEquiv_symm_apply_left_eq_zero_iff (h : IsCompl S.toSubmodule H.toSubmodule)
    {x : L} : ((semiDirectSumEquiv S H h).symm x).left = 0 ↔ x ∈ H := by
  rw [semiDirectSumEquiv_symm_apply]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ h

/-- The recognition theorem in the external form a splitting hypothesis is stated in: an ideal and
a complementary Lie subalgebra make {lean}`L` isomorphic to a semidirect sum. -/
theorem nonempty_lieEquiv_semiDirectSum (h : IsCompl S.toSubmodule H.toSubmodule) :
    Nonempty (L ≃ₗ⁅R⁆ (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H)) :=
  ⟨(semiDirectSumEquiv S H h).symm⟩

/-- The recognition theorem with the twisting homomorphism existentially quantified, the form in
which a Levi-style decomposition theorem delivers its conclusion. -/
theorem exists_lieEquiv_semiDirectSum (h : IsCompl S.toSubmodule H.toSubmodule) :
    ∃ ψ : ↥H →ₗ⁅R⁆ LieDerivation R S S, Nonempty (L ≃ₗ⁅R⁆ (↥S ⋊⁅ψ⁆ ↥H)) :=
  ⟨_, nonempty_lieEquiv_semiDirectSum S H h⟩

variable {S H}

/-- The projection of {lean}`L` onto an ideal {lean}`S` along a complementary Lie subalgebra
{lean}`H` commutes with the adjoint action of {lean}`H`: it is a map of {lean}`H`-modules. -/
theorem projection_lie (h : IsCompl S.toSubmodule H.toSubmodule) (y : H) (x : L) :
    S.toSubmodule.projection H.toSubmodule h ⁅(y : L), x⁆ =
      ⁅(y : L), S.toSubmodule.projection H.toSubmodule h x⁆ := by
  have hS : ⁅(y : L), S.toSubmodule.projection H.toSubmodule h x⁆ ∈ S.toSubmodule :=
    S.lie_mem (Submodule.projection_apply_mem h x)
  have hH : ⁅(y : L), H.toSubmodule.projection S.toSubmodule h.symm x⁆ ∈ H.toSubmodule :=
    H.lie_mem y.property (Submodule.projection_apply_mem h.symm x)
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self h x, lie_add, map_add,
    Submodule.projection_apply_of_mem_left h hS, Submodule.projection_apply_of_mem_right h hH,
    add_zero]

/-- The projection of {lean}`L` onto an ideal {lean}`S` along a complementary Lie subalgebra
{lean}`H`, as a map $`L \to S`, commutes with the actions of {lean}`H`: it is a map of
{lean}`H`-modules. -/
theorem projectionOnto_lie (h : IsCompl S.toSubmodule H.toSubmodule) (y : H) (x : L) :
    S.toSubmodule.projectionOnto H.toSubmodule h ⁅(y : L), x⁆ =
      (⁅y, S.toSubmodule.projectionOnto H.toSubmodule h x⁆ : S) :=
  Subtype.ext <| by
    simpa only [Submodule.coe_projectionOnto_apply, LieSubalgebra.coe_bracket_of_module,
      LieSubmodule.coe_bracket] using projection_lie h y x

end Internal

end LieIdeal

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable {T T' H : LieSubalgebra R L}

/-- If {lean}`T'` is the sum of {lean}`T` and a Lie subalgebra {lean}`H` disjoint from {lean}`T`,
then the ideal {lean}`T.idealOfLeNormalizer hT'` of {lean}`T'` is complemented by {lean}`H`, read
inside {lean}`T'`. -/
theorem isCompl_idealOfLeNormalizer_comap_incl (hT' : T' ≤ T.normalizer)
    (hsup : T.toSubmodule ⊔ H.toSubmodule = T'.toSubmodule)
    (hdisj : Disjoint T.toSubmodule H.toSubmodule) :
    IsCompl (T.idealOfLeNormalizer hT').toSubmodule (H.comap T'.incl).toSubmodule := by
  have hTT' : T.toSubmodule ≤ T'.toSubmodule := hsup ▸ le_sup_left
  have hHT' : H.toSubmodule ≤ T'.toSubmodule := hsup ▸ le_sup_right
  have hI : (T.idealOfLeNormalizer hT').toSubmodule =
      T.toSubmodule.comap T'.toSubmodule.subtype := by
    ext x
    exact mem_idealOfLeNormalizer hT'
  have hH : (H.comap T'.incl).toSubmodule = H.toSubmodule.comap T'.toSubmodule.subtype := by
    ext x
    exact Iff.rfl
  rw [hI, hH]
  refine (Submodule.isCompl_comap_subtype_iff (U := T'.toSubmodule)).2
    ⟨hdisj.mono inf_le_right inf_le_right, ?_⟩
  rw [inf_eq_right.mpr hTT', inf_eq_right.mpr hHT']
  exact hsup.ge

end LieSubalgebra

namespace LieAlgebra.SemiDirectSum

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
variable (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

/-- A semidirect sum of module-finite Lie algebras is module-finite. -/
instance [Module.Finite R K] [Module.Finite R L] : Module.Finite R (K ⋊⁅ψ⁆ L) :=
  Module.Finite.equiv (toProdl ψ).symm

/-- A semidirect sum of solvable Lie algebras is solvable. -/
instance [IsSolvable K] [IsSolvable L] : IsSolvable (K ⋊⁅ψ⁆ L) := by
  have hker : IsSolvable (projr ψ).ker := by
    have h : IsSolvable (inl ψ).range := inferInstance
    rwa [IsExtension.exact (i := inl ψ) (p := projr ψ)] at h
  exact isSolvable_of_isSolvable_ker (f := projr ψ) hker inferInstance

/-- The range of the inclusion of the right factor consists of the elements whose left component
vanishes. This is not a {tactic}`simp` lemma: Mathlib's {name}`LieHom.mem_range` is already
{attr}`@[simp]` and rewrites the left-hand side to {lean}`∃ y, inr ψ y = z`. -/
theorem mem_range_inr {z : K ⋊⁅ψ⁆ L} : z ∈ (inr ψ).range ↔ z.left = 0 := by
  rw [LieHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ rfl, fun hz => ⟨z.right, by ext <;> simp [hz]⟩⟩

/-- An element of the semidirect sum lies in the kernel of the projection to {lean}`L` exactly when
its {lean}`L`-component vanishes. -/
theorem mem_ker_projr {x : K ⋊⁅ψ⁆ L} : x ∈ (projr ψ).ker ↔ x.right = 0 := by
  rw [LieHom.mem_ker, projr_mk]

/-- An external semidirect sum carries the internal data that recognises it: the kernel of the
projection onto the right factor is an ideal, the range of the inclusion of the right factor is a
Lie subalgebra, and their underlying submodules are complementary. -/
theorem isCompl_ker_projr_range_inr :
    IsCompl (LieSubmodule.toSubmodule (projr ψ).ker) (inr ψ).range.toSubmodule := by
  -- both submodules are pulled back from the two coordinate summands of `K × L` along the
  -- underlying linear equivalence, so this is Mathlib's product complement, transported
  have hker : LieSubmodule.toSubmodule (projr ψ).ker =
      Submodule.comap (toProdl ψ : (K ⋊⁅ψ⁆ L) →ₗ[R] K × L)
        (LinearMap.range (LinearMap.inl R K L)) := by
    ext z
    simp
  have hrange : (inr ψ).range.toSubmodule =
      Submodule.comap (toProdl ψ : (K ⋊⁅ψ⁆ L) →ₗ[R] K × L)
        (LinearMap.range (LinearMap.inr R K L)) := by
    ext z
    rw [LieSubalgebra.mem_toSubmodule, mem_range_inr]
    simp
  rw [hker, hrange, LinearMap.range_inl, LinearMap.range_inr]
  exact (Submodule.orderIsoMapComap (toProdl ψ)).symm.isCompl (Submodule.isCompl_fst_snd R K L)

/-- Every external semidirect sum is reconstructed by the internal recognition theorem applied to
the kernel of {name}`projr` and the range of {name}`inr`. Nothing is lost by stating a splitting
hypothesis in the external form. -/
theorem exists_lieEquiv_semiDirectSum_ker_projr :
    ∃ ψ' : ↥(inr ψ).range →ₗ⁅R⁆ LieDerivation R ↥(projr ψ).ker ↥(projr ψ).ker,
      Nonempty ((K ⋊⁅ψ⁆ L) ≃ₗ⁅R⁆ (↥(projr ψ).ker ⋊⁅ψ'⁆ ↥(inr ψ).range)) :=
  LieIdeal.exists_lieEquiv_semiDirectSum _ _ (isCompl_ker_projr_range_inr ψ)

end LieAlgebra.SemiDirectSum

namespace LieDerivation

-- The ring of scalars is used as a one-dimensional abelian Lie algebra.
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SemiDirectSum

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The derivation {lean}`D`, as the Lie homomorphism $`t \mapsto t \cdot D` out of the
one-dimensional abelian Lie algebra {lean}`R`. The semidirect sum {lean}`L ⋊⁅D.lineHom⁆ R` adjoins
{lean}`D` to {lean}`L`. -/
def lineHom (D : LieDerivation R L L) : R →ₗ⁅R⁆ LieDerivation R L L where
  toLinearMap := LinearMap.toSpanSingleton R _ D
  map_lie' := fun {a b} ↦ by simp [Ring.lie_def, mul_comm, smul_lie, lie_smul]

/-- {lean}`D.lineHom` sends {lean}`t` to $`t \cdot D`. -/
@[simp]
theorem lineHom_apply (D : LieDerivation R L L) (t : R) : D.lineHom t = t • D :=
  LinearMap.toSpanSingleton_apply R _ D t

/-- In the semidirect sum adjoining {lean}`D`, the bracket of the adjoined generator with {lean}`x`
is {lean}`D x`. -/
theorem lie_inr_lineHom_one_inl (D : LieDerivation R L L) (x : L) :
    ⁅inr D.lineHom (1 : R), inl D.lineHom x⁆ = inl D.lineHom (D x) := by
  simp only [inl_eq_mk, inr_eq_mk, lie_eq_mk]
  ext <;> simp [Ring.lie_def]

end LieDerivation
