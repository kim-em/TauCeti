/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint nilpotent cone

Let $`G = \operatorname{Spec} H` be an affine group over a commutative ring $`R` whose augmentation
cotangent space is finite projective, with Lie algebra $`\mathfrak{g}`, modelled as the dual of the
cotangent space. The group acts on $`\mathfrak{g}` by the adjoint representation
({name}`Derivation.adjointComodule`) and on the dual $`\mathfrak{g}^*` by the coadjoint
representation. The polynomial functions on $`\mathfrak{g}^*` are the symmetric algebra
$`\operatorname{Sym} \mathfrak{g}`, and $`G` acts on them through the comodule algebra
{name}`TauCeti.ComoduleAlgebra.symmetricAlgebra` of the adjoint comodule. The invariant functions
$`R[\mathfrak{g}^*]^G` ({forward}`TauCeti.coadjointInvariantPolynomials`) are the coordinate ring of
the coadjoint quotient $`\chi^* : \mathfrak{g}^* \to \mathfrak{g}^* // G`, and the *coadjoint
nilpotent cone* is its scheme-theoretic zero fibre $`\chi^{*-1}(0)`. Its ideal
({forward}`TauCeti.coadjointNilpotentConeIdeal`) is generated in $`\operatorname{Sym} \mathfrak{g}`
by the invariant functions vanishing at the origin, that is, it is the ideal
{name}`Subalgebra.symmetricAlgebraHilbertIdeal` of the invariants. No reduction is taken, so a point
of $`\mathfrak{g}^*` with values in a nonreduced algebra lies on the cone only when every invariant
function vanishing at the origin vanishes there.

The general properties of {name}`Subalgebra.symmetricAlgebraHilbertIdeal` specialize: the cone
contains the origin, it is a cone, and it is stable under the coadjoint action. Invariant functions
are exactly those whose values at $`A`-valued points of $`\mathfrak{g}^*` are unchanged by the
coadjoint action of $`A`-points of the group. Two criteria put a point on the cone. A covector
scaled by $`T^m`, $`m \ne 0`, under a point of the group with values in the Laurent polynomials
$`R[T;T^{-1}]`, such as a cocharacter, lies on the cone. Every invariant is a Lie invariant for the
action of $`\mathfrak{g}` on $`\operatorname{Sym} \mathfrak{g}` by derivations extending
{name}`LieAlgebra.ad`; since a Lie-invariant linear function on $`\mathfrak{g}^*` is a central
element of $`\mathfrak{g}`, a first-order point $`\varepsilon \cdot \psi` over the dual numbers lies
on the cone as soon as the covector $`\psi` vanishes on the centre of $`\mathfrak{g}`.

Over a field $`k`, a comodule isomorphism $`\mathfrak{g} \cong \mathfrak{g}^*` between the adjoint
and the coadjoint representations, such as the one given by an invariant nondegenerate bilinear
form, carries the ideal of the coadjoint cone onto the ideal {name}`TauCeti.nilpotentConeIdeal` of
the adjoint cone. This holds for every such isomorphism, so the two cones correspond as closed
subschemes independently of the choice. For a commutative group the coadjoint action is trivial and
the cone is the origin: its ideal is the augmentation ideal. This covers the trivial group.

## Main declarations

* {forward}`TauCeti.coadjointInvariantPolynomials`: the invariant polynomial functions
  $`R[\mathfrak{g}^*]^G`, the coinvariants of $`\operatorname{Sym} \mathfrak{g}`
  ({forward}`TauCeti.coadjointInvariantPolynomials_def`), with the point criterion
  {forward}`TauCeti.mem_coadjointInvariantPolynomials_iff_lift_liftBaseChange_endOfPoint`.
* {forward}`TauCeti.coadjointNilpotentConeIdeal`: the ideal of the zero fibre of the coadjoint
  quotient, the ideal {name}`Subalgebra.symmetricAlgebraHilbertIdeal` of the invariants
  ({forward}`TauCeti.coadjointNilpotentConeIdeal_def`), with its universal property
  {forward}`TauCeti.coadjointNilpotentConeIdeal_le_iff`.
* {forward}`TauCeti.coadjointNilpotentConeIdeal_le_ker_algebraMapInv`,
  {forward}`TauCeti.coadjointNilpotentConeIdeal_isHomogeneous` and
  {forward}`TauCeti.symmetricAlgebraCoact_mem_map_includeLeft_coadjointNilpotentConeIdeal`: the cone
  contains the origin, is stable under scaling, and is stable under the coadjoint action.
* {forward}`TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint`: a covector scaled by a
  cocharacter lies on the cone.
* {forward}`TauCeti.coadjointInvariantPolynomials_le_lieInvariants`: invariant functions are Lie
  invariants.
* {forward}`TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_smulRight`: the first-order point
  $`\varepsilon \cdot \psi` lies on the cone when $`\psi` vanishes on the centre of $`\mathfrak{g}`.
* {forward}`TauCeti.map_coadjointNilpotentConeIdeal`: a comodule isomorphism
  $`\mathfrak{g} \cong \mathfrak{g}^*` carries the ideal of the coadjoint cone onto the ideal of the
  adjoint cone.
* {forward}`TauCeti.coadjointNilpotentConeIdeal_eq_ker_algebraMapInv_of_isCocomm` and
  {forward}`TauCeti.coadjointNilpotentConeIdeal_le_ker_lift_iff_of_isCocomm`: for a commutative
  group the cone is the origin, even on points with values in a nonreduced algebra; in particular
  for the trivial group ({forward}`TauCeti.coadjointNilpotentConeIdeal_self_eq_ker_algebraMapInv`).

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_, proof of
  Proposition VIII.2.11.
-/

public section

open scoped TensorProduct LaurentPolynomial

namespace TauCeti

universe u v

attribute [local instance] Derivation.adjointComodule ComoduleAlgebra.symmetricAlgebra

section Basic

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- The polynomial functions on the dual $`\mathfrak{g}^*` of the Lie algebra of
$`\operatorname{Spec} H` which are invariant under the coadjoint action: the coinvariants of the
symmetric algebra $`\operatorname{Sym} \mathfrak{g}` of the adjoint comodule, and the coordinate
ring of the coadjoint quotient $`\mathfrak{g}^* // G`. -/
noncomputable def coadjointInvariantPolynomials : Subalgebra R (SymmetricAlgebra R 𝔤) :=
  ComoduleAlgebra.coinvariants R H (SymmetricAlgebra R 𝔤)

/-- The invariant polynomial functions on $`\mathfrak{g}^*` are the coinvariants of
$`\operatorname{Sym} \mathfrak{g}`. -/
theorem coadjointInvariantPolynomials_def :
    coadjointInvariantPolynomials R H = ComoduleAlgebra.coinvariants R H (SymmetricAlgebra R 𝔤) :=
  (rfl)

variable {R H}

/-- A polynomial function on $`\mathfrak{g}^*` is invariant when its coaction, the algebra map
extending the adjoint coaction on $`\mathfrak{g}`, is trivial. -/
@[simp]
theorem mem_coadjointInvariantPolynomials {p : SymmetricAlgebra R 𝔤} :
    p ∈ coadjointInvariantPolynomials R H ↔
      Comodule.symmetricAlgebraCoact R H 𝔤 p = p ⊗ₜ[R] (1 : H) := by
  rw [coadjointInvariantPolynomials, ComoduleAlgebra.mem_coinvariants,
    ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply]

/-- The homogeneous components of an invariant polynomial function on $`\mathfrak{g}^*` are
invariant. -/
theorem decompose_mem_coadjointInvariantPolynomials {p : SymmetricAlgebra R 𝔤}
    (hp : p ∈ coadjointInvariantPolynomials R H) (n : ℕ) :
    (DirectSum.decompose (SymmetricAlgebra.homogeneousSubmodule R 𝔤) p n :
      SymmetricAlgebra R 𝔤) ∈ coadjointInvariantPolynomials R H :=
  ComoduleAlgebra.decompose_mem_coinvariants_symmetricAlgebra hp n

/-- *Invariant functions on $`\mathfrak{g}^*` are invariant under all points.* The value of an
invariant polynomial function at an {lean}`A`-valued point {lean}`ψ` of $`\mathfrak{g}^*` does not
change when {lean}`ψ` is translated by the coadjoint action of an {lean}`A`-point {lean}`g` of
$`\operatorname{Spec} H`. -/
theorem lift_liftBaseChange_endOfPoint_of_mem_coadjointInvariantPolynomials {A : Type*}
    [CommSemiring A] [Algebra R A] {p : SymmetricAlgebra R 𝔤}
    (hp : p ∈ coadjointInvariantPolynomials R H) (g : H →ₐ[R] A) (ψ : 𝔤 →ₗ[R] A) :
    SymmetricAlgebra.lift ((LinearMap.liftBaseChange A ψ).restrictScalars R ∘ₗ
        (Comodule.endOfPoint 𝔤 g).restrictScalars R ∘ₗ TensorProduct.mk R A 𝔤 1) p =
      SymmetricAlgebra.lift ψ p :=
  ComoduleAlgebra.lift_liftBaseChange_endOfPoint_of_mem_coinvariants hp g ψ

/-- *Invariant functions on $`\mathfrak{g}^*` are the functions invariant under all points.* A
polynomial function on $`\mathfrak{g}^*` is invariant exactly when its value at every $`A`-valued
point is unchanged by the coadjoint action of every $`A`-point of $`\operatorname{Spec} H`. -/
theorem mem_coadjointInvariantPolynomials_iff_lift_liftBaseChange_endOfPoint
    {p : SymmetricAlgebra R 𝔤} :
    p ∈ coadjointInvariantPolynomials R H ↔
      ∀ (A : Type (max u v)) [CommSemiring A] [Algebra R A] (g : H →ₐ[R] A) (ψ : 𝔤 →ₗ[R] A),
        SymmetricAlgebra.lift ((LinearMap.liftBaseChange A ψ).restrictScalars R ∘ₗ
          (Comodule.endOfPoint 𝔤 g).restrictScalars R ∘ₗ TensorProduct.mk R A 𝔤 1) p =
          SymmetricAlgebra.lift ψ p :=
  ComoduleAlgebra.mem_coinvariants_symmetricAlgebra_iff_lift_liftBaseChange_endOfPoint

variable (R H) in
/-- *The ideal of the coadjoint nilpotent cone.* The ideal of
$`\operatorname{Sym} \mathfrak{g} = R[\mathfrak{g}^*]` generated by the invariant polynomial
functions on $`\mathfrak{g}^*` vanishing at the origin: the ideal of the scheme-theoretic zero fibre
of the coadjoint quotient map $`\mathfrak{g}^* \to \mathfrak{g}^* // G`. -/
noncomputable def coadjointNilpotentConeIdeal : Ideal (SymmetricAlgebra R 𝔤) :=
  (coadjointInvariantPolynomials R H).symmetricAlgebraHilbertIdeal

variable (R H) in
/-- The ideal of the coadjoint nilpotent cone is the ideal
{name}`Subalgebra.symmetricAlgebraHilbertIdeal` of the invariant polynomial functions on
$`\mathfrak{g}^*`. -/
theorem coadjointNilpotentConeIdeal_def :
    coadjointNilpotentConeIdeal R H =
      (coadjointInvariantPolynomials R H).symmetricAlgebraHilbertIdeal :=
  (rfl)

/-- An invariant polynomial function on $`\mathfrak{g}^*` vanishing at the origin lies in the ideal
of the coadjoint nilpotent cone. -/
theorem mem_coadjointNilpotentConeIdeal_of_mem_coadjointInvariantPolynomials
    {p : SymmetricAlgebra R 𝔤} (hp : p ∈ coadjointInvariantPolynomials R H)
    (hp₀ : SymmetricAlgebra.algebraMapInv p = 0) : p ∈ coadjointNilpotentConeIdeal R H :=
  Subalgebra.mem_symmetricAlgebraHilbertIdeal_of_mem hp hp₀

/-- *The universal property of the ideal of the coadjoint nilpotent cone.* An ideal contains it
exactly when it contains every invariant polynomial function on $`\mathfrak{g}^*` vanishing at the
origin. In particular a point of $`\mathfrak{g}^*` with values in any ring, that is a ring
homomorphism out of $`\operatorname{Sym} \mathfrak{g}`, lies on the cone exactly when it kills these
invariants. -/
theorem coadjointNilpotentConeIdeal_le_iff {I : Ideal (SymmetricAlgebra R 𝔤)} :
    coadjointNilpotentConeIdeal R H ≤ I ↔
      ∀ p ∈ coadjointInvariantPolynomials R H, SymmetricAlgebra.algebraMapInv p = 0 → p ∈ I :=
  Subalgebra.symmetricAlgebraHilbertIdeal_le_iff

/-- The origin lies on the coadjoint nilpotent cone: its ideal is contained in the augmentation
ideal. -/
theorem coadjointNilpotentConeIdeal_le_ker_algebraMapInv :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R 𝔤 →ₐ[R] R) : _ →+* R) :=
  coadjointNilpotentConeIdeal_le_iff.mpr fun _ _ hp₀ ↦ hp₀

/-- *The coadjoint nilpotent cone is a cone.* Its ideal is homogeneous: it is generated by the
homogeneous components of positive degree of the invariant polynomial functions, which are again
invariant. -/
theorem coadjointNilpotentConeIdeal_isHomogeneous :
    (coadjointNilpotentConeIdeal R H).IsHomogeneous
      (SymmetricAlgebra.homogeneousSubmodule R 𝔤) :=
  Subalgebra.isHomogeneous_symmetricAlgebraHilbertIdeal fun n _ hp ↦
    decompose_mem_coadjointInvariantPolynomials hp n

/-- *The coadjoint nilpotent cone is stable under the coadjoint action.* The coaction carries its
ideal into the ideal it generates in $`\operatorname{Sym} \mathfrak{g} \otimes H`, since it is
generated by invariants. -/
theorem symmetricAlgebraCoact_mem_map_includeLeft_coadjointNilpotentConeIdeal
    {p : SymmetricAlgebra R 𝔤} (hp : p ∈ coadjointNilpotentConeIdeal R H) :
    Comodule.symmetricAlgebraCoact R H 𝔤 p ∈
      (coadjointNilpotentConeIdeal R H).map (Algebra.TensorProduct.includeLeft (R := R)
        (S := R) (A := SymmetricAlgebra R 𝔤) (B := H)) := by
  have h := ComoduleAlgebra.coact_mem_map_includeLeft_symmetricAlgebraHilbertIdeal hp
  rwa [ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply] at h

/-- *Points scaled by a cocharacter lie on the coadjoint nilpotent cone.* Let {lean}`ψ` be an
{lean}`R`-valued point of $`\mathfrak{g}^*`. Suppose some point {lean}`g` of
$`\operatorname{Spec} H` with values in the Laurent polynomials {lean}`R[T;T⁻¹]`, such as a
cocharacter $`\mathbb{G}_m \to \operatorname{Spec} H`, scales {lean}`ψ` by $`T^m` for some
$`m \ne 0`. Then {lean}`ψ` lies on the coadjoint nilpotent cone: a homogeneous invariant of degree
$`n` takes at {lean}`ψ` a value $`c` with $`T^{nm} c = c`, which forces $`c = 0` when $`n > 0`. This
specializes
{name}`TauCeti.ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_endOfPoint`.
-/
theorem coadjointNilpotentConeIdeal_le_ker_lift_of_endOfPoint {ψ : Module.Dual R 𝔤}
    (g : H →ₐ[R] R[T;T⁻¹]) {m : ℤ} (hm : m ≠ 0)
    (hg : ∀ x : 𝔤, LinearMap.liftBaseChange R[T;T⁻¹] ((Algebra.linearMap R R[T;T⁻¹]) ∘ₗ ψ)
        (Comodule.endOfPoint 𝔤 g (1 ⊗ₜ[R] x)) =
      LaurentPolynomial.T m * algebraMap R R[T;T⁻¹] (ψ x)) :
    coadjointNilpotentConeIdeal R H ≤ RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* R) := by
  rw [coadjointNilpotentConeIdeal_def, coadjointInvariantPolynomials_def]
  exact ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_endOfPoint g hm hg

end Basic

section Lie

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- *Invariant functions on $`\mathfrak{g}^*` are Lie invariants.* An invariant polynomial function
on $`\mathfrak{g}^*` is killed by the action of $`\mathfrak{g}` on
$`\operatorname{Sym} \mathfrak{g}` by the derivations extending {name}`LieAlgebra.ad`, since this is
the differentiated coadjoint action. No connectedness or characteristic assumption is needed. -/
theorem coadjointInvariantPolynomials_le_lieInvariants :
    coadjointInvariantPolynomials R H ≤ SymmetricAlgebra.lieInvariants R 𝔤 𝔤 := by
  intro p hp
  rw [SymmetricAlgebra.mem_lieInvariants]
  intro x
  have h := Comodule.differential_eq_zero_of_coact_eq_tmul_one
    (ComoduleAlgebra.mem_coinvariants.mp hp) (Derivation.cotangentDualLieEquiv (R := R) (H := H) x)
  have hend : Comodule.differential (R := R) (H := H) (M := 𝔤)
      (Derivation.cotangentDualLieEquiv (R := R) (H := H) x) = LieModule.toEnd R 𝔤 𝔤 x := by
    ext y
    rw [Derivation.differential_adjointComodule, LieEquiv.symm_apply_apply,
      LieModule.toEnd_apply_apply]
  rw [ComoduleAlgebra.differential_symmetricAlgebra, hend] at h
  rwa [SymmetricAlgebra.lieModuleDerivation_apply]

/-- *First-order points of the coadjoint nilpotent cone.* Let {lean}`ψ` be an {lean}`A`-valued point
of $`\mathfrak{g}^*` vanishing on the centre of $`\mathfrak{g}`, and {lean}`e` an element of square
zero in the {lean}`R`-algebra {lean}`A`, such as $`\varepsilon` in the dual numbers. Then the point
$`e \cdot \psi` of $`\mathfrak{g}^*` lies on the coadjoint nilpotent cone. Indeed an invariant
function vanishing at the origin has first-order part an invariant linear function on
$`\mathfrak{g}^*`, that is a central element of $`\mathfrak{g}`, and its higher-order parts are
killed by $`e^2 = 0`. -/
theorem coadjointNilpotentConeIdeal_le_ker_lift_smulRight {A : Type*} [CommSemiring A]
    [Algebra R A] {e : A} (he : e * e = 0) {ψ : 𝔤 →ₗ[R] A}
    (hψ : ∀ z : 𝔤, (∀ x : 𝔤, ⁅x, z⁆ = 0) → ψ z = 0) :
    coadjointNilpotentConeIdeal R H ≤
      RingHom.ker (SymmetricAlgebra.lift (ψ.smulRight e) : _ →+* A) := by
  rw [coadjointNilpotentConeIdeal_def]
  refine (Subalgebra.symmetricAlgebraHilbertIdeal_le_iff_of_isHomogeneous fun n _ hp ↦
    decompose_mem_coadjointInvariantPolynomials hp n).mpr fun n hn p hp hq ↦ ?_
  -- On a homogeneous element of degree `n`, the point `e • ψ` takes `e ^ n` times the value of
  -- `ψ`.
  rw [RingHom.mem_ker, RingHom.coe_coe,
    AlgHom.apply_eq_pow_mul_of_forall_ι_eq (SymmetricAlgebra.lift ψ)
      (SymmetricAlgebra.lift (ψ.smulRight e)) e (fun m ↦ by simp [mul_comm]) hq]
  rcases n with _ | _ | n
  · exact absurd hn (lt_irrefl 0)
  · -- An invariant of degree one is an invariant linear function, a central element of `𝔤`.
    rw [zero_add] at hq ⊢
    set z := SymmetricAlgebra.homogeneousSubmoduleOneEquiv R 𝔤 ⟨p, hq⟩
    have hz : SymmetricAlgebra.ι R 𝔤 z = p :=
      SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply R 𝔤 ⟨p, hq⟩
    have hinv := coadjointInvariantPolynomials_le_lieInvariants hp
    rw [← hz, SymmetricAlgebra.ι_mem_lieInvariants_iff] at hinv
    rw [← hz, SymmetricAlgebra.lift_ι_apply, hψ z hinv, mul_zero]
  · have he₂ : e ^ 2 = 0 := by simpa [pow_two] using he
    rw [pow_eq_zero_of_le (by omega) he₂, zero_mul]

end Lie

section Field

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

attribute [local instance] Comodule.dual

/-- *The adjoint and coadjoint nilpotent cones correspond.* Let
$`f : \mathfrak{g} \to \mathfrak{g}^*` be a comodule morphism from the adjoint to the coadjoint
representation with a comodule section, in particular a comodule isomorphism, such as the one given
by an invariant nondegenerate bilinear form on $`\mathfrak{g}`. Then the induced isomorphism
$`\operatorname{Sym} \mathfrak{g} \to \operatorname{Sym} \mathfrak{g}^*` of polynomial functions on
$`\mathfrak{g}^*` and on $`\mathfrak{g}` carries the ideal of the coadjoint nilpotent cone onto the
ideal of the adjoint nilpotent cone. So {lean}`f` identifies the two cones as closed subschemes,
whichever such {lean}`f` is chosen. -/
theorem map_coadjointNilpotentConeIdeal (f : Comodule.Hom k H 𝔤 (Module.Dual k 𝔤))
    (g : Comodule.Hom k H (Module.Dual k 𝔤) 𝔤) (hfg : Function.LeftInverse f g) :
    (coadjointNilpotentConeIdeal k H).map (SymmetricAlgebra.map k f.toLinearMap) =
      nilpotentConeIdeal k H := by
  rw [nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal]
  exact f.map_symmetricAlgebraHilbertIdeal g hfg

end Field

section Cocomm

variable {k : Type u} [Field k]

/-- *The coadjoint nilpotent cone of a commutative group is the origin.* If the coordinate Hopf
algebra is cocommutative, the coadjoint action is trivial, every polynomial function on
$`\mathfrak{g}^*` is invariant, and the ideal of the cone is the augmentation ideal. -/
theorem coadjointNilpotentConeIdeal_eq_ker_algebraMapInv_of_isCocomm
    (H : CommHopfAlgCat.{u} k) [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Coalgebra.IsCocomm k H] :
    coadjointNilpotentConeIdeal k H = RingHom.ker ((SymmetricAlgebra.algebraMapInv :
      SymmetricAlgebra k (Module.Dual k (Bialgebra.CotangentSpace k H)) →ₐ[k] k) : _ →+* k) :=
  ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_eq_ker_algebraMapInv
    (CommHopfAlgCat.coact_adjointComodule_eq_tmul_one_of_isCocomm H)

/-- *The points of the coadjoint nilpotent cone of a commutative group.* If the coordinate Hopf
algebra is cocommutative, a point of $`\mathfrak{g}^*` with values in any {lean}`k`-algebra
{lean}`A`, that is a linear map $`\psi : \mathfrak{g} \to A`, lies on the coadjoint nilpotent cone
only when it is zero. This holds also over a nonreduced {lean}`A`, where a nonzero {lean}`ψ` can
vanish at every geometric point. -/
theorem coadjointNilpotentConeIdeal_le_ker_lift_iff_of_isCocomm
    (H : CommHopfAlgCat.{u} k) [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [Coalgebra.IsCocomm k H] {A : Type*} [CommSemiring A] [Algebra k A]
    {ψ : Module.Dual k (Bialgebra.CotangentSpace k H) →ₗ[k] A} :
    coadjointNilpotentConeIdeal k H ≤ RingHom.ker (SymmetricAlgebra.lift ψ : _ →+* A) ↔ ψ = 0 := by
  rw [coadjointNilpotentConeIdeal_eq_ker_algebraMapInv_of_isCocomm]
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, ?_⟩
  · have hx := h (SymmetricAlgebra.algebraMapInv_ι x)
    rwa [RingHom.mem_ker, RingHom.coe_coe, SymmetricAlgebra.lift_ι_apply] at hx
  · rintro rfl p hp
    have h0 : SymmetricAlgebra.lift (0 : Module.Dual k (Bialgebra.CotangentSpace k H) →ₗ[k] A) =
        (Algebra.ofId k A).comp SymmetricAlgebra.algebraMapInv :=
      SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x ↦ by
        simp [SymmetricAlgebra.algebraMapInv_ι]
    have hp₀ : SymmetricAlgebra.algebraMapInv p = 0 := RingHom.mem_ker.mp hp
    rw [RingHom.mem_ker, RingHom.coe_coe, h0, AlgHom.comp_apply, hp₀, map_zero]

variable (k) in
/-- *The coadjoint nilpotent cone of the trivial group is a point.* For the trivial group
$`\operatorname{Spec} k`, the ideal of the coadjoint nilpotent cone is the augmentation ideal. -/
theorem coadjointNilpotentConeIdeal_self_eq_ker_algebraMapInv :
    coadjointNilpotentConeIdeal k k = RingHom.ker ((SymmetricAlgebra.algebraMapInv :
      SymmetricAlgebra k (Module.Dual k (Bialgebra.CotangentSpace k k)) →ₐ[k] k) : _ →+* k) :=
  coadjointNilpotentConeIdeal_eq_ker_algebraMapInv_of_isCocomm (CommHopfAlgCat.of k k)

end Cocomm

end TauCeti
