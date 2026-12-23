/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Degree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.Etale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.Exact
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.FinitePresentation
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Fargues's degree of a finite locally free group scheme

Let $`v` be an additive valuation on a commutative ring $`R`, for instance the valuation of the ring
of integers $`O_K` of a henselian rank-one valued field, normalised by $`v(p) = 1`. Fargues defines
the _degree_ of a finite locally free commutative group scheme $`G` over $`\operatorname{Spec} R` as
the degree of its module of invariant differentials $`\omega_G`, that is, the valuation of the
zeroth Fitting ideal $`\operatorname{Fitt}_0 \omega_G`. Here $`\omega_G` is the conormal module
{name (full := TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cotangentSpaceFunctor)}`cotangentSpaceFunctor`,
the augmentation ideal of the coordinate Hopf algebra modulo its square.

The degree is the invariant in which the Harder–Narasimhan filtration of a finite flat group scheme
and the bounds on canonical subgroups are phrased. It is not a length: over $`O_C` a group with
$`\omega_G \cong O_C / p^{1/2}` has degree $`1/2`, although $`\omega_G` has no finite composition
series.

## Main definitions

* {forward}`AddValuation.groupSchemeDegree` applied to $`v` and $`G`: Fargues's degree
  $`v(\operatorname{Fitt}_0 \omega_G)`, written $`\deg G`.

## Main results

* {forward}`AddValuation.groupSchemeDegree_eq_sum_of_linearEquiv`: if
  $`\omega_G \simeq_R \prod_i R / (x(i))` then $`\deg G = \sum_i v(x(i))`.
* {forward}`AddValuation.groupSchemeDegree_eq_zero_iff`: for $`v` vanishing only at units,
  $`\deg G = 0` exactly when $`\omega_G = 0`.
* {forward}`AddValuation.groupSchemeDegree_eq_zero_of_formallyUnramified`: étale groups have degree
  zero.
* {forward}`AddValuation.groupSchemeDegree_eq_zero_iff_etale`: for $`v` nonnegative and vanishing
  only at units, $`\deg G = 0` exactly when $`G` is étale.
* {forward}`AddValuation.groupSchemeDegree_le_of_surjective`: over a Bézout ring, a closed subgroup
  has degree at most that of the group.
* {forward}`AddValuation.groupSchemeDegree_le_add_of_isShortExact`: over a valuation ring,
  $`\deg H \le \deg H' + \deg H''` for a short exact sequence $`1 \to H' \to H \to H'' \to 1`.
  Fargues proves equality, the additivity of the degree, over the ring of integers of a valued
  extension of $`\mathbb{Q}_p`, using the co-Lie complex; it is not proved here, because the right
  exact conormal sequence $`\omega_{H''} \to \omega_H \to \omega_{H'} \to 0` alone gives only this
  inequality.
* {forward}`AddValuation.groupSchemeDegree_eq_of_isShortExact_of_etale`: an étale quotient does not
  change the degree.
* {forward}`AddValuation.groupSchemeDegree_ne_top`: over a valuation ring, for $`v` infinite only at
  zero, the degree of a group whose order is nonzero in $`R` is finite: the order kills $`\omega_G`
  ({name (full := TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isTorsion_cotangentSpaceFunctor_obj)}`FiniteLocallyFreeCommAffineGroupSchemeCat.isTorsion_cotangentSpaceFunctor_obj`).
  In particular, for such $`v`, every degree is finite in characteristic zero
  ({forward}`AddValuation.groupSchemeDegree_ne_top_of_charZero`).
* {forward}`AddValuation.groupSchemeDegree_baseChange`: over a Bézout ring $`R`, the degree is
  invariant under an extension of valued rings.
* {forward}`AddValuation.groupSchemeDegree_eq_of_adjoinRootEquiv`,
  {forward}`AddValuation.groupSchemeDegree_eq_sum_roots`: for $`G = \operatorname{Spec} R[T]/(f)`
  with unit section $`T = t_0`, $`\deg G = v(f'(t_0))`. This is the sum of the valuations of
  $`t_0 - y` over the multiset of roots $`y` of $`f` with exactly one occurrence of $`t_0` removed;
  any further occurrences of $`t_0` stay, and then contribute $`v 0 = \top`.
* {forward}`AddValuation.groupSchemeDegree_constantGroup_finiteLocallyFreeGroupScheme`: a finite
  constant group has degree zero.
* {forward}`AddValuation.groupSchemeDegree_diagonalizableGroup_finiteLocallyFreeGroupScheme_zmod`:
  $`\deg \mu_n = v(n)`, so $`\deg \mu_{p^k} = k` when $`v(p) = 1`.

## References

* L. Fargues, _La filtration de Harder–Narasimhan des schémas en groupes finis et plats_,
  J. reine angew. Math. 645 (2010), 1–39, §2, Définition 3, and §3, Définition 4.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
  TauCeti.finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

open scoped Polynomial

open scoped TensorProduct

namespace AddValuation

universe u

variable {R : Type u} [CommRing R] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation R Γ)

/-- *Fargues's degree* $`\deg G` of a finite locally free commutative affine group scheme {lean}`G`
over $`\operatorname{Spec} R`: the degree $`v(\operatorname{Fitt}_0 \omega_G)`
({name}`AddValuation.fittingDegree`) of its conormal module $`\omega_G`, the cotangent space at the
identity. -/
noncomputable def groupSchemeDegree
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) : Γ :=
  v.fittingDegree ((cotangentSpaceFunctor R).obj (op G))

/-- Isomorphic finite locally free bicommutative Hopf algebras have cotangent spaces of the same
degree. -/
private theorem fittingDegree_cotangentSpace_congr
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : A ≅ B) :
    v.fittingDegree (Bialgebra.CotangentSpace R A) =
      v.fittingDegree (Bialgebra.CotangentSpace R B) :=
  v.fittingDegree_congr (BialgEquiv.cotangentSpaceEquiv (A := A) (A' := B)
    (CommHopfAlgCat.ofIso ((forget₂ _ (CommHopfAlgCat R)).mapIso e)))

/-- The degree of {lean}`G` is the degree of the cotangent space of its coordinate Hopf algebra. -/
theorem groupSchemeDegree_eq_fittingDegree_cotangentSpace
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    v.groupSchemeDegree G =
      v.fittingDegree (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R G)) :=
  (rfl)

/-- Isomorphic group schemes have the same degree. -/
theorem groupSchemeDegree_congr
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (e : G ≅ H) :
    v.groupSchemeDegree G = v.groupSchemeDegree H :=
  (v.fittingDegree_congr ((cotangentSpaceFunctor R).mapIso e.op).toLinearEquiv).symm

/-- The degree of the Hopf spectrum of a finite locally free bicommutative Hopf algebra {lean}`A` is
the degree of the cotangent space of {lean}`A`. -/
theorem groupSchemeDegree_functor_obj (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    v.groupSchemeDegree
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor.obj (op A)) =
      v.fittingDegree (Bialgebra.CotangentSpace R A) := by
  -- The coordinate Hopf algebra of the spectrum of `A` is `A`, up to the unit isomorphism.
  rw [groupSchemeDegree_eq_fittingDegree_cotangentSpace]
  exact (v.fittingDegree_cotangentSpace_congr
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.unitIso.app A)).symm

/-- If $`\operatorname{Fitt}_0 \omega_G` is generated by {lean}`x`, the degree of {lean}`G` is
{lean}`v x`, for {lean}`v` nonnegative on {lean}`R`. -/
theorem groupSchemeDegree_eq_of_fittingIdeal_eq_span (hv : ∀ x, 0 ≤ v x)
    {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {x : R}
    (h : fittingIdeal R ((cotangentSpaceFunctor R).obj (op G)) 0 = Ideal.span {x}) :
    v.groupSchemeDegree G = v x :=
  v.fittingDegree_eq_of_fittingIdeal_eq_span hv h

/-- If $`\omega_G \simeq_R \prod_i R / (x(i))`, the degree of {lean}`G` is {lean}`∑ i, v (x i)`, for
{lean}`v` nonnegative on {lean}`R`. -/
theorem groupSchemeDegree_eq_sum_of_linearEquiv (hv : ∀ x, 0 ≤ v x)
    {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {ι : Type*} [Fintype ι]
    {x : ι → R}
    (e : (cotangentSpaceFunctor R).obj (op G) ≃ₗ[R] ((i : ι) → R ⧸ Ideal.span {x i})) :
    v.groupSchemeDegree G = ∑ i, v (x i) :=
  (v.fittingDegree_congr e).trans (v.fittingDegree_pi_quotient_span_singleton hv x)

/-- For {lean}`v` nonnegative on {lean}`R`, Fargues's degree is nonnegative. -/
theorem groupSchemeDegree_nonneg (hv : ∀ x, 0 ≤ v x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    0 ≤ v.groupSchemeDegree G :=
  v.fittingDegree_nonneg hv

/-- A group scheme whose coordinate Hopf algebra is formally unramified, such as an étale group,
has degree zero. -/
theorem groupSchemeDegree_eq_zero_of_formallyUnramified (hv : ∀ x, 0 ≤ v x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    [Algebra.FormallyUnramified R (coordinateHopfAlgebra R G)] : v.groupSchemeDegree G = 0 := by
  rw [groupSchemeDegree_eq_fittingDegree_cotangentSpace]
  exact v.fittingDegree_eq_zero_of_subsingleton hv

/-- For {lean}`v` nonnegative and vanishing only at units, a group scheme has degree zero exactly
when its conormal module vanishes. -/
theorem groupSchemeDegree_eq_zero_iff (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    v.groupSchemeDegree G = 0 ↔ Subsingleton ((cotangentSpaceFunctor R).obj (op G)) :=
  v.fittingDegree_eq_zero_iff hv hunit

/-- *The étale extreme of the degree.* For {lean}`v` nonnegative on {lean}`R` and vanishing only at
units, such as the valuation of the ring of integers of a rank-one valued field, a finite locally
free commutative group scheme has degree zero exactly when it is étale over
$`\operatorname{Spec} R`. -/
theorem groupSchemeDegree_eq_zero_iff_etale (hv : ∀ x, 0 ≤ v x)
    (hunit : ∀ x, v x = 0 → IsUnit x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    v.groupSchemeDegree G = 0 ↔ AlgebraicGeometry.Etale G.obj.obj.X.hom := by
  rw [v.groupSchemeDegree_eq_zero_iff hv hunit, etale_iff_isZero_cotangentSpaceFunctor_obj,
    ModuleCat.isZero_iff_subsingleton]

/-- *An étale quotient does not change the degree.* For a short exact sequence
$`1 \to H' \to H \to H'' \to 1` of finite locally free commutative group schemes over
$`\operatorname{Spec} R` with {lean}`H''` étale, $`\deg H = \deg H'`: the restriction
$`\omega_H \to \omega_{H'}` of conormal modules is then an isomorphism. This holds over every ring
and for every additive valuation. -/
theorem groupSchemeDegree_eq_of_isShortExact_of_etale
    {H' H H'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {i : H' ⟶ H}
    {π : H ⟶ H''}
    (h : CommHopfAlgCat.IsShortExact
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map π.op).hom
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom)
    (hH'' : AlgebraicGeometry.Etale H''.obj.obj.X.hom) :
    v.groupSchemeDegree H = v.groupSchemeDegree H' := by
  have : Subsingleton ((cotangentSpaceFunctor R).obj (op H'')) :=
    (ModuleCat.isZero_iff_subsingleton).1 ((etale_iff_isZero_cotangentSpaceFunctor_obj H'').1 hH'')
  -- With `ω_{H''} = 0`, exactness of `ω_{H''} → ω_H → ω_{H'}` makes the second map injective.
  have hinj : Function.Injective ((cotangentSpaceFunctor R).map i.op).hom :=
    (LinearMap.injective_iff_eq_zero_of_exact (exact_cotangentSpaceFunctor_map h)).2
      (Subsingleton.elim _ _)
  exact v.fittingDegree_congr (LinearEquiv.ofBijective _
    ⟨hinj, cotangentSpaceFunctor_map_surjective h.surjective⟩)

section IsBezout

variable [IsBezout R]

/-- *A closed subgroup has smaller degree.* Over a Bézout ring, such as a valuation ring, for
{lean}`v` nonnegative on {lean}`R`, a closed immersion $`i : H' \longrightarrow H` of finite locally
free commutative group schemes, one whose coordinate map is surjective, gives $`\deg H' \le \deg H`.
-/
theorem groupSchemeDegree_le_of_surjective (hv : ∀ x, 0 ≤ v x)
    {H' H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {i : H' ⟶ H}
    (hi : Function.Surjective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom.hom) :
    v.groupSchemeDegree H' ≤ v.groupSchemeDegree H :=
  v.fittingDegree_le_of_surjective hv (cotangentSpaceFunctor_map_surjective hi)

/-- *The degree is invariant under extension of valued rings.* For a Bézout ring {lean}`R` and an
{lean}`R`-algebra {lean}`S` with an additive valuation {lean}`w` nonnegative on {lean}`S` and
extending {lean}`v`, the base change of {lean}`G` to $`\operatorname{Spec} S` has the same degree as
{lean}`G`. -/
theorem groupSchemeDegree_baseChange (S : Type u) [CommRing S] [Algebra R S]
    (w : AddValuation S Γ) (hw : ∀ x, 0 ≤ w x) (hvw : ∀ a, w (algebraMap R S a) = v a)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    w.groupSchemeDegree ((baseChangeFunctor R S).obj G) = v.groupSchemeDegree G := by
  let A := coordinateHopfAlgebra R G
  have : Module.FinitePresentation R (Bialgebra.CotangentSpace R A) :=
    inferInstanceAs (Module.FinitePresentation R ((cotangentSpaceFunctor R).obj (op G)))
  -- `baseChange` is reducible, so its finiteness instance has to be supplied by name.
  have : Module.Finite S (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.finite _
  rw [groupSchemeDegree_eq_fittingDegree_cotangentSpace,
    groupSchemeDegree_eq_fittingDegree_cotangentSpace,
    w.fittingDegree_cotangentSpace_congr (coordinateHopfAlgebraBaseChangeIso S G),
    ← v.fittingDegree_baseChange w hw hvw]
  exact w.fittingDegree_congr (Bialgebra.cotangentSpaceBaseChangeEquiv R S A).symm

end IsBezout

section ValuationRing

variable [IsDomain R] [ValuationRing R]

/-- Over a valuation ring, for {lean}`v` infinite only at zero, a group scheme whose order is
nonzero in {lean}`R` has finite degree. -/
theorem groupSchemeDegree_ne_top (hsupp : ∀ x, v x = ⊤ → x = 0)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (hG : (Module.finrank R (coordinateHopfAlgebra R G) : R) ≠ 0) : v.groupSchemeDegree G ≠ ⊤ :=
  (v.fittingDegree_ne_top_iff hsupp).2
    (isTorsion_cotangentSpaceFunctor_obj G (mem_nonZeroDivisors_of_ne_zero hG))

/-- Over a valuation ring of characteristic zero, for {lean}`v` infinite only at zero, every finite
locally free commutative group scheme has finite degree. -/
theorem groupSchemeDegree_ne_top_of_charZero [CharZero R] (hsupp : ∀ x, v x = ⊤ → x = 0)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    v.groupSchemeDegree G ≠ ⊤ := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (coordinateHopfAlgebra R G) := _root_.Bialgebra.nontrivial R
  exact v.groupSchemeDegree_ne_top hsupp G (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

/-- *Fargues's degree is subadditive in short exact sequences.* Over a valuation ring, for {lean}`v`
nonnegative on {lean}`R`, a short exact sequence $`1 \to H' \to H \to H'' \to 1` of finite locally
free commutative group schemes over $`\operatorname{Spec} R` gives $`\deg H \le \deg H' + \deg H''`.
Over the ring of integers of a valued extension of $`\mathbb{Q}_p`, Fargues shows that equality
holds; only the inequality is proved here. -/
theorem groupSchemeDegree_le_add_of_isShortExact (hv : ∀ x, 0 ≤ v x)
    {H' H H'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {i : H' ⟶ H}
    {π : H ⟶ H''}
    (h : CommHopfAlgCat.IsShortExact
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map π.op).hom
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map i.op).hom) :
    v.groupSchemeDegree H ≤ v.groupSchemeDegree H' + v.groupSchemeDegree H'' :=
  (v.fittingDegree_le_add_of_exact hv (cotangentSpaceFunctor_map_surjective h.surjective)
    (exact_cotangentSpaceFunctor_map h)).trans_eq (add_comm _ _)

end ValuationRing

section AdjoinRoot

variable (hv : ∀ x, 0 ≤ v x) {f : R[X]}
  {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
  (e : AdjoinRoot f ≃ₐ[R] coordinateHopfAlgebra R G)

include hv

/-- *The degree of a monogenic group scheme.* If the coordinate Hopf algebra of {lean}`G` is
$`R[T]/(f)`, and the unit section sends $`T` to $`t_0`, then $`\deg G = v(f'(t_0))`. -/
theorem groupSchemeDegree_eq_of_adjoinRootEquiv :
    v.groupSchemeDegree G = v (f.derivative.eval
      (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R G) (e (AdjoinRoot.root f)))) :=
  v.fittingDegree_ker_cotangent_of_adjoinRootEquiv hv _ e

/-- If the coordinate Hopf algebra of {lean}`G` is $`R[T]/(f)` for a monic {lean}`f`, the unit
section sends $`T` to $`t_0`, and {lean}`f` splits over a domain {lean}`S` with a valuation
{lean}`w` extending {lean}`v`, then $`\deg G` is the sum of the valuations of $`t_0 - y` as $`y`
runs over the multiset of roots of {lean}`f` with exactly one occurrence of $`t_0` removed. All
other multiplicities are kept: a repeated root $`t_0`, as for $`\alpha_p`, still contributes
{lean}`w 0 = ⊤`. -/
theorem groupSchemeDegree_eq_sum_roots {S : Type*} [CommRing S] [IsDomain S] [DecidableEq S]
    (i : R →+* S) (w : AddValuation S Γ) (hw : ∀ x, w (i x) = v x) (hf : f.Monic)
    (hs : (f.map i).Splits) :
    let t₀ := i (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R G) (e (AdjoinRoot.root f)))
    v.groupSchemeDegree G = (((f.map i).roots.erase t₀).map (fun y ↦ w (t₀ - y))).sum :=
  v.fittingDegree_ker_cotangent_eq_sum_roots hv _ e i w hw hf hs

end AdjoinRoot

/-- *A finite constant group scheme has degree zero.* Its coordinate algebra, the algebra of
functions on the group, is étale, so its conormal module vanishes. -/
@[simp]
theorem groupSchemeDegree_constantGroup_finiteLocallyFreeGroupScheme (hv : ∀ x, 0 ≤ v x)
    (G : Type u) [CommGroup G] [Finite G] :
    v.groupSchemeDegree (ConstantGroup.finiteLocallyFreeGroupScheme R G) = 0 := by
  rw [← v.groupSchemeDegree_congr (ConstantGroup.finiteLocallyFreeGroupSchemeIso R G),
    groupSchemeDegree_functor_obj]
  exact v.fittingDegree_eq_zero_of_subsingleton hv

/-- *The degree of $`\mu_n` is $`v(n)`.* Its conormal module is $`R / (n)`. In particular, for
{lean}`v` normalised by $`v(p) = 1`, $`\deg \mu_{p^k} = k`. -/
@[simp]
theorem groupSchemeDegree_diagonalizableGroup_finiteLocallyFreeGroupScheme_zmod {R : Type}
    [CommRing R] (v : AddValuation R Γ) (hv : ∀ x, 0 ≤ v x) (n : ℕ) [NeZero n] :
    v.groupSchemeDegree (DiagonalizableGroup.finiteLocallyFreeGroupScheme R
      (FGCommGrpCat.of (Multiplicative (ZMod n)))) = v (n : R) := by
  rw [← v.groupSchemeDegree_congr (DiagonalizableGroup.finiteLocallyFreeGroupSchemeIso R _),
    groupSchemeDegree_functor_obj]
  exact RootsOfUnityGroup.fittingDegree_cotangentSpace n v hv

end AddValuation
