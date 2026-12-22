/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Differential
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Scheme
public import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Integration
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating an $`sl_2` triple to an algebraic $`\operatorname{SL}_2` homomorphism

For a finite-type affine group $`G = \operatorname{Spec} H` over a characteristic-zero field $`k`
and an $`sl_2` triple $`t` : {name}`IsSl2Triple` $`h`, $`e`, $`f` in $`\operatorname{Lie}(G)`, this
file constructs the unique algebraic group homomorphism $`\operatorname{SL}_2 \longrightarrow G`
({forward}`IsSl2Triple.sl2CoordinateMap`, {forward}`IsSl2Triple.sl2GroupSchemeHom`) whose
differential agrees with the Lie algebra homomorphism from $`sl_2` to $`\operatorname{Lie}(G)`
determined by $`t` over $`k` across
{name (full := TauCeti.SpecialLinear.tangentLieEquivSl)}`SpecialLinear.tangentLieEquivSl`, without
assuming algebraic closure of $`k` or smoothness/connectedness of $`G`. Downstream,
{forward (full := IsSl2Triple.sl2CoordinateMap)}`sl2CoordinateMap` feeds the neutral cocharacter and
dynamic gradings
({module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter`) and the
central kernel dichotomy and $`\operatorname{PGL}_2` factorization
({module -checked}`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Kernel`). When
$`\operatorname{Lie}(G)` is {name (full := LieAlgebra.IsKilling)}`IsKilling`, this gives the
algebraic-group Jacobson–Morozov theorem
({forward}`TauCeti.exists_sl2CoordinateMap_of_isNilpotent_ad`,
{forward}`TauCeti.exists_injective_derivationCompLieHom_coordinateHopfAlgebra_two_iff`).

## References

* A. Borel, _Linear Algebraic Groups_, 2nd ed., §7; J. S. Milne, _Algebraic Groups_, Ch. 4, 10.
* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, §3.3, §3.7.
* J. E. Humphreys, _Conjugacy Classes in Semisimple Algebraic Groups_, AMS, 1995, §8.4.
-/

public section

open CategoryTheory AlgebraicGeometry LieAlgebra TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- *Every $`sl_2` triple in $`\operatorname{Lie}(G)` for a finite-type affine group
$`G = \operatorname{Spec} H` over a characteristic-zero field integrates to a unique algebraic
$`\operatorname{SL}_2` homomorphism*, whose differential is
{lean}`(t.isSl2TripleOrZero.toLieHom k).comp (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom`.
-/
theorem existsUnique_sl2CoordinateMap (t : IsSl2Triple h e f) :
    ∃! φ : CommHopfAlgCat.of k H ⟶ SpecialLinear.coordinateHopfAlgebra k 2,
      derivationCompLieHom (B := k) φ.hom =
        (t.isSl2TripleOrZero.toLieHom k).comp
          (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom := by
  obtain ⟨M, n, b, hq⟩ := Comodule.exists_coordinateBialgHom_surjective (k := k) (H := H)
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have _ : Module.Finite k M := Module.Finite.of_basis b
  let ρLie := (Comodule.differential (R := k) (H := H) (M := M)).comp
    (t.isSl2TripleOrZero.toLieHom k)
  let _ := LieRingModule.compLieHom M ρLie; let _ := LieModule.compLieHom M ρLie
  let _ := SpecialLinear.comoduleOfLieModule k M
  let A := SpecialLinear.coordinateHopfAlgebra k 2
  have hdiff : (derivationCompLieHom (B := k) (Comodule.coordinateBialgHom (H := H) b)).comp
      ((t.isSl2TripleOrZero.toLieHom k).comp
        (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom) =
      derivationCompLieHom (B := k) (Comodule.coordinateBialgHom (H := A) b) := by
    ext d : 1; rw [LieHom.comp_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      derivationCompLieHom_apply, derivationCompLieHom_apply]
    apply (GeneralLinear.tangentLinearEquivMatrix (R := k) (B := k) n).injective
    rw [GeneralLinear.tangentLinearEquivMatrix_apply, GeneralLinear.tangentLinearEquivMatrix_apply,
      Derivation.tangentMatrix_comp_coordinateBialgHom (H := H) _ b,
      Derivation.tangentMatrix_comp_coordinateBialgHom (H := A) d b]
    congr 1; refine LinearMap.ext fun m ↦ ?_; rw [SpecialLinear.differential_comoduleOfLieModule]
    exact (LieRingModule.compLieHom_apply M ρLie _ m).symm
  have hconn := SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ :=
    CommHopfAlgCat.existsUnique_hom_of_surjective_of_derivationCompLieHom_eq hconn _ hq _ _ hdiff
  exact ⟨φ, hφ, fun ψ hψ ↦
    ψ.eq_of_derivationCompLieHom_eq_of_geometricallyConnected hconn φ (hψ.trans hφ.symm)⟩

/-- *The coordinate Hopf-algebra morphism $`H \longrightarrow O(\operatorname{SL}_2)` attached to an
$`sl_2` triple.* For a finite-type commutative Hopf algebra {lean}`H` over a characteristic-zero
field {lean}`k`, this is the unique morphism whose differential is
{lean}`(t.isSl2TripleOrZero.toLieHom k).comp (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom`.
-/
noncomputable def sl2CoordinateMap (t : IsSl2Triple h e f) :
    CommHopfAlgCat.of k H ⟶ SpecialLinear.coordinateHopfAlgebra k 2 :=
  t.existsUnique_sl2CoordinateMap.choose

/-- The differential of {lean}`t.sl2CoordinateMap` is
{lean}`(t.isSl2TripleOrZero.toLieHom k).comp (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom`.
-/
@[simp] theorem derivationCompLieHom_sl2CoordinateMap (t : IsSl2Triple h e f) :
    derivationCompLieHom (B := k) t.sl2CoordinateMap.hom =
      (t.isSl2TripleOrZero.toLieHom k).comp
        (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom :=
  t.existsUnique_sl2CoordinateMap.choose_spec.1

/-- *The differential of {lean}`t.sl2CoordinateMap` is injective.* -/
theorem derivationCompLieHom_sl2CoordinateMap_injective (t : IsSl2Triple h e f) :
    Function.Injective (derivationCompLieHom (B := k) t.sl2CoordinateMap.hom) := by
  rw [t.derivationCompLieHom_sl2CoordinateMap, LieHom.coe_comp, LieEquiv.coe_toLieHom]
  exact (t.toLieHom_injective k).comp
    (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).injective

/-- Pointwise form of the differential of {lean}`t.sl2CoordinateMap`. -/
@[simp] theorem derivationComp_sl2CoordinateMap (t : IsSl2Triple h e f)
    (d : Derivation k (SpecialLinear.coordinateHopfAlgebra k 2)
      (Bialgebra.CounitAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2) k)) :
    derivationComp (B := k) t.sl2CoordinateMap.hom d =
      t.isSl2TripleOrZero.toLieHom k (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2 d) := by
  simpa only [derivationCompLieHom_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom] using
    LieHom.congr_fun t.derivationCompLieHom_sl2CoordinateMap d

/-- Differential of {lean}`t.sl2CoordinateMap` on
{lean}`(SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A`. -/
@[simp] theorem derivationComp_sl2CoordinateMap_symm (t : IsSl2Triple h e f)
    (A : SpecialLinear.sl (Fin 2) k) : derivationComp (B := k) t.sl2CoordinateMap.hom
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A) =
      t.isSl2TripleOrZero.toLieHom k A := by
  rw [t.derivationComp_sl2CoordinateMap, LieEquiv.apply_symm_apply]

/-- The image of the differential of {lean}`t.sl2CoordinateMap` is {lean}`t.toLieSubalgebra k`. -/
theorem range_derivationCompLieHom_sl2CoordinateMap (t : IsSl2Triple h e f) :
    (derivationCompLieHom (B := k) t.sl2CoordinateMap.hom).range = t.toLieSubalgebra k := by
  ext x; rw [← t.range_toLieHom k, LieHom.mem_range, LieHom.mem_range]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2 d, ?_⟩,
    fun ⟨A, hA⟩ ↦ ⟨(SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm A, ?_⟩⟩
  · rwa [derivationCompLieHom_apply, t.derivationComp_sl2CoordinateMap] at hd
  · rwa [derivationCompLieHom_apply, t.derivationComp_sl2CoordinateMap_symm]

/-- Uniqueness characterization of {lean}`t.sl2CoordinateMap` by its differential. -/
theorem eq_sl2CoordinateMap_iff (t : IsSl2Triple h e f)
    {φ : CommHopfAlgCat.of k H ⟶ SpecialLinear.coordinateHopfAlgebra k 2} :
    φ = t.sl2CoordinateMap ↔ derivationCompLieHom (B := k) φ.hom =
      (t.isSl2TripleOrZero.toLieHom k).comp
        (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom :=
  ⟨fun hφ ↦ hφ ▸ t.derivationCompLieHom_sl2CoordinateMap,
    t.existsUnique_sl2CoordinateMap.choose_spec.2 φ⟩

/-- *Naturality.* Pushing an $`sl_2` triple forward along $`G \longrightarrow G'` composes
{name}`sl2CoordinateMap`. -/
theorem sl2CoordinateMap_map {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] (t : IsSl2Triple h e f)
    (ψ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hψ : derivationCompLieHom (B := k) ψ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) ψ.hom) hψ).sl2CoordinateMap = ψ ≫ t.sl2CoordinateMap := by
  symm; rw [eq_sl2CoordinateMap_iff, CommHopfAlgCat.hom_comp, derivationCompLieHom_comp,
    t.derivationCompLieHom_sl2CoordinateMap, t.isSl2TripleOrZero.toLieHom_map k]
  ext d; simp only [LieHom.comp_apply]

/-- On $`\operatorname{SL}_2` itself, the standard $`sl_2` triple integrates to the identity of
$`O(\operatorname{SL}_2)`. -/
@[simp] theorem sl2CoordinateMap_tangentLieEquivSl_symm_single (t : IsSl2Triple
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
        (SpecialLinear.singleSubSingle 0 1 1))
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
        (SpecialLinear.single 0 1 zero_ne_one 1))
      ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
        (SpecialLinear.single 1 0 one_ne_zero 1))) :
    t.sl2CoordinateMap = 𝟙 (SpecialLinear.coordinateHopfAlgebra k 2) := by
  have ht : t = (isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).map
      (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom t.h_ne_zero :=
    Subsingleton.elim _ _
  symm; rw [eq_sl2CoordinateMap_iff, TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id,
    derivationCompLieHom_id, ht,
    (isSl2Triple_single (R := k) zero_ne_one).isSl2TripleOrZero.toLieHom_map k,
    IsSl2TripleOrZero.toLieHom_isSl2TripleOrZero_single, LieHom.comp_id]
  exact LieHom.ext fun d ↦
    ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm_apply_apply d).symm

/-- Along $`x_{01} : \mathbb{G}_a \longrightarrow \operatorname{SL}_2`, the differential of
{lean}`t.sl2CoordinateMap` sends $`1` to {lean}`e`. -/
theorem derivationComp_sl2CoordinateMap_rootSubgroup_zero_one (t : IsSl2Triple h e f) :
    derivationComp (B := k) (t.sl2CoordinateMap ≫
        SpecialLinear.rootSubgroupCoordinateMap (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).hom
      ((AdditiveGroup.gaTangentLinearEquiv (R := k) (B := k)).symm 1) = e := by
  rw [CommHopfAlgCat.hom_comp, derivationComp_comp, LinearMap.comp_apply,
    t.derivationComp_sl2CoordinateMap, SpecialLinear.tangentLieEquivSl_apply,
    SpecialLinear.tangentMatrix_derivationComp_rootSubgroup, LinearEquiv.apply_symm_apply,
    t.isSl2TripleOrZero.toLieHom_single_zero_one k]

/-- Along $`x_{10} : \mathbb{G}_a \longrightarrow \operatorname{SL}_2`, the differential of
{lean}`t.sl2CoordinateMap` sends $`1` to {lean}`f`. -/
theorem derivationComp_sl2CoordinateMap_rootSubgroup_one_zero (t : IsSl2Triple h e f) :
    derivationComp (B := k) (t.sl2CoordinateMap ≫
        SpecialLinear.rootSubgroupCoordinateMap (R := k) (one_ne_zero : (1 : Fin 2) ≠ 0)).hom
      ((AdditiveGroup.gaTangentLinearEquiv (R := k) (B := k)).symm 1) = f := by
  rw [CommHopfAlgCat.hom_comp, derivationComp_comp, LinearMap.comp_apply,
    t.derivationComp_sl2CoordinateMap, SpecialLinear.tangentLieEquivSl_apply,
    SpecialLinear.tangentMatrix_derivationComp_rootSubgroup, LinearEquiv.apply_symm_apply,
    t.isSl2TripleOrZero.toLieHom_single_one_zero k]

/-- *The algebraic group-scheme homomorphism $`\operatorname{SL}_2 \longrightarrow G` attached to an
$`sl_2` triple.* For a finite-type affine group $`G = \operatorname{Spec} H` over a
characteristic-zero field {lean}`k`, this is the unique group-scheme morphism (obtained from
{lean}`t.sl2CoordinateMap` via {name}`hopfSpec`) whose differential is
{lean}`(t.isSl2TripleOrZero.toLieHom k).comp (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).toLieHom`.
-/
noncomputable def sl2GroupSchemeHom (t : IsSl2Triple h e f) : SpecialLinear.groupScheme k 2 ⟶
      (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).obj (Opposite.op (CommHopfAlgCat.of k H)) :=
  eqToHom (SpecialLinear.groupScheme_def k 2) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map t.sl2CoordinateMap.op

/-- Explicit formula for {lean}`t.sl2GroupSchemeHom` via {name}`hopfSpec`. -/
theorem sl2GroupSchemeHom_def (t : IsSl2Triple h e f) : t.sl2GroupSchemeHom =
    eqToHom (SpecialLinear.groupScheme_def k 2) ≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of k)).map t.sl2CoordinateMap.op := by rfl

end IsSl2Triple

namespace TauCeti

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsKilling k (Derivation k H (Bialgebra.CounitAlgebra k H k))]

/-- *The Jacobson–Morozov theorem for algebraic groups.* When $`\operatorname{Lie}(G)` is
{name}`IsKilling`, every nonzero {name}`ad`-nilpotent tangent vector {lean}`e` extends to an $`sl_2`
triple integrated by $`\operatorname{SL}_2 \longrightarrow G`. -/
theorem exists_sl2CoordinateMap_of_isNilpotent_ad
    {e : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (he : IsNilpotent (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) e)) (he0 : e ≠ 0) :
    ∃ (h f : Derivation k H (Bialgebra.CounitAlgebra k H k)) (t : IsSl2Triple h e f)
      (φ : CommHopfAlgCat.of k H ⟶ SpecialLinear.coordinateHopfAlgebra k 2),
      φ = t.sl2CoordinateMap ∧ Function.Injective (derivationCompLieHom (B := k) φ.hom) ∧
        derivationComp (B := k) φ.hom ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
          (SpecialLinear.single 0 1 zero_ne_one 1)) = e := by
  obtain ⟨h, f, t⟩ := exists_isSl2Triple_of_isNilpotent_ad he he0
  exact ⟨h, f, t, t.sl2CoordinateMap, rfl, t.derivationCompLieHom_sl2CoordinateMap_injective, by
    rw [t.derivationComp_sl2CoordinateMap_symm, t.isSl2TripleOrZero.toLieHom_single_zero_one k]⟩

/-- When $`\operatorname{Lie}(G)` is {name}`IsKilling`, {lean}`e` is nonzero and
{name}`ad`-nilpotent iff some $`\operatorname{SL}_2 \longrightarrow G` with injective differential
sends $`E_{01}` to {lean}`e`. -/
theorem exists_injective_derivationCompLieHom_coordinateHopfAlgebra_two_iff
    {e : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∃ φ : CommHopfAlgCat.of k H ⟶ SpecialLinear.coordinateHopfAlgebra k 2,
      Function.Injective (derivationCompLieHom (B := k) φ.hom) ∧
        derivationComp (B := k) φ.hom ((SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm
          (SpecialLinear.single 0 1 zero_ne_one 1)) = e) ↔
      IsNilpotent (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) e) ∧ e ≠ 0 := by
  have _ := finite_of_isKilling (R := k) (L := Derivation k H (Bialgebra.CounitAlgebra k H k))
  rw [← exists_injective_lieHom_slFinTwo_iff]
  refine ⟨fun ⟨φ, hφ, he⟩ ↦ ⟨(derivationCompLieHom (B := k) φ.hom).comp
    (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.toLieHom,
    hφ.comp (SpecialLinear.tangentLieEquivSl (R := k) (B := k) 2).symm.injective, by
      simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, derivationCompLieHom_apply] using he⟩,
    fun ⟨ψ, hψ, he⟩ ↦ ?_⟩
  subst he; have hH := ψ.injective_iff_map_singleSubSingle_ne_zero.mp hψ
  let t := (isSl2Triple_single (R := k) (zero_ne_one : (0 : Fin 2) ≠ 1)).map ψ hH
  exact ⟨t.sl2CoordinateMap, t.derivationCompLieHom_sl2CoordinateMap_injective, by
    rw [t.derivationComp_sl2CoordinateMap_symm, t.isSl2TripleOrZero.toLieHom_single_zero_one k]⟩

end TauCeti
