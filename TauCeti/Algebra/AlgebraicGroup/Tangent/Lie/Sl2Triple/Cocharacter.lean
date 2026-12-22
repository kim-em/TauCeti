/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
public import TauCeti.Algebra.Lie.AdjointAction.GradingAut
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Lie.Sl2.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# The cocharacter of an $`sl_2` triple and its weight decomposition

An $`sl_2` triple $`t` (a proof of {name}`IsSl2Triple` for $`h`, $`e`, $`f`) in
$`\operatorname{Lie}(G)` grades $`\operatorname{Lie}(G)` into the $`(n : k)`-eigenspaces
$`\mathfrak{g}(n)` of $`\operatorname{ad}(h)`. Composing the Hopf algebra map
{name}`IsSl2Triple.sl2CoordinateMap` from $`H` to $`\mathcal{O}(\mathrm{SL}_2)` with
$`\operatorname{simpleCorootCocharacter}(1, k, 0)` upgrades this grading to
$`G = \operatorname{Spec} H` via the bialgebra map {forward}`IsSl2Triple.cocharacter` from $`H` to
$`k[T, T^{-1}]`, whose unit tangent differential is $`h`. Via
{name}`AddMonoidAlgebra.toMultiplicativeBialgEquiv`, the $`m`-weight space on any
$`H`-comodule equals the $`(m : k)`-eigenspace of $`h`
({forward (full := IsSl2Triple.weightSpace_cocharacter_eq_eigenspace)}`weightSpace_cocharacter_eq_eigenspace`),
so {forward}`IsSl2Triple.cocharacter` of $`t` acts on eigenspaces via $`s^m`
({forward (full := IsSl2Triple.basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace)}`basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace`)
and its adjoint action on $`\operatorname{Lie}(G)` is {name}`TauCeti.gradingAut`
({forward (full := IsSl2Triple.adDerivationLieEquiv_pointsHom_cocharacter)}`adDerivationLieEquiv_pointsHom_cocharacter`).
Moreover, $`P_G(\operatorname{cocharacter}(t))`, $`U_G(\operatorname{cocharacter}(t))`, and
$`Z_G(\operatorname{cocharacter}(t))` have Lie algebras spanned by $`\mathfrak{g}(n)` for
$`0 \le n`, $`0 < n`, and $`n = 0`; $`Z_G(\operatorname{cocharacter}(t))` lies in $`C_G(h)` with the
same Lie algebra; {forward}`IsSl2Triple.cocharacter` of {name}`IsSl2Triple.symm` of $`t` equals
{name}`BialgHom.oppositeCocharacter` of {forward}`IsSl2Triple.cocharacter` of $`t`; and adjoint
conjugation by a rational point $`g` corresponds to $`\operatorname{conjCocharacter}(g)`.

## References

* A. Borel, _Linear Algebraic Groups_, 2nd ed., §7; B. Conrad, O. Gabber, G. Prasad,
  _Pseudo-reductive Groups_, 2nd ed., §2.1.
* D. H. Collingwood and W. M. McGovern, _Nilpotent Orbits in Semisimple Lie Algebras_, §3.3, §3.8.
* J. E. Humphreys, _Conjugacy Classes in Semisimple Algebraic Groups_, AMS, 1995, §8.4.
-/

public section

open CategoryTheory LieAlgebra TauCeti TauCeti.Cocharacter WithConv
open scoped LaurentPolynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace IsSl2Triple

universe u w

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- *The cocharacter $`\mathbb{G}_m \longrightarrow G` attached to an $`sl_2` triple.* For
finite-type {lean}`H` over a characteristic-zero field {lean}`k`, {lean}`t.cocharacter` restricts
{lean}`t.sl2CoordinateMap` along {lean}`SpecialLinear.simpleCorootCocharacter 1 k 0`
($`u \mapsto \operatorname{diag}(u, u^{-1})`), so its unit tangent differential is {lean}`h`
({forward}`derivationComp_cocharacter_unit`). -/
noncomputable def cocharacter (t : IsSl2Triple h e f) : H →ₐc[k] LaurentPolynomial k :=
  (SpecialLinear.simpleCorootCocharacter 1 k 0).comp t.sl2CoordinateMap.hom

/-- Unfolding {lean}`t.cocharacter` via $`\operatorname{simpleCorootCocharacter}(1, k, 0)` and
{lean}`t.sl2CoordinateMap`. -/
theorem cocharacter_def (t : IsSl2Triple h e f) : t.cocharacter =
    (SpecialLinear.simpleCorootCocharacter 1 k 0).comp t.sl2CoordinateMap.hom := (rfl)

/-- Differential of {lean}`t.cocharacter` on tangent vectors of $`\mathbb{G}_m`. -/
@[simp] theorem derivationComp_cocharacter (t : IsSl2Triple h e f)
    (d : Derivation k (LaurentPolynomial k) (Bialgebra.CounitAlgebra k (LaurentPolynomial k) k)) :
    derivationComp (B := k) t.cocharacter d = MultiplicativeGroup.tangentLinearEquiv d • h := by
  rw [cocharacter_def, derivationComp_comp, LinearMap.comp_apply, t.derivationComp_sl2CoordinateMap,
    SpecialLinear.tangentLieEquivSl_apply,
    SpecialLinear.tangentMatrix_derivationComp_simpleCorootCocharacter, Fin.castSucc_zero,
    Fin.succ_zero_eq_one]
  have hsingle := (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (R := k)).map_smul
    (MultiplicativeGroup.tangentLinearEquiv d) 1
  rw [smul_eq_mul, mul_one] at hsingle
  rw [hsingle, map_smul, t.isSl2TripleOrZero.toLieHom_singleSubSingle k]

/-- The unit tangent vector of $`\mathbb{G}_m` maps under {lean}`t.cocharacter` to {lean}`h`. -/
theorem derivationComp_cocharacter_unit (t : IsSl2Triple h e f) :
    derivationComp (B := k) t.cocharacter
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) = h := by
  rw [t.derivationComp_cocharacter, LinearEquiv.apply_symm_apply, one_smul]

/-- *Naturality of {lean}`t.cocharacter`* along a morphism of finite-type affine groups. -/
theorem cocharacter_map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (t : IsSl2Triple h e f) (ψ : CommHopfAlgCat.of k H' ⟶ CommHopfAlgCat.of k H)
    (hψ : derivationCompLieHom (B := k) ψ.hom h ≠ 0) :
    (t.map (derivationCompLieHom (B := k) ψ.hom) hψ).cocharacter = t.cocharacter.comp ψ.hom := by
  rw [cocharacter_def, t.sl2CoordinateMap_map ψ hψ, CommHopfAlgCat.hom_comp, ← BialgHom.comp_assoc,
    ← cocharacter_def]

/-- *Opposite triple gives the opposite cocharacter.* Reversing $`(h, e, f)` to $`(-h, f, e)`
inverts the attached cocharacter $`\mathbb{G}_m \longrightarrow G`. -/
theorem cocharacter_symm (t : IsSl2Triple h e f) :
    t.symm.cocharacter = t.cocharacter.oppositeCocharacter := by
  have hhom : _root_.CommHopfAlgCat.ofHom t.symm.cocharacter =
      _root_.CommHopfAlgCat.ofHom t.cocharacter.oppositeCocharacter := by
    apply CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
    ext d x
    rw [_root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
      derivationCompLieHom_apply, derivationCompLieHom_apply]
    have hopp : derivationComp (B := k) t.cocharacter.oppositeCocharacter d =
        -derivationComp (B := k) t.cocharacter d := by
      rw [t.cocharacter.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, derivationComp_comp,
        LinearMap.comp_apply, MultiplicativeGroup.derivationComp_invert, map_neg]
    rw [t.symm.derivationComp_cocharacter, hopp, neg_apply, t.derivationComp_cocharacter,
      smul_neg, neg_apply]
  exact congrArg _root_.CommHopfAlgCat.Hom.hom hhom

/-- *Conjugation compatibility of {lean}`t.cocharacter`.* Conjugating an $`sl_2` triple by the
adjoint action of a rational point {lean}`g` conjugates its attached cocharacter via
{name}`BialgHom.conjCocharacter`.
-/
theorem cocharacter_adDerivationLieEquiv (t : IsSl2Triple h e f) (g : WithConv (H →ₐ[k] k)) :
    (t.mapLieEquiv (Derivation.adDerivationLieEquiv k
        (Derivation.pointInCounitAlgebra k g))).cocharacter = t.cocharacter.conjCocharacter g := by
  have hφ : derivationCompLieHom (B := k) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom =
      (Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g)).toLieHom := by
    rw [TauCeti.derivationCompLieHom_pointConjugationBialgEquiv (B := k) g,
      Derivation.mapValue_ofId_eq_pointInCounitAlgebra]
  have hne : derivationCompLieHom (B := k) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom h ≠
      0 := hφ ▸ (t.mapLieEquiv _).h_ne_zero
  have hmap := t.cocharacter_map
    (_root_.CommHopfAlgCat.ofHom (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) hne
  simp only [hφ, _root_.CommHopfAlgCat.hom_ofHom] at hmap
  rw [hmap]; apply BialgHom.ext; intro a; rw [BialgHom.comp_apply, BialgHom.conjCocharacter_apply]
  exact congrArg t.cocharacter
    (DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom g) a)

/-- *Weight spaces of {lean}`t.cocharacter` are {lean}`h`-eigenspaces* on every {lean}`H`-comodule
{lean}`V`. -/
theorem weightSpace_cocharacter_eq_eigenspace (t : IsSl2Triple h e f) (V : Type w) [AddCommGroup V]
    [Module k V] [Comodule k H V] (m : ℤ) :
    DiagonalizableGroup.weightSpace V
        (((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp
          t.cocharacter).toCoalgHom) (Multiplicative.ofAdd m) =
      Module.End.eigenspace (Comodule.differential (R := k) (H := H) (M := V) h) (m : k) := by
  rw [t.cocharacter.weightSpace_cocharacter_eq_eigenspace V m, t.derivationComp_cocharacter_unit]

/-- *Point action on eigenspaces.* For every {lean}`H`-comodule {lean}`V` and every unit $`s : k^x`,
the point {lean}`t.cocharacter` evaluated at {lean}`s` acts on the $`(m : k)`-eigenspace of
{lean}`Comodule.differential (R := k) (H := H) (M := V) h` by $`s^m`. -/
theorem basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace (t : IsSl2Triple h e f)
    (V : Type w) [AddCommGroup V] [Module k V] [Comodule k H V] (s : kˣ) {m : ℤ} {v : V}
    (hv : v ∈ Module.End.eigenspace (Comodule.differential (R := k) (H := H) (M := V) h) (m : k)) :
    Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom k t.cocharacter s) v =
      ((s ^ m : kˣ) : k) • v :=
  t.cocharacter.basePointsRepresentation_pointsHom_of_mem_weightSpace s
    ((t.weightSpace_cocharacter_eq_eigenspace V m).symm ▸ hv)

/-- *Adjoint weight spaces of {lean}`t.cocharacter` are {forward_lean}`ad h`-eigenspaces.* -/
theorem adjointWeightSpace_cocharacter_eq_eigenspace (t : IsSl2Triple h e f) (m : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp t.cocharacter)
        (Multiplicative.ofAdd m) =
      Module.End.eigenspace (ad k (Module.Dual k (Bialgebra.CotangentSpace k H))
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h)) (m : k) := by
  rw [t.cocharacter.adjointWeightSpace_cocharacter_eq_eigenspace m,
    t.derivationComp_cocharacter_unit]

/-- Transporting the {lean}`n`-adjoint weight space of {lean}`t.cocharacter` across
{name (full := Derivation.cotangentLinearEquiv)}`cotangentLinearEquiv` yields the
$`(n : k)`-eigenspace of {forward_lean}`ad h` on $`\operatorname{Lie}(G)`. -/
theorem map_cotangentLinearEquiv_adjointWeightSpace (t : IsSl2Triple h e f) (n : ℤ) :
    Submodule.map (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) : _ →ₗ[k] _)
        (Derivation.adjointWeightSpace
          ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp t.cocharacter)
          (Multiplicative.ofAdd n)) =
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter n,
    t.derivationComp_cocharacter_unit]

/-- *The integer eigenspaces of {forward_lean}`ad h` on $`\operatorname{Lie}(G)` form an internal
direct sum.* -/
theorem isInternal_eigenspace_ad (t : IsSl2Triple h e f) :
    DirectSum.IsInternal fun j : ℤ ↦
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (j : k) := by
  simpa only [LieAlgebra.ad_eq_toEnd] using TauCeti.isInternal_eigenspace_toEnd_intCast
    (M := Derivation k H (Bialgebra.CounitAlgebra k H k)) t

/-- *The adjoint action of {lean}`t.cocharacter` at $`s : k^x` is the grading automorphism
{name}`TauCeti.gradingAut`.* -/
theorem adDerivationLieEquiv_pointsHom_cocharacter (t : IsSl2Triple h e f) (s : kˣ) :
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra (CommAlgCat.of k k)
        (Cocharacter.pointsHom k t.cocharacter s)) =
      TauCeti.gradingAut t.isInternal_eigenspace_ad s := by
  let _ := Derivation.adjointComodule (R := k) (H := H); apply LieEquiv.ext; intro d
  refine LinearMap.congr_fun (TauCeti.eq_gradingAut t.isInternal_eigenspace_ad
    (φ := (Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra (CommAlgCat.of k k)
      (Cocharacter.pointsHom k t.cocharacter s))).toLinearEquiv.toLinearMap) fun j y hy ↦ ?_) d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective y
  rw [← t.map_cotangentLinearEquiv_adjointWeightSpace j, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply, Derivation.adjointWeightSpace_eq_weightSpace,
    t.weightSpace_cocharacter_eq_eigenspace] at hy
  have hact := t.basePointsRepresentation_pointsHom_cocharacter_of_mem_eigenspace
    (Module.Dual k (Bialgebra.CotangentSpace k H)) s hy
  have hend := Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint
    (R := k) (H := H) (CommAlgCat.of k k) (Cocharacter.pointsHom k t.cocharacter s) (1 ⊗ₜ[k] x)
  rw [Comodule.endOfPoint_tmul, one_smul,
    Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation, hact] at hend
  simp_rw [Derivation.tangentScalarExtensionEquiv_one_tmul_self] at hend; rw [map_smul] at hend
  rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    Derivation.adDerivationLieEquiv_apply]; exact hend.symm

/-- *The underlying submodule of $`\operatorname{Lie}(P_G(\operatorname{cocharacter}(t)))` is the
supremum of the $`(n : k)`-eigenspaces of {forward_lean}`ad h` on $`\operatorname{Lie}(G)` for
$`0 \le n`.* -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    ((parabolicDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 ≤ n), Module.End.eigenspace
        (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- *The underlying submodule of $`\operatorname{Lie}(U_G(\operatorname{cocharacter}(t)))` is the
supremum of the $`(n : k)`-eigenspaces of {forward_lean}`ad h` on $`\operatorname{Lie}(G)` for
$`0 < n`.* -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    (t.cocharacter.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 < n), Module.End.eigenspace
        (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) (n : k) := by
  rw [t.cocharacter.lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- *The underlying submodule of $`\operatorname{Lie}(Z_G(\operatorname{cocharacter}(t)))` is the
zero eigenspace of {forward_lean}`ad h` on $`\operatorname{Lie}(G)`.* -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    ((leviDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k)).toSubmodule =
      Module.End.eigenspace (ad k (Derivation k H (Bialgebra.CounitAlgebra k H k)) h) 0 := by
  rw [t.cocharacter.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace,
    t.derivationComp_cocharacter_unit]

/-- *The dynamic Levi subgroup $`Z_G(\operatorname{cocharacter}(t))` and the centralizer $`C_G(h)`
have the same tangent Lie algebra.* -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal
    (t : IsSl2Triple h e f) :
    (leviDefiningHopfIdeal t.cocharacter).lieSubalgebra (B := k) =
      (centralizerHopfIdeal H
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h)).lieSubalgebra (B := k) := by
  simpa only [t.derivationComp_cocharacter_unit] using
    t.cocharacter.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal

/-- *The dynamic Levi subgroup $`Z_G(\operatorname{cocharacter}(t))` is a closed subgroup scheme of
the centralizer $`C_G(h)`* (contravariantly, the centralizer ideal lies in the Levi ideal). -/
theorem centralizerHopfIdeal_le_leviDefiningHopfIdeal_cocharacter (t : IsSl2Triple h e f) :
    centralizerHopfIdeal H ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm h) ≤
      leviDefiningHopfIdeal t.cocharacter := by
  simpa only [t.derivationComp_cocharacter_unit] using
    t.cocharacter.centralizerHopfIdeal_le_leviDefiningHopfIdeal

end IsSl2Triple
