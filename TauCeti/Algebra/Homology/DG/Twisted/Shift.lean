/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import TauCeti.Algebra.Homology.DG.Module.Right.Shift
public import TauCeti.Algebra.Homology.DG.Twisted.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted complexes of shifted coefficients

Let $`m` be a twisting cocycle on a finite set $`P` of generators graded by $`\operatorname{ind}`,
with values in a differential graded algebra $`A`, and let $`M` be a DG right module over $`A`. This
file compares the twisted complex $`M \otimes \langle P\rangle`
({name}`TauCeti.TwistingCocycle.twistedCochainComplex`) of a shifted module with the shifted twisted
complex.

* *The shift.* For the shift $`M[n]` of {name}`TauCeti.DGRightModuleCat.shift`, with
  $`M[n]^p = M^{p+n}`, differential $`(-1)^n \operatorname{dM}` and unchanged action, an element
  $`\alpha \otimes x` of $`M \otimes \langle P\rangle` of total degree $`k + n` has total degree
  $`k` in $`M[n] \otimes \langle P\rangle`, and the twisted differential of $`M[n]` is $`(-1)^n`
  times that of $`M` ({forward}`TauCeti.shiftPiEquiv_twistedDifferential`): the sign of
  $`\operatorname{dM}` is that of the shift, and the Koszul sign $`(-1)^{|\alpha|}` of the twisted
  term changes by $`(-1)^n` with the degree. These are the degrees and the differential of the shift
  $`(M \otimes \langle P\rangle)[n]` of cochain complexes, so the identity of $`P \to M` is an
  isomorphism $`M[n] \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexShiftIso`), natural in $`M`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexShiftNatIso`).
* *The right shift.* For the right shift $`M \otimes R[n]` of
  {name}`TauCeti.DGRightModuleCat.rightShift`, with the unsigned differential and an element of $`A`
  of degree $`e` acting by $`(-1)^{n e}` times its action on $`M`, the identity of $`P \to M` is not
  in general a chain map to $`(M \otimes \langle P\rangle)[n]`: against the differential of the
  shifted complex, the term $`\operatorname{dM}(\alpha)` of the twisted differential is off by the
  sign $`(-1)^n` and the term $`\alpha \cdot m x y` by $`(-1)^{n e}`, with
  $`e = \operatorname{ind}(y) - \operatorname{ind}(x) + 1`. The isomorphism
  $`(M \otimes R[n]) \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexRightShiftIso`) multiplies the coefficient
  $`\alpha` of each generator by the Koszul factor $`(-1)^{n p}`, where $`p` is the degree of
  $`\alpha` in $`M`
  ({forward (full := TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply)}`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`).
  It is the image of the exchange of suspensions $`M \otimes R[n] \cong M[n]`
  ({name}`TauCeti.DGRightModuleCat.rightShiftIsoShift`) under the functoriality in the coefficient
  module ({name}`TauCeti.TwistingCocycle.twistedCochainComplexMapIso`), followed by the shift
  isomorphism, and it is natural in $`M`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexRightShiftNatIso`).

A third shift moves the generators instead of the coefficients. For a grading
$`\operatorname{ind}' = \operatorname{ind} + c` of the generators, the same matrix is a twisting
cocycle for $`\operatorname{ind}'` ({name}`TauCeti.TwistingCocycle.regrade`), and its twisted
complex $`M \otimes \langle P, \operatorname{ind}'\rangle` is
$`(M \otimes \langle P, \operatorname{ind}\rangle)[c]`
({forward}`TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso`). The terms agree, but the
differential of the shifted complex carries the sign $`(-1)^c`, so the isomorphism is the identity
of $`P \to M` times $`(-1)^{c k}` in degree $`k`
({forward (full := TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply)}`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply`).

On cohomology the first two give
$`H^k(M[n] \otimes \langle P\rangle) \cong H^{k+n}(M \otimes \langle P\rangle)`
({forward}`TauCeti.TwistingCocycle.twistedHomologyShiftIso`,
{forward}`TauCeti.TwistingCocycle.twistedHomologyRightShiftIso`).

The right shift is the shape of the tensor product $`\mathcal{F} \otimes L[n]` of a DG local system
with a rank-one local system whose generator sits in homological degree $`-n`: in the cohomological
grading of DG local systems,
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.ShiftedRankOne")}`TauCeti.RankOneLocalSystem.shiftedTensor`
is $`\mathcal{F} \mapsto (\mathcal{F} \otimes L) \otimes R[-n]`. So
{forward (full := TauCeti.TwistingCocycle.twistedCochainComplexRightShiftIso)}`twistedCochainComplexRightShiftIso`
with shift $`-n` identifies the twisted complex with coefficients in $`\mathcal{F} \otimes L[n]`
with the twisted complex with coefficients in $`\mathcal{F} \otimes L`, shifted by $`n` in the
homological grading, through the Koszul factor $`(-1)^{n p}` on a coefficient of homological degree
$`p`. In the Viterbo isomorphism of Barraud, Damian, Humilière and Oancea the graded twist is
$`\eta_{\mathrm{gr}} = \eta_0[n]`, and this is the comparison of the twisted complexes with
coefficients in $`\mathcal{F} \otimes \eta_{\mathrm{gr}}` and in $`\mathcal{F} \otimes \eta_0`,
through the same map as the comparison of the coefficients
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.ShiftedRankOne")}`TauCeti.RankOneLocalSystem.shiftedTensorIsoShift`).

## Main definitions

* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexShiftIso`:
  $`M[n] \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`.
* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexRightShiftIso`:
  $`(M \otimes R[n]) \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`.
* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso`:
  $`M \otimes \langle P, \operatorname{ind} + c\rangle \cong (M \otimes \langle P, \operatorname{ind}\rangle)[c]`.
* {forward}`TauCeti.TwistingCocycle.twistedHomologyShiftIso`,
  {forward}`TauCeti.TwistingCocycle.twistedHomologyRightShiftIso`: the isomorphisms on cohomology.

## Main results

* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply`:
  the shift isomorphism is the identity of $`P \to M`.
* {forward (full := TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply)}`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`:
  the right-shift isomorphism multiplies each coefficient of degree $`p` by $`(-1)^{n p}`.
* {forward (full := TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply)}`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply`:
  the regrading isomorphism is the identity of $`P \to M` times $`(-1)^{c k}` in degree $`k`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4, 1.5 and 4.1.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {ind : P → ℤ}
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}

/-! ### The shift on $`P \to M` -/

section ShiftPi

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- The identification of $`P \to M[n]` with $`P \to M`, the identity of the underlying elements. -/
noncomputable def DGRightModuleCat.shiftPiEquiv : (P → M.shift n) ≃ₗ[R] (P → M) :=
  LinearEquiv.piCongrRight fun _ ↦ (M.shiftEquiv n).restrictScalars R

@[simp]
theorem DGRightModuleCat.shiftPiEquiv_apply (g : P → M.shift n) (x : P) :
    M.shiftPiEquiv n g x = M.shiftEquiv n (g x) :=
  (rfl)

@[simp]
theorem DGRightModuleCat.shiftPiEquiv_symm_apply (g : P → M) (x : P) :
    (M.shiftPiEquiv n).symm g x = (M.shiftEquiv n).symm (g x) :=
  (rfl)

/-- An element of $`P \to M` has total degree {lean}`k` in $`M[n] \otimes \langle P\rangle` exactly
when it has total degree $`k + n` in $`M \otimes \langle P\rangle`. -/
theorem map_twistedTotalGrading_shiftPiEquiv (k : ℤ) :
    (twistedTotalGrading (M.shift n).grading ind k).map (M.shiftPiEquiv (P := P) n).toLinearMap =
      twistedTotalGrading M.grading ind (k + n) := by
  ext g
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_twistedTotalGrading_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← M.shiftEquiv_mem_grading_iff n, add_right_comm, DGRightModuleCat.shiftPiEquiv_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- *The twisted differential of $`M[n]` is $`(-1)^n` times that of {lean}`M`*, for any matrix: the
differential of $`M[n]` is $`(-1)^n \operatorname{dM}`, and the Koszul sign of an element of $`M[n]`
differs from its sign in {lean}`M` by $`(-1)^n`. -/
theorem shiftPiEquiv_twistedDifferential [Fintype P] (m : P → P → A) (g : P → M.shift n) :
    M.shiftPiEquiv n (twistedDifferential m (M.shift n).grading (M.shift n).differential g) =
      n.negOnePow • twistedDifferential m M.grading M.differential (M.shiftPiEquiv n g) := by
  funext y
  simp only [DGRightModuleCat.shiftPiEquiv_apply, twistedDifferential_apply, map_add, map_sum,
    M.shiftEquiv_differential, Pi.smul_apply, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearEquiv.map_smul, M.shiftEquiv_koszulTwist, one_mul, smul_comm]

end ShiftPi

namespace TwistingCocycle

variable [Fintype P] (m : TwistingCocycle 𝒜 d P ind)

/-! ### The shift $`M[n]` -/

section Shift

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- The degree-{lean}`k` part of the isomorphism
$`M[n] \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`. -/
private noncomputable def twistedCochainComplexShiftXEquiv (k : ℤ) :
    (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k ≃ₗ[R]
      ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k).trans <|
    ((M.shiftPiEquiv n).ofSubmodules _ _ (map_twistedTotalGrading_shiftPiEquiv M n k)).trans
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)).symm

/-- The degree-{lean}`k` part of the shift isomorphism is the identity of the underlying elements.
-/
private theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv (k : ℤ)
    (g : (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (m.twistedCochainComplexShiftXEquiv M n k g) : P → M) =
      M.shiftPiEquiv n
        (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k g) := by
  simp [twistedCochainComplexShiftXEquiv]

/-- *The twisted complex of a shifted module is the shifted twisted complex*:
$`M[n] \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`, through the identity of
$`P \to M`. -/
noncomputable def twistedCochainComplexShiftIso :
    m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (m.twistedCochainComplexShiftXEquiv M n k).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (i + 1 + n)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, CochainComplex.shiftFunctor_obj_d',
        Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      rw [map_zsmul, Submodule.coe_smul_of_tower,
        twistedCochainComplexXEquiv_d_of_add_one_eq m.mem_graded m.twisting M.isDGRightModule
          (by ring),
        twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv,
        twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv,
        twistedCochainComplexXEquiv_d, shiftPiEquiv_twistedDifferential, Units.smul_def]

/-- The shift isomorphism is the identity of the underlying elements of $`P \to M`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply (k : ℤ)
    (g : (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (((m.twistedCochainComplexShiftIso M n).hom.f k).hom g) : P → M) =
      M.shiftPiEquiv n
        (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k g) :=
  m.twistedCochainComplexXEquiv_twistedCochainComplexShiftXEquiv M n k g

/-- The inverse of the shift isomorphism is again the identity of the underlying elements. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting (M.shift n).isDGRightModule k
        (((m.twistedCochainComplexShiftIso M n).inv.f k).hom g) : P → M.shift n) =
      (M.shiftPiEquiv n).symm
        (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n) g) := by
  rw [LinearEquiv.eq_symm_apply,
    ← twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply, ← LinearMap.comp_apply,
    ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    ModuleCat.hom_id, LinearMap.id_apply]

/-- Two maps into the shifted twisted complex $`(M \otimes \langle P\rangle)[n]` agree when they
agree on the coefficients of every generator, read in total degree $`k + n` of
$`M \otimes \langle P\rangle`. -/
theorem twistedCochainComplex_shift_hom_ext {K : CochainComplex (ModuleCat.{max uP uM} R) ℤ}
    {φ ψ : K ⟶ (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧}
    (H : ∀ k g,
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
          ((φ.f k).hom g) : P → M) =
        twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
          ((ψ.f k).hom g)) : φ = ψ := by
  ext k g
  exact (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)).injective
    (Subtype.ext (H k g))

variable (h) in
/-- The isomorphisms $`M[n] \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]` are
natural in $`M`. -/
noncomputable def twistedCochainComplexShiftNatIso :
    DGRightModuleCat.shiftFunctor n ⋙ m.twistedCochainComplexFunctor h ≅
      m.twistedCochainComplexFunctor h ⋙ CategoryTheory.shiftFunctor _ n :=
  NatIso.ofComponents (fun M ↦ m.twistedCochainComplexShiftIso M n) fun {M N} f ↦ by
    -- Unfold the functors, so that their objects are the twisted complexes themselves.
    dsimp only [Functor.comp_obj, Functor.comp_map, twistedCochainComplexFunctor]
    refine m.twistedCochainComplex_shift_hom_ext N n fun k g ↦ funext fun x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.shiftFunctor_map_f']
    rw [twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply,
      DGRightModuleCat.shiftPiEquiv_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply,
      DGRightModuleCat.shiftPiEquiv_apply, DGRightModuleCat.shiftEquiv_shiftFunctor_map]

/-- The component of {name}`twistedCochainComplexShiftNatIso` at {lean}`M` is
{name}`twistedCochainComplexShiftIso`. -/
@[simp]
theorem twistedCochainComplexShiftNatIso_app :
    (m.twistedCochainComplexShiftNatIso h n).app M = m.twistedCochainComplexShiftIso M n :=
  (rfl)

/-- On cohomology, $`H^k(M[n] \otimes \langle P\rangle) \cong H^{k+n}(M \otimes \langle P\rangle)`.
-/
noncomputable def twistedHomologyShiftIso (k k' : ℤ) (hk : n + k = k') :
    (m.twistedCochainComplex (M.shift n).differential (M.shift n).isDGRightModule).homology k ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule).homology k' :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (m.twistedCochainComplexShiftIso M n) ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ n k k' hk).app _

end Shift

/-! ### The right shift $`M \otimes R[n]` -/

section RightShift

variable (M : DGRightModuleCat.{uR, uA, uM} h) (n : ℤ)

/-- *The twisted complex of a right-shifted module is the shifted twisted complex*:
$`(M \otimes R[n]) \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]`, multiplying the
coefficient of each generator by the Koszul sign of exchanging the two suspensions
({forward}`twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply`). -/
noncomputable def twistedCochainComplexRightShiftIso :
    m.twistedCochainComplex (M.rightShift n).differential (M.rightShift n).isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧ :=
  m.twistedCochainComplexMapIso (M.rightShiftIsoShift n) ≪≫ m.twistedCochainComplexShiftIso M n

/-- *The Koszul factor of the right-shift isomorphism*: it multiplies the coefficient $`\alpha` of
each generator by $`(-1)^{n p}` on the part of degree $`p` of $`\alpha` in {lean}`M`, the Koszul
twist of parameter {lean}`n`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply (k : ℤ)
    (g : (m.twistedCochainComplex (M.rightShift n).differential
      (M.rightShift n).isDGRightModule).X k) (x : P) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n)
        (((m.twistedCochainComplexRightShiftIso M n).hom.f k).hom g) : P → M) x =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n
        (M.rightShiftEquiv n ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          (M.rightShift n).isDGRightModule k g : P → M.rightShift n) x)) := by
  simp only [twistedCochainComplexRightShiftIso, Iso.trans_hom, twistedCochainComplexMapIso_hom,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_hom_f_apply]
  simp [-twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]

/-- The inverse of the right-shift isomorphism is again the Koszul twist of parameter {lean}`n`:
read in {lean}`M`, it multiplies the coefficient $`\alpha` of each generator by $`(-1)^{n p}` on the
part of degree $`p` of $`\alpha`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦n⟧).X k) (x : P) :
    M.rightShiftEquiv n ((twistedCochainComplexXEquiv m.mem_graded m.twisting
        (M.rightShift n).isDGRightModule k
        (((m.twistedCochainComplexRightShiftIso M n).inv.f k).hom g) : P → M.rightShift n) x) =
      (InternalGrading.ofDecomposition M.grading).koszulTwist n
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + n) g :
          P → M) x) := by
  simp only [twistedCochainComplexRightShiftIso, Iso.trans_inv, twistedCochainComplexMapIso_inv,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
    twistedCochainComplexXEquiv_twistedCochainComplexShiftIso_inv_f_apply,
    DGRightModuleCat.shiftPiEquiv_symm_apply,
    DGRightModuleCat.rightShiftEquiv_rightShiftIsoShift_inv_apply, LinearEquiv.apply_symm_apply]

variable (h) in
/-- The isomorphisms
$`(M \otimes R[n]) \otimes \langle P\rangle \cong (M \otimes \langle P\rangle)[n]` are natural in
$`M`. -/
noncomputable def twistedCochainComplexRightShiftNatIso :
    DGRightModuleCat.rightShiftFunctor n ⋙ m.twistedCochainComplexFunctor h ≅
      m.twistedCochainComplexFunctor h ⋙ CategoryTheory.shiftFunctor _ n :=
  NatIso.ofComponents (fun M ↦ m.twistedCochainComplexRightShiftIso M n) fun {M N} f ↦ by
    -- Unfold the functors, so that their objects are the twisted complexes themselves.
    dsimp only [Functor.comp_obj, Functor.comp_map, twistedCochainComplexFunctor]
    refine m.twistedCochainComplex_shift_hom_ext N n fun k g ↦ funext fun x ↦ ?_
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      CochainComplex.shiftFunctor_map_f']
    rw [twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply_apply,
      twistedCochainComplexXEquiv_twistedCochainComplexRightShiftIso_hom_f_apply,
      DGRightModuleCat.rightShiftEquiv_rightShiftFunctor_map, DGRightModuleHom.map_koszulTwist]

/-- The component of {name}`twistedCochainComplexRightShiftNatIso` at {lean}`M` is
{name}`twistedCochainComplexRightShiftIso`. -/
@[simp]
theorem twistedCochainComplexRightShiftNatIso_app :
    (m.twistedCochainComplexRightShiftNatIso h n).app M =
      m.twistedCochainComplexRightShiftIso M n :=
  (rfl)

/-- On cohomology,
$`H^k((M \otimes R[n]) \otimes \langle P\rangle) \cong H^{k+n}(M \otimes \langle P\rangle)`. -/
noncomputable def twistedHomologyRightShiftIso (k k' : ℤ) (hk : n + k = k') :
    (m.twistedCochainComplex (M.rightShift n).differential
        (M.rightShift n).isDGRightModule).homology k ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule).homology k' :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (m.twistedCochainComplexRightShiftIso M n) ≪≫
    (CochainComplex.ShiftSequence.shiftIso _ n k k' hk).app _

end RightShift

/-! ### Regrading the generators -/

section Regrade

variable (M : DGRightModuleCat.{uR, uA, uM} h) {ind' : P → ℤ} (c : ℤ)
  (hc : ∀ x, ind' x = ind x + c)

/-- The degree-{lean}`k` part of the isomorphism
$`M \otimes \langle P, \operatorname{ind} + c\rangle \cong (M \otimes \langle P, \operatorname{ind}\rangle)[c]`:
the identity of $`P \to M` times the sign $`(-1)^{c k}`. -/
private noncomputable def twistedCochainComplexRegradeXEquiv (k : ℤ) :
    ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k ≃ₗ[R]
      ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k :=
  (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded (m.regrade c hc).twisting
    M.isDGRightModule k).trans <|
    (LinearEquiv.ofEq _ _ (twistedTotalGrading_eq_of_add hc k)).trans <|
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)).symm.trans
        (LinearEquiv.smulOfUnit (Units.map (Int.castRingHom R).toMonoidHom (c * k).negOnePow))

/-- The degree-{lean}`k` part of the regrading isomorphism is the identity of the underlying
elements, times $`(-1)^{c k}`. -/
private theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv (k : ℤ)
    (g : ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)
        (m.twistedCochainComplexRegradeXEquiv M c hc k g) : P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded
        (m.regrade c hc).twisting M.isDGRightModule k g : P → M) := by
  simp [twistedCochainComplexRegradeXEquiv, LinearEquiv.smulOfUnit, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R]

/-- *Regrading the generators shifts the twisted complex*: for {lean}`ind' = ind + c`, the twisted
complex $`M \otimes \langle P, \operatorname{ind}'\rangle` of the regraded cocycle
({name}`TauCeti.TwistingCocycle.regrade`) is the shift
$`(M \otimes \langle P, \operatorname{ind}\rangle)[c]`, through the identity of $`P \to M` times
$`(-1)^{c k}` in degree $`k`. The sign matches the differential $`(-1)^c D` of the shifted complex
with the twisted differential $`D` of the regraded one. -/
noncomputable def twistedCochainComplexRegradeIso :
    (m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule ≅
      (m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (m.twistedCochainComplexRegradeXEquiv M c hc k).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext g
      apply (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (i + 1 + c)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, CochainComplex.shiftFunctor_obj_d',
        Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      rw [map_zsmul, Submodule.coe_smul_of_tower,
        twistedCochainComplexXEquiv_d_of_add_one_eq m.mem_graded m.twisting M.isDGRightModule
          (by ring),
        twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv,
        twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv,
        twistedCochainComplexXEquiv_d]
      -- The sign `(-1)^c` of the shifted differential and the sign in degree `i` combine into the
      -- sign in degree `i + 1`.
      have hsign : (c * (i + 1)).negOnePow = c.negOnePow * (c * i).negOnePow := by
        rw [mul_add, mul_one, Int.negOnePow_add, mul_comm]
      -- The regraded cocycle has the same matrix, so the same twisted differential.
      simp [hsign, mul_smul, Units.smul_def]

/-- The regrading isomorphism is the identity of the underlying elements of $`P \to M`, times the
sign $`(-1)^{c k}` in degree {lean}`k`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_hom_f_apply (k : ℤ)
    (g : ((m.regrade c hc).twistedCochainComplex M.differential M.isDGRightModule).X k) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (k + c)
        (((m.twistedCochainComplexRegradeIso M c hc).hom.f k).hom g) : P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded
        (m.regrade c hc).twisting M.isDGRightModule k g : P → M) :=
  m.twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv M c hc k g

/-- The inverse of the regrading isomorphism is again the identity of the underlying elements of
$`P \to M`, times the sign $`(-1)^{c k}` in degree {lean}`k`. -/
theorem twistedCochainComplexXEquiv_twistedCochainComplexRegradeIso_inv_f_apply (k : ℤ)
    (g : ((m.twistedCochainComplex M.differential M.isDGRightModule)⟦c⟧).X k) :
    (twistedCochainComplexXEquiv (m.regrade c hc).mem_graded (m.regrade c hc).twisting
        M.isDGRightModule k (((m.twistedCochainComplexRegradeIso M c hc).inv.f k).hom g) :
          P → M) =
      (c * k).negOnePow • (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule
        (k + c) g : P → M) := by
  -- The inverse is the inverse of the degreewise equivalence, which undoes the sign.
  have h := m.twistedCochainComplexXEquiv_twistedCochainComplexRegradeXEquiv M c hc k
    ((m.twistedCochainComplexRegradeXEquiv M c hc k).symm g)
  rw [LinearEquiv.apply_symm_apply] at h
  simp only [twistedCochainComplexRegradeIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  rw [h, smul_smul, Int.units_mul_self, one_smul]

end Regrade

end TwistingCocycle

end TauCeti
