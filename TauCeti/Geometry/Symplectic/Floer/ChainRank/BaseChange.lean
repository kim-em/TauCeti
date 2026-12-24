/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix.BaseChange
public import TauCeti.Geometry.Symplectic.Floer.ChainRank
import TauCeti.Algebra.Homology.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer homology on a spherically $`c_1`-zero target as the Novikov extension of Morse homology

Let $`(X, \omega)` be a closed symplectic manifold whose first Chern class vanishes on spherical
classes, with period group $`\Gamma = \operatorname{PeriodGroup}(\omega, c)` and Floer Novikov ring
$`\Lambda_R = \operatorname{NovikovRing}(R, \omega, c)` over a commutative ring $`R`. As in
{module}`TauCeti.Geometry.Symplectic.Floer.ChainRank`, class-indexed counts of Floer cylinders $`D`,
of PSS maps $`\Phi` and $`\Psi` between the orbits and the critical points of a Morse complex $`M`
over $`R`, and of the homotopies $`K` and $`K'` between their composites and the identities,
satisfying the index conditions and the identities of their moduli spaces, give a chain homotopy
equivalence over $`\Lambda_R` between the Floer complex and the base change $`M \otimes_R \Lambda_R`
of the Morse complex ({name}`TauCeti.Floer.pssHomotopyEquivOfChernEqZero`). So in every degree $`a`

$`HF^a \cong H^a(M \otimes_R \Lambda_R)`,

the homology of the Morse complex with coefficients in $`\Lambda_R`. Reading this as
$`\Lambda_R \otimes_R H^a(M)`, the Novikov extension of Morse homology, is a base change of
homology, which needs a hypothesis: it holds when $`\Lambda_R` is flat over $`R`
({name}`TauCeti.gradedMatrixComplexHomologyTensorIso`). Then

$`HF^a \cong \Lambda_R \otimes_R H^a(M)`

({forward}`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero`), the map being induced by the
PSS counts $`\Psi` from the orbits to the critical points
({forward}`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero_hom`). Over a coherent ring
$`R`, for instance a field or $`\mathbb{Z}`, the Novikov ring is flat
({name (scope := "TauCeti.RingTheory.NovikovSeries.Flat")}`TauCeti.NovikovSeries.flat`), so the
hypothesis is met; over a field $`\mathbb{k}` the Novikov ring is a $`\mathbb{k}`-vector space, and
over $`\mathbb{Z}` it is torsion-free. Over an arbitrary ring the flatness of $`\Lambda_R` is a
genuine hypothesis: the Novikov ring of a non-coherent ring need not be flat
({module -checked}`TauCeti.RingTheory.NovikovSeries.Examples.Flat`).

The index conditions and count identities are the hypotheses that the compactified moduli spaces
are to supply; no moduli space, orientation or count is constructed here.

## Main definitions

* {forward}`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero`: when the Floer Novikov ring
  is flat over $`R`, the homology of the Floer complex on a spherically $`c_1`-zero target is the
  Novikov extension of the homology of the Morse complex.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.Floer

open NovikovSeries PeriodGroup

universe u v

variable {S : Type u} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)
  {R : Type u} [CommRing R] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁]
  [DecidableEq ι] {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι R}
  (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1) (hMM : M * M = 0)
  {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)} {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)}
  {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)} {K : Matrix ι ι (NovikovSeries R G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries R G ωG)} (hc : ∀ s, c s = 0)
  (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
  (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
  (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
  (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
  (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
  (hDD : D * D = 0) (hΦD : M.map (algebraMap R _) * Φ = Φ * D)
  (hΨD : D * Ψ = Ψ * M.map (algebraMap R _))
  (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap R _) * K + K * M.map (algebraMap R _))
  (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D)

/-- *Floer homology on a spherically $`c_1`-zero target is the Novikov extension of Morse homology.*
Let class-indexed counts of Floer cylinders {lean}`D`, of PSS maps {lean}`Φ` and {lean}`Ψ` between
the orbits and the critical points of a Morse complex {lean}`M` over {lean}`R`, and of homotopies
{lean}`K` and {lean}`K'` between their composites and the identities satisfy the index conditions
relative to the reference caps and the identities given by the ends of one-dimensional moduli
spaces. If the Floer Novikov ring $`\Lambda_R` is flat over {lean}`R`, for instance when {lean}`R`
is a field or $`\mathbb{Z}`, then in every degree {lean}`a` the homology of the Floer complex over
$`\Lambda_R` is $`\Lambda_R \otimes_R H^a(M)`. -/
def homologyFloerComplexIsoTensorOfChernEqZero [Module.Flat R (NovikovRing R ω c)] (a : ℤ) :
    (gradedMatrixComplex e₁ (D.map (coefficientComparison q hq))
        (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hD i k) h)
        (gradedMatrix_map_mul_map_eq_zero hDD _)).homology a ≅
      ModuleCat.of (NovikovRing R ω c)
        (NovikovRing R ω c ⊗[R] (gradedMatrixComplex e M hM hMM).homology a) :=
  (pssHomotopyEquivOfChernEqZero q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ
      hΨΦ).toHomologyIso a ≪≫
    (gradedMatrixComplexHomologyTensorIso (NovikovRing R ω c) e M hM hMM a).symm

/-- The identification {name}`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero` is the map
induced on homology by the PSS counts {lean}`Ψ` from the orbits to the critical points, followed by
the flat base change $`H^a(M \otimes_R \Lambda_R) \cong \Lambda_R \otimes_R H^a(M)`. -/
theorem homologyFloerComplexIsoTensorOfChernEqZero_hom [Module.Flat R (NovikovRing R ω c)]
    (a : ℤ) :
    (homologyFloerComplexIsoTensorOfChernEqZero q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ
        hΨΦ a).hom =
      HomologicalComplex.homologyMap (gradedMatrixComplexHom (Ψ.map (coefficientComparison q hq))
          (fun i k h ↦ eq_of_coefficientComparison_ne_zero_of_chern_eq_zero q hq hc (hΨ i k) h)
          (map_coefficientComparison_mul_eq_mul_algebraMap q hq hΨD)) a ≫
        (gradedMatrixComplexHomologyTensorIso (NovikovRing R ω c) e M hM hMM a).inv := by
  rw [homologyFloerComplexIsoTensorOfChernEqZero, Iso.trans_hom, Iso.symm_hom,
    HomotopyEquiv.toHomologyIso_hom,
    pssHomotopyEquivOfChernEqZero_hom q hq hM hMM hc hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ]

end TauCeti.Floer
