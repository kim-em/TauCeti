/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Map
public import TauCeti.Geometry.Symplectic.Floer.ChainRank
public import TauCeti.RingTheory.NovikovModule.Laurent.KernelOfMatrix

import TauCeti.RingTheory.NovikovModule.InjectiveGrading
import TauCeti.RingTheory.NovikovModule.LiftChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclic and completed PSS comparisons on a positively monotone target

Let $`(X, \omega)` be a closed symplectic manifold whose first Chern number determines the area on
spherical classes, $`\ker c_1 \le \ker \omega`, as for a positively monotone target
$`\omega = \kappa c_1`. Then the first Chern number, hence the degree $`2 c_1`, is injective on the
period group $`\Gamma` = {name}`TauCeti.Floer.PeriodGroup` $`\omega` $`c`
({name}`TauCeti.Floer.PeriodGroup.chern_injective_iff`). As in
{module}`TauCeti.Geometry.Symplectic.Floer.ChainRank`, the counts of rigid Floer cylinders $`D`, of
the Piunikhin–Salamon–Schwarz maps $`\Phi` and $`\Psi` between the orbits and the critical points of
a Morse complex $`M`, and of the homotopies $`K` and $`K'` between their composites and the
identities, are recorded class by class as generating series in a class group $`G` mapping to
$`\Gamma`, subject to the index conditions relative to reference caps and to the matrix identities
given by the ends of the one-dimensional moduli spaces.

On such a target the index condition of a count fixes the degree $`2 c_1(q A)` of every class $`A`
it counts, so its image under the coefficient comparison $`q^A \mapsto e^{-q A}` has at most one
exponent ({name}`TauCeti.Floer.coefficientComparison_mem_gradeBy_two_smul` and
{name}`TauCeti.Floer.NovikovRing.eq_single_of_mem_gradeBy_degree`): every entry of the Floer
matrices is a monomial. Read on the capped generators, the counts therefore have finite rows, and
they are Laurent kernels raising the cochain degree $`n - \mu` by the degree of the map
({forward}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison`): the finite
Laurent matrices of the positively monotone coefficient model. Composites of the kernels of matrices
are the kernels of their products ({name}`TauCeti.NovikovModule.kernelComp_mapKernelOfMatrix`), so
the count identities become the kernel identities of a finite Laurent homotopy equivalence between
the Floer kernel and the Laurent extension $`M \otimes_R R[\Gamma]` of the Morse matrix.

Recapping by $`\gamma` changes the cochain degree by $`2 c_1(\gamma)`, a multiple of twice the
minimal Chern number $`N_C` ({name}`TauCeti.Floer.PeriodGroup.two_mul_minChernNumber_dvd_degree`).
So for every $`n` dividing all these degrees, such as $`n = 2 N_C`, the degrees of the capped
generators read modulo $`n` depend only on the orbit, and the kernels are Laurent kernels for these
residues ({forward}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast`).
The specialization $`t \mapsto 1` of the Floer kernel is then the cyclic Floer complex graded modulo
$`n` ({forward}`TauCeti.Floer.cyclicFloerComplex`), with one generator for each orbit, over any
commutative ring $`R`. The specialization of the finite Laurent equivalence is a chain homotopy
equivalence from it to the Morse complex with its degrees read modulo $`n`
({forward}`TauCeti.Floer.cyclicPSSHomotopyEquiv`), so that

$`HF^{\mathrm{cyc}}_r \cong \bigoplus_{j \equiv r \pmod{n}} H^j(M)`

({forward}`TauCeti.Floer.homologyCyclicFloerComplexIso`). For $`n = 2 N_C` this is the cyclic PSS
comparison graded modulo twice the minimal Chern number; when the first Chern number vanishes on
spherical classes, $`n = 0` keeps the integer grading. When the area does not vanish on spherical
classes, the specialization exists only on the finite Laurent ring: on the Novikov completion
$`1 - e^B` is a unit for a class $`B` of positive valuation, so no unital map to $`R` sends every
monomial to $`1`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Laurent")}`TauCeti.Floer.NovikovRing.comp_ofLaurentPolynomial_ne_eval₂_one`).

The finite Laurent equivalence also extends to the completion. The Floer kernel acts on the
completed combinations of capped generators, the Novikov series over the period group with the
valuation $`\nu = -\omega`, filtered by a potential such as the action functional. With the degrees
read modulo $`n`, this is the completed Floer complex
({forward}`TauCeti.Floer.novikovFloerComplex`), a complex of modules over the Floer Novikov ring
$`\Lambda_R` whose term of residue $`r` is free on the orbits of residue $`r`. The extension of the
finite Laurent equivalence and of its two homotopies is a chain homotopy equivalence over
$`\Lambda_R` from it to the base change $`M \otimes_R \Lambda_R` with its degrees read modulo $`n`
({forward}`TauCeti.Floer.novikovPSSHomotopyEquiv`), whose maps and homotopies shift the filtrations
by bounded amounts
({name}`TauCeti.NovikovModule.IsLaurentKernel.exists_novikovMap_mem_potentialFiltration`), so that

$`HF_r \cong \bigoplus_{j \equiv r \pmod{n}} H^j(M \otimes_R \Lambda_R)`

({forward}`TauCeti.Floer.homologyNovikovFloerComplexIso`). For $`n = 2 N_C` this is the completed
PSS comparison graded modulo twice the minimal Chern number. Here no specialization $`t \mapsto 1`
is used, and no base change of homology from $`R` to $`\Lambda_R` is asserted. In the basis of the
reference caps $`\langle i, g i\rangle`, the matrix of the differential of the completed Floer
complex is the transpose of the matrix of the Floer images of the counts conjugated by the diagonal
matrix of the monomials $`e^{g i}` ({forward}`TauCeti.Floer.toMatrix_novikovFloerComplex_d`): a
change of reference caps acts on the completed Floer complex by diagonal monomial changes of basis.

Taking $`n = 2`, over a field the chain-rank inequality
({name}`TauCeti.NovikovModule.sum_finrank_homology_le_card_of_laurentEquiv`) bounds the number of
orbits below by the total dimension of the Morse homology
({forward}`TauCeti.Floer.sum_finrank_homology_le_card_of_ker_le`):

$`\#\{\text{contractible one-periodic orbits}\} \ge \sum_j \dim_{\Bbbk} H^j(M; \Bbbk)`,

the nondegenerate Arnold bound of a positively monotone target once the Morse homology is identified
with the homology of $`X`. Unlike the spherically $`c_1`-zero case, the Floer Novikov ring need not
be a field here, and the bound goes through the finite Laurent model rather than through the
completed complex.

The index conditions and count identities are the hypotheses that the compactified moduli spaces
are to supply; no moduli space, orientation or count is constructed here.

## Main definitions

* {forward}`TauCeti.Floer.cyclicFloerComplex`: the cyclic Floer complex graded modulo $`n`.
* {forward}`TauCeti.Floer.cyclicPSSHomotopyEquiv`: the cyclic PSS equivalence with the Morse complex
  graded modulo $`n`.
* {forward}`TauCeti.Floer.homologyCyclicFloerComplexIso`:
  $`HF^{\mathrm{cyc}}_r \cong \bigoplus_{j \equiv r} H^j(M)`.
* {forward}`TauCeti.Floer.novikovFloerComplex`: the completed Floer complex over the Floer Novikov
  ring, graded modulo $`n`.
* {forward}`TauCeti.Floer.novikovPSSHomotopyEquiv`: the completed PSS equivalence with
  $`M \otimes_R \Lambda_R` graded modulo $`n`.
* {forward}`TauCeti.Floer.homologyNovikovFloerComplexIso`:
  $`HF_r \cong \bigoplus_{j \equiv r} H^j(M \otimes_R \Lambda_R)`.

## Main results

* {forward}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison`: the kernel of
  the Floer image of homogeneous counts on capped generators is a Laurent kernel.
* {forward}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast`: on
  trivially capped generators it is a Laurent kernel for the degrees modulo any $`n` dividing the
  degrees $`2 c_1(\gamma)`.
* {forward}`TauCeti.Floer.toMatrix_novikovFloerComplex_d`: the matrix of the completed Floer
  differential in the basis of any choice of reference caps.
* {forward}`TauCeti.Floer.sum_finrank_homology_le_card_of_ker_le`: the number of orbits is at least
  the total dimension of the Morse homology.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_,
  IAS/Park City Math. Ser. 7 (1999), 143–229, the monotone case.
-/

public section

noncomputable section

namespace TauCeti.Floer

open NovikovModule NovikovSeries PeriodGroup Function

universe v

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)

section LaurentKernel

variable {R : Type*} [Semiring R] {ι₁ ι₀ : Type*} {P₁ : ι₁ → Type*} {P₀ : ι₀ → Type*}
  [∀ i, AddTorsor (PeriodGroup ω c) (P₁ i)] [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
  (r₁ : ∀ i, P₁ i) (r₀ : ∀ k, P₀ k) {d₁ : (Σ i, P₁ i) → ℤ} {d₀ : (Σ k, P₀ k) → ℤ}

/-- *Homogeneous counts on capped generators are Laurent kernels on a target with
$`\ker c_1 \le \ker \omega`.* Let {lean}`d₁` and {lean}`d₀` be cochain degrees $`n - \mu` of the
capped generators, which recapping by $`\gamma` lowers by $`2 c_1(\gamma)`. If every class $`A`
counted by the $`(i, k)` entry of a matrix {lean}`X` of class-indexed counts satisfies the index
condition $`d_0(r_0 k) + 2 c_1(q A) = d_1(r_1 i) + \varepsilon` relative to the reference caps, then
the kernel of the Floer image of {lean}`X` is a Laurent kernel of degree {lean}`ε`: it is invariant
under recapping, its rows are finite, since the degree $`2 c_1` is injective on the period group
({name}`TauCeti.NovikovModule.finite_support_kernel_of_eq_add`), and it raises the cochain degree by
{lean}`ε`. -/
theorem isLaurentKernel_mapKernelOfMatrix_coefficientComparison [Finite ι₀]
    (hker : c.ker ≤ ω.ker) (hd₁ : ∀ i γ (D : P₁ i), d₁ ⟨i, γ +ᵥ D⟩ = d₁ ⟨i, D⟩ - degree ω c γ)
    (hd₀ : ∀ k γ (D : P₀ k), d₀ ⟨k, γ +ᵥ D⟩ = d₀ ⟨k, D⟩ - degree ω c γ) {ε : ℤ}
    {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, d₀ ⟨k, r₀ k⟩ + degree ω c (q A) = d₁ ⟨i, r₁ i⟩ + ε) :
    IsLaurentKernel d₁ d₀ ε (mapKernelOfMatrix r₁ r₀ (X.map (coefficientComparison q hq))) := by
  have hdeg : ∀ p₁ p₀, mapKernelOfMatrix r₁ r₀ (X.map (coefficientComparison q hq)) p₁ p₀ ≠ 0 →
      d₀ p₀ = d₁ p₁ + ε := fun p₁ p₀ h ↦ by
    have e := grading_eq_of_mapKernelOfMatrix_coefficientComparison_ne_zero r₁ r₀ q hq
      (μ₁ := fun p ↦ -d₁ p) (μ₀ := fun p ↦ -d₀ p) (ε := ε)
      (fun i γ D ↦ by simp only [hd₁]; ring) (fun k γ D ↦ by simp only [hd₀]; ring)
      (fun i k A hA ↦ by linarith [hX i k A hA]) p₁ p₀ h
    linarith
  -- The degree `2 c₁` is injective, so a row has finitely many generators of the right degree.
  exact ⟨mapKernelOfMatrix_vadd r₁ r₀ _, finite_support_kernel_of_eq_add (δ := -degree ω c)
    (fun k γ D ↦ by rw [hd₀, AddMonoidHom.neg_apply, neg_add_eq_sub])
    (neg_injective.comp (degree_injective_iff.2 (chern_injective_iff.2 hker))) hdeg, hdeg⟩

end LaurentKernel

section Cyclic

universe u

variable {R : Type u} [CommRing R] {n : ℕ} (hn : ∀ γ, (n : ℤ) ∣ degree ω c γ)
  (hker : c.ker ≤ ω.ker)

include hn hker in
/-- *Homogeneous counts between trivially capped generators are Laurent kernels for the degrees
modulo {lean}`n`.* On a target with $`\ker c_1 \le \ker \omega`, let {lean}`n` divide every degree
$`2 c_1(\gamma)` of the period group, for instance $`n = 2 N_C`
({name}`TauCeti.Floer.PeriodGroup.two_mul_minChernNumber_dvd_degree`). If every class $`A` counted
by the $`(i, k)` entry of {lean}`X` satisfies the index condition
$`e_0 k + 2 c_1(q A) = e_1 i + \varepsilon` relative to the reference caps $`0`, then the kernel of
the Floer image of {lean}`X` is a Laurent kernel of degree {lean}`ε` for the degrees
$`\langle i, \gamma\rangle \mapsto e_1 i` read modulo {lean}`n`: recapping changes the cochain
degree by $`2 c_1(\gamma)`, which vanishes modulo {lean}`n`. -/
theorem isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast {ι₁ ι₀ : Type*}
    [Finite ι₀] {e₁ : ι₁ → ℤ} {e₀ : ι₀ → ℤ} {ε : ℤ} {ε' : ZMod n} (hε : (ε : ZMod n) = ε')
    {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + degree ω c (q A) = e₁ i + ε) :
    IsLaurentKernel (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n))
      (fun p : Σ _ : ι₀, PeriodGroup ω c ↦ (e₀ p.1 : ZMod n)) ε'
      (mapKernelOfMatrix (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c)
        (fun _ ↦ 0) (fun _ ↦ 0) (X.map (coefficientComparison q hq))) := by
  have h := isLaurentKernel_mapKernelOfMatrix_coefficientComparison q hq
    (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c) (fun _ ↦ 0) (fun _ ↦ 0) hker
    (d₁ := fun p ↦ e₁ p.1 - degree ω c p.2) (d₀ := fun p ↦ e₀ p.1 - degree ω c p.2)
    (fun i γ D ↦ by dsimp only; rw [vadd_eq_add, map_add]; ring)
    (fun k γ D ↦ by dsimp only; rw [vadd_eq_add, map_add]; ring)
    fun i k A hA ↦ by dsimp only; rw [map_zero, sub_zero, sub_zero]; exact hX i k A hA
  -- Read the integer degrees modulo `n`, where every degree `2 c₁(γ)` vanishes.
  simpa only [sub_eq_add_neg, ← AddMonoidHom.neg_apply,
    intCast_add_eq_of_dvd (c := -degree ω c) fun g ↦ (hn g).neg_right] using h.intCast hε

/-- A homotopy identity {lean}`X * Y - 1 = Z * W + W * Z` of matrices over the Floer Novikov ring
gives the corresponding identity of their kernels on the trivially capped generators. -/
private theorem kernelComp_sub_ite_eq_of_mul_sub_one {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq (PeriodGroup ω c)] {X : Matrix ι ι' (NovikovRing R ω c)}
    {Y : Matrix ι' ι (NovikovRing R ω c)} {Z W : Matrix ι ι (NovikovRing R ω c)}
    (h : X * Y - 1 = Z * W + W * Z) (p p' : Σ _ : ι, PeriodGroup ω c) :
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) X)
        (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Y) p p' -
          (if p = p' then 1 else 0) =
      kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) W)
          (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Z) p p' +
        kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) Z)
          (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0) W) p p' := by
  have e := congrFun (congrFun (congrArg
    (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)) h) p) p'
  rw [mapKernelOfMatrix_sub, mapKernelOfMatrix_add, mapKernelOfMatrix_one] at e
  rw [kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix, kernelComp_mapKernelOfMatrix,
    add_comm]
  simpa only [Pi.sub_apply, Pi.add_apply] using e

/-- The Laurent extension of a matrix is the kernel of its matrix of constant series over the Floer
Novikov ring, on the trivially capped generators. -/
private theorem laurentKernelOfMatrix_eq_mapKernelOfMatrix_algebraMap {ι : Type*}
    [DecidableEq (PeriodGroup ω c)] (M : Matrix ι ι R) :
    laurentKernelOfMatrix M = mapKernelOfMatrix (fun _ : ι ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
      (M.map (algebraMap R (NovikovRing R ω c))) := by
  refine (laurentKernelOfMatrix_eq_mapKernelOfMatrix (N := -area ω c) M).trans
    (congrArg _ (Matrix.ext fun i k ↦ ?_))
  simp only [Matrix.of_apply, Matrix.map_apply, NovikovSeries.algebraMap_self_apply]

include hn hker in
/-- Homogeneous counts of index $`0` between trivially capped generators are Laurent kernels of
degree $`0` for the degrees modulo {lean}`n`. -/
theorem isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero
    {ι₁ ι₀ : Type*} [Finite ι₀] {e₁ : ι₁ → ℤ} {e₀ : ι₀ → ℤ}
    {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + degree ω c (q A) = e₁ i) :
    IsLaurentKernel (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n))
      (fun p : Σ _ : ι₀, PeriodGroup ω c ↦ (e₀ p.1 : ZMod n)) 0
      (mapKernelOfMatrix (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c)
        (fun _ ↦ 0) (fun _ ↦ 0) (X.map (coefficientComparison q hq))) :=
  isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_zero
    fun i k A hA ↦ by rw [add_zero]; exact hX i k A hA

include hn hker in
/-- Homogeneous counts of homotopies between trivially capped generators are Laurent kernels of
degree $`-1` for the degrees modulo {lean}`n`. -/
private theorem isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one
    {ι₁ ι₀ : Type*} [Finite ι₀] {e₁ : ι₁ → ℤ} {e₀ : ι₀ → ℤ}
    {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + 1 + degree ω c (q A) = e₁ i) :
    IsLaurentKernel (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n))
      (fun p : Σ _ : ι₀, PeriodGroup ω c ↦ (e₀ p.1 : ZMod n)) (-1)
      (mapKernelOfMatrix (P₁ := fun _ ↦ PeriodGroup ω c) (P₀ := fun _ ↦ PeriodGroup ω c)
        (fun _ ↦ 0) (fun _ ↦ 0) (X.map (coefficientComparison q hq))) :=
  isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker (ε := -1)
    (by simp) fun i k A hA ↦ by linarith [hX i k A hA]

/-- The kernel of the Floer image of counts {lean}`D` with $`D \cdot D = 0` composes with itself to
zero on the trivially capped generators. -/
theorem kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero {ι : Type*}
    [Fintype ι] {D : Matrix ι ι (NovikovSeries R G ωG)} (hDD : D * D = 0)
    (p p' : Σ _ : ι, PeriodGroup ω c) :
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (D.map (coefficientComparison q hq)))
      (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (D.map (coefficientComparison q hq))) p p' = 0 := by
  rw [kernelComp_mapKernelOfMatrix, gradedMatrix_map_mul_map_eq_zero hDD _]; simp

/-- Counts {lean}`Ψ` intertwining the Floer counts {lean}`D` with the Morse matrix {lean}`M` give
kernels intertwining the Floer kernel with the Laurent extension of {lean}`M`. -/
theorem kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix
    {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι] [DecidableEq (PeriodGroup ω c)] {M : Matrix ι ι R}
    {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)} {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)}
    (hΨD : D * Ψ = Ψ * M.map (algebraMap R _)) (p : Σ _ : ι₁, PeriodGroup ω c)
    (p' : Σ _ : ι, PeriodGroup ω c) :
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (D.map (coefficientComparison q hq)))
      (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Ψ.map (coefficientComparison q hq))) p p' =
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Ψ.map (coefficientComparison q hq))) (laurentKernelOfMatrix M) p p' := by
  rw [laurentKernelOfMatrix_eq_mapKernelOfMatrix_algebraMap, kernelComp_mapKernelOfMatrix,
    kernelComp_mapKernelOfMatrix, map_coefficientComparison_mul_eq_mul_algebraMap q hq hΨD]

/-- Counts {lean}`Φ` intertwining the Morse matrix {lean}`M` with the Floer counts {lean}`D` give
kernels intertwining the Laurent extension of {lean}`M` with the Floer kernel. -/
theorem kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison
    {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι] [DecidableEq (PeriodGroup ω c)] {M : Matrix ι ι R}
    {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)} {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)}
    (hΦD : M.map (algebraMap R _) * Φ = Φ * D) (p : Σ _ : ι, PeriodGroup ω c)
    (p' : Σ _ : ι₁, PeriodGroup ω c) :
    kernelComp (laurentKernelOfMatrix M)
      (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Φ.map (coefficientComparison q hq))) p p' =
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Φ.map (coefficientComparison q hq)))
      (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (D.map (coefficientComparison q hq))) p p' := by
  rw [laurentKernelOfMatrix_eq_mapKernelOfMatrix_algebraMap, kernelComp_mapKernelOfMatrix,
    kernelComp_mapKernelOfMatrix, algebraMap_mul_map_coefficientComparison_eq q hq hΦD]

/-- A homotopy identity $`\Phi \Psi - 1 = M K + K M` with the Morse matrix {lean}`M` gives the
corresponding identity of kernels with the Laurent extension of {lean}`M`. -/
private theorem kernelComp_sub_ite_eq_laurentKernelOfMatrix {ι₁ ι : Type*} [Fintype ι₁]
    [Fintype ι] [DecidableEq ι] [DecidableEq (PeriodGroup ω c)] {M : Matrix ι ι R}
    {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)} {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)}
    {K : Matrix ι ι (NovikovSeries R G ωG)}
    (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap R _) * K + K * M.map (algebraMap R _))
    (p p' : Σ _ : ι, PeriodGroup ω c) :
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Φ.map (coefficientComparison q hq)))
      (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (Ψ.map (coefficientComparison q hq))) p p' - (if p = p' then 1 else 0) =
    kernelComp (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
        (K.map (coefficientComparison q hq))) (laurentKernelOfMatrix M) p p' +
      kernelComp (laurentKernelOfMatrix M)
        (mapKernelOfMatrix (fun _ ↦ (0 : PeriodGroup ω c)) (fun _ ↦ 0)
          (K.map (coefficientComparison q hq))) p p' := by
  rw [laurentKernelOfMatrix_eq_mapKernelOfMatrix_algebraMap]
  exact kernelComp_sub_ite_eq_of_mul_sub_one
    (map_coefficientComparison_mul_sub_one_algebraMap q hq hΦΨ) p p'

variable {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁] [DecidableEq ι]
  {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι R} (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1)
  (hMM : M * M = 0) {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)} {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)}
  {K : Matrix ι ι (NovikovSeries R G ωG)} {K' : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
  (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
  (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
  (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
  (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
  (hDD : D * D = 0) (hΦD : M.map (algebraMap R _) * Φ = Φ * D)
  (hΨD : D * Ψ = Ψ * M.map (algebraMap R _))
  (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap R _) * K + K * M.map (algebraMap R _))
  (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D)

omit [DecidableEq ι₁] in
include hq hn hker hD hDD in
/-- *The cyclic Floer complex graded modulo {lean}`n`.* On a target with
$`\ker c_1 \le \ker \omega`, the counts {lean}`D` of rigid Floer cylinders between finitely many
orbits, with reference caps of cochain degrees {lean}`e₁`, have a finite Laurent kernel on the
capped generators
({name}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast`). Its
specialization $`t \mapsto 1` ({name}`TauCeti.NovikovModule.cyclicComplex`) is a complex of free
{lean}`R`-modules with one generator for each orbit, graded by the residues $`e_1 i` modulo any
{lean}`n` dividing every degree $`2 c_1(\gamma)`: this is the finite cyclic Floer complex graded
modulo $`2 N_C` for $`n = 2 N_C`
({name}`TauCeti.Floer.PeriodGroup.two_mul_minChernNumber_dvd_degree`), and the integer-graded
complex for $`n = 0` when the first Chern number vanishes. -/
def cyclicFloerComplex : HomologicalComplex (ModuleCat.{max u v} R) (ComplexShape.up (ZMod n)) :=
  cyclicComplex R (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n)) (fun _ _ _ ↦ rfl)
    (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (D.map (coefficientComparison q hq)))
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)

omit [DecidableEq ι₁] in
/-- The cyclic Floer complex is the cyclic complex of the kernel of the Floer image of the counts,
with the degrees {lean}`e₁` read modulo {lean}`n`. -/
theorem cyclicFloerComplex_def :
    cyclicFloerComplex q hq hn hker hD hDD =
      cyclicComplex R (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n)) (fun _ _ _ ↦ rfl)
        (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (D.map (coefficientComparison q hq)))
        (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one
          hD)
        (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD) :=
  (rfl)

include hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- *The cyclic PSS equivalence on a positively monotone target.* On a target with
$`\ker c_1 \le \ker \omega`, class-indexed counts of Floer cylinders {lean}`D`, of PSS maps
{lean}`Φ` and {lean}`Ψ` between the orbits and the critical points of a Morse complex {lean}`M` over
a commutative ring {lean}`R`, and of homotopies {lean}`K` and {lean}`K'` between their composites
and the identities, satisfying the index conditions relative to the reference caps and the
identities given by the ends of one-dimensional moduli spaces, give a chain homotopy equivalence
from the cyclic Floer complex graded modulo {lean}`n` to the Morse complex with its degrees read
modulo {lean}`n`, for any {lean}`n` dividing every degree $`2 c_1(\gamma)`, such as $`n = 2 N_C`. It
is the specialization $`t \mapsto 1` of the finite Laurent PSS equivalence between the Floer kernel
and $`M \otimes_R R[\Gamma]` ({name}`TauCeti.NovikovModule.cyclicComplexHomotopyEquiv`), followed by
the identification of the cyclic complex of $`M \otimes_R R[\Gamma]` with {lean}`M` graded modulo
{lean}`n` ({name}`TauCeti.NovikovModule.cyclicComplexLaurentKernelOfMatrixIso`). -/
def cyclicPSSHomotopyEquiv :
    HomotopyEquiv (cyclicFloerComplex q hq hn hker hD hDD)
      (gradedMatrixComplex (fun i ↦ (e i : ZMod n)) M (gradedMatrix_degree_intCast hM) hMM) := by
  classical
  exact (cyclicComplexHomotopyEquiv
      (hd₀ := apply_vadd_of_intCast (H := PeriodGroup ω c) (d := fun p ↦ (e p.1 : ZMod n))
        fun _ ↦ rfl)
      (hδ₀ := isLaurentKernel_laurentKernelOfMatrix_of_intCast hM fun _ ↦ rfl)
      (hδδ₀ := kernelComp_laurentKernelOfMatrix_self_eq_zero hMM) _ _ _ _
      (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΨ)
      (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΦ)
      (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK')
      (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK)
      (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD)
      (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD)
      (kernelComp_sub_ite_eq_of_mul_sub_one (map_coefficientComparison_mul_sub_one q hq hΨΦ))
      (kernelComp_sub_ite_eq_laurentKernelOfMatrix q hq hΦΨ)).trans
    (HomotopyEquiv.ofIso (cyclicComplexLaurentKernelOfMatrixIso R hM (fun _ ↦ rfl) hMM))

include hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- *The cyclic Floer homology of a positively monotone target.* Under the hypotheses of
{name}`TauCeti.Floer.cyclicPSSHomotopyEquiv`, if the degrees of the critical points lie in
$`[a, b]`, the homology of the cyclic Floer complex graded modulo {lean}`n` in residue {lean}`r` is
the direct sum of the Morse homology in the degrees of $`[a, b]` congruent to {lean}`r`:
$`HF^{\mathrm{cyc}}_r \cong \bigoplus_{j \equiv r} H^j(M)`, over any commutative ring {lean}`R`. For
$`n = 2 N_C` this is the cyclic PSS isomorphism graded modulo twice the minimal Chern number. -/
def homologyCyclicFloerComplexIso (a b : ℤ) (ha : ∀ i, a ≤ e i) (hb : ∀ i, e i ≤ b)
    (r : ZMod n) :
    (cyclicFloerComplex q hq hn hker hD hDD).homology r ≅
      ⨁ fun j : ({j ∈ Finset.Icc a b | (j : ZMod n) = r} : Finset ℤ) ↦
        (gradedMatrixComplex e M hM hMM).homology j := by
  classical
  exact homologyCyclicComplexIsoOfLaurentEquiv hM hMM
    (d := fun p : Σ _ : ι, PeriodGroup ω c ↦ (e p.1 : ZMod n)) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΨ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΦ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK')
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD)
    (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD)
    (kernelComp_sub_ite_eq_of_mul_sub_one (map_coefficientComparison_mul_sub_one q hq hΨΦ))
    (kernelComp_sub_ite_eq_laurentKernelOfMatrix q hq hΦΨ) a b ha hb r

/-! ### The completed PSS equivalence over the Novikov ring -/

variable {F₁ : (Σ _ : ι₁, PeriodGroup ω c) → ℝ}
  (hF₁ : ∀ i γ (p : PeriodGroup ω c), F₁ ⟨i, γ +ᵥ p⟩ = F₁ ⟨i, p⟩ - (-area ω c) γ)

omit [DecidableEq ι₁] in
include hq hn hker hD hDD hF₁ in
/-- *The completed Floer complex graded modulo {lean}`n`.* On a target with
$`\ker c_1 \le \ker \omega`, the counts {lean}`D` of rigid Floer cylinders between finitely many
orbits, with reference caps of cochain degrees {lean}`e₁`, have a finite Laurent kernel on the
capped generators
({name}`TauCeti.Floer.isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast`). Its
extension to the completed combinations of capped generators
({name}`TauCeti.NovikovModule.novikovComplex`) is a complex of modules over the Floer Novikov ring
$`\Lambda_R`, graded by the residues $`e_1 i` modulo any {lean}`n` dividing every degree
$`2 c_1(\gamma)`, such as $`n = 2 N_C`
({name}`TauCeti.Floer.PeriodGroup.two_mul_minChernNumber_dvd_degree`). Its term of residue $`r` is
free over $`\Lambda_R` on the orbits of residue $`r`. The potential {lean}`F₁` on the capped
generators, such as the action functional, raised by the area of a recapping, defines the filtration
of the completion, which the differential shifts by a bounded amount
({name}`TauCeti.NovikovModule.IsLaurentKernel.exists_novikovMap_mem_potentialFiltration`). -/
@[expose] def novikovFloerComplex : CochainComplex (ModuleCat (NovikovRing R ω c)) (ZMod n) :=
  novikovComplex R hF₁
    (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n)) (fun _ _ _ ↦ rfl)
    (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (D.map (coefficientComparison q hq)))
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)

omit [DecidableEq ι₁] in
/-- The completed Floer complex is the Novikov complex of the kernel of the Floer image of the
counts, with the degrees {lean}`e₁` read modulo {lean}`n`. -/
theorem novikovFloerComplex_def :
    novikovFloerComplex q hq hn hker hD hDD hF₁ =
      novikovComplex R hF₁
        (fun p : Σ _ : ι₁, PeriodGroup ω c ↦ (e₁ p.1 : ZMod n)) (fun _ _ _ ↦ rfl)
        (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (D.map (coefficientComparison q hq)))
        (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one
          hD)
        (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD) :=
  (rfl)

/-- *Cap-change compatibility of the completed Floer complex.* Choose a reference cap
$`\langle i, g i\rangle` over each orbit {lean}`i`. In the bases of these reference caps
({name}`TauCeti.NovikovModule.novikovComplexBasis`), the entry of the differential of the completed
Floer complex from residue {lean}`a` to residue $`a + 1`, in the column of the orbit {lean}`i` and
the row of the orbit {lean}`k`, is the Floer image of the counts {lean}`D i k` multiplied by the
monomial $`e^{g i - g k}`. So the matrix of the differential is the transpose of the matrix of the
Floer images of the counts, conjugated by the diagonal matrix of the monomials $`e^{g i}`; for
$`g = 0` it is that transpose itself. -/
theorem toMatrix_novikovFloerComplex_d (g : ι₁ → PeriodGroup ω c)
    {a b : ZMod n} (h : a + 1 = b) (k i) :
    LinearMap.toMatrix (novikovComplexBasis R hF₁ _ _ _ _ _ g a)
        (novikovComplexBasis R hF₁ _ _ _ _ _ g b)
        ((novikovFloerComplex q hq hn hker hD hDD hF₁).d a b).hom k i =
      NovikovSeries.single (g i - g k) 1 * coefficientComparison q hq (D i k) := by
  -- The completed Floer complex is a Novikov complex (`novikovFloerComplex_def`).
  refine (toMatrix_novikovComplex_d g h k i).trans ?_
  ext x
  simp only [coordinates_coeff, mapKernelOfMatrix_apply, Matrix.map_apply,
    NovikovSeries.coeff_single_mul, one_mul, vadd_eq_add, vsub_eq_sub, sub_zero]
  congr 1
  abel

include hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- *The completed PSS equivalence on a positively monotone target.* On a target with
$`\ker c_1 \le \ker \omega`, class-indexed counts of Floer cylinders {lean}`D`, of PSS maps
{lean}`Φ` and {lean}`Ψ` between the orbits and the critical points of a Morse complex {lean}`M` over
a commutative ring {lean}`R`, and of homotopies {lean}`K` and {lean}`K'` between their composites
and the identities, satisfying the index conditions relative to the reference caps and the
identities given by the ends of one-dimensional moduli spaces, give a chain homotopy equivalence
over the Floer Novikov ring $`\Lambda_R` from the completed Floer complex graded modulo {lean}`n` to
the base change $`M \otimes_R \Lambda_R` of the Morse complex with its degrees read modulo
{lean}`n`, for any {lean}`n` dividing every degree $`2 c_1(\gamma)`, such as $`n = 2 N_C`.

It is the extension to the completion of the finite Laurent PSS equivalence between the Floer kernel
and $`M \otimes_R R[\Gamma]`, with its two homotopies
({name}`TauCeti.NovikovModule.novikovComplexHomotopyEquivOfLaurentEquiv`), through the Novikov
complex of $`M \otimes_R R[\Gamma]` filtered by the area
$`\langle i, \gamma\rangle \mapsto \omega(\gamma)` of its generators; the maps of these Laurent
kernels shift the potential filtrations by bounded amounts
({name}`TauCeti.NovikovModule.IsLaurentKernel.exists_novikovMap_mem_potentialFiltration`). Unlike
the cyclic PSS equivalence {name}`TauCeti.Floer.cyclicPSSHomotopyEquiv`, it involves no
specialization $`t \mapsto 1`, which does not extend to $`\Lambda_R`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Laurent")}`TauCeti.Floer.NovikovRing.comp_ofLaurentPolynomial_ne_eval₂_one`).
Its maps are described by {forward}`TauCeti.Floer.novikovPSSHomotopyEquiv_hom` and
{forward}`TauCeti.Floer.novikovPSSHomotopyEquiv_inv`. -/
def novikovPSSHomotopyEquiv :
    HomotopyEquiv (novikovFloerComplex q hq hn hker hD hDD hF₁)
      (gradedMatrixComplex (fun i ↦ (e i : ZMod n)) (M.map (algebraMap R (NovikovRing R ω c)))
        (gradedMatrix_degree_intCast (gradedMatrix_degree_map hM (map_zero _)))
        (gradedMatrix_map_mul_map_eq_zero hMM _)) := by
  classical
  exact novikovComplexHomotopyEquivOfLaurentEquiv hM
    (d := fun p : Σ _ : ι, PeriodGroup ω c ↦ (e p.1 : ZMod n)) (fun _ ↦ rfl) hMM
    (F := fun p ↦ area ω c p.2) (fun _ _ _ ↦ by simp [add_comm]) hF₁ (fun _ _ _ ↦ rfl)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΨ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΦ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK')
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD)
    (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD)
    (kernelComp_sub_ite_eq_of_mul_sub_one (map_coefficientComparison_mul_sub_one q hq hΨΦ))
    (kernelComp_sub_ite_eq_laurentKernelOfMatrix q hq hΦΨ)

open CategoryTheory in
open scoped Classical in
/-- The map of {name}`TauCeti.Floer.novikovPSSHomotopyEquiv` is the chain map of the kernel of the
Floer image of the counts {lean}`Ψ`, from the orbits to the critical points, followed by the
identification {name}`TauCeti.NovikovModule.novikovComplexLaurentKernelOfMatrixIso` of the Novikov
complex of $`M \otimes_R R[\Gamma]`, filtered by the area, with $`M \otimes_R \Lambda_R`. -/
theorem novikovPSSHomotopyEquiv_hom :
    (novikovPSSHomotopyEquiv q hq hn hker hM hMM hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ hF₁).hom =
      novikovComplexHom (hF₁ := hF₁) (hd₁ := fun _ _ _ ↦ rfl)
          (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (Ψ.map (coefficientComparison q hq)))
          (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΨ)
          (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD) ≫
        (novikovComplexLaurentKernelOfMatrixIso R hM (fun _ ↦ rfl) hMM
          (F := fun p : Σ _ : ι, PeriodGroup ω c ↦ area ω c p.2)
          (fun _ _ _ ↦ by simp [add_comm])).hom :=
  novikovComplexHomotopyEquivOfLaurentEquiv_hom ..

open CategoryTheory in
open scoped Classical in
/-- The inverse map of {name}`TauCeti.Floer.novikovPSSHomotopyEquiv` is the inverse of the
identification {name}`TauCeti.NovikovModule.novikovComplexLaurentKernelOfMatrixIso` followed by the
chain map of the kernel of the Floer image of the counts {lean}`Φ`, from the critical points to the
orbits. -/
theorem novikovPSSHomotopyEquiv_inv :
    (novikovPSSHomotopyEquiv q hq hn hker hM hMM hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ hF₁).inv =
      (novikovComplexLaurentKernelOfMatrixIso R hM (fun _ ↦ rfl) hMM
          (F := fun p : Σ _ : ι, PeriodGroup ω c ↦ area ω c p.2)
          (fun _ _ _ ↦ by simp [add_comm])).inv ≫
        novikovComplexHom (hF₀ := hF₁) (hd₀ := fun _ _ _ ↦ rfl)
          (mapKernelOfMatrix (fun _ ↦ 0) (fun _ ↦ 0) (Φ.map (coefficientComparison q hq)))
          (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΦ)
          (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD) :=
  novikovComplexHomotopyEquivOfLaurentEquiv_inv ..

include hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ in
/-- *The completed Floer homology of a positively monotone target.* Under the hypotheses of
{name}`TauCeti.Floer.novikovPSSHomotopyEquiv`, if the degrees of the critical points lie in
$`[a, b]`, the homology of the completed Floer complex graded modulo {lean}`n` in residue {lean}`r`
is the direct sum of the homology of the Morse complex over the Floer Novikov ring $`\Lambda_R` in
the degrees of $`[a, b]` congruent to {lean}`r`:
$`HF_r \cong \bigoplus_{j \equiv r} H^j(M \otimes_R \Lambda_R)`, over any commutative ring
{lean}`R`. No base change of homology from {lean}`R` to $`\Lambda_R` is asserted.
-/
def homologyNovikovFloerComplexIso (a b : ℤ) (ha : ∀ i, a ≤ e i) (hb : ∀ i, e i ≤ b)
    (r : ZMod n) :
    (novikovFloerComplex q hq hn hker hD hDD hF₁).homology r ≅
      ⨁ fun j : ({j ∈ Finset.Icc a b | (j : ZMod n) = r} : Finset ℤ) ↦
        (gradedMatrixComplex e (M.map (algebraMap R (NovikovRing R ω c)))
          (gradedMatrix_degree_map hM (map_zero _))
          (gradedMatrix_map_mul_map_eq_zero hMM _)).homology j := by
  classical
  exact homologyNovikovComplexIsoOfLaurentEquiv hM
    (d := fun p : Σ _ : ι, PeriodGroup ω c ↦ (e p.1 : ZMod n)) (fun _ ↦ rfl) hMM
    (F := fun p ↦ area ω c p.2) (fun _ _ _ ↦ by simp [add_comm]) hF₁ (fun _ _ _ ↦ rfl)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq hn hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΨ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq hn hker hΦ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK')
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq hn hker hK)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD)
    (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD)
    (kernelComp_sub_ite_eq_of_mul_sub_one (map_coefficientComparison_mul_sub_one q hq hΨΦ))
    (kernelComp_sub_ite_eq_laurentKernelOfMatrix q hq hΦΨ) a b ha hb r

end Cyclic

section Field

variable {𝕜 : Type*} [Field 𝕜] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁]
  [DecidableEq ι] {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι 𝕜}
  (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1) (hMM : M * M = 0)
  {D : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)} {Φ : Matrix ι ι₁ (NovikovSeries 𝕜 G ωG)}
  {Ψ : Matrix ι₁ ι (NovikovSeries 𝕜 G ωG)} {K : Matrix ι ι (NovikovSeries 𝕜 G ωG)}
  {K' : Matrix ι₁ ι₁ (NovikovSeries 𝕜 G ωG)}

include hq in
/-- *The chain-rank bound on a positively monotone target.* On a target where every spherical class
with vanishing first Chern number has vanishing area, if the class-indexed counts of Floer cylinders
on finitely many orbits, of PSS maps to and from a Morse complex {lean}`M` over a field {lean}`𝕜`
and of the homotopies between their composites and the identities satisfy the index conditions and
the identities of their moduli spaces, then there are at least as many orbits as the total dimension
of the Morse homology over {lean}`𝕜`, summed over any range $`[a, b]` of degrees containing the
degrees of the critical points. -/
theorem sum_finrank_homology_le_card_of_ker_le (hker : c.ker ≤ ω.ker)
    (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
    (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
    (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
    (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
    (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
    (hDD : D * D = 0) (hΦD : M.map (algebraMap 𝕜 _) * Φ = Φ * D)
    (hΨD : D * Ψ = Ψ * M.map (algebraMap 𝕜 _))
    (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap 𝕜 _) * K + K * M.map (algebraMap 𝕜 _))
    (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D) (a b : ℤ) (ha : ∀ i, a ≤ e i) (hb : ∀ i, e i ≤ b) :
    ∑ j ∈ Finset.Icc a b, Module.finrank 𝕜 ((gradedMatrixComplex e M hM hMM).homology j) ≤
      Fintype.card ι₁ := by
  classical
  -- Degrees are even, so the cochain degrees of the capped generators are well defined modulo `2`.
  have h2 : ∀ γ, ((2 : ℕ) : ℤ) ∣ degree ω c γ := fun γ ↦ by
    exact_mod_cast (even_degree ω c γ).two_dvd
  exact sum_finrank_homology_le_card_of_laurentEquiv hM hMM
    (d := fun p : Σ _ : ι, PeriodGroup ω c ↦ (e p.1 : ZMod 2)) (fun _ ↦ rfl) a b ha hb
    (fun _ _ _ ↦ rfl)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast q hq h2 hker Int.cast_one hD)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_self_eq_zero q hq hDD)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq h2 hker hΨ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_zero q hq h2 hker hΦ)
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq h2 hker hK')
    (isLaurentKernel_mapKernelOfMatrix_coefficientComparison_intCast_neg_one q hq h2 hker hK)
    (kernelComp_mapKernelOfMatrix_coefficientComparison_laurentKernelOfMatrix q hq hΨD)
    (kernelComp_laurentKernelOfMatrix_mapKernelOfMatrix_coefficientComparison q hq hΦD)
    (kernelComp_sub_ite_eq_of_mul_sub_one (map_coefficientComparison_mul_sub_one q hq hΨΦ))
    (kernelComp_sub_ite_eq_laurentKernelOfMatrix q hq hΦΨ)

end Field

end TauCeti.Floer
