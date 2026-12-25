/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.BoxTypeDA
public import TauCeti.LowDimTopology.Bordered.Grading.IntegerLift
public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer lifts of the gradings of type $`DA` bimodules

The bordered algebras $`A` and $`B` of Lipshitz, Ozsváth and Thurston are graded by nonabelian
groups $`G_A` and $`G_B` with distinguished central elements, and a type $`DA` bimodule $`{}^B P_A`
by a set $`U` carrying a left action of $`G_B` and a right action of $`G_A`, written as a left
action of $`G_A^{mop}` ({name}`TauCeti.TypeDAStructure.IsGraded`, with $`l = \lambda^{-1} \in G_B`
the degree of the differentials). An *integer lift* of such a grading consists of homomorphisms
$`\varphi_A : G_A \to \mathbb{Z}` and $`\varphi_B : G_B \to \mathbb{Z}` with $`\varphi_B(l) = 1`,
together with a map $`\psi : U \to \mathbb{Z}` compatible with both actions,
$`\psi(h \cdot u) = \psi(u) - \varphi_B(h)` and $`\psi(u \cdot g) = \psi(u) - \varphi_A(g)`. As for
type $`D` structures ({module}`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`), the generator
$`y` then sits in cohomological degree $`-\psi(gr y)`, and the lifted gradings of the algebras are
the coarsenings along $`\varphi_A` and $`\varphi_B` ({name}`TauCeti.coarsenGrading`). This file
proves the lifted degrees of the operations of graded type $`DA` bimodules $`P` and of the
coefficients of their box tensor products $`P \boxtimes N` with type $`D` structures, and constructs
the $`\mathbb{Z}`-graded $`A_\infty` module structure on the box tensor product $`M \boxtimes P`
with an $`A_\infty` module, as for the integer lifts of the type $`A`, $`AA` and $`D` gradings
({module}`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`,
{module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeAA.IntegerLift`,
{module}`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`).

* *Lifted degrees of the coefficients.* A homogeneous family of degree $`c`
  ({name}`TauCeti.IsHomogeneousFamily`), standing for maps
  $`\varphi^1_{n+1} : Z \otimes A^{\otimes n} \to B \otimes Z'`, has its entry from $`y` to $`y'` at
  inputs of lifted degrees $`e_1, \ldots, e_n` in the lifted degree
  $`\psi(gr' y') - \psi(gr y) + e_1 + \cdots + e_n + \varphi_B(c) - n`
  ({forward}`TauCeti.IsHomogeneousFamily.coeff_mem_coarsenGrading`). For the operations of a graded
  bimodule, $`c = l`, so $`\delta^1_{n+1}` has cohomological degree $`1 - n`
  ({forward}`TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`), the degree of the
  operations of an $`A_\infty` bimodule; for morphisms ($`c = 1`) and homotopies ($`c = l^{-1}`) the
  shift is $`0` and $`-1`.
* *The box tensor product $`P \boxtimes N`.* For an integer lift $`\psi_T` of the grading of a type
  $`D` structure $`N` over $`A`, the integer $`\psi(u) + \psi_T(t)` descends to the balanced product
  $`U \times_{G_A} T` grading $`P \boxtimes N`, and the coefficients of $`P \boxtimes N` have the
  lifted degrees of a graded type $`D` structure over $`B`
  ({forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_coarsenGrading`), so the
  $`\mathbb{Z}`-cochain specialization {name}`TauCeti.TypeDStructure.boxCochainComplex` applies to
  it.
* *The box tensor product $`M \boxtimes P`.* Let $`M` be an $`A_\infty` right module over $`B`
  graded by $`Mg` over a $`G_B`-set $`S`, with integer lift $`\psi_S`,
  $`\psi_S(h \cdot s) = \psi_S(s) - \varphi_B(h)`. Its row vectors $`f : Y \to M`, standing for
  $`\sum_y f(y) \otimes y`, have total degree $`k` for the twisted total grading
  {name}`TauCeti.twistedTotalGrading` of the lifted grading of $`M` and the integers $`\psi(gr y)`,
  when every $`f(y)` has lifted degree $`k + \psi(gr y)`. Along a map $`\pi : S \to U \to V` with
  $`\psi_V(\pi(s, u)) = \psi_S(s) - \psi(u)`, this is the coarsening along $`\psi_V` of the grading
  of row vectors along $`\pi` ({name}`TauCeti.coarsenGrading_boxGradedPartAlong`, in
  {module}`TauCeti.LowDimTopology.Bordered.Grading.IntegerLift`). So the graded $`A_\infty` module
  $`M \boxtimes P` over $`A` ({name}`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`) is integer
  graded by the twisted total grading
  ({forward}`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule`); for the balanced product
  $`S \times_{G_B} U`, the integer $`\psi_V` is induced by the lifts of $`M` and $`P`
  ({forward}`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`).
* *The $`\mathbb{Z}`-cochain specialization.* Over a ring of characteristic two, when the grading of
  a nonunital DG algebra structure on $`A` is contained in the lifted grading of $`A` and the
  grading of $`M` is an internal direct sum, $`M \boxtimes P` is a $`\mathbb{Z}`-graded right
  $`A_\infty` module of the general theory
  ({forward}`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule`), with the operations
  of $`M \boxtimes P` and the twisted total grading. Forgetting its grading gives back
  $`M \boxtimes P`
  ({forward (full := TauCeti.TypeDAStructure.IsGraded.toUngradedAInfinityRightModule_typeABoxToAInfinityRightModule)}`toUngradedAInfinityRightModule_typeABoxToAInfinityRightModule`,
  in the namespace {name}`TauCeti.TypeDAStructure.IsGraded`): the specialization commutes with
  forgetting the grading.

## Main definitions

* {forward}`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule`: in characteristic two,
  the box tensor product $`M \boxtimes P` of graded structures with integer lifts, as a
  $`\mathbb{Z}`-graded right $`A_\infty` module.

## Main results

* {forward}`TauCeti.IsHomogeneousFamily.coeff_mem_coarsenGrading` and
  {forward}`TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`: the lifted degrees of the
  entries of homogeneous families and of the operations of graded type $`DA` bimodules.
* {forward}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_coarsenGrading`: the lifted degrees of the
  coefficients of $`P \boxtimes N`.
* {forward}`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule` and
  {forward}`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`:
  $`M \boxtimes P` is integer graded by the twisted total grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bimodules in bordered Heegaard Floer homology_,
  Geom. Topol. *19* (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of type $`DA` bimodules and of their box tensor products).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings by a group with a distinguished central element) and §3.3 (the grading group of the
  bordered algebras and its central element $`\lambda`).
-/

public section

open MulOpposite

namespace TauCeti

/-! ### Lifted degrees of homogeneous families -/

section Coefficients

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U] {Z Z' : Type*}
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (Matrix Z Z' B)}
  {gr : Z → U} {gr' : Z' → U} {l c : GB}

/-- *The lifted degrees of the entries of a homogeneous family.* Let
$`\varphi_A : G_A \to \mathbb{Z}` and $`\varphi_B : G_B \to \mathbb{Z}` be homomorphisms with
$`\varphi_B(l) = 1`, and $`\psi : U \to \mathbb{Z}` a map with
$`\psi(h \cdot u) = \psi(u) - \varphi_B(h)` and $`\psi(u \cdot g) = \psi(u) - \varphi_A(g)`. For
inputs $`a_i` of lifted degrees $`e_i`, the entry from {lean}`y` to {lean}`y'` of the matrix
$`\varphi_n(a_1, \ldots, a_n)` of a family homogeneous of degree {lean}`c` has lifted degree
$`\psi(gr' y') - \psi(gr y) + e_1 + \cdots + e_n + \varphi_B(c) - n`. -/
theorem IsHomogeneousFamily.coeff_mem_coarsenGrading (hφ : IsHomogeneousFamily φ Ag Bg gr gr' l c)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ}
    (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) {n : ℕ} {e : Fin n → ℤ}
    {a : Fin n → A} (ha : ∀ i, a i ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e i)) (y : Z)
    (y' : Z') :
    φ n a y y' ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr' y') - ψ (gr y) + ∑ i, e i + (φB c).toAdd - n) := by
  -- By multilinearity it suffices to treat homogeneous inputs `a' i ∈ Ag (g i)`.
  refine ((Matrix.entryLinearMap R B y y').compMultilinearMap
    (φ n)).map_mem_of_mem_coarsenGrading ha fun g a' hg ha' ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, Matrix.entryLinearMap_apply]
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φB hψB (hφ.coeff_mem ha') y y'
  rw [hψA] at h
  convert h using 2
  simp [hl, map_list_prod, List.prod_ofFn, toAdd_prod, ← hg]
  ring

namespace TypeDAStructure.IsGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  {P : TypeDAStructure dA dB ιB Y} {gr : Y → U}

/-- *The lifted degrees of the operations of a graded type $`DA` bimodule.* For an integer lift
$`\varphi_A`, $`\varphi_B`, {lean}`ψ` of the grading of {lean}`P`, with $`\varphi_B(l) = 1`,
$`\psi(h \cdot u) = \psi(u) - \varphi_B(h)` and $`\psi(u \cdot g) = \psi(u) - \varphi_A(g)`, the
coefficient from {lean}`y` to {lean}`y'` of $`\delta^1_{n+1}(y, a_1, \ldots, a_n)`, for inputs of
lifted degrees $`e_i`, has lifted degree $`\psi(gr y') - \psi(gr y) + e_1 + \cdots + e_n + 1 - n`:
the operation $`\delta^1_{n+1}` has cohomological degree $`1 - n`, the generator {lean}`y` sitting
in degree $`-\psi(gr y)`. -/
theorem coeff_mem_coarsenGrading (hP : P.IsGraded Ag Bg gr l) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ} (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) {n : ℕ} {e : Fin n → ℤ}
    {a : Fin n → A} (ha : ∀ i, a i ∈ coarsenGrading Ag (fun g ↦ (φA g).toAdd) (e i)) (y y' : Y) :
    P.coeff n a y y' ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr y') - ψ (gr y) + ∑ i, e i + (1 - n)) := by
  have h := (isGraded_iff_isHomogeneousFamily.mp hP).coeff_mem_coarsenGrading φA φB hl hψB hψA
    ha y y'
  rwa [hl, toAdd_ofAdd, add_sub_assoc] at h

variable {KA : Type*} {ιA : KA → A} {X : Type*} [Fintype X] [DecidableEq X] {T : Type*}
  [MulAction GA T] [SMulCommClass GB GAᵐᵒᵖ U]

/-- *The lifted degrees of the coefficients of $`P \boxtimes N`.* Let $`\varphi_A`, $`\varphi_B`,
{lean}`ψ` be an integer lift of the grading of {lean}`P` as in
{name}`TauCeti.TypeDAStructure.IsGraded.coeff_mem_coarsenGrading`, with the actions on {lean}`U`
commuting and $`u \cdot l_A = l \cdot u`, and let $`\psi_T : T \to \mathbb{Z}` be an integer lift of
the grading {lean}`grN` of a type $`D` structure {lean}`N` over {lean}`A` whose structure map has
central degree $`l_A`, $`\psi_T(g \cdot t) = \psi_T(t) - \varphi_A(g)`. Then $`\psi(u) + \psi_T(t)`
descends to the balanced product $`U \times_{G_A} T` grading $`P \boxtimes N`
({name}`TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices_bisetProduct`), and the
coefficient of $`P \boxtimes N` from $`y \otimes x` to $`y' \otimes x'` has lifted degree
$`\psi(gr(y')) + \psi_T(\operatorname{grN}(x')) - (\psi(gr(y)) + \psi_T(\operatorname{grN}(x))) + 1`:
with these integers, $`P \boxtimes N` is an integer-graded type $`D` structure over {lean}`B`, to
which the $`\mathbb{Z}`-cochain specialization of {name}`TauCeti.TypeDStructure.boxCochainComplex`
applies. -/
theorem boxCoeff_mem_coarsenGrading (hP : P.IsGraded Ag Bg gr l) {N : TypeDStructure dA ιA X}
    {lA : Subgroup.center GA} {grN : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag grN grN lA)
    (hlU : ∀ u : U, op (lA : GA) • u = l • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) {ψ : U → ℤ} {ψT : T → ℤ} (hl : φB l = Multiplicative.ofAdd 1)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
    (hψT : ∀ (g : GA) (t : T), ψT (g • t) = ψT t - (φA g).toAdd) (p q : Y × X) :
    P.boxCoeff N p q ∈ coarsenGrading Bg (fun h ↦ (φB h).toAdd)
      (ψ (gr q.1) + ψT (grN q.2) - (ψ (gr p.1) + ψT (grN p.2)) + 1) := by
  -- The integer `ψ(u) + ψ_T(t)` is balanced: `ψ(u · g) + ψ_T(t) = ψ(u) + ψ_T(g • t)`.
  let ψV : BisetProduct GA U T → ℤ :=
    BisetProduct.lift (fun u t ↦ ψ u + ψT t) fun g u t ↦ by rw [hψA, hψT]; ring
  have hψV (h : GB) (v : BisetProduct GA U T) : ψV (h • v) = ψV v - (φB h).toAdd := by
    induction v using BisetProduct.ind with
    | h u t =>
      simp only [ψV, BisetProduct.smul_mk, BisetProduct.lift_mk, hψB]
      ring
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φB hψV
    (hP.boxCoeff_mem_homogeneousMatrices_bisetProduct hN hlU) p q
  simpa only [ψV, BisetProduct.lift_mk, hl, toAdd_ofAdd] using h

end TypeDAStructure.IsGraded

end Coefficients

/-! ### The box tensor product $`M \boxtimes P` -/

namespace TypeDAStructure.IsGraded

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {lA : GA} {lB : GB}
  {S : Type*} [MulAction GB S] {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M} {Mg : S → Submodule R M} [CharP R 2]

/-- *The box tensor product $`M \boxtimes P` is integer graded.* Let $`M \boxtimes P` be graded
along a map $`\pi : S \to U \to V` into a left $`G_A`-set as in
{name}`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`, let $`\varphi_A : G_A \to \mathbb{Z}` be a
homomorphism with $`\varphi_A(l_A) = 1`, and let $`\psi_S : S \to \mathbb{Z}`,
$`\psi : U \to \mathbb{Z}` and $`\psi_V : V \to \mathbb{Z}` satisfy
$`\psi_V(g \cdot v) = \psi_V(v) - \varphi_A(g)` and $`\psi_V(\pi s u) = \psi_S(s) - \psi(u)`. Then
the $`A_\infty` module $`M \boxtimes P` over {lean}`A` is integer graded by the lifted grading of
{lean}`A` and the twisted total grading of the row vectors, in which $`f` has degree $`k` when every
$`f(y)` lies in the sum of the pieces $`Mg(s)` with $`\psi_S(s) = k + \psi(gr y)`. -/
theorem isIntGraded_typeABoxModule {V : Type*} [MulAction GA V] {π : S → U → V}
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hπB : ∀ (h : GB) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπA : ∀ (g : GA) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lB • u) = lA⁻¹ • π s u) (φA : GA →* Multiplicative ℤ) (ψS : S → ℤ)
    (ψ : U → ℤ) {ψV : V → ℤ} (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψV : ∀ (g : GA) (v : V), ψV (g • v) = ψV v - (φA g).toAdd)
    (hπψ : ∀ s u, ψV (π s u) = ψS s - ψ u) :
    (P.typeABoxModule Mm hM).IsIntGraded (coarsenGrading Ag fun g ↦ (φA g).toAdd)
      (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)) := by
  rw [← coarsenGrading_boxGradedPartAlong gr ψS ψ hπψ]
  exact (hP.typeABoxModule hMm hM hπB hπA hπl).isIntGraded_coarsenGrading φA ψV hlA hψV

/-- *The box tensor product $`M \boxtimes P` is integer graded by integer lifts of {lean}`M` and
{lean}`P`.* Let the actions on {lean}`U` commute, with $`u \cdot l_A = l_B \cdot u`. Let
$`\varphi_A : G_A \to \mathbb{Z}` and $`\varphi_B : G_B \to \mathbb{Z}` be homomorphisms with
$`\varphi_A(l_A) = 1`, $`\psi_S : S \to \mathbb{Z}` an integer lift of the grading of {lean}`M`,
$`\psi_S(h \cdot s) = \psi_S(s) - \varphi_B(h)`, and $`\psi : U \to \mathbb{Z}` an integer lift of
the grading of {lean}`P`, $`\psi(h \cdot u) = \psi(u) - \varphi_B(h)` and
$`\psi(u \cdot g) = \psi(u) - \varphi_A(g)`. Then $`\psi_S(s) - \psi(u)` descends to the balanced
product $`S \times_{G_B} U` grading $`M \boxtimes P`
({name}`TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`), and $`M \boxtimes P` is
integer graded by the lifted grading of {lean}`A` and the twisted total grading of the row vectors.
-/
theorem isIntGraded_typeABoxModule_balancedProduct [SMulCommClass GB GAᵐᵒᵖ U]
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op lA • u = lB • u)
    (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd) :
    (P.typeABoxModule Mm hM).IsIntGraded (coarsenGrading Ag fun g ↦ (φA g).toAdd)
      (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)) := by
  -- The integer `ψ_S(s) - ψ(u)` is invariant under `(s, u) ↦ (h • s, h • u)`.
  let ψV : BalancedProduct GB S U → ℤ := Quotient.lift (fun p ↦ ψS p.1 - ψ p.2) <| by
    rintro _ ⟨s, u⟩ ⟨h, rfl⟩
    simp only [Prod.smul_mk, hψS, hψB]
    ring
  have hπψ (s : S) (u : U) : ψV (BalancedProduct.mk GB s u) = ψS s - ψ u := rfl
  refine hP.isIntGraded_typeABoxModule hMm hM BalancedProduct.mk_smul_left
    BalancedProduct.mk_op_smul (fun s u ↦ by rw [← hl, BalancedProduct.mk_op_smul]) φA ψS ψ hlA
    (fun g v ↦ ?_) hπψ
  induction v using BalancedProduct.ind with
  | h s u =>
    rw [← inv_inv g, ← BalancedProduct.mk_op_smul, hπψ, hπψ, hψA, map_inv, toAdd_inv, inv_inv]
    ring

variable [SMulCommClass GB GAᵐᵒᵖ U] [DecidableEq S] {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜]
  [DirectSum.Decomposition 𝒜]

/-- *The $`\mathbb{Z}`-cochain specialization of the box tensor product $`M \boxtimes P`*, in
characteristic two. Let $`\varphi_A`, $`\varphi_B`, $`\psi_S` and {lean}`ψ` be integer lifts of the
gradings of {lean}`M` and {lean}`P` as in
{name}`TauCeti.TypeDAStructure.IsGraded.isIntGraded_typeABoxModule_balancedProduct`. If the grading
{lean}`𝒜` of a nonunital DG algebra {lean}`(A, dA)` is contained in the lifted grading of {lean}`A`,
$`\mathcal{A}(k) \subseteq \sup_{\varphi_A(g) = k} Ag(g)`, and {lean}`Mg` is an internal direct sum,
then $`M \boxtimes P` is a $`\mathbb{Z}`-graded right $`A_\infty` module over the $`A_\infty`
algebra of {lean}`(A, dA)`, graded by the twisted total grading of the row vectors and with the
operations of $`M \boxtimes P`
({forward}`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule_grading_piece`,
{forward}`TauCeti.TypeDAStructure.IsGraded.typeABoxToAInfinityRightModule_m`). -/
noncomputable def typeABoxToAInfinityRightModule (hP : P.IsGraded Ag Bg gr lB)
    (hMm : Mm.IsGraded Bg Mg lB) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hl : ∀ u : U, op lA • u = lB • u) (φA : GA →* Multiplicative ℤ)
    (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
    (hlA : φA lA = Multiplicative.ofAdd 1)
    (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
    (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
    (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
    (h : IsNonUnitalDGAlgebra 𝒜 dA)
    (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
    (hMg : DirectSum.IsInternal Mg) :
    AInfinityRightModule h.toAInfinityAlgebra (Y → M) :=
  letI : DirectSum.Decomposition (coarsenGrading Mg ψS) :=
    DirectSum.IsInternal.chooseDecomposition _ (by
      simpa only [InternalGrading.coarsen_piece] using
        ((⟨Mg, hMg⟩ : InternalGrading R M S).coarsen ψS).isInternal)
  (P.typeABoxModule Mm hM).toAInfinityRightModule h
    (InternalGrading.ofDecomposition (twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr)))
    (by
      rw [InternalGrading.ofDecomposition_piece]
      exact (hP.isIntGraded_typeABoxModule_balancedProduct hMm hM hl φA φB ψS ψ hlA hψS hψB
        hψA).of_le h𝒜)

variable (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
  (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op lA • u = lB • u)
  (φA : GA →* Multiplicative ℤ) (φB : GB →* Multiplicative ℤ) (ψS : S → ℤ) (ψ : U → ℤ)
  (hlA : φA lA = Multiplicative.ofAdd 1)
  (hψS : ∀ (h : GB) (s : S), ψS (h • s) = ψS s - (φB h).toAdd)
  (hψB : ∀ (h : GB) (u : U), ψ (h • u) = ψ u - (φB h).toAdd)
  (hψA : ∀ (g : GA) (u : U), ψ (op g • u) = ψ u - (φA g).toAdd)
  (h : IsNonUnitalDGAlgebra 𝒜 dA) (h𝒜 : ∀ k, 𝒜 k ≤ coarsenGrading Ag (fun g ↦ (φA g).toAdd) k)
  (hMg : DirectSum.IsInternal Mg)

/-- The degree-$`k` piece of the $`\mathbb{Z}`-cochain specialization of $`M \boxtimes P` consists
of the row vectors $`f` with every $`f(y)` in the sum of the pieces $`Mg(s)` with
$`\psi_S(s) = k + \psi(gr y)`. -/
@[simp]
theorem typeABoxToAInfinityRightModule_grading_piece :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).grading.piece = twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) := by
  rw [typeABoxToAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_grading,
    InternalGrading.ofDecomposition_piece]

/-- The operation $`m_{n+1}` of the $`\mathbb{Z}`-cochain specialization of $`M \boxtimes P` is the
operation $`m_{n+1}` of $`M \boxtimes P`. -/
theorem typeABoxToAInfinityRightModule_m (n : ℕ) (f : Y → M) (a : Fin n → A) :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜 hMg).m (n + 1)
      f a = (P.typeABoxModule Mm hM).act n a f := by
  rw [typeABoxToAInfinityRightModule, UngradedAInfinityRightModule.toAInfinityRightModule_m]

/-- Forgetting the grading of the $`\mathbb{Z}`-cochain specialization of $`M \boxtimes P` gives
back the $`A_\infty` module $`M \boxtimes P`. -/
@[simp]
theorem toUngradedAInfinityRightModule_typeABoxToAInfinityRightModule :
    (hP.typeABoxToAInfinityRightModule hMm hM hl φA φB ψS ψ hlA hψS hψB hψA h h𝒜
      hMg).toUngradedAInfinityRightModule = P.typeABoxModule Mm hM := by
  rw [typeABoxToAInfinityRightModule,
    UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule]

end TypeDAStructure.IsGraded

end TauCeti
