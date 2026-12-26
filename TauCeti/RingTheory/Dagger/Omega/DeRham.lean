/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Omega.Basic
public import TauCeti.RingTheory.Dagger.Noetherian
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Derivation.ExtDeriv
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative on universally finite differential forms

The overconvergent de Rham complex of a dagger algebra $`A` is built from the exterior powers
$`\Omega^i_A = \bigwedge^i_A \Omega^1_A` of the universally finite differentials
$`\Omega^1_A = \operatorname{Omega}(K, A)`, with the exterior derivative determined by
$`d (a \cdot db_1 \land \cdots \land db_i) = da \land db_1 \land \cdots \land db_i`. This file
constructs that derivative on the whole exterior algebra
$`\operatorname{ExteriorAlgebra}(A, \operatorname{Omega}(K, A))`, for every noetherian $`K`-algebra
$`A` whose universally finite differentials form a finite module, in particular for every dagger
algebra. It satisfies the graded Leibniz rule, raises the exterior degree by one, and squares to
zero.

The algebraic exterior derivative {name}`TauCeti.KaehlerDeRham.extDeriv` on
$`\operatorname{ExteriorAlgebra}(A, \Omega[A/K])` cannot simply be pushed forward along the
surjection $`\Omega[A/K] \to \Omega^1_A`: one has to show that it respects the kernel $`N` of that
surjection. In degree one this is the following finiteness argument. The map
$`\omega \mapsto d \omega`, from Kähler $`1`-forms to universally finite $`2`-forms, is not
$`A`-linear, but it is $`A`-linear on $`N`, since $`d(a \omega) = da \land \omega + a\, d\omega` and
$`\omega` vanishes in $`\Omega^1_A`. The submodule $`L \subseteq N` on which it vanishes therefore
has $`N / L` isomorphic to a submodule of the finite module $`\bigwedge^2_A \Omega^1_A`, so
$`\Omega[A/K] / L` is finite when $`A` is noetherian. As $`N` is contained in every submodule with
finite quotient, $`L = N`. The degree-one map then extends to the whole exterior algebra as a
twisted derivation ({name}`ExteriorAlgebra.liftTwistedDerivation`), and the comparison with the
algebraic exterior derivative transfers $`d \circ d = 0`.

For the Monsky–Washnitzer algebra in two or more variables the derivative is nonzero in degree
one: $`d(X_i\, dX_j) = dX_i \land dX_j \ne 0` for $`i \ne j`.

## Main definitions

* {forward}`TauCeti.Dagger.Omega.extDeriv`: the exterior derivative on
  $`\operatorname{ExteriorAlgebra}(A, \operatorname{Omega}(K, A))`, a $`K`-linear endomorphism.
* {forward}`TauCeti.Dagger.Omega.extDerivPow`: its restriction
  $`\bigwedge^n_A \Omega^1_A \to \bigwedge^{n+1}_A \Omega^1_A` to each degree $`n`, with
  {forward}`TauCeti.Dagger.Omega.extDerivPow_comp_extDerivPow`.

## Main results

* {forward}`TauCeti.Dagger.Omega.extDeriv_algebraMap`, {forward}`TauCeti.Dagger.Omega.extDeriv_ι_d`:
  in degree zero it is the universal derivation $`d`, and it kills exact $`1`-forms.
* {forward}`TauCeti.Dagger.Omega.exteriorAlgebra_inductionOn`: induction from functions and exact
  $`1`-forms.
* {forward}`TauCeti.Dagger.Omega.extDeriv_mul`: the graded Leibniz rule.
* {forward}`TauCeti.Dagger.Omega.extDeriv_smul_ιMulti`:
  $`d (a \cdot db_1 \land \cdots \land db_n) = da \land db_1 \land \cdots \land db_n`.
* {forward}`TauCeti.Dagger.Omega.extDeriv_mem_exteriorPower`: it maps $`\bigwedge^n` into
  $`\bigwedge^{n+1}`.
* {forward}`TauCeti.Dagger.Omega.extDeriv_extDeriv`: $`d \circ d = 0`.
* {forward}`TauCeti.Dagger.Omega.isDGAlgebra`: it makes
  $`\operatorname{ExteriorAlgebra}(A, \operatorname{Omega}(K, A))` a differential graded
  $`K`-algebra.
* {forward}`TauCeti.Dagger.Omega.extDeriv_unique`: the properties above determine it.
* {forward}`TauCeti.Dagger.Omega.map_ofKaehler_extDeriv`: it is compatible with the algebraic
  exterior derivative along $`\Omega[A/K] \to \Omega^1_A`.
* {forward}`TauCeti.Dagger.Omega.extDeriv_X_smul_ι_d_X_ne_zero`: $`d(X_i\, dX_j) \ne 0` in
  $`K\langle X\rangle^\dagger` for $`i \ne j`.

## References

* E. Grosse-Klönne, _Rigid analytic spaces with overconvergent structure sheaf_,
  J. reine angew. Math. 519 (2000), §4.1.
* E. Grosse-Klönne, _Finiteness of de Rham cohomology in rigid analysis_, Duke Math. J. 113
  (2002), §1.2.
-/

public section

open CliffordAlgebra

namespace TauCeti.Dagger.Omega

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

variable {K A} in
/-- *Induction on the exterior algebra of universally finite differentials*: a predicate holding on
scalars $`\operatorname{algebraMap}(A, \_, a)` and on exact $`1`-forms $`\iota(d(a))`, and closed
under products and sums, holds everywhere. -/
@[elab_as_elim]
theorem exteriorAlgebra_inductionOn {motive : ExteriorAlgebra A (Omega K A) → Prop}
    (x : ExteriorAlgebra A (Omega K A))
    (algebraMap : ∀ a : A, motive (algebraMap A (ExteriorAlgebra A (Omega K A)) a))
    (ι_d : ∀ a : A, motive (ExteriorAlgebra.ι A (d K A a)))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  -- Every element comes from the algebraic de Rham algebra, where the induction is available.
  obtain ⟨x, rfl⟩ := ExteriorAlgebra.map_surjective_iff.mpr (ofKaehler_surjective K A) x
  induction x using KaehlerDeRham.inductionOn with
  | algebraMap a => simpa using algebraMap a
  | ι_D a => simpa using ι_d a
  | mul x y ihx ihy => simpa using mul _ _ ihx ihy
  | add x y ihx ihy => simpa using add _ _ ihx ihy

/-! ### The exterior derivative in degree one -/

section DegreeOne

/-- The algebraic exterior derivative of a Kähler $`1`-form, pushed forward to universally finite
differential forms. -/
private noncomputable def preExtDerivOne : Ω[A⁄K] →ₗ[K] ExteriorAlgebra A (Omega K A) :=
  (ExteriorAlgebra.map (ofKaehler K A)).toLinearMap.restrictScalars K ∘ₗ
    KaehlerDeRham.extDeriv K A ∘ₗ (ExteriorAlgebra.ι A).restrictScalars K

private theorem preExtDerivOne_apply (ω : Ω[A⁄K]) :
    preExtDerivOne K A ω =
      ExteriorAlgebra.map (ofKaehler K A) (KaehlerDeRham.extDeriv K A (ExteriorAlgebra.ι A ω)) :=
  (rfl)

variable {K A}

private theorem preExtDerivOne_smul (a : A) (ω : Ω[A⁄K]) :
    preExtDerivOne K A (a • ω) =
      ExteriorAlgebra.ι A (d K A a) * ExteriorAlgebra.ι A (ofKaehler K A ω) +
        a • preExtDerivOne K A ω := by
  simp [preExtDerivOne_apply]

private theorem preExtDerivOne_mem (ω : Ω[A⁄K]) :
    preExtDerivOne K A ω ∈ ⋀[A]^2 (Omega K A) :=
  (ofKaehler K A).exteriorAlgebra_map_mem_exteriorPower
    (KaehlerDeRham.extDeriv_mem_exteriorPower (ExteriorAlgebra.ι_mem_exteriorPower_one ω))

/-- On the kernel of $`\Omega[A/K] \to \Omega^1_A`, the pushed-forward derivative is
{lean}`A`-linear. -/
private noncomputable def preExtDerivOneKer :
    LinearMap.ker (ofKaehler K A) →ₗ[A] ExteriorAlgebra A (Omega K A) where
  toFun ω := preExtDerivOne K A ω
  map_add' ω η := map_add _ _ _
  map_smul' a ω := by
    rw [Submodule.coe_smul, preExtDerivOne_smul, LinearMap.mem_ker.mp ω.property, map_zero,
      mul_zero, zero_add, RingHom.id_apply]

variable [IsNoetherianRing A] [Module.Finite A (Omega K A)]

/-- The pushed-forward derivative kills the kernel of $`\Omega[A/K] \to \Omega^1_A`. -/
private theorem preExtDerivOne_eq_zero {ω : Ω[A⁄K]} (hω : ofKaehler K A ω = 0) :
    preExtDerivOne K A ω = 0 := by
  -- The submodule of the kernel on which the derivative vanishes.
  let L : Submodule A Ω[A⁄K] :=
    { carrier := {η | ofKaehler K A η = 0 ∧ preExtDerivOne K A η = 0}
      add_mem' := fun h₁ h₂ ↦ by simp [h₁.1, h₂.1, h₁.2, h₂.2]
      zero_mem' := by simp
      smul_mem' := fun a η h ↦ by simp [preExtDerivOne_smul, h.1, h.2] }
  -- The range of the derivative on the kernel is finite, as a submodule of the finite `⋀²`.
  have : IsNoetherian A (⋀[A]^2 (Omega K A)) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : IsNoetherian A (LinearMap.range (preExtDerivOneKer (K := K) (A := A))) :=
    isNoetherian_of_le (by rintro _ ⟨η, rfl⟩; exact preExtDerivOne_mem η.val)
  have : Module.Finite A (LinearMap.ker (ofKaehler K A) ⧸ LinearMap.ker preExtDerivOneKer) :=
    .equiv preExtDerivOneKer.quotKerEquivRange.symm
  -- `Ω[A⁄K] ⧸ L` is an extension of `Ω¹_A` by a quotient of that range, hence finite.
  have hexact := ((LinearMap.exact_subtype_ker_map (ofKaehler K A)).exact_mapQ_iff
    (p := LinearMap.ker preExtDerivOneKer) (q := L) (r := ⊥)
    (fun η hη ↦ ⟨LinearMap.mem_ker.mp η.property, LinearMap.mem_ker.mp hη⟩)
    (fun _ hη ↦ (Submodule.mem_bot A).mpr hη.1)).mpr (by simp)
  have : Module.Finite A (Ω[A⁄K] ⧸ L) := .of_exact hexact fun y ↦ by
    obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨η, rfl⟩ := ofKaehler_surjective K A ω
    exact ⟨Submodule.Quotient.mk η, rfl⟩
  exact (ofKaehler_eq_zero_iff.mp hω L this).2

variable (K A) in
/-- The exterior derivative of universally finite $`1`-forms. -/
private noncomputable def extDerivOne : Omega K A →ₗ[K] ExteriorAlgebra A (Omega K A) :=
  ((ofKaehler K A).restrictScalars K).liftOfSurjective (ofKaehler_surjective K A)
    ⟨preExtDerivOne K A, fun _ hω ↦ preExtDerivOne_eq_zero hω⟩

private theorem extDerivOne_ofKaehler (ω : Ω[A⁄K]) :
    extDerivOne K A (ofKaehler K A ω) = preExtDerivOne K A ω :=
  LinearMap.equivOfSurjective_apply (f := (ofKaehler K A).restrictScalars K) _ _

private theorem extDerivOne_smul (a : A) (ω : Omega K A) :
    extDerivOne K A (a • ω) =
      ExteriorAlgebra.ι A (d K A a) * ExteriorAlgebra.ι A ω + a • extDerivOne K A ω := by
  obtain ⟨ω, rfl⟩ := ofKaehler_surjective K A ω
  rw [← map_smul, extDerivOne_ofKaehler, extDerivOne_ofKaehler, preExtDerivOne_smul]

private theorem extDerivOne_mem (ω : Omega K A) : extDerivOne K A ω ∈ ⋀[A]^2 (Omega K A) := by
  obtain ⟨ω, rfl⟩ := ofKaehler_surjective K A ω
  rw [extDerivOne_ofKaehler]
  exact preExtDerivOne_mem ω

end DegreeOne

/-! ### The exterior derivative -/

section ExtDeriv

variable [IsNoetherianRing A] [Module.Finite A (Omega K A)]

/-- *The exterior derivative* on the exterior algebra $`\bigwedge_A \Omega^1_A` of universally
finite differentials of a noetherian {lean}`K`-algebra {lean}`A` with finite $`\Omega^1_A`, for
instance a dagger algebra: the {lean}`K`-linear map extending the universal derivation
$`d : A \to \Omega^1_A` in degree zero, killing exact $`1`-forms {forward_lean}`d a`, and satisfying
the graded Leibniz rule $`d(x \cdot y) = d(x) \cdot y + \operatorname{involute}(x) \cdot d(y)`. -/
noncomputable def extDeriv : ExteriorAlgebra A (Omega K A) →ₗ[K] ExteriorAlgebra A (Omega K A) :=
  ExteriorAlgebra.liftTwistedDerivation (involute (Q := (0 : QuadraticForm A (Omega K A))))
    ((ExteriorAlgebra.ι A).compDer (d K A))
    (fun a ω ↦ by
      simpa using ExteriorAlgebra.ι_mul_eq_involute_mul (d K A a) (ExteriorAlgebra.ι A ω))
    (extDerivOne K A)
    (fun a ω ↦ by simpa using extDerivOne_smul a ω)
    (fun ω ↦ ExteriorAlgebra.mul_ι_add_involute_ι_mul_of_mem_exteriorPower even_two
      (extDerivOne_mem ω) ω)

variable {K A}

/-- In degree zero the exterior derivative is the universal derivation {name}`d`. -/
@[simp]
theorem extDeriv_algebraMap (a : A) :
    extDeriv K A (algebraMap A (ExteriorAlgebra A (Omega K A)) a) =
      ExteriorAlgebra.ι A (d K A a) := by
  simp [extDeriv]

/-- The exterior derivative kills $`1`. -/
@[simp]
theorem extDeriv_one : extDeriv K A 1 = 0 := by
  simp [extDeriv]

/-- The exterior derivative kills the constants {lean}`K`. -/
@[simp]
theorem extDeriv_algebraMap_base (r : K) :
    extDeriv K A (algebraMap K (ExteriorAlgebra A (Omega K A)) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, extDeriv_one, smul_zero]

/-- The exterior derivative kills exact $`1`-forms. -/
@[simp]
theorem extDeriv_ι_d (a : A) : extDeriv K A (ExteriorAlgebra.ι A (d K A a)) = 0 := by
  rw [extDeriv, ExteriorAlgebra.liftTwistedDerivation_ι, ← ofKaehler_D, extDerivOne_ofKaehler,
    preExtDerivOne_apply, KaehlerDeRham.extDeriv_ι_D, map_zero]

/-- *The graded Leibniz rule* for the exterior derivative, via the grade involution. -/
theorem extDeriv_mul (x y : ExteriorAlgebra A (Omega K A)) :
    extDeriv K A (x * y) =
      extDeriv K A x * y + involute (Q := (0 : QuadraticForm A (Omega K A))) x * extDeriv K A y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- The Leibniz rule for multiplication by a function: $`d (a \cdot x) = da \land x + a \cdot d x`.
-/
@[simp]
theorem extDeriv_smul (a : A) (x : ExteriorAlgebra A (Omega K A)) :
    extDeriv K A (a • x) = ExteriorAlgebra.ι A (d K A a) * x + a • extDeriv K A x := by
  simp [extDeriv]

/-- The graded Leibniz rule for a left factor in the {lean}`n`-th exterior power. -/
theorem extDeriv_mul_of_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra A (Omega K A)}
    (hx : x ∈ ⋀[A]^n (Omega K A)) (y : ExteriorAlgebra A (Omega K A)) :
    extDeriv K A (x * y) = extDeriv K A x * y + (-1 : A) ^ n • (x * extDeriv K A y) := by
  rw [extDeriv_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx, smul_mul_assoc]

/-- The exterior derivative maps $`\bigwedge^n_A \Omega^1_A` into $`\bigwedge^{n+1}_A \Omega^1_A`.
-/
theorem extDeriv_mem_exteriorPower {n : ℕ} {x : ExteriorAlgebra A (Omega K A)}
    (hx : x ∈ ⋀[A]^n (Omega K A)) : extDeriv K A x ∈ ⋀[A]^(n + 1) (Omega K A) :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 1)
    (fun ω ↦ by rw [involute_ι]; exact neg_mem (ExteriorAlgebra.ι_mem_exteriorPower_one ω))
    (fun _ ↦ ExteriorAlgebra.ι_mem_exteriorPower_one _) extDerivOne_mem hx

/-- The exterior derivative kills products of exact $`1`-forms $`db_1 \land \cdots \land db_n`. -/
@[simp]
theorem extDeriv_ιMulti_d {n : ℕ} (b : Fin n → A) :
    extDeriv K A (ExteriorAlgebra.ιMulti A n fun i ↦ d K A (b i)) = 0 := by
  induction n with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, extDeriv_one]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, extDeriv_mul, extDeriv_ι_d, zero_mul, zero_add]
    exact mul_eq_zero_of_right _ (ih (Fin.tail b))

/-- *The exterior derivative of an elementary form*:
$`d (a \cdot db_1 \land \cdots \land db_n) = da \land db_1 \land \cdots \land db_n`, in every degree
{lean}`n`, including $`n = 0`. -/
theorem extDeriv_smul_ιMulti (a : A) {n : ℕ} (b : Fin n → A) :
    extDeriv K A (a • ExteriorAlgebra.ιMulti A n fun i ↦ d K A (b i)) =
      ExteriorAlgebra.ιMulti A (n + 1) (Fin.cons (d K A a) fun i ↦ d K A (b i)) := by
  rw [extDeriv_smul, extDeriv_ιMulti_d, smul_zero, add_zero, ExteriorAlgebra.ιMulti_succ_apply,
    Fin.cons_zero]
  simp only [Matrix.vecTail, Function.comp_def, Fin.cons_succ]

/-- *Compatibility with the algebraic exterior derivative*: the map of exterior algebras induced by
$`\Omega[A/K] \to \Omega^1_A` carries the algebraic exterior derivative to the exterior derivative
of universally finite differential forms. -/
theorem map_ofKaehler_extDeriv (x : ExteriorAlgebra A Ω[A⁄K]) :
    ExteriorAlgebra.map (ofKaehler K A) (KaehlerDeRham.extDeriv K A x) =
      extDeriv K A (ExteriorAlgebra.map (ofKaehler K A) x) := by
  induction x using KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D a => simp
  | mul x y ihx ihy =>
    rw [KaehlerDeRham.extDeriv_mul, map_add, map_mul, map_mul, ihx, ihy, map_mul, extDeriv_mul,
      ExteriorAlgebra.map_involute]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy, map_add, map_add]

/-- *The exterior derivative squares to zero.* -/
@[simp]
theorem extDeriv_extDeriv (x : ExteriorAlgebra A (Omega K A)) :
    extDeriv K A (extDeriv K A x) = 0 := by
  obtain ⟨x, rfl⟩ :=
    ExteriorAlgebra.map_surjective_iff.mpr (ofKaehler_surjective K A) x
  rw [← map_ofKaehler_extDeriv, ← map_ofKaehler_extDeriv, KaehlerDeRham.extDeriv_extDeriv,
    map_zero]

/-- As a {lean}`K`-linear endomorphism, the exterior derivative composes with itself to zero. -/
@[simp]
theorem extDeriv_comp_extDeriv : (extDeriv K A).comp (extDeriv K A) = 0 :=
  LinearMap.ext extDeriv_extDeriv

variable (K A) in
/-- *The overconvergent de Rham complex is a differential graded {lean}`K`-algebra*, graded by
exterior degree. -/
theorem isDGAlgebra :
    IsDGAlgebra (ExteriorAlgebra.restrictScalarsIntegerGrading K A (Omega K A)) (extDeriv K A) :=
  ExteriorAlgebra.isDGAlgebra_restrictScalarsIntegerGrading extDeriv_mem_exteriorPower
    extDeriv_extDeriv extDeriv_mul

variable (K A) in
/-- The exterior derivative on universally finite differential forms is an exterior derivative
extending the universal derivation {lean}`d K A`. -/
theorem isExtDeriv_extDeriv : (d K A).IsExtDeriv (extDeriv K A) where
  toIsDGAlgebra := isDGAlgebra K A
  map_algebraMap_eq_ι := extDeriv_algebraMap

/-- *Uniqueness of the exterior derivative*: a {lean}`K`-linear endomorphism of
$`\bigwedge_A \Omega^1_A` that is the universal derivation in degree zero, kills $`d(d(a))`, and
satisfies the graded Leibniz rule is the exterior derivative. -/
theorem extDeriv_unique {D : ExteriorAlgebra A (Omega K A) →ₗ[K] ExteriorAlgebra A (Omega K A)}
    (h_alg : ∀ a : A, D (algebraMap A _ a) = ExteriorAlgebra.ι A (d K A a))
    (h_sq : ∀ a : A, D (D (algebraMap A _ a)) = 0)
    (h_mul : ∀ x y : ExteriorAlgebra A (Omega K A),
      D (x * y) = D x * y + involute (Q := (0 : QuadraticForm A (Omega K A))) x * D y) :
    D = extDeriv K A := by
  ext x
  induction x using exteriorAlgebra_inductionOn with
  | algebraMap a => rw [h_alg, extDeriv_algebraMap]
  | ι_d a => rw [← h_alg a, h_sq a, h_alg a, extDeriv_ι_d]
  | mul x y ihx ihy => rw [h_mul, extDeriv_mul, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-! ### The exterior derivative in each degree -/

variable (K A) in
/-- *The exterior derivative in degree {lean}`n`*: the {lean}`K`-linear map
$`\bigwedge^n_A \Omega^1_A \to \bigwedge^{n+1}_A \Omega^1_A` obtained by restricting
{name}`extDeriv`. -/
noncomputable def extDerivPow (n : ℕ) : ⋀[A]^n (Omega K A) →ₗ[K] ⋀[A]^(n + 1) (Omega K A) where
  toFun x := ⟨extDeriv K A x, extDeriv_mem_exteriorPower x.property⟩
  map_add' x y := Subtype.ext (map_add (extDeriv K A) (x : ExteriorAlgebra A (Omega K A)) y)
  map_smul' r x := Subtype.ext (map_smul (extDeriv K A) r (x : ExteriorAlgebra A (Omega K A)))

/-- The exterior derivative in degree {lean}`n` is {name}`extDeriv` on the underlying exterior
algebra. -/
@[simp]
theorem coe_extDerivPow_apply {n : ℕ} (x : ⋀[A]^n (Omega K A)) :
    (extDerivPow K A n x : ExteriorAlgebra A (Omega K A)) = extDeriv K A x :=
  (rfl)

/-- *The exterior derivative of an elementary form in degree {lean}`n`*:
$`d (a \cdot db_1 \land \cdots \land db_n) = da \land db_1 \land \cdots \land db_n`. -/
theorem extDerivPow_smul_ιMulti (a : A) {n : ℕ} (b : Fin n → A) :
    extDerivPow K A n (a • exteriorPower.ιMulti A n fun i ↦ d K A (b i)) =
      exteriorPower.ιMulti A (n + 1) (Fin.cons (d K A a) fun i ↦ d K A (b i)) :=
  Subtype.ext (extDeriv_smul_ιMulti a b)

/-- *The exterior derivatives in consecutive degrees compose to zero.* -/
@[simp]
theorem extDerivPow_comp_extDerivPow (n : ℕ) :
    extDerivPow K A (n + 1) ∘ₗ extDerivPow K A n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (extDeriv_extDeriv (x : ExteriorAlgebra A (Omega K A)))

end ExtDeriv

/-! ### The Monsky–Washnitzer algebra -/

section Washnitzer

open washnitzerAlgebra

variable {σ : Type*} [Finite σ] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

local notation "W" => washnitzerAlgebra σ K

/-- On the Monsky–Washnitzer algebra in at least two variables the exterior derivative is nonzero
on $`1`-forms: $`d(X_i\, dX_j) = dX_i \land dX_j \ne 0` for $`i \ne j`. -/
theorem extDeriv_X_smul_ι_d_X_ne_zero {i j : σ} (hij : i ≠ j) :
    extDeriv K W (X σ K i • ExteriorAlgebra.ι W (d K W (X σ K j))) ≠ 0 := by
  classical
  let b := washnitzerBasis σ K
  rw [extDeriv_smul, extDeriv_ι_d, smul_zero, add_zero, ← washnitzerBasis_apply,
    ← washnitzerBasis_apply]
  intro h
  -- Contracting with the coordinate functions `Xᵢ*` and then `Xⱼ*` sends `dXᵢ ∧ dXⱼ` to `1`.
  have h₁ := congrArg (contractLeft (Q := (0 : QuadraticForm W (Omega K W))) (b.coord j))
    (congrArg (contractLeft (Q := (0 : QuadraticForm W (Omega K W))) (b.coord i)) h)
  simp only [contractLeft_ι_mul, contractLeft_ι, map_zero, b, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, one_smul,
    Algebra.algebraMap_eq_smul_one, mul_zero, sub_zero] at h₁
  exact one_ne_zero h₁

end Washnitzer

end TauCeti.Dagger.Omega
