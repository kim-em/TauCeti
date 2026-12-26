/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Polynomial.Module.Basic
public import TauCeti.RingTheory.Filtration.AssociatedGraded
public import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import scripts.DocRoles

set_option doc.verso true

/-!
# The associated graded module as a quotient of the Rees module

Let $`I` be an ideal of a commutative ring $`R` and $`F` an $`I`-filtration of an $`R`-module $`M`.
Its Rees module $`\bigoplus_n F_n t^n` is Mathlib's {name}`Ideal.Filtration.submodule` of $`F`, a
module over the Rees algebra $`R[It]` inside the polynomial module $`M[t]`. The _symbol map_ sends a
Rees polynomial $`\sum m_n t^n`, with $`m_n \in F_n`, to the family of classes
$`[m_n] \in F_n / F_{n+1}` in the associated graded module $`gr_F M`
({name}`Ideal.Filtration.AssociatedGraded`). It is surjective, it vanishes exactly on the Rees
polynomials whose $`n`-th coefficient lies in $`F_{n+1}` for every $`n`, and it is semilinear over
the symbol map $`R[It] \to gr_I R` of the Rees algebra.

For the $`I`-adic filtration $`I^n N` of a submodule $`N` (in particular $`I^n M`), the kernel is
$`I \cdot R_I(N)`, the action of the degree-zero part $`I` of the Rees algebra. Hence the *Rees
module quotient* $`R_I(N) / I R_I(N)`, a module over the Rees quotient $`R[It] / I R[It]`, is
identified with the associated graded module $`\bigoplus_n I^n N / I^{n+1} N`, compatibly with the
identification of $`R[It] / I R[It]` with $`gr_I R`
({name}`Ideal.ReesQuotient.equivAssociatedGraded`). This is the module counterpart of that
identification. Transporting the direct-sum coordinates gives the degree-$`n` class of an element of
$`I^n N`, the coefficient maps and inclusions of the quotient, and the product rule. Transporting
generation in degree zero and finiteness of $`gr_I(N)` along the isomorphism, the quotient is
generated over $`R[It] / I R[It]` by the classes of constants, and it is a finite module when $`N`
is finitely generated.

## Main definitions

* {forward}`Ideal.Filtration.toAssociatedGraded` $`F`: the symbol map $`R_F(M) \to gr_F M`.
* {forward}`Ideal.ReesModuleQuotient` $`I` $`N`: the quotient $`R_I(N) / I R_I(N)` of the Rees
  module of the $`I`-adic filtration of $`N`, a module over {name}`Ideal.ReesQuotient` of $`I`.
* {forward}`Ideal.ReesModuleQuotient.mk` $`I` $`N` $`n`: the class $`x \mapsto [x t^n]` of an
  element of $`I^n N` in degree $`n`.
* {forward}`Ideal.ReesModuleQuotient.equivAssociatedGraded` $`I` $`N`: the isomorphism
  $`R_I(N) / I R_I(N) \simeq \bigoplus_n I^n N / I^{n+1} N`.
* {forward}`Ideal.ReesModuleQuotient.equivAssociatedGradedₛₗ` $`I` $`N`: the same isomorphism,
  semilinear along $`R[It] / I R[It] \simeq gr_I R`.
* {forward}`Ideal.ReesModuleQuotient.coeff` $`I` $`N` $`n` and
  {forward}`Ideal.ReesModuleQuotient.of` $`I` $`N` $`n`: the degree-$`n` coefficient map to
  $`I^n N / I^{n+1} N` and the degree-$`n` inclusion from it.

## Main results

* {forward}`Ideal.Filtration.coeff_mem`, {forward}`Ideal.Filtration.single_mem_submodule`,
  {forward}`Ideal.Filtration.submodule_induction_on` and
  {forward}`Ideal.Filtration.sum_single_coeff`: the coefficients of a Rees polynomial lie in the
  filtration, monomials $`m t^n` with $`m \in F_n` lie in the Rees module and generate it
  additively, and every Rees polynomial is the sum of its monomials.
* {forward}`Ideal.Filtration.toAssociatedGraded_smul`: the symbol map is semilinear over the symbol
  map {name}`reesAlgebra.toAssociatedGraded` of $`I` of the Rees algebra.
* {forward}`Ideal.Filtration.toAssociatedGraded_eq_zero_iff` and
  {forward}`Ideal.Filtration.toAssociatedGraded_surjective`: the symbol map is onto, and vanishes
  exactly when every coefficient lies one step deeper in the filtration.
* {forward}`Ideal.Filtration.ker_toAssociatedGraded_stableFiltration`: for the $`I`-adic filtration,
  the kernel of the symbol map is $`I R_I(N)`.
* {forward}`Ideal.ReesModuleQuotient.equivAssociatedGraded_smul`: the identification with $`gr_I(N)`
  intertwines the actions of $`R[It] / I R[It]` and of $`gr_I R`.
* {forward}`Ideal.ReesModuleQuotient.quotientMk_eq_zero_iff`: a Rees polynomial has zero class
  exactly when its $`n`-th coefficient lies in $`I^{n+1} N` for every $`n`.
* {forward}`Ideal.ReesModuleQuotient.mk_eq_zero_iff`, {forward}`Ideal.ReesModuleQuotient.ker_mk` and
  {forward}`Ideal.ReesModuleQuotient.mk_smul_mk`: the class of $`x \in I^n N` in degree $`n`
  vanishes exactly when $`x \in I^{n+1} N`, and classes multiply with degrees adding.
* {forward}`Ideal.ReesModuleQuotient.coeff_of_self`,
  {forward}`Ideal.ReesModuleQuotient.coeff_of_of_ne`, {forward}`Ideal.ReesModuleQuotient.ext_coeff`
  and {forward}`Ideal.ReesModuleQuotient.sum_of_coeff`: the coefficient maps retract the inclusions,
  kill the other degrees, detect equality and reconstruct every element.
* {forward}`Ideal.ReesModuleQuotient.sum_of_coeff_quotientMk`: reconstruction over the support of a
  Rees polynomial representative.
* {forward}`Ideal.ReesModuleQuotient.span_image_mk_zero_eq_top`,
  {forward}`Ideal.ReesModuleQuotient.span_range_mk_zero_eq_top` and
  {forward}`Ideal.ReesModuleQuotient.finite_of_fg`: the degree-zero classes of any generating set of
  $`N` generate the quotient over $`R[It] / I R[It]`, which is a finite module when $`N` is finitely
  generated.

## Implementation notes

The Rees module is used with its scalars restricted to $`R`, as {name}`Submodule.restrictScalars`
$`R` of {name}`Ideal.Filtration.submodule` of $`F`: the symbol map is $`R`-linear, and on this
carrier the additive group structure needed for quotients is the one coming from $`R`, while
$`R[It]` still acts. The isomorphism with the associated graded module is built from its inverse,
the sum of the degree inclusions, so that no additive group structure on the direct sum
$`\bigoplus_n I^n N / I^{n+1} N` is needed. The semilinear version uses the {name}`RingHomInvPair`
instances of a ring equivalence ({name}`RingHomInvPair.of_ringEquiv`), which are local instances of
this file, as elsewhere in Tau Ceti. The coordinate API follows the ring case
{name}`Ideal.ReesQuotient` in {module}`TauCeti.RingTheory.ReesAlgebra.AssociatedGraded`.

## References

* The Stacks project, Algebra, Sections 10.58 and 10.59.
* M. F. Atiyah and I. G. Macdonald, _Introduction to Commutative Algebra_, Chapter 10, the
  graded module $`G_a(M)`.
-/

public section

open Polynomial PolynomialModule

universe u v

variable {R : Type u} [CommRing R] {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

namespace Ideal.Filtration

variable (F : I.Filtration M)

variable {F} in
/-- The {lean}`n`-th coefficient of an element of the Rees module of {lean}`F` lies in
{lean}`F.N n`. -/
theorem coeff_mem (f : F.submodule.restrictScalars R) (n : ℕ) :
    (f : PolynomialModule R M).coeff n ∈ F.N n :=
  (F.mem_submodule _).mp ((Submodule.restrictScalars_mem _ _ _).mp f.property) n

variable {F} in
/-- The monomial $`m t^n` lies in the Rees module of {lean}`F` when {lean}`m ∈ F.N n`. -/
theorem single_mem_submodule {n : ℕ} {m : M} (hm : m ∈ F.N n) : single R n m ∈ F.submodule :=
  (F.mem_submodule _).mpr (coeff_single_mem hm)

/-- The monomial $`m t^n` of the Rees module, as a linear function of $`m \in F_n`. -/
private noncomputable def singleLinear (n : ℕ) : ↥(F.N n) →ₗ[R] F.submodule.restrictScalars R where
  toFun m := ⟨single R n m, single_mem_submodule m.property⟩
  map_add' m m' := Subtype.ext (single_add n (m : M) m')
  map_smul' r m := Subtype.ext (single_smul n r (m : M))

variable {F} in
/-- Induction on the Rees module: a property holding for $`0` and for every monomial $`m t^n` with
$`m \in F_n`, and closed under addition, holds everywhere. -/
@[elab_as_elim]
theorem submodule_induction_on {motive : F.submodule.restrictScalars R → Prop}
    (f : F.submodule.restrictScalars R) (zero : motive 0)
    (single : ∀ (n : ℕ) (m : M) (hm : m ∈ F.N n), motive ⟨single R n m, single_mem_submodule hm⟩)
    (add : ∀ f g, motive f → motive g → motive (f + g)) : motive f := by
  obtain ⟨f, hf⟩ := f
  have hmem {g : PolynomialModule R M}
      (hg : g ∈ AddSubmonoid.closure (⋃ j, PolynomialModule.single R j '' (F.N j : Set M))) :
      g ∈ F.submodule.restrictScalars R := by
    rw [submodule_closure_single, Submodule.mem_toAddSubmonoid] at hg
    rwa [Submodule.restrictScalars_mem]
  have hf' : f ∈ AddSubmonoid.closure (⋃ j, PolynomialModule.single R j '' (F.N j : Set M)) := by
    rwa [submodule_closure_single, Submodule.mem_toAddSubmonoid, ← Submodule.restrictScalars_mem R]
  induction hf' using AddSubmonoid.closure_induction with
  | mem f hf' =>
    obtain ⟨n, m, hm, rfl⟩ : ∃ n, ∃ m ∈ F.N n, PolynomialModule.single R n m = f := by
      simpa using hf'
    exact single n m hm
  | zero => exact zero
  | add f g hf' hg' ihf ihg => exact add ⟨f, hmem hf'⟩ ⟨g, hmem hg'⟩ (ihf _) (ihg _)

variable {F} in
/-- A Rees polynomial is the sum of its monomials over its support. -/
theorem sum_single_coeff (f : F.submodule.restrictScalars R) :
    ∑ n ∈ (f : PolynomialModule R M).coeff.support,
      (⟨single R n ((f : PolynomialModule R M).coeff n), single_mem_submodule (coeff_mem f n)⟩ :
        F.submodule.restrictScalars R) = f := by
  ext1
  rw [Submodule.coe_sum]
  ext1
  rw [PolynomialModule.coeff_sum]
  simp_rw [coeff_single]
  exact Finsupp.sum_single _

/-- *The symbol map* $`R_F(M) \to gr_F M` of an {lean}`I`-filtration. It sends a Rees polynomial
$`\sum m_n t^n`, with $`m_n \in F_n`, to the family of classes $`[m_n] \in F_n / F_{n+1}`
({forward}`Ideal.Filtration.toAssociatedGraded_apply`). -/
noncomputable def toAssociatedGraded : F.submodule.restrictScalars R →ₗ[R] F.AssociatedGraded where
  toFun f :=
    { toFun n := Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, coeff_mem f n⟩
      support' := Trunc.mk ⟨(f : PolynomialModule R M).coeff.support.val, fun n ↦ by
        refine (em _).imp_right fun h ↦ ?_
        rw [Finset.mem_val, Finsupp.notMem_support_iff] at h
        simp [h]⟩ }
  -- Degreewise, the `n`-th coefficient is additive and `R`-linear, and so is the quotient map.
  map_add' f g := DFinsupp.ext fun n ↦
    (congrArg Submodule.Quotient.mk (Subtype.ext (_root_.add_apply _ _ n))).trans
      (Submodule.Quotient.mk_add _)
  map_smul' r f := DFinsupp.ext fun n ↦
    (congrArg Submodule.Quotient.mk (Subtype.ext (_root_.smul_apply _ r n))).trans
      (Submodule.Quotient.mk_smul _ r _)

variable {F}

/-- The degree-{lean}`n` component of the symbol of {lean}`f` is the class of the {lean}`n`-th
coefficient of {lean}`f`. -/
@[simp]
theorem toAssociatedGraded_apply (f : F.submodule.restrictScalars R) (n : ℕ) :
    F.toAssociatedGraded f n =
      Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, coeff_mem f n⟩ :=
  (rfl)

/-- The symbol of the monomial $`m t^n`, for {lean}`m ∈ F.N n`, is the class of {lean}`m` in degree
{lean}`n`. -/
@[simp]
theorem toAssociatedGraded_single {n : ℕ} {m : M} (hm : m ∈ F.N n) :
    F.toAssociatedGraded ⟨single R n m, single_mem_submodule hm⟩ =
      AssociatedGraded.mk F n ⟨m, hm⟩ := by
  ext i
  rw [toAssociatedGraded_apply, AssociatedGraded.mk_apply]
  by_cases h : n = i
  · subst h
    rw [DirectSum.of_eq_same]
    congr 1
    ext1
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), Submodule.Quotient.mk_eq_zero]
    simp [h]

/-- The symbol of {lean}`f` vanishes exactly when the $`n`-th coefficient of {lean}`f` lies in
$`F_{n+1}` for every $`n`. -/
theorem toAssociatedGraded_eq_zero_iff (f : F.submodule.restrictScalars R) :
    F.toAssociatedGraded f = 0 ↔ ∀ n, (f : PolynomialModule R M).coeff n ∈ F.N (n + 1) := by
  simp only [DirectSum.ext_iff, toAssociatedGraded_apply, DirectSum.zero_apply,
    gradedPiece_mk_eq_zero_iff]

variable (F) in
/-- Every element of $`gr_F M` is the symbol of an element of the Rees module. -/
theorem toAssociatedGraded_surjective : Function.Surjective F.toAssociatedGraded := by
  intro y
  induction y using AssociatedGraded.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | mk n m => exact ⟨_, toAssociatedGraded_single m.property⟩
  | add y z hy hz =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hz
    exact ⟨f + g, map_add _ f g⟩

/-- *Semilinearity of the symbol map.* The symbol of $`r \cdot f`, for {lean}`r` in the Rees
algebra, is the symbol of {lean}`r` in $`gr_I R` times the symbol of {lean}`f`. -/
theorem toAssociatedGraded_smul (r : reesAlgebra I) (f : F.submodule.restrictScalars R) :
    F.toAssociatedGraded (r • f) = reesAlgebra.toAssociatedGraded I r • F.toAssociatedGraded f := by
  -- Both sides are biadditive, so it suffices to treat a Rees monomial `a tⁱ` acting on a
  -- monomial `m tʲ`, which is the product rule `Ideal.Filtration.AssociatedGraded.mk_smul_mk`.
  induction r using DirectSum.Decomposition.inductionOn (reesAlgebra.grade I) with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | add r s hr hs => rw [add_smul, map_add, hr, hs, map_add, add_smul]
  | @homogeneous i r =>
    obtain ⟨r, hr⟩ := r
    obtain ⟨a, ha, har⟩ := reesAlgebra.mem_grade_iff.mp hr
    obtain rfl : r = ⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ := Subtype.ext har.symm
    induction f using submodule_induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | single j m hm =>
      have h : (⟨monomial i a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) •
          (⟨single R j m, single_mem_submodule hm⟩ : F.submodule.restrictScalars R) =
          ⟨single R (i + j) (a • m), single_mem_submodule (smul_mem_add ha hm)⟩ :=
        Subtype.ext (monomial_smul_single i a j m)
      rw [h, toAssociatedGraded_single, toAssociatedGraded_single hm,
        reesAlgebra.toAssociatedGraded_monomial ha, AssociatedGraded.mk_smul_mk]
    | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]

/-- The monomial $`m t^n` of the Rees module, for {lean}`m ∈ I • F.N n`, lies in $`I R_F(M)`, the
action of the degree-zero part {lean}`I` of the Rees algebra. -/
theorem single_mem_map_algebraMap_smul_top {n : ℕ} {m : M} (hm : m ∈ I • F.N n) :
    (⟨single R n m, single_mem_submodule (Submodule.smul_le_right hm)⟩ :
        F.submodule.restrictScalars R) ∈
      (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
        Submodule (reesAlgebra I) (F.submodule.restrictScalars R)) := by
  -- Each `m` is a sum of `a • m'` with `a ∈ I`, and `(a • m') tⁿ` is `a` acting on `m' tⁿ`.
  induction hm using Submodule.smul_induction_on' with
  | smul a ha m hm =>
    have h : (⟨single R n (a • m), single_mem_submodule (Submodule.smul_mem _ a hm)⟩ :
        F.submodule.restrictScalars R) =
        algebraMap R (reesAlgebra I) a • ⟨single R n m, single_mem_submodule hm⟩ :=
      Subtype.ext ((single_smul n a m).trans (algebraMap_smul (reesAlgebra I) a _).symm)
    exact h ▸ Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
  | add m₁ hm₁ m₂ hm₂ ih₁ ih₂ =>
    have h : (⟨single R n (m₁ + m₂), single_mem_submodule
        (add_mem (Submodule.smul_le_right hm₁) (Submodule.smul_le_right hm₂))⟩ :
        F.submodule.restrictScalars R) =
        ⟨single R n m₁, single_mem_submodule (Submodule.smul_le_right hm₁)⟩ +
          ⟨single R n m₂, single_mem_submodule (Submodule.smul_le_right hm₂)⟩ :=
      Subtype.ext (single_add n m₁ m₂)
    exact h ▸ add_mem ih₁ ih₂

/-- For the {lean}`I`-adic filtration $`I^n N`, a Rees polynomial lies in $`I R_I(N)` exactly when
its $`n`-th coefficient lies in $`I^{n+1} N` for every $`n`. -/
theorem mem_map_algebraMap_smul_top_stableFiltration_iff {N : Submodule R M}
    (f : (I.stableFiltration N).submodule.restrictScalars R) :
    f ∈ (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
        Submodule (reesAlgebra I) ((I.stableFiltration N).submodule.restrictScalars R)) ↔
      ∀ n, (f : PolynomialModule R M).coeff n ∈ I ^ (n + 1) • N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `I R_I(N)` is killed by the symbol map, since `I R[It]` is killed by the ring symbol map.
    refine (toAssociatedGraded_eq_zero_iff f).mp ?_
    refine Submodule.smul_induction_on h (fun a ha g _ ↦ ?_) fun g g' hg hg' ↦ ?_
    · rw [← reesAlgebra.ker_toAssociatedGraded] at ha
      rw [toAssociatedGraded_smul, ← RingHom.coe_coe, RingHom.mem_ker.mp ha, zero_smul]
    · rw [map_add, hg, hg', add_zero]
  · -- Write `f` as the sum of its monomials, each lying in `I R_I(N)`.
    rw [← sum_single_coeff f]
    refine Submodule.sum_mem _ fun n _ ↦ single_mem_map_algebraMap_smul_top ?_
    rw [stableFiltration_N, ← Submodule.mul_smul, ← pow_succ']
    exact h n

/-- For the {lean}`I`-adic filtration $`I^n N`, the kernel of the symbol map is $`I R_I(N)`. -/
theorem ker_toAssociatedGraded_stableFiltration (N : Submodule R M) :
    LinearMap.ker (I.stableFiltration N).toAssociatedGraded =
      (I.map (algebraMap R (reesAlgebra I)) • ⊤ : Submodule (reesAlgebra I)
        ((I.stableFiltration N).submodule.restrictScalars R)).restrictScalars R := by
  ext f
  rw [LinearMap.mem_ker, toAssociatedGraded_eq_zero_iff, Submodule.restrictScalars_mem,
    mem_map_algebraMap_smul_top_stableFiltration_iff]
  simp only [stableFiltration_N]

end Ideal.Filtration

namespace Ideal

variable (I) (N : Submodule R M)

/-- The *Rees module quotient* $`R_I(N) / I R_I(N)` of a submodule {lean}`N`: the quotient of the
Rees module $`\bigoplus_n I^n N t^n` of the {lean}`I`-adic filtration by the action of {lean}`I` in
degree zero. Its elements are classes of Rees polynomials, and a Rees polynomial has zero class
exactly when its $`n`-th coefficient lies in $`I^{n+1} N` for every $`n`
({forward}`Ideal.ReesModuleQuotient.quotientMk_eq_zero_iff`). It is a module over the Rees quotient
$`R[It] / I R[It]`, isomorphic to the associated graded module $`\bigoplus_n I^n N / I^{n+1} N`
({forward}`Ideal.ReesModuleQuotient.equivAssociatedGraded`). -/
-- The Rees module is taken with its scalars restricted to `R`, so that its additive group
-- structure comes from `R`; the action of `R[It]` is still available on this carrier.
abbrev ReesModuleQuotient : Type v :=
  (I.stableFiltration N).submodule.restrictScalars R ⧸
    (I.map (algebraMap R (reesAlgebra I)) • ⊤ :
      Submodule (reesAlgebra I) ((I.stableFiltration N).submodule.restrictScalars R))

namespace ReesModuleQuotient

/-- The class $`[x t^n]` in the Rees module quotient of an element $`x \in I^n N`, placed in
degree {lean}`n`. -/
noncomputable def mk (n : ℕ) : ↥((I.stableFiltration N).N n) →ₗ[R] I.ReesModuleQuotient N :=
  (Submodule.mkQ _).restrictScalars R ∘ₗ Filtration.singleLinear _ n

variable {I N}

/-- The class of $`x \in I^n N` in degree {lean}`n` is the class of the Rees monomial $`x t^n`. -/
theorem mk_apply (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    mk I N n x = Submodule.Quotient.mk
      ⟨single R n (x : M), Filtration.single_mem_submodule x.property⟩ :=
  (rfl)

/-- The class of a Rees polynomial in the Rees module quotient vanishes exactly when its $`n`-th
coefficient lies in $`I^{n+1} N` for every $`n`. -/
theorem quotientMk_eq_zero_iff (f : (I.stableFiltration N).submodule.restrictScalars R) :
    (Submodule.Quotient.mk f : I.ReesModuleQuotient N) = 0 ↔
      ∀ n, (f : PolynomialModule R M).coeff n ∈ I ^ (n + 1) • N := by
  rw [Submodule.Quotient.mk_eq_zero, Filtration.mem_map_algebraMap_smul_top_stableFiltration_iff]

/-- The class of $`x \in I^n N` in degree {lean}`n` of the Rees module quotient vanishes exactly
when $`x \in I^{n+1} N`. -/
theorem mk_eq_zero_iff {n : ℕ} (x : ↥((I.stableFiltration N).N n)) :
    mk I N n x = 0 ↔ (x : M) ∈ (I.stableFiltration N).N (n + 1) := by
  rw [mk_apply, quotientMk_eq_zero_iff, stableFiltration_N (i := n + 1)]
  exact ⟨fun h ↦ by simpa using h n, coeff_single_mem (P := fun i ↦ I ^ (i + 1) • N)⟩

/-- The kernel of the degree-{lean}`n` class map is $`I^{n+1} N`, inside $`I^n N`. -/
theorem ker_mk (n : ℕ) :
    LinearMap.ker (mk I N n) =
      Submodule.comap ((I.stableFiltration N).N n).subtype ((I.stableFiltration N).N (n + 1)) := by
  ext x
  rw [LinearMap.mem_ker, mk_eq_zero_iff, Submodule.mem_comap, Submodule.subtype_apply]

variable (I N) in
/-- The inclusion $`I^n N / I^{n+1} N \to R_I(N) / I R_I(N)` of the degree-{lean}`n` piece, sending
the class of $`x \in I^n N` to the class of the Rees monomial $`x t^n`
({forward}`Ideal.ReesModuleQuotient.of_mk`). -/
noncomputable def of (n : ℕ) :
    (I.stableFiltration N).GradedPiece n →ₗ[R] I.ReesModuleQuotient N :=
  Submodule.liftQ _ (mk I N n) fun x hx ↦ (mk_eq_zero_iff x).mpr hx

/-- The degree-{lean}`n` inclusion sends the class of $`x \in I^n N` to the class of $`x t^n`. -/
@[simp]
theorem of_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    of I N n (Submodule.Quotient.mk x) = mk I N n x :=
  Submodule.liftQ_apply _ _ _

/-- The degree inclusions assembled on the associated graded module send the symbol of a Rees
polynomial to its class. -/
private theorem toModule_of_toAssociatedGraded
    (f : (I.stableFiltration N).submodule.restrictScalars R) :
    DirectSum.toModule R ℕ _ (of I N) ((I.stableFiltration N).toAssociatedGraded f) =
      Submodule.Quotient.mk f := by
  induction f using Filtration.submodule_induction_on with
  | zero => rw [map_zero, map_zero, Submodule.Quotient.mk_zero]
  | single n m hm =>
    rw [Filtration.toAssociatedGraded_single hm, Filtration.AssociatedGraded.mk_apply,
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, of_mk, mk_apply]
  | add f g hf hg => rw [map_add, map_add, hf, hg, Submodule.Quotient.mk_add]

private theorem bijective_toModule_of :
    Function.Bijective (DirectSum.toModule R ℕ _ (of I N)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Filtration.toAssociatedGraded_surjective _ y
    rw [toModule_of_toAssociatedGraded, Submodule.Quotient.mk_eq_zero] at hy
    rwa [← LinearMap.mem_ker, Filtration.ker_toAssociatedGraded_stableFiltration,
      Submodule.restrictScalars_mem]
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨_, toModule_of_toAssociatedGraded f⟩

variable (I N) in
/-- *The Rees module quotient is the associated graded module.* The symbol map induces an
{lean}`R`-linear isomorphism $`R_I(N) / I R_I(N) \simeq \bigoplus_n I^n N / I^{n+1} N`, sending the
class of a Rees polynomial $`\sum m_n t^n` to the family of classes $`[m_n]`
({forward}`Ideal.ReesModuleQuotient.equivAssociatedGraded_quotientMk`). It intertwines the actions
of $`R[It] / I R[It]` and $`gr_I R`
({forward}`Ideal.ReesModuleQuotient.equivAssociatedGraded_smul`).
-/
noncomputable def equivAssociatedGraded :
    I.ReesModuleQuotient N ≃ₗ[R] (I.stableFiltration N).AssociatedGraded :=
  (LinearEquiv.ofBijective _ bijective_toModule_of).symm

/-- The inverse isomorphism is assembled from the degree inclusions. -/
theorem equivAssociatedGraded_symm_apply (y : (I.stableFiltration N).AssociatedGraded) :
    (equivAssociatedGraded I N).symm y = DirectSum.toModule R ℕ _ (of I N) y :=
  (rfl)

/-- The isomorphism sends the class of a Rees polynomial to its symbol. -/
@[simp]
theorem equivAssociatedGraded_quotientMk (f : (I.stableFiltration N).submodule.restrictScalars R) :
    equivAssociatedGraded I N (Submodule.Quotient.mk f) =
      (I.stableFiltration N).toAssociatedGraded f := by
  apply (equivAssociatedGraded I N).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivAssociatedGraded_symm_apply,
    toModule_of_toAssociatedGraded]

/-- The isomorphism sends the class of $`x \in I^n N` in degree {lean}`n` of the Rees module
quotient to its class in degree {lean}`n` of the associated graded module. -/
@[simp]
theorem equivAssociatedGraded_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    equivAssociatedGraded I N (mk I N n x) = Filtration.AssociatedGraded.mk _ n x := by
  rw [mk_apply, equivAssociatedGraded_quotientMk, Filtration.toAssociatedGraded_single]

/-- The inverse isomorphism sends the class of $`x \in I^n N` in degree {lean}`n` of the associated
graded module to the class of the Rees monomial $`x t^n`. -/
@[simp]
theorem equivAssociatedGraded_symm_mk (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    (equivAssociatedGraded I N).symm (Filtration.AssociatedGraded.mk _ n x) = mk I N n x := by
  rw [LinearEquiv.symm_apply_eq, equivAssociatedGraded_mk]

/-- The degree-{lean}`n` inclusion corresponds to the summand inclusion of the associated graded
module. -/
@[simp]
theorem equivAssociatedGraded_of (n : ℕ) (x : (I.stableFiltration N).GradedPiece n) :
    equivAssociatedGraded I N (of I N n x) = DirectSum.of _ n x := by
  apply (equivAssociatedGraded I N).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivAssociatedGraded_symm_apply, ← DirectSum.lof_eq_of R,
    DirectSum.toModule_lof]

/-- *Scalar compatibility.* The isomorphism with the associated graded module is semilinear along
the isomorphism $`R[It] / I R[It] \simeq gr_I R` of
{name}`Ideal.ReesQuotient.equivAssociatedGraded`. -/
theorem equivAssociatedGraded_smul (q : I.ReesQuotient) (x : I.ReesModuleQuotient N) :
    equivAssociatedGraded I N (q • x) =
      ReesQuotient.equivAssociatedGraded I q • equivAssociatedGraded I N x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Module.Quotient.mk_smul_mk, equivAssociatedGraded_quotientMk,
    equivAssociatedGraded_quotientMk, ReesQuotient.equivAssociatedGraded_quotientMk,
    Filtration.toAssociatedGraded_smul]

/-- *Product rule.* The class of $`a \in I^i` in the Rees quotient times the class of $`x \in I^j N`
is the class of $`a \cdot x` in degree $`i + j`. -/
@[simp]
theorem mk_smul_mk {i j : ℕ} (a : ↥(I ^ i)) (x : ↥((I.stableFiltration N).N j)) :
    ReesQuotient.mk I i a • mk I N j x =
      mk I N (i + j) ⟨(a : R) • (x : M), Filtration.smul_mem_add a.property x.property⟩ := by
  apply (equivAssociatedGraded I N).injective
  rw [equivAssociatedGraded_smul, ReesQuotient.equivAssociatedGraded_mk, equivAssociatedGraded_mk,
    equivAssociatedGraded_mk, Filtration.AssociatedGraded.mk_smul_mk]

variable (I N) in
/-- The degree-{lean}`n` coefficient $`R_I(N) / I R_I(N) \to I^n N / I^{n+1} N`, sending the class
of a Rees polynomial to the class of its {lean}`n`-th coefficient
({forward}`Ideal.ReesModuleQuotient.coeff_quotientMk`). -/
noncomputable def coeff (n : ℕ) :
    I.ReesModuleQuotient N →ₗ[R] (I.stableFiltration N).GradedPiece n :=
  DirectSum.component R ℕ _ n ∘ₗ (equivAssociatedGraded I N).toLinearMap

/-- The degree-{lean}`n` coefficient is the degree-{lean}`n` component under the isomorphism with
the associated graded module. -/
theorem coeff_apply (n : ℕ) (q : I.ReesModuleQuotient N) :
    coeff I N n q = equivAssociatedGraded I N q n :=
  (rfl)

/-- The degree-{lean}`n` coefficient of the class of a Rees polynomial {lean}`f` is the class of the
{lean}`n`-th coefficient of {lean}`f`. -/
@[simp]
theorem coeff_quotientMk (n : ℕ) (f : (I.stableFiltration N).submodule.restrictScalars R) :
    coeff I N n (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨(f : PolynomialModule R M).coeff n, Filtration.coeff_mem f n⟩ := by
  rw [coeff_apply, equivAssociatedGraded_quotientMk, Filtration.toAssociatedGraded_apply]

/-- Two elements of the Rees module quotient with the same coefficients in every degree are
equal. -/
theorem ext_coeff {p q : I.ReesModuleQuotient N} (h : ∀ n, coeff I N n p = coeff I N n q) :
    p = q :=
  (equivAssociatedGraded I N).injective (DirectSum.ext h)

/-- Elements of the Rees module quotient are equal exactly when all their coefficients agree. -/
theorem ext_coeff_iff {p q : I.ReesModuleQuotient N} :
    p = q ↔ ∀ n, coeff I N n p = coeff I N n q :=
  ⟨fun h _ ↦ h ▸ rfl, ext_coeff⟩

/-- The degree-{lean}`n` coefficient retracts the degree-{lean}`n` inclusion. -/
@[simp]
theorem coeff_of_self (n : ℕ) (x : (I.stableFiltration N).GradedPiece n) :
    coeff I N n (of I N n x) = x := by
  rw [coeff_apply, equivAssociatedGraded_of, DirectSum.of_eq_same]

variable (I N) in
/-- The inclusion of the degree-{lean}`n` quotient piece into the Rees module quotient is injective.
-/
theorem of_injective (n : ℕ) : Function.Injective (of I N n) :=
  Function.LeftInverse.injective (g := coeff I N n) (coeff_of_self n)

/-- A homogeneous class vanishes exactly when its input in the quotient piece vanishes. -/
@[simp]
theorem of_eq_zero_iff {n : ℕ} (x : (I.stableFiltration N).GradedPiece n) :
    of I N n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (of_injective I N n)

/-- The degree-{lean}`n` coefficient kills the pieces of every other degree. -/
theorem coeff_of_of_ne {m n : ℕ} (h : m ≠ n) (x : (I.stableFiltration N).GradedPiece m) :
    coeff I N n (of I N m x) = 0 := by
  rw [coeff_apply, equivAssociatedGraded_of, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- The degree-{lean}`n` coefficient of the class of $`x \in I^n N` in degree {lean}`n` is the class
of {lean}`x`. -/
@[simp]
theorem coeff_mk_self (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    coeff I N n (mk I N n x) = Submodule.Quotient.mk x := by
  rw [← of_mk, coeff_of_self]

/-- The degree-{lean}`n` coefficient of a class placed in another degree vanishes. -/
theorem coeff_mk_of_ne {m n : ℕ} (h : m ≠ n) (x : ↥((I.stableFiltration N).N m)) :
    coeff I N n (mk I N m x) = 0 := by
  rw [← of_mk, coeff_of_of_ne h]

/-- Every element of the Rees module quotient is the finite sum of the inclusions of its
coefficients, over the degrees in which its image in the associated graded module is nonzero. -/
theorem sum_of_coeff [∀ n (x : (I.stableFiltration N).GradedPiece n), Decidable (x ≠ 0)]
    (q : I.ReesModuleQuotient N) :
    ∑ n ∈ (equivAssociatedGraded I N q).support, of I N n (coeff I N n q) = q := by
  apply (equivAssociatedGraded I N).injective
  simp_rw [map_sum, equivAssociatedGraded_of, coeff_apply]
  exact DirectSum.sum_support_of _

/-- The class of a Rees polynomial {lean}`f` is the sum of the inclusions of its coefficients, over
the support of {lean}`f`. -/
theorem sum_of_coeff_quotientMk (f : (I.stableFiltration N).submodule.restrictScalars R) :
    ∑ n ∈ (f : PolynomialModule R M).coeff.support,
        of I N n (coeff I N n (Submodule.Quotient.mk f)) = Submodule.Quotient.mk f := by
  simp only [coeff_quotientMk, of_mk, mk_apply]
  conv_rhs => rw [← Filtration.sum_single_coeff f]
  exact (map_sum (Submodule.mkQ _) _ _).symm

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable (I N) in
/-- *The semilinear comparison.* The isomorphism
$`R_I(N) / I R_I(N) \simeq \bigoplus_n I^n N / I^{n+1} N` of
{name}`Ideal.ReesModuleQuotient.equivAssociatedGraded`, as an equivalence semilinear along the
isomorphism $`R[It] / I R[It] \simeq gr_I R` of {name}`Ideal.ReesQuotient.equivAssociatedGraded`. -/
noncomputable def equivAssociatedGradedₛₗ :
    I.ReesModuleQuotient N ≃ₛₗ[((ReesQuotient.equivAssociatedGraded I).toRingEquiv :
      I.ReesQuotient →+* I.AssociatedGraded)] (I.stableFiltration N).AssociatedGraded where
  toFun := equivAssociatedGraded I N
  invFun := (equivAssociatedGraded I N).symm
  map_add' := map_add _
  map_smul' := equivAssociatedGraded_smul
  left_inv := (equivAssociatedGraded I N).left_inv
  right_inv := (equivAssociatedGraded I N).right_inv

/-- The semilinear comparison agrees with {name}`Ideal.ReesModuleQuotient.equivAssociatedGraded`. -/
@[simp]
theorem equivAssociatedGradedₛₗ_apply (x : I.ReesModuleQuotient N) :
    equivAssociatedGradedₛₗ I N x = equivAssociatedGraded I N x :=
  (rfl)

/-- The inverse of the semilinear comparison agrees with the inverse of
{name}`Ideal.ReesModuleQuotient.equivAssociatedGraded`. -/
@[simp]
theorem equivAssociatedGradedₛₗ_symm_apply (y : (I.stableFiltration N).AssociatedGraded) :
    (equivAssociatedGradedₛₗ I N).symm y = (equivAssociatedGraded I N).symm y :=
  (rfl)

/-- *Generation in degree zero.* The degree-zero classes of a generating set of {lean}`N` generate
the Rees module quotient over the Rees quotient. -/
theorem span_image_mk_zero_eq_top {s : Set ↥((I.stableFiltration N).N 0)}
    (hs : Submodule.span R s = ⊤) :
    Submodule.span I.ReesQuotient (mk I N 0 '' s) = ⊤ := by
  -- Transport generation in degree zero of `gr_I(N)` along the semilinear isomorphism.
  have h := congrArg (Submodule.map (equivAssociatedGradedₛₗ I N).symm.toLinearMap)
    (Filtration.AssociatedGraded.span_image_mk_zero_eq_top (F := I.stableFiltration N)
      (fun k ↦ by simp) hs)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, Set.image_image] at h
  simpa only [LinearEquiv.coe_toLinearMap, equivAssociatedGradedₛₗ_symm_apply,
    equivAssociatedGraded_symm_mk] using h

variable (I N) in
/-- The degree-zero classes, that is, the classes of the constants $`x \in N`, generate the Rees
module quotient over the Rees quotient. -/
theorem span_range_mk_zero_eq_top :
    Submodule.span I.ReesQuotient (Set.range (mk I N 0)) = ⊤ := by
  simpa only [Set.image_univ] using span_image_mk_zero_eq_top Submodule.span_univ

/-- If {lean}`N` is finitely generated, the Rees module quotient is a finite module over the Rees
quotient. -/
theorem finite_of_fg (hN : N.FG) : Module.Finite I.ReesQuotient (I.ReesModuleQuotient N) := by
  classical
  -- Transport the finiteness of `gr_I(N)` over `gr_I R` along the semilinear isomorphism.
  obtain ⟨s, hs⟩ := (Filtration.AssociatedGraded.finite_stableFiltration (I := I) hN).fg_top
  refine ⟨⟨s.image (equivAssociatedGradedₛₗ I N).symm, ?_⟩⟩
  rw [Finset.coe_image, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hs, Submodule.map_top,
    LinearEquiv.range]

end ReesModuleQuotient

end Ideal
