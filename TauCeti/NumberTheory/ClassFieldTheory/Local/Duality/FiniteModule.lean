/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Corestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.TrivialZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.DimensionShifting
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Local Tate duality for finite Galois modules

Let $`K` be a nonarchimedean local field, $`n` a natural number invertible in $`K`, and $`\mu_n` the
$`n`th roots of unity of a separable closure $`K^s`, the $`G_K`-module {name}`TauCeti.KummerCoeff`
applied to $`K` and $`n`. For a finite discrete $`G_K`-module $`A` killed by $`n`, write
$`A' = \operatorname{Hom}(A, \mu_n)` for its dual (the internal hom {name}`TauCeti.InternalHom`) and

```
αᵢ : Hⁱ(G_K, A) → Hom(H²⁻ⁱ(G_K, A'), H²(G_K, μₙ)),   i = 0, 1, 2,
```

for Tate's duality maps ({name}`TauCeti.ContCohomology.dualityMap0`,
{name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1`,
{name (full := TauCeti.ContCohomology.dualityMap2)}`dualityMap2`). This file proves *Tate's local
duality theorem* in this form: the three maps $`\alpha_i` are bijective for every such $`A`
({forward}`TauCeti.ClassFieldTheory.dualityMap0_kummerCoeff_bijective` and its companions in degrees
$`1` and $`2`). No filtration of $`A` by modules with trivial action is used, and none need exist:
over $`\mathbb{Q}_2`, the unramified action of order two on $`\mathbb{Z}/3` has none.

The proof goes up from the trivial-action case in three steps.

* *Open subgroups.* An open subgroup $`V` of $`G_K` acting trivially on $`\mu_n` is the absolute
  Galois group of its fixed field $`E`, a finite extension of $`K` containing a primitive $`n`th
  root of unity $`\zeta`. Through $`\zeta`, the $`V`-modules $`\mu_n` and $`\mathbb{Z}/n` with
  trivial action are isomorphic, and Tate's duality for finite modules with trivial action over $`E`
  ({name}`TauCeti.ClassFieldTheory.dualityMap0_bijective_of_isPrimitiveRoot` and its companions)
  gives the bijectivity of the three duality maps of $`V` on every finite $`V`-module with trivial
  action killed by $`n`
  ({forward}`TauCeti.ClassFieldTheory.dualityMap_bijective_of_smul_kummerCoeff_eq_self`).
* *Shapiro's lemma.* Corestriction $`H^2(V, \mu_n) \to H^2(G_K, \mu_n)` is bijective
  ({name}`TauCeti.ClassFieldTheory.explicitCor2_kummerCoeff_bijective`), so Shapiro's lemma carries
  this duality to the $`G_K`-module $`\operatorname{Coind}_V^{G_K} A`
  ({name}`TauCeti.ContCohomology.dualityMap0_bijective_discreteCoind_of_bijective` and its
  companions), which is
  {forward}`TauCeti.ClassFieldTheory.dualityMap_bijective_discreteCoind_kummerCoeff`.
* *Dimension shifting.* For a general finite $`A` killed by $`n`, choose an open normal subgroup
  $`V` acting trivially on $`A` and on $`\mu_n`. Along
  $`0 \to A \to \operatorname{Coind}_V^{G_K} A \to C \to 0`, the four lemma and a count of orders
  pass from the coinduced modules to $`A`
  ({name}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective_discreteCoind` and its
  companions), using $`H^2(G_K, \mu_n) \simeq \mathbb{Z}/n`
  ({name}`TauCeti.ClassFieldTheory.h2MuEquivZMod`) and the finiteness of $`H^1(G_K, A')`, which
  reduces in the same way to the finiteness of $`H^1(V, \mathbb{Z}/\mathcal{l}) = E^x/(E^x)^l`.

The statements are made on the explicit low-degree cochain model with the single ambient coefficient
module $`\mu_n` $`=` {forward_lean (ns := TauCeti)}`KummerCoeff K n`, which is the model of the
generic duality, Shapiro and corestriction API they are assembled from.

## Main results

* {forward}`TauCeti.ClassFieldTheory.dualityMap_bijective_of_smul_kummerCoeff_eq_self`: Tate's
  duality for an open subgroup of $`G_K` acting trivially on $`\mu_n`, on its finite modules with
  trivial action.
* {forward}`TauCeti.ClassFieldTheory.dualityMap_bijective_discreteCoind_kummerCoeff`: Tate's duality
  for the modules coinduced from such a subgroup.
* {forward}`TauCeti.ClassFieldTheory.dualityMap0_kummerCoeff_bijective`,
  {forward (full := TauCeti.ClassFieldTheory.dualityMap1_kummerCoeff_bijective)}`dualityMap1_kummerCoeff_bijective`
  and
  {forward (full := TauCeti.ClassFieldTheory.dualityMap2_kummerCoeff_bijective)}`dualityMap2_kummerCoeff_bijective`:
  *local Tate duality* for every finite discrete $`G_K`-module killed by $`n`.

## References

* J.-P. Serre, _Galois Cohomology_, Chapter II, §5.2, Theorem 2 and its proof.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.2.6).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, Theorem 2.1 and its proof.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ}

/-- An open subgroup {lean}`V` of $`G_K` acting trivially on $`\mu_n` is the absolute Galois group
of a local field containing a primitive {lean}`n`th root of unity: a statement about such a field
and a topological copy of its absolute Galois group holds for {lean}`V`. The field is the fixed
field of {lean}`V`. -/
private theorem of_isOpen_of_smul_kummerCoeff_eq_self (hn : IsUnit (n : K))
    (V : Subgroup (AbsoluteGaloisGroup K))
    (hV : IsOpen (V : Set (AbsoluteGaloisGroup K)))
    (hVN : ∀ v ∈ V, ∀ y : KummerCoeff K n, v • y = y) {P : Prop}
    (h : ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] {ζ : E}, IsPrimitiveRoot ζ n → (AbsoluteGaloisGroup E ≃ₜ* V) →
      P) : P := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  -- `V` is the subgroup fixing its fixed field `E`, which is finite over `K`.
  obtain ⟨E, _, rfl⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.val.fieldRange.fixingSubgroup = V := by
    obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K), E.fixingSubgroup = V :=
      ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨V, Subgroup.isClosed_of_isOpen V hV⟩⟩
    refine ⟨E, ?_, by rw [IntermediateField.fieldRange_val, hE]⟩
    rw [← InfiniteGalois.isOpen_iff_finite, hE]
    exact hV
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  -- A primitive `n`th root of unity of `Kˢ` is fixed by `V`, so it lies in `E`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) n
  have hζE : ζ ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have h := congrArg (fun y : KummerCoeff K n ↦ ((y.toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K)) (hVN σ (by rwa [IntermediateField.fieldRange_val])
        (Additive.ofMul hζ.toRootsOfUnity))
    simpa using h
  exact h E (ζ := ⟨ζ, hζE⟩) (IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ E.val.injective)
    (absoluteGaloisGroupEquivFixingSubgroup K E E.val)

section OpenSubgroup

variable (hn : IsUnit (n : K)) (V : Subgroup (AbsoluteGaloisGroup K))
  (hV : IsOpen (V : Set (AbsoluteGaloisGroup K)))
  (hVN : ∀ v ∈ V, ∀ y : KummerCoeff K n, v • y = y)
  (A : Type) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction V A]
  [ContinuousSMul V A] [Finite A] (hA : ∀ a : A, n • a = 0) (hAV : ∀ (v : V) (a : A), v • a = a)

include hn hV hVN hA hAV

/-- *Tate's duality on an open subgroup acting trivially on $`\mu_n`.* Let {lean}`V` be an open
subgroup of $`G_K` acting trivially on $`\mu_n`, for {lean}`n` invertible in the local field
{lean}`K`. For every finite discrete {lean}`V`-module {lean}`A` killed by {lean}`n` on which
{lean}`V` acts trivially, the three duality maps
$`H^i(V, A) \to \operatorname{Hom}(H^{2-i}(V, \operatorname{Hom}(A, \mu_n)), H^2(V, \mu_n))` are
bijective. -/
theorem dualityMap_bijective_of_smul_kummerCoeff_eq_self :
    Function.Bijective (dualityMap0 V A (KummerCoeff K n)) ∧
      Function.Bijective (dualityMap1 V A (KummerCoeff K n)) ∧
        Function.Bijective (dualityMap2 V A (KummerCoeff K n)) := by
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  refine of_isOpen_of_smul_kummerCoeff_eq_self hn V hV hVN fun E _ _ _ _ ζ hζ φ ↦ ?_
  -- Through `ζ`, `μₙ` is the trivial `V`-module `ℤ/n`.
  let _ := trivialZModAction n V
  have : ContinuousSMul V (ZMod n) := ⟨continuous_snd⟩
  have htriv : ∀ (v : V) (m : ZMod n), v • m = m := fun _ _ ↦ rfl
  let f : KummerCoeff K n →+[V] ZMod n :=
    { (kummerCoeffAddEquivZMod hn).toAddMonoidHom with
      map_smul' := fun v y ↦ by
        rw [Subgroup.smul_def, hVN v v.property y, MonoidHom.id_apply, htriv] }
  have hf : Function.Bijective f := (kummerCoeffAddEquivZMod hn).bijective
  exact ⟨(dualityMap0_bijective_iff_of_bijective hf).2
      (dualityMap0_bijective_of_isPrimitiveRoot hζ φ htriv A hA hAV),
    (dualityMap1_bijective_iff_of_bijective hf).2
      (dualityMap1_bijective_of_isPrimitiveRoot hζ φ htriv A hA hAV),
    (dualityMap2_bijective_iff_of_bijective hf).2
      (dualityMap2_bijective_of_isPrimitiveRoot hζ φ htriv A hA hAV)⟩

/-- *Tate's duality on a module coinduced from an open subgroup acting trivially on $`\mu_n`.* Let
{lean}`V` be an open subgroup of $`G_K` acting trivially on $`\mu_n`, for {lean}`n` invertible in
the local field {lean}`K`, and {lean}`A` a finite discrete {lean}`V`-module killed by {lean}`n` on
which {lean}`V` acts trivially. Then the three duality maps of $`G_K` are bijective on
$`\operatorname{Coind}_V^{G_K} A`: by Shapiro's lemma they are those of {lean}`V` on {lean}`A`,
followed by corestriction on $`H^2(-, \mu_n)`, which is bijective. -/
theorem dualityMap_bijective_discreteCoind_kummerCoeff [V.FiniteIndex] :
    Function.Bijective
        (dualityMap0 (AbsoluteGaloisGroup K) (DiscreteCoind (AbsoluteGaloisGroup K) V A)
          (KummerCoeff K n)) ∧
      Function.Bijective
        (dualityMap1 (AbsoluteGaloisGroup K) (DiscreteCoind (AbsoluteGaloisGroup K) V A)
          (KummerCoeff K n)) ∧
        Function.Bijective
          (dualityMap2 (AbsoluteGaloisGroup K) (DiscreteCoind (AbsoluteGaloisGroup K) V A)
            (KummerCoeff K n)) := by
  have hcor := explicitCor2_kummerCoeff_bijective K hn V hV
  obtain ⟨h₀, h₁, h₂⟩ := dualityMap_bijective_of_smul_kummerCoeff_eq_self hn V hV hVN A hA hAV
  exact ⟨dualityMap0_bijective_discreteCoind_of_bijective _ V hV A _ hcor h₀,
    dualityMap1_bijective_discreteCoind_of_bijective _ V hV A _ hcor h₁,
    dualityMap2_bijective_discreteCoind_of_bijective _ V hV A _ hcor h₂⟩

end OpenSubgroup

section FiniteModule

variable (hn : IsUnit (n : K)) (V : Subgroup (AbsoluteGaloisGroup K))
  (hV : IsOpen (V : Set (AbsoluteGaloisGroup K)))
  (hVN : ∀ v ∈ V, ∀ y : KummerCoeff K n, v • y = y)
  (A : Type) [AddCommGroup A] [TopologicalSpace A]
  [DiscreteTopology A] [DistribMulAction (AbsoluteGaloisGroup K) A]
  [ContinuousSMul (AbsoluteGaloisGroup K) A] [Finite A] (hA : ∀ a : A, n • a = 0)
  (hAV : ∀ v ∈ V, ∀ a : A, v • a = a)

include hn hV hVN hA hAV

/-- The three duality maps of $`G_K` with coefficients in $`\mu_n` are bijective on {lean}`A` once
an open normal subgroup {lean}`V` acts trivially on {lean}`A` and on $`\mu_n`: dimension shifting
along $`0 \to A \to \operatorname{Coind}_V^{G_K} A \to C \to 0`, from Tate's duality on the
coinduced modules. -/
private theorem dualityMap_kummerCoeff_bijective_of_smul_eq_self [V.Normal] [V.FiniteIndex] :
    Function.Bijective (dualityMap0 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) ∧
      Function.Bijective (dualityMap1 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) ∧
        Function.Bijective (dualityMap2 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) :=
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  have e₂ : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n) ≃+ ZMod n :=
    explicitH2MuEquivZMod K hn
  have : Finite (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) A (KummerCoeff K n))) :=
    finite_H1_of_nsmul_eq_zero hn.ne_zero _ (InternalHom.nsmul_eq_zero_of_domain hA)
  have hcoind := fun (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (AbsoluteGaloisGroup K) B] [ContinuousSMul (AbsoluteGaloisGroup K) B]
      [Finite B] (hB : ∀ b : B, n • b = 0) (hBV : ∀ v ∈ V, ∀ b : B, v • b = b) ↦
    (dualityMap_bijective_discreteCoind_kummerCoeff hn V hV hVN B hB
      fun v b ↦ hBV v v.property b).imp_right (And.imp_right And.left)
  ⟨dualityMap0_bijective_of_bijective_discreteCoind (kummerCoeffAddEquivZMod hn) e₂ hVN hcoind A
      hA hAV,
    dualityMap1_bijective_of_injective_discreteCoind (kummerCoeffAddEquivZMod hn) e₂ hVN
      (fun B _ _ _ _ _ _ hB hBV ↦ ⟨(hcoind B hB hBV).1, (hcoind B hB hBV).2.1.1⟩) A hA hAV,
    dualityMap2_bijective_of_bijective_discreteCoind (kummerCoeffAddEquivZMod hn) e₂ hVN hcoind A
      hA hAV⟩

omit hV hVN hAV in
/-- The three duality maps of $`G_K` with coefficients in $`\mu_n` are bijective on {lean}`A`,
through an open normal subgroup acting trivially on {lean}`A` and on $`\mu_n`. -/
private theorem dualityMap_kummerCoeff_bijective :
    Function.Bijective (dualityMap0 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) ∧
      Function.Bijective (dualityMap1 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) ∧
        Function.Bijective (dualityMap2 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) :=
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  ((Set.finite_univ (α := KummerCoeff K n)).exists_openNormalSubgroup_smul_eq_self
    (G := AbsoluteGaloisGroup K)).elim fun W₁ h₁ ↦
  ((Set.finite_univ (α := A)).exists_openNormalSubgroup_smul_eq_self
    (G := AbsoluteGaloisGroup K)).elim fun W₂ h₂ ↦
  dualityMap_kummerCoeff_bijective_of_smul_eq_self hn (W₁ ⊓ W₂).toSubgroup (W₁ ⊓ W₂).isOpen
    (fun v hv y ↦ h₁ v hv.1 y trivial) A hA fun v hv a ↦ h₂ v hv.2 a trivial

omit hV hVN hAV in
/-- *Local Tate duality in degree zero.* Let {lean}`K` be a nonarchimedean local field and {lean}`n`
a natural number invertible in {lean}`K`. For every finite discrete $`G_K`-module {lean}`A` killed
by {lean}`n`, Tate's duality map
$`H^0(G_K, A) \to \operatorname{Hom}(H^2(G_K, \operatorname{Hom}(A, \mu_n)), H^2(G_K, \mu_n))` is
bijective. -/
theorem dualityMap0_kummerCoeff_bijective :
    Function.Bijective (dualityMap0 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) :=
  (dualityMap_kummerCoeff_bijective hn A hA).1

omit hV hVN hAV in
/-- *Local Tate duality in degree one.* Let {lean}`K` be a nonarchimedean local field and {lean}`n`
a natural number invertible in {lean}`K`. For every finite discrete $`G_K`-module {lean}`A` killed
by {lean}`n`, Tate's duality map
$`H^1(G_K, A) \to \operatorname{Hom}(H^1(G_K, \operatorname{Hom}(A, \mu_n)), H^2(G_K, \mu_n))` is
bijective. -/
theorem dualityMap1_kummerCoeff_bijective :
    Function.Bijective (dualityMap1 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) :=
  (dualityMap_kummerCoeff_bijective hn A hA).2.1

omit hV hVN hAV in
/-- *Local Tate duality in degree two.* Let {lean}`K` be a nonarchimedean local field and {lean}`n`
a natural number invertible in {lean}`K`. For every finite discrete $`G_K`-module {lean}`A` killed
by {lean}`n`, Tate's duality map
$`H^2(G_K, A) \to \operatorname{Hom}(H^0(G_K, \operatorname{Hom}(A, \mu_n)), H^2(G_K, \mu_n))` is
bijective. -/
theorem dualityMap2_kummerCoeff_bijective :
    Function.Bijective (dualityMap2 (AbsoluteGaloisGroup K) A (KummerCoeff K n)) :=
  (dualityMap_kummerCoeff_bijective hn A hA).2.2

end FiniteModule

end TauCeti.ClassFieldTheory
