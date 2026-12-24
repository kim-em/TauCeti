/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Topology.Homeomorph.Semiconj
import scripts.DocRoles

set_option doc.verso true

/-!
# The group of self-diffeomorphisms

Mathlib's {name}`Diffeomorph` (with models $`I`, $`I'`, manifolds $`M`, $`M'` and smoothness $`n`)
is the type of $`C^n` diffeomorphisms between two manifolds, with composition
({name}`Diffeomorph.trans`), inverse ({name}`Diffeomorph.symm`), and the identity
({name}`Diffeomorph.refl`) already in place. When the source and target coincide these assemble into
a group: this file equips the self-diffeomorphisms {forward_lean}`M ≃ₘ^n⟮I, I⟯ M` with
{name}`One`, {name}`Mul`, and {name}`Inv` instances and proves the {name}`Group` axioms, exactly
as Mathlib does for {name}`Equiv.Perm` ({module}`Mathlib.Algebra.Group.End`). The multiplication
is $`f \cdot g` given by {name}`Diffeomorph.trans` of $`g` and $`f`, so that $`f \cdot g` acts as
the function composition $`f \circ g`, matching the {name}`Equiv.Perm` convention.

For $`n = \infty` this is the group $`\operatorname{Diff}(M)`, that is
{forward_lean}`M ≃ₘ^∞⟮I, I⟯ M`, under composition, the underlying group of the topological group
$`\operatorname{Diff}(M)` whose homotopy type the Smale conjecture \[Kir97, Problem 4.34\] is about.
This file stops at the bare group structure; for a compact Hausdorff manifold with a locally compact
model space, the weak Whitney topology makes it a topological group
({name (scope := "TauCeti.Geometry.Diffeomorphism.Inversion")}`Diffeomorph.isTopologicalGroup`, in
{module -checked}`TauCeti.Geometry.Diffeomorphism.Inversion`). The construction works for every
smoothness exponent $`n`.

## Main definitions

* {forward}`TauCeti.Diff` applied to $`I`, $`M`, $`n`: an abbreviation for the group
  {forward_lean}`M ≃ₘ^n⟮I, I⟯ M` of $`C^n` self-diffeomorphisms of $`M`.
* the {name}`One`, {name}`Mul`, {name}`Inv`, and {name}`Group` instances on
  {forward_lean}`M ≃ₘ^n⟮I, I⟯ M`.
* {forward}`Diffeomorph.toPerm`: the forgetful group homomorphism to the underlying permutation
  group {forward_lean}`Equiv.Perm M`, which is injective.
* {forward}`Diffeomorph.toHomeomorphHom`: the forgetful group homomorphism to the underlying
  homeomorphism group, which is injective.
* {forward}`TauCeti.Diff.ofLE`: the forgetful group homomorphism from
  $`\operatorname{Diff}(I, M, n)` to $`\operatorname{Diff}(I, M, m)` for $`m \le n`, which is
  injective.

## Main results

* {forward}`Diffeomorph.mul_apply` / {name}`one_apply` / {name}`inv_apply` and the companions
  {forward}`Diffeomorph.coe_mul`, {forward}`Diffeomorph.coe_one` and {forward}`Diffeomorph.coe_inv`:
  the group operations act by composition, the identity, and the inverse diffeomorphism.
* {forward}`Diffeomorph.prodComm_mul_prodComm`: the factor swap of $`M \times M` is an involution.
* {forward}`Diffeomorph.contMDiff_mul_apply`, {forward}`Diffeomorph.contMDiff_list_prod_apply`:
  pointwise products of jointly smooth families of self-diffeomorphisms are jointly smooth.
* {forward}`Diffeomorph.contMDiff_zpow_apply`: the integer powers of a jointly smooth family of
  self-diffeomorphisms with jointly smooth inverses are jointly smooth.
* {forward}`Function.Semiconj.diffeomorph_zpow_right`: a map intertwining two self-diffeomorphisms
  intertwines all of their integer powers.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

namespace Diffeomorph

/-- The identity diffeomorphism is the unit of the self-diffeomorphism group. -/
instance instOne : One (M ≃ₘ^n⟮I, I⟯ M) where one := Diffeomorph.refl I M n

/-- Multiplication of self-diffeomorphisms is composition: $`f \cdot g` follows $`g` then $`f`, so
that it acts as $`f \circ g`, matching the {name}`Equiv.Perm` convention. -/
instance instMul : Mul (M ≃ₘ^n⟮I, I⟯ M) where mul f g := g.trans f

/-- The inverse in the self-diffeomorphism group is the inverse diffeomorphism. -/
instance instInv : Inv (M ≃ₘ^n⟮I, I⟯ M) where inv f := f.symm

/-- Composition of diffeomorphisms is associative. -/
theorem trans_assoc {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {H' : Type*} [TopologicalSpace H'] {G : Type*} [TopologicalSpace G]
    {G' : Type*} [TopologicalSpace G'] {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
    {J' : ModelWithCorners 𝕜 F' G'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
    (f : M ≃ₘ^n⟮I, I'⟯ M') (g : M' ≃ₘ^n⟮I', J⟯ N) (h : N ≃ₘ^n⟮J, J'⟯ N') :
    (f.trans g).trans h = f.trans (g.trans h) :=
  Diffeomorph.ext fun _ => rfl

/-- The $`C^n` self-diffeomorphisms of {lean}`M` form a group under composition, with multiplication
acting as function composition. -/
instance instGroup : Group (M ≃ₘ^n⟮I, I⟯ M) where
  mul_assoc _ _ _ := (trans_assoc _ _ _).symm
  one_mul := Diffeomorph.trans_refl
  mul_one := Diffeomorph.refl_trans
  inv_mul_cancel := Diffeomorph.self_trans_symm

/-- The unit of the self-diffeomorphism group is the identity diffeomorphism. -/
theorem one_def : (1 : M ≃ₘ^n⟮I, I⟯ M) = Diffeomorph.refl I M n := rfl

/-- Multiplication in the self-diffeomorphism group is {name}`Diffeomorph.trans` in composition
order. -/
theorem mul_def (f g : M ≃ₘ^n⟮I, I⟯ M) : f * g = g.trans f := rfl

/-- Inversion in the self-diffeomorphism group is the inverse diffeomorphism. -/
theorem inv_def (f : M ≃ₘ^n⟮I, I⟯ M) : f⁻¹ = f.symm := rfl

/-- The unit self-diffeomorphism coerces to the identity function. -/
@[simp]
theorem coe_one : ⇑(1 : M ≃ₘ^n⟮I, I⟯ M) = id := rfl

/-- Multiplication of self-diffeomorphisms coerces to function composition. -/
@[simp]
theorem coe_mul (f g : M ≃ₘ^n⟮I, I⟯ M) : ⇑(f * g) = f ∘ g := rfl

/-- The inverse self-diffeomorphism coerces to the inverse diffeomorphism. -/
@[simp]
theorem coe_inv (f : M ≃ₘ^n⟮I, I⟯ M) : ⇑(f⁻¹) = f.symm := rfl

/-- A natural power of a self-diffeomorphism coerces to the iterate of the underlying function. -/
theorem coe_pow (f : M ≃ₘ^n⟮I, I⟯ M) (j : ℕ) : ⇑(f ^ j) = (⇑f)^[j] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, coe_mul, ih, Function.iterate_succ]

/-- The inverse of a natural power of a self-diffeomorphism coerces to the iterate of the
inverse function. -/
theorem coe_symm_pow (f : M ≃ₘ^n⟮I, I⟯ M) (j : ℕ) : ⇑(f ^ j).symm = (⇑f.symm)^[j] := by
  rw [← inv_def, ← inv_pow, coe_pow, coe_inv]

/-- A natural power of a self-diffeomorphism maps a set into itself when the diffeomorphism
does. -/
theorem mapsTo_pow {f : M ≃ₘ^n⟮I, I⟯ M} {s : Set M} (hf : Set.MapsTo f s s) (j : ℕ) :
    Set.MapsTo (f ^ j) s s := by
  rw [coe_pow]
  exact hf.iterate j

/-- Multiplication of self-diffeomorphisms acts by applying the right factor, then the left. -/
@[simp]
theorem mul_apply (f g : M ≃ₘ^n⟮I, I⟯ M) (x : M) : (f * g) x = f (g x) := rfl

/-- The unit self-diffeomorphism fixes every point. -/
@[simp]
theorem one_apply (x : M) : (1 : M ≃ₘ^n⟮I, I⟯ M) x = x := rfl

/-- The inverse in the self-diffeomorphism group acts as the inverse diffeomorphism. -/
@[simp]
theorem inv_apply (f : M ≃ₘ^n⟮I, I⟯ M) (x : M) : f⁻¹ x = f.symm x := rfl

/-- The underlying equivalence of the unit self-diffeomorphism is the unit permutation. -/
@[simp]
theorem toEquiv_one : (1 : M ≃ₘ^n⟮I, I⟯ M).toEquiv = 1 := rfl

/-- The underlying equivalence preserves multiplication of self-diffeomorphisms. -/
@[simp]
theorem toEquiv_mul (f g : M ≃ₘ^n⟮I, I⟯ M) : (f * g).toEquiv = f.toEquiv * g.toEquiv := rfl

/-- The underlying equivalence preserves inversion of self-diffeomorphisms. -/
@[simp]
theorem toEquiv_inv (f : M ≃ₘ^n⟮I, I⟯ M) : (f⁻¹).toEquiv = f.toEquiv⁻¹ := rfl

/-- *The factor swap is an involution* in the diffeomorphism group of $`M \times M`. -/
@[simp]
theorem prodComm_mul_prodComm : prodComm I I M M n * prodComm I I M M n = 1 :=
  Diffeomorph.ext fun _ ↦ rfl

/-- The forgetful group homomorphism from the self-diffeomorphism group to the permutation group of
the underlying set, sending a diffeomorphism to its underlying equivalence. -/
def toPerm : (M ≃ₘ^n⟮I, I⟯ M) →* Equiv.Perm M where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The forgetful homomorphism to permutations sends a diffeomorphism to its underlying
equivalence. -/
@[simp]
theorem toPerm_apply (f : M ≃ₘ^n⟮I, I⟯ M) : toPerm f = f.toEquiv := (rfl)

/-- The forgetful homomorphism to permutations is injective. -/
theorem toPerm_injective : Function.Injective (toPerm : (M ≃ₘ^n⟮I, I⟯ M) → Equiv.Perm M) :=
  Diffeomorph.toEquiv_injective

/-- The forgetful group homomorphism from self-diffeomorphisms to self-homeomorphisms. -/
def toHomeomorphHom : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₜ M) where
  toFun f := f.toHomeomorph
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The forgetful homomorphism to self-homeomorphisms sends a diffeomorphism to its underlying
homeomorphism. -/
@[simp]
theorem toHomeomorphHom_apply (f : M ≃ₘ^n⟮I, I⟯ M) :
    toHomeomorphHom f = f.toHomeomorph := (rfl)

/-- The forgetful homomorphism to self-homeomorphisms is injective. -/
theorem toHomeomorphHom_injective :
    Function.Injective (toHomeomorphHom : (M ≃ₘ^n⟮I, I⟯ M) → (M ≃ₜ M)) :=
  fun _ _ h ↦ Diffeomorph.ext fun x ↦ DFunLike.congr_fun h x

/-- Forgetting smoothness preserves integer powers of self-diffeomorphisms. -/
@[simp]
theorem toHomeomorph_zpow (f : M ≃ₘ^n⟮I, I⟯ M) (k : ℤ) :
    (f ^ k).toHomeomorph = f.toHomeomorph ^ k :=
  map_zpow toHomeomorphHom f k

/-- The integer powers of the inverse of the homeomorphism underlying a self-diffeomorphism
{lean}`f` act as the corresponding powers of $`f^{-1}`. -/
theorem toHomeomorph_symm_zpow_apply (f : M ≃ₘ^n⟮I, I⟯ M) (k : ℤ) (x : M) :
    (f.toHomeomorph.symm ^ k) x = (f ^ (-k)) x := by
  calc
    (f.toHomeomorph.symm ^ k) x = ((f⁻¹) ^ k) x := by
      simpa only [inv_def, symm_toHomeomorph, coe_toHomeomorph] using
        congrArg (fun g : M ≃ₜ M ↦ g x) (toHomeomorph_zpow (f⁻¹) k).symm
    _ = (f ^ (-k)) x := by rw [inv_zpow']

section SmoothFamily

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {m : ℕ∞ω}

/-- The pointwise product of two jointly $`C^m` families of self-diffeomorphisms is jointly
$`C^m`. -/
theorem contMDiff_mul_apply {f g : P → M ≃ₘ^n⟮I, I⟯ M}
    (hf : ContMDiff (I'.prod I) I m fun q : P × M ↦ f q.1 q.2)
    (hg : ContMDiff (I'.prod I) I m fun q : P × M ↦ g q.1 q.2) :
    ContMDiff (I'.prod I) I m fun q : P × M ↦ (f q.1 * g q.1) q.2 :=
  hf.comp (contMDiff_fst.prodMk hg)

/-- The pointwise product of a finite list of jointly $`C^m` families of self-diffeomorphisms is
jointly $`C^m`. -/
theorem contMDiff_list_prod_apply (l : List (P → M ≃ₘ^n⟮I, I⟯ M))
    (hl : ∀ f ∈ l, ContMDiff (I'.prod I) I m fun q : P × M ↦ f q.1 q.2) :
    ContMDiff (I'.prod I) I m fun q : P × M ↦ (l.map (· q.1)).prod q.2 := by
  induction l with
  | nil => exact contMDiff_snd
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact contMDiff_mul_apply (g := fun p ↦ (l.map (· p)).prod) (hl f List.mem_cons_self)
      (ih fun g hg ↦ hl g (List.mem_cons_of_mem f hg))

/-- The integer powers of a jointly $`C^m` family of self-diffeomorphisms whose inverses are also
jointly $`C^m` are jointly $`C^m`. -/
theorem contMDiff_zpow_apply {f : P → M ≃ₘ^n⟮I, I⟯ M}
    (hf : ContMDiff (I'.prod I) I m fun q : P × M ↦ f q.1 q.2)
    (hf' : ContMDiff (I'.prod I) I m fun q : P × M ↦ (f q.1).symm q.2) (k : ℤ) :
    ContMDiff (I'.prod I) I m fun q : P × M ↦ (f q.1 ^ k) q.2 := by
  induction k using Int.induction_on with
  | zero => simpa using contMDiff_snd
  | succ k ih =>
    simpa only [zpow_add_one] using contMDiff_mul_apply (f := fun p ↦ f p ^ (k : ℤ)) ih hf
  | pred k ih =>
    simpa only [zpow_sub_one] using
      contMDiff_mul_apply (f := fun p ↦ f p ^ (-k : ℤ)) (g := fun p ↦ (f p)⁻¹) ih hf'

end SmoothFamily

end Diffeomorph

/-- A map intertwining two self-diffeomorphisms also intertwines all of their integer powers. The
two manifolds may be modelled over different fields. -/
theorem Function.Semiconj.diffeomorph_zpow_right {𝕜' : Type*} [NontriviallyNormedField 𝕜']
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜' E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜' E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {n' : ℕ∞ω}
    {f : M ≃ₘ^n⟮I, I⟯ M} {g : M' ≃ₘ^n'⟮I', I'⟯ M'} {u : M → M'}
    (h : Function.Semiconj u f g) (k : ℤ) : Function.Semiconj u ⇑(f ^ k) ⇑(g ^ k) := by
  have h' := Function.Semiconj.homeomorph_zpow_right (f := f.toHomeomorph)
    (g := g.toHomeomorph) h k
  rwa [← Diffeomorph.toHomeomorph_zpow, ← Diffeomorph.toHomeomorph_zpow,
    Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_toHomeomorph] at h'

namespace TauCeti

/-- {lean}`Diff I M n` is the group of $`C^n` self-diffeomorphisms of the manifold {lean}`M`
modelled on {lean}`I`, under composition. With $`n = \infty` this is the group underlying the
diffeomorphism group $`\operatorname{Diff}(M)`. -/
abbrev Diff (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (n : ℕ∞ω) : Type _ := M ≃ₘ^n⟮I, I⟯ M

/-- The forgetful group homomorphism from $`C^n` to $`C^m` self-diffeomorphisms, for $`m \le n`. -/
def Diff.ofLE {m : ℕ∞ω} (hmn : m ≤ n) : Diff I M n →* Diff I M m where
  toFun f := ⟨f.toEquiv, f.contMDiff.of_le hmn, f.symm.contMDiff.of_le hmn⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The forgetful homomorphism does not change the underlying map. -/
@[simp] theorem Diff.coe_ofLE {m : ℕ∞ω} (hmn : m ≤ n) (f : Diff I M n) :
    ⇑(Diff.ofLE hmn f) = f := (rfl)

/-- The forgetful homomorphism does not change the underlying inverse map. -/
@[simp] theorem Diff.coe_ofLE_symm {m : ℕ∞ω} (hmn : m ≤ n) (f : Diff I M n) :
    ⇑(Diff.ofLE hmn f).symm = f.symm := (rfl)

/-- The forgetful homomorphisms are injective. -/
theorem Diff.ofLE_injective {m : ℕ∞ω} (hmn : m ≤ n) :
    Function.Injective (Diff.ofLE (I := I) (M := M) hmn) :=
  fun _ _ h ↦ Diffeomorph.ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- Forgetting to the same smoothness level is the identity. -/
@[simp] theorem Diff.ofLE_rfl : Diff.ofLE (I := I) (M := M) (le_refl n) = MonoidHom.id _ := (rfl)

/-- Forgetting smoothness in two steps is forgetting it in one. -/
@[simp] theorem Diff.ofLE_ofLE {l m : ℕ∞ω} (hlm : l ≤ m) (hmn : m ≤ n) (f : Diff I M n) :
    Diff.ofLE hlm (Diff.ofLE hmn f) = Diff.ofLE (hlm.trans hmn) f := (rfl)

end TauCeti
