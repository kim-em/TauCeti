/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Group.Subgroup.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting coinduction to a supplement

Let $`H` and $`K` be subgroups of a group $`G` and $`\sigma` a representation of $`H`. Restricting a
function in the coinduction {name}`Representation.coind` of σ along {name}`Subgroup.subtype` of H to
$`K` gives a function on $`K` that is left covariant under $`H \cap K`, that is, a function in the
coinduction from $`H \cap K` to $`K` of the restriction of $`\sigma`. This restriction map commutes
with right translation by $`K`.

If $`G = H K`, the restriction map is bijective: a function $`f` in the coinduction is determined by
its values on $`K` through $`f(h \cdot k) = \sigma(h, f(k))`, and every $`(H \cap K)`-covariant
function $`\varphi` on $`K` extends to $`G` by $`h \cdot k \mapsto \sigma(h, \varphi(k))`, which is
well defined because two decompositions $`h \cdot k = h' \cdot k'` differ by the element
$`h'^{-1} \cdot h = k' \cdot k^{-1}` of $`H \cap K`. So the restriction of
$`\operatorname{Ind}_H^G \sigma` to $`K` is $`\operatorname{Ind}_{H \cap K}^K \sigma`. This is the
case of a single double coset $`H \backslash G / K` of the Mackey restriction formula. For a
parabolic subgroup $`P` and a maximal compact subgroup $`K` of a reductive group with $`G = P K`
(the Iwasawa decomposition), it is the _compact picture_ of a representation induced from $`P`: its
vectors are the functions on $`K` covariant under $`P \cap K`.

For a topological group $`G` and an open subgroup $`K`, a vector is smooth for $`G` exactly when it
is smooth for $`K` ({name}`Representation.mem_smoothVectors_comp_subtype_iff`), so under $`G = H K`
restriction also identifies the smooth induction, the smooth vectors of
$`\operatorname{coind}(\sigma, \operatorname{subtype}(H))`, with the smooth vectors of the
coinduction from $`H \cap K` to $`K`.

The representation of $`H \cap K` is any $`\tau` that acts through $`\sigma`, rather than the
composite of $`\sigma` with the inclusion, so that a character of $`H` given by a different formula
on $`H \cap K` can be used directly.

## Main definitions

* {forward}`Representation.coindRes` applied to σ, τ and hτ: restriction to $`K` of the coinduction
  {name}`Representation.coind` of σ along {name}`Subgroup.subtype` of H, a $`K`-equivariant map to
  the coinduction of $`\tau` from $`H \cap K` to $`K`.
* {forward}`Representation.coindResEquivOfMulEqUniv` applied to σ, τ, hτ and hHK: under
  $`G = H K`, this restriction is an isomorphism of representations of $`K`.

## Main results

* {forward}`Representation.coindRes_injective`: under $`G = H K`, a coinduced function is determined
  by its restriction to $`K`.
* {forward}`Representation.coindRes_surjective`: under $`G = H K`, every $`(H \cap K)`-covariant
  function on $`K` extends to a function in the coinduction.
* {forward}`Representation.coindResEquivOfMulEqUniv_symm_apply_mul`: the extension takes the value
  $`\sigma(h, \varphi(k))` at $`h \cdot k` (and $`\varphi k` at $`k`,
  {forward}`Representation.coindResEquivOfMulEqUniv_symm_apply`).
* {forward}`Representation.coindRes_mem_smoothVectors_iff`,
  {forward}`Representation.coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff`: for $`K` open and
  $`G = H K`, a coinduced function is smooth exactly when its restriction to $`K` is, so restriction
  identifies smooth induction $`\operatorname{Ind}_H^G \sigma` with the smooth vectors of
  $`\operatorname{Ind}_{H \cap K}^K \sigma`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4 and §3.1.
* C. Bushnell and G. Henniart, _The local Langlands conjecture for GL(2)_, §2.4.
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W) (τ : Representation A ↥(H ⊓ K) W)

/-- The restriction to {lean}`K` of a function in the coinduction {lean}`σ.coind H.subtype` lies in
the coinduction to {lean}`K` of a representation {lean}`τ` of $`H \cap K` acting through {lean}`σ`.
-/
theorem comp_subtype_mem_coindV (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (f : σ.coindV H.subtype) :
    f.val ∘ K.subtype ∈ τ.coindV (Subgroup.inclusion inf_le_right) := fun x k ↦ by
  simpa [hτ] using f.property (Subgroup.inclusion inf_le_left x) k

/-- *Restriction of coinduction to {lean}`K`.* For a representation {lean}`τ` of $`H \cap K` acting
through {lean}`σ`, restricting functions on {lean}`G` to {lean}`K` is a {lean}`K`-equivariant map
from the coinduction {lean}`σ.coind H.subtype`, restricted to {lean}`K`, to the coinduction of
{lean}`τ` from $`H \cap K` to {lean}`K`. -/
def coindRes (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x)) :
    Representation.IntertwiningMap ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) where
  toFun f := ⟨f.val ∘ K.subtype, σ.comp_subtype_mem_coindV τ hτ f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  isIntertwining' _ := rfl

variable {σ τ}

/-- {name}`coindRes` restricts a function on {lean}`G` to {lean}`K`. -/
@[simp]
theorem coindRes_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (f : σ.coindV H.subtype) (k : K) :
    (coindRes σ τ hτ f).val k = f.val k :=
  (rfl)

/-- *A coinduced function is determined by its restriction to a supplement.* Under $`G = H K`, two
functions in the coinduction {lean}`σ.coind H.subtype` with the same values on {lean}`K` are equal.
-/
theorem coindRes_injective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Injective (coindRes σ τ hτ) := by
  intro f₁ f₂ hf
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨h, k, rfl⟩ := Subgroup.exists_mul_eq_of_mul_eq_univ hHK g
  have hk' := congrArg (fun φ ↦ φ.val k) hf
  simp only [coindRes_apply] at hk'
  rw [← Subgroup.coe_subtype, f₁.property, f₂.property, hk']

/-- Two decompositions $`h \cdot k = h' \cdot k'` with $`h, h' \in H` and $`k, k' \in K` give the
same value {lean}`σ h (φ k) = σ h' (φ k')` for an $`(H \cap K)`-covariant function {lean}`φ` on
{lean}`K`. -/
private theorem apply_eq_of_mul_eq (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) {h h' : H} {k k' : K}
    (hkk : (h * k : G) = h' * k') : σ h (φ.val k) = σ h' (φ.val k') := by
  -- `h'⁻¹ * h = k' * k⁻¹` lies in `H ∩ K`
  have hx : (h' : G)⁻¹ * h = k' * (k : G)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hkk, mul_inv_cancel_right]
  let x : ↥(H ⊓ K) := ⟨h'⁻¹ * h, (h'⁻¹ * h).property, by simpa [hx] using (k' * k⁻¹).property⟩
  have hk' : k' = Subgroup.inclusion inf_le_right x * k := Subtype.ext (by simp [x, hx])
  have hh : h = h' * Subgroup.inclusion inf_le_left x := Subtype.ext (by simp [x])
  rw [hk', φ.property x k, hτ, hh, map_mul, mul_apply_eq_comp]

/-- *Extension from a supplement.* Under $`G = H K`, every $`(H \cap K)`-covariant function on
{lean}`K` is the restriction of a function in the coinduction {lean}`σ.coind H.subtype`. -/
theorem coindRes_surjective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Surjective (coindRes σ τ hτ) := by
  classical
  intro φ
  have hdec := Subgroup.exists_mul_eq_of_mul_eq_univ hHK
  -- extend by `h * k ↦ σ h (φ k)` along a chosen decomposition of each element
  let f : G → W := fun g ↦ σ (hdec g).choose (φ.val (hdec g).choose_spec.choose)
  have hf (h : H) (k : K) : f (h * k) = σ h (φ.val k) :=
    apply_eq_of_mul_eq hτ φ (hdec _).choose_spec.choose_spec
  refine ⟨⟨f, fun h₀ g ↦ ?_⟩, Subtype.ext (funext fun k ↦ ?_)⟩
  · obtain ⟨h, k, rfl⟩ := hdec g
    simp only [Subgroup.coe_subtype]
    rw [← mul_assoc, ← Subgroup.coe_mul, hf, hf, map_mul, mul_apply_eq_comp]
  · simpa using hf 1 k

/-- Under $`G = H K`, restriction to {lean}`K` is a bijection from the coinduction
{lean}`σ.coind H.subtype` onto the $`(H \cap K)`-covariant functions on {lean}`K`. -/
theorem coindRes_bijective (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Function.Bijective (coindRes σ τ hτ) :=
  ⟨coindRes_injective hτ hHK, coindRes_surjective hτ hHK⟩

variable (σ τ) in
/-- *Restriction of coinduction to a supplement.* If $`G = H K`, restricting functions to {lean}`K`
identifies the coinduction {lean}`σ.coind H.subtype`, restricted to {lean}`K`, with the coinduction
to {lean}`K` of a representation {lean}`τ` of $`H \cap K` acting through {lean}`σ`. -/
noncomputable def coindResEquivOfMulEqUniv
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    Representation.Equiv ((σ.coind H.subtype).comp K.subtype)
      (τ.coind (Subgroup.inclusion inf_le_right)) :=
  { coindRes σ τ hτ,
    LinearEquiv.ofBijective (coindRes σ τ hτ).toLinearMap (coindRes_bijective hτ hHK) with }

/-- {name}`coindResEquivOfMulEqUniv` restricts a function on {lean}`G` to {lean}`K`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_apply (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (f : σ.coindV H.subtype) (k : K) :
    (coindResEquivOfMulEqUniv σ τ hτ hHK f).val k = f.val k :=
  (rfl)

/-- The isomorphism {name}`coindResEquivOfMulEqUniv` is the restriction map {name}`coindRes`. -/
theorem coe_coindResEquivOfMulEqUniv (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    ⇑(coindResEquivOfMulEqUniv σ τ hτ hHK) = coindRes σ τ hτ :=
  (rfl)

/-- The inverse of {name}`coindResEquivOfMulEqUniv` extends an $`(H \cap K)`-covariant function
{lean}`φ` on {lean}`K` by $`h \cdot k \mapsto \sigma(h, \varphi(k))`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_symm_apply_mul
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) (h : H) (k : K) :
    ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).val (h * k) = σ h (φ.val k) := by
  rw [← Subgroup.coe_subtype, ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).property,
    ← coindResEquivOfMulEqUniv_apply hτ hHK, Equiv.apply_symm_apply]

/-- The inverse of {name}`coindResEquivOfMulEqUniv` extends an $`(H \cap K)`-covariant function
{lean}`φ` on {lean}`K`: its value at $`k \in K` is {lean}`φ k`. -/
@[simp]
theorem coindResEquivOfMulEqUniv_symm_apply
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    (φ : τ.coindV (Subgroup.inclusion inf_le_right)) (k : K) :
    ((coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ).val k = φ.val k := by
  rw [← coindResEquivOfMulEqUniv_apply hτ hHK, Equiv.apply_symm_apply]

/-! ### Smooth vectors -/

section SmoothVectors

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- *Smoothness in the compact picture.* For an open subgroup {lean}`K` with $`G = H K`, a function
in the coinduction {lean}`σ.coind H.subtype` is smooth for {lean}`G` exactly when its restriction to
{lean}`K` is smooth for {lean}`K`. -/
theorem coindRes_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ) {f : σ.coindV H.subtype} :
    coindRes σ τ hτ f ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors ↔
      f ∈ (σ.coind H.subtype).smoothVectors := by
  rw [← coe_coindResEquivOfMulEqUniv hτ hHK, ← mem_smoothVectors_comp_subtype_iff _ hK,
    mem_smoothVectors_iff, mem_smoothVectors_iff, Equiv.stabilizer_apply]

/-- *Smoothness of the extension from the compact picture.* For an open subgroup {lean}`K` with
$`G = H K`, the extension to {lean}`G` of an $`(H \cap K)`-covariant function {lean}`φ` on {lean}`K`
is smooth for {lean}`G` exactly when {lean}`φ` is smooth for {lean}`K`. -/
theorem coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff (hK : IsOpen (K : Set G))
    (hτ : ∀ x, τ x = σ (Subgroup.inclusion inf_le_left x))
    (hHK : (H : Set G) * (K : Set G) = Set.univ)
    {φ : τ.coindV (Subgroup.inclusion inf_le_right)} :
    (coindResEquivOfMulEqUniv σ τ hτ hHK).symm φ ∈ (σ.coind H.subtype).smoothVectors ↔
      φ ∈ (τ.coind (Subgroup.inclusion inf_le_right)).smoothVectors := by
  rw [← coindRes_mem_smoothVectors_iff hK hτ hHK, ← coe_coindResEquivOfMulEqUniv hτ hHK,
    Equiv.apply_symm_apply]

end SmoothVectors

end Representation
