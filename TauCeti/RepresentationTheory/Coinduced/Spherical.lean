/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RepresentationTheory.EquivariantExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Spherical vectors in coinduced representations under an Iwasawa decomposition

Let $`G` be a group with subgroups $`H` and $`K` satisfying the Iwasawa decomposition
$`\forall g \in G, \exists h \in H, \exists k \in K, g = h \cdot k`. For any $`H`-representation
$`\sigma`, a {name}`Representation` of $`H` on $`W` over $`A`, a $`K`-fixed vector $`f` in the
coinduction $`\sigma` coinduced along {name}`Subgroup.subtype` of $`H`
({name}`Representation.coind`) is uniquely determined by its value $`f(1)` at the identity, via
$`f(h \cdot k) = \sigma(h, f(1))`; conversely, every $`(H \cap K)`-fixed vector $`w : W` extends
uniquely to a $`K`-fixed vector of $`\operatorname{Coind}_H^G \sigma`.

When $`W = A` (a one-dimensional representation of $`H`), if a $`K`-fixed vector $`v_0` with
$`v_0 1 = 1` exists (for instance when $`\sigma` is trivial on $`H \cap K`, by
{forward}`Representation.existsUnique_coindV_le_stabilizer_val_one_eq`), the $`K`-invariants form
the line $`A \cdot v_0`. Consequently, every $`G`-equivariant map $`\Upsilon` from $`\rho` to
$`\sigma` coinduced along {name}`Subgroup.subtype` of $`H` sends every $`K`-fixed vector $`x` to
$`(\Upsilon x 1) \cdot v_0`; and whenever $`\Upsilon x 1` is a unit (in particular, nonzero over a
field), the range of $`\Upsilon` contains every $`K`-fixed vector of
$`\operatorname{Coind}_H^G \sigma`, so any subrepresentation containing a $`K`-fixed vector with
unit value at $`1` contains all $`K`-fixed vectors.

## Main results

* {forward}`Representation.coindV_val_mul_of_le_stabilizer`: for a $`K`-fixed vector $`f` of
  $`\operatorname{Coind}_H^G \sigma`, $`f(h \cdot k) = \sigma(h, f(1))` for $`h \in H` and
  $`k \in K`.
* {forward}`Representation.coindV_eq_of_val_one_eq`: under $`H \cdot K = G`, a $`K`-fixed vector of
  $`\operatorname{Coind}_H^G \sigma` is uniquely determined by its value at $`1`.
* {forward}`Representation.exists_coindV_le_stabilizer_val_one_eq`: every $`(H \cap K)`-fixed vector
  $`w : W` extends to a $`K`-fixed vector of $`\operatorname{Coind}_H^G \sigma`.
* {forward}`Representation.existsUnique_coindV_le_stabilizer_val_one_eq`: under $`H \cdot K = G`,
  every $`(H \cap K)`-fixed vector $`w : W` extends uniquely to a $`K`-fixed vector of
  $`\operatorname{Coind}_H^G \sigma`.
* {forward}`Representation.coindV_eq_smul_of_val_one_eq_one`: for $`\sigma`, a
  {name}`Representation` of $`H` on $`A` over $`A`, every $`K`-fixed vector $`f` equals
  $`f 1 \cdot v_0` for any $`K`-fixed $`v_0` with $`v_0 1 = 1`.
* {forward}`Representation.IntertwiningMap.apply_eq_smul_of_val_one_eq_one`: a $`G`-equivariant map
  $`\Upsilon` into $`\sigma` coinduced along {name}`Subgroup.subtype` of $`H`
  ({name}`Representation.coind`) satisfies $`\Upsilon x = (\Upsilon x 1) \cdot v_0` for every
  $`K`-fixed vector $`x`.
* {forward}`Representation.IntertwiningMap.mem_range_toLinearMap_of_isUnit_val_one`: if
  $`\Upsilon x 1` is a unit for some $`K`-fixed $`x`, then every $`K`-fixed vector of
  $`\operatorname{Coind}_H^G \sigma` lies in the range of the underlying linear map
  ({name}`Representation.IntertwiningMap.toLinearMap`) of $`\Upsilon`.
* {forward}`Subrepresentation.mem_of_le_stabilizer_of_isUnit_val_one`: any subrepresentation of
  $`\operatorname{Coind}_H^G \sigma` containing a $`K`-fixed vector with unit value at $`1` contains
  every $`K`-fixed vector.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* C. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.4.
-/

public section

namespace Representation

section Algebraic

variable {A G W : Type*} [Semiring A] [Group G] [AddCommMonoid W] [Module A W]
  {H K : Subgroup G} (σ : Representation A H W)

/-- For a {lean}`K`-fixed vector {lean}`f` of {lean}`σ.coind H.subtype`, its value at $`h \cdot k`
($`h \in H`, $`k \in K`) is {lean}`σ h (f 1)`. -/
theorem coindV_val_mul_of_le_stabilizer {f : σ.coindV H.subtype}
    (hf : K ≤ (σ.coind H.subtype).stabilizer f) (h : H) {k : G} (hk : k ∈ K) :
    f.val (h * k) = σ h (f.val 1) := by
  have hk' : f.val k = f.val 1 := by
    simpa [coe_coind_apply] using congrArg (fun g : σ.coindV H.subtype ↦ g.val 1) (hf hk)
  simpa [hk'] using f.property h k

/-- *Uniqueness of {lean}`K`-fixed vectors in coinduction.* Under the Iwasawa decomposition
$`H \cdot K = G`, two {lean}`K`-fixed vectors of {lean}`σ.coind H.subtype` with the same value at
$`1` are equal. -/
theorem coindV_eq_of_val_one_eq (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {f₁ f₂ : σ.coindV H.subtype} (hf₁ : K ≤ (σ.coind H.subtype).stabilizer f₁)
    (hf₂ : K ≤ (σ.coind H.subtype).stabilizer f₂) (h1 : f₁.val 1 = f₂.val 1) : f₁ = f₂ := by
  refine Subtype.ext (funext fun g ↦ ?_)
  obtain ⟨h, hh, k, hk, rfl⟩ := hHK g
  rw [σ.coindV_val_mul_of_le_stabilizer hf₁ ⟨h, hh⟩ hk,
    σ.coindV_val_mul_of_le_stabilizer hf₂ ⟨h, hh⟩ hk, h1]

/-- *Existence of a {lean}`K`-fixed vector in coinduction with prescribed value at $`1`.* Every
vector $`w : W` fixed by $`H \cap K` is the value at $`1` of a {lean}`K`-fixed vector of
{lean}`σ.coind H.subtype`. -/
theorem exists_coindV_le_stabilizer_val_one_eq {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃ f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  have hcompat : σ.CosetCompatible H.subtype (fun _ : Unit ↦ (1 : G)) K (fun _ ↦ w) :=
    (σ.cosetCompatible_iff H.subtype _ K _).2 fun h _ _ hh ↦ hw h (by simpa using hh)
  refine ⟨⟨σ.cosetExtension H.subtype (fun _ : Unit ↦ (1 : G)) K (fun _ ↦ w),
      mem_coindV.2 (σ.cosetExtension_mul_left H.subtype _ K _ hcompat)⟩,
    fun k hk ↦ mem_stabilizer.2 (Subtype.ext (funext fun g ↦
      σ.cosetExtension_mul_right H.subtype _ K _ g hk)),
    σ.cosetExtension_apply_map H.subtype _ K _ hcompat ()⟩

/-- *Existence and uniqueness of {lean}`K`-fixed vectors in coinduction.* Under $`H \cdot K = G`,
every vector $`w : W` fixed by $`H \cap K` extends uniquely to a {lean}`K`-fixed vector of
{lean}`σ.coind H.subtype`. -/
theorem existsUnique_coindV_le_stabilizer_val_one_eq
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {w : W}
    (hw : ∀ h : H, (h : G) ∈ K → σ h w = w) :
    ∃! f : σ.coindV H.subtype, K ≤ (σ.coind H.subtype).stabilizer f ∧ f.val 1 = w := by
  obtain ⟨f, hf, h1⟩ := σ.exists_coindV_le_stabilizer_val_one_eq hw
  exact ⟨f, ⟨hf, h1⟩, fun f' ⟨hf', h1'⟩ ↦ σ.coindV_eq_of_val_one_eq hHK hf' hf (h1'.trans h1.symm)⟩

end Algebraic

section SphericalLine

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} (σ : Representation A H A)

/-- *One-dimensionality of the spherical line.* For a one-dimensional representation
{lean}`σ : Representation A H A` and $`H \cdot K = G`, every {lean}`K`-fixed vector {lean}`f` of
{lean}`σ.coind H.subtype` is the scalar multiple {lean}`f 1 • v₀` of any {lean}`K`-fixed vector
{lean}`v₀` with {lean}`v₀ 1 = 1`. -/
theorem coindV_eq_smul_of_val_one_eq_one (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {v₀ f : σ.coindV H.subtype} (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀)
    (hv₀1 : v₀.val 1 = 1) (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f = f.val 1 • v₀ :=
  σ.coindV_eq_of_val_one_eq hHK hf (hv₀.trans ((σ.coind H.subtype).le_stabilizer_smul _ v₀))
    (by simp [hv₀1])

end SphericalLine

section Intertwining

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H K : Subgroup G} {ρ : Representation A G V} {σ : Representation A H A}

/-- Under $`H \cdot K = G`, if {lean}`v₀` is a {lean}`K`-fixed vector of {lean}`σ.coind H.subtype`
with {lean}`v₀ 1 = 1`, a {lean}`G`-equivariant map $`\Upsilon` from $`\rho` to $`\sigma` coinduced
along {name}`Subgroup.subtype` of $`H` sends every {lean}`K`-fixed vector {lean}`x` to
{lean}`(Υ x 1) • v₀`. -/
theorem IntertwiningMap.apply_eq_smul_of_val_one_eq_one
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {v₀ : σ.coindV H.subtype}
    (hv₀ : K ≤ (σ.coind H.subtype).stabilizer v₀) (hv₀1 : v₀.val 1 = 1)
    {x : V} (hx : K ≤ ρ.stabilizer x) :
    Υ x = (Υ x).val 1 • v₀ :=
  σ.coindV_eq_smul_of_val_one_eq_one hHK hv₀ hv₀1 (hx.trans (Υ.stabilizer_le x))

/-- *Spherical line in the image of an intertwiner.* Under $`H \cdot K = G`, if a
{lean}`G`-equivariant map $`\Upsilon` from $`\rho` to $`\sigma` coinduced along
{name}`Subgroup.subtype` of $`H` takes a unit value at $`1` on some {lean}`K`-fixed vector
{lean}`x`, then every {lean}`K`-fixed vector of {lean}`σ.coind H.subtype` lies in the range of
{lean}`Υ.toLinearMap`. -/
theorem IntertwiningMap.mem_range_toLinearMap_of_isUnit_val_one
    (Υ : ρ.IntertwiningMap (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    {x : V} (hx : K ≤ ρ.stabilizer x) (hu : IsUnit ((Υ x).val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) :
    f ∈ LinearMap.range Υ.toLinearMap := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(f.val 1 * (u⁻¹ : Aˣ)) • x, ?_⟩
  rw [IntertwiningMap.toLinearMap_apply]
  refine σ.coindV_eq_of_val_one_eq hHK
    ((hx.trans (ρ.le_stabilizer_smul _ x)).trans (Υ.stabilizer_le _)) hf ?_
  simp [map_smul, ← hu, mul_assoc]

end Intertwining

end Representation

namespace Subrepresentation

variable {A G : Type*} [Semiring A] [Group G] {H K : Subgroup G} {σ : Representation A H A}

/-- *Subrepresentation spherical-line containment.* Under $`H \cdot K = G`, if a subrepresentation
{lean}`M` of {lean}`σ.coind H.subtype` contains a {lean}`K`-fixed vector whose value at $`1` is a
unit, then {lean}`M` contains every {lean}`K`-fixed vector of {lean}`σ.coind H.subtype`. -/
theorem mem_of_le_stabilizer_of_isUnit_val_one (M : Subrepresentation (σ.coind H.subtype))
    (hHK : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) {f₀ : σ.coindV H.subtype} (hf₀M : f₀ ∈ M)
    (hf₀ : K ≤ (σ.coind H.subtype).stabilizer f₀) (hu : IsUnit (f₀.val 1))
    {f : σ.coindV H.subtype} (hf : K ≤ (σ.coind H.subtype).stabilizer f) : f ∈ M := by
  obtain ⟨⟨x, hxM⟩, hx⟩ := M.subtype.mem_range_toLinearMap_of_isUnit_val_one hHK
    (x := ⟨f₀, hf₀M⟩) (by simpa [Subrepresentation.stabilizer_toRepresentation] using hf₀)
    (by simpa using hu) hf
  simpa [← hx] using hxM

end Subrepresentation
