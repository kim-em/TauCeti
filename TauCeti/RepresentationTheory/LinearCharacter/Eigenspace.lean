/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Character eigensubmodules and character sums

Let $`\rho` be a representation of a group $`G` on a module $`V` over a commutative ring $`k`, and
let $`\chi`, a monoid homomorphism from $`G` to $`k^{\times}`, be a linear character. The
*$`\chi`-eigensubmodule* of $`\rho` is

$`V^{\chi} = \{v \in V \mid \rho(g) v = \chi(g) v \text{ for all } g \in G\}`,

here $`\operatorname{charEigenspace}(\rho, \chi)`, the intersection of the Mathlib eigenspaces
$`\operatorname{eigenspace}(\rho(g), \chi(g))`. It needs neither a finite group nor any
invertibility in $`k`. Since every value of $`\chi` is a unit, $`V^{\chi}` is the space of
invariants of the twist of $`\rho` by $`\chi^{-1}`, Tau Ceti's
$`\operatorname{charTwist}(\chi^{-1}, \rho)`, and the trivial character gives Mathlib's
{name}`Representation.invariants`.

For a finite group, the *character sum* of $`\chi` is the operator

$`S_{\chi}(v) = \sum_{g \in G} \chi(g)^{-1} \rho(g) v`,

here $`\operatorname{charSum}(\rho, \chi)`. It is unnormalised: it is the group sum
{name}`Representation.norm` of the twist by $`\chi^{-1}`, and is defined whatever the order of $`G`.
Moving $`\rho g` through the sum rescales it by $`\chi(g)`, so $`S_{\chi}` takes values in
$`V^{\chi}`, acts on $`V^{\chi}` as multiplication by $`\#G`, and satisfies
$`S_{\chi} \circ S_{\chi} = \#G \cdot S_{\chi}`. When $`\#G` is a unit of $`k`, its range is all of
$`V^{\chi}`. A consequence of the translation law is the identity
$`S_{\chi}(u - \rho(\varphi^{-1}) u) = (1 - \chi(\varphi)^{-1}) S_{\chi}(u)`, which turns the Euler
factor $`1 - \operatorname{Fr}^{-1}` of a norm relation into the scalar
$`1 - \chi(\operatorname{Fr})^{-1}`.

Intertwining maps carry $`V^{\chi}` into $`W^{\chi}` and commute with character sums, so
$`V \mapsto V^{\chi}` is a functor ({forward}`Representation.IntertwiningMap.charEigenspaceMap`). It
preserves injections, and when $`\#G` is a unit of $`k` it is exact: a preimage of a vector of
$`W^{\chi}` is moved into $`V^{\chi}` by the normalised character sum. Without this hypothesis
exactness fails, already for the invariants of the regular representation of a group of order $`p`
over $`\mathbb{F}_p`.

These are the character components used in Euler system arguments, for instance for
$`(L^{\times} \otimes O)^{\chi}` with $`\Delta = \operatorname{Gal}(L/\mathbb{Q})`, and the
character sums producing the cyclotomic generators of those components.

## Main definitions

* $`\operatorname{charEigenspace}(\rho, \chi)`: the $`\chi`-eigensubmodule $`V^{\chi}`.
* $`\operatorname{charEigenspaceMap}(f, \chi)`: the restriction $`V^{\chi} \to W^{\chi}`
  of an intertwining map.
* $`\operatorname{charEigenspaceEquiv}(e, \chi)`: the restriction $`V^{\chi} \simeq W^{\chi}` of an
  equivalence of representations.
* $`\operatorname{charSum}(\rho, \chi)`: the character sum
  $`v \mapsto \sum_{g} \chi(g)^{-1} \rho(g) v`.

## Main results

* {forward}`Representation.mem_charEigenspace_iff`: $`v \in V^{\chi}` iff $`\rho g v = \chi(g) v`
  for all $`g`.
* {forward}`Representation.charEigenspace_eq_invariants_charTwist`: $`V^{\chi}` is the space of
  invariants of the twist of $`\rho` by $`\chi^{-1}`; {forward}`Representation.charEigenspace_one`:
  the trivial character gives the invariants.
* {forward}`Representation.eq_zero_of_mem_charEigenspace_of_apply_eq_self`,
  {forward}`Representation.charEigenspace_eq_bot`: if $`g` fixes a vector of $`V^{\chi}`, or acts
  trivially, and $`\chi(g) - 1` acts injectively on $`V`, then that vector, or $`V^{\chi}`, is $`0`.
* {forward}`Representation.apply_mem_charEigenspace_of_forall_commute`: the eigensubmodule of the
  restriction along $`\iota`, a monoid homomorphism from $`\Delta` to $`G`, is stable under the
  elements commuting with the image of $`\iota`.
* {forward}`Representation.exists_mem_charEigenspace_of_apply_mem_span`: over a field, a nonzero
  vector spanning a $`G`-stable line lies in $`V^{\chi}` for some linear character $`\chi`.
* {forward}`Representation.charSum_apply_mem`, {forward}`Representation.charSum_apply_of_mem`,
  {forward}`Representation.charSum_comp_charSum`: $`S_{\chi}` lands in $`V^{\chi}`, is $`\#G` on
  $`V^{\chi}`, and squares to $`\#G \cdot S_{\chi}`.
* {forward}`Representation.charSum_apply_eq_zero_of_mem_invariants`: over a domain, a nontrivial
  character sum kills invariant vectors.
* {forward}`Representation.charSum_self_apply`,
  {forward}`Representation.charSum_sub_self_inv_apply`: the translation law and the Euler-factor
  identity.
* {forward}`Representation.IntertwiningMap.map_charSum`: intertwining maps commute with character
  sums.
* {forward}`Representation.range_charSum`: when $`\#G` is a unit, the range of $`S_{\chi}` is
  $`V^{\chi}`.
* {forward}`Representation.IntertwiningMap.charEigenspaceMap_surjective` and
  {forward}`Representation.IntertwiningMap.exact_charEigenspaceMap`: when $`\#G` is a unit,
  $`V \mapsto V^{\chi}` preserves surjections and exact sequences.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147 (2000), Chapter I, §6.2,
  Definition 6.2, and Chapter III, §2.2, display (4), and the proof of Theorem 2.3, display (6).
-/

public section

namespace Representation

open Module

variable {k G V W U : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U]

section Monoid

variable [Monoid G] (ρ : Representation k G V) {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

/-- *The {lean}`χ`-eigensubmodule* $`V^{\chi} = \{v \mid \rho(g) v = \chi(g) v \text{ for all } g\}`
of a representation {lean}`ρ`, for a linear character {lean}`χ : G →* kˣ`: the intersection of the
eigenspaces of the operators $`\rho g` for the eigenvalues $`\chi g`. -/
def charEigenspace : Submodule k V :=
  ⨅ g, End.eigenspace (ρ g) (χ g : k)

/-- The {lean}`χ`-eigensubmodule is the intersection of the eigenspaces
$`\operatorname{Eig}(\rho(g), \chi(g))`. -/
theorem charEigenspace_def : ρ.charEigenspace χ = ⨅ g, End.eigenspace (ρ g) (χ g : k) :=
  (rfl)

/-- A vector lies in the {lean}`χ`-eigensubmodule exactly when every $`\rho g` acts on it by
$`\chi g`. -/
@[simp]
theorem mem_charEigenspace_iff {v : V} :
    v ∈ ρ.charEigenspace χ ↔ ∀ g, ρ g v = (χ g : k) • v := by
  simp only [charEigenspace, Submodule.mem_iInf, End.mem_eigenspace_iff]

/-- The {lean}`χ`-eigensubmodule is the intersection of the kernels of the operators
$`\rho g - \chi(g)`. -/
theorem charEigenspace_eq_iInf_ker :
    ρ.charEigenspace χ = ⨅ g, LinearMap.ker (ρ g - (χ g : k) • 1) := by
  simp only [charEigenspace, End.eigenspace_def]

/-- A vector lies in the {lean}`χ`-eigensubmodule exactly when $`\chi(g)^{-1} \rho(g)` fixes it for
every $`g`. -/
theorem mem_charEigenspace_iff_inv_smul {v : V} :
    v ∈ ρ.charEigenspace χ ↔ ∀ g, (((χ g)⁻¹ : kˣ) : k) • ρ g v = v := by
  rw [mem_charEigenspace_iff]
  refine forall_congr' fun g => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, smul_smul, Units.inv_mul, one_smul]
  · conv_rhs => rw [← h]
    rw [smul_smul, Units.mul_inv, one_smul]

/-- *An eigenvector fixed by an element with nontrivial character vanishes*: if {lean}`ρ g` fixes a
vector {lean}`v` of $`V^{\chi}` and multiplication by $`\chi(g) - 1` is injective on {lean}`V`, then
$`v = 0`. For a sign character, $`\chi(g) = -1`, the injectivity holds as soon as $`2` is a unit of
{lean}`k`. -/
theorem eq_zero_of_mem_charEigenspace_of_apply_eq_self {g : G}
    (hinj : Function.Injective fun v : V => ((χ g : k) - 1) • v) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) (hgv : ρ g v = v) : v = 0 := by
  refine hinj ?_
  have := (ρ.mem_charEigenspace_iff χ).1 hv g
  simp only [sub_smul, one_smul, smul_zero, ← this, hgv, sub_self]

/-- *A trivially acting element with nontrivial character kills the eigensubmodule.* If {lean}`ρ g`
is the identity and multiplication by $`\chi(g) - 1` is injective on {lean}`V`, then
$`V^{\chi} = 0`. Injectivity on {lean}`V` itself is needed, not just $`\chi(g) \ne 1`: the trivial
action of a group of order two on $`\mathbb{Z}/2` has $`V^{\chi} = V` for the sign character
{lean}`χ` with values in $`\mathbb{Z}`. -/
theorem charEigenspace_eq_bot {g : G} (hg : ∀ v, ρ g v = v)
    (hinj : Function.Injective fun v : V => ((χ g : k) - 1) • v) :
    ρ.charEigenspace χ = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun v hv => ρ.eq_zero_of_mem_charEigenspace_of_apply_eq_self χ hinj hv
    (hg v)

/-- *Eigensubmodules along {lean}`ι` are stable under the elements commuting with {lean}`Δ`.* If
{lean}`g` commutes with every $`\iota d`, then {lean}`ρ g` carries the {lean}`ω`-eigensubmodule of
the restriction {lean}`ρ.comp ι` into itself; for commutative {lean}`G` this is every {lean}`g`. -/
theorem apply_mem_charEigenspace_of_forall_commute {Δ : Type*} [Monoid Δ] {ι : Δ →* G}
    {ω : Δ →* kˣ} {g : G} (hg : ∀ d, Commute g (ι d)) {v : V}
    (hv : v ∈ charEigenspace (ρ.comp ι) ω) : ρ g v ∈ charEigenspace (ρ.comp ι) ω := by
  simp only [mem_charEigenspace_iff, MonoidHom.comp_apply] at hv ⊢
  intro d
  have hc : ρ (ι d) (ρ g v) = ρ g (ρ (ι d) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← (hg d).eq, map_mul, mul_apply_eq_comp]
  rw [hc, hv d, map_smul]

namespace IntertwiningMap

variable {ρ}

/-- *Intertwining maps preserve eigensubmodules*: an intertwining map $`f : \rho \to \sigma` carries
$`V^{\chi}` into $`W^{\chi}`. -/
theorem apply_mem_charEigenspace (f : IntertwiningMap ρ σ) {v : V}
    (hv : v ∈ ρ.charEigenspace χ) : f v ∈ σ.charEigenspace χ := by
  rw [mem_charEigenspace_iff] at hv ⊢
  intro g
  rw [← f.isIntertwining, hv, map_smul]

/-- The restriction $`V^{\chi} \to W^{\chi}` of an intertwining map $`f : \rho \to \sigma`. -/
def charEigenspaceMap (f : IntertwiningMap ρ σ) :
    ρ.charEigenspace χ →ₗ[k] σ.charEigenspace χ :=
  f.toLinearMap.restrict fun _ => f.apply_mem_charEigenspace χ

/-- The restriction of {lean}`f` to $`V^{\chi}` acts as {lean}`f`. -/
@[simp]
theorem coe_charEigenspaceMap_apply (f : IntertwiningMap ρ σ) (v : ρ.charEigenspace χ) :
    (f.charEigenspaceMap χ v : W) = f v :=
  (rfl)

/-- The identity restricts to the identity of $`V^{\chi}`. -/
@[simp]
theorem charEigenspaceMap_id : (IntertwiningMap.id ρ).charEigenspaceMap χ = LinearMap.id :=
  (rfl)

/-- Restriction to {lean}`χ`-eigensubmodules is compatible with composition. -/
theorem charEigenspaceMap_comp (f : IntertwiningMap σ τ) (f' : IntertwiningMap ρ σ) :
    (f.comp f').charEigenspaceMap χ = f.charEigenspaceMap χ ∘ₗ f'.charEigenspaceMap χ :=
  (rfl)

/-- Taking {lean}`χ`-eigensubmodules preserves injectivity. -/
theorem charEigenspaceMap_injective {f : IntertwiningMap ρ σ} (hf : Function.Injective f) :
    Function.Injective (f.charEigenspaceMap χ) := fun _ _ h =>
  Subtype.ext <| hf <| congrArg Subtype.val h

end IntertwiningMap

variable {ρ}

/-- *Equivalent representations have equivalent eigensubmodules*: an equivalence
$`e : \rho \simeq \sigma` restricts to a linear equivalence $`V^{\chi} \simeq W^{\chi}`. -/
def Equiv.charEigenspaceEquiv (e : ρ.Equiv σ) : ρ.charEigenspace χ ≃ₗ[k] σ.charEigenspace χ where
  __ := e.toIntertwiningMap.charEigenspaceMap χ
  invFun := e.symm.toIntertwiningMap.charEigenspaceMap χ
  left_inv v := Subtype.ext (e.symm_apply_apply v)
  right_inv w := Subtype.ext (e.apply_symm_apply w)

/-- The restriction of an equivalence to $`V^{\chi}` acts as the equivalence. -/
@[simp]
theorem Equiv.coe_charEigenspaceEquiv_apply (e : ρ.Equiv σ) (v : ρ.charEigenspace χ) :
    (e.charEigenspaceEquiv χ v : W) = e v :=
  (rfl)

/-- The inverse of the restriction of an equivalence acts as the inverse equivalence. -/
@[simp]
theorem Equiv.coe_charEigenspaceEquiv_symm_apply (e : ρ.Equiv σ) (w : σ.charEigenspace χ) :
    ((e.charEigenspaceEquiv χ).symm w : V) = e.symm w :=
  (rfl)

end Monoid

section Group

variable [Group G] (ρ : Representation k G V) (χ : G →* kˣ)

/-- *The {lean}`χ`-eigensubmodule is the invariants of the twist by $`\chi^{-1}`.* -/
theorem charEigenspace_eq_invariants_charTwist :
    ρ.charEigenspace χ = (charTwist χ⁻¹ ρ).invariants := by
  ext v
  simp only [mem_charEigenspace_iff_inv_smul, mem_invariants, charTwist_apply_apply,
    MonoidHom.inv_apply]

/-- The eigensubmodule of the trivial character is the space of invariants. -/
@[simp]
theorem charEigenspace_one : ρ.charEigenspace 1 = ρ.invariants := by
  ext v
  simp [mem_invariants]

end Group

section Finite

variable [Group G] [Fintype G] (ρ : Representation k G V) {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

/-- *The character sum* $`S_{\chi}(v) = \sum_{g} \chi(g)^{-1} \rho(g) v` of a linear character
{lean}`χ` of a finite group. It is unnormalised: no invertibility of $`\#G` is needed. It is defined
as the group sum {name}`Representation.norm` of the twist {lean}`Representation.charTwist χ⁻¹ ρ`;
{forward}`Representation.charSum_apply` expands it. -/
noncomputable def charSum : Module.End k V :=
  (charTwist χ⁻¹ ρ).norm

/-- The character sum is the $`\chi^{-1}`-weighted sum of the operators $`\rho g`. -/
theorem charSum_eq_sum : ρ.charSum χ = ∑ g, (((χ g)⁻¹ : kˣ) : k) • ρ g := by
  simp [charSum, Representation.norm]

/-- The character sum of {lean}`v` is the $`\chi^{-1}`-weighted sum of the vectors $`\rho g v`. -/
theorem charSum_apply (v : V) : ρ.charSum χ v = ∑ g, (((χ g)⁻¹ : kˣ) : k) • ρ g v := by
  simp [charSum_eq_sum]

/-- The character sum of the trivial character is the group sum {name}`Representation.norm`. -/
@[simp]
theorem charSum_one : ρ.charSum 1 = ρ.norm := by
  simp [charSum_eq_sum, Representation.norm]

/-- For the trivial group the character sum is the identity. -/
theorem charSum_of_subsingleton [Subsingleton G] : ρ.charSum χ = 1 := by
  rw [charSum_eq_sum, Fintype.sum_subsingleton _ 1]
  simp

/-- *The character sum lands in the eigensubmodule*: $`S_{\chi}(v) \in V^{\chi}`. -/
theorem charSum_apply_mem (v : V) : ρ.charSum χ v ∈ ρ.charEigenspace χ := by
  rw [charEigenspace_eq_invariants_charTwist, mem_invariants, charSum]
  exact fun g => self_norm_apply _ g v

/-- On the eigensubmodule the character sum is multiplication by the order of the group. -/
theorem charSum_apply_of_mem {v : V} (hv : v ∈ ρ.charEigenspace χ) :
    ρ.charSum χ v = Nat.card G • v := by
  rw [mem_charEigenspace_iff_inv_smul] at hv
  simp [charSum_apply, hv, Nat.card_eq_fintype_card]

/-- On invariant vectors the character sum is multiplication by $`\sum_{g} \chi(g)^{-1}`. -/
theorem charSum_apply_of_mem_invariants {v : V} (hv : v ∈ ρ.invariants) :
    ρ.charSum χ v = (∑ g, (((χ g)⁻¹ : kˣ) : k)) • v := by
  rw [mem_invariants] at hv
  simp [charSum_apply, hv, Finset.sum_smul]

/-- *A nontrivial character sum kills invariant vectors* when the coefficients form a domain, since
then $`\sum_{g} \chi(g)^{-1} = 0`. Over a ring with zero divisors this fails: for the group of order
two acting trivially on {lean}`ZMod 8` and the character with value $`3`,
$`S_{\chi}(1) = 1 + 3 = 4`. -/
theorem charSum_apply_eq_zero_of_mem_invariants [IsDomain k] (hχ : χ ≠ 1) {v : V}
    (hv : v ∈ ρ.invariants) : ρ.charSum χ v = 0 := by
  have hχ' : (Units.coeHom k).comp χ⁻¹ ≠ 1 := fun h ↦ hχ <| MonoidHom.ext fun g ↦ by
    simpa using DFunLike.congr_fun h g
  have := sum_hom_units_eq_zero _ hχ'
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    MonoidHom.inv_apply] at this
  rw [charSum_apply_of_mem_invariants ρ χ hv, this, zero_smul]

/-- *The character sum squares to the group order times itself*:
$`S_{\chi} \circ S_{\chi} = \#G \cdot S_{\chi}`. -/
theorem charSum_comp_charSum : ρ.charSum χ ∘ₗ ρ.charSum χ = Nat.card G • ρ.charSum χ :=
  LinearMap.ext fun v => ρ.charSum_apply_of_mem χ (ρ.charSum_apply_mem χ v)

/-- *The translation law*: $`S_{\chi}(\rho(g) v) = \chi(g) S_{\chi}(v)`. -/
@[simp]
theorem charSum_self_apply (g : G) (v : V) :
    ρ.charSum χ (ρ g v) = (χ g : k) • ρ.charSum χ v := by
  have h := norm_self_apply (charTwist χ⁻¹ ρ) g v
  rw [charTwist_apply_apply, map_smul, MonoidHom.inv_apply] at h
  rw [charSum, ← h, ← Units.smul_def, ← Units.smul_def, smul_inv_smul]

/-- The translation law as an identity of operators: $`S_{\chi} \circ \rho(g) = \chi(g) S_{\chi}`.
-/
@[simp]
theorem charSum_comp_self (g : G) : ρ.charSum χ ∘ₗ ρ g = (χ g : k) • ρ.charSum χ :=
  LinearMap.ext fun v => ρ.charSum_self_apply χ g v

/-- *The Euler-factor identity*:
$`S_{\chi}(u - \rho(\varphi^{-1}) u) = (1 - \chi(\varphi)^{-1}) S_{\chi}(u)`. For {lean}`φ` a
Frobenius, this turns the Euler factor $`1 - \operatorname{Fr}^{-1}` into the scalar
$`1 - \chi(\operatorname{Fr})^{-1}`. -/
theorem charSum_sub_self_inv_apply (φ : G) (u : V) :
    ρ.charSum χ (u - ρ φ⁻¹ u) = (1 - (((χ φ)⁻¹ : kˣ) : k)) • ρ.charSum χ u := by
  rw [map_sub, charSum_self_apply, map_inv, sub_smul, one_smul]

/-- *Intertwining maps commute with character sums*: $`f(S_{\chi} v) = S_{\chi}(f v)`. -/
theorem IntertwiningMap.map_charSum (f : IntertwiningMap ρ σ) (v : V) :
    f (ρ.charSum χ v) = σ.charSum χ (f v) := by
  simp only [charSum_apply, map_sum, map_smul, f.isIntertwining]

/-- *The character sum maps onto the eigensubmodule* when the order of the group is a unit: this
is {name}`Representation.range_norm_eq_invariants` for the twist of {lean}`ρ` by $`\chi^{-1}`. -/
theorem range_charSum (hG : IsUnit (Nat.card G : k)) :
    LinearMap.range (ρ.charSum χ) = ρ.charEigenspace χ := by
  rw [Nat.card_eq_fintype_card] at hG
  let := hG.invertible
  rw [charSum, range_norm_eq_invariants, charEigenspace_eq_invariants_charTwist]

end Finite

section Exact

variable [Group G] [Finite G] {ρ : Representation k G V} {σ : Representation k G W}
  {τ : Representation k G U} (χ : G →* kˣ)

namespace IntertwiningMap

/-- A preimage under {lean}`f` of a vector of $`W^{\chi}` can be chosen in $`V^{\chi}`, when $`\#G`
is a unit. -/
private theorem exists_mem_charEigenspace_apply_eq (hG : IsUnit (Nat.card G : k))
    (f : IntertwiningMap ρ σ) {v : V} (hv : f v ∈ σ.charEigenspace χ) :
    ∃ v' ∈ ρ.charEigenspace χ, f v' = f v := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨((hG.unit⁻¹ : kˣ) : k) • ρ.charSum χ v,
    Submodule.smul_mem _ _ (ρ.charSum_apply_mem χ v), ?_⟩
  rw [map_smul, map_charSum, charSum_apply_of_mem _ _ hv, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    IsUnit.val_inv_mul, one_smul]

/-- *Taking eigensubmodules preserves surjections* when the order of the group is a unit. -/
theorem charEigenspaceMap_surjective (hG : IsUnit (Nat.card G : k))
    {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (f.charEigenspaceMap χ) := by
  rintro ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨v', hv', hfv'⟩ := exists_mem_charEigenspace_apply_eq χ hG f hw
  exact ⟨⟨v', hv'⟩, Subtype.ext hfv'⟩

/-- *Taking eigensubmodules is exact* when the order of the group is a unit: an exact sequence
$`V \to W \to U` of representations gives an exact sequence $`V^{\chi} \to W^{\chi} \to U^{\chi}`.
-/
theorem exact_charEigenspaceMap (hG : IsUnit (Nat.card G : k)) {f : IntertwiningMap ρ σ}
    {f' : IntertwiningMap σ τ} (h : Function.Exact f f') :
    Function.Exact (f.charEigenspaceMap χ) (f'.charEigenspaceMap χ) := by
  rintro ⟨w, hw⟩
  constructor
  · intro hw0
    obtain ⟨v, rfl⟩ := (h w).1 (congrArg Subtype.val hw0)
    obtain ⟨v', hv', hfv'⟩ := exists_mem_charEigenspace_apply_eq χ hG f hw
    exact ⟨⟨v', hv'⟩, Subtype.ext hfv'⟩
  · rintro ⟨v, hv⟩
    rw [← hv]
    exact Subtype.ext <| (h _).2 ⟨v, rfl⟩

end IntertwiningMap

end Exact

section StableLine

variable {K : Type*} [Field K] [Module K V] [Group G] (ρ : Representation K G V)

/-- *The character of a stable line.* Over a field, a nonzero vector {lean}`v` spanning a line
stable under every $`\rho g` lies in the $`\chi`-eigensubmodule of some linear character $`\chi`:
the group acts on the line $`K v` through $`\chi`. -/
theorem exists_mem_charEigenspace_of_apply_mem_span {v : V} (hv : v ≠ 0)
    (h : ∀ g, ρ g v ∈ Submodule.span K {v}) : ∃ χ : G →* Kˣ, v ∈ ρ.charEigenspace χ := by
  let f : G →* ρ.eigenSubgroup v := (MonoidHom.id G).codRestrict (ρ.eigenSubgroup v) fun g ↦
    ρ.mem_eigenSubgroup_iff_exists_smul.mpr <|
      (Submodule.mem_span_singleton.mp (h g)).imp fun _ hc ↦ hc.symm
  refine ⟨(ρ.eigenCharacter (smul_left_injective K hv)).comp f, (mem_charEigenspace_iff _ _).mpr ?_⟩
  intro g
  simpa [f] using (ρ.eigenCharacter_apply_smul (smul_left_injective K hv) (f g)).symm

end StableLine

end Representation
