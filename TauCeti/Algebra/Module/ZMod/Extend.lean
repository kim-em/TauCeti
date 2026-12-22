/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Exact.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending additive homomorphisms between groups killed by $`n`

Two mechanisms make $`\operatorname{Hom}(-, W)` exact on additive commutative groups killed by a
natural number $`n`, and both are recorded here as extension statements along an injective
homomorphism $`f` from $`A` to $`B` with $`B` killed by $`n`.

For $`n = p` prime, $`B` is an $`\mathbb{F}_p`-vector space through {name}`AddCommGroup.zmodModule`,
and every additive homomorphism between two such groups is $`\mathbb{F}_p`-linear. Since an
injective linear map of vector spaces has a linear left inverse, an injective additive homomorphism
into a group killed by $`p` has an additive left inverse, and so an additive homomorphism out of its
source, with values in an *arbitrary* type $`N` with addition and zero, extends along it. For an
additive commutative monoid $`N`, this makes $`\operatorname{Hom}(-, N)` exact on the additive
groups killed by $`p`. Primality is essential for this: with $`p = 4`, the identity of
$`2\mathbb{Z}/4\mathbb{Z} \cong \mathbb{Z}/2\mathbb{Z}` does not extend along the inclusion
$`2\mathbb{Z}/4\mathbb{Z} \subseteq \mathbb{Z}/4\mathbb{Z}` to a homomorphism
$`\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}`, since every such homomorphism kills
$`2\mathbb{Z}/4\mathbb{Z}`.

For arbitrary $`n` the extension property holds for the targets $`W` that are injective
$`\mathbb{Z}/n\mathbb{Z}`-modules, in the form of Baer's criterion {name}`Module.Baer` for $`W` over
{name}`ZMod` $`n`: an additive homomorphism from $`A` to $`W` between
$`\mathbb{Z}/n\mathbb{Z}`-modules is linear, and {name}`Module.Baer.extension_property` extends it
along $`f`. The case $`n = 0` is the extension property of a divisible group, and for $`n \ne 0` the
target $`W = \mathbb{Z}/n\mathbb{Z}` is covered by
{name (scope := "TauCeti.Algebra.Module.ZMod.Injective")}`Module.Baer.zmod_self`.

Both extension statements make $`\operatorname{Hom}(-, W)` exact on the groups killed by $`n`
({forward}`Function.Exact.compHom'` and {forward}`Function.Exact.compHom'_of_baer`, through the
common {name}`Function.Exact.exact_compHom'_iff_forall_exists_comp_eq`). These are the algebraic
inputs to the duality statements for the finite $`\mathbb{F}_p[G]`-modules and the finite
$`\mathbb{Z}/p^i[G]`-modules of a profinite group.

## Main results

* {forward}`AddMonoidHom.exists_comp_eq_of_injective`: for $`p` prime and $`B` killed by $`p`, every
  additive homomorphism $`A \to N` is the restriction along an injective additive homomorphism
  $`f \colon A \to B` of an additive homomorphism $`B \to N`.
* {forward}`AddMonoidHom.exists_comp_eq_of_injective_of_baer`: for $`B` killed by $`n` and $`W`
  satisfying Baer's criterion over $`\mathbb{Z}/n\mathbb{Z}`, every additive homomorphism
  $`A \to W` is the restriction along an injective additive homomorphism $`f \colon A \to B` of
  an additive homomorphism $`B \to W`.
* {forward}`Function.Exact.compHom'`: $`\operatorname{Hom}(-, W)` is exact on the groups killed by
  $`p`: an exact pair $`X \to Y \to Z` with $`Z` killed by $`p` dualises to an exact pair
  $`\operatorname{Hom}(Z, W) \to \operatorname{Hom}(Y, W) \to \operatorname{Hom}(X, W)`.
* {forward}`Function.Exact.compHom'_of_baer`: $`\operatorname{Hom}(-, W)` is exact on the groups
  killed by $`n` when $`W` satisfies Baer's criterion over $`\mathbb{Z}/n\mathbb{Z}`.

In the exactness statements, $`X` only needs addition and an additive identity; $`Y` and $`Z`
are additive commutative groups.
-/

public section

variable {p : ℕ} [Fact p.Prime] {A B N : Type*} [AddCommGroup A] [AddCommGroup B] [AddZero N]

/-- *Extension along an injection into a group killed by a prime.* If {lean}`p` is prime and
{lean}`B` is killed by {lean}`p`, every additive homomorphism {lean}`φ : A →+ N` extends along an
injective additive homomorphism {lean}`f : A →+ B` to a homomorphism $`\psi` from $`B` to $`N` with
$`\psi \circ f = \varphi`. Only addition and zero are needed on {lean}`N`, with no algebraic laws:
the injection has an additive left inverse. -/
theorem AddMonoidHom.exists_comp_eq_of_injective (hB : ∀ b : B, p • b = 0)
    {f : A →+ B} (hf : Function.Injective f) (φ : A →+ N) :
    ∃ ψ : B →+ N, ψ.comp f = φ := by
  have hA : ∀ a : A, p • a = 0 := fun a => hf (by rw [map_nsmul, hB, map_zero])
  let := AddCommGroup.zmodModule hA
  let := AddCommGroup.zmodModule hB
  obtain ⟨g, hg⟩ := (f.toZModLinearMap p).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨φ.comp g.toAddMonoidHom, AddMonoidHom.ext fun a => ?_⟩
  simpa using congrArg φ (LinearMap.congr_fun hg a)

/-- *Extension along an injection into a group killed by {lean}`n`, into a Baer target.* If
{lean}`B` is killed by {lean}`n` and {lean}`W` satisfies Baer's criterion over
$`\mathbb{Z}/n\mathbb{Z}`, then every additive homomorphism {lean}`φ : A →+ W` extends along an
injective additive homomorphism {lean}`f : A →+ B` to a homomorphism $`\psi` from $`B` to $`W` with
$`\psi \circ f = \varphi`. The groups {lean}`A` and {lean}`B` are $`\mathbb{Z}/n\mathbb{Z}`-modules,
every additive homomorphism between $`\mathbb{Z}/n\mathbb{Z}`-modules is linear, and
{name}`Module.Baer.extension_property` extends the linear map {lean}`φ` along {lean}`f`. At $`n = 0`
this is the extension property of a divisible group. -/
theorem AddMonoidHom.exists_comp_eq_of_injective_of_baer {n : ℕ} {W : Type*}
    [AddCommGroup W] [Module (ZMod n) W] (hW : Module.Baer (ZMod n) W)
    (hB : ∀ b : B, n • b = 0) {f : A →+ B} (hf : Function.Injective f) (φ : A →+ W) :
    ∃ ψ : B →+ W, ψ.comp f = φ := by
  have hA : ∀ a : A, n • a = 0 := fun a => hf (by rw [map_nsmul, hB, map_zero])
  let := AddCommGroup.zmodModule hA
  let := AddCommGroup.zmodModule hB
  obtain ⟨ψ, hψ⟩ := hW.extension_property (f.toZModLinearMap n) hf (φ.toZModLinearMap n)
  exact ⟨ψ.toAddMonoidHom, AddMonoidHom.ext fun a => LinearMap.congr_fun hψ a⟩

/-- *$`\operatorname{Hom}(-, W)` is exact on groups killed by a prime.* If $`X \to Y \to Z` is an
exact pair of additive homomorphisms, with {lean}`Y` and {lean}`Z` additive commutative groups and
{lean}`Z` killed by {lean}`p`, then for every additive commutative monoid {lean}`W` the pair
$`\operatorname{Hom}(Z, W) \to \operatorname{Hom}(Y, W) \to \operatorname{Hom}(X, W)` obtained by
precomposition is exact. The source {lean}`X` only needs addition and an additive identity. -/
theorem Function.Exact.compHom' {X Y Z W : Type*} [AddZeroClass X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommMonoid W] {f : X →+ Y} {g : Y →+ Z} (h : Function.Exact f g)
    (hZ : ∀ z : Z, p • z = 0) :
    Function.Exact (g.compHom' (P := W)) (f.compHom') :=
  (h.exact_compHom'_iff_forall_exists_comp_eq).2 fun φ =>
    AddMonoidHom.exists_comp_eq_of_injective hZ (QuotientAddGroup.kerLift_injective g) φ

/-- *$`\operatorname{Hom}(-, W)` is exact on groups killed by {lean}`n`, for a Baer target.* If
$`X \to Y \to Z` is an exact pair of additive homomorphisms, with {lean}`Y` and {lean}`Z` additive
commutative groups and {lean}`Z` killed by {lean}`n`, and {lean}`W` satisfies Baer's criterion over
$`\mathbb{Z}/n\mathbb{Z}`, then the pair
$`\operatorname{Hom}(Z, W) \to \operatorname{Hom}(Y, W) \to \operatorname{Hom}(X, W)` obtained by
precomposition is exact. The source {lean}`X` only needs addition and an additive identity. -/
theorem Function.Exact.compHom'_of_baer {n : ℕ} {X Y Z W : Type*} [AddZeroClass X]
    [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W] [Module (ZMod n) W]
    (hW : Module.Baer (ZMod n) W) {f : X →+ Y} {g : Y →+ Z} (h : Function.Exact f g)
    (hZ : ∀ z : Z, n • z = 0) :
    Function.Exact (g.compHom' (P := W)) (f.compHom') :=
  (h.exact_compHom'_iff_forall_exists_comp_eq).2 fun φ =>
    AddMonoidHom.exists_comp_eq_of_injective_of_baer hW hZ (QuotientAddGroup.kerLift_injective g) φ
