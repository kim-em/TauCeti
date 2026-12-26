/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RepresentationTheory.Subrepresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps equivariant under a subgroup

Let $`\rho` be a representation of a group $`G`, let $`H` be a subgroup of $`G`, and let $`l` be an
$`H`-map from $`\rho` to a representation $`\sigma` of $`H`, that is, an intertwining map from
$`\rho` composed with {name}`Subgroup.subtype` of $`H` to $`\sigma`. For a parabolic subgroup $`H`,
the projection to a Jacquet module is such a map. Another is evaluation at $`1` on a smooth
induction $`\operatorname{Ind}_H^G \sigma`
({name (scope := "TauCeti.RepresentationTheory.Smooth.Induction")}`TauCeti.SmoothRep.indEvalOne`),
and so is its composition with a $`G`-map $`\rho \to \operatorname{Ind}_H^G \sigma`. By Frobenius
reciprocity
({name (scope := "TauCeti.RepresentationTheory.Smooth.Induction")}`TauCeti.SmoothRep.resIndHomEquiv`),
every $`H`-map between smooth representations is a composition of this kind.

Let $`K_0` be a subgroup with $`G = H K_0`. If $`l` vanishes on a $`K_0`-invariant vector $`v`, then
it vanishes on all the translates $`\rho(h k) v = \rho(h) v`, so on the subrepresentation generated
by $`v`. Hence $`l` is injective on the $`K_0`-invariants if its kernel contains no nonzero
subrepresentation of $`\rho`. For an irreducible $`\rho` this condition on the kernel holds as soon
as $`l \ne 0`.

## Main results

* {forward}`Representation.IntertwiningMap.isIntertwining_comp_subtype`:
  $`l (\rho(h) v) = \sigma(h) (l v)` for $`h \in H`.
* {forward}`Representation.IntertwiningMap.injOn_invariants`: if $`G = H K_0` and the kernel of $`l`
  contains no nonzero subrepresentation, $`l` is injective on the $`K_0`-invariants.
* {forward}`Representation.IntertwiningMap.eq_bot_of_forall_mem_eq_zero`: if $`\rho` is irreducible
  and $`l \ne 0`, the kernel of $`l` contains no nonzero subrepresentation.
-/

public section

namespace Representation.IntertwiningMap

section Semiring

variable {A G V W : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V] [AddCommMonoid W]
  [Module A W] {H : Subgroup G} {ρ : Representation A G V} {σ : Representation A H W}

/-- An intertwining map {lean}`l` out of the restriction of {lean}`ρ` to a subgroup {lean}`H`
satisfies $`l (\rho(h) v) = \sigma(h) (l v)` for $`h \in H`. This is
{name}`Representation.IntertwiningMap.isIntertwining` with the action of {lean}`H` on the source
written through {lean}`ρ`. -/
theorem isIntertwining_comp_subtype (l : IntertwiningMap (ρ.comp H.subtype) σ) (h : H) (v : V) :
    l (ρ h v) = σ h (l v) :=
  l.isIntertwining _ _ h v

end Semiring

section Ring

variable {A G V W : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V] [AddCommGroup W]
  [Module A W] {H K₀ : Subgroup G} {ρ : Representation A G V} {σ : Representation A H W}

/-- If $`G = H K_0` and the kernel of an {lean}`H`-map {lean}`l` contains no nonzero
subrepresentation of {lean}`ρ`, then {lean}`l` is injective on the {lean}`K₀`-invariants. -/
theorem injOn_invariants (l : IntertwiningMap (ρ.comp H.subtype) σ)
    (hl : ∀ P : Subrepresentation ρ, (∀ v ∈ P, l v = 0) → P = ⊥)
    (hHK₀ : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K₀, g = h * k) :
    Set.InjOn l (invariants (ρ.comp K₀.subtype) : Set V) := by
  refine (LinearMap.disjoint_ker_iff_injOn (f := l.toLinearMap)).1
    (LinearMap.disjoint_ker.2 fun v hv hlv ↦ ?_)
  -- `l` vanishes on every translate of `v`, so on the subrepresentation that `v` generates.
  have hbot : cyclicSubrepresentation ρ v = ⊥ := hl _ fun x hx ↦ by
    refine mem_of_mem_cyclicSubrepresentation (p := LinearMap.ker l.toLinearMap) (fun g ↦ ?_) hx
    obtain ⟨h, hh, k, hk, rfl⟩ := hHK₀ g
    have hkv : ρ k v = v := (mem_invariants _ _).1 hv ⟨k, hk⟩
    have hhv : l (ρ h v) = σ ⟨h, hh⟩ (l v) := l.isIntertwining_comp_subtype ⟨h, hh⟩ v
    simpa [hkv, hhv] using congr(σ ⟨h, hh⟩ $hlv)
  simpa [hbot] using mem_cyclicSubrepresentation_self (ρ := ρ) v

end Ring

section Field

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {H : Subgroup G} {ρ : Representation k G V} {σ : Representation k H W}

/-- The kernel of a nonzero {lean}`H`-map on an irreducible representation of {lean}`G` contains no
nonzero subrepresentation. -/
theorem eq_bot_of_forall_mem_eq_zero [ρ.IsIrreducible]
    {l : IntertwiningMap (ρ.comp H.subtype) σ} (hl : l ≠ 0) {P : Subrepresentation ρ}
    (hP : ∀ v ∈ P, l v = 0) : P = ⊥ :=
  (eq_bot_or_eq_top P).resolve_right fun h ↦
    hl (DFunLike.ext _ _ fun v ↦ hP v (h ▸ Subrepresentation.mem_top))

end Field

end Representation.IntertwiningMap
