/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.RootProjection
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.RepresentationTheory.Intertwining.Subgroup
import TauCeti.RepresentationTheory.Stabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# Double coset operators and maps equivariant under a subgroup

Let $`\rho` be a representation of a group $`G`, let $`H` be a subgroup of $`G`, and let $`l` be an
$`H`-map from $`\rho` to a representation $`\sigma` of $`H`, such as evaluation at $`1` on an
induced representation $`\operatorname{Ind}_H^G \sigma` or, for a parabolic subgroup $`H`, the
projection to a Jacquet module.

Let $`K` be a subgroup of $`G` and let $`t \in H` with $`K \subseteq (H \cap K) \cdot t K t^{-1}`.
If $`v` is $`K`-invariant and $`H \cap K` fixes $`\sigma(t) (l v)`, then
```
l ([K t K] v) = [K : K ∩ t K t⁻¹] • σ(t) (l v).
```
So if $`\sigma(t)` is multiplication by $`c`, then $`l` is an eigenmap of $`[K t K]` on the
$`K`-invariants, with eigenvalue $`[K : K \cap t K t^{-1}] c`. The condition on $`K` holds if
$`K = (K \cap N) (K \cap M) (K \cap N^-)` for a parabolic subgroup $`M N` with opposite unipotent
radical $`N^-`, if $`H` contains $`K \cap N`, and if $`t` commutes with $`K \cap M` and
$`t^{-1} (K \cap N^-) t \subseteq K`. For the pro-$`p` Iwahori subgroup of $`\operatorname{GL}_m`
and the projection to the Jacquet module, the formula is
{name (scope := "TauCeti.RepresentationTheory.Smooth.Iwahori.Jacquet")}`Representation.coinvariantsMk_doubleCosetOperator_diagGL`.

Now let $`K_0 \supseteq K` be a subgroup with $`G = H K_0`, and suppose that the kernel of $`l`
contains no nonzero subrepresentation of $`\rho`. Then $`l` is injective on the $`K_0`-invariants
({name}`Representation.IntertwiningMap.injOn_invariants`). Suppose also that the coefficients are a
field, that the $`K`-invariants are finite-dimensional, that $`\sigma(t)` is multiplication by $`c`,
and that $`a = [K : K \cap t K t^{-1}] c` is a simple root of the characteristic polynomial of
$`[K t K]` on the $`K`-invariants, so that this polynomial is $`(X - a) \cdot q` with $`q(a) \ne 0`.
Then the projection of the isolated root $`a` ({name}`Module.End.isolatedRootProjection`) maps the
$`K_0`-invariants, if they are nonzero, bijectively onto the $`a`-eigenspace of $`[K t K]`. The
other roots may coincide, and $`[K t K]` need not be diagonalizable.

For an unramified principal series of a $`p`-adic reductive group, $`H` is a Borel subgroup,
$`\sigma` is a character, $`l` is evaluation at $`1`, $`K_0` is hyperspecial, $`K \subseteq K_0` is
a parahoric subgroup, and $`t \in H` satisfies $`K \subseteq (H \cap K) \cdot t K t^{-1}`. The
condition $`G = H K_0` is the Iwasawa decomposition. The result then says that the spherical line
projects isomorphically onto the eigenspace of $`[K t K]` for the eigenvalue $`a`, if $`a` is a
simple root.

The maps in {module -checked}`TauCeti.RepresentationTheory.Smooth.Exponent.UOperator`, which satisfy
$`l (\rho(t) (e_C v)) = \xi(t) \cdot l v` for the average $`e_C` over a compact subgroup $`C`, are
invariant under $`C`. An $`H`-map is in general not invariant under $`K`, and no topology is used
here.

## Main results

* {forward}`Representation.IntertwiningMap.apply_doubleCosetOperator_apply`: the formula for
  $`l([K t K] v)`.
* {forward}`Representation.IntertwiningMap.apply_doubleCosetOperator_apply_eq_smul`: the case in
  which $`\sigma(t)` multiplies $`l v` by a scalar.
* {forward}`Representation.IntertwiningMap.bijOn_isolatedRootProjection`: the projection of the
  $`K_0`-invariants to the eigenspace of an isolated eigenvalue of $`[K t K]`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* V. Pilloni, _Higher coherent cohomology and $`p`-adic modular forms of singular weights_, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Lemma 5.1.5.2, for $`\operatorname{GSp}_4(\mathbb{Q}_p)`
  and its Klingen parahoric subgroup, where the eigenvalues are distinct.
-/

public section

open scoped Pointwise

namespace Representation

/-! ### Double coset operators -/

section Semiring

variable {A G V W : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] {H K : Subgroup G} {ρ : Representation A G V}
  {σ : Representation A H W}

/-- *The image of a double coset operator under an {lean}`H`-map.* Let {lean}`l` be an {lean}`H`-map
from {lean}`ρ` to {lean}`σ` and let $`t \in H` with $`K \subseteq (H \cap K) \cdot t K t^{-1}`. If
{lean}`v` is {lean}`K`-invariant and $`H \cap K` fixes $`\sigma(t) (l v)`, then
$`l([K t K] v) = [K : K \cap t K t^{-1}] \cdot \sigma(t) (l v)`. -/
theorem IntertwiningMap.apply_doubleCosetOperator_apply (l : IntertwiningMap (ρ.comp H.subtype) σ)
    {t : H} (hK : (K : Set G) ⊆
      ((H ⊓ K : Subgroup G) : Set G) * (ConjAct.toConjAct (t : G) • K : Subgroup G))
    {v : V} (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    (hσ : ∀ h : H, (h : G) ∈ K → σ h (σ t (l v)) = σ t (l v)) :
    l (ρ.doubleCosetOperator K t v) =
      (ConjAct.toConjAct (t : G) • K).relIndex K • σ t (l v) := by
  rw [← l.isIntertwining_comp_subtype]
  refine map_doubleCosetOperator_apply l.toLinearMap.toAddMonoidHom (fun k hk ↦ ?_) hv
  obtain ⟨h, ⟨hhH, hhK⟩, _, hc, rfl⟩ := hK hk
  obtain ⟨c, hcK, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).1 hc
  -- For `k = h (t c t⁻¹)` we have `k t = h t c`, and `c ∈ K` fixes `v`.
  have hkt : h * ConjAct.toConjAct (t : G) • c * t = h * t * c := by
    rw [ConjAct.toConjAct_smul]
    group
  have hcv : ρ c v = v := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv c hcK
  have hkv : ρ (h * ConjAct.toConjAct (t : G) • c) (ρ t v) = ρ h (ρ t v) := by
    simpa [hcv] using congr(ρ $hkt v)
  calc l (ρ (h * ConjAct.toConjAct (t : G) • c) (ρ t v))
      = σ ⟨h, hhH⟩ (σ t (l v)) := by
        rw [hkv, l.isIntertwining_comp_subtype ⟨h, hhH⟩, l.isIntertwining_comp_subtype]
    _ = l (ρ t v) := by rw [hσ ⟨h, hhH⟩ hhK, l.isIntertwining_comp_subtype]

/-- *An {lean}`H`-map is an eigenmap of a double coset operator.* Let {lean}`l` be an {lean}`H`-map
from {lean}`ρ` to {lean}`σ` and let $`t \in H` with $`K \subseteq (H \cap K) \cdot t K t^{-1}`. If
{lean}`v` is {lean}`K`-invariant and $`\sigma(t) (l v) = c \cdot l v`, then
$`l([K t K] v) = ([K : K \cap t K t^{-1}] c) \cdot l v`. -/
theorem IntertwiningMap.apply_doubleCosetOperator_apply_eq_smul
    (l : IntertwiningMap (ρ.comp H.subtype) σ) {t : H} (hK : (K : Set G) ⊆
      ((H ⊓ K : Subgroup G) : Set G) * (ConjAct.toConjAct (t : G) • K : Subgroup G))
    {v : V} (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) {c : A} (hc : σ t (l v) = c • l v) :
    l (ρ.doubleCosetOperator K t v) =
      ((ConjAct.toConjAct (t : G) • K).relIndex K * c : A) • l v := by
  rw [l.apply_doubleCosetOperator_apply hK hv fun h hh ↦ ?_, hc, mul_smul, Nat.cast_smul_eq_nsmul]
  -- `H ∩ K` fixes `l v`, as it fixes `v`.
  have hhv : ρ h v = v := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv h hh
  rw [hc, map_smul, ← l.isIntertwining_comp_subtype, hhv]

end Semiring

/-! ### The projection to the eigenspace of an isolated eigenvalue -/

section Field

open Polynomial

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {H K K₀ : Subgroup G} {ρ : Representation k G V} {σ : Representation k H W}

/-- *The projection of the {lean}`K₀`-invariants to the eigenspace of an isolated eigenvalue.* Let
$`K \le K_0` be subgroups of {lean}`G` with $`G = H K_0`, and let {lean}`ρ` be a representation of
{lean}`G` with nonzero {lean}`K₀`-invariants and finite-dimensional {lean}`K`-invariants. Let
{lean}`l` be an {lean}`H`-map from {lean}`ρ` to {lean}`σ` whose kernel contains no nonzero
subrepresentation of {lean}`ρ`. Let $`t \in H` with $`K \subseteq (H \cap K) \cdot t K t^{-1}`, and
suppose that $`\sigma(t) (l v) = c \cdot l v` for every {lean}`K`-invariant $`v`. Let {lean}`U` be
the action of $`[K t K]` on the {lean}`K`-invariants, and suppose that
$`a = [K : K \cap t K t^{-1}] c` is a simple root of its characteristic polynomial, which is then
$`(X - a) \cdot q` with $`q(a) \ne 0`. The projection $`q(a)^{-1} q(U)` maps the
{lean}`K₀`-invariants bijectively onto the {lean}`a`-eigenspace of {lean}`U`. -/
theorem IntertwiningMap.bijOn_isolatedRootProjection (l : IntertwiningMap (ρ.comp H.subtype) σ)
    (hl : ∀ P : Subrepresentation ρ, (∀ v ∈ P, l v = 0) → P = ⊥)
    (hHK₀ : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K₀, g = h * k) (hKK₀ : K ≤ K₀)
    (hne : invariants (ρ.comp K₀.subtype) ≠ ⊥) {t : H} (hK : (K : Set G) ⊆
      ((H ⊓ K : Subgroup G) : Set G) * (ConjAct.toConjAct (t : G) • K : Subgroup G))
    {c : k} (hc : ∀ v ∈ invariants (ρ.comp K.subtype), σ t (l v) = c • l v)
    [FiniteDimensional k (invariants (ρ.comp K.subtype))]
    {U : Module.End k (invariants (ρ.comp K.subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator K t v) {a : k}
    (ha : (ConjAct.toConjAct (t : G) • K).relIndex K * c = a) {q : k[X]}
    (hf : U.charpoly = (X - C a) * q) (hq : q.eval a ≠ 0) :
    Set.BijOn (U.isolatedRootProjection a q)
      ((invariants (ρ.comp K₀.subtype)).submoduleOf (invariants (ρ.comp K.subtype)))
      (U.eigenspace a) := by
  have hle : invariants (ρ.comp K₀.subtype) ≤ invariants (ρ.comp K.subtype) :=
    invariants_comp_subtype_antitone hKK₀
  refine Module.End.bijOn_isolatedRootProjection hf hq (l := l.toLinearMap ∘ₗ Submodule.subtype _)
    (LinearMap.ext fun v ↦ ?_)
    (fun h ↦ hne ((Submodule.disjoint_iff_comap_eq_bot.2 h).eq_bot_of_ge hle))
    fun v hv w hw hvw ↦ Subtype.ext (l.injOn_invariants hl hHK₀ hv hw hvw)
  have hv : (v : V) ∈ weightSpace (ρ.comp K.subtype) 1 := by
    rw [weightSpace_one]
    exact v.property
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.subtype_apply, toLinearMap_apply]
  rw [hU, l.apply_doubleCosetOperator_apply_eq_smul hK hv (hc v v.property), ha]

end Field

end Representation
