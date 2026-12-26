/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.GroupTheory.PGroup.FixedPointSum
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.GroupTheory.Subgroup.Centralizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer homomorphism

For a subgroup $`P` of $`G`, the *Brauer projection* $`\operatorname{Br}_P : R[G] \to R[C_G(P)]`
keeps the coefficients of an element of $`R[G]` on the centralizer $`C_G(P)` and discards the others
({forward}`TauCeti.brauerProjection`). It is $`R`-linear on all of $`R[G]` and is not multiplicative
there: in $`S_3` with $`P = \langle(12)\rangle` and $`r` a $`3`-cycle,
$`\operatorname{Br}_P(r \cdot r^2) = 1` while
$`\operatorname{Br}_P(r) = \operatorname{Br}_P(r^2) = 0`. It vanishes exactly on the elements with
no coefficient on $`C_G(P)`, and conjugation by $`g` carries its kernel at $`P` to its kernel at
$`gPg^{-1}`. Since $`x` has finite support, $`\operatorname{Br}_Q(x) \ne 0` for every $`Q` in a
nonempty directed family of subgroups implies the same at their supremum.

When $`P` is a $`p`-group and $`R` has characteristic $`p`, $`\operatorname{Br}_P` is multiplicative
on the fixed points $`R[G]^P` of conjugation by $`P` ({forward}`TauCeti.brauerProjection_mul`), and
so restricts to an algebra homomorphism $`R[G]^P \to R[C_G(P)]`, the *Brauer homomorphism*
({forward}`TauCeti.brauerHom`). Both hypotheses are needed: over $`\mathbb{Q}`, $`x = r + r^2` gives
$`\operatorname{Br}_P(x^2) = 2` but $`\operatorname{Br}_P(x)^2 = 0`; and over $`\mathbb{F}_2` with
$`P = C_3` and $`x` the sum of the transpositions, $`\operatorname{Br}_P(x^2) = 1 + r + r^2` but
$`\operatorname{Br}_P(x)^2 = 0`.

For a $`p`-group $`P` in characteristic $`p`, every $`x \in R[G]^P` acts as
$`\operatorname{Br}_P(x)` on an $`R[G]`-module on which $`P` acts trivially
({forward}`TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`): the other coefficients of $`x`
come in orbits of conjugation by $`P` of size divisible by $`p`.

For $`Q \le P`, $`C_G(P) \le C_G(Q)` and $`\operatorname{Br}_P` factors through
$`\operatorname{Br}_Q` ({forward}`TauCeti.brauerProjection_eq_comapDomain`).

The Brauer projection of an element of $`R[G]` invariant under conjugation by $`N_G(P)` is again
invariant under $`N_G(P)`, which acts on $`C_G(P)`
({forward}`TauCeti.coeff_brauerProjection_conj_of_mem_conjInvariants`). In particular the image of
$`Z(R[G])` lies in $`R[C_G(P)]^{N_G(P)}`.

For a $`p`-group $`P` in characteristic $`p`, the kernel of
{forward (full := TauCeti.brauerHom)}`brauerHom` is the sum of the relative trace ideals $`R[G]^P_Q`
({name}`TauCeti.relTraceIdeal`) over $`Q < P`: see
{name (scope := "TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel")}`TauCeti.brauerProjection_relTrace_eq_zero`
and
{name (scope := "TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel")}`TauCeti.ker_brauerHom`
in {module -checked}`TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel`. The defect groups of
the blocks of $`R[G]` are the maximal $`p`-subgroups $`P` on which the Brauer homomorphism of the
block idempotent is nonzero; this is not formalized here.

## Main definitions

* {forward}`TauCeti.brauerProjection` applied to $`P`: the coefficient projection
  $`R[G] \to R[C_G(P)]`.
* {forward}`TauCeti.brauerHom` applied to a hypothesis hP: the Brauer homomorphism
  $`R[G]^P \to R[C_G(P)]` (an $`R`-algebra homomorphism)
  for a $`p`-group $`P` in characteristic $`p`.

## Main results

* {forward}`TauCeti.coeff_mapDomainRingHom_brauerProjection`: pushed forward to $`R[G]`,
  $`\operatorname{Br}_P(x)` keeps the coefficients of $`x` on $`C_G(P)`.
* {forward}`TauCeti.brauerProjection_eq_zero_iff`: $`\operatorname{Br}_P(x) = 0` exactly when $`x`
  vanishes on $`C_G(P)`.
* {forward}`TauCeti.brauerProjection_mapRingHom`: $`\operatorname{Br}_P` commutes with a change of
  coefficients given by a ring homomorphism $`f` from $`R` to $`S`, and
  {forward}`TauCeti.brauerProjection_mapRingHom_eq_zero_iff`: for injective $`f`,
  $`\operatorname{Br}_P(f x) = 0 \leftrightarrow \operatorname{Br}_P(x) = 0`.
* {forward}`TauCeti.brauerProjection_sSup_ne_zero_of_directedOn`: if $`\operatorname{Br}_Q(x) \ne 0`
  for every $`Q` in a nonempty directed family $`c`, then
  $`\operatorname{Br}_{\operatorname{sSup}(c)}(x) \ne 0`.
* {forward}`TauCeti.brauerProjection_conj_eq_zero_iff`:
  $`\operatorname{Br}_{gPg^{-1}}(g x g^{-1}) = 0 \leftrightarrow \operatorname{Br}_P(x) = 0`.
* {forward}`TauCeti.brauerProjection_map_domCongr_eq_zero_iff`:
  $`\operatorname{Br}_{\sigma(P)}(\sigma x) = 0 \leftrightarrow \operatorname{Br}_P(x) = 0` for a
  group isomorphism $`\sigma`.
* {forward}`TauCeti.brauerProjection_conj_eq_zero_iff_of_conjRepresentation_eq`: if
  $`g x g^{-1} = x`, for instance if $`x` is central, then
  $`\operatorname{Br}_{gPg^{-1}}(x) = 0 \leftrightarrow \operatorname{Br}_P(x) = 0`.
* {forward}`TauCeti.brauerProjection_mul`:
  $`\operatorname{Br}_P(x y) = \operatorname{Br}_P(x) \operatorname{Br}_P(y)` for
  $`x, y \in R[G]^P`.
* {forward}`TauCeti.coeff_brauerProjection_conj_of_mem_conjInvariants`: $`\operatorname{Br}_P` of an
  element invariant under conjugation by $`N_G(P)`, for instance a central one, is invariant under
  $`N_G(P)`.
* {forward}`TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`: on a module on which the
  $`p`-group $`P` acts trivially, $`x \in R[G]^P` acts as $`\operatorname{Br}_P(x)`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, §12.5, p. 243, and
  Corollary 12.5.4, p. 246.
* A. Martínez, _Modular representation theory of finite groups_, Theorem 4.1, p. 23.
-/

public section

namespace TauCeti

open MonoidAlgebra
open scoped Pointwise

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The *Brauer projection* $`\operatorname{Br}_P : R[G] \to R[C_G(P)]`, which keeps the
coefficients on the centralizer of {lean}`P` and discards the others. It is linear on all of
$`R[G]`, and multiplicative on $`R[G]^P` when {lean}`P` is a $`p`-group in characteristic $`p`
({forward}`TauCeti.brauerProjection_mul`). -/
noncomputable def brauerProjection (P : Subgroup G) :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R (Subgroup.centralizer (P : Set G)) where
  toFun := comapDomain Subtype.val Subtype.val_injective
  map_add' := comapDomain_add _ _
  map_smul' c x := by
    ext
    simp

/-- The coefficient of $`\operatorname{Br}_P(x)` at $`c \in C_G(P)` is the coefficient of {lean}`x`
at {lean}`c`. -/
@[simp]
theorem coeff_brauerProjection (P : Subgroup G) (x : MonoidAlgebra R G)
    (c : Subgroup.centralizer (P : Set G)) :
    (brauerProjection P x).coeff c = x.coeff c := by
  simp [brauerProjection]

/-- Pushing $`\operatorname{Br}_P(x)` forward along the inclusion $`C_G(P) \to G` keeps exactly the
coefficients of {lean}`x` on $`C_G(P)`. -/
theorem coeff_mapDomainRingHom_brauerProjection (P : Subgroup G) (x : MonoidAlgebra R G) (g : G)
    [Decidable (g ∈ Subgroup.centralizer (P : Set G))] :
    (mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype (brauerProjection P x)).coeff g =
      if g ∈ Subgroup.centralizer (P : Set G) then x.coeff g else 0 := by
  rw [mapDomainRingHom_apply, coeff_mapDomain]
  split_ifs with hg
  · simpa using Finsupp.mapDomain_apply_of_injective
      (Subgroup.centralizer (P : Set G)).subtype_injective (brauerProjection P x).coeff ⟨g, hg⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hg)

/-- $`\operatorname{Br}_P(x) = 0` exactly when {lean}`x` has no nonzero coefficient on the
centralizer $`C_G(P)`. -/
theorem brauerProjection_eq_zero_iff {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection P x = 0 ↔ ∀ c ∈ Subgroup.centralizer (P : Set G), x.coeff c = 0 := by
  constructor
  · intro h c hc
    simpa using congrArg (fun y => y.coeff ⟨c, hc⟩) h
  · intro h
    ext c
    simpa using h c c.property

/-- The Brauer projection commutes with a change of coefficients:
$`\operatorname{Br}_P(f x) = f(\operatorname{Br}_P(x))`. -/
@[simp]
theorem brauerProjection_mapRingHom {S : Type*} [CommSemiring S] (f : R →+* S) (P : Subgroup G)
    (x : MonoidAlgebra R G) :
    brauerProjection P (mapRingHom G f x) = mapRingHom _ f (brauerProjection P x) := by
  ext c
  simp

/-- For injective {lean}`f`, $`\operatorname{Br}_P(f x) = 0` exactly when
$`\operatorname{Br}_P(x) = 0`. -/
theorem brauerProjection_mapRingHom_eq_zero_iff {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection P (mapRingHom G f x) = 0 ↔ brauerProjection P x = 0 := by
  simp only [brauerProjection_eq_zero_iff, coeff_mapRingHom, map_eq_zero_iff f hf]

/-- $`\operatorname{Br}_1(x) = 0` exactly when $`x = 0`, since the trivial subgroup is centralized
by all of {lean}`G`. -/
theorem brauerProjection_bot_eq_zero_iff {x : MonoidAlgebra R G} :
    brauerProjection (⊥ : Subgroup G) x = 0 ↔ x = 0 := by
  rw [brauerProjection_eq_zero_iff]
  refine ⟨fun h => ?_, fun h c _ => by simp [h]⟩
  ext c
  simpa using h c (by simp [Subgroup.mem_centralizer_iff])

/-- *The Brauer projection at a directed supremum.* If $`\operatorname{Br}_Q(x) \ne 0` for every
member $`Q` of a nonempty directed family {lean}`c` of subgroups, for instance of a chain, then
$`\operatorname{Br}_{\operatorname{sSup}(c)}(x) \ne 0`. -/
theorem brauerProjection_sSup_ne_zero_of_directedOn {c : Set (Subgroup G)} (hne : c.Nonempty)
    (hc : DirectedOn (· ≤ ·) c) {x : MonoidAlgebra R G}
    (h : ∀ Q ∈ c, brauerProjection Q x ≠ 0) : brauerProjection (sSup c) x ≠ 0 := by
  -- The member `S` of `c` whose centralizer meets the finite support of `x` in the fewest points
  -- gives a point of the support centralizing every member of `c`.
  classical
  let F : Subgroup G → Finset G :=
    fun S => x.coeff.support.filter (· ∈ Subgroup.centralizer (S : Set G))
  have hF : ∀ {S T : Subgroup G}, S ≤ T → F T ⊆ F S := fun hST y hy => by
    simp only [F, Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hST) hy.2⟩
  obtain ⟨S, hS, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ c) (fun S => (F S).card) hne
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ Subgroup.centralizer (S : Set G), x.coeff y ≠ 0 := by
    by_contra! hy
    exact h S hS (brauerProjection_eq_zero_iff.2 hy)
  have hyS : y ∈ F S := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hyx, hy⟩
  -- `y` centralizes every member of `c`.
  have hall : ∀ T ∈ c, y ∈ Subgroup.centralizer (T : Set G) := fun T hT => by
    obtain ⟨U, hU, hSU, hTU⟩ := hc S hS T hT
    rw [← Finset.eq_of_subset_of_card_le (hF hSU) (hmin hU (Finset.card_le_card (hF hSU)))]
      at hyS
    exact Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hTU) (Finset.mem_filter.1 hyS).2
  rw [Ne, brauerProjection_eq_zero_iff]
  push Not
  refine ⟨y, Subgroup.mem_centralizer_iff.2 fun g hg => ?_, hyx⟩
  obtain ⟨T, hT, hgT⟩ := (Subgroup.mem_sSup_of_directedOn hne hc).1 hg
  exact Subgroup.mem_centralizer_iff.1 (hall T hT) g hgT

/-- *The Brauer projection under a group isomorphism.*
$`\operatorname{Br}_{\sigma(P)}(\sigma x) = 0` exactly when $`\operatorname{Br}_P(x) = 0`, because
{lean}`σ` carries $`C_G(P)` onto $`C_{G'}(\sigma(P))`. -/
theorem brauerProjection_map_domCongr_eq_zero_iff {G' : Type*} [Group G'] (σ : G ≃* G')
    {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection (P.map σ.toMonoidHom) (domCongr R R σ x) = 0 ↔ brauerProjection P x = 0 := by
  have hC : Subgroup.centralizer (P.map σ.toMonoidHom : Set G') =
      (Subgroup.centralizer (P : Set G)).map σ.toMonoidHom := by
    simpa using (σ.map_centralizer P).symm
  rw [brauerProjection_eq_zero_iff, brauerProjection_eq_zero_iff, hC]
  simp only [Subgroup.mem_map_equiv, coeff_domCongr]
  exact ⟨fun h c hc ↦ by simpa using h (σ c) (by simpa using hc), fun h c hc ↦ h _ hc⟩

/-- *Conjugation and the Brauer projection.* $`\operatorname{Br}_{gPg^{-1}}(g x g^{-1}) = 0` exactly
when $`\operatorname{Br}_P(x) = 0`. -/
theorem brauerProjection_conj_eq_zero_iff (g : G) {P : Subgroup G} {x : MonoidAlgebra R G} :
    brauerProjection (MulAut.conj g • P) (conjRepresentation R G g x) = 0 ↔
      brauerProjection P x = 0 := by
  rw [conjRepresentation_apply, Subgroup.pointwise_smul_def]
  exact brauerProjection_map_domCongr_eq_zero_iff (MulAut.conj g)

/-- *The Brauer projection of a conjugation-fixed element.* If conjugation by {lean}`g` fixes
{lean}`x`, for instance if {lean}`x` is central, then $`\operatorname{Br}_{gPg^{-1}}(x) = 0` exactly
when $`\operatorname{Br}_P(x) = 0`. -/
theorem brauerProjection_conj_eq_zero_iff_of_conjRepresentation_eq {g : G} {P : Subgroup G}
    {x : MonoidAlgebra R G} (hx : conjRepresentation R G g x = x) :
    brauerProjection (MulAut.conj g • P) x = 0 ↔ brauerProjection P x = 0 := by
  rw [← brauerProjection_conj_eq_zero_iff g (P := P) (x := x), hx]

/-- $`\operatorname{Br}_P` keeps a basis element {lean}`single c r` with $`c \in C_G(P)`. -/
@[simp]
theorem brauerProjection_single_coe (P : Subgroup G) (c : Subgroup.centralizer (P : Set G))
    (r : R) : brauerProjection P (single (c : G) r) = single c r :=
  comapDomain_single_map Subtype.val Subtype.val_injective c r

/-- $`\operatorname{Br}_P` keeps a basis element {lean}`single g r` with $`g \in C_G(P)`. -/
theorem brauerProjection_single_of_mem (P : Subgroup G) {g : G}
    (hg : g ∈ Subgroup.centralizer (P : Set G)) (r : R) :
    brauerProjection P (single g r) = single ⟨g, hg⟩ r :=
  brauerProjection_single_coe P ⟨g, hg⟩ r

/-- $`\operatorname{Br}_P` discards a basis element {lean}`single g r` with $`g \notin C_G(P)`. -/
theorem brauerProjection_single_of_notMem (P : Subgroup G) {g : G}
    (hg : g ∉ Subgroup.centralizer (P : Set G)) (r : R) :
    brauerProjection P (single g r) = 0 :=
  comapDomain_single_of_notMem_range (by simpa using hg) Subtype.val_injective

/-- $`\operatorname{Br}_P(1) = 1`, since $`1 \in C_G(P)`. -/
@[simp]
theorem brauerProjection_one (P : Subgroup G) :
    brauerProjection P (1 : MonoidAlgebra R G) = 1 := by
  rw [one_def, one_def, ← brauerProjection_single_coe, OneMemClass.coe_one]

/-- *The Brauer projection factors through smaller subgroups.* For $`Q \le P`,
$`\operatorname{Br}_P` is $`\operatorname{Br}_Q` followed by restriction of coefficients from
$`C_G(Q)` to $`C_G(P) \le C_G(Q)`. -/
theorem brauerProjection_eq_comapDomain {Q P : Subgroup G} (hQP : Q ≤ P) (x : MonoidAlgebra R G) :
    brauerProjection P x =
      comapDomain (Subgroup.inclusion (Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hQP)))
        (Subgroup.inclusion_injective _) (brauerProjection Q x) := by
  ext c
  simp

/-- *The Brauer projection is invariant under the normalizer.* If {lean}`z` is fixed by conjugation
by {lean}`H` and $`n \in H` normalizes {lean}`P`, then $`\operatorname{Br}_P(z)` is fixed by
conjugation by {lean}`n`, which acts on $`C_G(P)`. For $`H = G`, so {lean}`z` is central
({name}`TauCeti.center_le_conjInvariants`), the image of $`Z(R[G])` lies in $`R[C_G(P)]^{N_G(P)}`.
-/
theorem coeff_brauerProjection_conj_of_mem_conjInvariants {P H : Subgroup G}
    {z : MonoidAlgebra R G} (hz : z ∈ conjInvariants R H) {n : G} (hnH : n ∈ H)
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (c : Subgroup.centralizer (P : Set G)) :
    (brauerProjection P z).coeff
        ⟨n * c * n⁻¹, (Subgroup.normal_subgroupOf_iff (Subgroup.centralizer_le_normalizer _)).1
          inferInstance (c : G) n c.property hn⟩ =
      (brauerProjection P z).coeff c := by
  rw [coeff_brauerProjection, coeff_brauerProjection]
  exact mem_conjInvariants_iff_coeff.1 hz n hnH c

/-- *The Brauer map is multiplicative.* For a {lean}`p`-subgroup {lean}`P` of a finite group
{lean}`G` and {lean}`R` of characteristic {lean}`p`, the Brauer projection is multiplicative on the
elements of $`R[G]` fixed by conjugation by {lean}`P` (Webb, §12.5, p. 243, and Corollary 12.5.4, p.
246). -/
theorem brauerProjection_mul [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) {x y : MonoidAlgebra R G} (hx : x ∈ conjInvariants R P)
    (hy : y ∈ conjInvariants R P) :
    brauerProjection P (x * y) = brauerProjection P x * brauerProjection P y := by
  classical
  have := Fintype.ofFinite G
  ext c
  have hc := Subgroup.mem_centralizer_iff.1 c.property
  rw [coeff_brauerProjection, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  simp only [coeff_brauerProjection]
  rw [IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hP
    (fun r : R => by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]) _ fun g hg a => ?_]
  · exact Finset.sum_subtype _ (fun a => by simp)
      (fun a : G => x.coeff a * y.coeff (a⁻¹ * c)) |>.trans (Fintype.sum_congr _ _ fun a => by simp)
  · have hgc : g⁻¹ * c = c * g⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc g hg, mul_inv_cancel_right]
    rw [(mem_conjInvariants_iff_coeff.1 hx) g hg a]
    congr 1
    rw [← (mem_conjInvariants_iff_coeff.1 hy) g hg (a⁻¹ * c)]
    congr 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, hgc]

/-- The *Brauer homomorphism* $`R[G]^P \to R[C_G(P)]` of a {lean}`p`-subgroup {lean}`P` of a finite
group {lean}`G` in characteristic {lean}`p`: the restriction of the Brauer projection to the fixed
points of conjugation by {lean}`P`, multiplicative by {name}`TauCeti.brauerProjection_mul`. -/
noncomputable def brauerHom [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) :
    conjInvariants R P →ₐ[R] MonoidAlgebra R (Subgroup.centralizer (P : Set G)) :=
  AlgHom.ofLinearMap (brauerProjection P ∘ₗ (conjInvariants R P).val.toLinearMap)
    (by simp) fun x y => by simpa using brauerProjection_mul hP x.property y.property

/-- The Brauer homomorphism is the Brauer projection on $`R[G]^P`. -/
@[simp]
theorem brauerHom_apply [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P : Subgroup G}
    (hP : IsPGroup p P) (x : conjInvariants R P) :
    brauerHom hP x = brauerProjection P (x : MonoidAlgebra R G) := by
  simp [brauerHom]

/-- *The Brauer projection on a module with trivial {lean}`P`-action.* Let {lean}`P` be a
{lean}`p`-subgroup of a finite group {lean}`G` and {lean}`R` a commutative semiring of
characteristic {lean}`p`. On an $`R[G]`-module on which every element of {lean}`P` acts trivially,
an element $`x \in R[G]^P` acts as its Brauer projection $`\operatorname{Br}_P(x)`, pushed forward
along $`C_G(P) \le G`: the coefficients of {lean}`x` off $`C_G(P)` are constant on the orbits of
conjugation by {lean}`P`, which have size divisible by {lean}`p`, and the elements of one orbit act
alike. -/
theorem smul_eq_mapDomainRingHom_brauerProjection_smul [Finite G] {p : ℕ} [Fact p.Prime]
    [CharP R p] {P : Subgroup G} (hP : IsPGroup p P) {x : MonoidAlgebra R G}
    (hx : x ∈ conjInvariants R P) {M : Type*} [AddCommMonoid M] [Module (MonoidAlgebra R G) M]
    (hM : ∀ g ∈ P, ∀ m : M, of R G g • m = m) (m : M) :
    x • m = mapDomainRingHom R (Subgroup.centralizer (P : Set G)).subtype
      (brauerProjection P x) • m := by
  classical
  have := Fintype.ofFinite G
  -- An element `y` of `R[G]` acts on `m` as the sum of its homogeneous components.
  have hsum (y : MonoidAlgebra R G) : y • m = ∑ a, single a (y.coeff a) • m := by
    conv_lhs => rw [← sum_coeff_single y]
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.sum_smul]
  have hp (n : M) : p • n = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (MonoidAlgebra R G), natCast_def, CharP.cast_eq_zero, single_zero,
      zero_smul]
  rw [hsum, hsum, IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hP hp _ fun g hg a => ?_]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_mapDomainRingHom_brauerProjection]
    split_ifs <;> simp
  · -- Conjugation by `g ∈ P` fixes the coefficient of `x` and the action on `m`.
    have hconj : single (g * a * g⁻¹) (x.coeff a) =
        of R G g * single a (x.coeff a) * of R G g⁻¹ := by
      simp [of_apply, single_mul_single]
    rw [(mem_conjInvariants_iff_coeff.1 hx) g hg a, hconj, mul_smul, mul_smul, hM _ (inv_mem hg),
      hM g hg]

end TauCeti
