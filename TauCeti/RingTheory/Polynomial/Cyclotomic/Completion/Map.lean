/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Topology

import TauCeti.RingTheory.AdjoinRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient and root-order functoriality of the cyclotomic completion

Habiro's cyclotomic completion $`\operatorname{CycloCompletion}(R, S)` is functorial in two
directions:

1. *Order restriction* ({forward}`TauCeti.CycloCompletion.restrict`): for $`T \subseteq S`,
   $`\operatorname{cycloIndex}(R, T) \le \operatorname{cycloIndex}(R, S)`, giving a continuous
   $`R`-algebra homomorphism from $`\operatorname{CycloCompletion}(R, S)` to
   $`\operatorname{CycloCompletion}(R, T)` that forgets quotient coordinates outside
   $`\operatorname{cycloIndex}(R, T)`.
2. *Coefficient change* ({forward}`TauCeti.CycloCompletion.map`,
   {forward}`TauCeti.CycloCompletion.mapAlgHom`): for a ring homomorphism $`\varphi` from $`R` to
   $`R'`, polynomial base change carries $`\operatorname{cycloIndex}(R, S)` onto
   $`\operatorname{cycloIndex}(R', S)`, so
   $`\operatorname{fromPoly}(R', S) \circ \operatorname{mapRingHom}(\varphi)` is $`S`-cyclotomically
   continuous and extends uniquely to a continuous ring homomorphism from
   $`\operatorname{CycloCompletion}(R, S)` to $`\operatorname{CycloCompletion}(R', S)` (an
   $`A`-algebra homomorphism when $`\varphi` is an $`A`-algebra map).

Order restriction and coefficient change commute
({forward (full := TauCeti.CycloCompletion.restrict_map)}`CycloCompletion.restrict_map`). At any
finite index $`f : \operatorname{cycloIndex}(R, S)`, scalar extension along $`R \to R'` on the
completed quotient modulo $`f` recovers the completed quotient of
$`\operatorname{CycloCompletion}(R', S)` modulo the image of $`f` under
$`\operatorname{algebraMap}(R, R')` via ordinary tensor product
({forward (full := TauCeti.CycloCompletion.tensorQuotientSpanAlgEquiv)}`CycloCompletion.tensorQuotientSpanAlgEquiv`).

Following Habiro (Lemma 3.1), {forward}`TauCeti.CycloCompletion.map` applied to φ and $`S` preserves
both injectivity and surjectivity:

* when $`\varphi` is injective, monic division remainders commute with {name}`Polynomial.map` along
  φ, giving injectivity at every finite quotient and hence on
  $`\operatorname{CycloCompletion}(R, S)`
  ({forward (full := TauCeti.CycloCompletion.map_injective)}`CycloCompletion.map_injective`);
* when $`\varphi` is surjective, inductively lifting successive residual quotients along the
  countable cofinal chain $`\operatorname{cycloChain}(R, S)` constructs a preimage in
  $`\operatorname{CycloCompletion}(R, S)`
  ({forward (full := TauCeti.CycloCompletion.map_surjective)}`CycloCompletion.map_surjective`).

When the kernel of $`\varphi` is finitely generated, it generates the kernel of
{forward (full := TauCeti.CycloCompletion.map)}`map` applied to φ and $`S`
({forward (full := TauCeti.CycloCompletion.ker_map)}`CycloCompletion.ker_map`). The polynomial
approximants along $`\operatorname{cycloChain}(R, S)` of an element of the kernel have coefficients
in the kernel of $`\varphi`
({forward (full := TauCeti.CycloCompletion.map_approxPoly)}`CycloCompletion.map_approxPoly`), and so
do the quotients of their successive differences by the chain. Their coefficients with respect to a
finite generating family of the kernel of $`\varphi` assemble into elements of
$`\operatorname{CycloCompletion}(R, S)`. So for a surjective $`\varphi` with finitely generated
kernel, {forward (full := TauCeti.CycloCompletion.map)}`map` applied to φ and $`S` identifies the
quotient of $`\operatorname{CycloCompletion}(R, S)` by the kernel of $`\varphi` with
$`\operatorname{CycloCompletion}(R', S)`
({forward (full := TauCeti.CycloCompletion.quotientEquivOfSurjective)}`CycloCompletion.quotientEquivOfSurjective`),
for instance $`\mathbb{Z}[q]^S / (2)` with $`\mathbb{F}_2[q]^S`.

## Main definitions

* {forward}`TauCeti.CycloCompletion.restrict`: root-order restriction from
  $`\operatorname{CycloCompletion}(R, S)` to $`\operatorname{CycloCompletion}(R, T)` for
  $`T \subseteq S`.
* {forward}`TauCeti.CycloCompletion.map`, {forward}`TauCeti.CycloCompletion.mapAlgHom`: coefficient
  functoriality along $`\varphi` from $`R` to $`R'` (respectively an $`A`-algebra homomorphism
  $`\varphi` from $`R` to $`R'`).
* {forward}`TauCeti.CycloCompletion.tensorQuotientSpanAlgEquiv`: finite-level base-change
  isomorphism of $`R'`-algebras
  $`R' \otimes_R (\operatorname{CycloCompletion}(R, S) / (f)) \simeq \operatorname{CycloCompletion}(R', S) / (\operatorname{map}(\operatorname{algebraMap}(R, R'), f))`.
* {forward}`TauCeti.CycloCompletion.quotientEquivOfSurjective`: for a surjective $`\varphi` from
  $`R` to $`R'` with finitely generated kernel, the identification of the quotient of
  $`\operatorname{CycloCompletion}(R, S)` by the kernel of $`\varphi` with
  $`\operatorname{CycloCompletion}(R', S)`.

## Main results

* {forward}`TauCeti.CycloCompletion.continuous_restrict`,
  {forward}`TauCeti.CycloCompletion.continuous_map`: continuity of
  {forward (full := TauCeti.CycloCompletion.restrict)}`restrict` and
  {forward (full := TauCeti.CycloCompletion.map)}`map`.
* {forward}`TauCeti.CycloCompletion.proj_mk_restrict`: the residue modulo an index $`f` of $`T` of
  the restriction of $`x` is the residue of $`x` modulo $`f`.
* {forward}`TauCeti.CycloCompletion.universalValues_apply_eq_proj_restrict`,
  {forward}`TauCeti.CycloCompletion.universalValues_restrict`: the universal value at an order $`n`
  is the residue modulo $`\Phi_n` of the restriction to $`\{n\}`, and taking universal values
  commutes with restriction.
* {forward}`TauCeti.CycloCompletion.restrict_map`: commuting square between
  {forward (full := TauCeti.CycloCompletion.restrict)}`restrict` and
  {forward (full := TauCeti.CycloCompletion.map)}`map`.
* {forward}`TauCeti.CycloCompletion.map_injective`:
  {forward (full := TauCeti.CycloCompletion.map)}`map` applied to φ and $`S` is injective when
  $`\varphi` is injective.
* {forward}`TauCeti.CycloCompletion.map_surjective`:
  {forward (full := TauCeti.CycloCompletion.map)}`map` applied to φ and $`S` is surjective when
  $`\varphi` is surjective.
* {forward}`TauCeti.CycloCompletion.map_approxPoly`: coefficient change commutes with the polynomial
  approximants along $`\operatorname{cycloChain}(R, S)`.
* {forward}`TauCeti.CycloCompletion.map_ker_le_ker_map`, {forward}`TauCeti.CycloCompletion.ker_map`:
  the kernel of $`\varphi` generates an ideal contained in the kernel of
  $`\operatorname{map}(\varphi, S)`, and when it is finitely generated it generates that kernel.

## References

* K. Habiro, _Cyclotomic completions of polynomial rings_, Publ. Res. Inst. Math. Sci. *40*
  (2004), 1127–1146, §3.1 (Lemma 3.1), §5 (proof of Theorem 5.2) and §7.3, p. 1144.
-/

public section

open Filter Polynomial TensorProduct
open scoped Topology

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

section Restrict

variable {R : Type*} [CommRing R]

/-- Root-order restriction {lean}`CycloCompletion R S →ₐ[R] CycloCompletion R T` for
$`T \subseteq S`, forgetting quotient coordinates outside {lean}`cycloIndex R T`. -/
noncomputable def restrict (R : Type*) [CommRing R] {S T : Set ℕ} (hTS : T ⊆ S) :
    CycloCompletion R S →ₐ[R] CycloCompletion R T :=
  liftCompatAlgHom (g := fun f : cycloIndex R T ↦ (f : R[X]))
    (fun f ↦ proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (Submonoid.inclusion (cycloIndex_mono hTS) f))
    (fun f f' h ↦ algHomOfDvd_comp_proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (i := Submonoid.inclusion (cycloIndex_mono hTS) f)
      (j := Submonoid.inclusion (cycloIndex_mono hTS) f') h)

@[simp]
theorem proj_restrict {S T : Set ℕ} (hTS : T ⊆ S) (f : cycloIndex R T)
    (x : CycloCompletion R S) :
    proj f (restrict R hTS x) = proj (Submonoid.inclusion (cycloIndex_mono hTS) f) x :=
  proj_liftCompatAlgHom _ f x

/-- The coordinate equation of restriction for an index given by a polynomial {lean}`f` of
{lean}`T`: the residue modulo {lean}`f` of the restriction of {lean}`x` is the residue of {lean}`x`
modulo {lean}`f`, as an index of {lean}`S`. -/
theorem proj_mk_restrict {S T : Set ℕ} (hTS : T ⊆ S) {f : R[X]} (hf : f ∈ cycloIndex R T)
    (x : CycloCompletion R S) :
    proj ⟨f, hf⟩ (restrict R hTS x) = proj ⟨f, cycloIndex_mono hTS hf⟩ x :=
  -- `Submonoid.inclusion` keeps the polynomial `f` and transports its membership proof, so the
  -- index of `proj_restrict` is `⟨f, cycloIndex_mono hTS hf⟩` by definition.
  proj_restrict hTS ⟨f, hf⟩ x

@[simp]
theorem restrict_fromPoly {S T : Set ℕ} (hTS : T ⊆ S) (p : R[X]) :
    restrict R hTS (fromPoly R S p) = fromPoly R T p := by
  ext f
  rw [proj_restrict, proj_fromPoly, proj_fromPoly]
  rfl

@[simp]
theorem restrict_comp_fromPoly {S T : Set ℕ} (hTS : T ⊆ S) :
    (restrict R hTS).comp (fromPoly R S) = fromPoly R T :=
  AlgHom.ext (restrict_fromPoly hTS)

@[simp]
theorem restrict_rfl (R : Type*) [CommRing R] (S : Set ℕ) :
    restrict R (Set.Subset.rfl : S ⊆ S) = AlgHom.id R (CycloCompletion R S) := by
  refine AlgHom.ext fun x ↦ ext fun f ↦ ?_
  rw [proj_restrict, AlgHom.id_apply]
  rfl

theorem restrict_rfl_apply {S : Set ℕ} (x : CycloCompletion R S) :
    restrict R (Set.Subset.rfl : S ⊆ S) x = x := by
  rw [restrict_rfl, AlgHom.id_apply]

theorem restrict_comp {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S) :
    (restrict R hUT).comp (restrict R hTS) = restrict R (hUT.trans hTS) := by
  refine AlgHom.ext fun x ↦ ext fun f ↦ ?_
  rw [AlgHom.comp_apply, proj_restrict, proj_restrict, proj_restrict]
  rfl

@[simp]
theorem restrict_restrict {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S)
    (x : CycloCompletion R S) :
    restrict R hUT (restrict R hTS x) = restrict R (hUT.trans hTS) x :=
  AlgHom.congr_fun (restrict_comp hUT hTS) x

/-- The universal value of {lean}`x` at an order $`n \in T` is the residue modulo $`\Phi_n` of the
restriction of {lean}`x` to $`\{n\}`. -/
theorem universalValues_apply_eq_proj_restrict {S T : Set ℕ} (hTS : T ⊆ S)
    (x : CycloCompletion R S) (n : T) :
    universalValues R hTS x n =
      proj (⟨cyclotomic n R, cyclotomic_mem_cycloIndex rfl⟩ : cycloIndex R {(n : ℕ)})
        (restrict R (Set.singleton_subset_iff.2 (hTS n.property)) x) := by
  rw [universalValues_apply, proj_mk_restrict]

/-- The universal values at $`U \subseteq T` of the restriction to {lean}`T` are the universal
values at {lean}`U`. -/
@[simp]
theorem universalValues_restrict {S T U : Set ℕ} (hUT : U ⊆ T) (hTS : T ⊆ S)
    (x : CycloCompletion R S) :
    universalValues R hUT (restrict R hTS x) = universalValues R (hUT.trans hTS) x := by
  funext n
  rw [universalValues_apply, universalValues_apply, proj_mk_restrict]

/-- Root-order restriction {lean}`restrict R hTS` is continuous. -/
@[fun_prop, continuity]
theorem continuous_restrict {S T : Set ℕ} (hTS : T ⊆ S) : Continuous (restrict R hTS) := by
  rw [continuous_iff]
  intro f
  have hcomp : (proj f ∘ restrict R hTS) =
      (proj (Submonoid.inclusion (cycloIndex_mono hTS) f) :
        CycloCompletion R S → AdjoinRoot (f : R[X])) :=
    funext (proj_restrict hTS f)
  rw [hcomp]
  exact isLocallyConstant_proj (Submonoid.inclusion (cycloIndex_mono hTS) f)

end Restrict

section Map

variable {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']

/-- Composing {lean}`Polynomial.mapRingHom φ` with {lean}`fromPoly R' S` yields an
{lean}`S`-cyclotomically continuous ring homomorphism {lean}`R[X] →+* CycloCompletion R' S`. -/
theorem isCycloContinuous_fromPoly_comp_mapRingHom (φ : R →+* R') (S : Set ℕ) :
    IsCycloContinuous S
      ((fromPoly R' S : R'[X] →+* CycloCompletion R' S).comp (Polynomial.mapRingHom φ)) :=
  (isCycloContinuous_fromPoly R' S).comp_mapRingHom φ

/-- The continuous ring homomorphism {lean}`CycloCompletion R S →+* CycloCompletion R' S` induced by
a ring homomorphism {lean}`φ : R →+* R'`. -/
noncomputable def map (φ : R →+* R') (S : Set ℕ) :
    CycloCompletion R S →+* CycloCompletion R' S :=
  lift S (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

@[simp]
theorem map_fromPoly (φ : R →+* R') (S : Set ℕ) (p : R[X]) :
    map φ S (fromPoly R S p) = fromPoly R' S (p.map φ) :=
  lift_fromPoly (isCycloContinuous_fromPoly_comp_mapRingHom φ S) p

@[simp]
theorem map_comp_fromPoly (φ : R →+* R') (S : Set ℕ) :
    (map φ S).comp (fromPoly R S : R[X] →+* CycloCompletion R S) =
      (fromPoly R' S : R'[X] →+* CycloCompletion R' S).comp (Polynomial.mapRingHom φ) :=
  lift_comp_fromPoly (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

theorem map_fromPoly_X (φ : R →+* R') (S : Set ℕ) :
    map φ S (fromPoly R S X) = fromPoly R' S X := by
  rw [map_fromPoly, Polynomial.map_X]

theorem map_fromPoly_C (φ : R →+* R') (S : Set ℕ) (r : R) :
    map φ S (fromPoly R S (C r)) = fromPoly R' S (C (φ r)) := by
  rw [map_fromPoly, Polynomial.map_C]

@[simp]
theorem map_algebraMap (φ : R →+* R') (S : Set ℕ) (r : R) :
    map φ S (algebraMap R (CycloCompletion R S) r) =
      algebraMap R' (CycloCompletion R' S) (φ r) := by
  rw [← fromPoly_C, map_fromPoly_C, fromPoly_C]

/-- The coefficient-change homomorphism {lean}`map φ S` is continuous. -/
@[fun_prop, continuity]
theorem continuous_map (φ : R →+* R') (S : Set ℕ) : Continuous (map φ S) :=
  continuous_lift (isCycloContinuous_fromPoly_comp_mapRingHom φ S)

/-- Compatibility of {name}`CycloCompletion.map` with quotient projections: whenever
{lean}`(f' : R'[X]) ∣ (f : R[X]).map φ`, the {lean}`f'`-projection of {lean}`map φ S x` is the image
of {lean}`proj f x` under {name}`AdjoinRoot.map`. -/
theorem proj_map (φ : R →+* R') {S : Set ℕ} {f : cycloIndex R S} {f' : cycloIndex R' S}
    (h : (f' : R'[X]) ∣ (f : R[X]).map φ) (x : CycloCompletion R S) :
    proj f' (map φ S x) = AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h (proj f x) := by
  let _ : TopologicalSpace (AdjoinRoot (f' : R'[X])) := ⊥
  have : DiscreteTopology (AdjoinRoot (f' : R'[X])) := discreteTopology_bot _
  let lhs : CycloCompletion R S →+* AdjoinRoot (f' : R'[X]) :=
    ((proj f' : CycloCompletion R' S →ₐ[R'] _) : CycloCompletion R' S →+* _).comp (map φ S)
  let rhs : CycloCompletion R S →+* AdjoinRoot (f' : R'[X]) :=
    (AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h).comp
      ((proj f : CycloCompletion R S →ₐ[R] _) : CycloCompletion R S →+* _)
  have hlhs : Continuous lhs := (continuous_proj f').comp (continuous_map φ S)
  have hrhs : Continuous rhs :=
    ((isLocallyConstant_proj f).comp (AdjoinRoot.map φ (f : R[X]) (f' : R'[X]) h)).continuous
  have heq : lhs = rhs := by
    refine ringHom_ext_of_continuous hlhs hrhs (RingHom.ext fun p ↦ ?_)
    simp [lhs, rhs]
  exact RingHom.congr_fun heq x

/-- Coefficient change commutes with the polynomial approximants along the cofinal chain: the
approximant of {lean}`map φ S x` modulo {lean}`cycloChain R' S N` is the image under
{lean}`Polynomial.map φ` of the approximant of {lean}`x` modulo {lean}`cycloChain R S N`. -/
@[simp]
theorem map_approxPoly (φ : R →+* R') {S : Set ℕ} (x : CycloCompletion R S) (N : ℕ) :
    (approxPoly x N).map φ = approxPoly (map φ S x) N := by
  have hc : ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) ∣
      ((cycloChainIndex R S N : cycloIndex R S) : R[X]).map φ := by
    rw [coe_cycloChainIndex, coe_cycloChainIndex, map_cycloChain]
  have hm := cycloIndex.monic (cycloChainIndex R S N)
  have hm' := cycloIndex.monic (cycloChainIndex R' S N)
  rw [coe_cycloChainIndex] at hm hm'
  -- Both sides are reduced modulo `cycloChain R' S N` and have the same residue.
  rw [← approxPoly_modByMonic (map φ S x), ← approxPoly_modByMonic x, map_modByMonic φ hm,
    map_cycloChain]
  refine modByMonic_eq_of_dvd_sub hm' ?_
  rw [← coe_cycloChainIndex, ← AdjoinRoot.mk_eq_zero, map_sub, mk_approxPoly, proj_map φ hc,
    ← mk_approxPoly x N, AdjoinRoot.map_mk, sub_self]

@[simp]
theorem map_id (R : Type*) [CommRing R] (S : Set ℕ) :
    map (RingHom.id R) S = RingHom.id (CycloCompletion R S) := by
  refine ringHom_ext_of_continuous (continuous_map _ _) continuous_id (RingHom.ext fun p ↦ ?_)
  simp

theorem map_id_apply {S : Set ℕ} (x : CycloCompletion R S) :
    map (RingHom.id R) S x = x := by
  rw [map_id, RingHom.id_apply]

theorem map_comp (ψ : R' →+* R'') (φ : R →+* R') (S : Set ℕ) :
    (map ψ S).comp (map φ S) = map (ψ.comp φ) S := by
  refine ringHom_ext_of_continuous ((continuous_map ψ S).comp (continuous_map φ S))
    (continuous_map (ψ.comp φ) S) (RingHom.ext fun p ↦ ?_)
  simp [Polynomial.map_map]

@[simp]
theorem map_map (ψ : R' →+* R'') (φ : R →+* R') {S : Set ℕ} (x : CycloCompletion R S) :
    map ψ S (map φ S x) = map (ψ.comp φ) S x :=
  RingHom.congr_fun (map_comp ψ φ S) x

/-- Root-order restriction and coefficient functoriality commute as ring homomorphisms. -/
theorem restrict_comp_map (φ : R →+* R') {S T : Set ℕ} (hTS : T ⊆ S) :
    (restrict R' hTS : CycloCompletion R' S →+* CycloCompletion R' T).comp (map φ S) =
      (map φ T).comp (restrict R hTS : CycloCompletion R S →+* CycloCompletion R T) := by
  refine ringHom_ext_of_continuous ((continuous_restrict hTS).comp (continuous_map φ S))
    ((continuous_map φ T).comp (continuous_restrict hTS)) (RingHom.ext fun p ↦ ?_)
  simp

/-- Root-order restriction and coefficient functoriality commute on elements. -/
@[simp]
theorem restrict_map (φ : R →+* R') {S T : Set ℕ} (hTS : T ⊆ S) (x : CycloCompletion R S) :
    restrict R' hTS (map φ S x) = map φ T (restrict R hTS x) :=
  RingHom.congr_fun (restrict_comp_map φ hTS) x

/-- {lean}`A`-algebra homomorphism version of {name}`CycloCompletion.map` for an {lean}`A`-algebra
homomorphism {lean}`φ : R →ₐ[A] R'` over a common base commutative semiring {lean}`A`. -/
noncomputable def mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    CycloCompletion R S →ₐ[A] CycloCompletion R' S :=
  liftAlgHom S (ψ := ((fromPoly R' S).restrictScalars A).comp (Polynomial.mapAlgHom φ))
    (isCycloContinuous_fromPoly_comp_mapRingHom (φ : R →+* R') S)

@[simp]
theorem coe_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    ⇑(mapAlgHom φ S) = ⇑(map (φ : R →+* R') S) :=
  coe_liftAlgHom _

@[simp]
theorem toRingHom_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom φ S : CycloCompletion R S →+* CycloCompletion R' S) = map (φ : R →+* R') S :=
  toRingHom_liftAlgHom _

@[simp]
theorem mapAlgHom_comp_fromPoly {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom φ S).comp ((fromPoly R S).restrictScalars A) =
      ((fromPoly R' S).restrictScalars A).comp (Polynomial.mapAlgHom φ) :=
  liftAlgHom_comp_restrictScalars_fromPoly _

@[simp]
theorem mapAlgHom_id (A R : Type*) [CommSemiring A] [CommRing R] [Algebra A R] (S : Set ℕ) :
    mapAlgHom (AlgHom.id A R) S = AlgHom.id A (CycloCompletion R S) := by
  ext x
  simp

theorem mapAlgHom_comp {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R'] [Algebra A R'']
    (ψ : R' →ₐ[A] R'') (φ : R →ₐ[A] R') (S : Set ℕ) :
    (mapAlgHom ψ S).comp (mapAlgHom φ S) = mapAlgHom (ψ.comp φ) S :=
  AlgHom.ext fun x ↦ by
    simp only [AlgHom.comp_apply, coe_mapAlgHom, map_map]
    rfl

@[fun_prop, continuity]
theorem continuous_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') (S : Set ℕ) :
    Continuous (mapAlgHom φ S) :=
  continuous_liftAlgHom _

/-- Commuting square between {name}`restrict` and {name}`mapAlgHom` in the category of
{lean}`A`-algebras. -/
theorem restrict_comp_mapAlgHom {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A R']
    (φ : R →ₐ[A] R') {S T : Set ℕ} (hTS : T ⊆ S) :
    ((restrict R' hTS).restrictScalars A).comp (mapAlgHom φ S) =
      (mapAlgHom φ T).comp ((restrict R hTS).restrictScalars A) := by
  ext x
  simp

end Map

section FiniteQuotientBaseChange

variable {R : Type*} [CommRing R] {S : Set ℕ}

/-- At any finite index {lean}`f : cycloIndex R S`, base change of the completed quotient
{lean}`CycloCompletion R S ⧸ Ideal.span {fromPoly R S f}` along $`R \to R'` is canonically
isomorphic as an {lean}`R'`-algebra to
{lean}`CycloCompletion R' S ⧸ Ideal.span {fromPoly R' S ((f : R[X]).map (algebraMap R R'))}`. -/
noncomputable def tensorQuotientSpanAlgEquiv (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) :
    R' ⊗[R] (CycloCompletion R S ⧸ Ideal.span {fromPoly R S (f : R[X])}) ≃ₐ[R']
      CycloCompletion R' S ⧸
        Ideal.span {fromPoly R' S ((f : R[X]).map (algebraMap R R'))} :=
  let f' : cycloIndex R' S := ⟨(f : R[X]).map (algebraMap R R'),
    map_mem_cycloIndex (algebraMap R R') f.property⟩
  (Algebra.TensorProduct.congr AlgEquiv.refl (quotientSpanAlgEquiv f)).trans <|
    (AdjoinRoot.algebraTensorAlgEquiv R' (f : R[X])).trans (quotientSpanAlgEquiv f').symm

theorem tensorQuotientSpanAlgEquiv_one_tmul_mk (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (x : CycloCompletion R S) :
    tensorQuotientSpanAlgEquiv R' f (1 ⊗ₜ Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (map (algebraMap R R') S x) := by
  let f' : cycloIndex R' S := ⟨(f : R[X]).map (algebraMap R R'),
    map_mem_cycloIndex (algebraMap R R') f.property⟩
  apply (quotientSpanAlgEquiv f').injective
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj f x)
  have h1 : tensorQuotientSpanAlgEquiv R' f (1 ⊗ₜ Ideal.Quotient.mk _ x) =
      (quotientSpanAlgEquiv f').symm
        (AdjoinRoot.algebraTensorAlgEquiv R' (f : R[X]) (1 ⊗ₜ proj f x)) := by
    simp [tensorQuotientSpanAlgEquiv, f']
  rw [h1, AlgEquiv.apply_symm_apply, quotientSpanAlgEquiv_mk,
    proj_map (algebraMap R R') (f := f) (f' := f') dvd_rfl x, ← hp,
    AdjoinRoot.algebraTensorAlgEquiv_one_tmul_mk, AdjoinRoot.map_mk]

@[simp]
theorem tensorQuotientSpanAlgEquiv_tmul_mk (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (r' : R') (x : CycloCompletion R S) :
    tensorQuotientSpanAlgEquiv R' f (r' ⊗ₜ Ideal.Quotient.mk _ x) =
      r' • Ideal.Quotient.mk _ (map (algebraMap R R') S x) := by
  have htmul : (r' ⊗ₜ Ideal.Quotient.mk _ x :
      R' ⊗[R] (CycloCompletion R S ⧸ Ideal.span {fromPoly R S (f : R[X])})) =
      r' • (1 ⊗ₜ Ideal.Quotient.mk _ x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [htmul]
  exact ((tensorQuotientSpanAlgEquiv R' f).map_smul' r' _).trans
    (congrArg (r' • ·) (tensorQuotientSpanAlgEquiv_one_tmul_mk R' f x))

@[simp]
theorem tensorQuotientSpanAlgEquiv_symm_mk_map (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) (x : CycloCompletion R S) :
    (tensorQuotientSpanAlgEquiv R' f).symm
        (Ideal.Quotient.mk _ (map (algebraMap R R') S x)) =
      1 ⊗ₜ Ideal.Quotient.mk _ x :=
  (tensorQuotientSpanAlgEquiv R' f).symm_apply_eq.mpr
    (tensorQuotientSpanAlgEquiv_one_tmul_mk R' f x).symm

@[simp]
theorem tensorQuotientSpanAlgEquiv_symm_mk_fromPoly_X (R' : Type*) [CommRing R'] [Algebra R R']
    (f : cycloIndex R S) :
    (tensorQuotientSpanAlgEquiv R' f).symm
        (Ideal.Quotient.mk _ (fromPoly R' S X)) =
      1 ⊗ₜ Ideal.Quotient.mk _ (fromPoly R S X) := by
  rw [← map_fromPoly_X (algebraMap R R') S, tensorQuotientSpanAlgEquiv_symm_mk_map]

end FiniteQuotientBaseChange

section InjectiveAndSurjective

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- *Coefficient injectivity (Habiro, Lemma 3.1).* If {lean}`φ : R →+* R'` is injective, then
{lean}`CycloCompletion.map φ S : CycloCompletion R S →+* CycloCompletion R' S` is injective. -/
theorem map_injective {φ : R →+* R'} (hφ : Function.Injective φ) (S : Set ℕ) :
    Function.Injective (map φ S) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext f
  rw [map_zero]
  let f' : cycloIndex R' S := ⟨(f : R[X]).map φ, map_mem_cycloIndex φ f.property⟩
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (proj f x)
  have hproj := proj_map φ (f := f) (f' := f') dvd_rfl x
  rw [hx, map_zero, ← hr, AdjoinRoot.map_mk] at hproj
  have hdvd : (f : R[X]) ∣ r :=
    (Polynomial.map_dvd_map φ hφ (cycloIndex.monic f)).mp
      (AdjoinRoot.mk_eq_zero.mp hproj.symm)
  rw [← hr, AdjoinRoot.mk_eq_zero.mpr hdvd]

/-- *Coefficient surjectivity (Habiro, Lemma 3.1).* If {lean}`φ : R →+* R'` is surjective, then
{lean}`CycloCompletion.map φ S : CycloCompletion R S →+* CycloCompletion R' S` is surjective. -/
theorem map_surjective {φ : R →+* R'} (hφ : Function.Surjective φ) (S : Set ℕ) :
    Function.Surjective (map φ S) := by
  intro y
  -- Lift the successive polynomial quotients `(approxPoly y (N + 1) - approxPoly y N) / cycloChain`
  -- along `φ` and assemble their partial sums into a `cycloChain`-compatible sequence in `R[X]`.
  choose q' hq' using fun N : ℕ ↦ dvd_approxPoly_sub_of_le (Nat.le_succ N) y
  choose q hq using fun N : ℕ ↦ Polynomial.map_surjective φ hφ (q' N)
  let p : ℕ → R[X] := Nat.rec 0 fun N pN ↦ pN + cycloChain R S N * q N
  have hp_map : ∀ N : ℕ, (p N).map φ = approxPoly y N := by
    intro N
    induction N with
    | zero => simp [p]
    | succ N ih =>
      calc
        (p (N + 1)).map φ = (p N).map φ + (cycloChain R S N).map φ * (q N).map φ := by
          simp [p]
        _ = approxPoly y N + cycloChain R' S N * q' N := by
          rw [ih, map_cycloChain, hq N]
        _ = approxPoly y (N + 1) := by rw [← hq' N, add_sub_cancel]
  have hp_step : ∀ N : ℕ, cycloChain R S N ∣ p (N + 1) - p N := fun N ↦
    ⟨q N, by dsimp only [p]; ring⟩
  obtain ⟨x, hx⟩ := exists_proj_cycloChainIndex_eq_mk hp_step
  refine ⟨x, ext_of_cycloChain fun N ↦ ?_⟩
  have hchain : ((cycloChainIndex R' S N : cycloIndex R' S) : R'[X]) ∣
      ((cycloChainIndex R S N : cycloIndex R S) : R[X]).map φ := by
    rw [coe_cycloChainIndex, coe_cycloChainIndex, map_cycloChain]
  rw [proj_map φ hchain x, hx N, AdjoinRoot.map_mk, hp_map N, mk_approxPoly]

end InjectiveAndSurjective

section Kernel

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The ideal of {lean}`CycloCompletion R S` generated by the kernel of {lean}`φ : R →+* R'` lies in
the kernel of {lean}`map φ S`. -/
theorem map_ker_le_ker_map (φ : R →+* R') (S : Set ℕ) :
    (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) ≤ RingHom.ker (map φ S) :=
  Ideal.map_le_iff_le_comap.2 fun r hr ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker, map_algebraMap, RingHom.mem_ker.1 hr, map_zero]

/-- *Kernel of coefficient change.* If the kernel of {lean}`φ : R →+* R'` is finitely generated, the
kernel of {lean}`map φ S : CycloCompletion R S →+* CycloCompletion R' S` is the ideal generated by
the kernel of {lean}`φ`. -/
theorem ker_map {φ : R →+* R'} (hφ : (RingHom.ker φ).FG) (S : Set ℕ) :
    RingHom.ker (map φ S) = (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) := by
  refine le_antisymm (fun x hx ↦ ?_) (map_ker_le_ker_map φ S)
  obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hφ
  rw [Ideal.submodule_span_eq] at hg
  -- The approximants of `x` have coefficients in the kernel of `φ`, and so do the quotients `d N`
  -- of their successive differences by the chain.
  have ha (N : ℕ) : (approxPoly x N).map φ = 0 := by
    rw [map_approxPoly, RingHom.mem_ker.1 hx, approxPoly_zero_left]
  have hd (N : ℕ) : ∃ d : R[X], d.map φ = 0 ∧
      approxPoly x (N + 1) - approxPoly x N = cycloChain R S N * d := by
    obtain ⟨d, hd⟩ := dvd_approxPoly_sub_of_le N.le_succ x
    refine ⟨d, ?_, hd⟩
    have hm := cycloIndex.monic (cycloChainIndex R' S N)
    rw [coe_cycloChainIndex] at hm
    have h := congrArg (Polynomial.map φ) hd
    rw [Polynomial.map_sub, ha, ha, sub_zero, Polynomial.map_mul, map_cycloChain] at h
    exact hm.mul_right_eq_zero_iff.1 h.symm
  choose d hd0 hd using hd
  have hmem (N : ℕ) : d N ∈ Ideal.span (Set.range fun i ↦ C (g i)) := by
    rw [Set.range_comp' C g, ← Ideal.map_span, hg, ← Polynomial.ker_mapRingHom, RingHom.mem_ker]
    exact hd0 N
  choose b hb using fun N ↦ Ideal.mem_span_range_iff_exists_fun.1 (hmem N)
  -- So `x = ∑ i, g i * y i`, where `y i` sums the coefficients `b N i` of `g i` in the `d N`.
  have hy (i : Fin k) : ∃ y : CycloCompletion R S, ∀ N, proj (cycloChainIndex R S N) y =
      AdjoinRoot.mk _ (∑ M ∈ Finset.range N, cycloChain R S M * b M i) :=
    exists_proj_cycloChainIndex_eq_mk fun N ↦
      ⟨b N i, by rw [Finset.sum_range_succ, add_sub_cancel_left]⟩
  choose y hy using hy
  have hx' : x = ∑ i, algebraMap R _ (g i) * y i := by
    refine ext_of_cycloChain fun N ↦ ?_
    have key : approxPoly x N =
        ∑ i, C (g i) * ∑ M ∈ Finset.range N, cycloChain R S M * b M i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← sub_zero (approxPoly x N), ← approxPoly_zero x,
        ← Finset.sum_range_sub]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [hd M, ← hb M, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← mk_approxPoly x N, key, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, hy, ← fromPoly_C, proj_fromPoly]
  rw [hx']
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (hg ▸ Ideal.subset_span ⟨i, rfl⟩))

/-- *Reduction of coefficients.* For a surjective {lean}`φ : R →+* R'` with finitely generated
kernel, coefficient change identifies the quotient of {lean}`CycloCompletion R S` by the ideal
generated by the kernel of {lean}`φ` with {lean}`CycloCompletion R' S`. -/
noncomputable def quotientEquivOfSurjective {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) :
    CycloCompletion R S ⧸ (RingHom.ker φ).map (algebraMap R (CycloCompletion R S)) ≃+*
      CycloCompletion R' S :=
  (Ideal.quotEquivOfEq (ker_map hker S).symm).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective hφ S))

/-- The identification of
{lean}`CycloCompletion R S ⧸ (RingHom.ker φ).map (algebraMap R (CycloCompletion R S))` with
{lean}`CycloCompletion R' S` is induced by coefficient change. -/
@[simp]
theorem quotientEquivOfSurjective_mk {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) (x : CycloCompletion R S) :
    quotientEquivOfSurjective hφ hker S (Ideal.Quotient.mk _ x) = map φ S x := by
  simp [quotientEquivOfSurjective]

/-- The inverse identification sends the coefficient change of {lean}`x` to the class of {lean}`x`.
-/
@[simp]
theorem quotientEquivOfSurjective_symm_map {φ : R →+* R'} (hφ : Function.Surjective φ)
    (hker : (RingHom.ker φ).FG) (S : Set ℕ) (x : CycloCompletion R S) :
    (quotientEquivOfSurjective hφ hker S).symm (map φ S x) = Ideal.Quotient.mk _ x := by
  rw [RingEquiv.symm_apply_eq, quotientEquivOfSurjective_mk]

end Kernel

end CycloCompletion

end TauCeti
