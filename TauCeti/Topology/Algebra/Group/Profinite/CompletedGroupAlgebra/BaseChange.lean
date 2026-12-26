/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients for the completed group algebra

An additive homomorphism $`f` (from $`R` to $`S`) applies coefficientwise at every open-normal
quotient level $`R[\Gamma / U] \to S[\Gamma / U]`, and compatibility along the quotient maps
$`\Gamma / U \to \Gamma / V` assembles these level maps into an additive homomorphism
{forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom)}`completedGroupAlgebra.mapAddMonoidHom`
$`\Gamma\ f : R[[\Gamma]] \to_{+} S[[\Gamma]]`. For a ring homomorphism $`f` (from $`R` to $`S`)
this upgrades to a ring homomorphism
{forward (full := TauCeti.completedGroupAlgebra.mapRingHom)}`completedGroupAlgebra.mapRingHom`
$`\Gamma\ f : R[[\Gamma]] \to_{+*} S[[\Gamma]]` sending each group element
$`of R \Gamma \gamma` to $`of S \Gamma \gamma`. When $`S` is an $`R`-algebra, scalar multiplication
on the left combines with
{forward (full := TauCeti.completedGroupAlgebra.mapRingHom)}`mapRingHom` along {name}`algebraMap`
into an $`S`-algebra homomorphism
{forward (full := TauCeti.completedGroupAlgebra.baseChange)}`completedGroupAlgebra.baseChange`
$`R\ S\ \Gamma : S \otimes_R R[[\Gamma]] \to S[[\Gamma]]`.

In general an inverse limit does not commute with tensor products. When $`S` is finite and free as
an $`R`-module, however, choosing a finite $`R`-basis $`(b_i)` of $`S` splits every coefficient in
$`S[\Gamma / U]` into finitely many $`R`-coordinates. Each coordinate linear form
{name}`Module.Basis.coord` $`i` of $`b` (an $`R`-linear map $`S \to R`) acts levelwise on
$`S[[\Gamma]]` through
{forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom)}`mapAddMonoidHom`, and reassembling
along $`(b_i)` furnishes the two-sided inverse to
{forward (full := TauCeti.completedGroupAlgebra.baseChange)}`baseChange` $`R\ S\ \Gamma`. Thus
{forward (full := TauCeti.completedGroupAlgebra.baseChangeEquiv)}`completedGroupAlgebra.baseChangeEquiv`
$`R\ S\ \Gamma : S \otimes_R R[[\Gamma]] \simeq S[[\Gamma]]` is an isomorphism of
$`S`-algebras: $`R` and $`S` carry no topology, while $`\Gamma` requires no topological-group or
compactness/finite-quotient hypotheses beyond {name}`Group` and {name}`TopologicalSpace`
instances on $`\Gamma`.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.mapAddMonoidHom`: the additive homomorphism
  $`R[[\Gamma]] \to S[[\Gamma]]` applying $`f` to every level coefficient.
* {forward}`TauCeti.completedGroupAlgebra.mapRingHom`: the ring homomorphism from $`R[[\Gamma]]` to
  $`S[[\Gamma]]` induced coefficientwise by $`f` (from $`R` to $`S`).
* {forward}`TauCeti.completedGroupAlgebra.baseChange`: the canonical $`S`-algebra homomorphism
  from $`S \otimes_R R[[\Gamma]]` to $`S[[\Gamma]]`.
* {forward}`TauCeti.completedGroupAlgebra.baseChangeEquiv`: the $`S`-algebra isomorphism
  from $`S \otimes_R R[[\Gamma]]` onto $`S[[\Gamma]]` when $`S` is finite and free over $`R`.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.proj_mapAddMonoidHom`,
  {forward}`TauCeti.completedGroupAlgebra.mapAddMonoidHom_of`,
  {forward}`TauCeti.completedGroupAlgebra.mapAddMonoidHom_smul_of`,
  {forward}`TauCeti.completedGroupAlgebra.mapAddMonoidHom_smul_one`: levelwise, group-element, and
  linear-form formulas for
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom)}`mapAddMonoidHom`, together with
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_one)}`mapAddMonoidHom_one`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_algebraMap)}`mapAddMonoidHom_algebraMap`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_zero)}`mapAddMonoidHom_zero`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_add)}`mapAddMonoidHom_add`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_neg)}`mapAddMonoidHom_neg`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_id)}`mapAddMonoidHom_id`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_comp)}`mapAddMonoidHom_comp`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_toAddMonoidHom)}`mapAddMonoidHom_toAddMonoidHom`,
  {forward (full := TauCeti.completedGroupAlgebra.mapAddMonoidHom_injective)}`mapAddMonoidHom_injective`,
  and
  {forward (full := TauCeti.completedGroupAlgebra.continuous_mapAddMonoidHom)}`continuous_mapAddMonoidHom`.
* {forward}`TauCeti.completedGroupAlgebra.proj_mapRingHom`,
  {forward}`TauCeti.completedGroupAlgebra.coeff_proj_mapRingHom`,
  {forward}`TauCeti.completedGroupAlgebra.mapRingHom_of`: levelwise and group-element formulas for
  {forward (full := TauCeti.completedGroupAlgebra.mapRingHom)}`mapRingHom`, together with
  {forward (full := TauCeti.completedGroupAlgebra.mapRingHom_id)}`mapRingHom_id`,
  {forward (full := TauCeti.completedGroupAlgebra.mapRingHom_comp)}`mapRingHom_comp`,
  {forward (full := TauCeti.completedGroupAlgebra.mapRingHom_injective)}`mapRingHom_injective`, and
  {forward (full := TauCeti.completedGroupAlgebra.continuous_mapRingHom)}`continuous_mapRingHom`.
* {forward}`TauCeti.completedGroupAlgebra.mapRingHom_surjective`: over a compact Hausdorff
  coefficient ring, change of coefficients along a surjection with closed kernel is surjective.
* {forward}`TauCeti.completedGroupAlgebra.baseChange_bijective`:
  {forward (full := TauCeti.completedGroupAlgebra.baseChange)}`baseChange` is bijective
  whenever $`S` is finite and free over $`R`.
* {forward}`TauCeti.completedGroupAlgebra.baseChangeEquiv_symm_baseChange`,
  {forward}`TauCeti.completedGroupAlgebra.baseChange_baseChangeEquiv_symm`,
  {forward}`TauCeti.completedGroupAlgebra.baseChangeEquiv_symm_mapRingHom`,
  {forward}`TauCeti.completedGroupAlgebra.baseChangeEquiv_symm_of`,
  {forward}`TauCeti.completedGroupAlgebra.baseChangeEquiv_symm_apply`: inverse cancellation,
  pure-tensor and generator normal forms, and basis decomposition of the inverse of
  {forward (full := TauCeti.completedGroupAlgebra.baseChangeEquiv)}`baseChangeEquiv`.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 5.3.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, Section 3.3,
  Proposition 3.16.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti

namespace completedGroupAlgebra

universe u v w z

section MapCoefficients

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S] {T : Type z} [CommRing T]
  (Γ : Type v) [Group Γ] [TopologicalSpace Γ]

/-- Applying an additive homomorphism {lean}`f : R →+ S` to every coefficient at every open-normal
quotient level defines an additive homomorphism
{lean}`completedGroupAlgebra R Γ →+ completedGroupAlgebra S Γ`. For coordinate forms of a finite
basis, this extracts the scalar coordinates of an element of $`S[[\Gamma]]`. -/
def mapAddMonoidHom (f : R →+ S) : completedGroupAlgebra R Γ →+ completedGroupAlgebra S Γ where
  toFun x := mk S Γ
    (fun U ↦ MonoidAlgebra.map f (proj R Γ U x))
    fun U V hUV ↦ by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_mapDomain, MonoidAlgebra.coeff_map, MonoidAlgebra.coeff_map,
        ← mapDomain_mapOfLE_proj hUV x, MonoidAlgebra.coeff_mapDomain]
      exact Finsupp.mapDomain_mapRange (QuotientGroup.mapOfLE hUV) (proj R Γ U x).coeff f
        (map_zero f) (map_add f)
  map_zero' := ext fun U ↦ by simp [proj_mk]
  map_add' x y := ext fun U ↦ by simp [proj_mk, MonoidAlgebra.map_add]

variable {Γ}

/-- At level {lean}`U`, {lean}`mapAddMonoidHom Γ f` applies {lean}`MonoidAlgebra.map f` to the
projection at {lean}`U`. -/
@[simp]
theorem proj_mapAddMonoidHom (f : R →+ S) (U : OpenNormalSubgroup Γ)
    (x : completedGroupAlgebra R Γ) :
    proj S Γ U (mapAddMonoidHom Γ f x) = MonoidAlgebra.map f (proj R Γ U x) := by
  rw [mapAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, proj_mk]

/-- Each coefficient of {lean}`mapAddMonoidHom Γ f x` at level {lean}`U` is {lean}`f` applied to the
corresponding coefficient of {lean}`x`. -/
theorem coeff_proj_mapAddMonoidHom (f : R →+ S) (U : OpenNormalSubgroup Γ)
    (x : completedGroupAlgebra R Γ) (a : Γ ⧸ U.toSubgroup) :
    (proj S Γ U (mapAddMonoidHom Γ f x)).coeff a = f ((proj R Γ U x).coeff a) := by
  simp [proj_mapAddMonoidHom]

/-- Additive coefficient change sends the group element {lean}`of R Γ γ` to {lean}`f 1 • of S Γ γ`.
-/
@[simp]
theorem mapAddMonoidHom_of (f : R →+ S) (γ : Γ) :
    mapAddMonoidHom Γ f (of R Γ γ) = f 1 • of S Γ γ :=
  ext fun U ↦ by simp [proj_of, MonoidAlgebra.smul_single]

/-- Additive coefficient change sends $`1 : R[[\Gamma]]` to $`f 1 \cdot 1`. -/
@[simp]
theorem mapAddMonoidHom_one (f : R →+ S) :
    mapAddMonoidHom Γ f 1 = f 1 • 1 :=
  ext fun U ↦ by simp [MonoidAlgebra.one_def, MonoidAlgebra.smul_single]

/-- Additive coefficient change sends {lean}`algebraMap R (completedGroupAlgebra R Γ) r` to
$`f r \cdot 1`. -/
@[simp]
theorem mapAddMonoidHom_algebraMap (f : R →+ S) (r : R) :
    mapAddMonoidHom Γ f (algebraMap R (completedGroupAlgebra R Γ) r) = f r • 1 :=
  ext fun U ↦ by
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single]

variable (Γ) in
/-- Additive coefficient change along the zero homomorphism is the zero homomorphism. -/
@[simp]
theorem mapAddMonoidHom_zero :
    mapAddMonoidHom Γ (0 : R →+ S) = 0 :=
  AddMonoidHom.ext fun x ↦ ext fun U ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun a ↦ by
    simp

/-- Additive coefficient change distributes over addition of additive homomorphisms. -/
@[simp]
theorem mapAddMonoidHom_add (f g : R →+ S) :
    mapAddMonoidHom Γ (f + g) = mapAddMonoidHom Γ f + mapAddMonoidHom Γ g :=
  AddMonoidHom.ext fun x ↦ ext fun U ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun a ↦ by
    simp

/-- Additive coefficient change commutes with negation of additive homomorphisms. -/
@[simp]
theorem mapAddMonoidHom_neg (f : R →+ S) :
    mapAddMonoidHom Γ (-f) = -mapAddMonoidHom Γ f :=
  AddMonoidHom.ext fun x ↦ ext fun U ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun a ↦ by
    simp

variable (Γ) in
/-- Additive coefficient change along the identity homomorphism is the identity. -/
@[simp]
theorem mapAddMonoidHom_id :
    mapAddMonoidHom Γ (AddMonoidHom.id R) = AddMonoidHom.id (completedGroupAlgebra R Γ) :=
  AddMonoidHom.ext fun x ↦ ext fun U ↦ by simp

/-- Additive coefficient change is functorial under composition of additive homomorphisms. -/
@[simp]
theorem mapAddMonoidHom_comp (g : S →+ T) (f : R →+ S) :
    mapAddMonoidHom Γ (g.comp f) = (mapAddMonoidHom Γ g).comp (mapAddMonoidHom Γ f) :=
  AddMonoidHom.ext fun x ↦ ext fun U ↦ by simp

/-- Additive coefficient change along an injective additive homomorphism is injective. -/
theorem mapAddMonoidHom_injective {f : R →+ S} (hf : Function.Injective f) :
    Function.Injective (mapAddMonoidHom Γ f) := fun x y h ↦
  ext fun U ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun a ↦ hf <| by
    simpa only [coeff_proj_mapAddMonoidHom] using
      congrArg (fun z ↦ (proj S Γ U z).coeff a) h

/-- When {lean}`f : R →+ S` is continuous, {lean}`mapAddMonoidHom Γ f` is continuous for the
inverse-limit topologies. -/
theorem continuous_mapAddMonoidHom [TopologicalSpace R] [TopologicalSpace S] {f : R →+ S}
    (hf : Continuous f) : Continuous (mapAddMonoidHom Γ f) :=
  continuous_iff.mpr fun U a ↦ by
    simp only [coeff_proj_mapAddMonoidHom]
    exact hf.comp (continuous_coeff_proj R Γ U a)

variable (Γ) in
/-- *Change of coefficients of the completed group algebra.* A ring homomorphism {lean}`f : R →+* S`
induces a ring homomorphism from $`R[[\Gamma]]` to $`S[[\Gamma]]` by applying {lean}`f` to every
coefficient at every open-normal quotient level ({forward}`proj_mapRingHom`,
{forward}`coeff_proj_mapRingHom`). -/
def mapRingHom (f : R →+* S) : completedGroupAlgebra R Γ →+* completedGroupAlgebra S Γ where
  toFun := mapAddMonoidHom Γ f.toAddMonoidHom
  map_one' := ext fun U ↦ by simp
  map_mul' x y := ext fun U ↦ by simp
  map_zero' := (mapAddMonoidHom Γ f.toAddMonoidHom).map_zero
  map_add' := (mapAddMonoidHom Γ f.toAddMonoidHom).map_add

/-- Applying {name}`mapAddMonoidHom` to a ring homomorphism {lean}`f : R →+* S` coerced to
{lean}`R →+ S` agrees with {lean}`mapRingHom Γ f` coerced to
{lean}`completedGroupAlgebra R Γ →+ completedGroupAlgebra S Γ`. -/
@[simp]
theorem mapAddMonoidHom_toAddMonoidHom (f : R →+* S) :
    mapAddMonoidHom Γ (f : R →+ S) =
      (mapRingHom Γ f : completedGroupAlgebra R Γ →+ completedGroupAlgebra S Γ) :=
  (rfl)

/-- At level {lean}`U`, {lean}`mapRingHom Γ f` applies {name}`MonoidAlgebra.mapRingHom` to the
projection at {lean}`U`. -/
@[simp]
theorem proj_mapRingHom (f : R →+* S) (U : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ) :
    proj S Γ U (mapRingHom Γ f x) =
      MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) f (proj R Γ U x) := by
  rw [← AddMonoidHom.coe_ofClass (mapRingHom Γ f), ← mapAddMonoidHom_toAddMonoidHom,
    proj_mapAddMonoidHom, ← MonoidAlgebra.coe_mapRingHom]

/-- Each coefficient of {lean}`mapRingHom Γ f x` at level {lean}`U` is {lean}`f` applied to the
corresponding coefficient of {lean}`x`. -/
theorem coeff_proj_mapRingHom (f : R →+* S) (U : OpenNormalSubgroup Γ)
    (x : completedGroupAlgebra R Γ) (a : Γ ⧸ U.toSubgroup) :
    (proj S Γ U (mapRingHom Γ f x)).coeff a = f ((proj R Γ U x).coeff a) := by
  simp [proj_mapRingHom]

/-- Coefficient change sends the group element {lean}`γ` in $`R[[\Gamma]]` to {lean}`γ` in
$`S[[\Gamma]]`. -/
@[simp]
theorem mapRingHom_of (f : R →+* S) (γ : Γ) :
    mapRingHom Γ f (of R Γ γ) = of S Γ γ :=
  ext fun U ↦ by simp [proj_of]

/-- Coefficient change intertwines the scalar embeddings $`R \to R[[\Gamma]]` and
$`S \to S[[\Gamma]]`. -/
@[simp]
theorem mapRingHom_algebraMap (f : R →+* S) (r : R) :
    mapRingHom Γ f (algebraMap R (completedGroupAlgebra R Γ) r) =
      algebraMap S (completedGroupAlgebra S Γ) (f r) :=
  ext fun U ↦ by
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single]

variable (Γ) in
/-- Coefficient change along the identity ring homomorphism is the identity. -/
@[simp]
theorem mapRingHom_id :
    mapRingHom Γ (RingHom.id R) = RingHom.id (completedGroupAlgebra R Γ) :=
  RingHom.ext fun x ↦ ext fun U ↦ by simp

/-- Coefficient change is functorial under composition of ring homomorphisms. -/
@[simp]
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) :
    mapRingHom Γ (g.comp f) = (mapRingHom Γ g).comp (mapRingHom Γ f) :=
  RingHom.ext fun x ↦ ext fun U ↦ by simp

/-- Coefficient change along an injective ring homomorphism is injective. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (mapRingHom Γ f) := by
  simpa only [mapAddMonoidHom_toAddMonoidHom, AddMonoidHom.coe_ofClass] using
    mapAddMonoidHom_injective (Γ := Γ) (f := (f : R →+ S))
      (by simpa only [AddMonoidHom.coe_ofClass] using hf)

/-- Coefficient change along a continuous ring homomorphism is continuous for the inverse-limit
topologies. -/
theorem continuous_mapRingHom [TopologicalSpace R] [TopologicalSpace S] {f : R →+* S}
    (hf : Continuous f) : Continuous (mapRingHom Γ f) := by
  simpa only [mapAddMonoidHom_toAddMonoidHom, AddMonoidHom.coe_ofClass] using
    continuous_mapAddMonoidHom (Γ := Γ) (f := (f : R →+ S))
      (by simpa only [AddMonoidHom.coe_ofClass] using hf)

/-- *Change of coefficients along a surjection is surjective.* Over a compact Hausdorff coefficient
ring {lean}`R`, and when the open normal quotients of {lean}`Γ` are finite, a surjective ring
homomorphism {lean}`f : R →+* S` with closed kernel, such as the residue map
$`\mathbb{Z}_p \to \mathbb{F}_p`, induces a surjection $`R[[\Gamma]] \to S[[\Gamma]]`. -/
theorem mapRingHom_surjective [TopologicalSpace R] [IsTopologicalAddGroup R] [CompactSpace R]
    [T2Space R] [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)] {f : R →+* S}
    (hf : Function.Surjective f) (hker : IsClosed (RingHom.ker f : Set R)) :
    Function.Surjective (mapRingHom Γ f) := by
  refine surjective_of_isClosed_of_exists_proj_eq (fun y V ↦ ?_) (fun y V ↦ ?_)
  · -- At each coefficient the condition is membership in a translate of the closed ideal `ker f`.
    have : {x | proj S Γ V (mapRingHom Γ f x) = proj S Γ V y} = ⋂ g,
        (fun x ↦ (proj R Γ V x).coeff g) ⁻¹'
          {r | r - (hf ((proj S Γ V y).coeff g)).choose ∈ RingHom.ker f} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, RingHom.mem_ker, map_sub,
        (hf _).choose_spec, sub_eq_zero, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff,
        coeff_proj_mapRingHom]
    rw [this]
    exact isClosed_iInter fun g ↦ (hker.preimage (continuous_sub_right _)).preimage
      (continuous_coeff_proj R Γ V g)
  · obtain ⟨x, hx⟩ := mapRingHom_comp_proj_surjective hf V (proj S Γ V y)
    exact ⟨x, by simpa using hx⟩

end MapCoefficients

section BaseChange

variable (R : Type u) [CommRing R] (S : Type w) [CommRing S] [Algebra R S]
  (Γ : Type v) [Group Γ] [TopologicalSpace Γ]

variable {R S Γ} in
/-- Applying an {lean}`R`-linear form {lean}`g : S →ₗ[R] R` coefficientwise to an element extended
from $`R[[\Gamma]]` and scaled by $`s : S` multiplies the original element by {lean}`g s`. -/
@[simp]
theorem mapAddMonoidHom_smul_mapRingHom (g : S →ₗ[R] R) (s : S) (x : completedGroupAlgebra R Γ) :
    mapAddMonoidHom Γ g.toAddMonoidHom (s • mapRingHom Γ (algebraMap R S) x) = g s • x :=
  ext fun U ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun a ↦ by
    simp only [coeff_proj_mapAddMonoidHom, map_smul, MonoidAlgebra.coeff_smul,
      smul_apply, coeff_proj_mapRingHom, LinearMap.toAddMonoidHom_coe, smul_eq_mul]
    rw [mul_comm s, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable {R S Γ} in
/-- Applying an {lean}`R`-linear form {lean}`g : S →ₗ[R] R` coefficientwise to {lean}`s • of S Γ γ`
gives {lean}`g s • of R Γ γ`. -/
@[simp]
theorem mapAddMonoidHom_smul_of (g : S →ₗ[R] R) (s : S) (γ : Γ) :
    mapAddMonoidHom Γ g.toAddMonoidHom (s • of S Γ γ) = g s • of R Γ γ := by
  rw [← mapRingHom_of (algebraMap R S) γ, mapAddMonoidHom_smul_mapRingHom]

variable {R S Γ} in
/-- Applying an {lean}`R`-linear form {lean}`g : S →ₗ[R] R` coefficientwise to
$`s \cdot (1 : S[[\Gamma]])` gives $`g s \cdot 1`. -/
@[simp]
theorem mapAddMonoidHom_smul_one (g : S →ₗ[R] R) (s : S) :
    mapAddMonoidHom Γ g.toAddMonoidHom (s • 1) = g s • 1 := by
  rw [← map_one (mapRingHom Γ (algebraMap R S)), mapAddMonoidHom_smul_mapRingHom]

/-- *Scalar extension to the completed group algebra.* The canonical {lean}`S`-algebra homomorphism
from $`S \otimes_R R[[\Gamma]]` to $`S[[\Gamma]]` sending $`s \otimes x` to
$`s \cdot \operatorname{mapRingHom}(\Gamma, \operatorname{algebraMap}(R, S))(x)`. -/
def baseChange : S ⊗[R] completedGroupAlgebra R Γ →ₐ[S] completedGroupAlgebra S Γ :=
  letI : Algebra R (completedGroupAlgebra S Γ) :=
    Algebra.compHom (completedGroupAlgebra S Γ) (algebraMap R S)
  haveI : IsScalarTower R S (completedGroupAlgebra S Γ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  AlgHom.liftEquiv R S (completedGroupAlgebra R Γ) (completedGroupAlgebra S Γ)
    { mapRingHom Γ (algebraMap R S) with
      commutes' := mapRingHom_algebraMap (algebraMap R S) }

variable {R S Γ}

/-- {lean}`baseChange R S Γ` sends a pure tensor $`s \otimes x` to
{lean}`s • mapRingHom Γ (algebraMap R S) x`. -/
@[simp]
theorem baseChange_tmul (s : S) (x : completedGroupAlgebra R Γ) :
    baseChange R S Γ (s ⊗ₜ[R] x) = s • mapRingHom Γ (algebraMap R S) x :=
  (rfl)

section FiniteFree

variable (R S Γ)

/-- Coordinate decomposition map
{lean}`completedGroupAlgebra S Γ →+ S ⊗[R] completedGroupAlgebra R Γ` associated to a finite
{lean}`R`-basis of {lean}`S`, used to invert {lean}`baseChange R S Γ`. -/
private def baseChangeInvAux {ι : Type*} [Fintype ι] (b : Module.Basis ι R S) :
    completedGroupAlgebra S Γ →+ S ⊗[R] completedGroupAlgebra R Γ where
  toFun y := ∑ i : ι, b i ⊗ₜ[R] mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y
  map_zero' := by simp
  map_add' y z := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]

private theorem baseChangeInvAux_comp_baseChange {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R S) (z : S ⊗[R] completedGroupAlgebra R Γ) :
    baseChangeInvAux R S Γ b (baseChange R S Γ z) = z := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro s x
    simp only [baseChange_tmul, baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      mapAddMonoidHom_smul_mapRingHom]
    simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.coord_apply,
      b.sum_repr]
  · intro z₁ z₂ hz₁ hz₂
    rw [map_add, map_add, hz₁, hz₂]

private theorem baseChange_comp_baseChangeInvAux {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R S) (y : completedGroupAlgebra S Γ) :
    baseChange R S Γ (baseChangeInvAux R S Γ b y) = y := by
  simp only [baseChangeInvAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, baseChange_tmul]
  apply ext
  intro U
  apply MonoidAlgebra.coeff_injective
  ext a
  simp only [map_sum, map_smul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
    sum_apply, smul_apply, coeff_proj_mapRingHom,
    coeff_proj_mapAddMonoidHom, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
    smul_eq_mul, mul_comm (b _), ← Algebra.smul_def]
  exact b.sum_repr ((proj S Γ U y).coeff a)

variable [Module.Free R S] [Module.Finite R S]

/-- *Finite free base change of the completed group algebra.* When {lean}`S` is finite and free over
{lean}`R`,
{lean}`(baseChange R S Γ : S ⊗[R] completedGroupAlgebra R Γ →ₐ[S] completedGroupAlgebra S Γ)` is
bijective. -/
theorem baseChange_bijective : Function.Bijective (baseChange R S Γ) :=
  let b := Module.Free.chooseBasis R S
  ⟨Function.LeftInverse.injective (baseChangeInvAux_comp_baseChange R S Γ b),
    Function.RightInverse.surjective (baseChange_comp_baseChangeInvAux R S Γ b)⟩

/-- *Finite free base-change equivalence for the completed group algebra.* When {lean}`S` is finite
and free as an {lean}`R`-module, $`S \otimes_{R} R[[\Gamma]]` is canonically isomorphic as an
{lean}`S`-algebra to $`S[[\Gamma]]`. -/
def baseChangeEquiv : S ⊗[R] completedGroupAlgebra R Γ ≃ₐ[S] completedGroupAlgebra S Γ :=
  AlgEquiv.ofBijective (baseChange R S Γ) (baseChange_bijective R S Γ)

variable {R S Γ}

/-- The forward map of {lean}`baseChangeEquiv R S Γ` is {lean}`baseChange R S Γ`. -/
@[simp]
theorem coe_baseChangeEquiv : ⇑(baseChangeEquiv R S Γ) = baseChange R S Γ :=
  (rfl)

/-- Forgetting invertibility of {lean}`baseChangeEquiv R S Γ` gives {lean}`baseChange R S Γ`. -/
@[simp]
theorem toAlgHom_baseChangeEquiv : (baseChangeEquiv R S Γ).toAlgHom = baseChange R S Γ :=
  (rfl)

/-- {lean}`baseChangeEquiv R S Γ` sends $`s \otimes x` to
{lean}`s • mapRingHom Γ (algebraMap R S) x`. -/
@[simp]
theorem baseChangeEquiv_tmul (s : S) (x : completedGroupAlgebra R Γ) :
    baseChangeEquiv R S Γ (s ⊗ₜ[R] x) = s • mapRingHom Γ (algebraMap R S) x :=
  (rfl)

/-- {lean}`(baseChangeEquiv R S Γ).symm` is a left inverse to {lean}`baseChange R S Γ`. -/
@[simp]
theorem baseChangeEquiv_symm_baseChange (z : S ⊗[R] completedGroupAlgebra R Γ) :
    (baseChangeEquiv R S Γ).symm (baseChange R S Γ z) = z :=
  (baseChangeEquiv R S Γ).symm_apply_apply z

/-- {lean}`baseChange R S Γ` is a right inverse to {lean}`(baseChangeEquiv R S Γ).symm`. -/
@[simp]
theorem baseChange_baseChangeEquiv_symm (y : completedGroupAlgebra S Γ) :
    baseChange R S Γ ((baseChangeEquiv R S Γ).symm y) = y :=
  (baseChangeEquiv R S Γ).apply_symm_apply y

/-- {lean}`(baseChangeEquiv R S Γ).symm` sends an element extended along {lean}`algebraMap R S` to
{lean}`(1 : S) ⊗ₜ[R] x`. -/
@[simp]
theorem baseChangeEquiv_symm_mapRingHom (x : completedGroupAlgebra R Γ) :
    (baseChangeEquiv R S Γ).symm (mapRingHom Γ (algebraMap R S) x) = 1 ⊗ₜ[R] x := by
  apply (baseChangeEquiv R S Γ).injective
  simp

/-- {lean}`(baseChangeEquiv R S Γ).symm` sends the group element {lean}`of S Γ γ` to
{lean}`(1 : S) ⊗ₜ[R] of R Γ γ`. -/
@[simp]
theorem baseChangeEquiv_symm_of (γ : Γ) :
    (baseChangeEquiv R S Γ).symm (of S Γ γ) = 1 ⊗ₜ[R] of R Γ γ := by
  rw [← mapRingHom_of (algebraMap R S) γ, baseChangeEquiv_symm_mapRingHom]

/-- In any finite {lean}`R`-basis {lean}`b` of {lean}`S`, {lean}`(baseChangeEquiv R S Γ).symm y`
decomposes as {lean}`∑ i, b i ⊗ₜ[R] mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y`. -/
theorem baseChangeEquiv_symm_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R S)
    (y : completedGroupAlgebra S Γ) :
    (baseChangeEquiv R S Γ).symm y =
      ∑ i : ι, b i ⊗ₜ[R] mapAddMonoidHom Γ (b.coord i).toAddMonoidHom y := by
  apply (baseChangeEquiv R S Γ).injective
  rw [AlgEquiv.apply_symm_apply, coe_baseChangeEquiv]
  exact (baseChange_comp_baseChangeInvAux R S Γ b y).symm

end FiniteFree

/-! Over $`S = R`, scalar extension recovers the left identity of the tensor product. -/

example (R : Type u) [CommRing R] (Γ : Type v) [Group Γ] [TopologicalSpace Γ] :
    baseChangeEquiv R R Γ = Algebra.TensorProduct.lid R (completedGroupAlgebra R Γ) :=
  AlgEquiv.ext fun z ↦
    TensorProduct.inductionOn z (fun r x ↦ by simp) fun z₁ z₂ hz₁ hz₂ ↦ by
      rw [map_add, map_add, hz₁, hz₂]

end BaseChange

end completedGroupAlgebra

end TauCeti
