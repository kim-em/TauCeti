/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# General facts about induced representations

Mathlib's {name}`Rep.ind` φ induces a representation along an arbitrary homomorphism of groups
$`\varphi` from $`G` to $`H`, and {name}`Rep.indMap` φ induces an intertwiner along it. This file
collects the general properties of that construction that Mathlib does not record and that the rest
of the TauCeti/RepresentationTheory/Induction/ directory needs, independently of any finiteness
assumption on the groups or on the representations.

## Main definitions

* {forward}`Representation.IndV.lift`: universe-polymorphic Frobenius reciprocity descent of a
  $`G`-equivariant $`k`-linear map $`A \to B` to an $`H`-equivariant linear map from
  $`\operatorname{IndV}(\varphi, \rho)` to $`B`.
* {forward}`Representation.IndV.retract`: along an injective homomorphism $`\varphi`, the
  $`k`-linear left inverse $`[\![ \varphi(x) \otimes a ]\!] \mapsto \rho(x^{-1})(a)` of the
  generator map $`a \mapsto [\![ 1 \otimes a ]\!]`, vanishing off the range of $`\varphi`.
* {forward}`Representation.IntertwiningMap.ind`: induction of an intertwining map along $`\varphi`,
  the unbundled form of {name}`Rep.indMap`.
* {forward}`Representation.Equiv.ind`: induction of an equivalence of representations along
  $`\varphi`.
* {forward}`Representation.IndV.ofCosetFinsupp`: the coset model of an induced representation, the
  linear map from the finitely supported functions on the right cosets of the range of $`\varphi`
  placing a copy of the representation at each coset.
* {forward}`Representation.indProdEquiv`: induction along $`\varphi` commutes with binary products,
  $`\operatorname{Ind} (\rho \times \sigma) \cong \operatorname{Ind} \rho \times \operatorname{Ind} \sigma`.
* {forward}`Representation.indCompMulEquiv`: inducing along $`\varphi \circ e` for an isomorphism
  $`e` is inducing $`\rho \circ e^{-1}` along $`\varphi`; in particular induction along an injective
  homomorphism is induction from its range.

## Main statements

* {forward}`Rep.indMap_hom_mk`: an induced intertwiner acts on the coefficient of each generator,
  and {forward}`Rep.indMap_hom`: its underlying intertwining map is
  {forward}`Representation.IntertwiningMap.ind`.
* {forward}`Rep.indMap_add`: inducing an intertwiner along $`\varphi` is additive, and
  {forward}`Rep.indFunctor_additive`: the same fact as a {name}`CategoryTheory.Functor.Additive`
  instance for {name}`Rep.indFunctor`.
* {forward}`Rep.indMap_smul` and {forward}`Rep.indFunctor_linear`: induction is linear over the
  coefficient ring.
* {forward}`Representation.IndV.retract_mk`: {forward}`Representation.IndV.retract` sends
  $`[\![ \varphi(x) \otimes a ]\!]` to $`\rho x^{-1} a`, and
  {forward}`Representation.IndV.retract_mk_of_notMem_range`: it sends $`[\![ h \otimes a ]\!]` to
  $`0` for $`h` outside the range of $`\varphi`.
* {forward}`Representation.IndV.mk_one_injective`: the generator map
  $`a \mapsto [\![ 1 \otimes a ]\!]` is injective along an injective homomorphism.
* {forward}`Representation.ker_ind_le_range`: along an injective homomorphism $`\varphi`, an element
  acting trivially on the representation induced from a nonzero representation lies in the range of
  $`\varphi`.
* {forward}`Representation.ind_apply_map_mk_one`: on $`[\![ 1 \otimes a ]\!]`, the induced action of
  $`\varphi g` coincides with the original action of $`g`.
* {forward}`Representation.map_ker_le_stabilizer_linHom_indV_mk_one`: the image under $`\varphi` of
  the kernel of $`\rho` fixes the generator map $`a \mapsto [\![ 1 \otimes a ]\!]`, as a vector of
  the representation of $`H` on linear maps into $`\operatorname{IndV}(\varphi, \rho)`.
* {forward}`Representation.IndV.hom_ext_of_comp_mk_one`: two $`H`-equivariant maps out of
  $`\operatorname{IndV}(\varphi, \rho)` that agree on the generators $`[\![ 1 \otimes a ]\!]` are
  equal.
* {forward}`Representation.IndV.lift_mk` and {forward}`Representation.IndV.lift_comp_ind`:
  evaluation on generators and $`H`-equivariance of {forward}`Representation.IndV.lift`.
* {forward}`Representation.ind_asAlgebraHom_single_mk`: the monomial action on a generator of the
  induced representation, through its {name}`Representation.asAlgebraHom`.
* {forward}`Representation.IndV.mk_one_apply_eq_mk_inv`: forming the generator at $`1` after
  applying the original representation agrees with forming it at the inverse index.
* {forward}`Representation.IndV.mk_map_mul`: the generator at $`\varphi(g) \cdot h` is the generator
  at $`h` with the coefficient moved by $`g^{-1}`.
* {forward}`Representation.iSup_range_indV_mk_eq_top`: the images of the generator maps
  $`a \mapsto [\![ h \otimes a ]\!]` span an induced representation.
* {forward}`Representation.indV_mk_apply_eq_ind`: the generator map at $`h` turns the action of $`g`
  on the coefficient into the induced action of $`h^{-1} \varphi(g) h`, and
  {forward}`Representation.indV_mk_comp_conjNormal` is the resulting $`N`-equivariance for subgroups
  $`N \le H` of $`G` with $`N` normal, twisted by conjugation $`n \mapsto s n s^{-1}`.
* {forward}`Representation.le_ker_ind`: a normal subgroup $`N \le H` acting trivially on $`\rho`
  acts trivially on $`\operatorname{Ind}_H^G \rho`.
* {forward}`Rep.indMap_injective`: induction along an injective homomorphism is injective on
  intertwining spaces, and {forward}`Rep.indFunctor_faithful`: induction from a subgroup is
  faithful.
* {forward}`Representation.IntertwiningMap.ind_id`,
  {forward}`Representation.IntertwiningMap.ind_comp`: induction of intertwining maps is functorial.
* {forward}`Representation.IntertwiningMap.ind_surjective`: induction preserves surjectivity.
* {forward}`Representation.IntertwiningMap.retract_ind`: {forward}`Representation.IndV.retract` is
  natural in the representation.
* {forward}`Representation.IndV.ofCosetFinsupp_surjective`: the coset model maps onto the induced
  representation, and {forward}`Representation.IndV.retract_ind_ofCosetFinsupp`: along an injective
  homomorphism its coordinates are recovered by {forward}`Representation.IndV.retract`.
* {forward}`Representation.IndV.ofCosetFinsupp_injective`: along an injective homomorphism the coset
  model is injective, so the induced representation is the direct sum of its coset components.
* {forward}`Representation.IndV.eq_zero_of_forall_retract_ind_eq_zero`: along an injective
  homomorphism, an element of an induced representation all of whose translates are killed by
  {forward}`Representation.IndV.retract` is zero.
* {forward}`Representation.IntertwiningMap.ind_injective`,
  {forward}`Representation.IntertwiningMap.ind_exact`: induction along an injective homomorphism
  preserves injectivity and exactness of intertwining maps, with no assumption on the index of the
  range.
* {forward}`Rep.mono_indMap`: induction along an injective homomorphism preserves monomorphisms, and
  {forward}`Rep.indFunctor_preservesMonomorphisms`, {forward}`Rep.indFunctor_preservesFiniteLimits`:
  induction from a subgroup is an exact functor.

## Implementation notes

As in {module -checked}`TauCeti.RepresentationTheory.Induction.Projection`, the generator lemmas
{forward}`Representation.ind_apply_map_mk_one`, {forward}`Representation.indV_mk_apply_eq_ind`,
{forward}`Representation.IndV.retract_mk`,
{forward}`Representation.IndV.retract_mk_of_notMem_range`, {forward}`Representation.IndV.lift_mk`,
{forward}`Representation.IntertwiningMap.ind_mk`, {forward}`Representation.Equiv.ind_mk`,
{forward}`Representation.Equiv.ind_symm_mk`, {forward}`Representation.indProdEquiv_mk`,
{forward}`Representation.indProdEquiv_symm_mk`, {forward}`Representation.indCompMulEquiv_mk`,
{forward}`Representation.indCompMulEquiv_symm_mk`, and
{forward}`Representation.IndV.ofCosetFinsupp_single` are stated with the reducible abbreviation
{name}`Representation.IndV.mk`, which {tactic}`simp` unfolds, so they are not {tactic}`simp` lemmas
and are applied by {tactic}`rw`.
-/

public section

open CategoryTheory Representation

universe u v w w' t

namespace Rep

/-- An induced intertwiner applies the original intertwiner to each generator's coefficient. -/
@[simp↓]
theorem indMap_hom_mk {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H)
    {A B : Rep.{w'} k G} (f : A ⟶ B) (h : H) (a : A) :
    (indMap φ f).hom (IndV.mk φ A.ρ h a) = IndV.mk φ B.ρ h (f.hom a) := by
  simp [indMap]

/-- Induction–restriction reciprocity evaluates a morphism on the tensor generator at $`1`. -/
theorem indResHomEquiv_hom_apply {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H)
    (A : Rep.{max t w u} k G) (B : Rep.{max t w u} k H)
    (f : ind φ A ⟶ B) (a : A) :
    (indResHomEquiv.{t, u, v, w} φ A B f).hom a = f.hom (IndV.mk φ A.ρ 1 a) :=
  rfl

/-- *Induction of intertwiners is additive*: for any homomorphism of groups {lean}`φ : G →* H`,
{lean}`Rep.indMap φ (f + g) = Rep.indMap φ f + Rep.indMap φ g`. -/
theorem indMap_add {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    (φ : G →* H) {A B : Rep.{w'} k G} (f g : A ⟶ B) :
    indMap φ (f + g) = indMap φ f + indMap φ g := by
  ext h a
  simp [indMap, add_hom]

/-- *Induction along a homomorphism of groups is an additive functor*, the functorial form of
{name}`Rep.indMap_add`. -/
instance indFunctor_additive {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) :
    ((indFunctor k φ : Rep.{w'} k G ⥤ Rep k H)).Additive where
  map_add {_ _} f g := indMap_add φ f g

/-- Inducing an intertwiner commutes with scalar multiplication. -/
@[simp]
theorem indMap_smul {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) {A B : Rep.{w'} k G} (r : k) (f : A ⟶ B) :
    indMap φ (r • f) = r • indMap φ f := by
  ext h a
  simp [indMap, smul_hom]

/-- Induction along a group homomorphism is linear over the coefficient ring. -/
instance indFunctor_linear {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) :
    Functor.Linear k (indFunctor k φ : Rep.{w'} k G ⥤ Rep k H) where
  map_smul f r := indMap_smul φ r f

end Rep

namespace TauCeti.Rep

-- Evaluate the unit before `simp` reduces the functor objects in its implicit carrier types.
/-- The unit of Mathlib's induction--restriction adjunction is the generator map
$`a \mapsto [\![ 1 \otimes a ]\!]` of the induced representation. -/
@[simp↓]
theorem indResAdjunction_unit_app_hom_apply {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H) (A : Rep.{max u w t} k G)
    (a : A) :
    ((Rep.indResAdjunction.{t} k φ).unit.app A).hom a =
      Representation.IndV.mk φ A.ρ 1 a := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

end TauCeti.Rep

namespace Representation

section Ind

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρ : Representation k G A} {σ : Representation k G B}

/-- The {lean}`k`-linear retraction of the carrier $`(k[H] \otimes A)_G` of an induced
representation along an injective homomorphism {lean}`φ : G →* H` onto {lean}`A`: it sends
$`[\![ \varphi(x) \otimes a ]\!]` to $`\rho x^{-1} a`, and $`[\![ h \otimes a ]\!]` to $`0` for $`h`
outside the range of {lean}`φ`. It is a left inverse of the generator map {lean}`IndV.mk φ ρ 1`. -/
noncomputable def IndV.retract {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) : IndV φ ρ →ₗ[k] A :=
  Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ (Function.extend φ (fun g ↦ ρ g⁻¹) 0)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) fun g ↦ by
    ext h a
    by_cases hh : ∃ x, φ x = h
    · obtain ⟨x, rfl⟩ := hh
      simp [ofMulAction_single, ← map_mul, ← mul_apply_eq_comp, hφ.extend_apply]
    · have hh' : ¬∃ x, φ x = φ g * h := fun ⟨x, hx⟩ ↦ hh ⟨g⁻¹ * x, by simp [hx]⟩
      simp [ofMulAction_single, Function.extend_apply' _ _ _ hh,
        Function.extend_apply' _ _ _ hh']

/-- {name}`Representation.IndV.retract` sends the generator $`[\![ \varphi(x) \otimes a ]\!]` to
{lean}`ρ x⁻¹ a`. -/
theorem IndV.retract_mk {φ : G →* H} (hφ : Function.Injective φ) (ρ : Representation k G A)
    (x : G) (a : A) : IndV.retract hφ ρ (IndV.mk φ ρ (φ x) a) = ρ x⁻¹ a := by
  simp [IndV.retract, hφ.extend_apply]

/-- {name}`Representation.IndV.retract` vanishes on the generator $`[\![ h \otimes a ]\!]` for
{lean}`h` outside the range of {lean}`φ`. -/
theorem IndV.retract_mk_of_notMem_range {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) {h : H} (hh : h ∉ φ.range) (a : A) :
    IndV.retract hφ ρ (IndV.mk φ ρ h a) = 0 := by
  simp [IndV.retract, Function.extend_apply' _ _ _ (by simpa using hh)]

/-- The generator map $`a \mapsto [\![ 1 \otimes a ]\!]` from a representation {lean}`A` of
{lean}`G` into the carrier $`(k[H] \otimes A)_G` of its induced representation along an injective
homomorphism {lean}`φ : G →* H` is injective. -/
theorem IndV.mk_one_injective {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) : Function.Injective (IndV.mk φ ρ 1) :=
  Function.LeftInverse.injective (g := IndV.retract hφ ρ) fun a ↦ by
    simpa using IndV.retract_mk hφ ρ 1 a

/-- *An element acting trivially on an induced representation lies in the inducing subgroup.* Along
an injective homomorphism {lean}`φ : G →* H`, the kernel of the representation induced from a
nonzero representation of {lean}`G` is contained in the range of {lean}`φ`: an element $`h` outside
the range moves the generator $`[\![ 1 \otimes a ]\!]` to $`[\![ h^{-1} \otimes a ]\!]`, on which
{name}`Representation.IndV.retract` vanishes. -/
theorem ker_ind_le_range {φ : G →* H} (hφ : Function.Injective φ) (ρ : Representation k G A)
    [Nontrivial A] : (ind φ ρ).ker ≤ φ.range := by
  intro h hh
  by_contra hr
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h1 : IndV.mk φ ρ h⁻¹ a = IndV.mk φ ρ 1 a := by
    simpa [MonoidHom.mem_ker.mp hh] using (ind_mk φ ρ h 1 a).symm
  have h2 := congrArg (IndV.retract hφ ρ) h1
  rw [IndV.retract_mk_of_notMem_range hφ ρ (fun hr' ↦ hr (by simpa using inv_mem hr'))] at h2
  have h3 : IndV.retract hφ ρ (IndV.mk φ ρ 1 a) = a := by simpa using IndV.retract_mk hφ ρ 1 a
  exact ha (h2.trans h3).symm

/-- On the canonical generator {lean}`IndV.mk φ ρ 1 a`, the induced action of {lean}`φ g` coincides
with the original action of {lean}`g`. -/
theorem ind_apply_map_mk_one (ρ : Representation k G A) (g : G) (a : A) :
    ind φ ρ (φ g) (IndV.mk φ ρ 1 a) = IndV.mk φ ρ 1 (ρ g a) := by
  simp [← Coinvariants.mk_inv_tmul, ofMulAction_single]

/-- The generator map $`a \mapsto [\![ 1 \otimes a ]\!]` is fixed by the image under {lean}`φ` of
the kernel of {lean}`ρ`, for the action of {lean}`H` on linear maps from {lean}`A` into the induced
representation: $`\varphi g` moves $`[\![ 1 \otimes a ]\!]` to $`[\![ 1 \otimes \rho(g)(a) ]\!]`
({name}`Representation.ind_apply_map_mk_one`). -/
theorem map_ker_le_stabilizer_linHom_indV_mk_one (ρ : Representation k G A) :
    ρ.ker.map φ ≤ (linHom (trivial k H A) (ind φ ρ)).stabilizer (IndV.mk φ ρ 1) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_stabilizer]
  ext a
  simpa [MonoidHom.mem_ker.mp hg] using ind_apply_map_mk_one φ ρ g a

/-- The action of a monomial of the group algebra on a generator of the induced
representation, computed through the {name}`asAlgebraHom` of the induced representation: it is
the scalar action on the generator at the translated index. -/
theorem ind_asAlgebraHom_single_mk (ρ : Representation k G A) (g : H) (c : k) (h : H)
    (a : A) :
    (ind φ ρ).asAlgebraHom (MonoidAlgebra.single g c) (IndV.mk φ ρ h a) =
      c • IndV.mk φ ρ (h * g⁻¹) a := by
  rw [asAlgebraHom_single, LinearMap.smul_apply, ind_mk]

/-- On the canonical generator {lean}`IndV.mk φ ρ 1 a`, applying the original representation
first and then forming the generator agrees with forming the generator at the inverse
index {lean}`(φ g)⁻¹`. -/
theorem IndV.mk_one_apply_eq_mk_inv (ρ : Representation k G A) (g : G) (a : A) :
    IndV.mk φ ρ 1 (ρ g a) = IndV.mk φ ρ (φ g)⁻¹ a :=
  (ind_apply_map_mk_one φ ρ g a).symm.trans (by rw [ind_mk, one_mul])

/-- In an induced module,
$`[\![ \varphi(g) \cdot h \otimes a ]\!] = [\![ h \otimes \rho(g^{-1})(a) ]\!]`. -/
theorem IndV.mk_map_mul (ρ : Representation k G A) (g : G) (h : H) (a : A) :
    IndV.mk φ ρ (φ g * h) a = IndV.mk φ ρ h (ρ g⁻¹ a) := by
  simp

/-- Two {lean}`H`-equivariant linear maps from {lean}`IndV φ ρ` to a representation {lean}`τ` of
{lean}`H` that agree on the generators $`[\![ 1 \otimes a ]\!]` are equal, since the generators
$`[\![ h \otimes a ]\!] = h^{-1} \cdot [\![ 1 \otimes a ]\!]` span {lean}`IndV φ ρ`. This is the
uniqueness half of Frobenius reciprocity. -/
theorem IndV.hom_ext_of_comp_mk_one {C : Type*} [AddCommGroup C] [Module k C]
    {τ : Representation k H C} {f g : IndV φ ρ →ₗ[k] C}
    (hf : ∀ h, f ∘ₗ ind φ ρ h = τ h ∘ₗ f) (hg : ∀ h, g ∘ₗ ind φ ρ h = τ h ∘ₗ g)
    (h1 : f ∘ₗ IndV.mk φ ρ 1 = g ∘ₗ IndV.mk φ ρ 1) : f = g :=
  IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
    have hmk : IndV.mk φ ρ h a = ind φ ρ h⁻¹ (IndV.mk φ ρ 1 a) := by
      rw [ind_mk, one_mul, inv_inv]
    have ha : f (IndV.mk φ ρ 1 a) = g (IndV.mk φ ρ 1 a) := LinearMap.congr_fun h1 a
    rw [LinearMap.comp_apply f, LinearMap.comp_apply g, hmk, ← LinearMap.comp_apply f,
      ← LinearMap.comp_apply g, hf, hg, LinearMap.comp_apply (τ h⁻¹) f,
      LinearMap.comp_apply (τ h⁻¹) g, ha]

/-- *Universal property (Frobenius reciprocity) of {name}`Representation.IndV`.* Any
{lean}`G`-equivariant {lean}`k`-linear map {lean}`f : A →ₗ[k] B` into an {lean}`H`-representation
$`(B, \tau)` (restricted along {lean}`φ`) descends to an {lean}`H`-equivariant {lean}`k`-linear map
{lean}`IndV φ ρ →ₗ[k] B` sending $`[\![ h \otimes a ]\!]` to $`\tau(h^{-1})(f(a))`. Unlike
{name}`Rep.indResHomEquiv`, the coefficient ring {lean}`k`, groups {lean}`G`, {lean}`H`, and module
carriers {lean}`A`, {lean}`B` may lie in independent universes. -/
noncomputable def IndV.lift {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) : IndV φ ρ →ₗ[k] B :=
  Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ fun h ↦ τ h⁻¹ ∘ₗ f) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h x
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
      have hgx : f (ρ g x) = τ (φ g) (f x) := LinearMap.congr_fun (hf g) x
      simp [ofMulAction_single, mul_inv_rev, hgx]

/-- Evaluating {name}`Representation.IndV.lift` on a generator {lean}`IndV.mk φ ρ h a` yields
{lean}`τ h⁻¹ (f a)`. -/
theorem IndV.lift_mk {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) (h : H) (a : A) :
    IndV.lift φ f hf (IndV.mk φ ρ h a) = τ h⁻¹ (f a) := by
  simp [IndV.lift]

/-- {name}`Representation.IndV.lift` intertwines the induced representation
{lean}`Representation.ind φ ρ` with {lean}`τ`. -/
theorem IndV.lift_comp_ind {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) (h : H) :
    IndV.lift φ f hf ∘ₗ ind φ ρ h = τ h ∘ₗ IndV.lift φ f hf := by
  refine IndV.hom_ext φ ρ fun h' ↦ LinearMap.ext fun a ↦ ?_
  simp [IndV.lift]

namespace IntertwiningMap

/-- *Induction of an intertwining map* along {lean}`φ : G →* H`: the map
$`[\![ h \otimes a ]\!] \mapsto [\![ h \otimes f(a) ]\!]`. This is the unbundled form of
{name}`Rep.indMap`. -/
noncomputable def ind (f : IntertwiningMap ρ σ) :
    IntertwiningMap (Representation.ind φ ρ) (Representation.ind φ σ) where
  toLinearMap := Coinvariants.map _ _ ⟨f.toLinearMap.lTensor _, by
    simp [LinearMap.lTensor_comp_map, f.isIntertwining', LinearMap.map_comp_lTensor]⟩
  isIntertwining' _ := by ext; simp

theorem ind_mk (f : IntertwiningMap ρ σ) (h : H) (a : A) :
    f.ind φ (IndV.mk φ ρ h a) = IndV.mk φ σ h (f a) :=
  (rfl)

@[simp]
theorem ind_id : (IntertwiningMap.id ρ).ind φ = IntertwiningMap.id (Representation.ind φ ρ) :=
  IntertwiningMap.ext <| IndV.hom_ext φ _ fun _ => rfl

theorem ind_comp {C : Type*} [AddCommGroup C] [Module k C] {τ : Representation k G C}
    (f : IntertwiningMap σ τ) (g : IntertwiningMap ρ σ) :
    (f.comp g).ind φ = (f.ind φ).comp (g.ind φ) :=
  IntertwiningMap.ext <| IndV.hom_ext φ _ fun _ => rfl

/-- *Induction preserves surjectivity* of intertwining maps, along any group homomorphism {lean}`φ`:
tensoring with $`k[H]` is right exact and passing to coinvariants is surjective. -/
theorem ind_surjective (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    Function.Surjective (f.ind φ) := fun y ↦ by
  obtain ⟨t, rfl⟩ := Coinvariants.mk_surjective _ y
  obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective _ hf t
  exact ⟨Coinvariants.mk _ s, rfl⟩

/-- {name}`Representation.IndV.retract` is natural in the representation: it intertwines the
induction of an intertwining map {lean}`f` with {lean}`f`. -/
theorem retract_ind {φ : G →* H} (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (x : IndV φ ρ) : IndV.retract hφ σ (f.ind φ x) = f (IndV.retract hφ ρ x) := by
  suffices h : IndV.retract hφ σ ∘ₗ (f.ind φ).toLinearMap = f.toLinearMap ∘ₗ IndV.retract hφ ρ from
    LinearMap.congr_fun h x
  refine IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ ?_
  -- The generator statement is proved with `IndV.mk` folded, since rewriting the compositions
  -- would unfold that abbreviation.
  have key : IndV.retract hφ σ (f.ind φ (IndV.mk φ ρ h a)) =
      f (IndV.retract hφ ρ (IndV.mk φ ρ h a)) := by
    rw [ind_mk]
    by_cases hh : h ∈ φ.range
    · obtain ⟨g, rfl⟩ := hh
      rw [IndV.retract_mk, IndV.retract_mk]
      exact (f.isIntertwining ρ σ g⁻¹ a).symm
    · rw [IndV.retract_mk_of_notMem_range hφ σ hh, IndV.retract_mk_of_notMem_range hφ ρ hh,
        map_zero]
  exact key

end IntertwiningMap

namespace Equiv

/-- *Induction of an equivalence of representations* along {lean}`φ : G →* H`: the equivalence
$`[\![ h \otimes a ]\!] \mapsto [\![ h \otimes e(a) ]\!]`, with inverse induced by {lean}`e.symm`.
-/
noncomputable def ind (e : Equiv ρ σ) : Equiv (Representation.ind φ ρ) (Representation.ind φ σ) :=
  .mk (LinearEquiv.ofLinearMap (e.toIntertwiningMap.ind φ).toLinearMap
      (e.symm.toIntertwiningMap.ind φ).toLinearMap
      (by ext; simp [IntertwiningMap.ind])
      (by ext; simp [IntertwiningMap.ind]))
    (e.toIntertwiningMap.ind φ).isIntertwining'

theorem ind_mk (e : Equiv ρ σ) (h : H) (a : A) :
    e.ind φ (IndV.mk φ ρ h a) = IndV.mk φ σ h (e a) :=
  (rfl)

theorem ind_symm_mk (e : Equiv ρ σ) (h : H) (b : B) :
    (e.ind φ).symm (IndV.mk φ σ h b) = IndV.mk φ ρ h (e.symm b) :=
  (rfl)

end Equiv

/-- The underlying intertwining map of Mathlib's {name}`Rep.indMap` is {name}`IntertwiningMap.ind`.
-/
theorem _root_.Rep.indMap_hom {A B : Rep k G} (f : A ⟶ B) :
    (Rep.indMap φ f).hom = f.hom.ind φ :=
  (rfl)

/-- *Induction commutes with binary products*:
$`\operatorname{Ind}_{\varphi} (\rho \times \sigma) \cong \operatorname{Ind}_{\varphi} \rho \times \operatorname{Ind}_{\varphi} \sigma`,
by $`[\![ h \otimes (a, b) ]\!] \mapsto ([\![ h \otimes a ]\!], [\![ h \otimes b ]\!])`, the pair of
the inductions of the two projections. -/
noncomputable def indProdEquiv (ρ : Representation k G A) (σ : Representation k G B) :
    Equiv (Representation.ind φ (ρ.prod σ))
      ((Representation.ind φ ρ).prod (Representation.ind φ σ)) :=
  .mk (LinearEquiv.ofLinearMap
      (((IntertwiningMap.fst k ρ σ).ind φ).toLinearMap.prod
        ((IntertwiningMap.snd k ρ σ).ind φ).toLinearMap)
      (((IntertwiningMap.inl k ρ σ).ind φ).toLinearMap.coprod
        ((IntertwiningMap.inr k ρ σ).ind φ).toLinearMap)
      -- `ext` reduces both round trips to generators `⟦h ⊗ a⟧`, `⟦h ⊗ b⟧`, `⟦h ⊗ (a, 0)⟧` and
      -- `⟦h ⊗ (0, b)⟧`, where every induced map acts by its underlying map. Mathlib has no
      -- evaluation lemmas for `IntertwiningMap.inl`, `inr` or `prod`, so these are unfolded.
      (by ext <;> simp [IntertwiningMap.ind, IntertwiningMap.inl, IntertwiningMap.inr,
        IntertwiningMap.prod])
      (by ext <;> simp [IntertwiningMap.ind, IntertwiningMap.inl, IntertwiningMap.inr,
        IntertwiningMap.prod]))
    ((IntertwiningMap.fst k ρ σ).ind φ |>.prod ((IntertwiningMap.snd k ρ σ).ind φ)).isIntertwining'

theorem indProdEquiv_mk (h : H) (a : A) (b : B) :
    indProdEquiv φ ρ σ (IndV.mk φ (ρ.prod σ) h (a, b)) = (IndV.mk φ ρ h a, IndV.mk φ σ h b) :=
  (rfl)

theorem indProdEquiv_symm_mk (h : H) (a : A) (b : B) :
    (indProdEquiv φ ρ σ).symm (IndV.mk φ ρ h a, IndV.mk φ σ h b) =
      IndV.mk φ (ρ.prod σ) h (a, b) := by
  rw [← indProdEquiv_mk, Equiv.symm_apply_apply]

private theorem indV_mk_one_comp_symm {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) (g : G') :
    IndV.mk φ (ρ.comp e.symm.toMonoidHom) 1 ∘ₗ ρ g =
      Representation.ind φ (ρ.comp e.symm.toMonoidHom) ((φ.comp e.toMonoidHom) g) ∘ₗ
        IndV.mk φ (ρ.comp e.symm.toMonoidHom) 1 :=
  LinearMap.ext fun a ↦ by
    have h := ind_apply_map_mk_one φ (ρ.comp e.symm.toMonoidHom) (e g) a
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
    exact h.symm

private theorem indV_mk_one_comp {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) (g : G) :
    IndV.mk (φ.comp e.toMonoidHom) ρ 1 ∘ₗ ρ.comp e.symm.toMonoidHom g =
      Representation.ind (φ.comp e.toMonoidHom) ρ (φ g) ∘ₗ IndV.mk (φ.comp e.toMonoidHom) ρ 1 :=
  LinearMap.ext fun a ↦ by
    have h := ind_apply_map_mk_one (φ.comp e.toMonoidHom) ρ (e.symm g) a
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h
    exact h.symm

private theorem indV_lift_comp_mk {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) (h : H) (a : A) :
    IndV.lift (φ.comp e.toMonoidHom) _ (indV_mk_one_comp_symm φ e ρ)
        (IndV.mk (φ.comp e.toMonoidHom) ρ h a) =
      IndV.mk φ (ρ.comp e.symm.toMonoidHom) h a := by
  rw [IndV.lift_mk, ind_mk, one_mul, inv_inv]

private theorem indV_lift_comp_symm_mk {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) (h : H) (a : A) :
    IndV.lift φ _ (indV_mk_one_comp φ e ρ) (IndV.mk φ (ρ.comp e.symm.toMonoidHom) h a) =
      IndV.mk (φ.comp e.toMonoidHom) ρ h a := by
  rw [IndV.lift_mk, ind_mk, one_mul, inv_inv]

/-- *Induction along a homomorphism precomposed with an isomorphism.* For {lean}`e : G' ≃* G`,
inducing a representation {lean}`ρ` of {lean}`G'` along $`\varphi \circ e` is inducing
$`\rho \circ e^{-1}` along {lean}`φ`, by $`[\![ h \otimes a ]\!] \mapsto [\![ h \otimes a ]\!]`. In
particular, induction along an injective homomorphism is induction from its range. -/
noncomputable def indCompMulEquiv {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) :
    Equiv (Representation.ind (φ.comp e.toMonoidHom) ρ)
      (Representation.ind φ (ρ.comp e.symm.toMonoidHom)) :=
  .mk (LinearEquiv.ofLinearMap
      (IndV.lift (φ.comp e.toMonoidHom) _ (indV_mk_one_comp_symm φ e ρ))
      (IndV.lift φ _ (indV_mk_one_comp φ e ρ))
      (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.id_comp, LinearMap.comp_apply, LinearMap.comp_apply,
          indV_lift_comp_symm_mk φ e ρ, indV_lift_comp_mk φ e ρ])
      (IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.id_comp, LinearMap.comp_apply, LinearMap.comp_apply,
          indV_lift_comp_mk φ e ρ, indV_lift_comp_symm_mk φ e ρ]))
    (IndV.lift_comp_ind _ _ (indV_mk_one_comp_symm φ e ρ))

/-- {name}`Representation.indCompMulEquiv` sends the generator $`[\![ h \otimes a ]\!]` to
$`[\![ h \otimes a ]\!]`. -/
theorem indCompMulEquiv_mk {G' : Type*} [Group G'] (e : G' ≃* G) (ρ : Representation k G' A)
    (h : H) (a : A) :
    indCompMulEquiv φ e ρ (IndV.mk (φ.comp e.toMonoidHom) ρ h a) =
      IndV.mk φ (ρ.comp e.symm.toMonoidHom) h a :=
  indV_lift_comp_mk φ e ρ h a

/-- The inverse of {name}`Representation.indCompMulEquiv` sends the generator
$`[\![ h \otimes a ]\!]` to $`[\![ h \otimes a ]\!]`. -/
theorem indCompMulEquiv_symm_mk {G' : Type*} [Group G'] (e : G' ≃* G)
    (ρ : Representation k G' A) (h : H) (a : A) :
    (indCompMulEquiv φ e ρ).symm (IndV.mk φ (ρ.comp e.symm.toMonoidHom) h a) =
      IndV.mk (φ.comp e.toMonoidHom) ρ h a := by
  rw [← indCompMulEquiv_mk, Equiv.symm_apply_apply]

end Ind

section Generators

variable {k G G' U : Type*} [CommRing k] [Group G] [Group G'] [AddCommGroup U] [Module k U]

/-- The images of the generator maps $`a \mapsto [\![ s \otimes a ]\!]`, for $`s` ranging over the
target group, span an induced representation. -/
theorem iSup_range_indV_mk_eq_top (φ : G' →* G) (ρ : Representation k G' U) :
    ⨆ s : G, LinearMap.range (IndV.mk φ ρ s) = ⊤ := by
  set P := ⨆ s : G, LinearMap.range (IndV.mk φ ρ s)
  have h : P.mkQ = 0 := IndV.hom_ext _ _ fun s ↦ LinearMap.ext fun a ↦ by
    simpa using (le_iSup (fun s : G ↦ LinearMap.range (IndV.mk φ ρ s)) s)
      (LinearMap.mem_range_self _ a)
  rw [← Submodule.ker_mkQ P, h, LinearMap.ker_zero]

/-- The generator map at {lean}`s` turns the action of {lean}`h` on the coefficient into the induced
action of the conjugate $`s^{-1} \varphi(h) s`:
$`[\![ s \otimes h a ]\!] = (s^{-1} \varphi(h) s) [\![ s \otimes a ]\!]`. -/
theorem indV_mk_apply_eq_ind (φ : G' →* G) (ρ : Representation k G' U) (h : G') (s : G)
    (a : U) : IndV.mk φ ρ s (ρ h a) = ind φ ρ (s⁻¹ * φ h * s) (IndV.mk φ ρ s a) := by
  rw [ind_mk]
  simpa [ofMulAction_single, mul_assoc] using Coinvariants.mk_tmul_inv
    (ρ := (leftRegular k G).comp φ) (τ := ρ) (MonoidAlgebra.single s (1 : k)) a h⁻¹

variable {H N : Subgroup G} [N.Normal]

/-- For $`s \in G` and a representation {lean}`ρ` of $`H \ge N`, the generator map
$`a \mapsto [\![ s \otimes a ]\!]` into $`\operatorname{Ind}_H^G \rho` is {lean}`N`-equivariant from
{lean}`ρ` restricted along $`n \mapsto s n s^{-1} : N \to H`. -/
theorem indV_mk_comp_conjNormal (ρ : Representation k H U) (hNH : N ≤ H) (s : G) (n : N) :
    IndV.mk H.subtype ρ s ∘ₗ
        ρ ((Subgroup.inclusion hNH).comp (MulAut.conjNormal s).toMonoidHom n) =
      ind H.subtype ρ (n : G) ∘ₗ IndV.mk H.subtype ρ s := by
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, indV_mk_apply_eq_ind, LinearMap.comp_apply]
  simp [MulAut.conjNormal_apply, mul_assoc]

/-- *A normal subgroup acting trivially on {lean}`ρ` acts trivially on
$`\operatorname{Ind}_H^G \rho`.* If $`N \le H` is normal in {lean}`G` and every element of {lean}`N`
acts trivially on {lean}`ρ`, then {lean}`N` lies in the kernel of the induced representation:
$`n [\![ s \otimes a ]\!] = [\![ s \otimes (s n s^{-1}) a ]\!]` with $`s n s^{-1} \in N`. -/
theorem le_ker_ind {ρ : Representation k H U} (hNH : N ≤ H)
    (hρ : ∀ n (hn : n ∈ N), ρ ⟨n, hNH hn⟩ = 1) : N ≤ (ind H.subtype ρ).ker := by
  intro n hn
  rw [MonoidHom.mem_ker]
  refine IndV.hom_ext _ _ fun s ↦ LinearMap.ext fun a ↦ ?_
  have hconj : s * n * s⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn s
  have h := indV_mk_apply_eq_ind H.subtype ρ ⟨s * n * s⁻¹, hNH hconj⟩ s a
  rw [hρ _ hconj, one_apply_eq_self] at h
  simpa [mul_assoc] using h.symm

end Generators

section Injective

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] {φ : G →* H}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρ : Representation k G A} {σ : Representation k G B}

/-- *The coset model of an induced representation.* The {lean}`k`-linear map from the finitely
supported functions on the right cosets $`\varphi(G) t` of the range of {lean}`φ : G →* H` to the
carrier $`(k[H] \otimes A)_G` of the induced representation, placing the copy
$`[\![ \operatorname{out}(q) \otimes A ]\!]` of {lean}`A` at the coset $`q`. It is surjective for
every {lean}`φ` ({forward}`Representation.IndV.ofCosetFinsupp_surjective`), and along an injective
{lean}`φ` its coordinates are recovered by {name}`Representation.IndV.retract`
({forward}`Representation.IndV.retract_ind_ofCosetFinsupp`), so it is injective
({forward}`Representation.IndV.ofCosetFinsupp_injective`): the carrier is the direct sum of these
copies of {lean}`A`. No assumption is made on the index of the range of {lean}`φ`. -/
noncomputable def IndV.ofCosetFinsupp (φ : G →* H) (ρ : Representation k G A) :
    (Quotient (QuotientGroup.rightRel φ.range) →₀ A) →ₗ[k] IndV φ ρ :=
  Finsupp.lsum k fun q : Quotient (QuotientGroup.rightRel φ.range) ↦ IndV.mk φ ρ q.out

/-- {name}`Representation.IndV.ofCosetFinsupp` sends the function {lean}`a` supported at the coset
{lean}`q` to the generator {lean}`IndV.mk φ ρ q.out a`. -/
theorem IndV.ofCosetFinsupp_single (φ : G →* H) (ρ : Representation k G A)
    (q : Quotient (QuotientGroup.rightRel φ.range)) (a : A) :
    IndV.ofCosetFinsupp φ ρ (Finsupp.single q a) = IndV.mk φ ρ q.out a := by
  simp [IndV.ofCosetFinsupp]

/-- Every element of an induced representation comes from the coset model: the generator
$`[\![ h \otimes a ]\!]` is $`[\![ \operatorname{out}(q) \otimes \rho(g^{-1})(a) ]\!]` for the coset
$`q = \varphi(G) h`, where $`h = \varphi(g) \operatorname{out}(q)`. -/
theorem IndV.ofCosetFinsupp_surjective (φ : G →* H) (ρ : Representation k G A) :
    Function.Surjective (IndV.ofCosetFinsupp φ ρ) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← iSup_range_indV_mk_eq_top φ ρ]
  refine iSup_le fun h ↦ ?_
  rintro _ ⟨a, rfl⟩
  obtain ⟨g, hg⟩ := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out (s := QuotientGroup.rightRel φ.range) h)
  refine ⟨Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h) (ρ g⁻¹ a), ?_⟩
  rw [IndV.ofCosetFinsupp_single, ← IndV.mk_map_mul, hg, inv_mul_cancel_right]

/-- Along an injective homomorphism, the coordinate at the coset {lean}`q` of an element of the
coset model of an induced representation is recovered by translating by {lean}`q.out` and applying
{name}`Representation.IndV.retract`. -/
theorem IndV.retract_ind_ofCosetFinsupp (hφ : Function.Injective φ) (ρ : Representation k G A)
    (v : Quotient (QuotientGroup.rightRel φ.range) →₀ A)
    (q : Quotient (QuotientGroup.rightRel φ.range)) :
    IndV.retract hφ ρ (ind φ ρ q.out (IndV.ofCosetFinsupp φ ρ v)) = v q := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, add_apply]
  | single q' a =>
    rw [IndV.ofCosetFinsupp_single, ind_mk]
    by_cases hq : q' = q
    · subst hq
      rw [mul_inv_cancel, ← map_one φ, IndV.retract_mk]
      simp
    · rw [IndV.retract_mk_of_notMem_range hφ ρ fun hmem ↦ hq
        (Quotient.out_equiv_out.1 (QuotientGroup.rightRel_apply.2 hmem)).symm,
        Finsupp.single_eq_of_ne' hq]

/-- Along an injective homomorphism, the coset model of an induced representation is injective: a
finitely supported function on the cosets is recovered from its image by the coordinate formula
{name}`Representation.IndV.retract_ind_ofCosetFinsupp`. With
{name}`Representation.IndV.ofCosetFinsupp_surjective`, the carrier of the induced representation is
the direct sum of the copies $`[\![ \operatorname{out}(q) \otimes A ]\!]` of {lean}`A`. -/
theorem IndV.ofCosetFinsupp_injective (hφ : Function.Injective φ) (ρ : Representation k G A) :
    Function.Injective (IndV.ofCosetFinsupp φ ρ) := fun v w hvw ↦
  Finsupp.ext fun q ↦ by
    rw [← IndV.retract_ind_ofCosetFinsupp hφ ρ v q, hvw, IndV.retract_ind_ofCosetFinsupp]

/-- *An element of an induced representation is determined by its coset components.* Along an
injective homomorphism {lean}`φ : G →* H`, the carrier $`(k[H] \otimes A)_G` of the induced
representation is the direct sum of the copies $`[\![ t \otimes A ]\!]` of {lean}`A`, for $`t`
running over representatives of the cosets $`\varphi(G) t`
({name}`Representation.IndV.ofCosetFinsupp`), and {lean}`Representation.IndV.retract hφ ρ` applied
to $`t \cdot x` is the component of {lean}`x` in the copy at such a representative $`t`. So an
element all of whose translates are killed by {name}`Representation.IndV.retract` is zero. No
assumption is made on the index of the range of {lean}`φ`. -/
theorem IndV.eq_zero_of_forall_retract_ind_eq_zero (hφ : Function.Injective φ)
    (ρ : Representation k G A) {x : IndV φ ρ}
    (hx : ∀ h : H, IndV.retract hφ ρ (ind φ ρ h x) = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := IndV.ofCosetFinsupp_surjective φ ρ x
  have hv : v = 0 :=
    Finsupp.ext fun q ↦ (IndV.retract_ind_ofCosetFinsupp hφ ρ v q).symm.trans (hx q.out)
  rw [hv, map_zero]

/-- *Induction along an injective homomorphism preserves injectivity* of intertwining maps: the
group algebra $`k[H]` is free over $`k[G]`, so an induced map is injective on each coset component.
No assumption is made on the index of the range of {lean}`φ`. -/
theorem IntertwiningMap.ind_injective (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) : Function.Injective (f.ind φ) := by
  refine (injective_iff_map_eq_zero (f.ind φ)).2 fun x hx ↦
    IndV.eq_zero_of_forall_retract_ind_eq_zero hφ ρ fun h ↦ hf ?_
  rw [← retract_ind hφ, (f.ind φ).isIntertwining, hx, map_zero, map_zero, map_zero]

/-- *Induction along an injective homomorphism is exact*: it sends an exact pair of intertwining
maps $`\rho \to \sigma \to \tau` to an exact pair, since an induced map acts on each coset component
separately. No assumption is made on the index of the range of {lean}`φ`. -/
theorem IntertwiningMap.ind_exact {C : Type*} [AddCommGroup C] [Module k C]
    {τ : Representation k G C} (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hfg : Function.Exact f g) :
    Function.Exact (f.ind φ) (g.ind φ) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · -- Each coordinate of `y` in the coset model is killed by `g`, so it lifts along `f`.
    obtain ⟨v, rfl⟩ := IndV.ofCosetFinsupp_surjective φ σ y
    have hv (q : Quotient (QuotientGroup.rightRel φ.range)) : g (v q) = 0 := by
      rw [← IndV.retract_ind_ofCosetFinsupp hφ σ v q, ← retract_ind hφ,
        (g.ind φ).isIntertwining, hy, map_zero, map_zero]
    -- The range of the induced map is a submodule, so it suffices to lift each summand.
    suffices h : IndV.ofCosetFinsupp φ σ v ∈ LinearMap.range (f.ind φ).toLinearMap by
      simpa using h
    rw [← Finsupp.sum_single v, map_finsuppSum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    obtain ⟨a, ha⟩ := (hfg _).1 (hv q)
    refine ⟨IndV.mk φ ρ q.out a, ?_⟩
    rw [toLinearMap_apply, ind_mk, ha]
    exact (IndV.ofCosetFinsupp_single φ σ q (v q)).symm
  · -- Every coset component of `g.ind φ (f.ind φ x)` is `g (f a)` for some `a`.
    rintro ⟨x, rfl⟩
    refine IndV.eq_zero_of_forall_retract_ind_eq_zero hφ τ fun h ↦ ?_
    rw [← (g.ind φ).isIntertwining, ← (f.ind φ).isIntertwining, retract_ind hφ, retract_ind hφ,
      hfg.apply_apply_eq_zero]

end Injective

end Representation

namespace Rep

/-- Induction along an injective homomorphism of groups is injective on intertwining spaces. -/
theorem indMap_injective {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) {V W : Rep.{w'} k G} :
    Function.Injective (indMap φ : (V ⟶ W) → _) := by
  intro f g h
  apply hom_ext
  ext x
  apply IndV.mk_one_injective hφ W.ρ
  simpa using congrArg (fun m : ind φ V ⟶ ind φ W ↦ m.hom (IndV.mk φ V.ρ 1 x)) h

/-- Induction from a subgroup is a faithful functor, the functorial form of
{name}`Rep.indMap_injective`. -/
instance indFunctor_faithful {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) :
    (indFunctor k S.subtype : Rep.{w'} k S ⥤ Rep k G).Faithful where
  map_injective h := indMap_injective S.subtype_injective h

/-- Induction along an injective homomorphism of groups preserves monomorphisms of
representations. -/
theorem mono_indMap {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) {A B : Rep.{w'} k G} (f : A ⟶ B) [Mono f] :
    Mono (indMap φ f) :=
  (mono_iff_injective _).2 <| by
    rw [indMap_hom]
    exact f.hom.ind_injective hφ ((mono_iff_injective f).1 ‹_›)

/-- Induction from a subgroup preserves monomorphisms, the functorial form of
{name}`Rep.mono_indMap`. -/
instance indFunctor_preservesMonomorphisms {k : Type u} {G : Type v} [CommRing k] [Group G]
    (S : Subgroup G) :
    (indFunctor k S.subtype : Rep.{w'} k S ⥤ Rep k G).PreservesMonomorphisms where
  preserves f _ := mono_indMap S.subtype_injective f

/-- *Induction from a subgroup is exact*: it preserves finite limits of representations, as
well as all colimits by {name}`Rep.indResAdjunction`. No assumption is made on the index of the
subgroup. -/
instance indFunctor_preservesFiniteLimits {k : Type u} {G : Type v} [CommRing k] [Group G]
    (S : Subgroup G) : Limits.PreservesFiniteLimits (indFunctor.{max w u v} k S.subtype) :=
  have : Limits.PreservesColimits (indFunctor.{max w u v} k S.subtype) :=
    (indResAdjunction.{w} k S.subtype).leftAdjoint_preservesColimits
  have := (indFunctor.{max w u v} k S.subtype).preservesHomology_of_preservesMonos_and_cokernels
  (indFunctor.{max w u v} k S.subtype).preservesFiniteLimits_of_preservesHomology

end Rep
