/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.Algebra.Homology.CochainComplex.Double
public import TauCeti.Algebra.Homology.Endomorphism.SubOneComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius cohomology of linearized Frobenius modules

Let $`M` be a linearized Frobenius module over $`(S, \sigma)`, with $`\sigma`-semilinear Frobenius
$`F`. The _Frobenius cohomology complex_ of $`M` is the two-term complex

$`M --(F - 1)-\to M`

in degrees $`0` and $`1`. The differential $`F - 1` is not $`S`-linear: on $`S = \mathbb{F}_p[U]`
with $`F = \sigma` the $`p`-power map, $`(F - 1) U = U^p - U` while $`U \cdot (F - 1) 1 = 0`. It is
linear over the fixed ring $`S^{\sigma = 1}`, the subring {name}`RingHom.eqLocus` of $`\sigma` and
{name}`RingHom.id` (the elements with $`\sigma a = a`), because
$`F (a \cdot m) = \sigma a \cdot F m = a \cdot F m` for such $`a`. So the complex is a cochain
complex of $`S^{\sigma = 1}`-modules, indexed by $`\mathbb{Z}`: the complex
{name}`Module.End.subOneComplex` of the Frobenius as an $`S^{\sigma = 1}`-linear endomorphism, in
degrees $`0` and $`1`, whose general API (terms, differential, maps and their components, vanishing
of the cohomology outside degrees $`0` and $`1`) applies directly.

Its cohomology is concentrated in degrees $`0` and $`1`: $`H^0` is the module of Frobenius-fixed
vectors $`\ker(F - 1) = \{m \mid F(m) = m\}` and $`H^1` is the cokernel $`M / (F - 1) M`, through
the actual inclusion into and projection from $`M`. For the $`p`-power Frobenius of an
$`\mathbb{F}_p`-algebra $`S`, the fixed ring consists of the locally constant $`\mathbb{F}_p`-valued
functions on $`\operatorname{Spec} S`
({name (scope := "TauCeti.RingTheory.Idempotents.FrobeniusFixed")}`TauCeti.frobeniusFixedIdempotentEquiv`),
which is bigger than $`\mathbb{F}_p` when $`\operatorname{Spec} S` is disconnected. A morphism of
linearized Frobenius modules commutes with $`F - 1`, so the construction is a functor, and the
identifications of $`H^0` and $`H^1` are natural.

## Main definitions

* {forward}`TauCeti.FrobeniusModuleCat.fixedRingFrobenius`: the Frobenius as an
  $`S^{\sigma = 1}`-linear endomorphism.
* {forward}`TauCeti.FrobeniusModuleCat.frobeniusSubOne`: the $`S^{\sigma = 1}`-linear map $`F - 1`.
* {forward}`TauCeti.FrobeniusModuleCat.cochainComplex`: the Frobenius cohomology complex
  $`M --(F - 1)-\to M` in degrees $`0` and $`1`.
* {forward}`TauCeti.FrobeniusModuleCat.cochainComplexFunctor`: the Frobenius cohomology complex as a
  functor to cochain complexes of $`S^{\sigma = 1}`-modules.
* {forward}`TauCeti.FrobeniusModuleCat.homologyZeroIso` and
  {forward}`TauCeti.FrobeniusModuleCat.homologyOneIso`: the identifications
  $`H^0 \cong \ker (F - 1)` and $`H^1 \cong M / \operatorname{range}(F - 1)`.

## Main results

* {forward}`TauCeti.FrobeniusModuleCat.mem_ker_frobeniusSubOne`: the kernel of $`F - 1` consists of
  the vectors fixed by the Frobenius.
* {forward}`TauCeti.FrobeniusModuleCat.homologyπ_homologyZeroIso_hom_subtype`: under
  {forward (full := TauCeti.FrobeniusModuleCat.homologyZeroIso)}`homologyZeroIso`, the inclusion of
  the fixed vectors into $`M` is the inclusion of the degree-$`0` cycles.
* {forward}`TauCeti.FrobeniusModuleCat.mkQ_homologyOneIso_inv_homologyι`: under
  {forward (full := TauCeti.FrobeniusModuleCat.homologyOneIso)}`homologyOneIso`, the projection of
  $`M` onto $`M / \operatorname{range}(F - 1)` is the projection onto the degree-$`1` opcycles.
* {forward}`TauCeti.FrobeniusModuleCat.homologyZeroIso_hom_naturality` and
  {forward}`TauCeti.FrobeniusModuleCat.homologyOneIso_inv_naturality`: these identifications are
  natural in the linearized Frobenius module.

## References

* K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_, Astérisque 371 (2015),
  Definition 1.5.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S}

section frobeniusSubOne

variable (M : FrobeniusModuleCat σ)

/-- The Frobenius of a linearized Frobenius module as an endomorphism linear over the fixed ring
$`S^{\sigma = 1}`, which it is because the Frobenius is {lean}`σ`-semilinear. -/
noncomputable def fixedRingFrobenius : Module.End (σ.eqLocus (RingHom.id S)) M.carrier where
  toFun := M.frobenius
  map_add' := map_add M.frobenius
  map_smul' a m := by
    have ha : σ a = a := a.prop
    simp only [Subring.smul_def, LinearMap.map_smulₛₗ, ha, RingHom.id_apply]

@[simp]
theorem fixedRingFrobenius_apply (m : M.carrier) : M.fixedRingFrobenius m = M.frobenius m := (rfl)

/-- The map $`F - 1` of a linearized Frobenius module, linear over the fixed ring $`S^{\sigma = 1}`
because the Frobenius is {lean}`σ`-semilinear. It is not {lean}`S`-linear in general. -/
noncomputable def frobeniusSubOne : M.carrier →ₗ[σ.eqLocus (RingHom.id S)] M.carrier :=
  M.fixedRingFrobenius - 1

/-- $`F - 1` is the difference of the $`S^{\sigma = 1}`-linear Frobenius and the identity. -/
theorem frobeniusSubOne_def : M.frobeniusSubOne = M.fixedRingFrobenius - 1 := (rfl)

@[simp]
theorem frobeniusSubOne_apply (m : M.carrier) : M.frobeniusSubOne m = M.frobenius m - m := (rfl)

/-- The kernel of $`F - 1` is the module of Frobenius-fixed vectors. -/
theorem mem_ker_frobeniusSubOne {m : M.carrier} :
    m ∈ LinearMap.ker M.frobeniusSubOne ↔ M.frobenius m = m := by
  rw [LinearMap.mem_ker, frobeniusSubOne_apply, sub_eq_zero]

end frobeniusSubOne

section Complex

variable (M : FrobeniusModuleCat σ)

/-- The _Frobenius cohomology complex_ $`M --(F - 1)-\to M` of a linearized Frobenius module, a
cochain complex of modules over the fixed ring $`S^{\sigma = 1}` concentrated in degrees $`0` and
$`1`. -/
noncomputable abbrev cochainComplex : CochainComplex (ModuleCat (σ.eqLocus (RingHom.id S))) ℤ :=
  M.fixedRingFrobenius.subOneComplex ComplexShape.up_rel_zero_one

/-- The $`S^{\sigma = 1}`-linear map underlying a morphism of linearized Frobenius modules, for the
module structures on {lean}`M` and {lean}`N` restricted to the subring $`S^{\sigma = 1}` of
{lean}`S`. -/
noncomputable abbrev restrictScalarsHom {M N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    ModuleCat.of (σ.eqLocus (RingHom.id S)) M.carrier ⟶
      ModuleCat.of (σ.eqLocus (RingHom.id S)) N.carrier :=
  ModuleCat.ofHom (f.hom.f.hom.restrictScalars (σ.eqLocus (RingHom.id S)))

variable {M}

/-- A morphism of linearized Frobenius modules intertwines the $`S^{\sigma = 1}`-linear Frobenius
endomorphisms. -/
theorem restrictScalarsHom_comp_fixedRingFrobenius {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (restrictScalarsHom f).hom ∘ₗ M.fixedRingFrobenius =
      N.fixedRingFrobenius ∘ₗ (restrictScalarsHom f).hom :=
  LinearMap.ext fun m ↦ by simpa using map_frobenius f m

/-- The map of Frobenius cohomology complexes induced by a morphism {lean}`f` of linearized
Frobenius modules: {lean}`f` in degrees $`0` and $`1`. -/
noncomputable def cochainComplexMap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    M.cochainComplex ⟶ N.cochainComplex :=
  Module.End.subOneComplexMap _ _ (restrictScalarsHom_comp_fixedRingFrobenius f)

/-- The degree-$`0` component of {lean}`cochainComplexMap f` is {lean}`f`. -/
@[simp]
theorem cochainComplexMap_f_zero {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (cochainComplexMap f).f 0 =
      (M.fixedRingFrobenius.subOneComplexXIso₀ _).hom ≫ restrictScalarsHom f ≫
        (N.fixedRingFrobenius.subOneComplexXIso₀ _).inv :=
  Module.End.subOneComplexMap_f₀ _ _ _

/-- The degree-$`1` component of {lean}`cochainComplexMap f` is {lean}`f`. -/
@[simp]
theorem cochainComplexMap_f_one {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    (cochainComplexMap f).f 1 =
      (M.fixedRingFrobenius.subOneComplexXIso₁ _).hom ≫ restrictScalarsHom f ≫
        (N.fixedRingFrobenius.subOneComplexXIso₁ _).inv :=
  Module.End.subOneComplexMap_f₁ _ _ _

variable (M) in
/-- The identity induces the identity of Frobenius cohomology complexes. -/
@[simp]
theorem cochainComplexMap_id : cochainComplexMap (𝟙 M) = 𝟙 M.cochainComplex :=
  Module.End.subOneComplexMap_id _ _

/-- The map of Frobenius cohomology complexes induced by a composite is the composite. -/
@[simp]
theorem cochainComplexMap_comp {N P : FrobeniusModuleCat σ} (f : M ⟶ N) (g : N ⟶ P) :
    cochainComplexMap (f ≫ g) = cochainComplexMap f ≫ cochainComplexMap g :=
  Module.End.subOneComplexMap_comp _ (restrictScalarsHom f).hom
    (restrictScalarsHom_comp_fixedRingFrobenius f) (restrictScalarsHom g).hom
    (restrictScalarsHom_comp_fixedRingFrobenius g)

/-- A morphism of linearized Frobenius modules maps Frobenius-fixed vectors to Frobenius-fixed
vectors. -/
theorem ker_frobeniusSubOne_le_comap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    LinearMap.ker M.frobeniusSubOne ≤
      (LinearMap.ker N.frobeniusSubOne).comap (restrictScalarsHom f).hom :=
  Module.End.ker_sub_one_le_comap_of_comp_eq_comp (restrictScalarsHom_comp_fixedRingFrobenius f)

/-- A morphism of linearized Frobenius modules maps the image of $`F - 1` into the image of
$`F - 1`. -/
theorem range_frobeniusSubOne_le_comap {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    LinearMap.range M.frobeniusSubOne ≤
      (LinearMap.range N.frobeniusSubOne).comap (restrictScalarsHom f).hom :=
  Module.End.range_sub_one_le_comap_of_comp_eq_comp (restrictScalarsHom_comp_fixedRingFrobenius f)

variable (σ) in
/-- The Frobenius cohomology complex as a functor from linearized Frobenius modules to cochain
complexes of $`S^{\sigma = 1}`-modules. -/
@[expose, simps]
noncomputable def cochainComplexFunctor :
    FrobeniusModuleCat σ ⥤ CochainComplex (ModuleCat (σ.eqLocus (RingHom.id S))) ℤ where
  obj M := M.cochainComplex
  map := cochainComplexMap
  map_id := cochainComplexMap_id
  map_comp := cochainComplexMap_comp

end Complex

section Homology

variable (M : FrobeniusModuleCat σ)

/-- The Frobenius cohomology complex has zero cohomology in every degree when its
differential is bijective. -/
theorem isZero_cochainComplex_homology_of_frobeniusSubOne_bijective (n : ℤ)
    (h : Function.Bijective M.frobeniusSubOne) :
    IsZero (M.cochainComplex.homology n) :=
  M.fixedRingFrobenius.isZero_subOneComplex_homology_of_sub_one_bijective
    ComplexShape.up_rel_zero_one n (M.frobeniusSubOne_def ▸ h)

/-- The Frobenius cohomology in degree $`0` is the module $`\ker (F - 1)` of Frobenius-fixed
vectors. -/
noncomputable def homologyZeroIso :
    M.cochainComplex.homology 0 ≅
      ModuleCat.of (σ.eqLocus (RingHom.id S)) (LinearMap.ker M.frobeniusSubOne) :=
  M.fixedRingFrobenius.subOneComplexHomologyIso₀ _

/-- Under {name}`homologyZeroIso`, the inclusion of the Frobenius-fixed vectors into {lean}`M` is
the inclusion of the cycles in degree $`0`. -/
@[reassoc (attr := simp)]
theorem homologyπ_homologyZeroIso_hom_subtype :
    M.cochainComplex.homologyπ 0 ≫ M.homologyZeroIso.hom ≫
        ModuleCat.ofHom (LinearMap.ker M.frobeniusSubOne).subtype =
      M.cochainComplex.iCycles 0 ≫ (M.fixedRingFrobenius.subOneComplexXIso₀ _).hom :=
  M.fixedRingFrobenius.homologyπ_subOneComplexHomologyIso₀_hom_subtype _

/-- The Frobenius cohomology in degree $`1` is the cokernel $`M / (F - 1) M`. -/
noncomputable def homologyOneIso :
    M.cochainComplex.homology 1 ≅
      ModuleCat.of (σ.eqLocus (RingHom.id S)) (M.carrier ⧸ LinearMap.range M.frobeniusSubOne) :=
  M.fixedRingFrobenius.subOneComplexHomologyIso₁ _

/-- Under {name}`homologyOneIso`, the projection of {lean}`M` onto $`M / (F - 1) M` is the
projection onto the opcycles in degree $`1`. -/
@[reassoc (attr := simp)]
theorem mkQ_homologyOneIso_inv_homologyι :
    ModuleCat.ofHom (LinearMap.range M.frobeniusSubOne).mkQ ≫ M.homologyOneIso.inv ≫
        M.cochainComplex.homologyι 1 =
      (M.fixedRingFrobenius.subOneComplexXIso₁ _).inv ≫ M.cochainComplex.pOpcycles 1 :=
  M.fixedRingFrobenius.mkQ_subOneComplexHomologyIso₁_inv_homologyι _

variable {M} in
/-- The identification of $`H^0` with the Frobenius-fixed vectors is natural: the map induced by a
morphism {lean}`f` on $`H^0` is the restriction of {lean}`f` to the fixed vectors. -/
theorem homologyZeroIso_hom_naturality {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    HomologicalComplex.homologyMap (cochainComplexMap f) 0 ≫ N.homologyZeroIso.hom =
      M.homologyZeroIso.hom ≫
        ModuleCat.ofHom ((restrictScalarsHom f).hom.restrict (ker_frobeniusSubOne_le_comap f)) :=
  Module.End.subOneComplexHomologyIso₀_hom_naturality _ _ _

variable {M} in
/-- The identification of $`H^1` with $`M / (F - 1) M` is natural: the map induced by a morphism
{lean}`f` on $`H^1` is the map of quotients induced by {lean}`f`. -/
theorem homologyOneIso_inv_naturality {N : FrobeniusModuleCat σ} (f : M ⟶ N) :
    M.homologyOneIso.inv ≫ HomologicalComplex.homologyMap (cochainComplexMap f) 1 =
      ModuleCat.ofHom ((LinearMap.range M.frobeniusSubOne).mapQ _ (restrictScalarsHom f).hom
        (range_frobeniusSubOne_le_comap f)) ≫ N.homologyOneIso.inv :=
  Module.End.subOneComplexHomologyIso₁_inv_naturality _ _ _

end Homology

end TauCeti.FrobeniusModuleCat
