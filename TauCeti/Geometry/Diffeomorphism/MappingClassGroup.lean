/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Evaluation
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Topology
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The smooth mapping class group

For a compact Hausdorff smooth manifold $`M`, possibly with boundary, the mapping class group
$`\operatorname{Mod}(M)` is the group of isotopy classes of smooth diffeomorphisms of $`M` fixing
$`\partial M` pointwise, the isotopies fixing $`\partial M` pointwise throughout. Isotopies are
taken in the weak Whitney topology: two diffeomorphisms are isotopic when they are joined by a path
in the relative diffeomorphism group $`\operatorname{Diff}(M, \partial M)`
({name}`TauCeti.RelativeDiff`), which is a topological group by
{name}`Diffeomorph.isTopologicalGroup`. So $`\operatorname{Mod}(M)` is the quotient of
$`\operatorname{Diff}(M, \partial M)` by the path component of the identity, a normal subgroup, that
is, the group $`\pi_0 \operatorname{Diff}(M, \partial M)`.

For an orientation $`o` of $`M`, $`\operatorname{Mod}^+(M)` is the subgroup of classes of
orientation-preserving diffeomorphisms.

The definition is the same in every dimension; the classical case is that of compact connected
surfaces.

Forgetting smoothness and the boundary condition gives a homomorphism
$`\operatorname{Mod}(M) \to \operatorname{MappingClassGroupFull}(M)` to the topological mapping
class group of isotopy classes of all self-homeomorphisms: a path of diffeomorphisms from the
identity traces an isotopy of homeomorphisms ({name}`Diffeomorph.isotopic_of_joined`). The isotopies
of the topological group are not required to fix $`\partial M`.

## Main definitions

* {forward}`TauCeti.MappingClassGroup` $`I` $`M`: the mapping class group $`\operatorname{Mod}(M)`.
* {forward}`TauCeti.MappingClassGroup.mk`: the quotient homomorphism from
  $`\operatorname{Diff}(M, \partial M)` to $`\operatorname{Mod}(M)`.
* {forward}`TauCeti.MappingClassGroup.lift`: a homomorphism out of
  $`\operatorname{Diff}(M, \partial M)` that is trivial on diffeomorphisms isotopic to the identity
  relative to $`\partial M` descends to $`\operatorname{Mod}(M)`.
* {forward}`TauCeti.MappingClassGroup.orientationPreserving` $`o`: the subgroup
  $`\operatorname{Mod}^+(M)`.
* {forward}`TauCeti.MappingClassGroup.toMappingClassGroupFull`: the forgetful homomorphism to the
  topological mapping class group {name}`TauCeti.MappingClassGroupFull` $`M`.

## Main results

* {forward}`TauCeti.MappingClassGroup.mk_surjective`: every mapping class has a representative.
* {forward}`TauCeti.MappingClassGroup.mk_eq_mk_iff`: two relative diffeomorphisms have the same
  class exactly when they are joined by a path in $`\operatorname{Diff}(M, \partial M)`.
* {forward}`TauCeti.MappingClassGroup.ker_mk`: the kernel of
  {forward (full := TauCeti.MappingClassGroup.mk)}`mk` is the path component of the identity.
* {forward}`TauCeti.MappingClassGroup.lift_mk`, {forward}`TauCeti.MappingClassGroup.hom_ext`: the
  universal property of {forward (full := TauCeti.MappingClassGroup.mk)}`mk`.
* {forward}`TauCeti.MappingClassGroup.mk_final_eq_one`: the final diffeomorphism of a diffeotopy
  fixing $`\partial M` pointwise at every time represents the trivial class.

## References

* B. Farb and D. Margalit, _A Primer on Mapping Class Groups_, Princeton University Press (2012),
  Section 2.1.
-/

public section

open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace TauCeti

variable [CompactSpace M] [T2Space M]

variable (I M) in
/-- The smooth mapping class group $`\operatorname{Mod}(M)` of a compact manifold {lean}`M`,
possibly with boundary: the group of isotopy classes of smooth diffeomorphisms fixing $`\partial M`
pointwise, an isotopy being a path in the relative diffeomorphism group
$`\operatorname{Diff}(M, \partial M)` with the weak Whitney topology. It is the quotient of
$`\operatorname{Diff}(M, \partial M)` by the path component of the identity. -/
def MappingClassGroup : Type _ :=
  RelativeDiff I M ∞ (I.boundary M) ⧸
    Subgroup.pathComponentOne (RelativeDiff I M ∞ (I.boundary M))

namespace MappingClassGroup

noncomputable instance : Group (MappingClassGroup I M) :=
  inferInstanceAs (Group (_ ⧸ Subgroup.pathComponentOne (RelativeDiff I M ∞ (I.boundary M))))

noncomputable instance : Inhabited (MappingClassGroup I M) := ⟨1⟩

variable (I M) in
/-- The quotient homomorphism sending a diffeomorphism fixing $`\partial M` pointwise to its mapping
class. -/
noncomputable def mk : RelativeDiff I M ∞ (I.boundary M) →* MappingClassGroup I M :=
  QuotientGroup.mk' _

/-- Every mapping class is the class of a diffeomorphism fixing $`\partial M` pointwise. -/
theorem mk_surjective : Function.Surjective (mk I M) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of the quotient map is the path component of the identity in
$`\operatorname{Diff}(M, \partial M)`. -/
@[simp]
theorem ker_mk : (mk I M).ker = Subgroup.pathComponentOne (RelativeDiff I M ∞ (I.boundary M)) :=
  QuotientGroup.ker_mk' _

/-- A diffeomorphism fixing $`\partial M` pointwise represents the trivial mapping class exactly
when it is isotopic to the identity relative to $`\partial M`. -/
theorem mk_eq_one_iff {f : RelativeDiff I M ∞ (I.boundary M)} : mk I M f = 1 ↔ Joined 1 f := by
  rw [← MonoidHom.mem_ker, ker_mk, ← SetLike.mem_coe, Subgroup.coe_pathComponentOne,
    mem_pathComponent_iff]

/-- Two diffeomorphisms fixing $`\partial M` pointwise have the same mapping class exactly when they
are isotopic relative to $`\partial M`. -/
theorem mk_eq_mk_iff {f g : RelativeDiff I M ∞ (I.boundary M)} :
    mk I M f = mk I M g ↔ Joined f g := by
  rw [← div_eq_one, ← map_div, mk_eq_one_iff, div_eq_mul_inv]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using (h.map (f := (· * g)) (by fun_prop)).symm
  · simpa using (h.map (f := (· * g⁻¹)) (by fun_prop)).symm

section Lift

variable {G : Type*} [Group G]

/-- A homomorphism out of $`\operatorname{Diff}(M, \partial M)` that is trivial on every
diffeomorphism isotopic to the identity relative to $`\partial M` descends to the mapping class
group. -/
noncomputable def lift (φ : RelativeDiff I M ∞ (I.boundary M) →* G)
    (hφ : ∀ f, Joined 1 f → φ f = 1) : MappingClassGroup I M →* G :=
  QuotientGroup.lift _ φ fun f hf => hφ f <| by
    rwa [← SetLike.mem_coe, Subgroup.coe_pathComponentOne, mem_pathComponent_iff] at hf

/-- The descended homomorphism sends the class of {lean}`f` to {lean}`φ f`. -/
@[simp]
theorem lift_mk (φ : RelativeDiff I M ∞ (I.boundary M) →* G) (hφ : ∀ f, Joined 1 f → φ f = 1)
    (f : RelativeDiff I M ∞ (I.boundary M)) : lift φ hφ (mk I M f) = φ f :=
  QuotientGroup.lift_mk' _ _ f

/-- The descended homomorphism composed with {name}`mk` is {lean}`φ`. -/
@[simp]
theorem lift_comp_mk (φ : RelativeDiff I M ∞ (I.boundary M) →* G)
    (hφ : ∀ f, Joined 1 f → φ f = 1) : (lift φ hφ).comp (mk I M) = φ :=
  MonoidHom.ext (lift_mk φ hφ)

/-- Two homomorphisms out of the mapping class group agreeing on every class {lean}`mk I M` $`f` are
equal. -/
@[ext]
theorem hom_ext {ψ ψ' : MappingClassGroup I M →* G}
    (h : ψ.comp (mk I M) = ψ'.comp (mk I M)) : ψ = ψ' :=
  QuotientGroup.monoidHom_ext _ h

/-- The descended homomorphism is the only one whose composite with {name}`mk` is {lean}`φ`. -/
theorem eq_lift_iff {φ : RelativeDiff I M ∞ (I.boundary M) →* G}
    {hφ : ∀ f, Joined 1 f → φ f = 1} {ψ : MappingClassGroup I M →* G} :
    ψ = lift φ hφ ↔ ψ.comp (mk I M) = φ :=
  ⟨fun h => h ▸ lift_comp_mk φ hφ, fun h => hom_ext (h.trans (lift_comp_mk φ hφ).symm)⟩

end Lift

/-- The final diffeomorphism of a diffeotopy fixing $`\partial M` pointwise at every time represents
the trivial mapping class. -/
theorem mk_final_eq_one (Φ : Diffeotopy I ∞ M)
    (hΦ : ∀ t x, x ∈ I.boundary M → Φ (t, x) = x) :
    mk I M ⟨Φ.final, Diffeomorph.mem_fixingSubgroup_of_forall fun x hx =>
      (Φ.final_apply x).trans (hΦ 1 x hx)⟩ = 1 :=
  mk_eq_one_iff.mpr (JoinedIn.joined_subtype ⟨Φ.toPath, fun t =>
    Diffeomorph.mem_fixingSubgroup_of_forall fun x hx =>
      (DFunLike.congr_fun (Φ.toPath_apply t) x).trans ((Φ.timeSlice_apply t x).trans (hΦ t x hx))⟩)

section Forget

variable (I M) in
/-- The forgetful homomorphism from the smooth mapping class group $`\operatorname{Mod}(M)` to the
topological mapping class group, sending the class of a diffeomorphism fixing $`\partial M`
pointwise to the isotopy class of its underlying homeomorphism. -/
noncomputable def toMappingClassGroupFull : MappingClassGroup I M →* MappingClassGroupFull M :=
  lift ((MappingClassGroupFull.mk M).comp (Diffeomorph.toHomeomorphHom.comp (Subgroup.subtype _)))
    fun f hf => MappingClassGroupFull.mk_eq_one_iff.2 <| by
      simpa [← Diffeomorph.toHomeomorphHom_apply] using
        (Diffeomorph.isotopic_of_joined (hf.map continuous_subtypeVal)).symm

/-- The forgetful homomorphism sends the class of {lean}`f` to the class of its underlying
homeomorphism. -/
@[simp]
theorem toMappingClassGroupFull_mk (f : RelativeDiff I M ∞ (I.boundary M)) :
    toMappingClassGroupFull I M (mk I M f) =
      MappingClassGroupFull.mk M (f : Diff I M ∞).toHomeomorph := by
  simp [toMappingClassGroupFull, Diffeomorph.toHomeomorphHom_apply]

end Forget

section Orientation

variable {ι : Type*} [Fintype ι]

/-- For an orientation {lean}`o` of {lean}`M`, the subgroup $`\operatorname{Mod}^+(M)` of mapping
classes of orientation-preserving diffeomorphisms fixing $`\partial M` pointwise. -/
noncomputable def orientationPreserving (o : Manifold.Orientation I M ι) :
    Subgroup (MappingClassGroup I M) :=
  (Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp) o).subgroupOf
    (fixingSubgroup (Diff I M ∞) (I.boundary M)) |>.map (mk I M)

/-- A mapping class lies in $`\operatorname{Mod}^+(M)` when it has an orientation-preserving
representative. -/
theorem mem_orientationPreserving_iff {o : Manifold.Orientation I M ι}
    {φ : MappingClassGroup I M} :
    φ ∈ orientationPreserving o ↔ ∃ f : RelativeDiff I M ∞ (I.boundary M),
      (∀ x, Manifold.Orientation.IsOrientationPreservingAt o o (f : Diff I M ∞) x) ∧
        mk I M f = φ := by
  simp [orientationPreserving, Subgroup.mem_subgroupOf]

/-- The class of an orientation-preserving diffeomorphism fixing $`\partial M` lies in
$`\operatorname{Mod}^+(M)`. -/
theorem mk_mem_orientationPreserving {o : Manifold.Orientation I M ι}
    {f : RelativeDiff I M ∞ (I.boundary M)}
    (hf : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o o (f : Diff I M ∞) x) :
    mk I M f ∈ orientationPreserving o :=
  mem_orientationPreserving_iff.mpr ⟨f, hf, rfl⟩

end Orientation

end MappingClassGroup

end TauCeti
