/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of the equivariant index along continuous homomorphisms

Let $`T`, a continuous intertwining map from $`\pi` to $`\rho`, be an equivariant Fredholm operator
between strongly continuous representations of a topological monoid $`G`, and let $`\varphi`, a map
from $`H` to $`G`, be a continuous homomorphism. Restricting both representations along $`\varphi`
makes $`T` an $`H`-equivariant Fredholm operator $`\operatorname{restrict}(T, \varphi)`, with the
same kernel and cokernel, on which $`H` acts through $`\varphi`. So the equivariant index is natural
in the group:

$`\operatorname{ind}_H(\operatorname{restrict}(T, \varphi)) = \operatorname{res}_\varphi(\operatorname{ind}_G(T))`

in the representation ring {name}`TauCeti.contRepRing` of 𝕜 and $`H`, where
{name}`TauCeti.contRepRingRes` is the restriction homomorphism of representation rings. No
injectivity of $`\varphi` is needed. For the inclusion of a closed subgroup this is restriction of
the equivariant index to a subgroup, and for the trivial homomorphism it is the forgetful map.

When $`G` acts trivially on both spaces, the kernel and cokernel are trivial representations, so the
equivariant index is the Fredholm index $`\dim \ker T - \dim \operatorname{coker} T` times the
trivial line. Combined with naturality, restricting the equivariant index along the trivial
homomorphism $`1` from $`H` to $`G` forgets the action: it gives the Fredholm index of $`T`, as a
virtual trivial representation of $`H`.

## Main statements

* {forward}`ContIntertwiningMap.contRepRingRes_equivariantIndex`: restricting the equivariant index
  along a continuous homomorphism gives the equivariant index of the restricted operator.
* {forward}`ContIntertwiningMap.equivariantIndex_eq_index_of_eq_trivial`: for trivial actions the
  equivariant index is the Fredholm index.
* {forward}`ContIntertwiningMap.contRepRingRes_one_equivariantIndex`: restricting along the trivial
  homomorphism forgets the action and gives the Fredholm index.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §4, for the functoriality of the equivariant index in the group.
* G. Segal, _Equivariant K-theory_, Publ. Math. IHÉS 34 (1968), §2, for the restriction
  homomorphisms of representation rings.
-/

public section

open ContRepresentation TauCeti

namespace ContIntertwiningMap

variable {𝕜 G H E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Monoid G]
  [TopologicalSpace G] [Monoid H] [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {π : ContRepresentation 𝕜 G E}
  {ρ : ContRepresentation 𝕜 G F} (T : π →ⁱL ρ) (hT : T.toContinuousLinearMap.IsFredholm)
  (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- *Restriction of the equivariant index.* For a continuous homomorphism {lean}`φ : H →ₜ* G`,
restricting the equivariant index of a {lean}`G`-equivariant Fredholm operator {lean}`T` along
{lean}`φ` gives the equivariant index of {lean}`T` viewed as an {lean}`H`-equivariant operator
through {lean}`φ`. The homomorphism need not be injective. -/
@[simp]
theorem contRepRingRes_equivariantIndex (φ : H →ₜ* G) :
    contRepRingRes 𝕜 φ (T.equivariantIndex hT hπ hρ) =
      (T.restrict φ.toMonoidHom).equivariantIndex (by rwa [restrict_toContinuousLinearMap])
        (fun v ↦ (hπ v).comp φ.continuous) (fun w ↦ (hρ w).comp φ.continuous) := by
  -- The restriction has the same underlying operator as `T`, so it is Fredholm by `hT` itself.
  have hT' : (T.restrict φ.toMonoidHom).toContinuousLinearMap.IsFredholm := hT
  have := hT.finite_ker
  have := hT'.finite_ker
  have := hT.isClosed_range
  have := hT'.isClosed_range
  have := hT.finite_coker
  have := hT'.finite_coker
  rw [equivariantIndex_def T, equivariantIndex_def (T.restrict φ.toMonoidHom), map_sub,
    contRepRingRes_of_ofContRepresentation, contRepRingRes_of_ofContRepresentation]
  -- The kernels and cokernels of `T` and of its restriction are the same spaces, with the same
  -- action of `H` through `φ`.
  congr 1
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (LinearEquiv.ofEq _ _ (by rw [restrict_toContinuousLinearMap])) (fun h v ↦ ?_) _ _)
    ext
    simp
  · refine SplitK0.of_congr (ContFDRep.ofContRepresentationIso
      (Submodule.quotEquivOfEq _ _ (by rw [restrict_toContinuousLinearMap])) (fun h w ↦ ?_) _ _)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp

/-- *For trivial actions the equivariant index is the Fredholm index*: when {lean}`G` acts trivially
on both spaces, $`\operatorname{ind}_G(T) = \dim \ker T - \dim \operatorname{coker} T` in the
representation ring, that is, the Fredholm index times the class of the trivial line. -/
theorem equivariantIndex_eq_index_of_eq_trivial (hπt : π = trivial 𝕜 G E)
    (hρt : ρ = trivial 𝕜 G F) :
    T.equivariantIndex hT hπ hρ = (T.toContinuousLinearMap.index : contRepRing 𝕜 G) := by
  subst hπt hρt
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  rw [equivariantIndex_def, ContinuousLinearMap.index_eq_finrank_sub,
    contRepRing_of_of_forall_apply_eq_self _ _ fun _ _ ↦ by ext; simp,
    contRepRing_of_of_forall_apply_eq_self _ _ fun _ w ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w; simp]
  norm_cast

/-- *The forgetful map.* Restricting the equivariant index along the trivial homomorphism
{lean}`1 : H →ₜ* G` forgets the action of {lean}`G`: it gives the Fredholm index of {lean}`T`, as a
virtual trivial representation of {lean}`H`, that is, the Fredholm index of {lean}`T` as an integer
multiple of the trivial line. -/
theorem contRepRingRes_one_equivariantIndex :
    contRepRingRes 𝕜 (1 : H →ₜ* G) (T.equivariantIndex hT hπ hρ) =
      (T.toContinuousLinearMap.index : contRepRing 𝕜 H) := by
  rw [contRepRingRes_equivariantIndex]
  exact equivariantIndex_eq_index_of_eq_trivial _ _ _ _
    (DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)
    (DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)

end ContIntertwiningMap
