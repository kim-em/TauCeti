/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ScalarQuotient
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting cohomology classes, with the obstruction detected by pullbacks

Let $`0 \longrightarrow M_1 \longrightarrow M_2 \longrightarrow M_3 \longrightarrow 0` be a short
exact sequence of sheaves of modules on a scheme $`X`. A class $`x \in H^n(X, M_3)` comes from
$`H^n(X, M_2)` exactly when its obstruction $`\delta x \in H^{n+1}(X, M_1)` vanishes. This file
records the following way of showing that it does. Suppose a family of morphisms
$`g_i : Y_i \longrightarrow X` is given, each with a morphism from the pullback of the sequence to a
short exact sequence on $`Y_i`, and suppose that these maps detect classes in $`H^{n+1}(X, M_1)`. If
the image of $`x` on every $`Y_i` lifts, then $`x` lifts
({forward}`TauCeti.AlgebraicGeometry.Scheme.Modules.mem_range_cohomologyMap_of_cohomologyPullback`).
The input is the compatibility of pullback with connecting maps,
{name}`AlgebraicGeometry.Scheme.Hom.cohomologyMap_cohomologyPullback_cohomologyδ`, which needs no
exactness of the pulled-back sequence.

The main case is the reduction $`M \longrightarrow M/fM` by a global function $`f`. On $`Y_i` the
sequence is compared with the reduction of $`g_i^* M` by $`g_i^\sharp f`
({name}`AlgebraicGeometry.Scheme.Modules.pullbackScalarQuotientKernelSequenceHom`). If the
obstruction group $`H^1(X, fM)`, the first cohomology of the kernel $`fM` of
$`M \longrightarrow M/fM`, is detected on the $`Y_i`, a global section of $`M/fM` lifts to $`M` as
soon as its image on every $`Y_i` lifts
({forward}`AlgebraicGeometry.Scheme.Modules.mem_range_app_top_cokernel_π_of_cohomologyPullback`), so
every global section lifts if the reduction is surjective on global sections of every $`g_i^* M`
({forward}`AlgebraicGeometry.Scheme.Modules.surjective_app_top_cokernel_π_of_cohomologyPullback`).

This has the shape of the deformation step in the proof of the theorem of the cube, which is not
formalized here. There $`X = U \times_k V \times_k \operatorname{Spec} A` for proper geometrically
integral schemes $`U` and $`V` over a field $`k` with rational points $`u_0`, $`v_0`, and an
Artinian local $`k`-algebra $`A` with residue field $`k`; $`f \in A` is nonzero and killed by the
maximal ideal, and the line bundle $`L` is trivial modulo $`f`. The obstruction lies in
$`H^1(X, fL)`. Because $`X` is flat over $`A` and $`fA \cong k`, the sheaf $`fL` is the restriction
of $`L` to the special fibre $`X_0 = U \times_k V`, which is trivial since $`f` lies in the maximal
ideal; so $`H^1(X, fL) \cong H^1(X_0, \mathcal{O}_{X_0})`. By the Künneth formula, which uses the
hypotheses on $`U` and $`V`, this is $`H^1(U, \mathcal{O}_U) \oplus H^1(V, \mathcal{O}_V)`, detected
by restriction to the faces $`\{u_0\} \times V` and $`U \times \{v_0\}`. If $`L` is also trivial on
the two faces, global functions on each face form $`A`, which reduces surjectively modulo $`f`, so
the lifting hypothesis holds there.

## References

* D. Mumford, _Abelian varieties_, §10, proof of the theorem of the cube.
* The Stacks Project, Lemma 0BF3 and Theorem 0BF4.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A class $`x \in H^n(X, M_3)` lifts to $`H^n(X, M_2)` along a short exact sequence {lean}`S` if
its images on a family of morphisms $`g_i : Y_i \longrightarrow X` lift along short exact sequences
$`S'_i` receiving morphisms $`\alpha_i` from the pullbacks of {lean}`S`, provided that the maps
$`H^{n+1}(X, M_1) \longrightarrow H^{n+1}(Y_i, S'_{i,1})`, with $`S'_{i,1}` the first object of
$`S'_i`, jointly detect zero. -/
theorem mem_range_cohomologyMap_of_cohomologyPullback {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ i, Y i ⟶ X)
    {S' : ∀ i, ShortComplex (Y i).Modules} (hS' : ∀ i, (S' i).ShortExact)
    (α : ∀ i, S.map (_root_.AlgebraicGeometry.Scheme.Modules.pullback (g i)) ⟶ S' i) (n : ℕ)
    (hinj : ∀ c : Cohomology S.X₁ (n + 1),
      (∀ i, cohomologyMap (α i).τ₁ (n + 1) ((g i).cohomologyPullback S.X₁ (n + 1) c) = 0) →
        c = 0)
    (x : Cohomology S.X₃ n)
    (hx : ∀ i, cohomologyMap (α i).τ₃ n ((g i).cohomologyPullback S.X₃ n x) ∈
      Set.range (cohomologyMap (S' i).g n)) :
    x ∈ Set.range (cohomologyMap S.g n) := by
  refine (exact_cohomologyMap_cohomologyδ hS n (n + 1) rfl x).1 (hinj _ fun i ↦ ?_)
  obtain ⟨y, hy⟩ := hx i
  rw [(g i).cohomologyMap_cohomologyPullback_cohomologyδ hS (hS' i) (α i), ← hy]
  exact (exact_cohomologyMap_cohomologyδ (hS' i) n (n + 1) rfl).apply_apply_eq_zero y

end TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Let {lean}`f` be a global function on {lean}`X` and $`g_i : Y_i \longrightarrow X` a family of
morphisms whose pullbacks jointly detect classes in $`H^1(X, fM)`, the first cohomology of the
kernel of $`M \longrightarrow M/fM`. A global section {lean}`s` of $`M/fM` lifts to {lean}`M` if,
for every $`i`, the image of {lean}`s` in $`g_i^* M / (g_i^\sharp f)` lifts to $`g_i^* M`. -/
theorem mem_range_app_top_cokernel_π_of_cohomologyPullback (M : X.Modules) (f : Γ(X, ⊤))
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ i, Y i ⟶ X)
    (hinj : ∀ c : Cohomology (kernel (cokernel.π (M.globalSectionsSmul f))) 1,
      (∀ i, cohomologyMap (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₁ 1
        ((g i).cohomologyPullback _ 1 c) = 0) → c = 0)
    (s : Γ(M.scalarQuotient f, ⊤))
    (hs : ∀ i, (M.pullbackScalarQuotientIso (g i) f).hom.app ⊤ ((g i).pullbackSections _ ⊤ s) ∈
      Set.range
        ((cokernel.π (((pullback (g i)).obj M).globalSectionsSmul ((g i).appTop f))).app ⊤)) :
    s ∈ Set.range ((cokernel.π (M.globalSectionsSmul f)).app ⊤) := by
  have hx (i : ι) : cohomologyMap (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₃ 0
      ((g i).cohomologyPullback _ 0 ((cohomologyZeroEquiv _).symm s)) ∈
        Set.range (cohomologyMap (cokernel.π (((pullback (g i)).obj M).globalSectionsSmul
          ((g i).appTop f))) 0) := by
    obtain ⟨t, ht⟩ := hs i
    refine ⟨(cohomologyZeroEquiv _).symm t, (cohomologyZeroEquiv _).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
    -- The pulled-back section lives over `gᵢ⁻¹ᵁ ⊤`, which is `⊤` only up to definitional
    -- unfolding, so the degree-zero comparisons are chained as terms instead of rewritten.
    refine ht.trans (Eq.trans ?_ (cohomologyZeroEquiv_cohomologyMap _ _).symm)
    rw [pullbackScalarQuotientKernelSequenceHom_τ₃]
    exact congrArg _ (((g i).cohomologyZeroEquiv_cohomologyPullback _ _).trans
      (congrArg _ (AddEquiv.apply_symm_apply _ s))).symm
  obtain ⟨y, hy⟩ := mem_range_cohomologyMap_of_cohomologyPullback
    (TauCeti.kernelSequence_shortExact _) g (fun _ ↦ TauCeti.kernelSequence_shortExact _)
    (fun i ↦ M.pullbackScalarQuotientKernelSequenceHom (g i) f) 0 hinj _ hx
  have hs := cohomologyZeroEquiv_cohomologyMap
    (ShortComplex.kernelSequence (cokernel.π (M.globalSectionsSmul f))).g y
  rw [hy] at hs
  exact ⟨cohomologyZeroEquiv _ y, (hs.symm.trans (AddEquiv.apply_symm_apply _ s))⟩

/-- Let {lean}`f` be a global function on {lean}`X` and $`g_i : Y_i \longrightarrow X` a family of
morphisms. If every global section of $`g_i^* M / (g_i^\sharp f)` lifts to $`g_i^* M`, and the
pullbacks jointly detect classes in $`H^1(X, fM)`, the first cohomology of the kernel of
$`M \longrightarrow M/fM`, then every global section of $`M/fM` lifts to {lean}`M`. -/
theorem surjective_app_top_cokernel_π_of_cohomologyPullback (M : X.Modules) (f : Γ(X, ⊤))
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ i, Y i ⟶ X)
    (hY : ∀ i, Function.Surjective
      ((cokernel.π (((pullback (g i)).obj M).globalSectionsSmul ((g i).appTop f))).app ⊤))
    (hinj : ∀ c : Cohomology (kernel (cokernel.π (M.globalSectionsSmul f))) 1,
      (∀ i, cohomologyMap (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₁ 1
        ((g i).cohomologyPullback _ 1 c) = 0) → c = 0) :
    Function.Surjective ((cokernel.π (M.globalSectionsSmul f)).app ⊤) :=
  fun s ↦ M.mem_range_app_top_cokernel_π_of_cohomologyPullback f g hinj s fun i ↦ hY i _

end AlgebraicGeometry.Scheme.Modules
