/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Operator.Mixed
public import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicity of the Neumann eigenvalue $`0`

Let $`\Omega \subseteq \mathbb{R}^n` be open and let $`-\Delta_\emptyset` be the mixed Laplacian
with no Dirichlet part ({name}`TauCeti.PDE.mixedOperator` for the identity coefficient and
$`\Gamma = \emptyset`), the self-adjoint realization on $`L^2(\Omega)` of $`-\Delta` with the
natural boundary condition $`\partial_\nu u = 0`. Its eigenspace for the eigenvalue $`0` is its
kernel, the values of the $`u \in H^1_\emptyset(\Omega)` with vanishing weak gradient
({name}`TauCeti.PDE.mem_ker_mixedOperator_laplacian_iff`).

When $`H^1_\emptyset(\Omega) = H^1(\Omega)`, as on a bounded Lipschitz domain, this kernel is the
image under the value map of the kernel of the weak gradient on $`H^1(\Omega)`
({forward}`TauCeti.PDE.ker_mixedOperator_laplacian_empty`). The value map is injective, and on a
domain of finite measure with finitely many connected components the kernel of the weak gradient
consists of the functions constant on each component ({name}`TauCeti.W1p.finrank_ker_gradient`). So
the eigenvalue $`0` of the Neumann Laplacian has multiplicity the number of connected components of
$`\Omega` ({forward}`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty`), and it is simple when
$`\Omega` is connected ({forward}`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty_eq_one`). A
bounded Lipschitz domain has finitely many components
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.ConnectedComponents")}`Set.IsLipschitzDomain.finite_connectedComponents_of_isBounded`).

The kernel of $`-\Delta_\emptyset` is also the eigenspace for the eigenvalue $`1` of the resolvent
$`(-\Delta_\emptyset + 1)^{-1}`, the solution operator of the Neumann problem $`-\Delta u + u = f`
({name}`TauCeti.PDE.eigenspace_mixedSolutionOperator_laplacian_one`). On a bounded connected open
set, with no regularity of its boundary, this eigenspace consists of the constants
({forward}`TauCeti.PDE.mem_eigenspace_mixedSolutionOperator_laplacian_empty_one_iff`): constants lie
in $`H^1_\emptyset(\Omega)` on a bounded set, and a function with vanishing gradient on a connected
set is constant.

Finite measure is needed: on $`\Omega = \mathbb{R}^n`, where $`H^1_\emptyset(\Omega) = H^1(\Omega)`
and $`\Omega` is connected, a function with vanishing gradient is constant, and the only
square-integrable constant is $`0`.

## Main declarations

* {forward}`TauCeti.PDE.ker_mixedOperator_laplacian_empty`: when
  $`H^1_\emptyset(\Omega) = H^1(\Omega)`, the kernel of $`-\Delta_\emptyset` is the space of values
  of the $`u \in H^1(\Omega)` with $`\nabla u = 0`.
* {forward}`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty`: the multiplicity of the
  eigenvalue $`0` of $`-\Delta_\emptyset` is the number of connected components of $`\Omega`.
* {forward}`TauCeti.PDE.finrank_ker_mixedOperator_laplacian_empty_eq_one`: for connected $`\Omega`
  the eigenvalue $`0` is simple.
* {forward}`TauCeti.PDE.mem_eigenspace_mixedSolutionOperator_laplacian_empty_one_iff`: on a bounded
  connected $`\Omega`, the eigenspace of the Neumann resolvent $`(-\Delta_\emptyset + 1)^{-1}` for
  its eigenvalue $`1` consists of the constants.

## References

* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1 (natural
  boundary conditions and the eigenvalue $`0` of the Neumann problem).
* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.24 and Problem 47 (the Neumann problem and its kernel).
-/

public section

namespace TauCeti

namespace PDE

open MeasureTheory Module TopologicalSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- *The kernel of the Neumann Laplacian.* When $`H^1_\emptyset(\Omega) = H^1(\Omega)`, the kernel
of the mixed Laplacian $`-\Delta_\emptyset` is the image under the value map
$`H^1(\Omega) \to L^2(\Omega)` of the kernel of the weak gradient: it consists of the values of the
$`u \in H^1(\Omega)` with $`\nabla u = 0`. -/
theorem ker_mixedOperator_laplacian_empty (htop : w1pVanishingOnSubmodule mu Omega 2 ∅ = ⊤) :
    (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) ∅).ker =
      (LinearMap.ker (W1p.gradient : W1p mu Omega 2 →L[ℝ] _).toLinearMap).map
        (W1p.value : W1p mu Omega 2 →L[ℝ] _).toLinearMap := by
  have hval : (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := ∅)).toLinearMap =
      (W1p.value : W1p mu Omega 2 →L[ℝ] _).toLinearMap ∘ₗ (W1pVanishingOn mu Omega 2 ∅).subtype :=
    LinearMap.ext fun u ↦ by simp
  rw [ker_mixedOperator_laplacian_eq_map (Set.empty_disjoint _), hval, Submodule.map_comp]
  congr 1
  -- Every `u ∈ H¹(Ω)` lies in `H¹_∅(Ω)`.
  rw [Submodule.map_comap_subtype, inf_eq_right.2]
  intro u _
  rw [ClosedSubmodule.mem_toSubmodule_iff, htop]
  exact ClosedSubmodule.mem_top

/-- *The multiplicity of the Neumann eigenvalue $`0` is the number of components.* Let $`\Omega` be
an open set of finite measure with finitely many connected components, on which
$`H^1_\emptyset(\Omega) = H^1(\Omega)`, as on a bounded Lipschitz domain. Then the kernel of the
mixed Laplacian $`-\Delta_\emptyset`, its eigenspace for the eigenvalue $`0`, has dimension the
number of connected components of $`\Omega`. -/
theorem finrank_ker_mixedOperator_laplacian_empty
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    [Finite (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι)))]
    (htop : w1pVanishingOnSubmodule mu Omega 2 ∅ = ⊤) :
    finrank ℝ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) ∅).ker =
      Nat.card (ConnectedComponents (Omega : Set (EuclideanSpace ℝ ι))) := by
  rw [ker_mixedOperator_laplacian_empty htop, W1p.finrank_map_value_ker_gradient]

/-- *The Neumann eigenvalue $`0` is simple on a connected domain.* Let $`\Omega` be a nonempty
preconnected open set of finite measure on which $`H^1_\emptyset(\Omega) = H^1(\Omega)`, as on a
bounded connected Lipschitz domain. Then the kernel of the mixed Laplacian $`-\Delta_\emptyset` is
one-dimensional: the eigenvalue $`0` of $`-\Delta_\emptyset` is simple. -/
theorem finrank_ker_mixedOperator_laplacian_empty_eq_one
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    (htop : w1pVanishingOnSubmodule mu Omega 2 ∅ = ⊤)
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hne : (Omega : Set (EuclideanSpace ℝ ι)).Nonempty) :
    finrank ℝ (mixedOperator (memLp_energyIntegrand_const_zero_zero (mu := mu) (Omega := Omega)
        (1 : Matrix ι ι ℝ)) ∅).ker = 1 := by
  have : PreconnectedSpace (Omega : Set (EuclideanSpace ℝ ι)) := Subtype.preconnectedSpace hconn
  have : Nonempty (Omega : Set (EuclideanSpace ℝ ι)) := hne.to_subtype
  rw [finrank_ker_mixedOperator_laplacian_empty htop, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

/-- *The eigenspace of the Neumann resolvent for the eigenvalue $`1` consists of the constants.* On
a bounded preconnected open set $`\Omega`, the resolvent $`S = (-\Delta_\emptyset + 1)^{-1}`, the
solution operator of $`-\Delta u + u = f` with no Dirichlet part, has $`S f = f` exactly when
{lean}`f` is a constant. -/
theorem mem_eigenspace_mixedSolutionOperator_laplacian_empty_one_iff
    [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hB : IsCoercive (mixedForm (memLp_energyIntegrand_const_zero_zero (mu := mu)
      (Omega := Omega) (1 : Matrix ι ι ℝ)) ∅ 1)) {f : Lp ℝ 2 (mu.restrict Omega)} :
    f ∈ Module.End.eigenspace (mixedSolutionOperator _ ∅ hB :
        Lp ℝ 2 (mu.restrict Omega) →ₗ[ℝ] Lp ℝ 2 (mu.restrict Omega)) 1 ↔
      ∃ c : ℝ, f = Lp.const 2 (mu.restrict Omega) c := by
  rw [eigenspace_mixedSolutionOperator_laplacian_one (Set.empty_disjoint _),
    mem_ker_mixedOperator_laplacian_iff (Set.empty_disjoint _)]
  constructor
  · rintro ⟨u, rfl, hgrad⟩
    obtain ⟨c, hc⟩ := W1p.exists_eq_const_of_gradient_eq_zero hconn hgrad
    exact ⟨c, by rw [hc, W1p.value_const]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨W1p.const c, W1p.const_mem_w1pVanishingOnSubmodule_empty ENNReal.ofNat_ne_top hb c⟩,
      W1p.value_const c, W1p.gradient_const c⟩

end PDE

end TauCeti
