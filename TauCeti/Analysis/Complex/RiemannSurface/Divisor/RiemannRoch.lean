/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Topology.Sheaves.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Riemann–Roch for divisor sheaves

Let $`X` be a compact connected Riemann surface. Its _analytic genus_ is
$`g_{\mathrm{an}} = \dim H^1(X, \mathcal{O})`, the dimension of the first Čech cohomology of the
holomorphic structure sheaf. For a divisor $`D`, write $`h^0(D)` and $`h^1(D)` for the dimensions of
the global sections and of the first Čech cohomology of the divisor sheaf $`\mathcal{O}(D)`.

When $`X` is Hausdorff, $`H^1(X, \mathcal{O})` is finite-dimensional
({name}`TauCeti.RiemannSurface.finiteDimensional_cechCohomology_one_holomorphicStructureSheafModules`),
hence so is $`H^1(X, \mathcal{O}(D))` for every divisor $`D`, because finiteness is unchanged by a
point twist ({name}`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one`). This file
proves:

* *Riemann–Roch for divisor sheaves*: $`h^0(D) - h^1(D) = \deg D + 1 - g_{\mathrm{an}}`
  ({forward (full := TauCeti.RiemannSurface.finrank_divisorSheaf_euler_characteristic)}`finrank_divisorSheaf_euler_characteristic`).
  The proof is induction over the point twists $`\mathcal{O}(D) \to \mathcal{O}(D + x)`, each of
  which raises $`h^0 - h^1` by one, starting from $`h^0(0) = 1` (holomorphic functions on $`X` are
  constant) and $`h^1(0) = g_{\mathrm{an}}`;
* the lower bound $`\deg D + 1 - g_{\mathrm{an}} \le h^0(D)`;
* *the degree is an invariant of the divisor sheaf*: divisors $`D` and $`E` with
  $`\mathcal{O}(D) \cong \mathcal{O}(E)`, as sheaves of complex vector spaces, have the same degree
  ({forward (full := TauCeti.RiemannSurface.degree_eq_of_divisorSheaf_iso)}`degree_eq_of_divisorSheaf_iso`),
  since $`h^0` and $`h^1` are;
* *a finite map to the sphere* (Forster §16): a divisor $`D` with $`g_{\mathrm{an}} < \deg D` has
  two independent global sections, so a non-constant meromorphic function with order at least $`-D`
  everywhere, which is a finite holomorphic map $`X \to \mathbb{P}^1`
  ({forward (full := TauCeti.RiemannSurface.exists_finiteHolomorphicMap_of_analyticGenus_lt_degree)}`exists_finiteHolomorphicMap_of_analyticGenus_lt_degree`).
  For $`D = (g_{\mathrm{an}} + 1) \cdot x` its degree is at most $`g_{\mathrm{an}} + 1`
  ({forward (full := TauCeti.RiemannSurface.exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one)}`exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one`),
  and in analytic genus zero it is $`1`
  ({forward (full := TauCeti.RiemannSurface.exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero)}`exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero`).

Combined with the vanishing $`h^0(D) = 0` for $`\deg D < 0`
({name (full := TauCeti.RiemannSurface.finrank_divisorSheaf_eq_zero_of_degree_neg)}`finrank_divisorSheaf_eq_zero_of_degree_neg`,
which needs no finiteness hypothesis), Riemann–Roch computes
$`h^1(D) = g_{\mathrm{an}} - 1 - \deg D` for divisors of negative degree.

Along the staircase $`D, D + [x], D + 2[x], \ldots` the numbers $`h^1(D + k[x])` decrease
({name (full := TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_le_of_le)}`finrank_divisorCechCohomology_one_le_of_le`),
so they are eventually constant, and from then on Riemann–Roch forces $`h^0` to rise by exactly one
at every step. No Serre duality or vanishing theorem for $`h^1` is needed for this.

## Main declarations

* {forward}`TauCeti.RiemannSurface.analyticGenus`: the analytic genus $`\dim H^1(X, \mathcal{O})`;
* {forward}`TauCeti.RiemannSurface.analyticGenus_eq_finrank_divisorCechCohomology`: it is also the
  dimension of $`H^1(X, \mathcal{O}(0))`;
* {forward}`TauCeti.RiemannSurface.finrank_divisorSheaf_euler_characteristic`: Riemann–Roch for
  divisor sheaves;
* {forward}`TauCeti.RiemannSurface.degree_eq_of_divisorSheaf_iso`: isomorphic divisor sheaves have
  divisors of the same degree;
* {forward}`TauCeti.RiemannSurface.finrank_divisorCechCohomology_one_of_degree_neg`:
  $`h^1(D) = g_{\mathrm{an}} - 1 - \deg D` if $`\deg D < 0`;
* {forward}`TauCeti.RiemannSurface.eventually_finrank_divisorSheaf_add_nsmul_ofPoint_succ`: for all
  large $`k`, $`h^0(D + (k + 1)[x]) = h^0(D + k[x]) + 1`;
* {forward}`TauCeti.RiemannSurface.exists_meromorphicFunction_notMem_range_algebraMap`: a
  nonconstant meromorphic function;
* {forward}`TauCeti.RiemannSurface.exists_finiteHolomorphicMap_of_analyticGenus_lt_degree` and
  {forward}`TauCeti.RiemannSurface.exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one`:
  finite holomorphic maps to $`\mathbb{P}^1` from Riemann–Roch.

## References

* O. Forster, _Lectures on Riemann Surfaces_, GTM 81, §16 (Theorem 16.9 and its proof).
-/

public noncomputable section

open CategoryTheory Filter Opposite TopologicalSpace
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type}

variable [TopologicalSpace X] [ChartedSpace ℂ X]

variable (X) in
/-- The *analytic genus* $`g_{\mathrm{an}} = \dim H^1(X, \mathcal{O})` of a Riemann surface: the
dimension of the first Čech cohomology of its holomorphic structure sheaf. This is a
{name}`Module.finrank`, so it is $`0` when the cohomology is infinite-dimensional, which does not
happen on a compact Hausdorff Riemann surface. -/
def analyticGenus : ℕ :=
  Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
    (holomorphicStructureSheafModules 𝓘(ℂ) X).obj)

/-- The analytic genus is the dimension of the first Čech cohomology of the holomorphic structure
sheaf. -/
theorem analyticGenus_def :
    analyticGenus X = Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) :=
  (rfl)

/-- The analytic genus is the dimension of the first cohomology of the divisor sheaf
$`\mathcal{O}(0)`. -/
theorem analyticGenus_eq_finrank_divisorCechCohomology :
    analyticGenus X = Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor X) 1) :=
  (divisorCechCohomologyZeroIso X 1).toLinearEquiv.finrank_eq.symm

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- *Riemann–Roch for divisor sheaves.* On a compact connected Riemann surface,
every divisor {lean}`D` satisfies
$`h^0(D) - h^1(D) = \deg D + 1 - g_{\mathrm{an}}`. -/
theorem finrank_divisorSheaf_euler_characteristic (D : WeilDivisor X) :
    (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) =
      WeilDivisor.degree D + 1 - analyticGenus X := by
  refine WeilDivisor.induction_add_ofPoint (P := fun D : WeilDivisor X ↦
    (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology D 1) =
      WeilDivisor.degree D + 1 - analyticGenus X) ?_ (fun D x ↦ ?_) D
  · rw [finrank_divisorSheaf_zero, analyticGenus_eq_finrank_divisorCechCohomology]
    simp
  · rw [finrank_pointTwist_euler_characteristic, map_add, WeilDivisor.degree_ofPoint]
    constructor <;> intro h <;> linarith

/-- Riemann–Roch gives a lower bound for the dimension of the global sections of $`\mathcal{O}(D)`:
$`\deg D + 1 - g_{\mathrm{an}} \le h^0(D)`. -/
theorem degree_add_one_sub_analyticGenus_le_finrank_divisorSheaf (D : WeilDivisor X) :
    WeilDivisor.degree D + 1 - analyticGenus X ≤
      (Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) : ℤ) := by
  rw [← finrank_divisorSheaf_euler_characteristic]
  omega

/-- *The degree is an invariant of the divisor sheaf.* On a compact connected Riemann surface,
two divisors whose divisor sheaves are isomorphic as sheaves of complex vector spaces have the same
degree, $`\deg D = h^0(D) - h^1(D) - 1 + g_{\mathrm{an}}`. -/
theorem degree_eq_of_divisorSheaf_iso {D E : WeilDivisor X} (e : divisorSheaf D ≅ divisorSheaf E) :
    WeilDivisor.degree D = WeilDivisor.degree E := by
  have hD := finrank_divisorSheaf_euler_characteristic D
  have hE := finrank_divisorSheaf_euler_characteristic E
  rw [Topology.finrank_obj_top_eq_of_iso e, Topology.finrank_cechCohomology_eq_of_iso e] at hD
  linarith

/-- For a divisor of negative degree, Riemann–Roch computes the first cohomology alone:
$`h^1(D) = g_{\mathrm{an}} - 1 - \deg D`. -/
theorem finrank_divisorCechCohomology_one_of_degree_neg {D : WeilDivisor X}
    (hD : WeilDivisor.degree D < 0) :
    (Module.finrank ℂ (divisorCechCohomology D 1) : ℤ) =
      analyticGenus X - 1 - WeilDivisor.degree D := by
  have h := finrank_divisorSheaf_euler_characteristic D
  rw [finrank_divisorSheaf_eq_zero_of_degree_neg hD] at h
  omega

/-- *The Riemann–Roch staircase.* On a compact connected Riemann surface,
adding a point {lean}`x` again and again to a divisor {lean}`D` eventually
raises $`h^0` by exactly one at every step: $`h^0(D + (k + 1)[x]) = h^0(D + k[x]) + 1` for all
large $`k`. -/
theorem eventually_finrank_divisorSheaf_add_nsmul_ofPoint_succ (D : WeilDivisor X) (x : X) :
    ∀ᶠ k : ℕ in atTop,
      Module.finrank ℂ ((divisorSheaf (D + (k + 1) • WeilDivisor.ofPoint x)).obj.obj (op ⊤)) =
        Module.finrank ℂ ((divisorSheaf (D + k • WeilDivisor.ofPoint x)).obj.obj (op ⊤)) + 1 := by
  -- `h¹(D + k[x])` is a decreasing sequence of natural numbers, so it is constant from any index
  -- at which it attains its minimum.
  let a (k : ℕ) : ℕ := Module.finrank ℂ (divisorCechCohomology (D + k • WeilDivisor.ofPoint x) 1)
  have ha : Antitone a := fun k l hkl ↦ finrank_divisorCechCohomology_one_le_of_le
    (add_le_add_right (nsmul_le_nsmul_left (WeilDivisor.ofPoint_nonneg x) hkl) D)
  refine eventually_atTop.2 ⟨Function.argmin a, fun k hk ↦ ?_⟩
  have h₁ : a (k + 1) = a k :=
    (ha k.le_succ).antisymm ((ha hk).trans (Function.argmin_le a (k + 1)))
  have hχ := finrank_pointTwist_euler_characteristic (D + k • WeilDivisor.ofPoint x) x
  rw [add_assoc, ← succ_nsmul] at hχ
  simp only [a] at h₁
  omega

/-- *A finite map to the sphere from Riemann–Roch.* On a compact connected Riemann surface, every
divisor {lean}`D` with $`g_{\mathrm{an}} < \deg D` admits a finite holomorphic map
$`F : X \to \mathbb{P}^1` whose affine part has meromorphic order at least $`-D(x)` at every point
$`x`. -/
theorem exists_finiteHolomorphicMap_of_analyticGenus_lt_degree {D : WeilDivisor X}
    (hD : (analyticGenus X : ℤ) < WeilDivisor.degree D) :
    ∃ F : FiniteHolomorphicMap X (OnePoint ℂ),
      ∀ x, ((-D x : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (fun y ↦ OnePoint.affineChart (F y)) x := by
  refine exists_finiteHolomorphicMap_of_one_lt_finrank_divisorSections D ?_
  have h := degree_add_one_sub_analyticGenus_le_finrank_divisorSheaf D
  rw [(divisorSheafSectionsEquiv D ⊤).finrank_eq] at h
  omega

variable (X) in
/-- *Nonconstant meromorphic functions exist.* A compact connected Riemann surface carries a
meromorphic function which is not constant: by Riemann–Roch the divisor
$`(g_{\mathrm{an}} + 1) \cdot x` has two independent global sections. -/
theorem exists_meromorphicFunction_notMem_range_algebraMap :
    ∃ f : MeromorphicFunction X, f ∉ Set.range (algebraMap ℂ (MeromorphicFunction X)) := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X)
  have hdeg : WeilDivisor.degree ((analyticGenus X + 1) • WeilDivisor.ofPoint x) =
      analyticGenus X + 1 := by
    simp [map_nsmul, WeilDivisor.degree_ofPoint]
  have h := degree_add_one_sub_analyticGenus_le_finrank_divisorSheaf
    ((analyticGenus X + 1) • WeilDivisor.ofPoint x)
  rw [(divisorSheafSectionsEquiv _ ⊤).finrank_eq] at h
  obtain ⟨s, hs⟩ := divisorSections.exists_toMeromorphic_notMem_range_algebraMap
    ((analyticGenus X + 1) • WeilDivisor.ofPoint x) (by omega)
  exact ⟨_, hs⟩

/-- A compact connected Riemann surface admits a finite
holomorphic map to $`\mathbb{P}^1` of degree at most $`g_{\mathrm{an}} + 1`. -/
theorem exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one :
    ∃ F : FiniteHolomorphicMap X (OnePoint ℂ), degree F ≤ analyticGenus X + 1 := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X)
  have hdeg : WeilDivisor.degree ((analyticGenus X + 1) • WeilDivisor.ofPoint x) =
      analyticGenus X + 1 := by
    simp [map_nsmul, WeilDivisor.degree_ofPoint]
  obtain ⟨F, hF⟩ := exists_finiteHolomorphicMap_of_analyticGenus_lt_degree
    (D := (analyticGenus X + 1) • WeilDivisor.ofPoint x) (by omega)
  refine ⟨F, ?_⟩
  have := F.degree_le_degree_of_neg_le_meromorphicOrderAt
    (nsmul_nonneg (WeilDivisor.ofPoint_nonneg x) _) hF
  rw [hdeg] at this
  omega

/-- A compact connected Riemann surface with analytic genus $`0`
admits a finite holomorphic map to $`\mathbb{P}^1` of degree $`1`. -/
theorem exists_finiteHolomorphicMap_degree_eq_one_of_analyticGenus_eq_zero
    (h : analyticGenus X = 0) : ∃ F : FiniteHolomorphicMap X (OnePoint ℂ), degree F = 1 := by
  obtain ⟨F, hF⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := X)
  have := degree_pos F
  exact ⟨F, by omega⟩

end TauCeti.RiemannSurface
