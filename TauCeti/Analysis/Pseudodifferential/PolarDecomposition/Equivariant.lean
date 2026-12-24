/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.PolarDecomposition
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the polar decomposition of a homogeneous symbol

Let a group $`G` act on the data of an elliptic homogeneous symbol $`a : V \to W` on $`X`, through
maps $`\rho g` of positions, maps $`\kappa g` of frequencies and unitary representations
$`\sigma_V`, $`\sigma_W` of the fibres. If $`a` is equivariant,

$`a(\rho(g, x), \kappa(g, \xi)) \circ \sigma_V(g) = \sigma_W(g) \circ a(x, \xi)`,

then so is its polar factor $`U`
({forward (full := TauCeti.HomogeneousSymbol.coefficient_polarFactor_comp_of_isUnitary)}`HomogeneousSymbol.coefficient_polarFactor_comp_of_isUnitary`),
and, when $`\kappa` preserves norms, so is its normalization $`\|\xi\|^m U`
({forward (full := TauCeti.HomogeneousSymbol.coefficient_normalize_comp_of_isUnitary)}`HomogeneousSymbol.coefficient_normalize_comp_of_isUnitary`),
as is every point $`(1 - s) a + s \|\xi\|^m U` of the straight line from $`a` to its normalization
({forward (full := TauCeti.HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_isUnitary)}`HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_isUnitary`).
These are the group forms of the pointwise statements
{name (full := TauCeti.HomogeneousSymbol.coefficient_polarFactor_comp_of_mem_unitary)}`HomogeneousSymbol.coefficient_polarFactor_comp_of_mem_unitary`,
{name (full := TauCeti.HomogeneousSymbol.coefficient_normalize_comp_of_mem_unitary)}`HomogeneousSymbol.coefficient_normalize_comp_of_mem_unitary`
and
{name (full := TauCeti.HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_mem_unitary)}`HomogeneousSymbol.coefficient_lineMap_normalize_comp_of_mem_unitary`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §9 (the product of two equivariant elliptic operators).
-/

public section

namespace TauCeti

namespace HomogeneousSymbol

variable {G : Type*} [Group G] {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {m : ℝ} {ρ : ContRepresentation ℝ G X} {σV : ContRepresentation ℂ G V}
  {σW : ContRepresentation ℂ G W}

/-- *The polar factor of an equivariant elliptic symbol is equivariant*, for a group {lean}`G`
acting on positions by {lean}`ρ`, on frequencies by {lean}`κ` and on the fibres by unitary
representations {lean}`σV`, {lean}`σW`. -/
theorem coefficient_polarFactor_comp_of_isUnitary [NormedSpace ℝ E]
    {κ : ContRepresentation ℝ G E} {a : HomogeneousSymbol X E V W m} (ha : a.IsElliptic)
    (hσV : σV.IsUnitary) (hσW : σW.IsUnitary)
    (h : ∀ g x ξ, a.coefficient (ρ g x, κ g ξ) ∘L σV g = σW g ∘L a.coefficient (x, ξ))
    (g : G) (x : X) (ξ : E) :
    (a.polarFactor ha).coefficient (ρ g x, κ g ξ) ∘L σV g =
      σW g ∘L (a.polarFactor ha).coefficient (x, ξ) :=
  a.coefficient_polarFactor_comp_of_mem_unitary ha (hσV.mem_unitary g) (hσW.mem_unitary g)
    (h g x ξ)

/-- *The normalization of an equivariant elliptic symbol is equivariant*, for a group {lean}`G`
acting on positions by {lean}`ρ`, on frequencies by norm-preserving maps {lean}`κ` and on the fibres
by unitary representations {lean}`σV`, {lean}`σW`. -/
theorem coefficient_normalize_comp_of_isUnitary [InnerProductSpace ℝ E]
    {κ : ContRepresentation ℝ G E} {a : HomogeneousSymbol X E V W m} (ha : a.IsElliptic)
    (hκ : ∀ g ξ, ‖κ g ξ‖ = ‖ξ‖) (hσV : σV.IsUnitary) (hσW : σW.IsUnitary)
    (h : ∀ g x ξ, a.coefficient (ρ g x, κ g ξ) ∘L σV g = σW g ∘L a.coefficient (x, ξ))
    (g : G) (x : X) (ξ : E) :
    (a.normalize ha).coefficient (ρ g x, κ g ξ) ∘L σV g =
      σW g ∘L (a.normalize ha).coefficient (x, ξ) :=
  a.coefficient_normalize_comp_of_mem_unitary ha (hσV.mem_unitary g) (hσW.mem_unitary g)
    (hκ g ξ) (h g x ξ)

/-- *The straight line to the normalization of an equivariant elliptic symbol is equivariant*: for
every {lean}`s`, so is $`(1 - s) a + s \|\xi\|^m U`, for a group {lean}`G` acting on positions by
{lean}`ρ`, on frequencies by norm-preserving maps {lean}`κ` and on the fibres by unitary
representations {lean}`σV`, {lean}`σW`. -/
theorem coefficient_lineMap_normalize_comp_of_isUnitary [InnerProductSpace ℝ E]
    {κ : ContRepresentation ℝ G E} {a : HomogeneousSymbol X E V W m} (ha : a.IsElliptic)
    (hκ : ∀ g ξ, ‖κ g ξ‖ = ‖ξ‖) (hσV : σV.IsUnitary) (hσW : σW.IsUnitary)
    (h : ∀ g x ξ, a.coefficient (ρ g x, κ g ξ) ∘L σV g = σW g ∘L a.coefficient (x, ξ))
    (s : ℝ) (g : G) (x : X) (ξ : E) :
    (AffineMap.lineMap a (a.normalize ha) s).coefficient (ρ g x, κ g ξ) ∘L σV g =
      σW g ∘L (AffineMap.lineMap a (a.normalize ha) s).coefficient (x, ξ) :=
  a.coefficient_lineMap_normalize_comp_of_mem_unitary ha (hσV.mem_unitary g) (hσW.mem_unitary g)
    (hκ g ξ) (h g x ξ) s

end HomogeneousSymbol

end TauCeti
