/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly
public import TauCeti.LinearAlgebra.Matrix.Charpoly.AevalZariski
import TauCeti.Algebra.Polynomial.Semiconj
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius identities: characteristic polynomials annihilating a second representation

Let $`F` be a number field, $`G_F` its absolute Galois group, and $`\rho`, $`s` continuous
representations of $`G_F` on finite free modules $`M`, $`N` with their module topologies over a
Hausdorff topological commutative ring $`A` (for instance an algebraic closure of $`\mathbb{Q}_p`
with its $`p`-adic topology). Write $`P_{\rho}(g) = \det(X - \rho(g))`. This file proves the
_Frobenius identities_ of Boxer–Calegari–Gee–Pilloni (§4.11): if
$`P_{\rho}(\operatorname{Frob}_v)(s(\operatorname{Frob}_v)) = 0` for the places $`v` of a set $`Pl`
of Dirichlet density one at which both representations are unramified, then $`P_{\rho}(g)(s(g)) = 0`
for every $`g \in G_F`.

The condition at $`v` is well defined: at a place where both are unramified, any two Frobenius lifts
$`\Phi`, $`\Phi'` above $`v` satisfy $`\Phi' = \iota \tau \Phi \tau^{-1}` with $`\iota` in an
inertia group killed by $`\rho` and $`s`, so $`P_{\rho}(\Phi') = P_{\rho}(\Phi)` and $`s(\Phi')` is
$`s(\Phi)` conjugated by $`s(\tau)`
({forward}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_mem_frobeniusSet`). The Frobenius lifts
above $`Pl` are dense in $`G_F` ({name}`TauCeti.GaloisRep.dense_frobeniusSet`) and
$`g \mapsto P_{\rho}(g)(s(g))` is continuous
({name}`TauCeti.ContinuousRep.continuous_toMatrix_aeval_charpoly`), so its vanishing propagates from
the Frobenius lifts to $`G_F` ({name}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_dense`).

Over a field, the entries of $`P_A(B)` are polynomials in the entries of $`A` and $`B`, so the
identity then also holds on the Zariski closure of the image $`(\rho, s)(G_F)` in any bases
({forward}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobenius_of_mem_zariskiClosure`).

## Main results

* {forward}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobeniusSet`: vanishing at every
  Frobenius lift above a set of places of density one gives vanishing on $`G_F`.
* {forward}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobenius`: the same from unramifiedness
  on $`Pl` and vanishing at one Frobenius lift above each place of $`Pl`.
* {forward}`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobenius_of_mem_zariskiClosure`: over a
  field $`K`, the identity $`P_A(B) = 0` holds on the Zariski closure, for equations over a subfield
  $`k`, of the image $`\{([\rho(g)], [s(g)]) : g \in G_F\}` in bases $`bM`, $`bN`.

## References

* G. Boxer, F. Calegari, T. Gee and V. Pilloni, _Modularity theorems for abelian surfaces_,
  §4.11, pp. 109–110.
-/

public section

open NumberField IsDedekindDomain Polynomial

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F]

section Spread

variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [Module.Free A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
  {s : ContinuousRep (Field.absoluteGaloisGroup F) A N}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- *The Frobenius identity at an unramified place is well defined.* If {lean}`ρ` and {lean}`s` are
unramified at every place of {lean}`Pl` and $`P_{\rho}(\Phi)(s(\Phi)) = 0` for one Frobenius lift
$`\Phi` above each place of {lean}`Pl`, then $`P_{\rho}(\Phi')(s(\Phi')) = 0` for every Frobenius
lift {lean}`Φ'` above a place of {lean}`Pl`. -/
theorem aeval_charpoly_eq_zero_of_mem_frobeniusSet
    (hρ : ∀ v ∈ Pl, ρ.IsUnramifiedAt v) (hs : ∀ v ∈ Pl, s.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        aeval (s Φ) (ρ Φ).charpoly = 0)
    {Φ' : Field.absoluteGaloisGroup F} (hΦ' : Φ' ∈ GaloisRep.frobeniusSet Pl) :
    aeval (s Φ') (ρ Φ').charpoly = 0 := by
  obtain ⟨v, hv, Q', hQ', hQ'v, hΦ'⟩ := GaloisRep.mem_frobeniusSet.1 hΦ'
  obtain ⟨Q, hQ, hQv, Φ, hΦ, hΦ0⟩ := h v hv
  rw [(hρ v hv).charpoly_apply_eq hQ hQ' hQv hQ'v hΦ hΦ']
  -- `s Φ'` is conjugate to `s Φ` by `s τ`, and polynomial evaluation respects the conjugation.
  obtain ⟨τ, hΦ'eq⟩ := (hs v hv).exists_apply_eq_conj hQ hQ' hQv hQ'v hΦ hΦ'
  have hsc : SemiconjBy (s τ) (s Φ) (s Φ') := by
    rw [hΦ'eq, SemiconjBy, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have h2 : s τ * aeval (s Φ) (ρ Φ).charpoly = aeval (s Φ') (ρ Φ).charpoly * s τ := by
    simpa only [aeval_eq_smeval] using (hsc.smeval_right (ρ Φ).charpoly).eq
  rw [hΦ0, mul_zero] at h2
  -- `s τ` is a unit, so it cancels.
  exact ((Group.isUnit τ).map s).mul_left_eq_zero.1 h2.symm

end Spread

section Density

variable [NumberField F] {A M N : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [T2Space A]
  [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M] [TopologicalSpace M]
  [IsModuleTopology A M]
  [AddCommGroup N] [Module A N] [Module.Free A N] [Module.Finite A N] [TopologicalSpace N]
  [IsModuleTopology A N]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
  {s : ContinuousRep (Field.absoluteGaloisGroup F) A N}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- *Frobenius identities from the Frobenius set.* If $`P_{\rho}(\Phi)(s(\Phi)) = 0` for every
arithmetic Frobenius lift $`\Phi` above a set of places of Dirichlet density one, then
$`P_{\rho}(g)(s(g)) = 0` for every $`g \in G_F`. -/
theorem aeval_charpoly_eq_zero_of_frobeniusSet (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl, aeval (s Φ) (ρ Φ).charpoly = 0)
    (g : Field.absoluteGaloisGroup F) : aeval (s g) (ρ g).charpoly = 0 :=
  aeval_charpoly_eq_zero_of_dense ρ s (GaloisRep.dense_frobeniusSet hPl) h g

/-- *Frobenius identities.* If {lean}`ρ` and {lean}`s` are unramified at every place of a set
{lean}`Pl` of Dirichlet density one and
$`P_{\rho}(\operatorname{Frob}_v)(s(\operatorname{Frob}_v)) = 0` at every place $`v` of {lean}`Pl`,
tested at one Frobenius lift above each place, then $`P_{\rho}(g)(s(g)) = 0` for every $`g \in G_F`.
No finiteness of the ramification sets is assumed. -/
theorem aeval_charpoly_eq_zero_of_frobenius (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ : ∀ v ∈ Pl, ρ.IsUnramifiedAt v) (hs : ∀ v ∈ Pl, s.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        aeval (s Φ) (ρ Φ).charpoly = 0)
    (g : Field.absoluteGaloisGroup F) : aeval (s g) (ρ g).charpoly = 0 :=
  aeval_charpoly_eq_zero_of_frobeniusSet hPl
    (fun _ hΦ ↦ aeval_charpoly_eq_zero_of_mem_frobeniusSet hρ hs h hΦ) g

end Density

section Zariski

variable [NumberField F] {K M N ι κ : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [T2Space K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]
  [IsModuleTopology K N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
  {s : ContinuousRep (Field.absoluteGaloisGroup F) K N}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- *Frobenius identities on the Zariski closure of the image.* Let {lean}`ρ` and {lean}`s` be
continuous representations of $`G_F` on finite-dimensional spaces over a Hausdorff topological field
{lean}`K`, unramified at every place of a set {lean}`Pl` of Dirichlet density one, with
$`P_{\rho}(\operatorname{Frob}_v)(s(\operatorname{Frob}_v)) = 0` at every place $`v` of {lean}`Pl`,
tested at one Frobenius lift above each place. Then $`P_A(B) = 0` for every pair of matrices
$`(A, B)` in the Zariski closure, for equations over a subfield {lean}`k`, of the image
$`\{([\rho(g)], [s(g)]) : g \in G_F\}` in bases {lean}`bM`, {lean}`bN`. -/
theorem aeval_charpoly_eq_zero_of_frobenius_of_mem_zariskiClosure (k : Type*) [Field k]
    [Algebra k K] (bM : Module.Basis ι K M) (bN : Module.Basis κ K N)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ : ∀ v ∈ Pl, ρ.IsUnramifiedAt v) (hs : ∀ v ∈ Pl, s.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        aeval (s Φ) (ρ Φ).charpoly = 0)
    {A : Matrix ι ι K} {B : Matrix κ κ K}
    (hAB : Matrix.pairPoint A B ∈ MvPolynomial.zariskiClosure k
      (Set.range fun g ↦ Matrix.pairPoint (LinearMap.toMatrix bM bM (ρ g))
        (LinearMap.toMatrix bN bN (s g)))) :
    aeval B A.charpoly = 0 :=
  Representation.aeval_charpoly_eq_zero_of_mem_zariskiClosure k ρ.toRepresentation
    s.toRepresentation bM bN (aeval_charpoly_eq_zero_of_frobenius hPl hρ hs h) hAB

end Zariski

end TauCeti.ContinuousRep
