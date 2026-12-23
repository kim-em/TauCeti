/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Germ
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.MeromorphicMul
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.PrincipalParts
public import TauCeti.Analysis.Meromorphic.ResiduePairing
import TauCeti.Analysis.Meromorphic.PointTwist
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue pairing of principal parts with differentials

Let $`X` be a Riemann surface and $`D` a divisor on $`X`. A Mittag-Leffler distribution
$`\mu = (\mu_x)` relative to $`D` ({name}`TauCeti.RiemannSurface.PrincipalParts` $`D`) pairs with a
global section $`\omega` of $`\Omega_{-D}`, a meromorphic $`1`-form with
$`\operatorname{div}(\omega) \ge D`, by
$`\langle\mu, \omega\rangle = \sum_x \operatorname{Res}_x(\varphi_x \omega)`, where $`\varphi_x` is
any meromorphic germ representing $`\mu_x`
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing`). This does not depend on the
representatives: changing $`\varphi_x` by a germ of order at least $`-D(x)` changes
$`\varphi_x \omega` by a germ of order at least $`0`, which has residue $`0`
({name}`TauCeti.meromorphicGerms.residue_mul_eq_zero_of_mem_orderGE`).

For the principal parts of a meromorphic function $`f` on a compact connected surface, the pairing
is the finite sum of the residues of the meromorphic $`1`-form $`f \omega` over any finite set
containing the poles of $`f` and the support of $`D`
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_principalParts`). By the residue
theorem ({name}`TauCeti.RiemannSurface.OneForm.sum_residue_eq_zero_of_support_subset`) this sum
vanishes on a compact Hausdorff surface
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_comp_principalParts`), which is how
the pairing descends to $`H^1(X, \mathcal{O}_D) \times H^0(X, \Omega_{-D}) \to \mathbb{C}` in Serre
duality (Forster, §17). The pairing is compatible with the projection
$`\operatorname{PrincipalParts}(D) \to \operatorname{PrincipalParts}(E)` and the inclusion
$`\Omega_{-E} \longrightarrow \Omega_{-D}` for $`D \le E`
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_mapOfLE`). It is balanced for
multiplication by a meromorphic function $`f` with $`\operatorname{ord} f \ge D - E`: pairing
$`f \mu` with $`\omega` is pairing $`\mu` with $`f \omega`, where $`f \omega` is the normalized
product ({name}`TauCeti.RiemannSurface.differentialSections.meromorphicMul`,
{forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_meromorphicMul`).

The local core of the injectivity of the Serre duality map (Forster, Theorem 17.6) is that a nonzero
$`\omega` pairs nontrivially with a principal part supported at any prescribed point $`a` on a
connected surface: if $`\omega` has order $`n` at $`a`, the class of the coordinate power
$`z^{-n-1}` pairs with $`\omega` to a nonzero multiple of the leading coefficient of $`\omega`
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_single_coordinate_zpow_ne_zero`). So
a section of $`\Omega_{-D}` is determined by its pairings
({forward}`TauCeti.RiemannSurface.PrincipalParts.residuePairing_flip_injective`).

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §17 (the residue pairing $`H^1(X, \mathcal{O}_D) \times H^0(X, \Omega_{-D}) \to \mathbb{C}` on
  Mittag-Leffler distributions).
-/

public noncomputable section

open CategoryTheory Filter OnePoint Opposite Set TopologicalSpace Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open TauCeti.AlgebraicGeometry (WeilDivisor)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace differentialSections

variable {D : WeilDivisor X}

/-- The residue of the product of the coordinate germs of a meromorphic function and a section
of $`\Omega_D` is the residue of the $`1`-form $`f s`. -/
theorem residue_toChartGerm_mul [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    (f : MeromorphicFunction X) (x : X) (s : differentialSections D ⊤) :
    meromorphicGerms.residue _ (f.toChartGerm x * toChartGerm D x s) =
      (f.finitePart • toOneForm D s).residue x := by
  have hf := (meromorphicAt_def _ _).1 (f.meromorphicAt_finitePart x)
  have hs := (OneForm.meromorphicAt_def _ _).1 (isDifferentialSectionAt_toOneForm s x).meromorphicAt
  have heq : f.toChartGerm x * toChartGerm D x s = meromorphicGerms.mk _ (hf.mul hs) := by
    apply Subtype.ext
    rw [Subring.coe_mul, MeromorphicFunction.coe_toChartGerm, coe_toChartGerm,
      meromorphicGerms.coe_mk, Germ.coe_mul]
  rw [heq, meromorphicGerms.residue_mk, OneForm.residue_def, OneForm.coeff_smul]

end differentialSections

namespace LocalPrincipalPart

variable {D : WeilDivisor X}

variable (D) in
/-- The *local residue pairing* at {lean}`x` of principal parts relative to {lean}`D` with global
sections of $`\Omega_{-D}`: the residue at {lean}`x` of the product of a representative germ with
the coordinate germ of the $`1`-form. It is well defined because a germ of order at least
{lean}`-D x` times a germ of order at least {lean}`D x` has residue $`0`. -/
def residuePairing (x : X) :
    LocalPrincipalPart D x →ₗ[ℂ] differentialSections (-D) ⊤ →ₗ[ℂ] ℂ :=
  (meromorphicGerms.orderGE (chartAt ℂ x x) (-D x)).liftQ
    ((meromorphicGerms.residuePairing (chartAt ℂ x x)).compl₂
      (differentialSections.toChartGerm (-D) x))
    fun φ hφ ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun ω ↦ by
      rw [LinearMap.compl₂_apply, meromorphicGerms.residuePairing_apply, LinearMap.zero_apply]
      exact meromorphicGerms.residue_mul_eq_zero_of_mem_orderGE hφ
        (differentialSections.toChartGerm_mem_orderGE x ω) (by simp)

/-- On representatives, the local residue pairing is the residue of the product of germs. -/
@[simp]
theorem residuePairing_mk (x : X) (φ : meromorphicGerms ℂ (chartAt ℂ x x))
    (ω : differentialSections (-D) ⊤) :
    residuePairing D x (Submodule.Quotient.mk φ) ω =
      meromorphicGerms.residue _ (φ * differentialSections.toChartGerm (-D) x ω) := by
  rw [residuePairing, Submodule.liftQ_apply, LinearMap.compl₂_apply,
    meromorphicGerms.residuePairing_apply]

end LocalPrincipalPart

namespace PrincipalParts

variable {D : WeilDivisor X}

open scoped Classical in
variable (D) in
/-- The *residue pairing* of Mittag-Leffler distributions relative to {lean}`D` with global sections
of $`\Omega_{-D}`: $`\langle\mu, \omega\rangle = \sum_x \operatorname{Res}_x(\varphi_x \omega)` for
representatives $`\varphi_x` of $`\mu_x`, a finite sum since $`\mu` has finite support. -/
def residuePairing : PrincipalParts D →ₗ[ℂ] differentialSections (-D) ⊤ →ₗ[ℂ] ℂ :=
  DFinsupp.lsum ℕ (LocalPrincipalPart.residuePairing D)

/-- The residue pairing is the sum of the local residue pairings over any finite set outside
which the distribution vanishes. -/
theorem residuePairing_eq_sum (μ : PrincipalParts D) (ω : differentialSections (-D) ⊤)
    (S : Finset X) (hS : ∀ x ∉ S, μ x = 0) :
    residuePairing D μ ω = ∑ x ∈ S, LocalPrincipalPart.residuePairing D x (μ x) ω := by
  classical
  have hsub : μ.support ⊆ S := fun x hx ↦ by
    by_contra h
    exact (DFinsupp.mem_support_iff.1 hx) (hS x h)
  rw [residuePairing, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
    DFinsupp.sum_of_support_subset hsub fun _ _ ↦ map_zero _, LinearMap.sum_apply]
  simp only [LinearMap.toAddMonoidHom_coe]

/-- On a principal part supported at one point, the residue pairing is the local residue
pairing at that point. -/
@[simp]
theorem residuePairing_single [DecidableEq X] (x : X) (m : LocalPrincipalPart D x)
    (ω : differentialSections (-D) ⊤) :
    residuePairing D (DFinsupp.single x m) ω = LocalPrincipalPart.residuePairing D x m ω := by
  rw [residuePairing_eq_sum _ _ {x} fun y hy ↦ DFinsupp.single_eq_of_ne
      (Finset.notMem_singleton.1 hy), Finset.sum_singleton, DFinsupp.single_eq_same]

/-- *The residue pairing on principal parts of a meromorphic function.* On a compact connected
Riemann surface, pairing the principal parts of {lean}`f` relative to {lean}`D` with
$`\omega \in H^0(X, \Omega_{-D})` gives the sum of the residues of the $`1`-form $`f \omega` over
any finite set containing the poles of {lean}`f` and the support of {lean}`D`. -/
theorem residuePairing_principalParts [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] [CompactSpace X]
    (f : MeromorphicFunction X) (ω : differentialSections (-D) ⊤) (S : Finset X)
    (hf : {x | f x = ∞} ⊆ S) (hD : D.support ⊆ S) :
    residuePairing D (f.principalParts D) ω =
      ∑ x ∈ S, (f.finitePart • differentialSections.toOneForm (-D) ω).residue x := by
  rw [residuePairing_eq_sum _ _ S fun x hx ↦ MeromorphicFunction.principalParts_apply_eq_zero
    (fun h ↦ hx (hf h)) (Finsupp.notMem_support_iff.1 fun h ↦ hx (hD h))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeromorphicFunction.principalParts_apply, LocalPrincipalPart.residuePairing_mk,
    differentialSections.residue_toChartGerm_mul]

/-- Away from the poles of a meromorphic function {lean}`f` and the support of {lean}`D`, the
$`1`-form $`f \omega` has residue $`0` for every $`\omega \in H^0(X, \Omega_{-D})`: its residue
there is the local residue pairing with the principal part of {lean}`f` at that point, which
vanishes. -/
theorem residue_finitePart_smul_toOneForm_eq_zero [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    [CompactSpace X] (f : MeromorphicFunction X) (ω : differentialSections (-D) ⊤) {x : X}
    (hf : f x ≠ ∞) (hD : D x = 0) :
    (f.finitePart • differentialSections.toOneForm (-D) ω).residue x = 0 := by
  have h := congrArg (fun μ ↦ LocalPrincipalPart.residuePairing D x μ ω)
    (MeromorphicFunction.principalParts_apply_eq_zero (D := D) hf hD)
  rwa [MeromorphicFunction.principalParts_apply, LocalPrincipalPart.residuePairing_mk,
    differentialSections.residue_toChartGerm_mul, map_zero, LinearMap.zero_apply] at h

/-- *The residue pairing vanishes on the principal parts of a meromorphic function.* On a compact
connected Riemann surface, the residue pairing of the principal parts of a meromorphic function
{lean}`f` relative to {lean}`D` with any $`\omega \in H^0(X, \Omega_{-D})` is $`0`: by
{name}`residuePairing_principalParts` it is the sum of the residues of the meromorphic $`1`-form
$`f \omega`, which vanishes by the residue theorem. -/
@[simp]
theorem residuePairing_principalParts_eq_zero [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    [CompactSpace X] [T2Space X] (f : MeromorphicFunction X) (ω : differentialSections (-D) ⊤) :
    residuePairing D (f.principalParts D) ω = 0 := by
  classical
  set S := f.finite_setOf_eq_infty.toFinset ∪ D.support
  have hf : {x | f x = ∞} ⊆ S := fun x hx ↦ Finset.mem_union_left _ (by simpa using hx)
  have hD : D.support ⊆ S := Finset.subset_union_right
  rw [residuePairing_principalParts f ω S hf hD]
  refine OneForm.sum_residue_eq_zero_of_support_subset (fun x ↦
    OneForm.MeromorphicAt.smul (f.meromorphicAt_finitePart x)
      (differentialSections.isDifferentialSectionAt_toOneForm ω x).meromorphicAt) fun x hx ↦ ?_
  by_contra hxS
  exact hx (residue_finitePart_smul_toOneForm_eq_zero f ω (fun h ↦ hxS (hf h))
    (Finsupp.notMem_support_iff.1 fun h ↦ hxS (hD h)))

/-- The residue pairing kills the principal parts of meromorphic functions, so it descends to the
cokernel of {lean}`MeromorphicFunction.principalParts D`. -/
@[simp]
theorem residuePairing_comp_principalParts [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    [CompactSpace X] [T2Space X] (D : WeilDivisor X) :
    residuePairing D ∘ₗ MeromorphicFunction.principalParts D = 0 :=
  LinearMap.ext fun f ↦ LinearMap.ext fun ω ↦ residuePairing_principalParts_eq_zero f ω

/-- *Compatibility with increasing the divisor, on coordinate germs.* For $`D \le E`, if
$`\omega \in H^0(X, \Omega_{-E})` and $`\eta \in H^0(X, \Omega_{-D})` have the same coordinate
germs, pairing the projection of {lean}`μ` to principal parts relative to {lean}`E` with {lean}`ω`
is pairing {lean}`μ` with {lean}`η`. -/
theorem residuePairing_mapOfLE_of_toChartGerm_eq {E : WeilDivisor X} (h : D ≤ E)
    (μ : PrincipalParts D) {ω : differentialSections (-E) ⊤} {η : differentialSections (-D) ⊤}
    (hωη : ∀ x, differentialSections.toChartGerm (-E) x ω =
      differentialSections.toChartGerm (-D) x η) :
    residuePairing E (mapOfLE h μ) ω = residuePairing D μ η := by
  classical
  have hS : ∀ x ∉ μ.support, μ x = 0 := fun x hx ↦ DFinsupp.notMem_support_iff.1 hx
  rw [residuePairing_eq_sum _ _ μ.support fun x hx ↦ by rw [mapOfLE_apply, hS x hx, map_zero],
    residuePairing_eq_sum _ _ μ.support hS]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mapOfLE_apply]
  induction μ x using Submodule.Quotient.induction_on with
  | _ φ =>
    rw [LocalPrincipalPart.mapOfLE_mk, LocalPrincipalPart.residuePairing_mk,
      LocalPrincipalPart.residuePairing_mk, hωη]

/-- *Compatibility with increasing the divisor.* For $`D \le E`, pairing the projection of {lean}`μ`
to principal parts relative to {lean}`E` with $`\omega \in H^0(X, \Omega_{-E})` is pairing {lean}`μ`
with the image of {lean}`ω` under the inclusion $`\Omega_{-E} \longrightarrow \Omega_{-D}`. -/
theorem residuePairing_mapOfLE {E : WeilDivisor X} (h : D ≤ E) (μ : PrincipalParts D)
    (ω : (differentialSheaf (-E)).obj.obj (op ⊤)) :
    residuePairing E (mapOfLE h μ) (differentialSheafSectionsEquiv (-E) ⊤ ω) =
      residuePairing D μ (differentialSheafSectionsEquiv (-D) ⊤
        ((differentialSheafMapOfLE (neg_le_neg h)).hom.app (op ⊤) ω)) :=
  residuePairing_mapOfLE_of_toChartGerm_eq h μ fun x ↦
    (differentialSections.toChartGerm_differentialSheafMapOfLE _ x ω).symm

/-- *The local core of Forster 17.6.* If a global section {lean}`ω` of $`\Omega_{-D}` has order
{lean}`n` at {lean}`a`, it pairs nontrivially with the principal part at {lean}`a` of the coordinate
power $`z^{-n-1}`: the product has order exactly $`-1`. For a section of $`\Omega_{-D}` one has
$`n = D(a) + k` with $`k \ge 0`, so this is the principal part of $`z^{-(D a + k) - 1}`. -/
theorem residuePairing_single_coordinate_zpow_ne_zero [DecidableEq X]
    (ω : differentialSections (-D) ⊤) {a : X} {n : ℤ}
    (hn : (differentialSections.toOneForm (-D) ω).order a = n) :
    residuePairing D (DFinsupp.single a (Submodule.Quotient.mk
      (meromorphicGerms.coordinate (chartAt ℂ a a) ^ (-n - 1)))) ω ≠ 0 := by
  rw [residuePairing_single, LocalPrincipalPart.residuePairing_mk]
  have hmem : differentialSections.toChartGerm (-D) a ω ∈
      meromorphicGerms.orderGE (chartAt ℂ a a) n := by
    rw [meromorphicGerms.mem_orderGE, differentialSections.order_toChartGerm, hn]
  intro h
  have h0 := (meromorphicGerms.coeff_eq_zero_iff n ⟨_, hmem⟩).1
    ((meromorphicGerms.coeff_apply n ⟨_, hmem⟩).trans h)
  rw [meromorphicGerms.mem_orderGE, differentialSections.order_toChartGerm, hn,
    WithTop.coe_le_coe] at h0
  omega

/-- *A nonzero differential pairs nontrivially with principal parts at every point.* On a
connected Riemann surface, a nonzero global section of $`\Omega_{-D}` pairs nontrivially with some
principal part supported at any prescribed point. -/
theorem exists_residuePairing_single_ne_zero [IsManifold 𝓘(ℂ) 1 X] [PreconnectedSpace X]
    [DecidableEq X]
    {ω : differentialSections (-D) ⊤} (hω : ω ≠ 0) (a : X) :
    ∃ m : LocalPrincipalPart D a, residuePairing D (DFinsupp.single a m) ω ≠ 0 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1
    (differentialSections.order_toOneForm_ne_top hω a)
  exact ⟨_, residuePairing_single_coordinate_zpow_ne_zero ω hn.symm⟩

/-- *The residue pairing is nondegenerate in the differential.* On a Riemann surface, a global
section of $`\Omega_{-D}` is determined by its residue pairings with Mittag-Leffler distributions
relative to {lean}`D`: a nonzero section has finite order at some point $`a`, and pairs nontrivially
with a principal part at $`a`. -/
theorem residuePairing_flip_injective [IsManifold 𝓘(ℂ) 1 X] :
    Function.Injective (residuePairing D).flip := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun ω hω ↦ by_contra fun hω₀ ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, (differentialSections.toOneForm (-D) ω).order a ≠ ⊤ := by
    by_contra! h
    refine hω₀ (differentialSections.ext_of_eventually_nhdsNE_toOneForm fun x ↦ ?_)
    filter_upwards [OneForm.eventually_apply_eq_zero_of_order_eq_top (h x)] with y hy
    rw [hy, map_zero, Pi.zero_apply]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ha
  exact residuePairing_single_coordinate_zpow_ne_zero ω hn.symm
    (by rw [← LinearMap.flip_apply, hω, LinearMap.zero_apply])

end PrincipalParts

/-! ### Multiplication by meromorphic functions -/

section MeromorphicMul

variable [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X] {D E : WeilDivisor X}

namespace PrincipalParts

/-- *The residue pairing is balanced for multiplication by meromorphic functions.* If
$`\operatorname{ord} f \ge D - E`, pairing $`f \mu` with $`\omega \in H^0(X, \Omega_{-E})` is
pairing {lean}`μ` with $`f \omega \in H^0(X, \Omega_{-D})`: both are the residues of
$`f \varphi_x \omega`. -/
theorem residuePairing_meromorphicMul (f : MeromorphicFunction X)
    (hf : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x f)
    (μ : PrincipalParts D) (ω : differentialSections (-E) ⊤) :
    residuePairing E (meromorphicMul f hf μ) ω =
      residuePairing D μ (differentialSections.meromorphicMul f
        (fun x ↦ by simpa only [neg_apply, neg_sub_neg] using hf x) ω) := by
  classical
  have hS : ∀ x ∉ μ.support, μ x = 0 := fun x hx ↦ DFinsupp.notMem_support_iff.1 hx
  rw [residuePairing_eq_sum _ _ μ.support fun x hx ↦ by
      rw [meromorphicMul_apply, hS x hx, map_zero],
    residuePairing_eq_sum _ _ μ.support hS]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [meromorphicMul_apply]
  induction μ x using Submodule.Quotient.induction_on with
  | _ φ =>
    rw [LocalPrincipalPart.meromorphicMul_mk, LocalPrincipalPart.residuePairing_mk,
      LocalPrincipalPart.residuePairing_mk, differentialSections.toChartGerm_meromorphicMul,
      mul_left_comm, mul_assoc]

end PrincipalParts

end MeromorphicMul

end TauCeti.RiemannSurface
