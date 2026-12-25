/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Complex
public import TauCeti.RingTheory.Idempotents.SquareRootOne
-- Private: the following are used only inside proofs: the invertibility of a non-null vector, the
-- dimension `2 ^ (n / 2)` of a spinor module, Clifford functoriality, the finiteness of a spinor
-- module, the eigenspace splitting, anticommutation and transport lemmas for endomorphisms, and the
-- Morita evaluation of eigenspaces.
import Mathlib.LinearAlgebra.CliffordAlgebra.Inversion
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.Anticommute
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.RingTheory.Morita.Eigenspace
import scripts.DocRoles

set_option doc.verso true

/-!
# The chirality decomposition of a complex Clifford module

Let $`V` be an oriented real inner product space of dimension $`n`, $`Q(v) = -\|v\|^2`, and let $`E`
be an arbitrary module over the complexified Clifford algebra
$`C\ell = \operatorname{CliffordAlgebra}(Q_{\mathbb{C}})`, where $`Q_{\mathbb{C}}` is the base
change {name}`QuadraticForm.baseChange` of $`Q` to $`\mathbb{C}`. The normalized complex volume
element $`\Gamma` ({name}`CliffordAlgebra.complexVolume`) squares to $`1`, so $`E` is the direct
sum of its eigenspaces

$`E^+ = \{\psi \mid \Gamma \psi = \psi\}`,  $`E^- = \{\psi \mid \Gamma \psi = -\psi\}`,

with the projections onto them given by the action of the idempotents $`\tfrac{1}{2}(1 \pm \Gamma)`
({name}`TauCeti.halfOneAdd`). Nothing is assumed of $`E`: it need not be finite-dimensional,
irreducible or Hermitian.

In even dimension $`\Gamma` commutes with even elements and anticommutes with odd ones, so even
elements preserve $`E^+` and $`E^-` while odd elements, in particular all vectors, exchange them.
For a unit vector $`v` the operator $`c(v)` squares to $`-1`, so it identifies the two eigenspaces
and they have the same dimension as soon as $`n > 0`. In odd dimension $`\Gamma` is central, so
$`E^+` and $`E^-` are preserved by the whole Clifford algebra: they are the two multiplicity pieces
of $`E` for the two central factors labelled by $`\Gamma = \pm1`.

Finally, suppose $`n` is positive, and let $`S` be a spinor module, a $`C\ell`-module on which
$`C\ell` acts faithfully and as the whole of $`\operatorname{End}_{\mathbb{C}} S` (the action map
$`C\ell \to \operatorname{End}_{\mathbb{C}} S` is bijective), as for the Fock module of an
even-dimensional space
({name (scope := "TauCeti.RepresentationTheory.Spin.Structure")}`TauCeti.SpinPolarizationData.cliffordEquivEnd`).
Then $`n` is even, $`S` is finite-dimensional and $`\dim S = 2^{n / 2}`
({name}`CliffordAlgebra.finrank_eq_two_pow_of_bijective_lsmul`), its half-spin spaces $`S^+` and
$`S^-` both have dimension $`2^{n / 2 - 1}`, and by Morita evaluation
({name}`TauCeti.eigenspaceTensorEquivOfBijective`) every module satisfies

$`E^+ \simeq S^+ \otimes \operatorname{Hom}_C\mathcal{l}(S, E)`,
$`E^- \simeq S^- \otimes \operatorname{Hom}_C\mathcal{l}(S, E)`,

so that $`\dim E^\pm = 2^{n / 2 - 1} \cdot \dim \operatorname{Hom}_{C\ell}(S, E)`.

The decomposition is natural: since $`\Gamma` is carried to $`\Gamma` by orientation-preserving
isometries of the quadratic forms that also preserve the norms
({name}`CliffordAlgebra.map_complexVolume`), a map of Clifford modules intertwining the vectors
along such an isometry maps $`E^\pm` into the corresponding eigenspace of the target, and an
equivalence restricts to equivalences of the half-spinors. An orientation-reversing isometry
exchanges the labels.

## Main results

* {forward}`CliffordAlgebra.isCompl_eigenspace_complexVolume`: $`E = E^+ \oplus E^-`, and
  {forward}`AlgHom.isCompl_eigenspace_complexVolume`: the same for a representation
  $`\rho : C\ell \to \operatorname{End}_{\mathbb{C}}(S)`, whose $`\Gamma` acts by the involution
  $`\rho(\Gamma)` ({name}`AlgHom.involutive_complexVolume`).
* {forward}`CliffordAlgebra.projection_eigenspace_complexVolume_apply` and
  {forward}`CliffordAlgebra.projection_eigenspace_complexVolume_neg_one_apply`: the projections onto
  $`E^+` and $`E^-` are $`\tfrac{1}{2}(1 + \Gamma)` and $`\tfrac{1}{2}(1 - \Gamma)`.
* {forward}`CliffordAlgebra.smul_mem_eigenspace_complexVolume_of_mem_even`: in any dimension, even
  elements preserve the eigenspaces.
* {forward}`CliffordAlgebra.smul_mem_eigenspace_complexVolume_neg_of_mem_odd` and
  {forward}`CliffordAlgebra.ι_smul_mem_eigenspace_complexVolume_neg`: in even dimension, odd
  elements and vectors exchange the eigenspaces.
* {forward}`CliffordAlgebra.smul_mem_eigenspace_complexVolume_of_odd`: in odd dimension, the whole
  Clifford algebra preserves the eigenspaces.
* {forward}`CliffordAlgebra.comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp`,
  {forward}`CliffordAlgebra.apply_mem_eigenspace_complexVolume` and
  {forward}`CliffordAlgebra.map_eigenspace_complexVolume`: a map of Clifford modules intertwining
  the vectors along an orientation-preserving isometry of the quadratic forms that also preserves
  the norms intertwines $`\Gamma`, so it maps each eigenspace into, and for an equivalence onto, the
  corresponding eigenspace.
* {forward}`CliffordAlgebra.finrank_eigenspace_complexVolume_neg`: in even positive dimension, for
  every quadratic form, the $`-\mu`- and $`\mu`-eigenspaces of $`\Gamma` have equal dimension; in
  particular $`\dim E^- = \dim E^+`.
* {forward}`CliffordAlgebra.finrank_eigenspace_complexVolume_of_bijective_lsmul`: in positive
  dimension, the half-spin spaces of a spinor module, its $`1`- and $`-1`-eigenspaces of $`\Gamma`,
  have dimension $`2^{n / 2 - 1}`, and
  {forward}`AlgHom.finrank_eigenspace_complexVolume_of_bijective`: the {name}`AlgHom`-form for a
  bijective representation $`\rho`, a $`\mathbb{C}`-algebra homomorphism from $`C\ell` to
  $`\operatorname{End}_{\mathbb{C}} S`.
* {forward}`CliffordAlgebra.finrank_eigenspace_complexVolume_eq_mul_finrank_linearMap`: in positive
  dimension, given a spinor module,
  $`\dim E^\pm = 2^{n / 2 - 1} \cdot \dim \operatorname{Hom}_{C\ell}(S, E)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §5.
* L. Nicolaescu, _Lectures on the Geometry of Manifolds_, the chapter on Clifford modules.
-/

public section

noncomputable section

open Module Module.End TauCeti
open scoped TensorProduct

namespace CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin n))
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module (CliffordAlgebra (Q.baseChange ℂ)) E]
  [IsScalarTower ℂ (CliffordAlgebra (Q.baseChange ℂ)) E]

/-! ### Clifford multiplication and the eigenspaces of $`\Gamma` -/

/-- In even dimension an odd Clifford element maps the {lean}`μ`-eigenspace of $`\Gamma` into the
$`-\mu`-eigenspace. -/
theorem smul_mem_eigenspace_complexVolume_neg_of_mem_odd (hn : Even n)
    {x : CliffordAlgebra (Q.baseChange ℂ)} (hx : x ∈ evenOdd (Q.baseChange ℂ) 1) {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) :
    x • ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-μ) := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe] at hψ ⊢
  rw [← mul_smul, complexVolume_mul_of_mem_odd o hn hx, neg_smul, mul_smul, hψ, smul_comm,
    neg_smul]

/-- *Vectors exchange the half-spinors*: in even dimension Clifford multiplication by a vector
maps the {lean}`μ`-eigenspace of $`\Gamma` into the $`-\mu`-eigenspace. -/
theorem ι_smul_mem_eigenspace_complexVolume_neg (hn : Even n) (w : ℂ ⊗[ℝ] V) {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) :
    ι (Q.baseChange ℂ) w • ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-μ) :=
  smul_mem_eigenspace_complexVolume_neg_of_mem_odd o hn (ι_mem_evenOdd_one _ w) hψ

/-- In odd dimension $`\Gamma` is central, so every Clifford element preserves each eigenspace of
$`\Gamma`. -/
theorem smul_mem_eigenspace_complexVolume_of_odd (hn : Odd n)
    (x : CliffordAlgebra (Q.baseChange ℂ)) {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) :
    x • ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe] at hψ ⊢
  rw [← mul_smul, ← Subalgebra.mem_center_iff.1 (complexVolume_mem_center o hn) x, mul_smul, hψ,
    smul_comm]

/-- An even Clifford element preserves each eigenspace of $`\Gamma`, in any dimension, because
$`\Gamma` commutes with even elements. -/
theorem smul_mem_eigenspace_complexVolume_of_mem_even
    {x : CliffordAlgebra (Q.baseChange ℂ)} (hx : x ∈ evenOdd (Q.baseChange ℂ) 0) {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) :
    x • ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe] at hψ ⊢
  rw [← mul_smul, (commute_complexVolume_of_mem_even o hx).eq, mul_smul, hψ, smul_comm]

/-! ### Naturality under isometries -/

section Naturality

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [Fact (finrank ℝ V' = n)] {Q' : QuadraticForm ℝ V'} {o' : Orientation ℝ V' (Fin n)}
  {F : Type*} [AddCommGroup F] [Module ℂ F] [Module (CliffordAlgebra (Q'.baseChange ℂ)) F]
  [IsScalarTower ℂ (CliffordAlgebra (Q'.baseChange ℂ)) F]
  {e : Q.IsometryEquiv Q'} {U : E →ₗ[ℂ] F}

variable {o}

/-- *Naturality of the chirality action*: a complex-linear map {lean}`U` of Clifford modules that
intertwines the real vectors along an isometric equivalence {lean}`e` of the quadratic forms,
$`U (c(v) \psi) = c(e v) (U \psi)`, where {lean}`e` also preserves the norms and carries {lean}`o`
to {lean}`o'`, intertwines $`\Gamma` for {lean}`o` with $`\Gamma` for {lean}`o'`. -/
theorem comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp (he : ∀ v, ‖e v‖ = ‖v‖)
    (ho : o.map (Fin n) e.toLinearEquiv = o')
    (hU : ∀ (v : V) (ψ : E),
      U (ι (Q.baseChange ℂ) (1 ⊗ₜ v) • ψ) = ι (Q'.baseChange ℂ) (1 ⊗ₜ e v) • U ψ) :
    U ∘ₗ Algebra.lsmul ℂ ℂ E (complexVolume Q o) =
      Algebra.lsmul ℂ ℂ F (complexVolume Q' o') ∘ₗ U := by
  -- Let the real Clifford algebras act through `ofBaseChangeAux`, so that `U` intertwines the
  -- real volume elements; `Γ` is a scalar multiple of the image of the real volume element.
  have h := comp_eq_map_comp_of_forall_ι
    (ρ₁ := ((Algebra.lsmul ℂ ℂ E).restrictScalars ℝ).comp (ofBaseChangeAux ℂ Q))
    (ρ₂ := ((Algebra.lsmul ℂ ℂ F).restrictScalars ℝ).comp (ofBaseChangeAux ℂ Q'))
    (f := e.toIsometry) (fun v ↦ LinearMap.ext fun ψ ↦ by simpa using hU v ψ) (volumeElement Q o)
  rw [map_volumeElement o e he, ho] at h
  rw [complexVolume_def, complexVolume_def, map_smul, map_smul, LinearMap.comp_smul,
    LinearMap.smul_comp]
  exact congrArg (Complex.I ^ ((n + 1) / 2) • ·) h

/-- An intertwiner as in
{name}`CliffordAlgebra.comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp` maps each eigenspace of
$`\Gamma` for {lean}`o` into the eigenspace of $`\Gamma` for {lean}`o'` with the same eigenvalue.
For an orientation-reversing isometry, take $`o' = -o''`: the {lean}`μ`-eigenspace of $`\Gamma` for
{lean}`o'` is the $`-\mu`-eigenspace of $`\Gamma` for $`o''`, by
{name}`CliffordAlgebra.complexVolume_neg_orientation`. -/
theorem apply_mem_eigenspace_complexVolume (he : ∀ v, ‖e v‖ = ‖v‖)
    (ho : o.map (Fin n) e.toLinearEquiv = o')
    (hU : ∀ (v : V) (ψ : E),
      U (ι (Q.baseChange ℂ) (1 ⊗ₜ v) • ψ) = ι (Q'.baseChange ℂ) (1 ⊗ₜ e v) • U ψ)
    {μ : ℂ} {ψ : E} (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) :
    U ψ ∈ (Algebra.lsmul ℂ ℂ F (complexVolume Q' o')).eigenspace μ :=
  mapsTo_genEigenspace_of_comp U
    (comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp he ho hU).symm μ 1 hψ

/-- An equivalence of Clifford modules that intertwines the real vectors along an isometric
equivalence {lean}`e` as in
{name}`CliffordAlgebra.comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp` carries each eigenspace
of $`\Gamma` for {lean}`o` onto the eigenspace of $`\Gamma` for {lean}`o'` with the same eigenvalue.
For $`Q(v) = -\|v\|^2`, $`Q'(v) = -\|v\|^2`, even {lean}`n` and $`\mu = \pm1` these are the
half-spinors, which are therefore identified by {name}`LinearEquiv.ofSubmodules`. -/
theorem map_eigenspace_complexVolume (he : ∀ v, ‖e v‖ = ‖v‖)
    (ho : o.map (Fin n) e.toLinearEquiv = o') {U : E ≃ₗ[ℂ] F}
    (hU : ∀ (v : V) (ψ : E),
      U (ι (Q.baseChange ℂ) (1 ⊗ₜ v) • ψ) = ι (Q'.baseChange ℂ) (1 ⊗ₜ e v) • U ψ) (μ : ℂ) :
    ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ).map U.toLinearMap =
      (Algebra.lsmul ℂ ℂ F (complexVolume Q' o')).eigenspace μ := by
  have h := comp_lsmul_complexVolume_eq_lsmul_complexVolume_comp he ho hU
  rw [eigenspace_eq_comap_of_intertwine (e := U) (g := Algebra.lsmul ℂ ℂ F (complexVolume Q' o'))
    (LinearMap.congr_fun h) μ]
  exact Submodule.map_comap_eq_of_surjective U.surjective _

end Naturality

/-! ### The decomposition $`E = E^+ \oplus E^-` -/

section Form

variable (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- *The chirality decomposition*: every module over the complexified Clifford algebra is the
direct sum of the $`1`- and $`-1`-eigenspaces of $`\Gamma`. -/
theorem isCompl_eigenspace_complexVolume :
    IsCompl ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace 1)
      ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-1)) :=
  isCompl_eigenspace_one_neg_one two_ne_zero.isUnit (lsmul_complexVolume_involutive o hQ)

/-- $`\tfrac{1}{2}(1 + \Gamma)` maps every vector into the $`1`-eigenspace of $`\Gamma`. -/
theorem halfOneAdd_smul_mem_eigenspace_complexVolume (ψ : E) :
    halfOneAdd ℂ (complexVolume Q o) • ψ ∈
      (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace 1 := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe]
  rw [← mul_smul, mul_halfOneAdd ℂ (complexVolume_mul_self o hQ), one_smul]

/-- $`\tfrac{1}{2}(1 - \Gamma)` maps every vector into the $`-1`-eigenspace of $`\Gamma`. -/
theorem halfOneAdd_neg_smul_mem_eigenspace_complexVolume (ψ : E) :
    halfOneAdd ℂ (-complexVolume Q o) • ψ ∈
      (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-1) := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe]
  rw [← mul_smul, mul_halfOneAdd_neg ℂ (complexVolume_mul_self o hQ), neg_smul, neg_one_smul]

/-- *The projection onto the $`1`-eigenspace* of $`\Gamma`, along the $`-1`-eigenspace, is the
action of $`\tfrac{1}{2}(1 + \Gamma)`. -/
theorem projection_eigenspace_complexVolume_apply (ψ : E) :
    Submodule.projection _ _ (isCompl_eigenspace_complexVolume (Q := Q) (E := E) o hQ) ψ =
      halfOneAdd ℂ (complexVolume Q o) • ψ := by
  conv_lhs => rw [← halfOneAdd_smul_add_halfOneAdd_neg_smul ℂ (complexVolume Q o) ψ]
  rw [map_add, Submodule.projection_apply_of_mem_left _
      (halfOneAdd_smul_mem_eigenspace_complexVolume o hQ ψ),
    Submodule.projection_apply_of_mem_right _
      (halfOneAdd_neg_smul_mem_eigenspace_complexVolume o hQ ψ), add_zero]

/-- *The projection onto the $`-1`-eigenspace* of $`\Gamma`, along the $`1`-eigenspace, is the
action of $`\tfrac{1}{2}(1 - \Gamma)`. -/
theorem projection_eigenspace_complexVolume_neg_one_apply (ψ : E) :
    Submodule.projection _ _ (isCompl_eigenspace_complexVolume (Q := Q) (E := E) o hQ).symm ψ =
      halfOneAdd ℂ (-complexVolume Q o) • ψ := by
  conv_lhs => rw [← halfOneAdd_smul_add_halfOneAdd_neg_smul ℂ (complexVolume Q o) ψ]
  rw [map_add, Submodule.projection_apply_of_mem_right _
      (halfOneAdd_smul_mem_eigenspace_complexVolume o hQ ψ),
    Submodule.projection_apply_of_mem_left _
      (halfOneAdd_neg_smul_mem_eigenspace_complexVolume o hQ ψ), zero_add]

omit hQ in
/-- *The half-spinors have equal dimension*: in even positive dimension, for every quadratic form
{lean}`Q` and every $`\mu : \mathbb{C}`, the $`-\mu`- and {lean}`μ`-eigenspaces of $`\Gamma` on
{lean}`E` have the same dimension. For $`Q(v) = -\|v\|^2` and $`\mu = 1` this is
$`\dim E^- = \dim E^+`.
-/
theorem finrank_eigenspace_complexVolume_neg (hn : Even n) (hn0 : n ≠ 0) (μ : ℂ) :
    finrank ℂ ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-μ)) =
      finrank ℂ ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) := by
  by_cases hQ0 : ∀ v, Q v = 0
  · -- `Q = 0`: `Γ² = 0`, so the eigenspaces for nonzero eigenvalues are trivial.
    have hnil : IsNilpotent (Algebra.lsmul ℂ ℂ E (complexVolume Q o)) := ⟨2, by
      rw [pow_two, ← map_mul, complexVolume_mul_self_of_forall_eq_zero o hn0 hQ0, map_zero]⟩
    have hker : ∀ ν : ℂ, ν ≠ 0 →
        (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace ν = ⊥ := fun ν hν ↦
      by_contra fun h ↦ hν <| isNilpotent_iff_eq_zero.1 <|
        (Module.End.hasEigenvalue_iff.2 h).isNilpotent_of_isNilpotent hnil
    by_cases hμ : μ = 0
    · rw [hμ, neg_zero]
    · rw [hker μ hμ, hker (-μ) (neg_ne_zero.2 hμ)]
  · obtain ⟨u, hu⟩ := not_forall.1 hQ0
    set c := ι (Q.baseChange ℂ) (1 ⊗ₜ u)
    -- The vector `u` has `Q u ≠ 0`, so `c` is a unit and acts invertibly on `E`.
    have hcu : IsUnit c := CliffordAlgebra.isUnit_ι_of_isUnit _ (by
      rw [QuadraticForm.baseChange_tmul]
      simpa [Algebra.algebraMap_eq_smul_one] using (isUnit_iff_ne_zero.2 (by exact_mod_cast hu)))
    let e : E ≃ₗ[ℂ] E := DistribMulAction.toLinearEquiv ℂ E hcu.unit
    refine finrank_genEigenspace_neg_of_anticommute e ?_ μ 1
    have hanti : complexVolume Q o * c + c * complexVolume Q o = 0 := by
      rw [complexVolume_mul_ι_of_even o hn, neg_add_cancel]
    ext ψ
    simp [e, ← mul_smul, ← add_smul, hanti]

/-! ### The half-spin spaces of a spinor module -/

variable {S : Type*} [AddCommGroup S] [Module ℂ S] [Module (CliffordAlgebra (Q.baseChange ℂ)) S]
  [IsScalarTower ℂ (CliffordAlgebra (Q.baseChange ℂ)) S]
  (h : Function.Bijective
    (Algebra.lsmul ℂ ℂ S : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ S))

include h in
/-- *The half-spin spaces of a spinor module*: in positive dimension, the $`1`- and
$`-1`-eigenspaces of $`\Gamma` on a spinor module {lean}`S` both have dimension $`2^{n / 2 - 1}`;
the existence of {lean}`S` forces {lean}`n` to be even
({name}`CliffordAlgebra.even_finrank_of_algEquiv_end`). -/
theorem finrank_eigenspace_complexVolume_of_bijective_lsmul (hn0 : n ≠ 0) {μ : ℂ}
    (hμ : μ = 1 ∨ μ = -1) :
    finrank ℂ ((Algebra.lsmul ℂ ℂ S (complexVolume Q o)).eigenspace μ) = 2 ^ (n / 2 - 1) := by
  have hV : finrank ℂ (ℂ ⊗[ℝ] V) = n := by
    rw [Module.finrank_baseChange, Fact.out (p := finrank ℝ V = n)]
  have hn : Even n := hV ▸ even_finrank_of_algEquiv_end _ (AlgEquiv.ofBijective _ h)
  have hS : finrank ℂ S = 2 ^ (n / 2) := by
    rw [finrank_eq_two_pow_of_bijective_lsmul _ h, hV]
  have := Module.Finite.of_surjective_end _ h.2
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_eigenspace_complexVolume (E := S) o hQ)
  rw [hS, finrank_eigenspace_complexVolume_neg o hn hn0 1] at hsum
  have hpow : 2 ^ (n / 2) = 2 * 2 ^ (n / 2 - 1) := by
    rw [← pow_succ']
    congr 1
    obtain ⟨m, rfl⟩ := hn
    omega
  have h1 : finrank ℂ ((Algebra.lsmul ℂ ℂ S (complexVolume Q o)).eigenspace 1) =
      2 ^ (n / 2 - 1) := by
    omega
  rcases hμ with rfl | rfl
  · exact h1
  · rw [finrank_eigenspace_complexVolume_neg o hn hn0 1, h1]

include h in
/-- *The half-spinors of an arbitrary module*: in positive dimension, given a spinor module
{lean}`S`, the $`1`- and $`-1`-eigenspaces of $`\Gamma` on a module {lean}`E` each have dimension
$`2^{n / 2 - 1}` times the dimension of the multiplicity space $`\operatorname{Hom}_{C\ell}(S, E)`
of $`C\ell`-linear maps from $`S` to $`E`; the underlying isomorphism
$`E^\pm \simeq S^\pm \otimes \operatorname{Hom}_{C\ell}(S, E)` is
{name}`TauCeti.eigenspaceTensorEquivOfBijective` applied to {lean}`h`, {lean}`complexVolume Q o` and
$`\pm 1`.
-/
theorem finrank_eigenspace_complexVolume_eq_mul_finrank_linearMap (hn0 : n ≠ 0)
    {μ : ℂ} (hμ : μ = 1 ∨ μ = -1) :
    finrank ℂ ((Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) =
      2 ^ (n / 2 - 1) * finrank ℂ (S →ₗ[CliffordAlgebra (Q.baseChange ℂ)] E) := by
  have := Module.Finite.of_surjective_end _ h.2
  rw [finrank_eigenspace_eq_finrank_mul_finrank_linearMap_of_bijective_lsmul h,
    finrank_eigenspace_complexVolume_of_bijective_lsmul o hQ h hn0 hμ]

end Form

end CliffordAlgebra

namespace AlgHom

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {Q : QuadraticForm ℝ V} {S : Type*} [AddCommGroup S]
  [Module ℂ S] (ρ : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ S)
  (o : Orientation ℝ V (Fin n)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- *The chirality decomposition of a representation*: for $`Q(v) = -\|v\|^2`, the $`1`- and
$`-1`-eigenspaces of $`\rho(\Gamma)` are complementary. -/
theorem isCompl_eigenspace_complexVolume :
    IsCompl ((ρ (complexVolume Q o)).eigenspace 1) ((ρ (complexVolume Q o)).eigenspace (-1)) :=
  isCompl_eigenspace_one_neg_one two_ne_zero.isUnit (ρ.involutive_complexVolume o hQ)

/-- *The half-spin spaces of a spinor representation*: in positive dimension, the $`1`- and
$`-1`-eigenspaces of $`\rho(\Gamma)` for a bijective representation $`\rho`, a $`\mathbb{C}`-algebra
homomorphism from $`C\ell` to $`\operatorname{End}_{\mathbb{C}} S` both have dimension
$`2^{n / 2 - 1}`. -/
theorem finrank_eigenspace_complexVolume_of_bijective (hρ : Function.Bijective ρ) (hn0 : n ≠ 0)
    {μ : ℂ} (hμ : μ = 1 ∨ μ = -1) :
    finrank ℂ ((ρ (complexVolume Q o)).eigenspace μ) = 2 ^ (n / 2 - 1) := by
  let : Module (CliffordAlgebra (Q.baseChange ℂ)) S := Module.compHom S ρ.toRingHom
  have hsmul (a : CliffordAlgebra (Q.baseChange ℂ)) (s : S) : a • s = ρ a s := rfl
  have : IsScalarTower ℂ (CliffordAlgebra (Q.baseChange ℂ)) S :=
    ⟨fun c a s ↦ by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have hlsmul : (Algebra.lsmul ℂ ℂ S :
      CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] Module.End ℂ S) = ρ :=
    AlgHom.ext fun a ↦ LinearMap.ext fun s ↦ hsmul a s
  rw [← hlsmul]
  exact CliffordAlgebra.finrank_eigenspace_complexVolume_of_bijective_lsmul o hQ
    (hlsmul.symm ▸ hρ) hn0 hμ

end AlgHom
