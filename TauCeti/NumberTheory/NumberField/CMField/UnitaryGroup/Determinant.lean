/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of the adelic unitary groups as a norm-one idele

Let $`E` be a CM field, $`U` the ideles of $`E` of norm one to the maximal real subfield, and
$`G_f = U(1_n)(\mathbb{A}_f)` the finite adelic unitary group. The determinant of $`g \in G_f` is a
finite idele $`a` with $`a \cdot \operatorname{conj}(a) = 1`, so the idele with infinite components
$`1` and finite part $`\det g` is a point of $`U`.

More generally, for a sign vector $`s`, the determinant of $`g \in G(s)` has infinite component
$`\det g_{\infty}` and finite component $`\det g_f`, both of norm one, so it is a point of $`U` that
depends continuously on $`g`.

In rank one, $`G_f = U(1)(\mathbb{A}_f)` is commutative, and the finite part $`u \mapsto u_f` of a
norm-one idele, as a $`1 \times 1` matrix, is a continuous homomorphism $`U \to G_f` that is a left
inverse of the determinant.

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.detNormOne`: the determinant $`G_f \to U`,
  $`g \mapsto (1, \det g)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.ofNormOne`: the finite part
  $`U \to U(1)(\mathbb{A}_f)`, $`u \mapsto u_f`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.detNormOneIdele`:
  {forward (full := TauCeti.finiteAdelicUnitaryGroup.detNormOne)}`detNormOne` in rank one, with
  values in {name (full := TauCeti.GlobalNumberFields.normOneIdeles)}`normOneIdeles`.
* {forward}`TauCeti.adelicUnitaryGroup.det`: the determinant $`G(s) \to U`,
  $`g \mapsto (\det g_{\infty}, \det g_f)`.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.coe_det`: $`\det g` is the product of the ideles
  $`(\det g_{\infty}, 1)` and $`(1, \det g_f)`.
* {forward}`TauCeti.adelicUnitaryGroup.coe_det_ofFinite`,
  {forward}`TauCeti.adelicUnitaryGroup.coe_det_ofInfinite`: on $`G_f` the determinant is
  {forward (full := TauCeti.finiteAdelicUnitaryGroup.detNormOne)}`detNormOne`, and on
  $`G_{\infty}(s)` it is $`\det g_{\infty}` at the infinite places.
* {forward}`TauCeti.adelicUnitaryGroup.continuous_det`: the determinant of $`G(s)` is continuous.
* {forward}`TauCeti.adelicUnitaryGroup.det_negEquiv`: $`g \mapsto g^- \in G(-s)` keeps the
  determinant.

## Attribution

{forward}`TauCeti.adelicUnitaryGroup.det` and {forward}`TauCeti.adelicUnitaryGroup.continuous_det`
are ported from the source's determinant map of the adelic unitary group in
[src/Lib/Weil/DualPair/Defs.lean][Defs] and the source's continuity lemma for that determinant in
[src/Lib/Weil/DualPair/WeilAction.lean][WeilAction] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean).

[Defs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/Defs.lean
[WeilAction]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The determinant $`G_f \to U` of the finite adelic unitary group, $`g \mapsto (1, \det g)`: the
norm-one idele with infinite components $`1` and finite part $`\det g`. -/
def detNormOne : finiteAdelicUnitaryGroup E ι →*
    MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) :=
  ((IdeleGroup.ofFiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp (finiteAdelicUnitaryGroup E ι).subtype)).codRestrict _
    fun g ↦ ofFiniteIdele_mem_ker_ideleNormMap <| Units.ext <| by
      simpa using Unitary.mul_star_self_of_mem
        (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))

variable {E ι}

/-- The underlying idele of {lean}`detNormOne E ι g` has infinite components $`1` and finite part
$`\det g`.
-/
theorem coe_detNormOne (g : finiteAdelicUnitaryGroup E ι) :
    (detNormOne E ι g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofFiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL ι (FiniteAdeleRing (𝓞 E) E))) :=
  -- `detNormOne` is a `codRestrict` of this composite.
  (rfl)

section RankOne

/-- The finite adelic unitary group of rank one is commutative. -/
instance : IsMulCommutative (finiteAdelicUnitaryGroup E Unit) :=
  ⟨⟨fun g h ↦ Subtype.ext <| by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, GeneralLinearGroup.eq_scalar_det (g : GL Unit 𝔸ᶠ[E])]
    exact GeneralLinearGroup.scalar_commute _ _⟩⟩

variable (E) in
/-- The finite part $`u \mapsto u_f` of a norm-one idele, as a point of $`U(1)(\mathbb{A}_f)`. -/
def ofNormOne : normOneIdeles (maximalRealSubfield E) E →* finiteAdelicUnitaryGroup E Unit :=
  ((GeneralLinearGroup.scalar Unit).comp
      ((IdeleGroup.toFiniteIdele (𝓞 E) E).comp (normOneIdeles _ E).subtype)).codRestrict _
    fun x ↦ mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 <| by
      simpa [GeneralLinearGroup.coe_scalar] using
        (Matrix.UnitaryGroup.scalarHom Unit 𝔸ᶠ[E]
          ⟨_, toFiniteIdele_mem_unitary_of_mem_normOneIdeles x.property⟩).property

/-- The point {name}`ofNormOne` applied to $`E` and $`u` is the scalar matrix of the finite part of
$`u`. -/
@[simp]
theorem coe_ofNormOne (x : normOneIdeles (maximalRealSubfield E) E) :
    (ofNormOne E x : GL Unit 𝔸ᶠ[E]) =
      GeneralLinearGroup.scalar Unit (IdeleGroup.toFiniteIdele (𝓞 E) E x.val) :=
  (rfl)

variable (E) in
/-- The determinant $`g \mapsto (1, \det g)` of $`U(1)(\mathbb{A}_f)`, as a map to
{name}`normOneIdeles`: {name}`detNormOne` composed with the inclusion of the kernel of the norm into
{name}`normOneIdeles`, which is equal to it but not definitionally so outside its defining module.
-/
def detNormOneIdele : finiteAdelicUnitaryGroup E Unit →* normOneIdeles (maximalRealSubfield E) E :=
  (((ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker.subtype).comp
    (detNormOne E Unit)).codRestrict _ fun g ↦
      mem_normOneIdeles_iff.2 (MonoidHom.mem_ker.1 (detNormOne E Unit g).property)

/-- The underlying idele of {lean}`detNormOneIdele E g` is that of {lean}`detNormOne E Unit g`. -/
@[simp]
theorem coe_detNormOneIdele (g : finiteAdelicUnitaryGroup E Unit) :
    (detNormOneIdele E g : IdeleGroup (𝓞 E) E) = detNormOne E Unit g :=
  (rfl)

/-- The finite part of the determinant of a point of $`U(1)(\mathbb{A}_f)` is the point itself. -/
@[simp]
theorem ofNormOne_detNormOneIdele (g : finiteAdelicUnitaryGroup E Unit) :
    ofNormOne E (detNormOneIdele E g) = g := by
  refine Subtype.ext ?_
  rw [coe_ofNormOne, coe_detNormOneIdele, coe_detNormOne, IdeleGroup.toFiniteIdele_ofFiniteIdele]
  exact (GeneralLinearGroup.eq_scalar_det _).symm

/-- The finite part $`u \mapsto u_f` of a norm-one idele is continuous. -/
theorem continuous_ofNormOne : Continuous (ofNormOne E) := by
  have hf : Continuous fun x : normOneIdeles (maximalRealSubfield E) E ↦
      IdeleGroup.toFiniteIdele (𝓞 E) E x.val :=
    (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E).comp continuous_subtypeVal
  exact Continuous.subtype_mk (GeneralLinearGroup.continuous_scalar.comp hf) _

end RankOne

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.adelicUnitaryGroup

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

/-- The *determinant* $`G(s) \to U(1)(\mathbb{A})`: the norm-one idele with infinite component
$`\det g_{\infty}` and finite component $`\det g_f`. The finite factor is
{name (full := TauCeti.finiteAdelicUnitaryGroup.detNormOne)}`detNormOne` of the finite component. -/
def det : adelicUnitaryGroup E s →* normOneIdeles (maximalRealSubfield E) E :=
  ((IdeleGroup.ofInfiniteIdele (𝓞 E) E).comp
      (GeneralLinearGroup.det.comp ((MonoidHom.fst _ _).comp (adelicUnitaryGroup E s).subtype)) *
    (ideleNormMap (maximalRealSubfield E) E).toMonoidHom.ker.subtype.comp
      ((finiteAdelicUnitaryGroup.detNormOne E n).comp (finitePart E s))).codRestrict _ fun g ↦
    mul_mem (ofInfiniteIdele_mem_ker_ideleNormMap (Units.ext
        (Unitary.mem_iff_self_mul_star.1 (det_mem_unitary_of_mem_unitaryGroupOf
          (isUnit_diagonal_intCast_units s) g.property.1))))
      (finiteAdelicUnitaryGroup.detNormOne E n (finitePart E s g)).property

variable {E s}

/-- The underlying idele of $`\det g` is the product of the idele with infinite component
$`\det g_{\infty}` and finite components $`1` and the idele with infinite components $`1` and finite
part $`\det g_f`. -/
theorem coe_det (g : adelicUnitaryGroup E s) :
    (det E s g : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2) := by
  -- The finite factor is `detNormOne` of the finite component; unfolding `det` then leaves the
  -- product of its two factors.
  rw [← coe_finitePart, ← finiteAdelicUnitaryGroup.coe_detNormOne]
  simp [det]

/-- $`g \mapsto g^-` keeps the determinant. -/
@[simp]
theorem det_negEquiv (g : adelicUnitaryGroup E s) : det E (-s) (negEquiv E s g) = det E s g :=
  Subtype.ext (by rw [coe_det, coe_det, coe_negEquiv])

/-- The infinite component of $`\det g` is $`\det g_{\infty}`. -/
@[simp]
theorem units_map_fst_det (g : adelicUnitaryGroup E s) :
    Units.map (MonoidHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]) (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 := by
  ext1
  simp [coe_det]

/-- The finite component of $`\det g` is $`\det g_f`. -/
@[simp]
theorem toFiniteIdele_det (g : adelicUnitaryGroup E s) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (det E s g : IdeleGroup (𝓞 E) E) =
      GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 := by
  ext1
  simp [coe_det]

/-- On the finite adelic unitary group $`G_f \subseteq G(s)`, the determinant is
{name (full := TauCeti.finiteAdelicUnitaryGroup.detNormOne)}`detNormOne`:
$`\det (1, g) = (1, \det g)`. -/
@[simp]
theorem coe_det_ofFinite (g : finiteAdelicUnitaryGroup E n) :
    (det E s (ofFinite E s g) : IdeleGroup (𝓞 E) E) =
      finiteAdelicUnitaryGroup.detNormOne E n g := by
  rw [finiteAdelicUnitaryGroup.coe_detNormOne]
  simp [coe_det]

/-- On the archimedean unitary group $`G_{\infty}(s) \subseteq G(s)`, the determinant of $`(g, 1)`
is the idele with infinite component $`\det g` and finite components $`1`. -/
@[simp]
theorem coe_det_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    (det E s (ofInfinite E s g) : IdeleGroup (𝓞 E) E) =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det (g : GL n (InfiniteAdeleRing E))) := by
  simp [coe_det]

/-- The determinant $`G(s) \to U(1)(\mathbb{A})` is continuous. -/
@[fun_prop]
theorem continuous_det : Continuous (det E s) := by
  have hg : Continuous fun g : adelicUnitaryGroup E s ↦
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) := continuous_subtypeVal
  exact continuous_induced_rng.2
    ((((IdeleGroup.continuous_ofInfiniteIdele (𝓞 E) E).comp
        (Matrix.GeneralLinearGroup.continuous_det.comp hg.fst)).mul
      ((IdeleGroup.continuous_ofFiniteIdele (𝓞 E) E).comp
        (Matrix.GeneralLinearGroup.continuous_det.comp hg.snd))).congr fun g ↦ (coe_det g).symm)

end TauCeti.adelicUnitaryGroup
