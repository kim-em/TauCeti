/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import TauCeti.Algebra.Vertex.Reconstruction
public import TauCeti.Algebra.Vertex.Subalgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertex algebra structure on the vacuum module

Let $`V = U / I_0` be the vacuum module of the residue central extension
$`\hat{\mathfrak{g}} = L((t)) \oplus R K` of an invariant symmetric form $`\Phi` at the central
value $`a` ({name}`TauCeti.CurrentAlgebra.VacuumModule`), with vacuum $`|0\rangle`, translation
operator $`T = -d/dt` and current fields $`J^x(z) = \sum_n x_n z^{-n-1}`. For $`a = 1` and
$`\Phi = -\kappa` this is the vacuum module $`V_{\kappa}(\mathfrak{g})` of the affine Kac--Moody
algebra at level $`\kappa`.

The current fields are translation covariant, $`[T, J^x(z)] = \partial_z J^x(z)`, and mutually local
of order $`2`. They also generate $`V` from the vacuum: an $`R`-submodule containing $`|0\rangle`
and stable under every mode $`x_n` is all of $`V`
({name}`TauCeti.CurrentAlgebra.eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem`). So
when $`V` has unique divisibility, for instance over a $`\mathbb{Q}`-algebra, the reconstruction
theorem {name}`TauCeti.existsUnique_formalVertexAxioms` gives a unique formal vertex algebra on $`V`
with vacuum $`|0\rangle`, translation $`T` and

$`Y(x_{-1}|0\rangle, z) = J^x(z)`

({forward}`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`). This is the *affine vertex algebra*
$`V_{\kappa}(\mathfrak{g})`. Its fields are iterated $`n`-th products of current fields,
$`Y(x_n b, z) = J^x(z)_{(n)} Y(b, z)`, so the modes of $`Y(x_{-1}|0\rangle, z)` are the modes
$`x_n`, and the field of every PBW monomial $`x^1_{n1} \cdots x^k_{nk}|0\rangle` is obtained from
the current fields by $`k` such products.

In particular the products of the generating states $`x_{-1}|0\rangle` in this vertex algebra are
the vacuum module identities of {module}`TauCeti.Algebra.Lie.Current.Vacuum.Basic`:

* $`x_0 y_{-1}|0\rangle = [x, y]_{-1}|0\rangle`
  ({name}`TauCeti.CurrentAlgebra.ncoeff_zero_currentField_ncoeff_currentField_vacuum`);
* $`x_1 y_{-1}|0\rangle = -a \Phi(x, y) |0\rangle`
  ({name}`TauCeti.CurrentAlgebra.ncoeff_one_currentField_ncoeff_currentField_vacuum`);
* $`x_n y_{-1}|0\rangle = 0` for $`n \ge 2`
  ({name}`TauCeti.CurrentAlgebra.ncoeff_currentField_ncoeff_currentField_vacuum_eq_zero_of_two_le`).

With $`\Phi = -\kappa` and $`a = 1` these are the operator product expansion
$`J^x(z) J^y(w) \sim \kappa(x, y) / (z - w)^2 + J^{[x, y]}(w) / (z - w)` of the affine vertex
algebra.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`: the affine vertex algebra structure on
  the vacuum module.

## Main results

* {forward}`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum`:
  $`Y(x_{-1}|0\rangle, z) = J^x(z)`.
* {forward}`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms_field_ncoeff_currentField_apply`:
  $`Y(x_n b, z) = J^x(z)_{(n)} Y(b, z)`.
* {forward}`TauCeti.CurrentAlgebra.eq_vacuumFormalVertexAxioms`: any formal vertex algebra on the
  vacuum module with vacuum $`|0\rangle`, translation $`T` and $`Y(x_{-1}|0\rangle, z) = J^x(z)` is
  the affine one.

## References

* E. Frenkel, D. Ben-Zvi, _Vertex Algebras and Algebraic Curves_, 2nd ed., §2.4, for the affine
  vertex algebra structure on the vacuum module and its operator product expansion.
* E. Frenkel, _Langlands Correspondence for Loop Groups_, §§2.2.4–2.2.5 and Theorem 2.2.2, for
  the vertex algebra $`V_{\kappa}(\mathfrak{g})` obtained from the reconstruction theorem.
* V. Kac, _Vertex Algebras for Beginners_, 2nd ed., §4.7, for the affine vertex algebras.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra VertexOperator
open LieAlgebra.ofTwoCocycle (centralElement)
open TauCeti.FormalVertexAxioms.VertexSubalgebra

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Vacuum

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "J" => currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

/-! ### The affine vertex algebra -/

variable [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

/-- The *affine vertex algebra* structure on the vacuum module: the formal vertex algebra
reconstructed from the current fields, with vacuum $`|0\rangle`, translation $`T = -d/dt` and
$`Y(x_{-1}|0\rangle, z) = J^x(z)`. It exists when the vacuum module has unique divisibility, for
instance over a $`\mathbb{Q}`-algebra. -/
def vacuumFormalVertexAxioms : FormalVertexAxioms R (VacuumModule Φ hΦ hΦs a) :=
  FormalVertexAxioms.ofGeneratingFields (F := J) vacuumTranslation_vacuum
    (fun x n ↦ by
      rw [lie_vacuumTranslation_ncoeff_currentField, ncoeff_derivative, neg_smul]
      ext v
      simp [← Int.cast_smul_eq_zsmul R])
    (fun x y ↦ ⟨2, isLocalOfOrder_currentField_envelopingAction Φ hΦ hΦs a
      (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0) x y⟩)
    (fun _ hvac hW ↦ eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem hvac hW)

/-- The vacuum of the affine vertex algebra is the vacuum vector $`|0\rangle`. -/
@[simp]
theorem vacuumFormalVertexAxioms_vacuum :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).vacuum = vacuum Φ hΦ hΦs a :=
  FormalVertexAxioms.ofGeneratingFields_vacuum ..

/-- The translation operator of the affine vertex algebra is $`T = -d/dt`. -/
@[simp]
theorem vacuumFormalVertexAxioms_translation :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).translation = vacuumTranslation Φ hΦ hΦs a :=
  FormalVertexAxioms.ofGeneratingFields_translation ..

-- Not a simp lemma: the simp normal form of a mode `J^x[[n]]` is the action of its current
-- (`ncoeff_currentField`).
/-- The field of the generating state $`x_{-1}|0\rangle` is the current field:
$`Y(x_{-1}|0\rangle, z) = J^x(z)`. -/
theorem vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum (x : L) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).field (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) = J x :=
  FormalVertexAxioms.ofGeneratingFields_field_ncoeff_neg_one_apply_vacuum ..

/-- The fields of the affine vertex algebra are iterated products of current fields:
$`Y(x_n b, z) = J^x(z)_{(n)} Y(b, z)`. -/
theorem vacuumFormalVertexAxioms_field_ncoeff_currentField_apply (x : L) (n : ℤ)
    (b : VacuumModule Φ hΦ hΦs a) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).field (((J x)[[n]]) b) =
      nthProduct n (J x) ((vacuumFormalVertexAxioms Φ hΦ hΦs a).field b) :=
  FormalVertexAxioms.ofGeneratingFields_field_ncoeff_apply ..

variable {Φ hΦ hΦs a} in
/-- *Uniqueness of the affine vertex algebra.* A formal vertex algebra on the vacuum module with
vacuum $`|0\rangle`, translation $`T = -d/dt` and $`Y(x_{-1}|0\rangle, z) = J^x(z)` for every $`x`
is {name}`vacuumFormalVertexAxioms`. -/
theorem eq_vacuumFormalVertexAxioms {A : FormalVertexAxioms R (VacuumModule Φ hΦ hΦs a)}
    (hvac : A.vacuum = vacuum Φ hΦ hΦs a) (htr : A.translation = vacuumTranslation Φ hΦ hΦs a)
    (hJ : ∀ x : L, A.field (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) = J x) :
    A = vacuumFormalVertexAxioms Φ hΦ hΦs a :=
  FormalVertexAxioms.eq_ofGeneratingFields _ _ _ _ hvac htr hJ

/-- The currents applied to the vacuum generate the affine vacuum vertex algebra, at every
central value, including zero. -/
theorem adjoin_current_vacuum_eq_top :
    adjoin (vacuumFormalVertexAxioms Φ hΦ hΦs a)
      (Set.range fun x : L ↦ ((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) = ⊤ := by
  let S := adjoin (vacuumFormalVertexAxioms Φ hΦ hΦs a)
    (Set.range fun x : L ↦ ((J x)[[-1]]) (vacuum Φ hΦ hΦs a))
  have hS : S.toSubmodule = ⊤ :=
    eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem
      (by simpa using S.vacuum_mem)
      (fun x n v hv ↦ by
        rw [← vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum Φ hΦ hΦs a x]
        exact S.ncoeff_field_apply_mem n (subset_adjoin _ ⟨x, rfl⟩) hv)
  apply FormalVertexAxioms.VertexSubalgebra.toSubmodule_injective
  simpa [S] using hS

end Vacuum

/-! ### $`\mathbb{Q}`-algebras -/

variable {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

/-- Over a $`\mathbb{Q}`-algebra the vacuum module has unique divisibility, so it carries the affine
vertex algebra structure {name}`vacuumFormalVertexAxioms`. -/
instance : HasUniqueDiv (VacuumModule Φ hΦ hΦs a) :=
  letI : Module ℚ (VacuumModule Φ hΦ hΦs a) := Module.compHom _ (algebraMap ℚ R)
  HasUniqueDiv.of_module_rat _

end TauCeti.CurrentAlgebra
