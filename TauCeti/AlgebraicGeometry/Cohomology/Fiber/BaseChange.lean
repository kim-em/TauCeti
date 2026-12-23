/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fiber
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.AlgebraicGeometry.ResidueField

set_option doc.verso true

/-!
# Cohomology of fibres under arbitrary base change

The residue-field fibre of a base-changed family is the extension of the original fibre
along the induced map of residue fields. Thus its quasi-coherent cohomology is the scalar
extension of the original fibre cohomology, in every degree. The base change of the family
need not be flat. Quasi-compactness and quasi-separatedness suffice for the family.

The comparison uses the existing scheme-module cohomology and its canonical residue-field
actions. It does not assert the higher-direct-image sheaf base-change theorem.

Two special cases identify the fibre cohomology with more familiar groups. Over the spectrum of a
field $`K`, the fibre at the unique point has the same finrank as the cohomology of the family
itself over $`K`. Over $`\operatorname{Spec} R`, the fibre at a prime $`p` has the same finrank as
the cohomology of the pullback along
$`\operatorname{Spec} \kappa(p) \longrightarrow \operatorname{Spec} R`. This is the form used by the
affine semicontinuity theorems.

## References

* The Stacks Project, Lemma 30.5.2 (tag 02KH).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules TensorProduct
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

namespace AlgebraicGeometry.Scheme.Modules

/-- The natural-valued finrank of cohomology on a scheme-theoretic fibre. It is zero for
cohomology that is not finite-dimensional, and agrees with its usual dimension when it is
finite-dimensional. -/
def fiberCohomologyFinrank (M : X.Modules) (f : X ⟶ S) (n : ℕ) (s : S) : ℕ :=
  letI := f.fiberOverSpecResidueField s
  Module.finrank (S.residueField s)
    (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n)

/-- The fibre cohomology finrank uses the canonical residue-field action on the pulled-back
sheaf. -/
theorem fiberCohomologyFinrank_def (M : X.Modules) (f : X ⟶ S) (n : ℕ) (s : S) :
    fiberCohomologyFinrank M f n s =
      letI := f.fiberOverSpecResidueField s
      Module.finrank (S.residueField s)
        (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) := by rfl

/-- Isomorphic coefficient sheaves have the same fibre cohomology finranks. -/
theorem fiberCohomologyFinrank_congr {M N : X.Modules} (e : M ≅ N) (f : X ⟶ S) (n : ℕ) :
    fiberCohomologyFinrank M f n = fiberCohomologyFinrank N f n := by
  funext s
  let := f.fiberOverSpecResidueField s
  exact finrank_cohomology_congr _ ((Scheme.Modules.pullback (f.fiberι s)).mapIso e) n

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.IsPullback

/-- *Fibre cohomology under arbitrary base change.* The canonical scalar extension of
$`H^n(X_s, M_s)` is $`H^n(X'_{s'}, (g'^* M)_{s'})`. The base map {lean}`g` need not be flat. -/
def fiberCohomologyBaseChangeLinearEquiv (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    letI := f.fiberOverSpecResidueField (g s')
    letI := f'.fiberOverSpecResidueField s'
    letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
      (g.residueFieldMap s').hom.toAlgebra
    S'.residueField s' ⊗[S.residueField (g s')]
        Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n ≃ₗ[S'.residueField s']
      Cohomology ((Scheme.Modules.pullback (f'.fiberι s')).obj
        ((Scheme.Modules.pullback g').obj M)) n := by
  letI := f.fiberOverSpecResidueField (g s')
  letI := f'.fiberOverSpecResidueField s'
  letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  exact (cohomologyBaseChangeLinearEquiv
    (R := S.residueField (g s')) (R' := S'.residueField s')
    (H.isPullback_fiberBaseChangeMap s')
    ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n).trans
      (cohomologyBaseLinearEquivOfIso (S'.residueField s')
        (CategoryTheory.CommSq.fiberBaseChangeCoefficientIso H.toCommSq M s') n)

/-- The fibre cohomology comparison sends a pure tensor to the scalar multiple of pullback,
transported through the canonical identification of the two coefficient pullbacks. -/
@[simp]
lemma fiberCohomologyBaseChangeLinearEquiv_tmul (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    letI := f.fiberOverSpecResidueField (g s')
    letI := f'.fiberOverSpecResidueField s'
    letI : Algebra (S.residueField (g s')) (S'.residueField s') :=
      (g.residueFieldMap s').hom.toAlgebra
    ∀ (r' : S'.residueField s')
      (x : Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n),
      fiberCohomologyBaseChangeLinearEquiv H M n s' (r' ⊗ₜ x) =
        r' • cohomologyMapBaseLinear (S'.residueField s') (f'.fiber s')
          (CategoryTheory.CommSq.fiberBaseChangeCoefficientIso H.toCommSq M s').hom n
            ((CategoryTheory.CommSq.fiberBaseChangeMap H.toCommSq s').cohomologyPullback
              ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n x) := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  intro r' x
  rw [fiberCohomologyBaseChangeLinearEquiv, LinearEquiv.trans_apply,
    cohomologyBaseChangeLinearEquiv_tmul (H.isPullback_fiberBaseChangeMap s'),
    cohomologyBaseLinearEquivOfIso_apply]
  exact (cohomologyMapBaseLinear (S'.residueField s') (f'.fiber s')
    (H.toCommSq.fiberBaseChangeCoefficientIso M s').hom n).map_smul r' _

/-- Fibre cohomology finranks are invariant under arbitrary base change. When the two cohomology
modules are finite-dimensional, this is the corresponding equality of dimensions; otherwise
{name}`Module.finrank` uses its zero convention. -/
theorem fiberCohomologyFinrank_baseChange (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    fiberCohomologyFinrank ((Scheme.Modules.pullback g').obj M) f' n s' =
      fiberCohomologyFinrank M f n (g s') := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_def,
    AlgebraicGeometry.Scheme.Modules.fiberCohomologyFinrank_def,
    ← (fiberCohomologyBaseChangeLinearEquiv H M n s').finrank_eq,
    Module.finrank_baseChange]

/-- Vanishing of fibre cohomology can be checked after any extension of the base point.
In particular, passing from a residue-field fibre to a geometric fibre detects vanishing. This
statement is independent of the finrank zero convention for infinite-dimensional modules. -/
theorem subsingleton_cohomology_fiber_baseChange_iff (H : IsPullback g' f' f g)
    (M : X.Modules) (n : ℕ) (s' : S')
    [CompactSpace (f.fiber (g s'))] [QuasiSeparatedSpace (f.fiber (g s'))]
    [((Scheme.Modules.pullback (f.fiberι (g s'))).obj M).IsQuasicoherent] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f'.fiberι s')).obj
        ((Scheme.Modules.pullback g').obj M)) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι (g s'))).obj M) n) := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  rw [← (fiberCohomologyBaseChangeLinearEquiv H M n s').toEquiv.subsingleton_congr]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Modules

section Field

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] (N : Y.Modules)
  (s : Spec (.of K))

/-- Over the spectrum of a field {lean}`K`, the fibre of $`Y \longrightarrow \operatorname{Spec} K`
at its point is the base change of {lean}`Y` along the isomorphism
$`\operatorname{Spec} \kappa(s) \cong \operatorname{Spec} K`, written as the spectrum of a ring map
$`K \longrightarrow \kappa(s)` whose spectrum is the canonical morphism, such as the one of
{name}`AlgebraicGeometry.Spec.exists_algebra_residueField`. -/
private lemma isPullback_fiberι_of_field [Algebra K ((Spec (.of K)).residueField s)]
    (he : Spec.map (CommRingCat.ofHom (algebraMap K ((Spec (.of K)).residueField s))) =
      (Spec (.of K)).fromSpecResidueField s) :
    letI := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
    IsPullback ((Y ↘ Spec (.of K)).fiberι s)
      ((Y ↘ Spec (.of K)).fiber s ↘ Spec (.of ((Spec (.of K)).residueField s)))
      (Y ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K ((Spec (.of K)).residueField s)))) := by
  rw [he]
  exact IsPullback.of_hasPullback _ _

variable [CompactSpace Y] [QuasiSeparatedSpace Y] [N.IsQuasicoherent]

/-- *Fibre cohomology over a field.* For a quasi-compact quasi-separated scheme {lean}`Y` over a
field {lean}`K`, the fibre cohomology finrank of $`Y \longrightarrow \operatorname{Spec} K` at the
point of $`\operatorname{Spec} K` is the dimension of $`H^n(Y, N)` over {lean}`K`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology (n : ℕ) :
    fiberCohomologyFinrank N (Y ↘ Spec (.of K)) n s = Module.finrank K (Cohomology N n) := by
  let := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
  obtain ⟨_, -, he⟩ := Spec.exists_algebra_residueField s
  rw [fiberCohomologyFinrank_def]
  exact finrank_cohomology_pullback_eq_of_isPullback (isPullback_fiberι_of_field s he) N n

/-- *Fibre cohomology over a field vanishes exactly when $`H^n(Y, N)` does.* For a quasi-compact
quasi-separated scheme {lean}`Y` over a field {lean}`K`, the cohomology of {lean}`N` on the fibre of
$`Y \longrightarrow \operatorname{Spec} K` at the point of $`\operatorname{Spec} K` vanishes if and
only if $`H^n(Y, N)` vanishes. -/
theorem subsingleton_cohomology_fiber_iff_of_field (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((Y ↘ Spec (.of K)).fiberι s)).obj N) n) ↔
      Subsingleton (Cohomology N n) := by
  let := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
  obtain ⟨_, -, he⟩ := Spec.exists_algebra_residueField s
  exact subsingleton_cohomology_pullback_iff_of_isPullback (isPullback_fiberι_of_field s he) N n

end Field

section Spec

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [QuasiCompact (X ↘ Spec (.of R))] [QuasiSeparated (X ↘ Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] (p : PrimeSpectrum R)

/-- The base change of a quasi-compact quasi-separated scheme over $`\operatorname{Spec} R` to the
residue field of a prime is quasi-compact and quasi-separated. -/
private lemma compactSpace_quasiSeparatedSpace_pullback :
    CompactSpace ↥(Limits.pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) ∧
      QuasiSeparatedSpace ↥(Limits.pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (X ↘ Spec (.of R)) ξ),
    quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.snd (X ↘ Spec (.of R)) ξ)⟩

/-- *Fibre cohomology over a prime.* For a quasi-compact quasi-separated scheme {lean}`X` over
$`\operatorname{Spec} R` and a prime {lean}`p` of {lean}`R`, the fibre cohomology finrank of
$`X \longrightarrow \operatorname{Spec} R` at {lean}`p` is the dimension over $`\kappa(p)` of the
cohomology of the base change of {lean}`M` along
$`\operatorname{Spec} \kappa(p) \longrightarrow \operatorname{Spec} R`. -/
theorem fiberCohomologyFinrank_eq_finrank_cohomology_pullback (n : ℕ) :
    fiberCohomologyFinrank M (X ↘ Spec (.of R)) n p =
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  obtain ⟨_, _⟩ := compactSpace_quasiSeparatedSpace_pullback (X := X) p
  have h := (IsPullback.of_hasPullback (X ↘ Spec (.of R)) ξ).fiberCohomologyFinrank_baseChange M n
    (IsLocalRing.closedPoint p.asIdeal.ResidueField)
  rw [Spec.map_algebraMap_residueField_closedPoint p] at h
  rw [← h]
  exact fiberCohomologyFinrank_eq_finrank_cohomology _ _ n

/-- *Fibre cohomology over a prime vanishes exactly when that of the concrete fibre does.* For a
quasi-compact quasi-separated scheme {lean}`X` over $`\operatorname{Spec} R` and a prime {lean}`p`
of {lean}`R`, the cohomology of {lean}`M` on the fibre of $`X \longrightarrow \operatorname{Spec} R`
at {lean}`p` vanishes if and only if the cohomology of the base change of {lean}`M` along
$`\operatorname{Spec} \kappa(p) \longrightarrow \operatorname{Spec} R` does. -/
theorem subsingleton_cohomology_fiber_iff_cohomology_pullback (n : ℕ) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj M) n) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  obtain ⟨_, _⟩ := compactSpace_quasiSeparatedSpace_pullback (X := X) p
  have h := IsPullback.subsingleton_cohomology_fiber_baseChange_iff
    (IsPullback.of_hasPullback (X ↘ Spec (.of R)) ξ) M n
    (IsLocalRing.closedPoint p.asIdeal.ResidueField)
  rw [Spec.map_algebraMap_residueField_closedPoint p] at h
  exact h.symm.trans (subsingleton_cohomology_fiber_iff_of_field (K := p.asIdeal.ResidueField)
    ((Scheme.Modules.pullback (Limits.pullback.fst (X ↘ Spec (.of R)) ξ)).obj M)
    (IsLocalRing.closedPoint p.asIdeal.ResidueField) n)

end Spec

end AlgebraicGeometry.Scheme.Modules
