/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.DisjointGlue
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import TauCeti.AlgebraicGeometry.Limits.Sigma
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher direct images along $`\coprod_n \mathbb{P}^n \to \coprod_n \operatorname{Spec} R` in every
degree

Let $`R` be a nonzero commutative ring, $`S = \coprod_{n \ge 0} \operatorname{Spec} R` and
$`f : \coprod_{n \ge 0} \mathbb{P}^n_R \to S` the coproduct of the structure morphisms of the
projective spaces $`\mathbb{P}^n_R = \operatorname{Proj} (\operatorname{Sym} (R^{n+1}))`. Then $`f`
is quasi-compact and quasi-separated, since both properties are local on the target
({name}`AlgebraicGeometry.IsZariskiLocalAtTarget.sigmaMap_iff`), but the base $`S` is not
quasi-compact. The module $`F` on $`\coprod_n \mathbb{P}^n_R` that is $`\mathcal{O}(-n-1)` on the
component $`\mathbb{P}^n_R` has $`R^n f_* F \ne 0` for every $`n`: over the component
$`\operatorname{Spec} R` of index $`n`, the sections of $`R^n f_* F` are
$`H^n(\mathbb{P}^n_R, \mathcal{O}(-n-1))`
({name}`AlgebraicGeometry.Scheme.Hom.nontrivial_higherDirectImage_disjointGlue`), which is nonzero,
by the top cohomology of projective space for $`n \ge 1` and by the sections of $`\mathcal{O}(-1)`
on $`\mathbb{P}^0_R = \operatorname{Spec} R` for $`n = 0`. This shows that no uniform vanishing
bound holds for qcqs morphisms to a base that is not quasi-compact.

* {forward}`TauCeti.AlgebraicGeometry.DisjointProjectiveSpacesExample.toSigma`: the morphism $`f`.
* {forward}`TauCeti.AlgebraicGeometry.DisjointProjectiveSpacesExample.twist`: the module $`F`.
* {forward}`TauCeti.AlgebraicGeometry.DisjointProjectiveSpacesExample.nontrivial_higherDirectImage_twist`:
  for every $`n`, $`R^n f_* F` has a nonzero section over the $`n`-th component of $`S`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped Function

universe u

namespace TauCeti.AlgebraicGeometry.DisjointProjectiveSpacesExample

variable (R : Type u) [CommRing R]

/-- The projective space $`\mathbb{P}^n_R = \operatorname{Proj} (\operatorname{Sym} (R^{n+1}))`. -/
abbrev projSpace (n : ℕ) : Scheme.{u} :=
  Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))

/-- The structure morphism $`\mathbb{P}^n_R \longrightarrow \operatorname{Spec} R`. -/
abbrev projSpaceToSpec (n : ℕ) : projSpace R n ⟶ Spec (.of R) :=
  Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))

/-- The coproduct $`\coprod_{n \ge 0} \mathbb{P}^n_R \to \coprod_{n \ge 0} \operatorname{Spec} R` of
the structure morphisms. -/
abbrev toSigma : ∐ projSpace R ⟶ ∐ fun _ : ℕ ↦ Spec (.of R) :=
  Limits.Sigma.map (projSpaceToSpec R)

/-- The {lean}`n`-th component of $`\coprod_{n \ge 0} \operatorname{Spec} R`, indexed by
{lean}`ULift ℕ` since modules prescribed on a disjoint cover are indexed by a type in the universe
of the schemes. -/
abbrev component (n : ULift.{u} ℕ) : (∐ fun _ : ℕ ↦ Spec (.of R)).Opens :=
  (Sigma.ι (fun _ : ℕ ↦ Spec (.of R)) n.down).opensRange

/-- The components of $`\coprod_n \operatorname{Spec} R` are pairwise disjoint. -/
lemma pairwise_disjoint_component : Pairwise (Disjoint on (component R)) :=
  fun i j h ↦ disjoint_opensRange_sigmaι (fun _ : ℕ ↦ Spec (.of R)) i.down j.down
    fun e ↦ h (ULift.ext e)

/-- The components of $`\coprod_n \operatorname{Spec} R` cover it. -/
lemma iSup_component : ⨆ n, component R n = ⊤ :=
  (ULift.down_surjective.iSup_comp fun n ↦
    (Sigma.ι (fun _ : ℕ ↦ Spec (.of R)) n).opensRange).trans
    (sigmaOpenCover fun _ : ℕ ↦ Spec (.of R)).iSup_opensRange

/-- The components of $`\coprod_n \operatorname{Spec} R` are affine. -/
lemma isAffineOpen_component (n : ULift.{u} ℕ) : IsAffineOpen (component R n) :=
  isAffineOpen_opensRange _

/-- The morphism $`\coprod_n \mathbb{P}^n_R \to \coprod_n \operatorname{Spec} R` is quasi-compact,
since each $`\mathbb{P}^n_R` is. -/
instance instQuasiCompactToSigma : QuasiCompact (toSigma R) :=
  (IsZariskiLocalAtTarget.sigmaMap_iff (projSpaceToSpec R) @QuasiCompact).mpr fun _ ↦ inferInstance

/-- The morphism $`\coprod_n \mathbb{P}^n_R \to \coprod_n \operatorname{Spec} R` is quasi-separated,
since each $`\mathbb{P}^n_R` is separated. -/
instance instQuasiSeparatedToSigma : QuasiSeparated (toSigma R) :=
  (IsZariskiLocalAtTarget.sigmaMap_iff (projSpaceToSpec R) @QuasiSeparated).mpr fun _ ↦ by
    rw [projSpaceToSpec, Proj.toSpecCoeff_def]
    infer_instance

/-- The preimage of the {lean}`n`-th component of the base is identified with $`\mathbb{P}^n_R`. -/
def preimageComponentIso (n : ULift.{u} ℕ) :
    (toSigma R ⁻¹ᵁ component R n).toScheme ≅ projSpace R n.down :=
  Scheme.isoOfEq _ (sigmaMap_preimage_opensRange_sigmaι (projSpaceToSpec R) n.down) ≪≫
    (Scheme.Hom.isoOpensRange (Sigma.ι (projSpace R) n.down)).symm

/-- The module on the preimage of the {lean}`n`-th component that corresponds to
$`\mathcal{O}(-n-1)` on $`\mathbb{P}^n_R`. -/
abbrev twistOn (n : ULift.{u} ℕ) : (toSigma R ⁻¹ᵁ component R n).toScheme.Modules :=
  (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n.down + 1) → R))
    (-((n.down + 1 : ℕ) : ℤ))).restrict (preimageComponentIso R n).hom

/-- The module on $`\coprod_{n \ge 0} \mathbb{P}^n_R` that is $`\mathcal{O}(-n-1)` on the component
$`\mathbb{P}^n_R`.
-/
abbrev twist : (∐ projSpace R).Modules :=
  disjointGlue _ (twistOn R)

/-- Over a nonzero ring, $`H^n` of {lean}`twistOn R n` is nonzero, as
$`H^n(\mathbb{P}^n_R, \mathcal{O}(-n-1))` is. -/
lemma nontrivial_cohomology_twistOn [Nontrivial R] (n : ULift.{u} ℕ) :
    Nontrivial (Cohomology (twistOn R n) n.down) := by
  have := (Pi.basisFun R (Fin (n.down + 1))).nontrivial_cohomology_top_twistingSheaf_of_le_neg_card
    (Fintype.card_fin _) le_rfl
  let ψ := (preimageComponentIso R n).hom
  let M := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n.down + 1) → R))
    (-((n.down + 1 : ℕ) : ℤ))
  have e := (Scheme.Modules.cohomologyOnOpensRangeIso ψ M n.down).symm ≪≫
    eqToIso (congrArg (cohomologyOn M n.down) (Scheme.Hom.opensRange_of_isIso ψ)) ≪≫
      cohomologyOnTopIso M n.down
  exact e.addCommGroupIsoToAddEquiv.toEquiv.nontrivial

/-- *Nonzero higher direct images in every degree.* For a nonzero ring {lean}`R` and every
{lean}`n`, the higher direct image $`R^n f_* F` along
$`f : \coprod_n \mathbb{P}^n_R \to \coprod_n \operatorname{Spec} R` of the module $`F` that is
$`\mathcal{O}(-n-1)` on $`\mathbb{P}^n_R` has a nonzero section over the {lean}`n`-th component of
the base. -/
theorem nontrivial_higherDirectImage_twist [Nontrivial R] (n : ℕ) :
    Nontrivial Γ(((toSigma R).higherDirectImage n).obj (twist R), component R ⟨n⟩) :=
  have := nontrivial_cohomology_twistOn R ⟨n⟩
  (toSigma R).nontrivial_higherDirectImage_disjointGlue (pairwise_disjoint_component R)
    (iSup_component R) (twistOn R) n ⟨n⟩ (isAffineOpen_component R ⟨n⟩)

end TauCeti.AlgebraicGeometry.DisjointProjectiveSpacesExample
