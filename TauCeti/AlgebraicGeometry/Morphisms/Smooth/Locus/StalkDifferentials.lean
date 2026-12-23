/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
import TauCeti.RingTheory.Kaehler.MapSemilinear
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Differentials at the stalks of the smooth locus of dimension $`d`

Let $`X` be a scheme locally of finite presentation over $`\operatorname{Spec} k`. At a point $`x`
of the smooth locus of dimension $`d`, $`X_{\mathrm{sm}}^{(d)}`, the Kähler differentials
$`\Omega_{\mathcal{O}_{X,x}/k}` of the local ring form a free $`\mathcal{O}_{X,x}`-module of rank
$`d`.

On the open subscheme $`V = X_{\mathrm{sm}}^{(d)}` the sheaf $`\Omega_{V/k}` is finite locally free
of rank $`d`, so its stalk at $`x`, which is $`\Omega_{\mathcal{O}_{V,x}/k}`, is free of rank $`d`.
The inclusion $`V \longrightarrow X` is an open immersion over $`\operatorname{Spec} k`, so it
identifies the local rings $`\mathcal{O}_{X,x}` and $`\mathcal{O}_{V,x}` as $`k`-algebras, and the
Kähler differentials with them.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim`
  and
  {forward}`TauCeti.AlgebraicGeometry.finrank_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim`: at
  a point of $`X_{\mathrm{sm}}^{(d)}`, $`\Omega_{\mathcal{O}_{X,x}/k} \cong \mathcal{O}_{X,x}^d`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable (k : Type u) [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of k))]

/-- *The differentials at a point of the smooth locus of dimension {lean}`d` are free of rank
{lean}`d`.* At a point {lean}`x` of $`X_{\mathrm{sm}}^{(d)}`, $`\Omega_{\mathcal{O}_{X,x}/k}` is
isomorphic to $`\mathcal{O}_{X,x}^d`. -/
theorem nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim {d : ℕ} {x : X}
    (hx : x ∈ smoothLocusOfDim k X d) :
    Nonempty (Ω[X.presheaf.stalk x⁄k] ≃ₗ[X.presheaf.stalk x] (Fin d → X.presheaf.stalk x)) := by
  let v : (smoothLocusOfDim k X d).toScheme := ⟨x, hx⟩
  -- On `V = X_sm^{(d)}`, the sheaf `Ω_{V/k}` is finite locally free of rank `d`, so its stalk at
  -- `v`, which is `Ω[𝒪_{V,v}⁄k]`, is free of rank `d`.
  let F := FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials k (smoothLocusOfDim k X d) d
  have hF : F.obj.obj = (smoothLocusOfDim k X d).toScheme.relativeDifferentials k :=
    FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj k _ d
  let b := Module.finBasisOfFinrankEq _ (F.obj.obj.presheaf.stalk v)
    ((FiniteLocallyFreeSheaf.finrank_stalk F.obj v).trans (F.rank_apply v))
  let eq : F.obj.obj.presheaf.stalk v ≃ₗ[(smoothLocusOfDim k X d).toScheme.presheaf.stalk v]
      Ω[(smoothLocusOfDim k X d).toScheme.presheaf.stalk v⁄k] := by
    rw [hF]
    exact Scheme.relativeDifferentialsStalkEquiv k _ v
  exact KaehlerDifferential.nonempty_linearEquiv_pi_of_algEquiv
    ((smoothLocusOfDim k X d).ι.stalkAlgEquivOfIsOpenImmersion k v) ⟨eq.symm.trans b.equivFun⟩

/-- At a point of the smooth locus of dimension {lean}`d`, the Kähler differentials of the local
ring form a free module. -/
theorem free_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim {d : ℕ} {x : X}
    (hx : x ∈ smoothLocusOfDim k X d) :
    Module.Free (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] :=
  Module.Free.of_equiv
    (nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hx).some.symm

/-- At a point of the smooth locus of dimension {lean}`d`, the Kähler differentials of the local
ring form a finitely generated module. -/
theorem finite_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim {d : ℕ} {x : X}
    (hx : x ∈ smoothLocusOfDim k X d) :
    Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] :=
  Module.Finite.equiv
    (nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hx).some.symm

/-- At a point of the smooth locus of dimension {lean}`d`, the Kähler differentials of the local
ring have rank {lean}`d`. -/
theorem finrank_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim {d : ℕ} {x : X}
    (hx : x ∈ smoothLocusOfDim k X d) :
    Module.finrank (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] = d := by
  rw [(nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hx).some.finrank_eq,
    Module.finrank_fin_fun]

end TauCeti.AlgebraicGeometry
