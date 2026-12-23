/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import scripts.DocRoles

set_option doc.verso true

/-!
# The sheaves $`\mathbb{G}_m` and $`\mu_n` on the small étale site

Let $`S` be a scheme. A sheaf on the big fpqc site $`\operatorname{Over}(S)` restricts to the small
étale site $`S_{\operatorname{Etale}}` of schemes étale over $`S`, along the forgetful functor from
{name}`AlgebraicGeometry.Scheme.Etale` of $`S` to {name}`CategoryTheory.Over` $`S`: its value on an
étale $`U \longrightarrow S` is its value on $`U` as an $`S`-scheme
({name}`AlgebraicGeometry.Scheme.restrictSmallEtale`, in
{module}`TauCeti.AlgebraicGeometry.Sites.Fpqc`). The restriction is a sheaf for the small étale
topology, since a sheaf for the fpqc topology is one for the coarser étale topology and the
forgetful functor is continuous for the étale topology
({name}`AlgebraicGeometry.Scheme.isContinuous_etaleForget_fpqcTopology`).

Restricting the sheaves $`\mathbb{G}_m : T \mapsto \Gamma(T, \mathcal{O}_T)^x` and
$`\mu_n : T \mapsto \{t \in \Gamma(T, \mathcal{O}_T)^\times \mid t^n = 1\}` of the big site gives
{forward_lean (ns := AlgebraicGeometry.Scheme)}`GmEtale S` and
{forward_lean (ns := AlgebraicGeometry.Scheme)}`muEtale S n` (Stacks, Section 59.28 (03PK)), with
the inclusion $`\mu_n \longrightarrow \mathbb{G}_m` and the $`n`-th power map of $`\mathbb{G}_m`.
Their values on an étale $`U \longrightarrow S` are the units of $`\Gamma(U, \mathcal{O}_U)` and
their $`n`-th roots of unity ({forward (full := AlgebraicGeometry.Scheme.GmEtale_obj)}`GmEtale_obj`,
{forward (full := AlgebraicGeometry.Scheme.muEtale_obj)}`muEtale_obj`): the restriction of
$`\mathbb{G}_m` to the small étale site is $`U \mapsto \Gamma(U, \mathcal{O}_U)^x`. Restriction
preserves limits, so $`\mu_n` is still the kernel of the $`n`-th power map of $`\mathbb{G}_m` on the
small étale site
({forward (full := AlgebraicGeometry.Scheme.isLimitMuEtaleKernelFork)}`isLimitMuEtaleKernelFork`),
for every $`n`; it is a sheaf on the small étale site even when $`n` is not invertible on $`S`.

## Main declarations

* {forward_lean}`AlgebraicGeometry.Scheme.GmEtale S`,
  {forward_lean}`AlgebraicGeometry.Scheme.muEtale S n`: the sheaves $`\mathbb{G}_m` and $`\mu_n` on
  the small étale site of $`S`, written additively.
* {forward}`AlgebraicGeometry.Scheme.muToGmEtale`, {forward}`AlgebraicGeometry.Scheme.powHomEtale`:
  the inclusion $`\mu_n \longrightarrow \mathbb{G}_m` and the $`n`-th power map
  $`\mathbb{G}_m \longrightarrow \mathbb{G}_m` on the small étale site.
* {forward}`AlgebraicGeometry.Scheme.isLimitMuEtaleKernelFork`: $`\mu_n` is the kernel of the
  $`n`-th power map on the small étale site.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK)
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The multiplicative group $`\mathbb{G}_m : U \mapsto \Gamma(U, \mathcal{O}_U)^x` on the small
étale site of {lean}`S`, written additively: the restriction of the big-site $`\mathbb{G}_m`. -/
noncomputable abbrev GmEtale : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (Gm S)

/-- The sheaf $`\mu_n : U \mapsto \{t \in \Gamma(U, \mathcal{O}_U)^\times \mid t^n = 1\}` of
{lean}`n`-th roots of unity on the small étale site of {lean}`S`, written additively: the
restriction of the big-site $`\mu_n`. -/
noncomputable abbrev muEtale (n : ℕ) : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (mu S n)

/-- The value of $`\mathbb{G}_m` on an étale $`U \longrightarrow S` is the group of units of
$`\Gamma(U, \mathcal{O}_U)`: the restriction of $`\mathbb{G}_m` to the small étale site is
$`U \mapsto \Gamma(U, \mathcal{O}_U)^x`. -/
lemma GmEtale_obj (U : S.Etale) :
    (GmEtale S).obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) :=
  rfl

/-- The value of $`\mu_n` on an étale $`U \longrightarrow S` is the group of {lean}`n`-th roots of
unity of $`\Gamma(U, \mathcal{O}_U)`. -/
lemma muEtale_obj (n : ℕ) (U : S.Etale) :
    (muEtale S n).obj.obj (op U) = AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) :=
  rfl

/-- The restriction map of $`\mathbb{G}_m` along a morphism $`f : U \longrightarrow V` of étale
{lean}`S`-schemes is the map of units induced by {lean}`f`. -/
lemma GmEtale_map_apply {U V : S.Etale} (f : U ⟶ V) (u : Additive Γ(V.left, ⊤)ˣ) :
    (GmEtale S).obj.map f.op u =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) :=
  (rfl)

/-- The restriction map of $`\mu_n` along a morphism $`f : U \longrightarrow V` of étale
{lean}`S`-schemes is the map of {lean}`n`-th roots of unity induced by {lean}`f`. -/
lemma muEtale_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (u : Additive (rootsOfUnity n Γ(V.left, ⊤))) :
    (muEtale S n).obj.map f.op u =
      Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n u.toMul) :=
  (rfl)

/-- The inclusion $`\mu_n \longrightarrow \mathbb{G}_m` on the small étale site. -/
noncomputable abbrev muToGmEtale (n : ℕ) : muEtale S n ⟶ GmEtale S :=
  (restrictSmallEtale S).map (muToGm S n)

/-- The {lean}`n`-th power map $`\mathbb{G}_m \longrightarrow \mathbb{G}_m`, $`t \mapsto t^n`, on
the small étale site. -/
noncomputable abbrev powHomEtale (n : ℕ) : GmEtale S ⟶ GmEtale S :=
  (restrictSmallEtale S).map (powHom S n)

/-- The inclusion $`\mu_n \longrightarrow \mathbb{G}_m` on the small étale site regards an
{lean}`n`-th root of unity as a unit. -/
lemma muToGmEtale_app_apply (n : ℕ) (U : S.Etale) (u : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    (muToGmEtale S n).hom.app (op U) u = Additive.ofMul (u.toMul : Γ(U.left, ⊤)ˣ) :=
  muToGm_app_apply S n ((Etale.forget S).obj U) u

/-- The {lean}`n`-th power map of $`\mathbb{G}_m` on the small étale site sends {lean}`t` to $`t^n`.
-/
lemma powHomEtale_app_apply (n : ℕ) (U : S.Etale) (t : Additive Γ(U.left, ⊤)ˣ) :
    (powHomEtale S n).hom.app (op U) t = Additive.ofMul (t.toMul ^ n) :=
  powHom_app_apply S n ((Etale.forget S).obj U) t

/-- The inclusion $`\mu_n \longrightarrow \mathbb{G}_m` followed by the {lean}`n`-th power map is
zero. -/
@[reassoc (attr := simp)]
lemma muToGmEtale_comp_powHomEtale (n : ℕ) : muToGmEtale S n ≫ powHomEtale S n = 0 := by
  rw [← Functor.map_comp, muToGm_comp_powHom, Functor.map_zero]

/-- *$`\mu_n` is the kernel of the {lean}`n`-th power map on the small étale site.* -/
noncomputable def isLimitMuEtaleKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGmEtale S n) (muToGmEtale_comp_powHomEtale S n)) :=
  KernelFork.mapIsLimit _ (isLimitMuKernelFork S n) (restrictSmallEtale S)

end AlgebraicGeometry.Scheme
