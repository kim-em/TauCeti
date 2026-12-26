/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import TauCeti.Algebra.MonoidAlgebra.ComapDomain
import TauCeti.Topology.Algebra.Group.Generation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed group algebra of a product with a finite group

For a finite discrete group $`C` and a topological group $`\Gamma`, the completed group algebra of
the product $`C \times \Gamma` is the group algebra of $`C` over the completed group algebra of
$`\Gamma`:

```
R[[C × Γ]] ≅ R[[Γ]][C].
```

The map $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` sends the monomial $`x \cdot c` to
$`x \cdot (c, 1)`, where $`x \in R[[\Gamma]]` is pushed into $`R[[C \times \Gamma]]` along the
inclusion $`\gamma \mapsto (1, \gamma)` of the second factor and $`(c, 1)` is a group element
({forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdHom`, which is an $`R`-algebra
homomorphism because these two kinds of elements commute). At the level $`\{1\} \times U` of
$`R[[C \times \Gamma]]`, for an open normal subgroup $`U` of $`\Gamma`, it reads the coefficient at
the class of $`(c, \gamma)` off the coefficient at the class of $`\gamma` of the level $`U` of the
coefficient at $`c`
({forward (full := TauCeti.completedGroupAlgebra.coeff_proj_monoidAlgebraProdHom)}`coeff_proj_monoidAlgebraProdHom`);
this makes it injective for every discrete $`C` and every $`\Gamma`. When $`C` is finite it is also
surjective, for every coefficient ring and every $`\Gamma`: the levels $`\{1\} \times U` are cofinal
among the open normal subgroups of $`C \times \Gamma`
({forward (full := TauCeti.completedGroupAlgebra.ext_of_proj_bot_prod)}`ext_of_proj_bot_prod`), and
reading the coefficients of an element of $`R[[C \times \Gamma]]` at these levels along the classes
of the $`(c, \gamma)` for fixed $`c` gives, for each $`c`, a compatible family of elements of the
levels of $`R[[\Gamma]]`, that is, an element of $`R[[\Gamma]]`. The resulting isomorphism is
{forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdEquiv`.

For $`R = \mathbb{Z}_p` and $`\Gamma \cong \mathbb{Z}_p` this identifies
$`\mathbb{Z}_p[[C \times \mathbb{Z}_p]]` with $`\mathbb{Z}_p[[\mathbb{Z}_p]][C]`, and through the
power-series coordinate of the Iwasawa algebra with $`\mathbb{Z}_p[[X]][C]`; it is the first step in
writing the completed group algebra of the orientation image
$`\{\pm 1\} \times (1 + 2^f \mathbb{Z}_2)` of a dyadic Demushkin group as a power-series ring over
the group ring $`\mathbb{Z}_2[C_2]`, the coefficient ring of Labute's treatment of the even-rank
case with $`q = 2`.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdHom` applied to $`R`, $`C` and
  $`\Gamma`: the $`R`-algebra homomorphism $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` of
  $`R`-algebras.
* {forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdEquiv` applied to $`R`, $`C` and
  $`\Gamma`: the isomorphism of $`R`-algebras from $`R[[\Gamma]][C]` to
  $`R[[C \times \Gamma]]` for finite $`C`.
* {forward}`TauCeti.botProdMk` applied to $`U` and $`c`: the map
  $`\Gamma / U \to (C \times \Gamma) / (\{1\} \times U)` sending the class of $`\gamma` to the class
  of $`(c, \gamma)`, through which the levels $`\{1\} \times U` are read.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.algHom_ext_of_continuous_prod`: continuous algebra maps
  out of a product completed group algebra agree if they agree on embedded generating sets of both
  factors.
* {forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdHom_single_of`: the monomial
  $`\gamma \cdot c` goes to the group element $`(c, \gamma)`.
* {forward}`TauCeti.completedGroupAlgebra.coeff_proj_monoidAlgebraProdHom`: the levelwise
  description at the level $`\{1\} \times U`.
* {forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdHom_injective`,
  {forward}`TauCeti.completedGroupAlgebra.monoidAlgebraProdHom_surjective`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), Section 4.
-/

public section

namespace TauCeti

open Topology

universe u v w

variable (R : Type u) [CommRing R] (C : Type v) [Group C] [TopologicalSpace C]
  (Γ : Type w) [Group Γ] [TopologicalSpace Γ]

section BotProd

variable {R C Γ} [DiscreteTopology C]

/-- Membership in the level $`\{1\} \times U` of $`C \times \Gamma`, for {lean}`C` discrete and
{lean}`U` an open normal subgroup of {lean}`Γ`. -/
theorem mem_bot_prod (U : OpenNormalSubgroup Γ) (x : C × Γ) :
    x ∈ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup ↔ x.1 = 1 ∧ x.2 ∈ U.toSubgroup := by
  rw [OpenNormalSubgroup.toSubgroup_prod, Subgroup.mem_prod, OpenNormalSubgroup.toSubgroup_bot,
    Subgroup.mem_bot]

/-- Two classes modulo the level $`\{1\} \times U` of $`C \times \Gamma` agree iff their
{lean}`C`-coordinates agree and their {lean}`Γ`-coordinates agree modulo {lean}`U`. -/
theorem mk_eq_mk_iff_bot_prod (U : OpenNormalSubgroup Γ) {c c' : C}
    {γ γ' : Γ} :
    ((c, γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) = (c', γ') ↔
      c = c' ∧ (γ : Γ ⧸ U.toSubgroup) = γ' := by
  simp only [QuotientGroup.eq, mem_bot_prod, Prod.inv_mk, Prod.mk_mul_mk,
    inv_mul_eq_one]

/-- The levels $`\{1\} \times U` grow with {lean}`U`. -/
theorem bot_prod_mono {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) :
    (⊥ : OpenNormalSubgroup C).prod U ≤ (⊥ : OpenNormalSubgroup C).prod V := by
  rw [← OpenNormalSubgroup.toSubgroup_le, OpenNormalSubgroup.toSubgroup_prod,
    OpenNormalSubgroup.toSubgroup_prod]
  exact Subgroup.prod_mono le_rfl (OpenNormalSubgroup.toSubgroup_le.mpr hUV)

/-- The map $`\Gamma / U \to (C \times \Gamma) / (\{1\} \times U)` sending the class of $`\gamma` to
the class of $`(c, \gamma)`, for a group {lean}`C` with the discrete topology and an open normal
subgroup {lean}`U` of {lean}`Γ`. It is injective ({forward}`botProdMk_injective`), its range is the
set of classes with {lean}`C`-coordinate {lean}`c` ({forward}`mem_range_botProdMk_iff`), and the
classes of these maps for the various {lean}`c` exhaust the quotient; they are how the level
$`\{1\} \times U` of $`R[[C \times \Gamma]]` is read off the level {lean}`U` of $`R[[\Gamma]]`. -/
def botProdMk (U : OpenNormalSubgroup Γ) (c : C) :
    Γ ⧸ U.toSubgroup → (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup :=
  Quotient.map' (fun γ ↦ (c, γ)) fun _ _ h ↦
    Quotient.exact ((mk_eq_mk_iff_bot_prod U).mpr ⟨rfl, Quotient.sound h⟩)

/-- {lean}`botProdMk U c` sends the class of {lean}`γ` to the class of $`(c, \gamma)`. -/
@[simp]
theorem botProdMk_mk (U : OpenNormalSubgroup Γ) (c : C) (γ : Γ) :
    botProdMk U c (γ : Γ ⧸ U.toSubgroup) =
      ((c, γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) :=
  (rfl)

/-- {lean}`botProdMk U c` is injective. -/
theorem botProdMk_injective (U : OpenNormalSubgroup Γ) (c : C) :
    Function.Injective (botProdMk U c) := by
  intro q q' h
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨γ', rfl⟩ := QuotientGroup.mk_surjective q'
  rw [botProdMk_mk, botProdMk_mk, mk_eq_mk_iff_bot_prod] at h
  exact h.2

/-- The class of $`(c', \gamma)` is in the range of {lean}`botProdMk U c` iff $`c' = c`. -/
theorem mem_range_botProdMk_iff (U : OpenNormalSubgroup Γ) {c c' : C} (γ : Γ) :
    ((c', γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) ∈
      Set.range (botProdMk U c) ↔ c' = c := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective q
    rw [botProdMk_mk, mk_eq_mk_iff_bot_prod] at hq
    exact hq.1.symm
  · rintro rfl
    exact ⟨γ, botProdMk_mk U c' γ⟩

/-- Reading the coefficients of an element of $`R[(C \times \Gamma) / (\{1\} \times U)]` along the
classes of the $`(c, \gamma)` is compatible with passing to a larger level $`V \ge U`. -/
theorem mapDomain_mapOfLE_comapDomain_botProdMk {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) (c : C)
    (z : MonoidAlgebra R ((C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup)) :
    MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hUV)
        (MonoidAlgebra.comapDomain (botProdMk U c) (botProdMk_injective U c) z) =
      MonoidAlgebra.comapDomain (botProdMk V c) (botProdMk_injective V c)
        (MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE (bot_prod_mono hUV))
          z) :=
  MonoidAlgebra.mapDomain_comapDomain_eq_comapDomain_mapDomain _ _
    (fun q ↦ QuotientGroup.induction_on q fun γ ↦ by
      rw [botProdMk_mk, QuotientGroup.mapOfLE_mk, QuotientGroup.mapOfLE_mk, botProdMk_mk])
    (fun q hq ↦ by
      obtain ⟨⟨c', γ⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.mapOfLE_mk, mem_range_botProdMk_iff] at hq
      exact (mem_range_botProdMk_iff U γ).mpr hq)
    z

end BotProd

namespace completedGroupAlgebra

/-- Continuous algebra maps out of a product completed group algebra into a Hausdorff algebra
agree if they agree on the images of topological generating sets of the two factors. -/
theorem algHom_ext_of_continuous_prod {R G H B : Type*} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Semiring B] [Algebra R B] [TopologicalSpace B] [T2Space B]
    {s : Set G} {t : Set H} (hs : (Subgroup.closure s).topologicalClosure = ⊤)
    (ht : (Subgroup.closure t).topologicalClosure = ⊤)
    {f g : completedGroupAlgebra R (G × H) →ₐ[R] B} (hf : Continuous f) (hg : Continuous g)
    (hl : s.EqOn (fun a ↦ f (of R _ (a, 1))) (fun a ↦ g (of R _ (a, 1))))
    (hr : t.EqOn (fun b ↦ f (of R _ (1, b))) (fun b ↦ g (of R _ (1, b)))) : f = g := by
  apply algHom_ext_of_continuous hf hg
  let F := f.toMonoidHom.comp (of R (G × H))
  let K := g.toMonoidHom.comp (of R (G × H))
  have hF : Continuous F := hf.comp (continuous_of _ _)
  have hK : Continuous K := hg.comp (continuous_of _ _)
  have el : F.comp (MonoidHom.inl G H) = K.comp (MonoidHom.inl G H) :=
    MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hs
      (hF.comp (continuous_id.prodMk continuous_const))
      (hK.comp (continuous_id.prodMk continuous_const)) hl
  have er : F.comp (MonoidHom.inr G H) = K.comp (MonoidHom.inr G H) :=
    MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top ht
      (hF.comp (continuous_const.prodMk continuous_id))
      (hK.comp (continuous_const.prodMk continuous_id)) hr
  intro x
  have hx : MonoidHom.inl G H x.1 * MonoidHom.inr G H x.2 = x := by simp
  have e₁ : F (MonoidHom.inl G H x.1) = K (MonoidHom.inl G H x.1) := DFunLike.congr_fun el x.1
  have e₂ : F (MonoidHom.inr G H x.2) = K (MonoidHom.inr G H x.2) := DFunLike.congr_fun er x.2
  calc F x = F (MonoidHom.inl G H x.1) * F (MonoidHom.inr G H x.2) := by rw [← map_mul, hx]
    _ = K x := by rw [e₁, e₂, ← map_mul, hx]

/-- The inclusion of the second factor $`\gamma \mapsto (1, \gamma)` is continuous. -/
theorem continuous_inr : Continuous (MonoidHom.inr C Γ) :=
  continuous_const.prodMk continuous_id

variable {C Γ}

/-- Every open normal subgroup {lean}`W` of $`C \times \Gamma`, for {lean}`C` discrete, contains the
level $`\{1\} \times U` for $`U` the preimage of {lean}`W` under $`\gamma \mapsto (1, \gamma)`: the
levels $`\{1\} \times U` are cofinal. -/
theorem bot_prod_comap_inr_le [DiscreteTopology C]
    (W : OpenNormalSubgroup (C × Γ)) :
    (⊥ : OpenNormalSubgroup C).prod (W.comap (MonoidHom.inr C Γ) (continuous_inr C Γ)) ≤ W := by
  rw [← OpenNormalSubgroup.toSubgroup_le]
  intro x hx
  obtain ⟨hc, hγ⟩ := (mem_bot_prod _ x).mp hx
  rw [OpenNormalSubgroup.toSubgroup_comap, Subgroup.mem_comap, MonoidHom.inr_apply, ← hc] at hγ
  exact hγ

variable {R} in
/-- Two elements of $`R[[C \times \Gamma]]`, for {lean}`C` discrete, agreeing at every level
$`\{1\} \times U` are equal: these levels are cofinal. -/
theorem ext_of_proj_bot_prod [DiscreteTopology C]
    {x y : completedGroupAlgebra R (C × Γ)}
    (h : ∀ U : OpenNormalSubgroup Γ, proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U) x =
      proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U) y) : x = y :=
  ext fun W ↦ by
    rw [← mapDomain_mapOfLE_proj (bot_prod_comap_inr_le W) x, h,
      mapDomain_mapOfLE_proj]

/-- The elements of $`R[[C \times \Gamma]]` coming from $`R[[\Gamma]]` along
$`\gamma \mapsto (1, \gamma)` commute with the group elements $`(c, 1)` of the first factor. -/
theorem commute_map_inr_of_inl (x : completedGroupAlgebra R Γ) (c : C) :
    Commute (map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x)
      (of R (C × Γ) (MonoidHom.inl C Γ c)) := by
  refine ext fun W ↦ ?_
  rw [map_mul, map_mul, proj_map, proj_of]
  refine MonoidAlgebra.mapDomain_commute_single (fun q ↦ ?_) (fun s ↦ Commute.all _ _) _
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.map_mk, MonoidHom.inr_apply, MonoidHom.inl_apply]
  exact Commute.map (by simp [Commute, SemiconjBy] : Commute ((1 : C), γ) (c, (1 : Γ)))
    (QuotientGroup.mk' _)

variable (C Γ)

/-- The {lean}`R`-algebra homomorphism $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` of $`R`-algebras
sending the monomial $`x \cdot c` to the product of the image of $`x` along
$`\gamma \mapsto (1, \gamma)` with the group element $`(c, 1)`. It sends $`\gamma \cdot c` to the
group element $`(c, \gamma)` ({forward}`monoidAlgebraProdHom_single_of`), is injective
({forward}`monoidAlgebraProdHom_injective`), and is an isomorphism for finite {lean}`C`
({forward}`monoidAlgebraProdEquiv`). -/
noncomputable def monoidAlgebraProdHom :
    MonoidAlgebra (completedGroupAlgebra R Γ) C →ₐ[R] completedGroupAlgebra R (C × Γ) :=
  MonoidAlgebra.liftNCAlgHom (map R (MonoidHom.inr C Γ) (continuous_inr C Γ))
    ((of R (C × Γ)).comp (MonoidHom.inl C Γ)) (commute_map_inr_of_inl R)

/-- On the monomial $`x \cdot c`, the map $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` is the image of
{lean}`x` along $`\gamma \mapsto (1, \gamma)` times the group element $`(c, 1)`. -/
theorem monoidAlgebraProdHom_single (c : C) (x : completedGroupAlgebra R Γ) :
    monoidAlgebraProdHom R C Γ (MonoidAlgebra.single c x) =
      map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x * of R (C × Γ) (c, 1) := by
  simp only [monoidAlgebraProdHom, MonoidAlgebra.coe_liftNCAlgHom, MonoidAlgebra.liftNC_single,
    MonoidHom.comp_apply, MonoidHom.inl_apply, AddMonoidHom.coe_ofClass]

/-- The monomial $`\gamma \cdot c` goes to the group element $`(c, \gamma)`. -/
@[simp]
theorem monoidAlgebraProdHom_single_of (c : C) (γ : Γ) :
    monoidAlgebraProdHom R C Γ (MonoidAlgebra.single c (of R Γ γ)) = of R (C × Γ) (c, γ) := by
  rw [monoidAlgebraProdHom_single, map_of, MonoidHom.inr_apply, ← map_mul, Prod.mk_mul_mk, one_mul,
    mul_one]

/-- The monomial $`x \cdot 1` goes to the image of {lean}`x` along $`\gamma \mapsto (1, \gamma)`. -/
@[simp]
theorem monoidAlgebraProdHom_single_one (x : completedGroupAlgebra R Γ) :
    monoidAlgebraProdHom R C Γ (MonoidAlgebra.single 1 x) =
      map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x := by
  rw [monoidAlgebraProdHom_single, ← Prod.one_eq_mk, map_one, mul_one]

variable {C Γ} [DiscreteTopology C]

/-- The level {lean}`U` of $`R[[\Gamma]]` maps into the level $`\{1\} \times U` of
$`R[[C \times \Gamma]]` along $`\gamma \mapsto (1, \gamma)`. -/
theorem le_comap_inr_bot_prod (U : OpenNormalSubgroup Γ) :
    U.toSubgroup ≤ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup.comap (MonoidHom.inr C Γ) :=
  fun _ hγ ↦ (mem_bot_prod U _).mpr ⟨rfl, hγ⟩

/-- At the level $`\{1\} \times U`, the image of $`x \in R[[\Gamma]]` along
$`\gamma \mapsto (1, \gamma)` is the level {lean}`U` of {lean}`x` pushed along
{lean}`botProdMk U (1 : C)`, the class of $`\gamma` going to the class of $`(1, \gamma)`. -/
theorem proj_map_inr (U : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ) :
    proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)
        (map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x) =
      MonoidAlgebra.mapDomain (botProdMk U 1) (proj R Γ U x) := by
  have h : ⇑(QuotientGroup.map U.toSubgroup ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup
      (MonoidHom.inr C Γ) (le_comap_inr_bot_prod U)) = botProdMk U 1 :=
    funext fun q ↦ by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.map_mk, MonoidHom.inr_apply, botProdMk_mk]
  rw [proj_map_of_le R _ _ U _ (le_comap_inr_bot_prod U), h]

/-- At the level $`\{1\} \times U`, the image of $`x \in R[[\Gamma]]` along
$`\gamma \mapsto (1, \gamma)` has, at the class of $`(1, \gamma)`, the coefficient of the level
{lean}`U` of {lean}`x` at the class of {lean}`γ`. -/
theorem coeff_proj_map_inr_one (U : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ)
    (γ : Γ) :
    (proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)
        (map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x)).coeff
        (((1 : C), γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) =
      (proj R Γ U x).coeff (γ : Γ ⧸ U.toSubgroup) := by
  rw [proj_map_inr, MonoidAlgebra.coeff_mapDomain, ← botProdMk_mk U 1 γ,
    Finsupp.mapDomain_apply_of_injective (botProdMk_injective U 1)]

/-- At the level $`\{1\} \times U`, the image of $`x \in R[[\Gamma]]` along
$`\gamma \mapsto (1, \gamma)` has coefficient $`0` at the class of $`(c, \gamma)` for $`c \ne 1`. -/
theorem coeff_proj_map_inr_of_ne_one (U : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ)
    {c : C} (hc : c ≠ 1) (γ : Γ) :
    (proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U)
        (map R (MonoidHom.inr C Γ) (continuous_inr C Γ) x)).coeff
        ((c, γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) = 0 := by
  rw [proj_map_inr, MonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_of_notMem_range _ _ (mt (mem_range_botProdMk_iff U γ).mp hc)

/-- The level $`\{1\} \times U` of $`R[[C \times \Gamma]]` reads the level {lean}`U` of the
coefficients: the coefficient at the class of $`(c, \gamma)` of the image of {lean}`f` is the
coefficient at the class of {lean}`γ` of the level {lean}`U` of the coefficient of {lean}`f` at
{lean}`c`. -/
theorem coeff_proj_monoidAlgebraProdHom (f : MonoidAlgebra (completedGroupAlgebra R Γ) C)
    (U : OpenNormalSubgroup Γ) (c : C) (γ : Γ) :
    (proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U) (monoidAlgebraProdHom R C Γ f)).coeff
        ((c, γ) : (C × Γ) ⧸ ((⊥ : OpenNormalSubgroup C).prod U).toSubgroup) =
      (proj R Γ U (f.coeff c)).coeff (γ : Γ ⧸ U.toSubgroup) := by
  classical
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, MonoidAlgebra.coeff_add, add_apply, hx, hy]
  | single c' x =>
    rw [monoidAlgebraProdHom_single, map_mul, proj_of, MonoidAlgebra.coeff_mul_single_apply,
      mul_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one,
      mul_one, MonoidAlgebra.coeff_single]
    by_cases hc : c' = c
    · subst hc
      rw [Finsupp.single_eq_same, mul_inv_cancel, coeff_proj_map_inr_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hc), map_zero, MonoidAlgebra.coeff_zero,
        zero_apply,
        coeff_proj_map_inr_of_ne_one _ _ _ (mul_inv_eq_one.not.mpr (Ne.symm hc))]

/-- The map $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` is injective, for every group {lean}`C` with
the discrete topology and every topological group {lean}`Γ`. -/
theorem monoidAlgebraProdHom_injective : Function.Injective (monoidAlgebraProdHom R C Γ) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ MonoidAlgebra.coeff_injective
    (Finsupp.ext fun c ↦ ext fun U ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_))
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← coeff_proj_monoidAlgebraProdHom, hf]
  simp

section Surjective

variable [Finite C]

/-- The map $`R[[\Gamma]][C] \to R[[C \times \Gamma]]` is surjective when {lean}`C` is finite, for
every coefficient ring and every {lean}`Γ`: the coefficient at $`c` of a preimage of $`y` is the
element of $`R[[\Gamma]]` whose level $`U` reads the coefficients of $`y` at the level
$`\{1\} \times U` along the classes of the $`(c, \gamma)`. -/
theorem monoidAlgebraProdHom_surjective : Function.Surjective (monoidAlgebraProdHom R C Γ) := by
  intro y
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun c ↦ mk R Γ
    (fun U ↦ MonoidAlgebra.comapDomain (botProdMk U c) (botProdMk_injective U c)
      (proj R (C × Γ) ((⊥ : OpenNormalSubgroup C).prod U) y)) fun U V hUV ↦ ?_),
    ext_of_proj_bot_prod fun U ↦ MonoidAlgebra.coeff_injective
      (Finsupp.ext fun q ↦ ?_)⟩
  · rw [mapDomain_mapOfLE_comapDomain_botProdMk, mapDomain_mapOfLE_proj]
  · obtain ⟨⟨c, γ⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [coeff_proj_monoidAlgebraProdHom, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.coe_equivFunOnFinite_symm, proj_mk, MonoidAlgebra.coeff_comapDomain,
      Finsupp.comapDomain_apply, botProdMk_mk]

variable (C Γ)

/-- *The completed group algebra of a product with a finite group.* For a finite discrete group
{lean}`C` and a topological group {lean}`Γ`, the group algebra of {lean}`C` over $`R[[\Gamma]]` is
the completed group algebra of $`C \times \Gamma`: the monomial $`\gamma \cdot c` corresponds to the
group element $`(c, \gamma)`. -/
noncomputable def monoidAlgebraProdEquiv :
    MonoidAlgebra (completedGroupAlgebra R Γ) C ≃ₐ[R] completedGroupAlgebra R (C × Γ) :=
  AlgEquiv.ofBijective (monoidAlgebraProdHom R C Γ)
    ⟨monoidAlgebraProdHom_injective R, monoidAlgebraProdHom_surjective R⟩

@[simp]
theorem coe_monoidAlgebraProdEquiv :
    ⇑(monoidAlgebraProdEquiv R C Γ) = monoidAlgebraProdHom R C Γ :=
  (rfl)

/-- The inverse of {name}`monoidAlgebraProdEquiv` sends the group element $`(c, \gamma)` to the
monomial $`\gamma \cdot c`. -/
@[simp]
theorem monoidAlgebraProdEquiv_symm_of (c : C) (γ : Γ) :
    (monoidAlgebraProdEquiv R C Γ).symm (of R (C × Γ) (c, γ)) =
      MonoidAlgebra.single c (of R Γ γ) :=
  (monoidAlgebraProdEquiv R C Γ).symm_apply_eq.mpr (monoidAlgebraProdHom_single_of R C Γ c γ).symm

end Surjective

end completedGroupAlgebra

end TauCeti
