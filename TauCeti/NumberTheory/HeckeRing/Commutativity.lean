/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity
import Mathlib.Tactic.Group
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Hecke rings: commutativity via an anti-involution

Shimura's commutativity criterion (Proposition 3.8 of {cite "shimura1971"}[Shimura]): if the monoid
$`\Delta` admits an anti-involution $`\iota` preserving $`H` and fixing every double coset $`HgH`
for $`g \in \Delta`, then Shimura's multiplicity is symmetric, $`m(g_1, g_2; d) = m(g_2, g_1; d)`,
so the structure constants of the convolution product are symmetric and the Hecke ring
$`\mathbb{T} \Delta H R` is commutative for every commutative semiring $`R`. Following Shimura, the
anti-involution is data on the submonoid $`\Delta` alone — it need not extend to the ambient group,
and $`\Delta` contains no inverses in general — while an anti-involution of the ambient group
preserving $`H` and $`\Delta` restricts to one of the datum via
{forward}`HeckeAntiInvolution.ofAmbient`. The classical instance is the transpose on
$`\operatorname{GL}_2(\mathbb{Q})`, which fixes the double cosets of $`M_2(\mathbb{Z})`-integral
matrices by the elementary divisor theorem.

The symmetry comes from a transport law that holds for every anti-involution, fixing double cosets
or not: $`m(g_1, g_2; d) = m(\iota(g_2), \iota(g_1); \iota(d))`. It is proved through the one-sided
count {name}`DoubleCoset.multiplicity_eq_card_filter`: the anti-involution induces an injection
between the two count sets by transporting the representative decomposition of
$`(\sigma_i g_1)^{-1} d` through $`\iota` (Shimura's change of variables), and applying it to
$`\iota g_2, \iota g_1, \iota d` gives the reverse inequality. When $`\iota` fixes every double
coset, the multiplicity depends on its arguments only through their double cosets, so the transport
law becomes the symmetry.

Checking the fixing hypothesis for a concrete datum is the work in any application, so the file
also records two reductions that fixing a _single_ double coset survives: it may be tested at
any element of that coset, and a central factor the anti-involution fixes may be split off.
Both trade a stubborn $`g` for a better-behaved one without leaving the coset.

Ported from the AINTLIB LeanModularForms project
([HeckeRIngs/AbstractHeckeRing/Commutativity.lean][Commutativity],
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), rebuilt on the
one-sided multiplicity count {name}`DoubleCoset.multiplicity_eq_card_filter`. The two reductions are
generalised from that project's Atkin–Lehner scalar-reduction lemma and its lemma on barring a
conjugate inside a double coset in that project's
[HeckeRIngs/GLn/CongruenceHecke/AtkinLehner.lean](https://github.com/CBirkbeck/AINTLIB),
Apache-2.0 at commit [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]: there they are
stated for the Atkin-Lehner anti-involution of $`\Gamma_0(N)`, and the conjugation one is proved by
hand for an $`H`-conjugate $`\gamma_1 g \gamma_2`, but neither argument needs more than
{forward (full := HeckeAntiInvolution.bar_mem_doubleCoset)}`bar_mem_doubleCoset` and
{forward (full := HeckeAntiInvolution.bar_mul)}`bar_mul`.

## Main definitions

* {forward}`HeckeAntiInvolution`: an anti-involution of the Hecke datum $`(\Delta, H)` — a monoid
  homomorphism from $`\Delta` to its opposite monoid $`\Delta^{\mathrm{mop}}`, involutive on
  $`\Delta` and preserving $`H`.
* {forward}`HeckeAntiInvolution.ofAmbient`: restriction of an anti-involution of the ambient group.
* {forward}`HeckeAntiInvolution.onHeckeCoset`: the induced action on double cosets.

## Main results

* {forward}`HeckeAntiInvolution.onHeckeCoset_onHeckeCoset` and
  {forward}`HeckeAntiInvolution.onHeckeCoset_one`: the action on double cosets is an involution
  fixing the identity double coset.
* {forward}`HeckeAntiInvolution.multiplicity_bar`: an anti-involution transports Shimura's
  multiplicity, exchanging its two factors.
* {forward}`HeckeAntiInvolution.multiplicity_comm`: Shimura's multiplicity is symmetric when the
  anti-involution fixes every double coset.
* {forward}`HeckeAntiInvolution.bar_mem_doubleCoset_self_of_mem`: whether it fixes one double coset
  can be tested at any element of that coset.
* {forward}`HeckeAntiInvolution.bar_mem_doubleCoset_self_mul_of_mem_centralizer`: fixing survives
  multiplication by an element the anti-involution fixes which centralizes $`g` and $`H`.
* {forward}`HeckeCosetModule.mul_comm_of_antiInvolution`: the convolution product is commutative.
* {forward}`HeckeCosetModule.commSemiringOfAntiInvolution`: the resulting instance of
  {name}`CommSemiring` on $`\mathbb{T} \Delta H R`.

[Commutativity]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/AbstractHeckeRing/Commutativity.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] {Δ : Submonoid G} {H : Subgroup G}

/-- An anti-involution of the Hecke datum $`(\Delta, H)`: a monoid homomorphism {lean}`Δ →* Δᵐᵒᵖ`
(equivalently, an anti-homomorphism of {lean}`Δ`) that is involutive and preserves membership in
{lean}`H`. Following Shimura, the data lives on the submonoid {lean}`Δ` alone; an anti-involution of
the ambient group restricts via {forward}`HeckeAntiInvolution.ofAmbient`. Shimura's commutativity
criterion applies when it moreover fixes every double coset $`HgH`, $`g \in \Delta`; see
{forward}`HeckeAntiInvolution.multiplicity_comm`. -/
structure HeckeAntiInvolution (Δ : Submonoid G) (H : Subgroup G) where
  /-- The underlying homomorphism to the opposite monoid. -/
  toFun : Δ →* Δᵐᵒᵖ
  /-- The induced map on {lean}`Δ` is involutive. -/
  involutive : ∀ g, (toFun (toFun g).unop).unop = g
  /-- The induced map preserves membership in {lean}`H`. -/
  mem_H : ∀ g : Δ, (g : G) ∈ H → ((toFun g).unop : G) ∈ H

namespace HeckeAntiInvolution

@[ext]
lemma ext {ι₁ ι₂ : HeckeAntiInvolution Δ H} (h : ι₁.toFun = ι₂.toFun) : ι₁ = ι₂ := by
  cases ι₁; cases ι₂; subst h; rfl

variable (ι : HeckeAntiInvolution Δ H)

/-- The underlying function of the anti-involution, as a map on elements of {lean}`G` lying in
{lean}`Δ`. The membership witness is explicit; it is proof-irrelevant, so rewriting is unaffected
by which witness appears. -/
def bar (x : G) (hx : x ∈ Δ) : G := ((ι.toFun ⟨x, hx⟩).unop : G)

/-- The anti-involution maps {lean}`Δ` into itself. -/
lemma bar_mem_Δ (x : G) (hx : x ∈ Δ) : ι.bar x hx ∈ Δ := ((ι.toFun ⟨x, hx⟩).unop).property

/-- {name}`bar` does not depend on the membership witness; equal elements have equal images. -/
lemma bar_congr {x y : G} (e : x = y) (hx : x ∈ Δ) (hy : y ∈ Δ) :
    ι.bar x hx = ι.bar y hy := by subst e; rfl

/-- The anti-involution is an involution. -/
@[simp] lemma bar_bar {x : G} (hx : x ∈ Δ) (hbx : ι.bar x hx ∈ Δ) :
    ι.bar (ι.bar x hx) hbx = x :=
  congrArg Subtype.val (ι.involutive ⟨x, hx⟩)

/-- The anti-involution reverses multiplication. The memberships of the factors are
explicit so that {tactic}`rw [ι.bar_mul hx hy]` determines the factors. -/
lemma bar_mul {x y : G} (hx : x ∈ Δ) (hy : y ∈ Δ) (hxy : x * y ∈ Δ) :
    ι.bar (x * y) hxy = ι.bar y hy * ι.bar x hx := by
  simpa [bar, MulMemClass.mk_mul_mk] using
    congrArg (fun u : Δᵐᵒᵖ ↦ ((u.unop : Δ) : G)) (map_mul ι.toFun ⟨x, hx⟩ ⟨y, hy⟩)

/-- The anti-involution fixes the identity. -/
@[simp] lemma bar_one (h : (1 : G) ∈ Δ) : ι.bar 1 h = 1 :=
  congrArg Subtype.val (congrArg MulOpposite.unop (map_one ι.toFun))

/-- The anti-involution preserves membership in {lean}`H`. -/
lemma bar_mem_H {x : G} (hx : x ∈ Δ) (h : x ∈ H) : ι.bar x hx ∈ H := ι.mem_H ⟨x, hx⟩ h

/-- Membership in {lean}`H` is preserved in both directions by the anti-involution. -/
@[simp] lemma bar_mem_H_iff {x : G} (hx : x ∈ Δ) : ι.bar x hx ∈ H ↔ x ∈ H := by
  refine ⟨fun h ↦ ?_, ι.bar_mem_H hx⟩
  have h2 := ι.bar_mem_H (ι.bar_mem_Δ x hx) h
  rwa [ι.bar_bar] at h2

/-- An anti-involution of the ambient group {lean}`G` preserving {lean}`H` and {lean}`Δ` restricts
to an anti-involution of the Hecke datum $`(\Delta, H)`. The classical instance is the transpose on
$`\operatorname{GL}_2(\mathbb{Q})` restricted to the integral matrices. -/
def ofAmbient (f : G →* Gᵐᵒᵖ) (hinv : ∀ g, (f (f g).unop).unop = g)
    (hH : ∀ g ∈ H, (f g).unop ∈ H) (hΔ : ∀ g ∈ Δ, (f g).unop ∈ Δ) :
    HeckeAntiInvolution Δ H where
  toFun :=
    { toFun g := MulOpposite.op ⟨(f g).unop, hΔ g g.property⟩
      map_one' := by
        apply MulOpposite.unop_injective
        exact Subtype.ext (by simp)
      map_mul' a b := by
        apply MulOpposite.unop_injective
        exact Subtype.ext (by simp) }
  involutive g := Subtype.ext (hinv g)
  mem_H g hg := hH g hg

@[simp] lemma ofAmbient_bar (f : G →* Gᵐᵒᵖ) (hinv : ∀ g, (f (f g).unop).unop = g)
    (hH : ∀ g ∈ H, (f g).unop ∈ H) (hΔ : ∀ g ∈ Δ, (f g).unop ∈ Δ) (x : G) (hx : x ∈ Δ) :
    (ofAmbient f hinv hH hΔ).bar x hx = (f x).unop := (rfl)

/-- The anti-involution maps the double coset of {lean}`a` into the double coset of
{lean}`ι.bar a ha`. -/
lemma bar_mem_doubleCoset [IsHeckeTriple Δ H H] {a x : G} (ha : a ∈ Δ) (hx : x ∈ Δ)
    (hmem : x ∈ doubleCoset a (H : Set G) H) :
    ι.bar x hx ∈ doubleCoset (ι.bar a ha) (H : Set G) H := by
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hmem
  have hh₁Δ : h₁ ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hh₁
  have hh₂Δ : h₂ ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hh₂
  refine mem_doubleCoset.mpr ⟨ι.bar h₂ hh₂Δ, ι.bar_mem_H hh₂Δ hh₂, ι.bar h₁ hh₁Δ,
    ι.bar_mem_H hh₁Δ hh₁, ?_⟩
  rw [ι.bar_mul (mul_mem hh₁Δ ha) hh₂Δ, ι.bar_mul hh₁Δ ha, mul_assoc]

/-- The induced action of the anti-involution on the double cosets $`H \backslash \Delta / H`. -/
noncomputable def onHeckeCoset (D : HeckeCoset Δ H H) : HeckeCoset Δ H H :=
  HeckeCoset.mk H H ⟨ι.bar (D.rep : G) D.rep.property, ι.bar_mem_Δ _ _⟩

/-- {name}`onHeckeCoset` sends the class of {lean}`g` to the class of
{lean}`ι.bar (g : G) g.property`. -/
@[simp] lemma onHeckeCoset_mk [IsHeckeTriple Δ H H] (g : Δ) :
    ι.onHeckeCoset (HeckeCoset.mk H H g) =
      HeckeCoset.mk H H ⟨ι.bar (g : G) g.property, ι.bar_mem_Δ _ _⟩ := by
  refine HeckeCoset.eq_iff.mpr ?_
  have hrep : ((HeckeCoset.mk H H g).rep : G) ∈ doubleCoset (g : G) (H : Set G) H := by
    have h := HeckeCoset.rep_mem (HeckeCoset.mk H H g)
    rwa [HeckeCoset.toSet_mk] at h
  exact doubleCoset_eq_of_mem (ι.bar_mem_doubleCoset g.property _ hrep)

/-- The induced action on double cosets is an involution. -/
@[simp] lemma onHeckeCoset_onHeckeCoset [IsHeckeTriple Δ H H] (D : HeckeCoset Δ H H) :
    ι.onHeckeCoset (ι.onHeckeCoset D) = D := by
  induction D using HeckeCoset.induction with
  | h g =>
    rw [ι.onHeckeCoset_mk, ι.onHeckeCoset_mk]
    exact congrArg (HeckeCoset.mk H H) (Subtype.ext (ι.bar_bar g.property _))

/-- The action of an anti-involution on double cosets is involutive. -/
theorem onHeckeCoset_involutive [IsHeckeTriple Δ H H] : Function.Involutive ι.onHeckeCoset :=
  ι.onHeckeCoset_onHeckeCoset

/-- An anti-involution fixes the identity double coset {lean}`H`. -/
@[simp]
theorem onHeckeCoset_one [IsHeckeTriple Δ H H] : ι.onHeckeCoset 1 = 1 := by
  rw [HeckeCoset.one_def, ι.onHeckeCoset_mk]
  exact HeckeCoset.mk_congr_val (ι.bar_one _)

/-- The chosen representative of {lean}`ι.onHeckeCoset D` lies in the double coset of {lean}`ι`
applied to the chosen representative of {lean}`D`. -/
theorem rep_onHeckeCoset_mem_doubleCoset [IsHeckeTriple Δ H H] (D : HeckeCoset Δ H H) :
    ((ι.onHeckeCoset D).rep : G) ∈
      doubleCoset (ι.bar (D.rep : G) D.rep.property) (H : Set G) H := by
  have h := HeckeCoset.rep_mk_mem_doubleCoset (H₁ := H) (H₂ := H)
    (⟨ι.bar (D.rep : G) D.rep.property, ι.bar_mem_Δ _ D.rep.property⟩ : Δ)
  rwa [← ι.onHeckeCoset_mk, HeckeCoset.mk_rep] at h

/-- {lean}`ι` applied to the chosen representative of {lean}`ι.onHeckeCoset D` lies in the double
coset of the chosen representative of {lean}`D`. -/
theorem bar_rep_onHeckeCoset_mem_doubleCoset [IsHeckeTriple Δ H H] (D : HeckeCoset Δ H H) :
    ι.bar ((ι.onHeckeCoset D).rep : G) (ι.onHeckeCoset D).rep.property ∈
      doubleCoset (D.rep : G) (H : Set G) H := by
  have h := ι.bar_mem_doubleCoset (ι.bar_mem_Δ _ D.rep.property)
    (ι.onHeckeCoset D).rep.property (ι.rep_onHeckeCoset_mem_doubleCoset D)
  rwa [ι.bar_bar] at h

/-- When the anti-involution fixes every double coset, {lean}`ι.bar (g : G) g.property` lies in the
double coset of {lean}`g` for every $`g \in \Delta`. -/
lemma bar_mem_doubleCoset_self [IsHeckeTriple Δ H H]
    (h_fix : ∀ D : HeckeCoset Δ H H, ι.onHeckeCoset D = D) (g : Δ) :
    ι.bar (g : G) g.property ∈ doubleCoset (g : G) (H : Set G) H := by
  have hg := congrArg HeckeCoset.toSet ((ι.onHeckeCoset_mk g).symm.trans (h_fix _))
  rw [HeckeCoset.toSet_mk, HeckeCoset.toSet_mk] at hg
  exact hg ▸ mem_doubleCoset_self H H _

/-- *Whether {name}`bar` fixes a double coset can be tested at any of its elements.* If some
$`x \in HgH` has $`\operatorname{bar}(x)` back in $`HgH`, then $`\operatorname{bar}(g) \in HgH` as
well.

Unlike {name}`bar_mem_doubleCoset_self`, this asks nothing of the other double cosets: it is the
pointwise statement, and it is what lets an argument replace {lean}`g` by a more convenient
representative of its coset — an {lean}`H`-conjugate, say, or an integral witness with better
entries — and still conclude for {lean}`g` itself. -/
lemma bar_mem_doubleCoset_self_of_mem [IsHeckeTriple Δ H H] {g x : G} (hg : g ∈ Δ)
    (hmem : x ∈ doubleCoset g (H : Set G) H)
    (hbar : ι.bar x (IsHeckeTriple.mem_of_mem_doubleCoset hg hmem) ∈
      doubleCoset g (H : Set G) H) :
    ι.bar g hg ∈ doubleCoset g (H : Set G) H := by
  rw [← doubleCoset_eq_of_mem hbar, doubleCoset_eq_of_mem (ι.bar_mem_doubleCoset hg
    (IsHeckeTriple.mem_of_mem_doubleCoset hg hmem) hmem)]
  exact mem_doubleCoset_self H H _

/-- *A factor that {name}`bar` fixes and that centralizes {lean}`g` and {lean}`H` can be split off.*
If $`\operatorname{bar}(g) \in HgH`, {lean}`ι.bar s hs = s`, and {lean}`s` commutes with {lean}`g`
and with every element of {lean}`H`, then $`\operatorname{bar}(s g) \in H (s g) H`.

The scalars of a matrix Hecke datum are the standard source of such an {lean}`s`: being central they
lie in every centralizer ({name}`Subgroup.center_le_centralizer`), and splitting one off reduces a
determinant to its primitive part without disturbing the double coset. -/
lemma bar_mem_doubleCoset_self_mul_of_mem_centralizer {s g : G} (hs : s ∈ Δ) (hg : g ∈ Δ)
    (hs_comm : s ∈ Subgroup.centralizer (insert g (H : Set G))) (hbar : ι.bar s hs = s)
    (hfix : ι.bar g hg ∈ doubleCoset g (H : Set G) H) :
    ι.bar (s * g) (mul_mem hs hg) ∈ doubleCoset (s * g) (H : Set G) H := by
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := mem_doubleCoset.mp hfix
  have hsg : Commute s g :=
    (Subgroup.mem_centralizer_iff.mp hs_comm g (Set.mem_insert _ _)).symm
  have hsh : Commute s h₂ :=
    (Subgroup.mem_centralizer_iff.mp hs_comm h₂ (Set.mem_insert_of_mem _ hh₂)).symm
  refine mem_doubleCoset.mpr ⟨h₁, hh₁, h₂, hh₂, ?_⟩
  rw [ι.bar_mul hs hg (mul_mem hs hg), hbar, heq]
  simp only [mul_assoc, (hsg.mul_right hsh).eq]

/-- Membership in the one-sided count set is invariant under replacing a representative of
a class in {lean}`DecompQuotient H H g₂` by the canonical {name (full := Quotient.out)}`out`. -/
private lemma out_mul_inv_mul_mem {g₁ g₂ d : G} {u : G} (hu : u ∈ H)
    (hmem : (u * g₂)⁻¹ * d ∈ doubleCoset g₁ (H : Set G) H) :
    ((((QuotientGroup.mk ⟨u, hu⟩ : DecompQuotient H H g₂).out : G)) * g₂)⁻¹ * d ∈
      doubleCoset g₁ (H : Set G) H := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul
    ((ConjAct.toConjAct g₂ • H).subgroupOf H) (⟨u, hu⟩ : H)
  have hout : (((QuotientGroup.mk ⟨u, hu⟩ : DecompQuotient H H g₂).out : G)) = u * n := by
    simpa [Subgroup.coe_mul] using congrArg (Subtype.val : H → G) hn
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := mem_doubleCoset.mp hmem
  refine mem_doubleCoset.mpr ⟨g₂⁻¹ * (n : G)⁻¹ * g₂ * h₁,
    H.mul_mem (by simpa [mul_assoc] using H.inv_mem (conj_mem_of_stabilizer g₂ n)) hh₁,
    h₂, hh₂, ?_⟩
  rw [hout]
  calc (u * n * g₂)⁻¹ * d
      = (g₂⁻¹ * (n : G)⁻¹ * g₂) * ((u * g₂)⁻¹ * d) := by group
    _ = (g₂⁻¹ * (n : G)⁻¹ * g₂) * (h₁ * g₁ * h₂) := by rw [heq]
    _ = g₂⁻¹ * (n : G)⁻¹ * g₂ * h₁ * g₁ * h₂ := by group

/-- *Shimura's change of variables, as a double-coset membership.* Write $`d = x y` with
$`x = u g_1` and $`y = x^{-1} d`. Given a decomposition $`\operatorname{bar}(y) = a g_2' b` with
$`b \in H`, barring gives
$`\operatorname{bar}(d) = \operatorname{bar}(y) \cdot \operatorname{bar}(x) = a g_2' b \cdot \operatorname{bar}(g_1) \cdot \operatorname{bar}(u)`,
so the transported one-sided term $`(a g_2')^{-1} \operatorname{bar}(d)` lies in
$`H(\operatorname{bar}(g_1), H)`.

Only the ambient monoid is needed: $`H \le \Delta` places {lean}`u` in {lean}`Δ`, and $`y` is
assumed to lie there. -/
private lemma inv_mul_bar_mem_doubleCoset [IsHeckeTriple Δ H H] {g₁ d u : G} (hg₁ : g₁ ∈ Δ)
    (hd : d ∈ Δ) (hu : u ∈ H) (hy : (u * g₁)⁻¹ * d ∈ Δ) {a b g₂' : G} (hb : b ∈ H)
    (hbar : ι.bar ((u * g₁)⁻¹ * d) hy = a * g₂' * b) :
    (a * g₂')⁻¹ * ι.bar d hd ∈ doubleCoset (ι.bar g₁ hg₁) (H : Set G) H := by
  have huΔ : u ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hu
  have hxΔ : u * g₁ ∈ Δ := mul_mem huΔ hg₁
  have hbard : ι.bar d hd = ι.bar ((u * g₁)⁻¹ * d) hy * (ι.bar g₁ hg₁ * ι.bar u huΔ) := by
    rw [ι.bar_congr (by group : d = u * g₁ * ((u * g₁)⁻¹ * d)) hd (mul_mem hxΔ hy),
      ι.bar_mul hxΔ hy, ι.bar_mul huΔ hg₁]
  refine mem_doubleCoset.mpr ⟨b, hb, ι.bar u huΔ, ι.bar_mem_H huΔ hu, ?_⟩
  rw [hbard, hbar]
  group

/-- A chosen decomposition $`\operatorname{bar}(y) = a \cdot \operatorname{bar}(g_2) \cdot b`, with
$`a, b \in H`, of the image of an element {lean}`y` of $`H g_2 H`
({forward}`HeckeAntiInvolution.bar_eq_barDecomp`). -/
private noncomputable def barDecomp [IsHeckeTriple Δ H H] (g₂ : Δ) {y : G}
    (hy : y ∈ doubleCoset (g₂ : G) (H : Set G) H) : H × H :=
  have h := mem_doubleCoset.mp (ι.bar_mem_doubleCoset g₂.property
    (IsHeckeTriple.mem_of_mem_doubleCoset g₂.property hy) hy)
  (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)

/-- The defining property of {name}`barDecomp`. -/
private lemma bar_eq_barDecomp [IsHeckeTriple Δ H H] (g₂ : Δ) {y : G}
    (hy : y ∈ doubleCoset (g₂ : G) (H : Set G) H) :
    ι.bar y (IsHeckeTriple.mem_of_mem_doubleCoset g₂.property hy) =
      ((ι.barDecomp g₂ hy).1 : G) * ι.bar (g₂ : G) g₂.property * (ι.barDecomp g₂ hy).2 :=
  (mem_doubleCoset.mp (ι.bar_mem_doubleCoset g₂.property
    (IsHeckeTriple.mem_of_mem_doubleCoset g₂.property hy) hy)).choose_spec.2.choose_spec.2

/-- Shimura's change of variables: the anti-involution transports a member $`\sigma_i` of the
one-sided count set of $`m(g_1, g_2; d)` to a member of the one-sided count set of
$`m(\operatorname{bar}(g_2), \operatorname{bar}(g_1); \operatorname{bar}(d))`, namely the left coset
of $`\operatorname{bar}(g_2)` containing $`\operatorname{bar}((\sigma_i g_1)^{-1} d)`. -/
private noncomputable def barFwdMap [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ)
    (p : {i : DecompQuotient H H (g₁ : G) |
      ((i.out : G) * g₁)⁻¹ * (d : G) ∈ doubleCoset (g₂ : G) (H : Set G) H}) :
    {j : DecompQuotient H H (ι.bar (g₂ : G) g₂.property) |
      ((j.out : G) * ι.bar (g₂ : G) g₂.property)⁻¹ * ι.bar (d : G) d.property ∈
        doubleCoset (ι.bar (g₁ : G) g₁.property) (H : Set G) H} :=
  ⟨QuotientGroup.mk (ι.barDecomp g₂ p.property).1,
    out_mul_inv_mul_mem _ (ι.inv_mul_bar_mem_doubleCoset g₁.property d.property
      (p.val.out : H).property _ (ι.barDecomp g₂ p.property).2.property
      (ι.bar_eq_barDecomp g₂ p.property))⟩

/-- {name}`barFwdMap` sends $`\sigma_i` to the class of the left factor of {name}`barDecomp`. -/
private lemma barFwdMap_val [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ)
    (p : {i : DecompQuotient H H (g₁ : G) |
      ((i.out : G) * g₁)⁻¹ * (d : G) ∈ doubleCoset (g₂ : G) (H : Set G) H}) :
    (ι.barFwdMap g₁ g₂ d p).val = QuotientGroup.mk (ι.barDecomp g₂ p.property).1 :=
  (rfl)

/-- The transported class determines the original. If $`\operatorname{bar}(y_1)` and
$`\operatorname{bar}(y_2)`, for $`y_k = (\sigma_k g_1)^{-1} d`, lie in the same left coset of
$`\operatorname{bar}(g_2)`, then $`\operatorname{bar}(y_2) = \operatorname{bar}(y_1) c` with
$`c \in H`; barring again gives $`y_2 = \operatorname{bar}(c) \cdot y_1`, so
$`\sigma_1 g_1 H = \sigma_2 g_1 H`. -/
private lemma barFwdMap_injective [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    Function.Injective (ι.barFwdMap g₁ g₂ d) := by
  intro p₁ p₂ heq
  have hmk : (QuotientGroup.mk (ι.barDecomp g₂ p₁.property).1 :
      DecompQuotient H H (ι.bar (g₂ : G) g₂.property)) =
        QuotientGroup.mk (ι.barDecomp g₂ p₂.property).1 := by
    rw [← barFwdMap_val, ← barFwdMap_val, heq]
  have hconj := conj_mem_of_mk_eq _ hmk
  have hbar₁ := ι.bar_eq_barDecomp g₂ p₁.property
  have hbar₂ := ι.bar_eq_barDecomp g₂ p₂.property
  generalize ι.barDecomp g₂ p₁.property = q₁ at hbar₁ hconj
  generalize ι.barDecomp g₂ p₂.property = q₂ at hbar₂ hconj
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := q₁
  obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := q₂
  set g₂' := ι.bar (g₂ : G) g₂.property
  set x₁ : G := (p₁.val.out : G) * g₁
  set x₂ : G := (p₂.val.out : G) * g₁
  have hy₁ : x₁⁻¹ * (d : G) ∈ Δ := IsHeckeTriple.mem_of_mem_doubleCoset g₂.property p₁.property
  have hy₂ : x₂⁻¹ * (d : G) ∈ Δ := IsHeckeTriple.mem_of_mem_doubleCoset g₂.property p₂.property
  -- `bar y₂ = bar y₁ * c` for an element `c` of `H`
  set c : G := b₁⁻¹ * (g₂'⁻¹ * (a₁⁻¹ * a₂) * g₂') * b₂ with hc
  have hcH : c ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hb₁) hconj) hb₂
  have hcΔ : c ∈ Δ := IsHeckeTriple.mem_of_mem_left (Δ := Δ) H hcH
  have hbar : ι.bar (x₂⁻¹ * (d : G)) hy₂ = ι.bar (x₁⁻¹ * (d : G)) hy₁ * c := by
    rw [hbar₂, hbar₁, hc]
    group
  -- barring again: `y₂ = bar c * y₁`
  have hy : x₂⁻¹ * (d : G) = ι.bar c hcΔ * (x₁⁻¹ * (d : G)) := by
    have h := (ι.bar_bar hy₂ (ι.bar_mem_Δ _ hy₂)).symm
    rwa [ι.bar_congr hbar (ι.bar_mem_Δ _ hy₂) (mul_mem (ι.bar_mem_Δ _ hy₁) hcΔ),
      ι.bar_mul (ι.bar_mem_Δ _ hy₁) hcΔ, ι.bar_bar] at h
  have hcoset : (x₁ : G ⧸ H) = (x₂ : G ⧸ H) := by
    rw [QuotientGroup.eq]
    have : x₁⁻¹ * x₂ = (x₂⁻¹ * (d : G) * (x₁⁻¹ * (d : G))⁻¹)⁻¹ := by group
    rw [this, hy, mul_inv_cancel_right]
    exact H.inv_mem (ι.bar_mem_H hcΔ hcH)
  exact Subtype.ext (mk_out_mul_injective H H (g₁ : G) hcoset)

/-- One direction of {forward}`HeckeAntiInvolution.multiplicity_bar`. -/
private lemma multiplicity_le_bar [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    multiplicity H H H (g₁ : G) (g₂ : G) (d : G) ≤
      multiplicity H H H (ι.bar (g₂ : G) g₂.property) (ι.bar (g₁ : G) g₁.property)
        (ι.bar (d : G) d.property) := by
  -- the target count set is finite: `bar g₂` lies in `Δ`, so its decomposition quotient is
  have : Fintype (DecompQuotient H H (ι.bar (g₂ : G) g₂.property)) :=
    Subgroup.fintypeOfIndexNeZero (IsHeckeTriple.commensurable_conjAct_right (Δ := Δ)
      ⟨_, ι.bar_mem_Δ _ g₂.property⟩).1.relIndex_ne_zero
  rw [multiplicity_eq_card_filter, multiplicity_eq_card_filter]
  exact Nat.card_le_card_of_injective (ι.barFwdMap g₁ g₂ d) (ι.barFwdMap_injective g₁ g₂ d)

/-- *An anti-involution transports Shimura's multiplicity*, exchanging the two factors:
$`m(g_1, g_2; d) = m(\operatorname{bar}(g_2), \operatorname{bar}(g_1); \operatorname{bar}(d))`. The
anti-involution carries a decomposition $`d = x y` with $`x \in H g_1 H` and $`y \in H g_2 H` to
$`\operatorname{bar}(d) = \operatorname{bar}(y) \cdot \operatorname{bar}(x)`, and the left-coset
count defining the multiplicity is matched with the one for the barred elements. No condition on the
action of the anti-involution on double cosets is needed. -/
theorem multiplicity_bar [IsHeckeTriple Δ H H] (g₁ g₂ d : Δ) :
    multiplicity H H H (ι.bar (g₂ : G) g₂.property) (ι.bar (g₁ : G) g₁.property)
        (ι.bar (d : G) d.property) =
      multiplicity H H H (g₁ : G) (g₂ : G) (d : G) := by
  refine le_antisymm ?_ (ι.multiplicity_le_bar g₁ g₂ d)
  have h := ι.multiplicity_le_bar ⟨_, ι.bar_mem_Δ _ g₂.property⟩ ⟨_, ι.bar_mem_Δ _ g₁.property⟩
    ⟨_, ι.bar_mem_Δ _ d.property⟩
  simpa only [ι.bar_bar] using h

/-- *Shimura's multiplicity is symmetric under an anti-involution* (Proposition 3.8 of
{cite "shimura1971"}[Shimura]): when the anti-involution fixes every double coset,
$`m(g_1, g_2; d) = m(g_2, g_1; d)`. -/
theorem multiplicity_comm [IsHeckeTriple Δ H H]
    (h_fix : ∀ D : HeckeCoset Δ H H, ι.onHeckeCoset D = D) (g₁ g₂ d : Δ) :
    multiplicity H H H (g₁ : G) (g₂ : G) (d : G) =
      multiplicity H H H (g₂ : G) (g₁ : G) (d : G) := by
  rw [← ι.multiplicity_bar, multiplicity_doubleCoset_congr_first H H H _ _
      (ι.bar_mem_doubleCoset_self h_fix g₂),
    multiplicity_doubleCoset_congr_second H H H _ _ (ι.bar_mem_doubleCoset_self h_fix g₁),
    multiplicity_doubleCoset_congr _ _ (ι.bar_mem_doubleCoset_self h_fix d)]

end HeckeAntiInvolution

namespace HeckeCosetModule

open HeckeAntiInvolution

variable (R : Type*) {Δ : Submonoid G} {H : Subgroup G} [IsHeckeTriple Δ H H]

/-- The structure constants of the Hecke ring are symmetric under an anti-involution fixing
every double coset. -/
lemma structureConstants_comm [Semiring R] (ι : HeckeAntiInvolution Δ H)
    (h_fix : ∀ D : HeckeCoset Δ H H, ι.onHeckeCoset D = D) (g₁ g₂ : Δ) :
    structureConstants R H H H g₁ g₂ = structureConstants R H H H g₂ g₁ := by
  classical
  ext D
  rw [structureConstants_apply, structureConstants_apply,
    ι.multiplicity_comm h_fix g₁ g₂ D.rep]

/-- *Shimura's commutativity criterion* (Proposition 3.8 of {cite "shimura1971"}[Shimura]): the
Hecke ring over a commutative semiring is commutative when an anti-involution fixes every
double coset. -/
theorem mul_comm_of_antiInvolution [CommSemiring R] (ι : HeckeAntiInvolution Δ H)
    (h_fix : ∀ D : HeckeCoset Δ H H, ι.onHeckeCoset D = D) (f g : 𝕋 Δ H R) :
    f * g = g * f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [mul_def, mul_def, HeckeCosetModule.zero_mul, HeckeCosetModule.mul_zero]
  | hadd f₁ f₂ h₁ h₂ => rw [_root_.add_mul, _root_.mul_add, h₁, h₂]
  | hsingle D₁ a =>
    induction g using HeckeCosetModule.induction_linear with
    | h0 => rw [mul_def, mul_def, HeckeCosetModule.zero_mul, HeckeCosetModule.mul_zero]
    | hadd g₁ g₂ h₁ h₂ => rw [_root_.mul_add, _root_.add_mul, h₁, h₂]
    | hsingle D₂ b =>
      rw [single_mul_single, single_mul_single,
        structureConstants_comm R ι h_fix D₂.rep D₁.rep, smul_comm]

/-- The Hecke ring over a commutative semiring is a commutative semiring when an
anti-involution fixes every double coset (Proposition 3.8 of {cite "shimura1971"}[Shimura]). Not an
instance: the anti-involution is data supplied per application (for $`\operatorname{GL}_2` it is the
transpose). -/
@[instance_reducible]
noncomputable def commSemiringOfAntiInvolution [CommSemiring R] (ι : HeckeAntiInvolution Δ H)
    (h_fix : ∀ D : HeckeCoset Δ H H, ι.onHeckeCoset D = D) : CommSemiring (𝕋 Δ H R) :=
  { instSemiringHeckeRing R with
    mul_comm := mul_comm_of_antiInvolution R ι h_fix }

end HeckeCosetModule
