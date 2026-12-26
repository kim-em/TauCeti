/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.FiberBundle.Principal.Equiv
public import TauCeti.Topology.FiberBundle.Principal.Extension
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.FiberBundle.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibre product of principal bundles

Given a principal $`G`-bundle $`P` and a principal $`H`-bundle $`Q` over the same base $`B`, their
*fibre product* {forward_lean}`TauCeti.PrincipalBundle.FiberProd P Q` has fibre $`P b \times Q b`
over $`b`, with the componentwise right action of $`G \times H`:
$`(p, q) \cdot (g, h) = (p \cdot g, q \cdot h)`. It is a principal $`(G \times H)`-bundle
({forward}`TauCeti.PrincipalBundle.FiberProd.instPrincipalBundle`), whose division map is the pair
of division maps ({forward}`TauCeti.PrincipalBundle.FiberProd.division_mk`).

The total space carries the topology induced from the product of the two total spaces, and the fibre
bundle structure is Mathlib's fibrewise product $`P \times^{b} Q` ({name}`FiberBundle.prod`): every
trivialization of its atlas is a product $`\operatorname{prod}(e_1, e_2)` of trivializations of the
atlases of $`P` and $`Q`. Mathlib asks for {name}`Zero` on the fibres, used only for the values of
the inverse of $`\operatorname{prod}(e_1, e_2)` outside its base set; the fibres of a principal
bundle have no zero, so the instance here supplies the point with coordinate $`1` in the preferred
trivialization instead. The fibre product is a separate type
{forward_lean (ns := TauCeti.PrincipalBundle.FiberProd)}`FiberProd P Q b` rather than
$`P b \times Q b`, so that its action of $`(G \times H)^{mop}` does not compete with Mathlib's
actions on products.

Fibre products are the first step of the constructions that combine two principal bundles: the twist
of a $`\mathrm{Spin}^c` structure by a principal $`U(1)`-bundle is the extension of structure group
of the fibre product along the multiplication
$`\mathrm{Spin}^c(n) \times U(1) \to \mathrm{Spin}^c(n)`.

Equivalences $`\varphi : P \simeq P'` and $`\psi : Q \simeq Q'` of principal bundles
({name}`TauCeti.PrincipalBundle.Equiv`) induce an equivalence of fibre products
$`(p, q) \mapsto (\varphi p, \psi q)` ({forward}`TauCeti.PrincipalBundle.Equiv.fiberProd`),
compatible with identities, inverses and composites.

Extending the fibre product along the second projection $`G \times H \to H` gives back $`Q`
({forward}`TauCeti.PrincipalBundle.FiberProd.extendSndEquiv`): the projection $`(p, q) \mapsto q` is
equivariant along it, so it induces $`[(p, q), h] \mapsto q \cdot h`.

## Main definitions

* {forward}`TauCeti.PrincipalBundle.FiberProd`: the fibre product of two bundles over the same base.
* {forward}`TauCeti.PrincipalBundle.FiberProd.mk`,
  {forward (full := TauCeti.PrincipalBundle.FiberProd.fst)}`FiberProd.fst`,
  {forward (full := TauCeti.PrincipalBundle.FiberProd.snd)}`FiberProd.snd`: its points and their
  components.
* {forward}`TauCeti.PrincipalBundle.Equiv.fiberProd`: the equivalence of fibre products induced by
  equivalences of the factors.
* {forward}`TauCeti.PrincipalBundle.FiberProd.extendSndEquiv`: the equivalence
  $`(P \times_B Q) \times_{\mathrm{pr}_2} H \simeq Q` of principal $`H`-bundles.

## Main results

* {forward}`TauCeti.PrincipalBundle.FiberProd.instPrincipalBundle`: the fibre product of a principal
  $`G`-bundle and a principal $`H`-bundle is a principal $`(G \times H)`-bundle.
* {forward}`TauCeti.PrincipalBundle.FiberProd.continuous_iff`: a map into the total space is
  continuous exactly when its two components are.
* {forward}`TauCeti.PrincipalBundle.FiberProd.division_mk`: the division map is componentwise.
* {forward}`TauCeti.PrincipalBundle.FiberProd.division_mk_eq_prod_division`,
  {forward}`TauCeti.PrincipalBundle.FiberProd.mk_eq_mk_iff_division_mem_ker` and
  {forward}`TauCeti.PrincipalBundle.FiberProd.mk_surjective_of_surjective`: for maps
  $`\varphi : R \to P` and $`\psi : R \to Q` from a principal $`K`-bundle, equivariant along a
  monoid homomorphism $`\rho` from $`K` to $`G` and a monoid homomorphism $`\chi` from $`K` to $`H`,
  the pair $`r \mapsto (\varphi r, \psi r)` carries divisions to their images under the monoid
  homomorphism $`(\rho, \chi)` from $`K` to $`G \times H`; so it identifies two points exactly when
  their division lies in the kernel of $`(\rho, \chi)`, and it is onto every fibre when
  $`(\rho, \chi)` is onto.
* {forward}`TauCeti.PrincipalBundle.FiberProd.extendSndEquiv_toEquiv_inl`: the equivalence
  $`(P \times_B Q) \times_{\mathrm{pr}_2} H \simeq Q` sends $`[(p, q), 1]` to $`q`.

## References

* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §4 (fibre products of principal bundles).
-/

public section

open Bundle MulOpposite Topology

namespace TauCeti.PrincipalBundle

variable {B : Type*}

/-- The *fibre product* of two bundles {lean}`P` and {lean}`Q` over the same base: its fibre over
{lean}`b` is {lean}`P b × Q b`. For a principal $`G`-bundle {lean}`P` and a principal $`H`-bundle
{lean}`Q` it is a principal $`(G \times H)`-bundle
({forward}`TauCeti.PrincipalBundle.FiberProd.instPrincipalBundle`). -/
@[expose]
def FiberProd (P Q : B → Type*) (b : B) : Type _ :=
  P b × Q b

namespace FiberProd

variable {P Q : B → Type*} {b : B}

/-- The point $`(p, q)` of the fibre product. -/
@[expose]
def mk (p : P b) (q : Q b) : FiberProd P Q b :=
  (p, q)

/-- The first component of a point of the fibre product. -/
@[expose]
def fst (z : FiberProd P Q b) : P b :=
  Prod.fst (α := P b) (β := Q b) z

/-- The second component of a point of the fibre product. -/
@[expose]
def snd (z : FiberProd P Q b) : Q b :=
  Prod.snd (α := P b) (β := Q b) z

@[simp]
theorem fst_mk (p : P b) (q : Q b) : (mk p q).fst = p :=
  (rfl)

@[simp]
theorem snd_mk (p : P b) (q : Q b) : (mk p q).snd = q :=
  (rfl)

@[simp]
theorem mk_fst_snd (z : FiberProd P Q b) : mk z.fst z.snd = z :=
  (rfl)

@[ext]
theorem ext {z w : FiberProd P Q b} (h₁ : z.fst = w.fst) (h₂ : z.snd = w.snd) : z = w :=
  Prod.ext (α := P b) (β := Q b) h₁ h₂

/-- Two points $`(p, q)` and $`(p', q')` of the fibre product are equal exactly when $`p = p'` and
$`q = q'`. -/
@[simp]
theorem mk_inj {p p' : P b} {q q' : Q b} : mk p q = mk p' q' ↔ p = p' ∧ q = q' :=
  Prod.mk_inj (α := P b) (β := Q b)

/-- The fibres of the fibre product carry the product topology. -/
instance instTopologicalSpace [∀ b, TopologicalSpace (P b)] [∀ b, TopologicalSpace (Q b)]
    (b : B) : TopologicalSpace (FiberProd P Q b) :=
  inferInstanceAs (TopologicalSpace (P b × Q b))

variable (G H : Type*)

/-- The total space of the fibre product carries the topology induced from the product of the two
total spaces ({name}`FiberBundle.Prod.topologicalSpace`). -/
instance instTopologicalSpaceTotalSpace [TopologicalSpace (TotalSpace G P)]
    [TopologicalSpace (TotalSpace H Q)] : TopologicalSpace (TotalSpace (G × H) (FiberProd P Q)) :=
  FiberBundle.Prod.topologicalSpace G P H Q

section Topology

variable {G H} [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace H Q)]

/-- The map from the total space of the fibre product to the product of the two total spaces is
inducing. -/
theorem isInducing_diag :
    IsInducing fun z : TotalSpace (G × H) (FiberProd P Q) ↦
      ((⟨z.proj, z.snd.fst⟩ : TotalSpace G P), (⟨z.proj, z.snd.snd⟩ : TotalSpace H Q)) :=
  FiberBundle.Prod.isInducing_diag G P H Q

/-- *Continuity into the fibre product*: a map into the total space of the fibre product is
continuous exactly when its two components, read in the total spaces of {lean}`P` and {lean}`Q`,
are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → TotalSpace (G × H) (FiberProd P Q)} :
    Continuous f ↔ Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.fst⟩ : TotalSpace G P)) ∧
      Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.snd⟩ : TotalSpace H Q)) :=
  isInducing_diag.continuous_iff.trans continuous_prodMk

/-- The first component of a point of the fibre product, as a point of the total space of {lean}`P`,
depends continuously on the point. -/
@[fun_prop]
theorem continuous_totalSpaceMk_fst :
    Continuous fun z : TotalSpace (G × H) (FiberProd P Q) ↦
      (⟨z.proj, z.snd.fst⟩ : TotalSpace G P) :=
  (continuous_iff.1 continuous_id).1

/-- The second component of a point of the fibre product, as a point of the total space of
{lean}`Q`, depends continuously on the point. -/
@[fun_prop]
theorem continuous_totalSpaceMk_snd :
    Continuous fun z : TotalSpace (G × H) (FiberProd P Q) ↦
      (⟨z.proj, z.snd.snd⟩ : TotalSpace H Q) :=
  (continuous_iff.1 continuous_id).2

/-- A pair of continuous families of points of {lean}`P` and {lean}`Q` over the same varying base
point is a continuous family of points of the fibre product. -/
theorem _root_.Continuous.totalSpaceMk_fiberProdMk {Z : Type*} [TopologicalSpace Z] {f : Z → B}
    {p : ∀ z, P (f z)} {q : ∀ z, Q (f z)} (hp : Continuous fun z ↦ TotalSpace.mk' G (f z) (p z))
    (hq : Continuous fun z ↦ TotalSpace.mk' H (f z) (q z)) :
    Continuous fun z ↦ TotalSpace.mk' (G × H) (E := FiberProd P Q) (f z) (mk (p z) (q z)) :=
  continuous_iff.2 ⟨hp, hq⟩

end Topology

section Action

variable {G H} [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

/-- The componentwise right action of $`G \times H` on the fibres of the fibre product:
$`(p, q) \cdot (g, h) = (p \cdot g, q \cdot h)`. -/
instance instMulAction (b : B) : MulAction (G × H)ᵐᵒᵖ (FiberProd P Q b) where
  smul g z := mk (op g.unop.1 • z.fst) (op g.unop.2 • z.snd)
  one_smul z := ext (one_smul Gᵐᵒᵖ z.fst) (one_smul Hᵐᵒᵖ z.snd)
  mul_smul g g' z := ext (mul_smul (op g.unop.1) (op g'.unop.1) z.fst)
    (mul_smul (op g.unop.2) (op g'.unop.2) z.snd)

@[simp]
theorem op_smul_mk (p : P b) (q : Q b) (g : G) (h : H) :
    op (g, h) • mk p q = mk (op g • p) (op h • q) :=
  (rfl)

@[simp]
theorem fst_smul (z : FiberProd P Q b) (g : (G × H)ᵐᵒᵖ) : (g • z).fst = op g.unop.1 • z.fst :=
  (rfl)

@[simp]
theorem snd_smul (z : FiberProd P Q b) (g : (G × H)ᵐᵒᵖ) : (g • z).snd = op g.unop.2 • z.snd :=
  (rfl)

end Action

section Bundle

variable [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]

/-- Use the point with coordinate $`1` in {name}`FiberBundle.homeomorphAt` as the off-domain
value for inverse trivializations. This is not a global {name}`Zero` instance. -/
@[instance_reducible] noncomputable def zeroFromOne [One G] (b : B) : Zero (P b) :=
  ⟨(FiberBundle.homeomorphAt G P b).symm 1⟩

/-- The point chosen by {name}`zeroFromOne` has coordinate $`1` in the preferred trivialization. -/
@[simp]
theorem zeroFromOne_apply [One G] (b : B) :
    (zeroFromOne (G := G) (P := P) b).zero = (FiberBundle.homeomorphAt G P b).symm 1 := by rfl

/-- The fibre product is a fibre bundle via {name}`FiberBundle.prod`, using {name}`zeroFromOne`
for the off-domain values of inverse trivializations. -/
noncomputable instance instFiberBundle [One G] [One H] : FiberBundle (G × H) (FiberProd P Q) :=
  letI : ∀ b, Zero (P b) := zeroFromOne (G := G)
  letI : ∀ b, Zero (Q b) := zeroFromOne (G := H)
  FiberBundle.prod G P H Q
variable [Group G] [Group H] [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Hᵐᵒᵖ (Q b)]

/-- *The fibre product of principal bundles is principal*: for a principal {lean}`G`-bundle
{lean}`P` and a principal {lean}`H`-bundle {lean}`Q` over the same base, the fibre product, with
$`G \times H` acting componentwise, is a principal $`(G \times H)`-bundle. Each trivialization of
its atlas is a product $`\operatorname{prod}(e_1, e_2)` of equivariant trivializations, so it is
equivariant. -/
instance instPrincipalBundle [PrincipalBundle G P] [PrincipalBundle H Q] :
    PrincipalBundle (G × H) (FiberProd P Q) where
  isEquivariant_trivialization' e he := by
    obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := he.out
    exact ⟨fun b hb z g ↦ Prod.ext (e₁.snd_apply_smul hb.1 z.fst g.1)
      (e₂.snd_apply_smul hb.2 z.snd g.2)⟩

/-- *The division map of the fibre product is componentwise*: the element of $`G \times H` carrying
$`(p, q)` to $`(p', q')` is the pair of the element of {lean}`G` carrying {lean}`p` to {lean}`p'`
and the element of {lean}`H` carrying {lean}`q` to {lean}`q'`. -/
@[simp]
theorem division_mk [PrincipalBundle G P] [PrincipalBundle H Q] (p p' : P b) (q q' : Q b) :
    division (G × H) (mk p q) (mk p' q') = (division G p p', division H q q') :=
  division_eq_iff.2 (by rw [op_smul_mk, smul_division, smul_division])

section Pair

variable {G H} [PrincipalBundle G P] [PrincipalBundle H Q] {K : Type*} [Group K] {R : B → Type*}
  [∀ b, MulAction Kᵐᵒᵖ (R b)] {ρ : K →* G} {χ : K →* H} {φ : ∀ b, R b → P b}
  {ψ : ∀ b, R b → Q b}

/-- *A pair of equivariant maps is onto the fibres of the fibre product* when the pair of
homomorphisms {lean}`(ρ, χ) : K →* G × H` is onto: if $`\varphi : R \to P` is equivariant along
{lean}`ρ : K →* G` and $`\psi : R \to Q` along {lean}`χ : K →* H`, every point $`(p, q)` over
{lean}`b` is $`(\varphi r, \psi r)` for some $`r` over {lean}`b`. -/
theorem mk_surjective_of_surjective [Nonempty (R b)]
    (hφ : ∀ b (r : R b) (k : K), φ b (op k • r) = op (ρ k) • φ b r)
    (hψ : ∀ b (r : R b) (k : K), ψ b (op k • r) = op (χ k) • ψ b r)
    (hsurj : Function.Surjective (ρ.prod χ)) :
    Function.Surjective fun r : R b ↦ mk (φ b r) (ψ b r) := by
  intro z
  obtain ⟨r⟩ := ‹Nonempty (R b)›
  obtain ⟨k, hk⟩ := hsurj (division (G × H) (mk (φ b r) (ψ b r)) z)
  refine ⟨op k • r, ?_⟩
  dsimp only
  rw [hφ, hψ, ← op_smul_mk, ← MonoidHom.prod_apply, hk, smul_division]

variable [TopologicalSpace K] [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [PrincipalBundle K R]

/-- *The division map of a pair of equivariant maps.* If $`\varphi : R \to P` is equivariant along
{lean}`ρ : K →* G` and $`\psi : R \to Q` along {lean}`χ : K →* H`, the element of $`G \times H`
carrying $`(\varphi r, \psi r)` to $`(\varphi r', \psi r')` is the image under $`(\rho, \chi)` of
the element of {lean}`K` carrying {lean}`r` to {lean}`r'`. -/
theorem division_mk_eq_prod_division (hφ : ∀ b (r : R b) (k : K), φ b (op k • r) = op (ρ k) • φ b r)
    (hψ : ∀ b (r : R b) (k : K), ψ b (op k • r) = op (χ k) • ψ b r) (r r' : R b) :
    division (G × H) (mk (φ b r) (ψ b r)) (mk (φ b r') (ψ b r')) =
      ρ.prod χ (division K r r') := by
  obtain ⟨k, rfl⟩ : ∃ k : K, op k • r = r' := ⟨division K r r', smul_division r r'⟩
  simp [hφ, hψ, division_mk]

/-- *Fibres of a pair of equivariant maps.* If $`\varphi : R \to P` is equivariant along
{lean}`ρ : K →* G` and $`\psi : R \to Q` along {lean}`χ : K →* H`, two points {lean}`r` and
{lean}`r'` of a fibre of {lean}`R` have the same image
$`(\varphi r, \psi r) = (\varphi r', \psi r')` exactly when the element of {lean}`K` carrying
{lean}`r` to {lean}`r'` lies in the kernel of {lean}`(ρ, χ) : K →* G × H`. -/
theorem mk_eq_mk_iff_division_mem_ker
    (hφ : ∀ b (r : R b) (k : K), φ b (op k • r) = op (ρ k) • φ b r)
    (hψ : ∀ b (r : R b) (k : K), ψ b (op k • r) = op (χ k) • ψ b r) (r r' : R b) :
    mk (φ b r) (ψ b r) = mk (φ b r') (ψ b r') ↔ division K r r' ∈ (ρ.prod χ).ker := by
  rw [MonoidHom.mem_ker, ← division_mk_eq_prod_division hφ hψ, division_eq_iff, op_one, one_smul]

end Pair

section ExtendSnd

variable {G H} [IsTopologicalGroup H] [PrincipalBundle G P] [PrincipalBundle H Q]

variable (P Q) in
/-- *Extending the fibre product along the second projection gives back the second factor*: the
equivalence of principal {lean}`H`-bundles $`(P \times_B Q) \times_{\mathrm{pr}_2} H \simeq Q`,
$`[(p, q), h] \mapsto q \cdot h`, induced by the projection $`(p, q) \mapsto q`, which is
equivariant along the second projection $`G \times H \to H`. -/
noncomputable def extendSndEquiv :
    Equiv H (Extend (FiberProd P Q) (ContinuousMonoidHom.snd G H : G × H →* H)
      (map_continuous (ContinuousMonoidHom.snd G H))) Q :=
  Extend.principalEquivOfEquivariant (P := FiberProd P Q) _ _ (fun _ z ↦ z.snd)
    (fun _ z g ↦ by
      rw [snd_smul, unop_op]
      simp only [MonoidHom.coe_ofClass, ContinuousMonoidHom.snd_toFun])
    continuous_totalSpaceMk_snd

/-- *The equivalence $`(P \times_B Q) \times_{\mathrm{pr}_2} H \simeq Q` at $`[(p, q), 1]`*: it
sends $`[(p, q), 1]` to {lean}`q`. Not {attr}`@[simp]`:
{name (scope := "TauCeti.Topology.Algebra.ContinuousMonoidHom.Prod")}`ContinuousMonoidHom.coe_snd`
rewrites the coerced projection in its left-hand side to {name}`MonoidHom.snd`. -/
theorem extendSndEquiv_toEquiv_inl (p : P b) (q : Q b) :
    (extendSndEquiv P Q).toEquiv b
        (Extend.inl (ContinuousMonoidHom.snd G H : G × H →* H)
          (map_continuous (ContinuousMonoidHom.snd G H)) (mk p q)) = q := by
  rw [extendSndEquiv, Extend.principalEquivOfEquivariant_toEquiv, Extend.equivOfEquivariant_inl,
    snd_mk]

end ExtendSnd

end Bundle

end FiberProd

namespace Equiv

variable {G H : Type*} [Group G] [Group H] {P P' P'' Q Q' Q'' : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [TopologicalSpace (TotalSpace G P')]
  [TopologicalSpace (TotalSpace G P'')] [TopologicalSpace (TotalSpace H Q)]
  [TopologicalSpace (TotalSpace H Q')] [TopologicalSpace (TotalSpace H Q'')]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [∀ b, MulAction Gᵐᵒᵖ (P' b)] [∀ b, MulAction Gᵐᵒᵖ (P'' b)]
  [∀ b, MulAction Hᵐᵒᵖ (Q b)] [∀ b, MulAction Hᵐᵒᵖ (Q' b)] [∀ b, MulAction Hᵐᵒᵖ (Q'' b)]

/-- *Equivalences of fibre products*: equivalences $`\varphi : P \simeq P'` of principal
{lean}`G`-bundles and $`\psi : Q \simeq Q'` of principal {lean}`H`-bundles induce the equivalence
$`(p, q) \mapsto (\varphi p, \psi q)` of the fibre products. -/
@[expose]
def fiberProd (φ : Equiv G P P') (ψ : Equiv H Q Q') :
    Equiv (G × H) (FiberProd P Q) (FiberProd P' Q') where
  toEquiv b :=
    { toFun z := FiberProd.mk (φ.toEquiv b z.fst) (ψ.toEquiv b z.snd)
      invFun z := FiberProd.mk ((φ.toEquiv b).symm z.fst) ((ψ.toEquiv b).symm z.snd)
      left_inv z := by simp
      right_inv z := by simp }
  continuous_toFun :=
    (φ.continuous_toFun.comp FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
      (ψ.continuous_toFun.comp FiberProd.continuous_totalSpaceMk_snd)
  continuous_invFun :=
    (φ.continuous_invFun.comp FiberProd.continuous_totalSpaceMk_fst).totalSpaceMk_fiberProdMk
      (ψ.continuous_invFun.comp FiberProd.continuous_totalSpaceMk_snd)
  map_smul b z g := congrArg₂ FiberProd.mk (φ.map_smul b z.fst g.1) (ψ.map_smul b z.snd g.2)

variable {b : B}

@[simp]
theorem fiberProd_toEquiv_mk (φ : Equiv G P P') (ψ : Equiv H Q Q') (p : P b) (q : Q b) :
    (φ.fiberProd ψ).toEquiv b (FiberProd.mk p q) = FiberProd.mk (φ.toEquiv b p) (ψ.toEquiv b q) :=
  (rfl)

@[simp]
theorem fiberProd_toEquiv_fst (φ : Equiv G P P') (ψ : Equiv H Q Q') (z : FiberProd P Q b) :
    ((φ.fiberProd ψ).toEquiv b z).fst = φ.toEquiv b z.fst :=
  (rfl)

@[simp]
theorem fiberProd_toEquiv_snd (φ : Equiv G P P') (ψ : Equiv H Q Q') (z : FiberProd P Q b) :
    ((φ.fiberProd ψ).toEquiv b z).snd = ψ.toEquiv b z.snd :=
  (rfl)

@[simp]
theorem fiberProd_toEquiv_symm_fst (φ : Equiv G P P') (ψ : Equiv H Q Q') (z : FiberProd P' Q' b) :
    (((φ.fiberProd ψ).toEquiv b).symm z).fst = (φ.toEquiv b).symm z.fst :=
  (rfl)

@[simp]
theorem fiberProd_toEquiv_symm_snd (φ : Equiv G P P') (ψ : Equiv H Q Q') (z : FiberProd P' Q' b) :
    (((φ.fiberProd ψ).toEquiv b).symm z).snd = (ψ.toEquiv b).symm z.snd :=
  (rfl)

/-- The identities of {lean}`P` and {lean}`Q` induce the identity of the fibre product. -/
@[simp]
theorem fiberProd_refl : (refl G P).fiberProd (refl H Q) = refl (G × H) (FiberProd P Q) :=
  (rfl)

/-- The inverse of the equivalence of fibre products induced by {lean}`φ` and {lean}`ψ` is induced
by the inverses of {lean}`φ` and {lean}`ψ`. -/
@[simp]
theorem fiberProd_symm (φ : Equiv G P P') (ψ : Equiv H Q Q') :
    (φ.fiberProd ψ).symm = φ.symm.fiberProd ψ.symm :=
  (rfl)

/-- The composite of the equivalences of fibre products induced by $`\varphi, \psi` and by
$`\varphi', \psi'` is induced by the composites {lean}`φ.trans φ'` and {lean}`ψ.trans ψ'`. -/
@[simp]
theorem fiberProd_trans (φ : Equiv G P P') (φ' : Equiv G P' P'') (ψ : Equiv H Q Q')
    (ψ' : Equiv H Q' Q'') : (φ.fiberProd ψ).trans (φ'.fiberProd ψ') =
      (φ.trans φ').fiberProd (ψ.trans ψ') :=
  (rfl)

end Equiv

end TauCeti.PrincipalBundle
