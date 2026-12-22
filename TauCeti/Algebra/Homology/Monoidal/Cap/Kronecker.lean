/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.Monoidal.Cap.Basic
public import TauCeti.Algebra.Homology.Monoidal.Cup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kronecker pairing of cap and cup products

Let $`D : E \longrightarrow A \otimes B` be a diagonal of chain complexes in a $`k`-linear monoidal
category, let $`a : M \otimes B \longrightarrow B'` be an action of the coefficient object $`M`, and
let $`\nu : M \otimes N \longrightarrow N'` be a pairing of coefficient objects. Suppose that a
cochain $`\psi : B'_q \longrightarrow N'` and a cochain $`\psi' : B_q \longrightarrow N` are
compatible with the action and the pairing, $`a \gg \psi = (M \triangleleft \psi') \gg \nu`. Then
evaluating $`\psi` on the cap product of a chain $`x` of $`E` with a cochain
$`\varphi : A_p \longrightarrow M` is evaluating the cup product of $`\varphi` and $`\psi'` along
$`D` and $`\nu` on $`x`:

$`\langle \psi, x \frown \varphi \rangle = \langle \varphi \smile \psi', x \rangle`,

with no sign, since both sides take the component of $`D` and project to the summand
$`A_p \otimes B_q`. On homology, for cocycles $`\varphi`, $`\psi` and $`\psi'`, the cap product with
the class of $`\varphi` followed by the Kronecker map of the class of $`\psi` is the Kronecker map
of the cup product of the classes of $`\varphi` and $`\psi'`.

For singular chains,
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker")}`TopCat.singularCap_comp_singularKronecker`
is the case $`M = 𝟙_C`, $`N' = N` arbitrary and $`\nu = \lambda_N`, with $`B' = B = C(X; S)`, $`a`
the chain map induced by the left unitor of $`S` (in each degree the left unitor of the object of
chains) and $`\psi' = \psi`.

On classes the compatibility of $`\psi` and $`\psi'` is expressed through the map of cochain
complexes $`\operatorname{Hom}(B, N) \longrightarrow \operatorname{Hom}(M \otimes B, N')`,
$`\psi' \mapsto (M \triangleleft \psi') \gg \nu`: the identity holds for classes $`\psi` and
$`\beta` such that the pull-back of $`\psi` along $`a` is the image of $`\beta` under this map.

## Main results

* {forward}`TauCeti.ChainComplex.capChain_comp`: the identity
  $`\langle \psi, x \frown \varphi \rangle = \langle \varphi \smile \psi', x \rangle` of cochains.
* {forward}`TauCeti.ChainComplex.cap_comp_kronecker`: the identity on homology classes and cocycles.
* {forward}`ChainComplex.linearYonedaObjWhiskerLeft`: the extension of cochains along $`\nu`.
* {forward}`TauCeti.ChainComplex.cap_comp_kronecker_linearYonedaObjWhiskerLeft` and
  {forward}`TauCeti.ChainComplex.cap_comp_kronecker_of_homologyMap_eq`: the identity on homology and
  cohomology classes, for the identity action and for a general action.
* {forward}`TauCeti.ChainComplex.cap_comp_kronecker_of_isIso`: for an invertible action, every class
  $`\beta` has an extension to evaluate, through the inverse of the action.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.3,
  the identity $`\psi(\sigma \frown \varphi) = (\varphi \smile \psi)(\sigma)` relating the cap and
  cup products.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

namespace TauCeti.ChainComplex

variable {C : Type*} [Category* C]

section Chain

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] {A B B' E : ChainComplex C ℕ}
  [A.HasTensor B] {M N N' : C} {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]
  (D : E ⟶ HomologicalComplex.tensorObj A B)
  (a : ((tensorLeft M).mapHomologicalComplex _).obj B ⟶ B') (ν : M ⊗ N ⟶ N')

/-- *The Kronecker pairing of a cap product of chains and cochains*,
$`\langle \psi, x \frown \varphi \rangle = \langle \varphi \smile \psi', x \rangle`: if the cochain
$`\psi : B'_q \longrightarrow N'` is obtained from $`\psi' : B_q \longrightarrow N` through the
action {lean}`a` and the pairing {lean}`ν`, then the cap product with {lean}`φ` followed by
{lean}`ψ` is the cup product of {lean}`φ` and {lean}`ψ'` along {lean}`D` and {lean}`ν`. -/
lemma capChain_comp (p q n : ℕ) (h : p + q = n) (φ : A.X p ⟶ M) (ψ : B'.X q ⟶ N')
    (ψ' : B.X q ⟶ N) (hψ : a.f q ≫ ψ = (M ◁ ψ') ≫ ν) :
    capChain k D a p q n h φ ≫ ψ = cupCochain k D ν p q n h φ ψ' := by
  rw [capChain_apply, cupCochain_apply, Category.assoc, tensorCochain_comp, hψ,
    tensorCochain_whiskerLeft_comp, Category.id_comp]

end Chain

end TauCeti.ChainComplex

namespace ChainComplex

section Whisker

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C] {M N N' : C}

variable (k M) in
/-- *Extension of cochains along a coefficient pairing*: for a pairing
$`\nu : M \otimes N \longrightarrow N'`, the map of cochain complexes
$`\operatorname{Hom}(B, N) \longrightarrow \operatorname{Hom}(M \otimes B, N')` sending a cochain
$`\psi` to $`(M \triangleleft \psi) \gg \nu`. -/
def linearYonedaObjWhiskerLeft (B : ChainComplex C ℕ) (ν : M ⊗ N ⟶ N') :
    B.linearYonedaObj k N ⟶
      ChainComplex.linearYonedaObj (((tensorLeft M).mapHomologicalComplex _).obj B) k N' where
  f i := ModuleCat.ofHom
    { toFun ψ := (M ◁ (ψ : B.X i ⟶ N)) ≫ ν
      map_add' ψ ψ' := (congrArg (· ≫ ν) (MonoidalPreadditive.whiskerLeft_add (X := M)
        (ψ : B.X i ⟶ N) ψ')).trans (Preadditive.add_comp _ _ _ _ _ ν)
      map_smul' r ψ := (congrArg (· ≫ ν) (MonoidalLinear.whiskerLeft_smul M r
        (ψ : B.X i ⟶ N))).trans (Linear.smul_comp _ _ _ r _ ν) }
  comm' i j _ := by
    ext (ψ : B.X i ⟶ N)
    exact (MonoidalCategory.whiskerLeft_comp_assoc M (B.d j i) ψ ν).symm

/-- The extension of a cochain {lean}`ψ` along a pairing {lean}`ν` is {lean}`(M ◁ ψ) ≫ ν`. -/
@[simp↓]
lemma linearYonedaObjWhiskerLeft_f_hom_apply (B : ChainComplex C ℕ) (ν : M ⊗ N ⟶ N') (i : ℕ)
    (ψ : B.X i ⟶ N) :
    (B.linearYonedaObjWhiskerLeft k M ν).f i ψ = (M ◁ ψ) ≫ ν :=
  (rfl)

/-- The extension along {lean}`ν` sends the class of a cocycle to the class of its extension. -/
@[simp]
lemma homologyMap_linearYonedaObjWhiskerLeft_homologyπ_apply (B : ChainComplex C ℕ)
    (ν : M ⊗ N ⟶ N') (i : ℕ) (ψ : (B.linearYonedaObj k N).cycles i) :
    homologyMap (B.linearYonedaObjWhiskerLeft k M ν) i ((B.linearYonedaObj k N).homologyπ i ψ) =
      (ChainComplex.linearYonedaObj (((tensorLeft M).mapHomologicalComplex _).obj B) k N').homologyπ
        i (cyclesMap (B.linearYonedaObjWhiskerLeft k M ν) i ψ) :=
  ConcreteCategory.congr_hom (homologyπ_naturality _ i) ψ

/-- The extension along {lean}`ν` of a cocycle {lean}`ψ` is $`(M \triangleleft \psi) \gg \nu`. -/
@[simp↓]
lemma iCycles_cyclesMap_linearYonedaObjWhiskerLeft_apply (B : ChainComplex C ℕ)
    (ν : M ⊗ N ⟶ N') (i : ℕ) (ψ : (B.linearYonedaObj k N).cycles i) :
    (ChainComplex.linearYonedaObj (((tensorLeft M).mapHomologicalComplex _).obj B) k N').iCycles i
        (cyclesMap (B.linearYonedaObjWhiskerLeft k M ν) i ψ) =
      (M ◁ (B.linearYonedaObj k N).iCycles i ψ) ≫ ν :=
  (ConcreteCategory.congr_hom (cyclesMap_i _ i) ψ).trans
    (B.linearYonedaObjWhiskerLeft_f_hom_apply ν i _)

end Whisker

end ChainComplex

namespace TauCeti.ChainComplex

variable {C : Type*} [Category* C]

section Homology

variable [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C] {A B B' E : ChainComplex C ℕ}
  [A.HasTensor B] {M N N' : C} {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  (D : E ⟶ HomologicalComplex.tensorObj A B)
  (a : ((tensorLeft M).mapHomologicalComplex _).obj B ⟶ B') (ν : M ⊗ N ⟶ N')

/-- *The Kronecker pairing of a cap product on homology*,
$`\langle [\psi], x \frown [\varphi] \rangle = \langle [\varphi] \smile [\psi'], x \rangle`: if the
cocycle {lean}`ψ` of $`\operatorname{Hom}(B', N')` is obtained from the cocycle {lean}`ψ'` of
$`\operatorname{Hom}(B, N)` through the action {lean}`a` and the pairing {lean}`ν`, then capping
with the class of {lean}`φ` and applying the Kronecker map of the class of {lean}`ψ` is the
Kronecker map of the cup product of the classes of {lean}`φ` and {lean}`ψ'`. -/
lemma cap_comp_kronecker (p q n : ℕ) (h : p + q = n) (φ : (A.linearYonedaObj k M).cycles p)
    (ψ : (B'.linearYonedaObj k N').cycles q) (ψ' : (B.linearYonedaObj k N).cycles q)
    (hψ : a.f q ≫ (B'.linearYonedaObj k N').iCycles q ψ =
      (M ◁ (B.linearYonedaObj k N).iCycles q ψ') ≫ ν) :
    cap k D a p q n h ((A.linearYonedaObj k M).homologyπ p φ) ≫
        kronecker k B' N' q ((B'.linearYonedaObj k N').homologyπ q ψ) =
      kronecker k E N' n (cup k D ν p q n h ((A.linearYonedaObj k M).homologyπ p φ)
        ((B.linearYonedaObj k N).homologyπ q ψ')) := by
  rw [← cancel_epi (E.homologyπ n), cap_homologyπ_assoc, kronecker_homologyπ, cup_homologyπ,
    kronecker_homologyπ, iCycles_cupCycles]
  exact (capCycles_i_assoc D a p q n h φ _).trans
    (congrArg (E.iCycles n ≫ ·) (capChain_comp D a ν p q n h _ _ _ hψ))

/-- *The Kronecker pairing of a cap product with an extended class*,
$`\langle \nu(M \otimes \beta), x \frown \alpha \rangle = \langle \alpha \smile \beta, x \rangle`:
capping with a class $`\alpha \in H^p(\operatorname{Hom}(A, M))` along the diagonal {lean}`D` and
the identity action of {lean}`M`, into $`H_q(M \otimes B)`, and then evaluating the extension of a
class $`\beta \in H^q(\operatorname{Hom}(B, N))` along the pairing {lean}`ν`, is evaluating the cup
product of {lean}`α` and {lean}`β` along {lean}`D` and {lean}`ν`. -/
lemma cap_comp_kronecker_linearYonedaObjWhiskerLeft (p q n : ℕ) (h : p + q = n)
    (α : (A.linearYonedaObj k M).homology p) (β : (B.linearYonedaObj k N).homology q) :
    cap k D (𝟙 _) p q n h α ≫ kronecker k _ N' q
        (homologyMap (B.linearYonedaObjWhiskerLeft k M ν) q β) =
      kronecker k E N' n (cup k D ν p q n h α β) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  rw [ChainComplex.homologyMap_linearYonedaObjWhiskerLeft_homologyπ_apply]
  refine cap_comp_kronecker D (𝟙 _) ν p q n h φ _ ψ ?_
  rw [ChainComplex.iCycles_cyclesMap_linearYonedaObjWhiskerLeft_apply, HomologicalComplex.id_f]
  exact Category.id_comp _

/-- *The Kronecker pairing of a cap product on homology classes*,
$`\langle \psi, x \frown \alpha \rangle = \langle \alpha \smile \beta, x \rangle`: if the pull-back
along the action $`a : M \otimes B \longrightarrow B'` of a class
$`\psi \in H^q(\operatorname{Hom}(B', N'))` is the extension along the pairing {lean}`ν` of a class
$`\beta \in H^q(\operatorname{Hom}(B, N))`, then capping with a class {lean}`α` along {lean}`D` and
{lean}`a` and evaluating {lean}`ψ` is evaluating the cup product of {lean}`α` and {lean}`β` along
{lean}`D` and {lean}`ν`. This is the class-level form of
{name}`TauCeti.ChainComplex.cap_comp_kronecker`. -/
lemma cap_comp_kronecker_of_homologyMap_eq (p q n : ℕ) (h : p + q = n)
    (α : (A.linearYonedaObj k M).homology p) (ψ : (B'.linearYonedaObj k N').homology q)
    (β : (B.linearYonedaObj k N).homology q)
    (hψ : homologyMap (K := B'.linearYonedaObj k N')
        (L := ChainComplex.linearYonedaObj (((tensorLeft M).mapHomologicalComplex _).obj B) k N')
        ((linearYonedaFunctor k N').map a.op) q ψ =
      homologyMap (B.linearYonedaObjWhiskerLeft k M ν) q β) :
    cap k D a p q n h α ≫ kronecker k B' N' q ψ =
      kronecker k E N' n (cup k D ν p q n h α β) := by
  have hcap := cap_naturality D a D (𝟙 _) (𝟙 E) (𝟙 A) (𝟙 B) a (by simp) (by simp) p q n h α
  simp only [op_id, CategoryTheory.Functor.map_id, linearYonedaFunctor_obj, homologyMap_id,
    ModuleCat.hom_id, LinearMap.id_coe, id_eq, Category.id_comp] at hcap
  rw [← hcap, Category.assoc, ← kronecker_naturality, hψ,
    cap_comp_kronecker_linearYonedaObjWhiskerLeft]

/-- *The Kronecker pairing of a cap product along an invertible action*,
$`\langle \nu(M \otimes \beta), x \frown \alpha \rangle = \langle \alpha \smile \beta, x \rangle`:
when the action $`a : M \otimes B \longrightarrow B'` is invertible, every class
$`\beta \in H^q(\operatorname{Hom}(B, N))` extends along {lean}`ν` to a class of
$`H^q(\operatorname{Hom}(B', N'))`, through the inverse of {lean}`a`, and evaluating it on the cap
product with {lean}`α` along {lean}`D` and {lean}`a` is evaluating the cup product of {lean}`α` and
{lean}`β` along {lean}`D` and {lean}`ν`. -/
lemma cap_comp_kronecker_of_isIso [IsIso a] (p q n : ℕ) (h : p + q = n)
    (α : (A.linearYonedaObj k M).homology p) (β : (B.linearYonedaObj k N).homology q) :
    cap k D a p q n h α ≫ kronecker k B' N' q
        (homologyMap (K := ChainComplex.linearYonedaObj
            (((tensorLeft M).mapHomologicalComplex _).obj B) k N')
          (L := B'.linearYonedaObj k N') ((linearYonedaFunctor k N').map (inv a).op) q
          (homologyMap (B.linearYonedaObjWhiskerLeft k M ν) q β)) =
      kronecker k E N' n (cup k D ν p q n h α β) := by
  refine cap_comp_kronecker_of_homologyMap_eq D a ν p q n h α _ β ?_
  exact (homologyMapIso ((linearYonedaFunctor k N').mapIso (asIso a).op) q).inv_hom_id_apply _

end Homology

end TauCeti.ChainComplex
