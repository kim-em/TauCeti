/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the Mumford correspondence

Let $`G` be a monoid scheme over $`S`. This file studies the kernel of the normalized Mumford
correspondence
$`\operatorname{mumfordClass}(G) : \operatorname{Pic}(G) \to \operatorname{Pic}(G \times_S G)`: a
class $`c` lies in it when $`m^*c \cdot \pi^*e^*c = p_1^*c \cdot p_2^*c`. Equivalently:

* the pairing $`\langle x, y\rangle_c` vanishes on all pairs of $`T`-points, that is,
  $`(x y)^*c \cdot 1^*c = x^*c \cdot y^*c` for every $`T` over $`S`
  ({forward (full := TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_pairing_eq_one)}`mem_ker_mumfordClass_iff_forall_pairing_eq_one`);
* the Mumford map $`\varphi_L` is trivial
  ({forward (full := TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one)}`mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`).
  Its value at a point $`a : T \longrightarrow G` is the rigidified class of
  $`t_a^*L_T \otimes L_T^{-1} \otimes \pi_T^*(e_T^*L_T \otimes (a^*L_T)^{-1})`; the factor pulled
  back from $`T` makes it trivial along the unit. Thus the kernel of
  $`\operatorname{mumfordClass}(G)` is the kernel of $`L \mapsto \varphi_L`.

Classes pulled back from $`S` lie in the kernel, and the kernel is stable under pullback along
homomorphisms and under base change. When the cube class of $`L` is trivial, every value
$`\varphi_L(a)` at a point $`a : T \longrightarrow G` lies in the kernel for the base change $`G_T`
({forward (full := TauCeti.GroupScheme.mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one)}`mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one`).
For $`c` in the kernel, the map $`x \mapsto x^*c / 1^*c` is a homomorphism from $`T`-points of $`G`
to $`\operatorname{Pic}(T)`
({forward (full := TauCeti.GroupScheme.kerMumfordClassPointHom)}`kerMumfordClassPointHom`). On a
group scheme, taking $`x = \mathbb{1}_G` (the universal point) gives
$`[n]^*c = c^n \cdot \pi^*(e^*c)^{1 - n}` for every integer $`n`
({forward (full := TauCeti.GroupScheme.pullback_zpow_id_of_mem_ker_mumfordClass)}`pullback_zpow_id_of_mem_ker_mumfordClass`).

The quotient
$`\operatorname{MumfordQuotient}(G) = \operatorname{Pic}(G) / \ker(\operatorname{mumfordClass}(G))`
carries an injective homomorphism
{forward (full := TauCeti.GroupScheme.MumfordQuotient.toMumfordClass)}`MumfordQuotient.toMumfordClass`
into $`\operatorname{Pic}(G \times_S G)`, so two classes have the same image in it exactly when they
have the same Mumford class. It is contravariant in homomorphisms of monoid schemes
({forward (full := TauCeti.GroupScheme.MumfordQuotient.pullback)}`MumfordQuotient.pullback`) and
receives a base-change map
({forward (full := TauCeti.GroupScheme.MumfordQuotient.baseChange)}`MumfordQuotient.baseChange`).

For an arbitrary monoid scheme the kernel need not be the subgroup of algebraically trivial classes.
For instance, on $`E \times \mathbb{Z}/2` with $`E` an elliptic curve over an algebraically closed
field, a class $`(L_0, L_1)` with $`L_0, L_1 \in \operatorname{Pic}^0(E)` is algebraically trivial,
but it lies in the kernel only when $`L_0 \cong L_1`. For an abelian variety $`A` the kernel is the
classical $`\operatorname{Pic}^0(A)` and the quotient is the Néron–Severi group (Mumford, §8; Milne,
Corollary 12.8); this specialization is
{module -checked}`TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri`.

## References

* D. Mumford, _Abelian Varieties_, §8, the definition of $`\operatorname{Pic}^0` and Theorem 1
  there.
* J. S. Milne, _Abelian Varieties_ (2022 revision), Corollary 12.8.
* B. Conrad, _Polarizations_, the discussion of the $`\operatorname{Pic}^0` kernel, p. 8.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.GroupScheme

noncomputable section

variable {S : Scheme.{u}}

/-! ### Characterizations of the kernel -/

section Monoid

variable {G : Over S} [MonObj G]

/-- A class lies in the kernel of {lean}`mumfordClass G` exactly when its pairing vanishes on all
pairs of $`T`-points: for every $`T` over {lean}`S` and all $`x y : T \longrightarrow G`,
$`(x y)^*c \cdot (x^*c)^{-1} \cdot (y^*c)^{-1} \cdot 1^*c = 1`. -/
theorem mem_ker_mumfordClass_iff_forall_pairing_eq_one {c : LineBundleClass G.left} :
    c ∈ (mumfordClass G).ker ↔ ∀ (T : Over S) (x y : T ⟶ G), LineBundleClass.pairing c x y = 1 := by
  rw [MonoidHom.mem_ker, mumfordClass_eq_pairing]
  refine ⟨fun h T x y ↦ ?_, fun h ↦ h _ _ _⟩
  -- Every pair of points factors through the universal pair of projections.
  simpa only [LineBundleClass.pullback_pairing, lift_fst, lift_snd, h,
    LineBundleClass.pullback_one] using
      (LineBundleClass.pullback_pairing c (lift x y) (fst G G) (snd G G)).symm

/-- For a class {lean}`c` in the kernel of {lean}`mumfordClass G`,
$`(x y)^*c \cdot 1^*c = x^*c \cdot y^*c` for all {lean}`T`-points {lean}`x` and {lean}`y`. -/
theorem pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) {T : Over S} (x y : T ⟶ G) :
    LineBundleClass.pullback (x * y).left c * LineBundleClass.pullback (1 : T ⟶ G).left c =
      LineBundleClass.pullback x.left c * LineBundleClass.pullback y.left c := by
  have h := mem_ker_mumfordClass_iff_forall_pairing_eq_one.mp hc T x y
  rw [LineBundleClass.pairing_def] at h
  rw [← div_eq_one, ← h]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

/-- When every line bundle on the base is trivial, for instance over a field or a local ring, a
class {lean}`c` lies in the kernel of {lean}`mumfordClass G` exactly when
$`m^*c = p_1^*c \cdot p_2^*c` on $`G \times_S G`. -/
theorem mem_ker_mumfordClass_iff_of_subsingleton [Subsingleton (LineBundleClass S)]
    {c : LineBundleClass G.left} :
    c ∈ (mumfordClass G).ker ↔ LineBundleClass.pullback μ[G].left c =
      LineBundleClass.pullback (fst G G).left c * LineBundleClass.pullback (snd G G).left c := by
  -- The unit object of `Over S` has underlying scheme `S`.
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass S))
  have h : LineBundleClass.pullback (toUnit (G ⊗ G) ≫ η[G]).left c = 1 := by
    rw [Over.comp_left, ← LineBundleClass.pullback_comp, Subsingleton.elim
      (LineBundleClass.pullback η[G].left c) 1, LineBundleClass.pullback_one]
  rw [MonoidHom.mem_ker, mumfordClass_apply, h, _root_.mul_one, div_eq_one]

/-- Classes pulled back from the base lie in the kernel of {lean}`mumfordClass G`. -/
theorem pullback_hom_mem_ker_mumfordClass (N : LineBundleClass S) :
    LineBundleClass.pullback G.hom N ∈ (mumfordClass G).ker :=
  MonoidHom.mem_ker.mpr (mumfordClass_pullback_hom G N)

/-- Pullback along a homomorphism of monoid schemes carries the kernel of the Mumford
correspondence into the kernel of the Mumford correspondence. -/
theorem pullback_mem_ker_mumfordClass {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    {c : LineBundleClass H.left} (hc : c ∈ (mumfordClass H).ker) :
    LineBundleClass.pullback f.left c ∈ (mumfordClass G).ker := by
  rw [MonoidHom.mem_ker, ← pullback_mumfordClass, MonoidHom.mem_ker.mp hc,
    LineBundleClass.pullback_one]

/-- The kernel of {lean}`mumfordClass H` pulls back into the kernel of {lean}`mumfordClass G` along
a homomorphism $`f : G \longrightarrow H`. -/
theorem ker_mumfordClass_le_comap {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    (mumfordClass H).ker ≤ (mumfordClass G).ker.comap (LineBundleClass.pullbackHom f.left) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_mem_ker_mumfordClass f hc)

/-- *The kernel of {lean}`mumfordClass G` is the kernel of the Mumford map.* The class of {lean}`L`
lies in the kernel exactly when the Mumford map $`\varphi_L` takes every point
$`a : T \longrightarrow G` to the trivial rigidified class, that is, when
$`t_a^*L_T \otimes L_T^{-1} \otimes \pi_T^*(e_T^*L_T \otimes (a^*L_T)^{-1})` is trivial for every
$`a`. -/
theorem mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one (L : InvertibleSheaf G.left) :
    LineBundleClass.mk L ∈ (mumfordClass G).ker ↔ ∀ (T : Over S) (a : T ⟶ G),
      ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) =
        (1 : RigidifiedLineBundleClass
          (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h T a ↦ ?_, fun h ↦ ?_⟩
  · -- Forgetting the rigidification is injective, as the base-changed unit is a section.
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)
    rw [toLineBundleClass_mumfordPicardMap_app_eq_pullback, h, LineBundleClass.pullback_one,
      RigidifiedLineBundleClass.toLineBundleClass_one]
  · -- Evaluate at the universal point `𝟙 G`, where the family is the Mumford bundle itself.
    have h₁ := congrArg RigidifiedLineBundleClass.toLineBundleClass (h G (𝟙 G))
    rwa [toLineBundleClass_mumfordPicardMap_app_eq_pullback, id_whiskerRight, Over.id_left,
      LineBundleClass.pullback_id, RigidifiedLineBundleClass.toLineBundleClass_one] at h₁

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- The kernel of the Mumford correspondence is stable under base change: if {lean}`c` lies in the
kernel of {lean}`mumfordClass G`, its pullback to the base change $`G \times_S S'` lies in the
kernel of the Mumford correspondence of that monoid scheme over {lean}`S'`. -/
theorem pullback_snd_mem_ker_mumfordClass {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) :
    LineBundleClass.pullback (pullback.snd g G.hom) c ∈
      (mumfordClass (Over.mk (pullback.fst g G.hom))).ker := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.pullback_mk, mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one]
  intro T a
  have hb := mumfordPicardMap_app_baseChange g L a
  rw [(mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one L).mp hc] at hb
  -- The base-change comparison of rigidified Picard functors is injective on each test object.
  let e := (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom)).app (op T)
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact hb.trans (map_one e.hom.hom).symm

/-- The kernel of {lean}`mumfordClass G` pulls back into the kernel of the Mumford correspondence of
the base change $`G \times_S S'`. -/
theorem ker_mumfordClass_le_comap_pullback_snd :
    (mumfordClass G).ker ≤ (mumfordClass (Over.mk (pullback.fst g G.hom))).ker.comap
      (LineBundleClass.pullbackHom (pullback.snd g G.hom)) :=
  fun _ hc ↦ (Subgroup.mem_comap.mpr <| by
    rw [LineBundleClass.pullbackHom_apply]
    exact pullback_snd_mem_ker_mumfordClass g hc)

/-- *$`\varphi_L(a)` is translation invariant over {lean}`T`.* If the cube class of {lean}`L` is
trivial, then for every point $`a : T \longrightarrow G` the underlying class of $`\varphi_L(a)` on
$`G_T` has trivial Mumford class on $`G_T \times_T G_T`. -/
theorem mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one
    {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordClass (Over.mk (pullback.fst T.hom G.hom))
      (RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap L).app (op T) ⟨a⟩)) = 1 := by
  rw [← MonoidHom.mem_ker]
  refine mem_ker_mumfordClass_iff_forall_pairing_eq_one.mpr fun U x y ↦ ?_
  rw [LineBundleClass.pairing_def]
  simp only [pullback_left_toLineBundleClass_mumfordPicardMap_app, baseChangePointToBase_mul,
    baseChangePointToBase_one, LineBundleClass.pairing_mul_right_of_cubeClass_eq_one hc,
    LineBundleClass.pairing_one_right, mul_inv_cancel_comm, mul_inv_cancel]
  exact mul_one _

end BaseChange

/-! ### Points of a class in the kernel -/

/-- For a class {lean}`c` in the kernel of {lean}`mumfordClass G`, the map $`x \mapsto x^*c / 1^*c`
from {lean}`T`-points of {lean}`G` to $`\operatorname{Pic}(T)`. It is a homomorphism of monoids
because the pairing of {lean}`c` vanishes. -/
def kerMumfordClassPointHom (c : (mumfordClass G).ker) (T : Over S) :
    (T ⟶ G) →* LineBundleClass T.left where
  toFun x := LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c
  map_one' := div_self' _
  map_mul' x y := by
    rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
      ← pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass c.property x y]
    ac_rfl

/-- {lean}`kerMumfordClassPointHom c T x` is $`x^*c / 1^*c`. -/
@[simp]
theorem kerMumfordClassPointHom_apply (c : (mumfordClass G).ker) {T : Over S} (x : T ⟶ G) :
    kerMumfordClassPointHom c T x =
      LineBundleClass.pullback x.left c / LineBundleClass.pullback (1 : T ⟶ G).left c :=
  (rfl)

end Monoid

/-- For a class {lean}`c` in the kernel of the Mumford correspondence of a group scheme and a
{lean}`T`-point {lean}`x`, $`(x^n)^*c = (x^*c)^n \cdot (1^*c)^{1 - n}` for every integer {lean}`n`.
-/
theorem pullback_zpow_of_mem_ker_mumfordClass {G : Over S} [GrpObj G]
    {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) {T : Over S} (x : T ⟶ G) (n : ℤ) :
    LineBundleClass.pullback (x ^ n).left c =
      LineBundleClass.pullback x.left c ^ n *
        LineBundleClass.pullback (1 : T ⟶ G).left c ^ (1 - n) := by
  have h := map_zpow (kerMumfordClassPointHom ⟨c, hc⟩ T) x n
  simp only [kerMumfordClassPointHom_apply, div_zpow] at h
  rw [div_eq_iff_eq_mul] at h
  rw [h, zpow_sub, zpow_one, div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv]

/-- For a class {lean}`c` in the kernel of the Mumford correspondence of a group scheme,
multiplication by an integer {lean}`n` pulls {lean}`c` back to $`c^n \cdot \pi^*(e^*c)^{1 - n}`. In
particular $`[-1]^*c = c^{-1} \cdot \pi^*(e^*c)^2`. -/
theorem pullback_zpow_id_of_mem_ker_mumfordClass {G : Over S} [GrpObj G]
    {c : LineBundleClass G.left}
    (hc : c ∈ (mumfordClass G).ker) (n : ℤ) :
    LineBundleClass.pullback (𝟙 G ^ n).left c =
      c ^ n * LineBundleClass.pullback G.hom (LineBundleClass.pullback η[G].left c) ^ (1 - n) := by
  rw [pullback_zpow_of_mem_ker_mumfordClass hc, Over.id_left, LineBundleClass.pullback_id,
    Hom.one_def, Over.comp_left, Over.toUnit_left, LineBundleClass.pullback_comp]

/-! ### The quotient by the kernel -/

/-- The quotient $`\operatorname{Pic}(G) / \ker(\operatorname{mumfordClass}(G))` of the Picard group
of a monoid scheme {lean}`G` by the kernel of the normalized Mumford correspondence. For an abelian
variety it is the Néron–Severi group; for a general monoid scheme it can differ from the quotient by
algebraic equivalence. -/
def MumfordQuotient (G : Over S) [MonObj G] : Type (u + 1) :=
  LineBundleClass G.left ⧸ (mumfordClass G).ker

instance (G : Over S) [MonObj G] : CommGroup (MumfordQuotient G) :=
  inferInstanceAs (CommGroup (LineBundleClass G.left ⧸ (mumfordClass G).ker))

namespace MumfordQuotient

variable {G : Over S} [MonObj G]

/-- The class of a line-bundle class in the quotient by the kernel of {lean}`mumfordClass G`. -/
def mk : LineBundleClass G.left →* MumfordQuotient G :=
  QuotientGroup.mk' (mumfordClass G).ker

/-- Every element of {lean}`MumfordQuotient G` is the class of a line-bundle class. -/
theorem mk_surjective : Function.Surjective (mk : LineBundleClass G.left → MumfordQuotient G) :=
  QuotientGroup.mk'_surjective _

/-- A line-bundle class has trivial class in {lean}`MumfordQuotient G` exactly when it lies in the
kernel of {lean}`mumfordClass G`. -/
@[simp]
theorem mk_eq_one_iff {c : LineBundleClass G.left} : mk c = 1 ↔ c ∈ (mumfordClass G).ker :=
  QuotientGroup.eq_one_iff c

/-- The kernel of the class map to {lean}`MumfordQuotient G` is the kernel of
{lean}`mumfordClass G`. -/
@[simp]
theorem ker_mk : (mk : LineBundleClass G.left →* MumfordQuotient G).ker = (mumfordClass G).ker :=
  QuotientGroup.ker_mk' _

/-- Two line-bundle classes have the same class in {lean}`MumfordQuotient G` exactly when their
quotient lies in the kernel of {lean}`mumfordClass G`. -/
theorem mk_eq_mk_iff_div_mem {c d : LineBundleClass G.left} :
    mk c = mk d ↔ c / d ∈ (mumfordClass G).ker := by
  rw [← mk_eq_one_iff, map_div, div_eq_one]

/-- Two line-bundle classes have the same class in {lean}`MumfordQuotient G` exactly when they have
the same normalized Mumford class. -/
theorem mk_eq_mk_iff {c d : LineBundleClass G.left} :
    mk c = mk d ↔ mumfordClass G c = mumfordClass G d := by
  rw [mk_eq_mk_iff_div_mem, MonoidHom.mem_ker, map_div, div_eq_one]

/-- Classes pulled back from the base have trivial class in {lean}`MumfordQuotient G`. -/
@[simp]
theorem mk_pullback_hom (N : LineBundleClass S) : mk (LineBundleClass.pullback G.hom N) = 1 :=
  mk_eq_one_iff.mpr (pullback_hom_mem_ker_mumfordClass N)

/-- Two homomorphisms out of {lean}`MumfordQuotient G` agree once they agree on classes of
line-bundle classes. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : MumfordQuotient G →* M}
    (h : φ.comp mk = ψ.comp mk) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ h

/-- The universal property of {lean}`MumfordQuotient G`: a homomorphism out of
$`\operatorname{Pic}(G)` whose kernel contains the kernel of {lean}`mumfordClass G` descends to
{lean}`MumfordQuotient G`. It is unique by {name}`hom_ext`. -/
def lift {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) : MumfordQuotient G →* M :=
  QuotientGroup.lift _ φ hφ

/-- On the class of {lean}`c`, the descended homomorphism {lean}`lift φ hφ` takes the value
{lean}`φ c`. -/
@[simp]
theorem lift_mk {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) (c : LineBundleClass G.left) :
    lift φ hφ (mk c) = φ c :=
  (rfl)

/-- The descended homomorphism {lean}`lift φ hφ` composed with the class map is {lean}`φ`. -/
@[simp]
theorem lift_comp_mk {M : Type*} [Monoid M] (φ : LineBundleClass G.left →* M)
    (hφ : (mumfordClass G).ker ≤ φ.ker) : (lift φ hφ).comp mk = φ :=
  MonoidHom.ext (lift_mk φ hφ)

/-- The normalized Mumford correspondence on {lean}`MumfordQuotient G`, an injective homomorphism
into $`\operatorname{Pic}(G \times_S G)`. -/
def toMumfordClass : MumfordQuotient G →* LineBundleClass (Limits.pullback G.hom G.hom) :=
  QuotientGroup.kerLift (mumfordClass G)

/-- On the class of {lean}`c`, the Mumford correspondence of {lean}`MumfordQuotient G` is the
Mumford class of {lean}`c`. -/
@[simp]
theorem toMumfordClass_mk (c : LineBundleClass G.left) :
    toMumfordClass (mk c) = mumfordClass G c :=
  (rfl)

/-- The Mumford correspondence is injective on {lean}`MumfordQuotient G`. -/
theorem toMumfordClass_injective :
    Function.Injective (toMumfordClass : MumfordQuotient G →* _) :=
  QuotientGroup.kerLift_injective _

/-- On a commutative monoid scheme, the Mumford class of an element of {lean}`MumfordQuotient G` is
invariant under
interchanging the two factors of $`G \times_S G`. -/
@[simp]
theorem pullback_pullbackSymmetry_hom_toMumfordClass [IsCommMonObj G] (x : MumfordQuotient G) :
    LineBundleClass.pullback (Limits.pullbackSymmetry G.hom G.hom).hom (toMumfordClass x) =
      toMumfordClass x := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  exact pullback_pullbackSymmetry_hom_mumfordClass G c

/-- Pullback of classes in {name}`MumfordQuotient` along a homomorphism of monoid schemes. -/
def pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f] :
    MumfordQuotient H →* MumfordQuotient G :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom f.left) (ker_mumfordClass_le_comap f)

/-- Pullback of classes in {name}`MumfordQuotient` is induced by pullback of line-bundle classes. -/
@[simp]
theorem pullback_mk {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (c : LineBundleClass H.left) : pullback f (mk c) = mk (LineBundleClass.pullback f.left c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by the kernel of `mumfordClass`.
  have h := QuotientGroup.map_mk' _ _ _ (ker_mumfordClass_le_comap f) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

/-- Pullback along the identity is the identity of {lean}`MumfordQuotient G`. -/
@[simp]
theorem pullback_id : pullback (𝟙 G) = MonoidHom.id (MumfordQuotient G) := by
  ext c
  simp [Over.id_left]

/-- Pullback of classes in {name}`MumfordQuotient` is contravariantly functorial. -/
theorem pullback_comp {H K : Over S} [MonObj H] [MonObj K] (f : G ⟶ H) (g : H ⟶ K) [IsMonHom f]
    [IsMonHom g] : pullback (f ≫ g) = (pullback f).comp (pullback g) := by
  ext c
  simp [Over.comp_left]

/-- Pullback of classes in {name}`MumfordQuotient` only depends on the morphism. Since
{lean}`pullback f` takes an {lean}`IsMonHom f` instance, {lean}`f` cannot be rewritten in place;
rewrite with this lemma instead. -/
theorem pullback_congr {H : Over S} [MonObj H] {f g : G ⟶ H} [IsMonHom f] [IsMonHom g]
    (h : f = g) : pullback f = pullback g := by
  subst h
  rfl

/-- The Mumford correspondence of {name}`MumfordQuotient` commutes with pullback along a
homomorphism {lean}`f`, through $`f \times f` on the products. -/
theorem toMumfordClass_pullback {H : Over S} [MonObj H] (f : G ⟶ H) [IsMonHom f]
    (x : MumfordQuotient H) :
    toMumfordClass (pullback f x) =
      LineBundleClass.pullback (X := Limits.pullback G.hom G.hom)
        (Y := Limits.pullback H.hom H.hom) (f ⊗ₘ f).left (toMumfordClass x) := by
  obtain ⟨c, rfl⟩ := mk_surjective x
  simp only [pullback_mk, toMumfordClass_mk, pullback_mumfordClass]

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

attribute [local instance] baseChangeMonObj

/-- The base-change map of {name}`MumfordQuotient` along $`g : S' \longrightarrow S`, induced by
pullback of line-bundle classes along the projection $`G \times_S S' \longrightarrow G`. -/
def baseChange : MumfordQuotient G →* MumfordQuotient (Over.mk (pullback.fst g G.hom)) :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom (pullback.snd g G.hom))
    (ker_mumfordClass_le_comap_pullback_snd g)

/-- The base-change map of {name}`MumfordQuotient` is induced by pullback of line-bundle classes. -/
@[simp]
theorem baseChange_mk (c : LineBundleClass G.left) :
    baseChange g (mk c) = mk (LineBundleClass.pullback (pullback.snd g G.hom) c) := by
  -- Both sides unfold to the quotient map of `LineBundleClass` by the kernel of `mumfordClass`.
  have h := QuotientGroup.map_mk' _ _ _ (ker_mumfordClass_le_comap_pullback_snd g) c
  rw [LineBundleClass.pullbackHom_apply] at h
  exact h

end BaseChange

end MumfordQuotient

end

end TauCeti.GroupScheme
