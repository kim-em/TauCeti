/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Ample
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Néron–Severi group of an abelian variety

For an abelian variety $`A` over a field $`K`, $`\operatorname{Pic}^0(A)` is the kernel of
$`L \mapsto \varphi_L`, equivalently the kernel of the normalized Mumford correspondence
$`\operatorname{mumfordClass}(A) : \operatorname{Pic}(A) \to \operatorname{Pic}(A \times A)`
({name}`TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`). Since
every line bundle on $`\operatorname{Spec} K` is trivial, it consists of the classes with
$`m^*c = p_1^*c \cdot p_2^*c`
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.mem_picZero_iff)}`AbelianVariety.mem_picZero_iff`).
Over an algebraically closed field this is equivalent to Mumford's definition of
$`\operatorname{Pic}^0` by $`T_x^*L \cong L` for all closed points $`x`, which are the $`K`-points
(Mumford, §8): this is the seesaw argument of
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.mem_picZero_iff_forall_pullback_mulLeft)}`AbelianVariety.mem_picZero_iff_forall_pullback_mulLeft`.
These are the classes algebraically equivalent to zero (Mumford, §8). Over a general field the
condition must be imposed on all $`T`-points $`x : T \longrightarrow A`, as in the characterization
by $`\varphi_L` above, not only on $`K`-points.

The Néron–Severi group {forward}`TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri` of $`A` is
the quotient $`\operatorname{Pic}(A) / \operatorname{Pic}^0(A)`, that is,
$`\operatorname{MumfordQuotient}(A)`. Its API (the class map, the criterion for two classes to
agree, the injective Mumford class, pullback along homomorphisms and base change) is that of
{name}`TauCeti.GroupScheme.MumfordQuotient`.

For a general monoid scheme the kernel of the Mumford correspondence can differ from the subgroup of
algebraically trivial classes, which is why the names
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.picZero)}`picZero` and
{forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri)}`NeronSeveri` are reserved
for abelian varieties.

In positive dimension no ample class lies in $`\operatorname{Pic}^0(A)`
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.dim_eq_zero_of_isAmple_of_mem_picZero)}`AbelianVariety.dim_eq_zero_of_isAmple_of_mem_picZero`):
for $`c \in \operatorname{Pic}^0(A)` the class $`c \cdot [-1]^*c` is trivial, while it is ample when
$`c` is, and an abelian variety with an ample trivial class is quasi-affine and proper, hence finite
over $`K`. In particular the trivial class is not ample
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.not_isAmple_one)}`AbelianVariety.not_isAmple_one`),
so the zero homomorphism $`\varphi_{\mathcal{O}_A}` is not a polarization, and the Néron–Severi
class of an ample class has infinite order
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.not_isOfFinOrder_mk_of_isAmple)}`AbelianVariety.not_isOfFinOrder_mk_of_isAmple`).
The same argument, applied to the restriction of an ample class $`c` to an abelian variety $`B`
mapping into the kernel $`K(c)` of the Mumford map, shows that $`B` has dimension zero
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.dim_eq_zero_of_isAmple_of_mem_pairingKernel)}`AbelianVariety.dim_eq_zero_of_isAmple_of_mem_pairingKernel`);
this is the input for the finiteness of $`K(L)` for ample $`L` (Mumford, §6, Application 1).

## References

* D. Mumford, _Abelian Varieties_, §8, the definition of $`\operatorname{Pic}^0` and Theorem 1
  there, and (iv) ($`[-1]^*L \cong L^{-1}` for $`L \in \operatorname{Pic}^0`); §6, Application 1
  ($`K(L)` is finite for ample $`L`).
* J. S. Milne, _Abelian Varieties_ (2022 revision), Corollary 12.8.
* B. Conrad, _Polarizations_, the discussion of the $`\operatorname{Pic}^0` kernel, p. 8.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The subgroup $`\operatorname{Pic}^0(A)` of the Picard group of an abelian variety {lean}`A`: the
kernel of the normalized Mumford correspondence, equivalently of $`L \mapsto \varphi_L`. -/
noncomputable abbrev picZero (A : AbelianVariety K) : Subgroup (LineBundleClass A.toScheme) :=
  (GroupScheme.mumfordClass A.toOver).ker

/-- A class {lean}`c` on an abelian variety lies in $`\operatorname{Pic}^0` exactly when
$`m^*c = p_1^*c \cdot p_2^*c` on $`A \times A`. -/
theorem mem_picZero_iff (A : AbelianVariety K) {c : LineBundleClass A.toScheme} :
    c ∈ A.picZero ↔ LineBundleClass.pullback μ[A.toOver].left c =
      LineBundleClass.pullback (fst A.toOver A.toOver).left c *
        LineBundleClass.pullback (snd A.toOver A.toOver).left c :=
  GroupScheme.mem_ker_mumfordClass_iff_of_subsingleton

/-- *Mumford's definition of $`\operatorname{Pic}^0`.* Over an algebraically closed field {lean}`K`,
a class {lean}`c` on an abelian variety {lean}`A` lies in $`\operatorname{Pic}^0(A)` exactly when it
is invariant under translation by every {lean}`K`-point $`x` of {lean}`A`: $`t_x^*c = c`, where
$`t_x` is {name}`TauCeti.MonObj.mulLeft` applied to $`x`. -/
theorem mem_picZero_iff_forall_pullback_mulLeft [IsAlgClosed K] (A : AbelianVariety K)
    {c : LineBundleClass A.toScheme} :
    c ∈ A.picZero ↔ ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      LineBundleClass.pullback (MonObj.mulLeft x).left c = c :=
  GroupScheme.mumfordClass_eq_one_iff_forall_pullback_mulLeft

/-- The *Néron–Severi group* $`\operatorname{Pic}(A) / \operatorname{Pic}^0(A)` of an abelian
variety {lean}`A`. -/
noncomputable abbrev NeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  GroupScheme.MumfordQuotient A.toOver

/-! ### Ample classes are not algebraically trivial -/

/-- *An ample class is not algebraically trivial in positive dimension.* An abelian variety
carrying an ample class in $`\operatorname{Pic}^0` has dimension zero. -/
theorem dim_eq_zero_of_isAmple_of_mem_picZero {A : AbelianVariety K}
    {c : LineBundleClass A.toScheme} (ha : c.IsAmple) (hc : c ∈ A.picZero) : A.dim = 0 :=
  (isFinite_toOver_hom_iff A).mp (GroupScheme.isFinite_hom_of_isAmple_of_mem_ker_mumfordClass ha hc)

/-- The trivial line-bundle class of a positive-dimensional abelian variety is not ample. Thus
the zero homomorphism $`\varphi_{\mathcal{O}_A}` is not a polarization. -/
theorem not_isAmple_one {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ¬ (1 : LineBundleClass A.toScheme).IsAmple :=
  fun ha ↦ hA (dim_eq_zero_of_isAmple_of_mem_picZero ha A.picZero.one_mem)

/-- *Abelian varieties inside $`K(c)` for an ample class {lean}`c` are zero-dimensional.* Let
$`f : B \longrightarrow A` be a homomorphism of abelian varieties whose underlying morphism is
affine, for instance an abelian subvariety or an isogeny. If {lean}`f` lies in the kernel $`K(c)(B)`
of the pairing of an ample class {lean}`c` on {lean}`A`, that is, $`t_{f(b)}^*c` agrees with
{lean}`c` up to a class from the test scheme, then {lean}`B` has dimension zero. -/
theorem dim_eq_zero_of_isAmple_of_mem_pairingKernel {A B : AbelianVariety K} (f : B ⟶ A)
    [IsAffineHom (Hom.toSchemeHom f)] {c : LineBundleClass A.toScheme} (ha : c.IsAmple)
    (hf : Hom.toOverHom f ∈ LineBundleClass.pairingKernel c B.toOver) : B.dim = 0 :=
  (isFinite_toOver_hom_iff B).mp
    (GroupScheme.isFinite_hom_of_isAmple_of_mem_pairingKernel (Hom.toOverHom f) ha hf)

/-- On a positive-dimensional abelian variety, the Néron–Severi class of an ample class has
infinite order. -/
theorem not_isOfFinOrder_mk_of_isAmple {A : AbelianVariety K} (hA : A.dim ≠ 0)
    {c : LineBundleClass A.toScheme} (ha : c.IsAmple) :
    ¬ IsOfFinOrder (GroupScheme.MumfordQuotient.mk c : A.NeronSeveri) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  rw [← map_pow, GroupScheme.MumfordQuotient.mk_eq_one_iff] at h
  exact hA (dim_eq_zero_of_isAmple_of_mem_picZero (ha.pow hn) h)

end TauCeti.AlgebraicGeometry.AbelianVariety
