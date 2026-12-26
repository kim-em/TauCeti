/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
public import TauCeti.RingTheory.Grassmannian.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Incidence conditions between Grassmannian points

For two quotient Grassmannian points $`N` and $`P` of the same module, the containment
$`N \le P` (as submodules) means that the quotient map by $`P` factors through the quotient
by $`N`. The content of the image of $`N` in the quotient by $`P` defines its incidence ideal.
This ideal vanishes exactly when the containment holds, and its formation commutes with
arbitrary base change. Thus it defines a closed condition on pairs of Grassmannian points,
including consecutive members of a flag. In a nonempty list of points the sum of the
incidence ideals for all strictly ordered pairs equals the sum for consecutive pairs
({forward}`Module.Grassmannian.iSup_incidenceLocus_eq_iSup_incidenceLocus_succ`).

More generally, for points $`N` of the Grassmannian of $`M` and $`P` of that of $`M'`, and a linear
map $`f : M \to M'`, the content of the image of $`N` under $`f` followed by the quotient map by
$`P` is the ideal {name (full := Module.Grassmannian.mapIncidenceLocus)}`mapIncidenceLocus` of $`N`,
$`f` and $`P`, which vanishes exactly when $`f(N) \subseteq P`. Its formation commutes with base
change of the two points and of $`f`. Containment is the case $`f = \operatorname{id}`
({forward}`Module.Grassmannian.mapIncidenceLocus_id`), and stability of $`N` under an endomorphism
is the case $`P = N`
({name (scope := "TauCeti.RingTheory.Grassmannian.StableLocus")}`Module.Grassmannian.stableLocus`).
For $`f` an inclusion between lattices of a periodic lattice chain, the condition
$`f(N) \subseteq P` is a transition condition of the lattice-chain models of Rapoport–Zink.

An ideal $`J` contains the transition ideal precisely when $`f(N) \subseteq P + JM'`
({forward}`Module.Grassmannian.mapIncidenceLocus_le_iff_le_sup`). For containment this means the
kernels are nested after adding $`JM` to each
({forward}`Module.Grassmannian.incidenceLocus_le_iff_sup_le_sup`).

The construction uses the projective-module content developed in
{module}`TauCeti.RingTheory.FittingIdeal.Content`.

The containment criterion modulo an ideal and the identity
{forward (full := Module.Grassmannian.iSup_incidenceLocus_eq_iSup_incidenceLocus_succ)}`iSup_incidenceLocus_eq_iSup_incidenceLocus_succ`
adapt Richard Eager's the source's containment criterion modulo an ideal and the source's
adjacent-incidence identity from his unpublished Grassmannians formalization to arbitrary ambient
modules.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique_ I (1971), (9.9.3.2),
  for consecutive conditions in the definition of flag schemes, with reversed indexing.

* M. Rapoport, Th. Zink, _Period spaces for p-divisible groups_, Annals of Mathematics Studies
  141 (1996), Definition 3.27, for the transition conditions of lattice-chain models.
-/

public section

universe u v v' w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {M' : Type v'} [AddCommGroup M'] [Module R M'] {k l : ℕ}

/-- The ideal imposing containment of the submodule of {lean}`N` in that of {lean}`P`: the content
of the image of {lean}`N` in the finite projective quotient by {lean}`P`. -/
noncomputable def incidenceLocus (N : G(k, M; R)) (P : G(l, M; R)) : Ideal R :=
  (N.toSubmodule.map P.toSubmodule.mkQ).minorsIdeal 1

/-- The incidence ideal is the ideal of $`1 \times 1` minors of the image in the second quotient. -/
theorem incidenceLocus_def (N : G(k, M; R)) (P : G(l, M; R)) :
    N.incidenceLocus P = (N.toSubmodule.map P.toSubmodule.mkQ).minorsIdeal 1 :=
  (rfl)

/-- The ideal imposing that a linear map {lean}`f` sends the submodule of {lean}`N` into that of
{lean}`P`: the content of the image of {lean}`N` under {lean}`f` followed by the projection to the
finite projective quotient by {lean}`P`. -/
noncomputable def mapIncidenceLocus (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    Ideal R :=
  (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f)).minorsIdeal 1

/-- {lean}`N.mapIncidenceLocus f P` is the content of the image of {lean}`N` in the quotient by
{lean}`P` under {lean}`f`. -/
theorem mapIncidenceLocus_def (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    N.mapIncidenceLocus f P = (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f)).minorsIdeal 1 :=
  (rfl)

/-- An ideal contains {lean}`N.mapIncidenceLocus f P` exactly when it contains every functional on
the quotient by {lean}`P` evaluated at the class of $`f(x)`, for every vector $`x` of {lean}`N`. -/
theorem mapIncidenceLocus_le_iff (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R))
    (J : Ideal R) :
    N.mapIncidenceLocus f P ≤ J ↔
      ∀ (φ : Module.Dual R (M' ⧸ P.toSubmodule)) (x : M),
        x ∈ N.toSubmodule → φ (P.toSubmodule.mkQ (f x)) ∈ J := by
  rw [mapIncidenceLocus_def, Submodule.minorsIdeal_one_le_iff]
  refine ⟨fun h φ x hx ↦ h φ _ ⟨x, hx, rfl⟩, ?_⟩
  rintro h φ _ ⟨x, hx, rfl⟩
  exact h φ x hx

/-- An ideal {lean}`J` contains the transition ideal exactly when the image of the first kernel
under {lean}`f` is contained in the sum of the second kernel and $`JM'`. -/
theorem mapIncidenceLocus_le_iff_le_sup (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R))
    (J : Ideal R) :
    N.mapIncidenceLocus f P ≤ J ↔ N.toSubmodule.map f ≤ J • ⊤ ⊔ P.toSubmodule := by
  rw [mapIncidenceLocus_def, Submodule.minorsIdeal_one_le_iff_le_smul_top,
    Submodule.map_comp, Submodule.map_le_iff_le_comap,
    Submodule.comap_smul_top_of_surjective _ _ (Submodule.mkQ_surjective _), Submodule.ker_mkQ]

/-- {lean}`N.mapIncidenceLocus f P` vanishes precisely when {lean}`f` sends the submodule of
{lean}`N` into that of {lean}`P`. This holds over an arbitrary commutative ring. -/
@[simp]
theorem mapIncidenceLocus_eq_bot_iff (N : G(k, M; R)) (f : M →ₗ[R] M') (P : G(l, M'; R)) :
    N.mapIncidenceLocus f P = ⊥ ↔ N.toSubmodule.map f ≤ P.toSubmodule := by
  rw [eq_bot_iff, mapIncidenceLocus_le_iff_le_sup, Submodule.bot_smul, bot_sup_eq]

/-- The containment ideal is the incidence ideal along the identity. -/
@[simp]
theorem mapIncidenceLocus_id (N : G(k, M; R)) (P : G(l, M; R)) :
    N.mapIncidenceLocus LinearMap.id P = N.incidenceLocus P := by
  rw [mapIncidenceLocus_def, LinearMap.comp_id, incidenceLocus_def]

/-- An ideal contains the incidence ideal exactly when it contains every functional evaluated
on the image of a vector of {lean}`N` in the quotient by {lean}`P`. -/
theorem incidenceLocus_le_iff (N : G(k, M; R)) (P : G(l, M; R)) (J : Ideal R) :
    N.incidenceLocus P ≤ J ↔
      ∀ (φ : Module.Dual R (M ⧸ P.toSubmodule)) (x : M),
        x ∈ N.toSubmodule → φ (P.toSubmodule.mkQ x) ∈ J := by
  simpa using mapIncidenceLocus_le_iff N LinearMap.id P J

/-- The incidence ideal lies in {lean}`J` if and only if the kernels are nested after adding
$`JM` to each. -/
theorem incidenceLocus_le_iff_sup_le_sup (N : G(k, M; R)) (P : G(l, M; R)) (J : Ideal R) :
    N.incidenceLocus P ≤ J ↔ J • ⊤ ⊔ N.toSubmodule ≤ J • ⊤ ⊔ P.toSubmodule := by
  rw [← mapIncidenceLocus_id, mapIncidenceLocus_le_iff_le_sup, Submodule.map_id,
    sup_le_iff, and_iff_right le_sup_left]

/-- The incidence ideal vanishes precisely when the submodule of {lean}`N` is contained in that of
{lean}`P`. This holds over an arbitrary commutative ring. -/
@[simp]
theorem incidenceLocus_eq_bot_iff (N : G(k, M; R)) (P : G(l, M; R)) :
    N.incidenceLocus P = ⊥ ↔ N.toSubmodule ≤ P.toSubmodule := by
  rw [← mapIncidenceLocus_id, mapIncidenceLocus_eq_bot_iff, Submodule.map_id]

/-- For any nonempty list of Grassmannian points, the sum of the incidence ideals for
all pairs $`i < j` equals the sum for consecutive pairs. This includes the singleton list,
for which both sums vanish. -/
theorem iSup_incidenceLocus_eq_iSup_incidenceLocus_succ {n : ℕ} {q : Fin (n + 1) → ℕ}
    (W : ∀ i, G(q i, M; R)) :
    (⨆ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i < j), (W i).incidenceLocus (W j)) =
      ⨆ i : Fin n, (W i.castSucc).incidenceLocus (W i.succ) := by
  refine eq_of_forall_ge_iff fun J ↦ ?_
  simp only [iSup_le_iff, incidenceLocus_le_iff_sup_le_sup]
  exact Fin.liftFun_iff_succ (f := fun i ↦ J • ⊤ ⊔ (W i).toSubmodule) (· ≤ ·)

variable {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- *The incidence ideal along a linear map commutes with base change.* For {lean}`g : A →ₐ[R] B`,
the incidence ideal of the base changes of {lean}`N` and {lean}`P` along the base change of
{lean}`f` to {lean}`B` is generated by the image under {lean}`g` of that of {lean}`N` and {lean}`P`
along the base change of {lean}`f` to {lean}`A`. -/
@[simp]
theorem mapIncidenceLocus_map (g : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) (f : M →ₗ[R] M')
    (P : G(l, A ⊗[R] M'; A)) :
    (map g N).mapIncidenceLocus (f.baseChange B) (map g P) =
      Ideal.map g (N.mapIncidenceLocus (f.baseChange A) P) := by
  algebraize [g.toRingHom]
  -- `algebraize` makes `g` the structure map of `B` as an `A`-algebra
  have hg : IsScalarTower.toAlgHom R A B = g := AlgHom.ext fun _ ↦ rfl
  have hP := map_toAlgHom_toSubmodule (B := B) P
  rw [hg] at hP
  -- the quotient by the base change of `P` is the base change of the quotient by `P`
  let e : ((B ⊗[R] M') ⧸ (map g P).toSubmodule) ≃ₗ[B]
      B ⊗[A] ((A ⊗[R] M') ⧸ P.toSubmodule) :=
    (Submodule.quotEquivOfEq _ _ hP).trans
      ((baseChangeMkQ B P.toSubmodule).quotKerEquivOfSurjective
        (baseChangeMkQ_surjective P.toSubmodule))
  -- under `e`, the image of the base change of `N` is spanned by the image of that of `N`
  have himage : ((map g N).toSubmodule.map ((map g P).toSubmodule.mkQ ∘ₗ f.baseChange B)).map
      (e : _ →ₗ[B] _) = Submodule.span B (TensorProduct.mk A B _ 1 ''
        (N.toSubmodule.map (P.toSubmodule.mkQ ∘ₗ f.baseChange A) :
          Set ((A ⊗[R] M') ⧸ P.toSubmodule))) := by
    rw [map_toSubmodule_eq_span g N, Submodule.map_span, Submodule.map_span]
    simp only [Submodule.map_coe, Set.image_image]
    refine congrArg _ (Set.image_congr fun x _ ↦ ?_)
    simp [e, ← hg, ← LinearMap.rTensor_baseChange]
  rw [mapIncidenceLocus_def, ← Submodule.minorsIdeal_map_equiv e, himage,
    (TensorProduct.isBaseChange A _ B).minorsIdeal_one_span_image, mapIncidenceLocus_def, ← hg,
    ← IsScalarTower.coe_toAlgHom R A B]

/-- The incidence ideal commutes with simultaneous base change of both Grassmannian points
along an arbitrary algebra map. -/
@[simp]
theorem incidenceLocus_map (f : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A))
    (P : G(l, A ⊗[R] M; A)) :
    (map f N).incidenceLocus (map f P) = Ideal.map f (N.incidenceLocus P) := by
  simpa using mapIncidenceLocus_map f N LinearMap.id P

/-- The incidence ideal against a fixed quotient commutes with coefficient maps. -/
@[simp]
theorem incidenceLocus_baseChange_map (f : A →ₐ[R] B) (T : G(k, A ⊗[R] M; A))
    (P : G(l, M; R)) :
    (map f T).incidenceLocus (P.baseChange B) =
      Ideal.map f (T.incidenceLocus (P.baseChange A)) := by
  rw [← map_baseChange f P, incidenceLocus_map]

end Module.Grassmannian
