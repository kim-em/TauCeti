/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.Distinguished
public import TauCeti.RepresentationTheory.LSPath.Weight
import TauCeti.LinearAlgebra.RootSystem.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Central transport of Lakshmibai–Seshadri paths

Let $`\chi` be a weight killed by the simple coroots, such as a central character of a reductive
root datum. Then $`\chi` is fixed by the Weyl group, so $`w(\lambda + \chi) = w\lambda + \chi`, and
adding $`\chi` changes neither the walls through $`\lambda` nor the bonds $`b_\lambda(x, y)` of the
covers of $`W / W_\lambda` ({name}`RootPairing.wallIndices_add_of_forall_coroot'_eq_zero`,
{name}`TauCeti.reflectionBond_smul_add`). So a Lakshmibai–Seshadri path $`(\tau; a)` of shape
$`\lambda` is, with the same directions and the same breaks, a Lakshmibai–Seshadri path of shape
$`\lambda + \chi`. This is the bijection
$`\operatorname{centralTransport}(\chi) : \operatorname{LSPath}(P, b, \lambda) \simeq \operatorname{LSPath}(P, b, \lambda + \chi)`.

On the realized paths it adds the linear path $`t \mapsto t \chi`: the segment
$`(a_{j+1} - a_j) \tau_j \lambda` of duration $`a_{j+1} - a_j` becomes
$`(a_{j+1} - a_j) \tau_j (\lambda + \chi)`. Adding $`t \mapsto t \chi` is not well defined on
reparametrization classes of paths ({name}`TauCeti.PLPath.not_exists_shiftTimed_on_paths`); it is
applied here to the presentation by directions and breaks, whose velocities are the orbit weights.
For dominant $`\lambda` and a realization $`f` injective on $`W \lambda`, this presentation is
distinguished for the realized orbit ({name}`TauCeti.LSPath.isDistinguished_timed`); if moreover no
two distinct points of the realized orbit lie on a common ray, the transport is the central shift
{name}`TauCeti.PLPath.shiftDistinguished` ({forward}`TauCeti.LSPath.toPLPath_centralTransport`).

The transport moves the endpoint by $`\chi`, keeps the minimum height of every form killing $`\chi`
(in particular of the simple coroots, whose minimum heights govern the root operators), sends the
straight path of shape $`\lambda` to that of shape $`\lambda + \chi`, and on realized paths is
additive in $`\chi`, with the transport by $`-\chi` inverting the transport by $`\chi`.

## Main definitions

* {forward}`TauCeti.LSPath.centralTransport`: the bijection
  $`\operatorname{LSPath}(P, b, \lambda) \simeq \operatorname{LSPath}(P, b, \lambda + \chi)` for a
  weight $`\chi` killed by the simple coroots.

## Main results

* {forward}`TauCeti.LSPath.timed_centralTransport`: the transported presentation adds
  $`t \mapsto t \chi` to the presentation by directions and breaks.
* {forward}`TauCeti.LSPath.toPLPath_centralTransport`: *for dominant $`\lambda`, a realization $`f`
  injective on $`W \lambda`, and a realized orbit with no two distinct points on a common ray, the
  transported path is the central shift of the original path.*
* {forward}`TauCeti.LSPath.endpoint_toPLPath_centralTransport`,
  {forward}`TauCeti.LSPath.weight_centralTransport`, and
  {forward}`TauCeti.LSPath.minHeight_toPLPath_centralTransport`: the endpoint and lattice-valued
  weight move by $`\chi` and the minimum height of a form killing $`\chi` is unchanged.
* {forward}`TauCeti.LSPath.centralTransport_zero`,
  {forward}`TauCeti.LSPath.centralTransport_centralTransport`,
  {forward}`TauCeti.LSPath.centralTransport_symm_apply`, and
  {forward}`TauCeti.LSPath.centralTransport_congr`: encoding-level identity, composition, inverse,
  and shape congruence coherence laws.
* {forward}`TauCeti.LSPath.toPLPath_centralTransport_centralTransport`,
  {forward}`TauCeti.LSPath.toPLPath_centralTransport_zero` and
  {forward}`TauCeti.LSPath.toPLPath_centralTransport_neg`: on realized paths the transports compose
  additively, the transport by $`0` is the identity, and the transport by $`-\chi` inverts the
  transport by $`\chi`.

## References

* P. Littelmann, _A Littlewood–Richardson rule for symmetrizable Kac–Moody algebras_, Invent.
  Math. 116 (1994), 329--346, Section 4.
* P. Littelmann, _Paths and root operators in representation theory_, Ann. of Math. 142 (1995),
  499--525, Section 4.
-/

public section

universe u w x

namespace TauCeti

open RootPairing

variable {ι : Type u} {M : Type w} {N : Type x} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced]

namespace LSPath

/-- An LS encoding of shape $`\lambda` is one of shape $`\lambda'` when the two weights have the
same walls and the same bonds between their orbit weights: the directions and breaks are unchanged.
-/
private def transport {lam lam' : M} (hJ : P.wallIndices b lam = P.wallIndices b lam')
    (hbond : ∀ x y : P.weylGroup,
      P.reflectionBond b (x • lam') (y • lam') = P.reflectionBond b (x • lam) (y • lam))
    (π : LSPath P b lam) : LSPath P b lam' where
  length := π.length
  dir j := ⟨(π.dir j).val, hJ ▸ (π.dir j).property⟩
  time := π.time
  time_zero := π.time_zero
  time_last := π.time_last
  strictMono_time := π.strictMono_time
  dir_succ_ne j h := by
    have hval := congrArg Subtype.val h
    exact π.dir_succ_ne j (Subtype.ext hval)
  exists_isAChain j := by
    obtain ⟨C, hhead, hlast, hC⟩ := π.exists_isAChain j
    have hcov (y x : P.weylGroup)
        (h : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
        (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam') y x :=
      hJ ▸ h
    refine ⟨(C.map ⟨fun x ↦ ⟨x.val, hJ ▸ x.property⟩, fun h ↦ hcov _ _ h⟩ :
      (weylCoxeterSystem P b).MinimalCosetRepChain (P.wallIndices b lam')),
      by rw [RelSeries.head_map, hhead]; rfl, by rw [RelSeries.last_map, hlast]; rfl, ?_⟩
    rw [isAChain_iff_den_dvd_bondGcd, dvd_bondGcd_iff] at hC ⊢
    intro i
    rw [hbond]
    exact hC i

variable (χ : M) (hχ : ∀ i ∈ b.support, P.coroot' i χ = 0) {lam : M}

/-- *Central transport of Lakshmibai–Seshadri paths.* For a weight {lean}`χ` killed by the simple
coroots, a Lakshmibai–Seshadri path of shape $`\lambda` is, with the same directions and breaks, one
of shape $`\lambda + \chi`: adding {lean}`χ` changes neither the walls through $`\lambda` nor the
bonds of $`W / W_\lambda`. On the realized paths this adds the linear path $`t \mapsto t \chi` to
the presentation by directions and breaks ({forward}`TauCeti.LSPath.timed_centralTransport`). -/
noncomputable def centralTransport : LSPath P b lam ≃ LSPath P b (lam + χ) where
  toFun := transport (wallIndices_add_of_forall_coroot'_eq_zero hχ).symm
    (reflectionBond_smul_add hχ lam)
  invFun := transport (wallIndices_add_of_forall_coroot'_eq_zero hχ)
    fun x y ↦ (reflectionBond_smul_add hχ lam x y).symm
  left_inv _ := rfl
  right_inv _ := rfl

variable (π : LSPath P b lam)

@[simp]
theorem length_centralTransport : (centralTransport χ hχ π).length = π.length :=
  (rfl)

/-- The central transport keeps the directions of an LS path. -/
@[simp]
theorem dir_centralTransport (j : Fin ((centralTransport χ hχ π).length + 1)) :
    ((centralTransport χ hχ π).dir j).val = (π.dir (j.cast (by rw [length_centralTransport]))).val
        :=
  (rfl)

/-- The central transport keeps the breaks of an LS path. -/
@[simp]
theorem time_centralTransport (k : Fin ((centralTransport χ hχ π).length + 2)) :
    (centralTransport χ hχ π).time k = π.time (k.cast (by rw [length_centralTransport])) :=
  (rfl)

@[simp]
theorem duration_centralTransport (j : Fin ((centralTransport χ hχ π).length + 1)) :
    (centralTransport χ hχ π).duration j =
      π.duration (j.cast (by rw [length_centralTransport])) := by
  simp [duration_def]

@[simp]
theorem length_centralTransport_symm (π : LSPath P b (lam + χ)) :
    ((centralTransport χ hχ).symm π).length = π.length :=
  (rfl)

@[simp]
theorem dir_centralTransport_symm (π : LSPath P b (lam + χ))
    (j : Fin (((centralTransport χ hχ).symm π).length + 1)) :
    (((centralTransport χ hχ).symm π).dir j).val =
      (π.dir (j.cast (by rw [length_centralTransport_symm]))).val :=
  (rfl)

@[simp]
theorem time_centralTransport_symm (π : LSPath P b (lam + χ))
    (k : Fin (((centralTransport χ hχ).symm π).length + 2)) :
    ((centralTransport χ hχ).symm π).time k =
      π.time (k.cast (by rw [length_centralTransport_symm])) :=
  (rfl)

@[simp]
theorem duration_centralTransport_symm (π : LSPath P b (lam + χ))
    (j : Fin (((centralTransport χ hχ).symm π).length + 1)) :
    ((centralTransport χ hχ).symm π).duration j =
      π.duration (j.cast (by rw [length_centralTransport_symm])) := by
  simp [duration_def]

variable (lam) in
/-- The central transport of the straight path of shape $`\lambda` is the straight path of shape
$`\lambda + \chi`. -/
@[simp]
theorem centralTransport_straight : centralTransport χ hχ (straight lam) = straight (lam + χ) := by
  apply LSPath.ext
  · apply List.ext_get
    · simp
    · intro n h₁ h₂
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact Subtype.ext (by simp)
  · apply List.ext_get
    · simp
    · intro n h₁ h₂
      simp

/-- *Central transport by $`0` is the identity* up to {name}`add_zero` on shapes. -/
theorem centralTransport_zero (h0 : ∀ i ∈ b.support, P.coroot' i (0 : M) = 0) :
    centralTransport (0 : M) h0 π = congr (add_zero lam).symm π :=
  ext' (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- *Successive central transports compose additively* on encodings, up to {name}`add_assoc`. -/
theorem centralTransport_centralTransport {ψ : M}
    (hψ : ∀ i ∈ b.support, P.coroot' i ψ = 0) :
    centralTransport ψ hψ (centralTransport χ hχ π) =
      congr (add_assoc lam χ ψ).symm
        (centralTransport (χ + ψ) (fun i hi ↦ by rw [map_add, hχ i hi, hψ i hi, add_zero]) π) :=
  ext' (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- *The inverse of central transport by {lean}`χ` is central transport by $`-\chi`.* -/
theorem centralTransport_symm_apply (π : LSPath P b (lam + χ)) :
    (centralTransport χ hχ).symm π =
      congr (add_neg_cancel_right lam χ)
        (centralTransport (-χ) (fun i hi ↦ by rw [map_neg, hχ i hi, neg_zero]) π) :=
  ext' (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp]
theorem centralTransport_congr {lam' : M} (h : lam = lam') :
    centralTransport χ hχ (congr h π) =
      congr (congrArg (· + χ) h) (centralTransport χ hχ π) := by subst h; simp

section Realization

section PartialOrder

variable (𝕜 : Type*) {V : Type*} [Field 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] (f : M →+ V)

omit [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- *The central transport adds $`t \mapsto t \chi` to the presentation by directions and breaks*:
the segment $`(a_{j+1} - a_j) \tau_j \lambda` becomes
$`(a_{j+1} - a_j) \tau_j (\lambda + \chi) = (a_{j+1} - a_j) (\tau_j \lambda + \chi)`.
-/
@[simp]
theorem timed_centralTransport :
    (centralTransport χ hχ π).timed 𝕜 f = PLPath.shiftTimed (f χ) (π.timed 𝕜 f) := by
  rw [timed_def, timed_def, PLPath.shiftTimed_def, List.map_ofFn,
    List.ofFn_congr (congrArg (· + 1) (length_centralTransport χ hχ π))]
  congr 1
  funext j
  simp [smul_eq_self_of_forall_coroot'_eq_zero b hχ, smul_add]

/-- The realized path of the central transport is presented by adding $`t \mapsto t \chi` to the
presentation by directions and breaks. -/
theorem toPLPath_centralTransport_eq_ofSegments :
    (centralTransport χ hχ π).toPLPath 𝕜 f =
      PLPath.ofSegments 𝕜 ((PLPath.shiftTimed (f χ) (π.timed 𝕜 f)).map Prod.snd) := by
  rw [toPLPath_def, timed_centralTransport]

/-- The central transport moves the endpoint of an LS path by {lean}`χ`. -/
@[simp]
theorem endpoint_toPLPath_centralTransport :
    ((centralTransport χ hχ π).toPLPath 𝕜 f).endpoint = (π.toPLPath 𝕜 f).endpoint + f χ := by
  rw [toPLPath_centralTransport_eq_ofSegments, PLPath.endpoint_ofSegments_shiftTimed,
    duration_timed, one_smul, toPLPath_def]

/-- *Central transports compose additively* on realized paths: transporting by {lean}`χ` and then by
{lean}`ψ` gives the same path as transporting by $`\chi + \psi`. -/
@[simp]
theorem toPLPath_centralTransport_centralTransport {ψ : M}
    (hψ : ∀ i ∈ b.support, P.coroot' i ψ = 0) :
    (centralTransport ψ hψ (centralTransport χ hχ π)).toPLPath 𝕜 f =
      (centralTransport (χ + ψ) (fun i hi ↦ by rw [map_add, hχ i hi, hψ i hi, add_zero]) π).toPLPath
        𝕜 f := by
  simpa only [toPLPath_congr] using
    congrArg (fun ρ ↦ ρ.toPLPath 𝕜 f) (centralTransport_centralTransport χ hχ π hψ)

/-- The central transport by $`0` does not change the realized path. -/
@[simp]
theorem toPLPath_centralTransport_zero :
    (centralTransport (0 : M) (fun _ _ ↦ map_zero _) π).toPLPath 𝕜 f = π.toPLPath 𝕜 f := by
  simpa only [toPLPath_congr] using
    congrArg (fun ρ ↦ ρ.toPLPath 𝕜 f) (centralTransport_zero π (fun _ _ ↦ map_zero _))

/-- *The inverse of a central transport.* On realized paths, the inverse of the central
transport by {lean}`χ` is the central transport by $`-\chi`. -/
theorem toPLPath_centralTransport_neg (π : LSPath P b (lam + χ)) :
    (centralTransport (-χ) (fun i hi ↦ by rw [map_neg, hχ i hi, neg_zero]) π).toPLPath 𝕜 f =
      ((centralTransport χ hχ).symm π).toPLPath 𝕜 f := by
  simpa only [toPLPath_congr] using
    congrArg (fun ρ ↦ ρ.toPLPath 𝕜 f) (centralTransport_symm_apply χ hχ π).symm

end PartialOrder

section LinearOrder

variable (𝕜 : Type*) {V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] (f : M →+ V)

/-- A linear form killing {lean}`χ` has the same minimum height on an LS path and on its central
transport. This applies to the simple coroots, whose minimum heights govern the root operators. -/
@[simp]
theorem minHeight_toPLPath_centralTransport {g : Module.Dual 𝕜 V} (hg : g (f χ) = 0) :
    ((centralTransport χ hχ π).toPLPath 𝕜 f).minHeight g = (π.toPLPath 𝕜 f).minHeight g := by
  rw [toPLPath_centralTransport_eq_ofSegments, PLPath.minHeight_ofSegments_shiftTimed hg,
    toPLPath_def]

/-- *The central transport is the central shift of the realized path.* For dominant $`\lambda`, a
realization {lean}`f` injective on $`W \lambda` and a realized orbit with no two distinct points on
a common ray, the path of the central transport of {lean}`π` is obtained from the path of {lean}`π`
by adding $`t \mapsto t \chi` to its distinguished presentation for the realized orbit $`W \lambda`.
-/
theorem toPLPath_centralTransport (hlam : lam ∈ dominantChamber P b)
    (hf : Set.InjOn f (Set.range fun w : P.weylGroup ↦ w • lam))
    (hS : (Set.range fun w : P.weylGroup ↦ f (w • lam)).Pairwise fun u v ↦ ¬ SameRay 𝕜 u v) :
    (centralTransport χ hχ π).toPLPath 𝕜 f =
      PLPath.shiftDistinguished (Set.range fun w : P.weylGroup ↦ f (w • lam)) (f χ)
        (π.toPLPath 𝕜 f) := by
  have := P.flip_isReduced
  rw [toPLPath_centralTransport_eq_ofSegments, toPLPath_def,
    PLPath.shiftDistinguished_ofSegments (π.isDistinguished_timed 𝕜 f hlam hf) hS]

end LinearOrder

end Realization

open scoped TensorProduct in
/-- The central transport moves the canonical rational endpoint of an LS path by {lean}`χ`. -/
theorem endpoint_toRatPLPath_centralTransport :
    (centralTransport χ hχ π).toRatPLPath.endpoint =
      π.toRatPLPath.endpoint + TensorProduct.mk ℤ ℚ M 1 χ := by
  rw [toRatPLPath_def, toRatPLPath_def, endpoint_toPLPath_centralTransport,
    LinearMap.toAddMonoidHom_coe]

/-- Central transport shifts the lattice-valued weight of an LS path by {lean}`χ`. -/
@[simp]
theorem weight_centralTransport :
    (centralTransport χ hχ π).weight = π.weight + χ := by
  refine (centralTransport χ hχ π).weight_eq_iff_endpoint_toRatPLPath.mpr ?_
  rw [endpoint_toRatPLPath_centralTransport, π.endpoint_toRatPLPath, map_add]

end LSPath

end TauCeti
