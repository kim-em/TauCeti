/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Seamed.TorusClass
public import TauCeti.Topology.MappingTorus.Isotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Torus classes of loops of seamed paths along an ambient isotopy

Let $`\Phi` be an ambient isotopy of $`F` and $`\varphi, \psi : F \simeq_{t} F` with
$`\psi = \Phi_1 \circ \varphi`. Transport along the isotopy,
$`\gamma \mapsto (t \mapsto \Phi_t(\gamma(t)))`, identifies the $`\varphi`-seamed paths with the
$`\psi`-seamed paths ({name}`TauCeti.SeamedPath.isotopyHomeomorph`), and
$`[x, t] \mapsto [\Phi_t x, t]` identifies the mapping tori $`Y_{\varphi}` and $`Y_{\psi}`
({name}`TauCeti.MappingTorus.isotopyHomeomorph`). The section of a transported seamed path is the
image of the section of the path ({name}`TauCeti.SeamedPath.sectionLoop_isotopyHomeomorph`), so a
transported loop of seamed paths sweeps out the image of the torus swept out by the loop. Its torus
class is therefore the image of the torus class of the loop under
$`Y_{\varphi} \simeq_{t} Y_{\psi}`, with no sign
({forward}`TauCeti.SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph`), an instance of the
transport of torus classes along any map of seamed paths compatible with the sections
({name}`TauCeti.SeamedPath.torusClassHom_ofMul_map_of_sectionLoop`).

This is the law by which the periods of the Floer theory of $`\psi` are read from those of
$`\varphi` when $`\psi` is a Hamiltonian deformation of $`\varphi`. It differs from reversal of
seamed paths, which reverses the orientation of the swept torus
({name}`TauCeti.SeamedPath.torusClassHom_symm_ofMul_map_symmHomeomorph`).

## Main results

* {forward}`TauCeti.SeamedPath.torusClassHom_ofMul_map_isotopyHomeomorph`: the torus class of a loop
  of seamed paths transported along an isotopy is the image of its torus class under
  $`Y_{\varphi} \simeq_{t} Y_{\psi}`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TauCeti.SeamedPath

variable {F : Type} [TopologicalSpace F] (Φ : AmbientIsotopy F) {φ ψ : F ≃ₜ F}

/-- *The torus class of a loop of seamed paths transported along an isotopy.* For an ambient isotopy
{lean}`Φ` with $`\Phi_1 \circ \varphi = \psi`, the torus class of the transport
$`s \mapsto (t \mapsto \Phi_t(\gamma_s(t)))` of a loop $`s \mapsto \gamma_s` of {lean}`φ`-seamed
paths at {lean}`γ` is the image of the torus class of the loop under
$`Y_{\varphi} \simeq_{t} Y_{\psi}`, $`[x, t] \mapsto [\Phi_t x, t]`
({name}`TauCeti.MappingTorus.isotopyHomeomorph`). -/
theorem torusClassHom_ofMul_map_isotopyHomeomorph (h : ∀ x, Φ.final (φ x) = ψ x)
    (γ : SeamedPath φ) (a : Additive (HomotopyGroup (Fin 1) (SeamedPath φ) γ)) :
    torusClassHom ψ (isotopyHomeomorph Φ h γ) (Additive.ofMul (HomotopyGroup.map
        (isotopyHomeomorph Φ h).toContinuousMap rfl a.toMul)) =
      ContinuousMap.singularHomologyMap ℤ 2 (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap
        (torusClassHom φ γ a) :=
  torusClassHom_ofMul_map_of_sectionLoop φ (isotopyHomeomorph Φ h).toContinuousMap
    (MappingTorus.isotopyHomeomorph Φ h).toContinuousMap (sectionLoop_isotopyHomeomorph Φ h) γ a

end TauCeti.SeamedPath
