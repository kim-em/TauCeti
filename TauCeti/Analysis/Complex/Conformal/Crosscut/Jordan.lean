/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Crosscut.Path
public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.Topology.JordanCurve.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# The coincident-end case of an image crosscut

A genuine circular crosscut of a disc is carried by a conformal map to a simple open arc in the
image domain. When its image has finite length,
{name}`TauCeti.exists_path_range_eq_closure_image_ball_inter_sphere_of_injOn` packages the closure
of that arc as the range of a path. The path's interior is injective, its interior values lie in the
image domain, and its two endpoints lie on the image boundary, so the only repetition it may have is
a common value of those endpoints.

This file settles that exceptional case. If the closed image crosscut meets the boundary of the
image domain in a subsingleton, both path endpoints must be that same boundary point. The path is
therefore closed, and {name}`TauCeti.isJordanCurve_range_of_eq_or_eq_endpoints` identifies its range
— the closure of the image crosscut — as a Jordan curve.

The subsingleton hypothesis is deliberately literal. The endpoint theorem in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.BoundaryEnds` shows that the boundary
intersection is a pair {forward_lean}`({u, v} : Set ℂ)`, but does not prove the two points distinct;
asserting distinctness here would require a planar separation argument. Instead this theorem gives
the exact conclusion in the coincident-end branch, with no weakened or surrogate separation claim.
The complementary branch, in which the boundary intersection is _not_ a subsingleton and the closed
image crosscut is an arc, is {module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Arc`.

The two branches serve the Jordan-domain case of Carathéodory's boundary correspondence. There the
length–area estimate produces arbitrarily short image crosscuts, and the path theorem above supplies
their simple parametrisations. To bound the whole boundary of the image piece such a crosscut cuts
off, one uses the Jordan curve produced here when the ends coincide, and joins the crosscut to one
of the two boundary arcs between its ends when they are distinct.

## Main result

* {forward}`TauCeti.isJordanCurve_closure_image_ball_inter_sphere_of_subsingleton` — if a
  finite-length image crosscut has at most one boundary end, its closure is a Jordan curve.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2–2.3.
* P. L. Duren, _Univalent Functions_, Ch. 3.
-/

public section

namespace TauCeti

open Complex Metric Set

variable {f : ℂ → ℂ} {c ζ : ℂ} {r ρ : ℝ}

/-- *A finite-length image crosscut with a single boundary end closes to a Jordan curve.* Let
{lean}`f` be holomorphic and injective on {lean}`ball c r`, and let {lean}`ball c r ∩ sphere ζ ρ` be
a genuine circular crosscut whose image has finite length. If the intersection

{lean}`frontier (f '' ball c r) ∩ closure (f '' (ball c r ∩ sphere ζ ρ))`

is a subsingleton, then the closure of the image crosscut is a Jordan curve.

The hypothesis says only that the two endpoint limits supplied by the finite-length theorem agree.
It makes no assertion about the rest of the image boundary or about which planar region the closed
curve encloses. -/
theorem isJordanCurve_closure_image_ball_inter_sphere_of_subsingleton
    (hζ : dist ζ c = r) (hρ : 0 < ρ) (hρr : ρ < 2 * r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hfin : circleImageLength f (ball c r) ζ ρ ≠ ⊤)
    (hends : (frontier (f '' ball c r) ∩
      closure (f '' (ball c r ∩ sphere ζ ρ))).Subsingleton) :
    IsJordanCurve (closure (f '' (ball c r ∩ sphere ζ ρ))) := by
  obtain ⟨u, v, γ, hγrange, -, -, hu, hv, hγsimple, -⟩ :=
    exists_path_range_eq_closure_image_ball_inter_sphere_of_injOn hζ hρ hρr hf hinj hfin
  have hu' : u ∈ frontier (f '' ball c r) ∩
      closure (f '' (ball c r ∩ sphere ζ ρ)) := by
    refine ⟨hu, ?_⟩
    rw [← hγrange]
    exact ⟨0, γ.source⟩
  have hv' : v ∈ frontier (f '' ball c r) ∩
      closure (f '' (ball c r ∩ sphere ζ ρ)) := by
    refine ⟨hv, ?_⟩
    rw [← hγrange]
    exact ⟨1, γ.target⟩
  have huv : u = v := hends hu' hv'
  subst v
  rw [← hγrange]
  exact isJordanCurve_range_of_eq_or_eq_endpoints γ hγsimple

end TauCeti
