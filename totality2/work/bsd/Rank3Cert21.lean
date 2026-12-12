/-
  bsd/Rank3Cert21.lean — T39 cycle 718 (goal G431): rank ≥ 3 for two congruent curves n ∈ 64001–66000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert21
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (65310, (true, 82810, 1, 14651000), (true, 78750, 1, 12348000), (true, 69360, 1, 6150600)),
   (65535, (false, 735, 1, 1776600), (true, 66049, 1, 2113568), (true, 418335, 1, 267233400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert21

#print axioms Rank3Cert21.on_curve
#print axioms Rank3Cert21.indep
#print axioms Rank3Cert21.count
