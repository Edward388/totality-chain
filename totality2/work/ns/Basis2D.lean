/-
  ns/Basis2D.lean — T37 goal G795cnB2-c5 (two-dimensional runs exist, the basis): the existence argument of
  ns/GridStepEIn.cn_step_in is generic in the basis E. For two-dimensional runs take two fields per half-mode h of
  the plane, along the integer vector k-perp = (-h_2, h_1, 0) (perpendicular to h), with coefficient 1 and i at h
  and the conjugate at -h (ns/HalfE.wv). This file gives the divergence, reality and support hypotheses of
  cn_step_in for this basis, as ns/HalfE does for the three-dimensional half-box basis.
    spK, dot_sp                   k-perp as an integer vector, h . k-perp = 0
    bE2, bE2_div, bE2_conj, bE2_off
    hdiv_bE2, hR_bE2, hs_bE2      the hypotheses hdiv, hR, hs of cn_step_in
  Lean 4 core plus ns/HalfE. Proofs by hand.
-/
import ns.HalfE

namespace Basis2D
open LibRat LibRing LibInt GalerkinQ DualSum CrossBasis HalfE

/-- k-perp = (-h_2, h_1, 0) as an integer vector. -/
def spK (h : K3) : K3 := (-h.2.1, h.1, 0)

/-- **h . k-perp = 0.** -/
theorem dot_sp (h : K3) : dot3 h (spK h) = 0 := by
  show h.1 * (-h.2.1) + h.2.1 * h.1 + h.2.2 * 0 = 0
  lib_int

/-- Two fields per half-mode of the plane: k-perp with coefficient 1 and i. -/
def bE2 : List K3 → Nat → K3 → V
  | [], _ => fun _ => vz
  | h :: _, 0 => wv h (spK h) c1
  | h :: _, 1 => wv h (spK h) ci
  | _ :: t, n + 2 => bE2 t n

/-- The number of basis fields. -/
def nb2 : List K3 → Nat
  | [] => 0
  | _ :: t => 2 + nb2 t

theorem bE2_div : ∀ (H : List K3) (i : Nat) (k : K3), kdot k (bE2 H i k) = cz
  | [], _, k => kdot_vz k
  | h :: _, 0, k => div_wv h (spK h) c1 k (dot_sp h)
  | h :: _, 1, k => div_wv h (spK h) ci k (dot_sp h)
  | _ :: t, n + 2, k => bE2_div t n k

theorem bE2_conj : ∀ (H : List K3), (∀ h, h ∈ H → h = kneg h → False) →
    ∀ (i : Nat) (k : K3), vconj (bE2 H i k) = bE2 H i (kneg k)
  | [], _, _, _ => vconj_vz
  | h :: _, hH, 0, k => conj_wv h (spK h) c1 k (hH h (List.Mem.head _))
  | h :: _, hH, 1, k => conj_wv h (spK h) ci k (hH h (List.Mem.head _))
  | _ :: t, hH, n + 2, k => bE2_conj t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k

theorem bE2_off (R : Nat) : ∀ (H : List K3), (∀ h, h ∈ H → inBox R h = true) →
    ∀ (i : Nat) (k : K3), inBox R k = false → bE2 H i k = vz
  | [], _, _, _, _ => rfl
  | h :: _, hH, 0, k, hk => off_wv R h (spK h) c1 k (hH h (List.Mem.head _)) hk
  | h :: _, hH, 1, k, hk => off_wv R h (spK h) ci k (hH h (List.Mem.head _)) hk
  | _ :: t, hH, n + 2, k, hk => bE2_off R t (fun h' hm => hH h' (List.Mem.tail _ hm)) n k hk

/-- **hdiv of cn_step for the basis bE2 H.** -/
theorem hdiv_bE2 (H : List K3) (n : Nat) : ∀ c k, kdot k (sfield (bE2 H) c n k) = cz :=
  fun c k => SfieldLin.sfield_div (bE2 H) c n (fun i k' _ => bE2_div H i k') k

/-- **hR of cn_step for the basis bE2 H** (no mode of H is its own negative). -/
theorem hR_bE2 (H : List K3) (hH : ∀ h, h ∈ H → h = kneg h → False) (n : Nat) :
    ∀ c k, vconj (sfield (bE2 H) c n k) = sfield (bE2 H) c n (kneg k) :=
  fun c k => SfieldLin.sfield_conj (bE2 H) c n (fun i k' _ => bE2_conj H hH i k') k

/-- **hs of cn_step for the basis bE2 H** (H inside the box). -/
theorem hs_bE2 (R : Nat) (H : List K3) (hH : ∀ h, h ∈ H → inBox R h = true) (n : Nat) :
    ∀ c k, inBox R k = false → sfield (bE2 H) c n k = vz :=
  fun c k hk => sfield_off (bE2 H) c k n (fun i _ => bE2_off R H hH i k hk)

end Basis2D

#print axioms Basis2D.dot_sp
#print axioms Basis2D.bE2_div
#print axioms Basis2D.bE2_conj
#print axioms Basis2D.bE2_off
#print axioms Basis2D.hdiv_bE2
#print axioms Basis2D.hR_bE2
#print axioms Basis2D.hs_bE2
