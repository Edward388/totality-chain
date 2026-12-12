/-
  hodge/FamInst127.lean — T41 (goal G865e): F′_127 is indecomposable. The data of the rank certificate
  hodge/FamCert127 (columns C = 125 units mod 1778, the first 125 elements xs of F′_127 and the last ℓ = 1765) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec127   a list S over F′_127 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_127 is ∅ or F′_127. Lean 4 core.
-/
import hodge.FamCert127
import hodge.FamBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst127
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 29, 43, 57, 71, 85, 99, 113, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449, 463, 477, 491, 505, 519, 533, 547, 561, 575, 589, 603, 617, 631, 645, 659, 673, 687, 701, 715, 729, 743, 757, 771, 785, 799, 813, 827, 841, 855, 869, 883, 897, 911, 925, 939, 953, 967, 981, 995, 1009, 1023, 1037, 1051, 1065, 1079, 1093, 1107, 1121, 1135, 1149, 1163, 1177, 1191, 1205, 1219, 1233, 1247, 1261, 1275, 1289, 1303, 1317, 1331, 1345, 1359, 1373, 1387, 1401, 1415, 1429, 1443, 1457, 1471, 1485, 1499, 1513, 1527, 1541, 1555, 1569, 1583, 1597, 1611, 1625, 1639, 1653, 1667, 1681, 1695, 1709, 1723, 1737, 1751]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97, 99, 101, 103, 107, 109, 111, 113, 115, 117, 121, 123, 125, 129, 131, 135, 137, 139, 141, 143, 145, 149, 151, 153, 155, 157, 159, 163, 165, 167, 169, 171, 173, 177, 179, 181, 183, 185, 187, 191, 193, 195, 197, 199, 201, 205, 207, 209, 211, 213, 215, 219, 221, 223, 225, 227, 229, 233, 235, 237, 239, 241, 243, 247, 249, 251, 253, 255, 257, 261, 263, 265, 267, 269, 271, 275, 277, 279, 281, 283, 285, 289, 291, 293]

theorem hA_def : FamCert127.A = C.map (fun t => rowA 1778 t xs) := rfl
theorem hcl_def : FamCert127.cl = C.map (fun t => 2 * (((t * 1765) % 1778 : Nat) : Int) - ((1778 : Nat) : Int)) := rfl
theorem hW_def : FamCert127.W = smul (-43695760204506482216150656097585456725303823520) (ones 125) := rfl
theorem len_xs : xs.length = 125 := rfl

def rowChk : Bool := C.all (fun t => xs.all (fun y =>
  decide (dot (rowA 1778 t xs) (ev xs y) = 2 * (((t * y) % 1778 : Nat) : Int) - ((1778 : Nat) : Int))))
def lastChk : Bool := C.all (fun t => decide (dot (rowA 1778 t xs) (ev xs 1765) = 0))
def neChk : Bool := xs.all (fun y => !(Nat.beq 1765 y))

theorem rowChk_ok : rowChk = true := rfl
theorem lastChk_ok : lastChk = true := rfl
theorem neChk_ok : neChk = true := rfl

theorem all_mem {α : Type} (P : α → Bool) : ∀ (l : List α) (x : α), l.all P = true → x ∈ l → P x = true
  | [], _, _, h => nomatch h
  | y :: l, x, h, hx => by
    have h1 : P y = true := MailletBridge.and_true_left h
    have h2 : l.all P = true := MailletBridge.and_true_right h
    cases hx with
    | head => exact h1
    | tail _ hx' => exact all_mem P l x h2 hx'

theorem ne_of_beq_false {a b : Nat} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  intro e
  rw [e, beq_refl] at h
  exact nomatch h

/-- **F′_127 is indecomposable**: a list over F′_127 balanced at every t ∈ C has equal counts. -/
theorem indec127 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 1765)
    (hbal : ∀ t, t ∈ C → tsum 1778 t S + tsum 1778 t S = S.length * 1778) :
    gv xs S = smul (cnt 1765 S : Int) (ones 125) := by
  have hA : allLen xs.length (C.map (fun t => rowA 1778 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert127.allLen_A
  have hc : lcs xs.length FamCert127.B (C.map (fun t => rowA 1778 t xs)) = sid 43695760204506482216150656097585456725303823520 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert127.cert
  have hW : mv FamCert127.B (C.map (fun t => 2 * (((t * 1765) % 1778 : Nat) : Int) - ((1778 : Nat) : Int)))
      = smul (-43695760204506482216150656097585456725303823520) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert127.w_eq, hW_def]
  have hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs →
      dot (rowA 1778 t xs) (ev xs y) = 2 * (((t * y) % 1778 : Nat) : Int) - ((1778 : Nat) : Int) := fun t ht y hy =>
    decide_eq (all_mem _ xs y (all_mem _ C t rowChk_ok ht) hy)
  have hl : ∀ t, t ∈ C → dot (rowA 1778 t xs) (ev xs 1765) = 0 := fun t ht =>
    decide_eq (all_mem _ C t lastChk_ok ht)
  have hne : ∀ y, y ∈ xs → 1765 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 1778 1765 xs C 43695760204506482216150656097585456725303823520 (fun h => nomatch h) FamCert127.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst127

#print axioms FamInst127.hA_def
#print axioms FamInst127.hcl_def
#print axioms FamInst127.hW_def
#print axioms FamInst127.len_xs
#print axioms FamInst127.rowChk_ok
#print axioms FamInst127.lastChk_ok
#print axioms FamInst127.neChk_ok
#print axioms FamInst127.all_mem
#print axioms FamInst127.ne_of_beq_false
#print axioms FamInst127.indec127
