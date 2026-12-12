/-
  hodge/FamInst71.lean — T41 (goal G865e): F′_71 is indecomposable. The data of the rank certificate
  hodge/FamCert71 (columns C = 69 units mod 994, the first 69 elements xs of F′_71 and the last ℓ = 981) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec71   a list S over F′_71 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_71 is ∅ or F′_71. Lean 4 core.
-/
import hodge.FamCert71
import hodge.FamBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst71
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 29, 43, 57, 85, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449, 463, 477, 491, 505, 519, 533, 547, 561, 575, 589, 603, 617, 631, 645, 659, 673, 687, 701, 715, 729, 743, 757, 771, 785, 799, 813, 827, 841, 855, 869, 883, 897, 911, 925, 939, 953, 967]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97, 99, 101, 103, 107, 109, 111, 113, 115, 117, 121, 123, 125, 127, 129, 131, 135, 137, 139, 141, 143, 145, 149, 151, 153, 155, 157, 159, 163]

theorem hA_def : FamCert71.A = C.map (fun t => rowA 994 t xs) := rfl
theorem hcl_def : FamCert71.cl = C.map (fun t => 2 * (((t * 981) % 994 : Nat) : Int) - ((994 : Nat) : Int)) := rfl
theorem hW_def : FamCert71.W = smul (-94888030305892122656) (ones 69) := rfl
theorem len_xs : xs.length = 69 := rfl

def rowChk : Bool := C.all (fun t => xs.all (fun y =>
  decide (dot (rowA 994 t xs) (ev xs y) = 2 * (((t * y) % 994 : Nat) : Int) - ((994 : Nat) : Int))))
def lastChk : Bool := C.all (fun t => decide (dot (rowA 994 t xs) (ev xs 981) = 0))
def neChk : Bool := xs.all (fun y => !(Nat.beq 981 y))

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

/-- **F′_71 is indecomposable**: a list over F′_71 balanced at every t ∈ C has equal counts. -/
theorem indec71 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 981)
    (hbal : ∀ t, t ∈ C → tsum 994 t S + tsum 994 t S = S.length * 994) :
    gv xs S = smul (cnt 981 S : Int) (ones 69) := by
  have hA : allLen xs.length (C.map (fun t => rowA 994 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert71.allLen_A
  have hc : lcs xs.length FamCert71.B (C.map (fun t => rowA 994 t xs)) = sid 94888030305892122656 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert71.cert
  have hW : mv FamCert71.B (C.map (fun t => 2 * (((t * 981) % 994 : Nat) : Int) - ((994 : Nat) : Int)))
      = smul (-94888030305892122656) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert71.w_eq, hW_def]
  have hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs →
      dot (rowA 994 t xs) (ev xs y) = 2 * (((t * y) % 994 : Nat) : Int) - ((994 : Nat) : Int) := fun t ht y hy =>
    decide_eq (all_mem _ xs y (all_mem _ C t rowChk_ok ht) hy)
  have hl : ∀ t, t ∈ C → dot (rowA 994 t xs) (ev xs 981) = 0 := fun t ht =>
    decide_eq (all_mem _ C t lastChk_ok ht)
  have hne : ∀ y, y ∈ xs → 981 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 994 981 xs C 94888030305892122656 (fun h => nomatch h) FamCert71.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst71

#print axioms FamInst71.hA_def
#print axioms FamInst71.hcl_def
#print axioms FamInst71.hW_def
#print axioms FamInst71.len_xs
#print axioms FamInst71.rowChk_ok
#print axioms FamInst71.lastChk_ok
#print axioms FamInst71.neChk_ok
#print axioms FamInst71.all_mem
#print axioms FamInst71.ne_of_beq_false
#print axioms FamInst71.indec71
