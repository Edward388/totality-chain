/-
  hodge/FamInst29.lean — T41 (goal G865e): F′_29 is indecomposable. The data of the rank certificate
  hodge/FamCert29 (columns C = 27 units mod 406, the first 27 elements xs of F′_29 and the last ℓ = 393) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec29   a list S over F′_29 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_29 is ∅ or F′_29. Lean 4 core.
-/
import hodge.FamCert29
import hodge.FamBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst29
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 43, 57, 71, 85, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 65]

theorem hA_def : FamCert29.A = C.map (fun t => rowA 406 t xs) := rfl
theorem hcl_def : FamCert29.cl = C.map (fun t => 2 * (((t * 393) % 406 : Nat) : Int) - ((406 : Nat) : Int)) := rfl
theorem hW_def : FamCert29.W = smul (-37352) (ones 27) := rfl
theorem len_xs : xs.length = 27 := rfl

def rowChk : Bool := C.all (fun t => xs.all (fun y =>
  decide (dot (rowA 406 t xs) (ev xs y) = 2 * (((t * y) % 406 : Nat) : Int) - ((406 : Nat) : Int))))
def lastChk : Bool := C.all (fun t => decide (dot (rowA 406 t xs) (ev xs 393) = 0))
def neChk : Bool := xs.all (fun y => !(Nat.beq 393 y))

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

/-- **F′_29 is indecomposable**: a list over F′_29 balanced at every t ∈ C has equal counts. -/
theorem indec29 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 393)
    (hbal : ∀ t, t ∈ C → tsum 406 t S + tsum 406 t S = S.length * 406) :
    gv xs S = smul (cnt 393 S : Int) (ones 27) := by
  have hA : allLen xs.length (C.map (fun t => rowA 406 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert29.allLen_A
  have hc : lcs xs.length FamCert29.B (C.map (fun t => rowA 406 t xs)) = sid 37352 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert29.cert
  have hW : mv FamCert29.B (C.map (fun t => 2 * (((t * 393) % 406 : Nat) : Int) - ((406 : Nat) : Int)))
      = smul (-37352) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert29.w_eq, hW_def]
  have hrow : ∀ t, t ∈ C → ∀ y, y ∈ xs →
      dot (rowA 406 t xs) (ev xs y) = 2 * (((t * y) % 406 : Nat) : Int) - ((406 : Nat) : Int) := fun t ht y hy =>
    decide_eq (all_mem _ xs y (all_mem _ C t rowChk_ok ht) hy)
  have hl : ∀ t, t ∈ C → dot (rowA 406 t xs) (ev xs 393) = 0 := fun t ht =>
    decide_eq (all_mem _ C t lastChk_ok ht)
  have hne : ∀ y, y ∈ xs → 393 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 406 393 xs C 37352 (fun h => nomatch h) FamCert29.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst29

#print axioms FamInst29.hA_def
#print axioms FamInst29.hcl_def
#print axioms FamInst29.hW_def
#print axioms FamInst29.len_xs
#print axioms FamInst29.rowChk_ok
#print axioms FamInst29.lastChk_ok
#print axioms FamInst29.neChk_ok
#print axioms FamInst29.all_mem
#print axioms FamInst29.ne_of_beq_false
#print axioms FamInst29.indec29
