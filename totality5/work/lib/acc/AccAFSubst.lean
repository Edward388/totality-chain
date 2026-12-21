/-
  lib/acc/AccAFSubst.lean — T46 shared library, P vs NP cell 4 (A3-EW), window 5 request (REQUESTS 2026-12-19 19:51
  (1)): substitution of formulas for the variables of an AF formula (window 5 form, found/Pnp815). Replacing every
  var i by σ i evaluates as the original formula at the values of σ, and the gate count grows by at most
  (number of leaves)·B when every σ i has at most B gates. This is how a distinguisher D given as an AF formula is
  turned into the reconstruction circuit for f in the Nisan–Wigderson argument.
    subA/subL, lvA/lvL            substitution, number of leaves
    ev_sub, all_sub, any_sub, cnt_sub   evA x (subA σ f) = evA (fun i => evA x (σ i)) f   (mutual)
    sz_sub, szL_sub               szA (subA σ f) ≤ szA f + lvA f · B   (mutual)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWGen

namespace LibAccAFSubst
open Found.Pnp815

mutual
def subA (σ : Nat → AF) : AF → AF
  | .var i => σ i
  | .neg f => .neg (subA σ f)
  | .andG l => .andG (subL σ l)
  | .orG l => .orG (subL σ l)
  | .modG m l => .modG m (subL σ l)
def subL (σ : Nat → AF) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (subA σ f) (subL σ l)
end

mutual
def lvA : AF → Nat
  | .var _ => 1
  | .neg f => lvA f
  | .andG l => lvL l
  | .orG l => lvL l
  | .modG _ l => lvL l
def lvL : AFL → Nat
  | .nil => 0
  | .cons f l => lvA f + lvL l
end

mutual
theorem ev_sub (x : Nat → Bool) (σ : Nat → AF) : ∀ f : AF, evA x (subA σ f) = evA (fun i => evA x (σ i)) f
  | .var _ => rfl
  | .neg f => by
    show (!evA x (subA σ f)) = !evA (fun i => evA x (σ i)) f
    rw [ev_sub x σ f]
  | .andG l => all_sub x σ l
  | .orG l => any_sub x σ l
  | .modG m l => by
    show (match cntM x m (subL σ l) with | 0 => false | _ + 1 => true) =
      (match cntM (fun i => evA x (σ i)) m l with | 0 => false | _ + 1 => true)
    rw [cnt_sub x σ m l]
theorem all_sub (x : Nat → Bool) (σ : Nat → AF) : ∀ l : AFL, allA x (subL σ l) = allA (fun i => evA x (σ i)) l
  | .nil => rfl
  | .cons f l => by
    show (evA x (subA σ f) && allA x (subL σ l)) = (evA (fun i => evA x (σ i)) f && allA (fun i => evA x (σ i)) l)
    rw [ev_sub x σ f, all_sub x σ l]
theorem any_sub (x : Nat → Bool) (σ : Nat → AF) : ∀ l : AFL, anyA x (subL σ l) = anyA (fun i => evA x (σ i)) l
  | .nil => rfl
  | .cons f l => by
    show (evA x (subA σ f) || anyA x (subL σ l)) = (evA (fun i => evA x (σ i)) f || anyA (fun i => evA x (σ i)) l)
    rw [ev_sub x σ f, any_sub x σ l]
theorem cnt_sub (x : Nat → Bool) (σ : Nat → AF) (m : Nat) :
    ∀ l : AFL, cntM x m (subL σ l) = cntM (fun i => evA x (σ i)) m l
  | .nil => rfl
  | .cons f l => by
    show (match evA x (subA σ f) with
      | true => wrapM m (cntM x m (subL σ l) + 1)
      | false => cntM x m (subL σ l)) =
      (match evA (fun i => evA x (σ i)) f with
      | true => wrapM m (cntM (fun i => evA x (σ i)) m l + 1)
      | false => cntM (fun i => evA x (σ i)) m l)
    rw [ev_sub x σ f, cnt_sub x σ m l]
end

theorem add_mul' (a b B : Nat) : (a + b) * B = a * B + b * B := by lib_nat

mutual
theorem sz_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, szA (σ i) ≤ B) : ∀ f : AF, szA (subA σ f) ≤ szA f + lvA f * B
  | .var i => by
    show szA (σ i) ≤ 0 + 1 * B
    rw [Nat.zero_add, Nat.one_mul]; exact hB i
  | .neg f => by
    show szA (subA σ f) + 1 ≤ szA f + 1 + lvA f * B
    rw [Nat.add_right_comm]; exact Nat.add_le_add_right (sz_sub σ B hB f) 1
  | .andG l => by
    show szL (subL σ l) + 1 ≤ szL l + 1 + lvL l * B
    rw [Nat.add_right_comm]; exact Nat.add_le_add_right (szL_sub σ B hB l) 1
  | .orG l => by
    show szL (subL σ l) + 1 ≤ szL l + 1 + lvL l * B
    rw [Nat.add_right_comm]; exact Nat.add_le_add_right (szL_sub σ B hB l) 1
  | .modG _ l => by
    show szL (subL σ l) + 1 ≤ szL l + 1 + lvL l * B
    rw [Nat.add_right_comm]; exact Nat.add_le_add_right (szL_sub σ B hB l) 1
theorem szL_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, szA (σ i) ≤ B) : ∀ l : AFL, szL (subL σ l) ≤ szL l + lvL l * B
  | .nil => Nat.zero_le _
  | .cons f l => by
    show szA (subA σ f) + szL (subL σ l) ≤ szA f + szL l + (lvA f + lvL l) * B
    rw [add_mul']
    refine Nat.le_trans (Nat.add_le_add (sz_sub σ B hB f) (szL_sub σ B hB l)) (Nat.le_of_eq ?_)
    generalize szA f = a; generalize szL l = b; generalize lvA f * B = c; generalize lvL l * B = d
    lib_nat
end

end LibAccAFSubst

#print axioms LibAccAFSubst.ev_sub
#print axioms LibAccAFSubst.all_sub
#print axioms LibAccAFSubst.any_sub
#print axioms LibAccAFSubst.cnt_sub
#print axioms LibAccAFSubst.add_mul'
#print axioms LibAccAFSubst.sz_sub
#print axioms LibAccAFSubst.szL_sub
