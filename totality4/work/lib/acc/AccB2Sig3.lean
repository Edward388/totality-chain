/-
  lib/acc/AccB2Sig3.lean — T46 shared library, P vs NP cell 5' (round 700). **Bit 1 of the count as a Sigma_3-SAT
  instance.** The counter CNF of AccB2Cnf uses only blocks X (tag 0, inputs, fixed by unit clauses) and Z (tags 2, 3,
  counter bits); Y is empty. Hence Sig3True (unitX x n ++ ctr n) holds exactly when bit1 (cX x n) = true (sig3_b2).
  The completeness direction is proved for every assignment that agrees with the counter (ctr_complete_any), so no
  function extensionality is needed.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Cnf
namespace LibAccB2Sig3
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT unitX)
open LibAccB2Forms (bit1)
open LibAccSig3Bin (Sig3True comb)
open LibAccB2Cnf (cX g3 g3_eq cnf_app_eq fa fb steps ctr A B AB_cnt ctr_sound xor_self_n)

theorem steps_any (α : Nat × Nat → Bool) (x : Nat → Bool) (h0 : ∀ j, α (0, j) = x j)
    (h2 : ∀ j, α (2, j) = A x j) (h3 : ∀ j, α (3, j) = B x j) : ∀ n, cnfT α (steps n) = true
  | 0 => rfl
  | j + 1 => by
    show cnfT α (steps j ++ (g3 fa (2, j) (3, j) (0, j) (2, j + 1) ++ g3 fb (2, j) (3, j) (0, j) (3, j + 1))) = true
    rw [cnf_app_eq, cnf_app_eq, g3_eq, g3_eq, steps_any α x h0 h2 h3 j, h0, h2, h2, h3, h3]
    show (true && ((!(xor (xor (A x j) (x j)) (xor (A x j) (x j)))) && (!(xor (xor (B x j) (A x j && x j)) (xor (B x j) (A x j && x j)))))) = true
    rw [xor_self_n, xor_self_n]; rfl

theorem unit_any (α : Nat × Nat → Bool) (x : Nat → Bool) (h0 : ∀ j, α (0, j) = x j) (n : Nat) :
    cnfT α (unitX x n) = true :=
  LibAccCoEdCnf.cnf_of_mem _ _ (fun c hc => by
    obtain ⟨p, _, e⟩ := LibAccMcsp.mem_map_inv _ _ _ hc
    rw [e]
    show (cond (x p) (α (0, p)) (!α (0, p)) || false) = true
    rw [h0]; cases x p <;> rfl)

theorem ctr_complete_any (α : Nat × Nat → Bool) (x : Nat → Bool) (n : Nat) (h0 : ∀ j, α (0, j) = x j)
    (h2 : ∀ j, α (2, j) = A x j) (h3 : ∀ j, α (3, j) = B x j) (h : bit1 (cX x n) = true) :
    cnfT α (unitX x n ++ ctr n) = true := by
  rw [cnf_app_eq, unit_any α x h0 n]
  show (true && (((!α (2, 0)) || false) && (((!α (3, 0)) || false) && cnfT α (steps n ++ [[(true, (3, n))]])))) = true
  rw [cnf_app_eq, steps_any α x h0 h2 h3 n, h2, h3]
  show (true && ((true || false) && ((true || false) && (true && ((α (3, n) || false) && true))))) = true
  rw [h3, (AB_cnt x n).2, h]; rfl

def cZ (x : Nat → Bool) (v : Nat × Nat) : Bool :=
  match v.1 with
  | 0 => A x v.2
  | 1 => B x v.2
  | _ => false

/-- **Bit 1 of the count is a Sigma_3-SAT instance with X fixed by unit clauses.** -/
theorem sig3_b2 (x : Nat → Bool) (n : Nat) : Sig3True (unitX x n ++ ctr n) ↔ bit1 (cX x n) = true :=
  ⟨fun ⟨a, h⟩ => by
    obtain ⟨c, hc⟩ := h (fun _ => false)
    exact ctr_sound _ x n hc,
   fun hb => ⟨x, fun b => ⟨cZ x, ctr_complete_any (comb x b (cZ x)) x n (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hb⟩⟩⟩

end LibAccB2Sig3

#print axioms LibAccB2Sig3.steps_any
#print axioms LibAccB2Sig3.unit_any
#print axioms LibAccB2Sig3.ctr_complete_any
#print axioms LibAccB2Sig3.cZ
#print axioms LibAccB2Sig3.sig3_b2
