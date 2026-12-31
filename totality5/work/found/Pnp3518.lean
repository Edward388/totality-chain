/-
  T330 piece 3518. found/Pnp3518 -- chain 3, step c5d-13k: the D and N fields of the msOf loop only grow.
  If D, N >= 1 and both fields of the head bound are >= 1 at every step j < J, then D_j, N_j >= 1 for j <= J
  (dnS_pos), each step does not decrease them (dnS_succ, no positivity needed), and so every D_j, N_j with j <= J is at most the final D_J,
  N_J (dnS_final). This bounds the numbers met in the loop by the final ones.
    * one_le_mul', le_mul_r, dnS_pos, dnS_succ, dnS_final.
  CIC dependence: none.
-/
import found.Pnp3516
namespace Found.Pnp3518
set_option autoImplicit false
open Found.Pnp3514 (dnS)

theorem one_le_mul' (a b : Nat) (ha : 1 <= a) (hb : 1 <= b) : 1 <= Nat.mul a b := Nat.mul_le_mul ha hb

theorem le_mul_r (a b : Nat) (hb : 1 <= b) : a <= Nat.mul a b :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one a).symm) (Nat.mul_le_mul_left a hb)

section
variable (B : List (Nat × Nat)) (D N J : Nat)

def HdOk : Prop := forall j, j < J ->
  1 <= (LibAccDepthBd.hdB (dnS B D N j).1).1 /\ 1 <= (LibAccDepthBd.hdB (dnS B D N j).1).2

theorem dnS_pos (hD : 1 <= D) (hN : 1 <= N) (hH : HdOk B D N J) :
    forall j, j <= J -> 1 <= (dnS B D N j).2.1 /\ 1 <= (dnS B D N j).2.2
  | 0, _ => ⟨hD, hN⟩
  | j + 1, hj => by
    obtain ⟨a, b⟩ := dnS_pos hD hN hH j (Nat.le_of_succ_le hj)
    obtain ⟨h1, h2⟩ := hH j hj
    exact ⟨one_le_mul' _ _ a (one_le_mul' _ _ (LibAccClosedArith.one_le_pow (Nat.le_succ_of_le (Nat.le_succ 1)) _) h1),
      one_le_mul' _ _ b (LibAccClosedArith.one_le_pow (LibAccMixedSize.one_le_aN _ _ h2) _)⟩

theorem dnS_succ (hH : HdOk B D N J) (j : Nat) (hj : j < J) :
    (dnS B D N j).2.1 <= (dnS B D N (j + 1)).2.1 /\ (dnS B D N j).2.2 <= (dnS B D N (j + 1)).2.2 := by
  obtain ⟨h1, h2⟩ := hH j hj
  exact ⟨le_mul_r _ _ (one_le_mul' _ _ (LibAccClosedArith.one_le_pow (Nat.le_succ_of_le (Nat.le_succ 1)) _) h1),
    le_mul_r _ _ (LibAccClosedArith.one_le_pow (LibAccMixedSize.one_le_aN _ _ h2) _)⟩

/-- **every D_j, N_j (j <= J) is at most the final one.** -/
theorem dnS_final (hD : 1 <= D) (hN : 1 <= N) (hH : HdOk B D N J) :
    forall d j, j + d = J -> (dnS B D N j).2.1 <= (dnS B D N J).2.1 /\ (dnS B D N j).2.2 <= (dnS B D N J).2.2
  | 0, j, h => by rw [<- h]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | d + 1, j, h => by
    have hj : j < J := by rw [<- h]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) j)
    obtain ⟨a, b⟩ := dnS_succ B D N J hH j hj
    have h' : (j + 1) + d = J := by rw [<- h, Nat.add_assoc, Nat.add_comm 1 d]
    obtain ⟨c, e⟩ := dnS_final hD hN hH d (j + 1) h'
    exact ⟨Nat.le_trans a c, Nat.le_trans b e⟩
end

end Found.Pnp3518

#print axioms Found.Pnp3518.one_le_mul'
#print axioms Found.Pnp3518.le_mul_r
#print axioms Found.Pnp3518.dnS_pos
#print axioms Found.Pnp3518.dnS_succ
#print axioms Found.Pnp3518.dnS_final
