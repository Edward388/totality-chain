/-
  lib/LucasDiv.lean — T46 shared library, cycle 663 (G471–G474): divisibility of Lucas sequences and the discriminant identity.

    U_dvd    ∃ W, U_{mk} = U_m · W
    V_dvd    ∃ W, V_{m(2k+1)} = V_m · W
    disc     V_n² − (P² − 4Q)U_n² = 4Qⁿ
    V_odd    V_{2n+1} = V_{n+1}V_n − PQⁿ
  Lean 4 core only, no axioms.
-/
import lib.LucasDbl

namespace LibLucasDiv
open DetChain LibRing LibLucasSeq LibLucasDbl

variable {R : Type} (K : CRing R) (P Q : R)

/-- **U_m ∣ U_{mk}.** -/
theorem U_dvd (m : Nat) : ∀ k, ∃ W, U K P Q (m * k) = K.mul (U K P Q m) W
  | 0 => ⟨K.zero, by show K.zero = K.mul (U K P Q m) K.zero; generalize U K P Q m = u; lib_ring⟩
  | k + 1 => by
    obtain ⟨W, hW⟩ := U_dvd m k
    cases m with
    | zero => exact ⟨K.zero, by show U K P Q (0 * k + 0) = K.mul K.zero K.zero; rw [Nat.zero_mul]; show K.zero = _; lib_ring⟩
    | succ m' =>
      refine ⟨sub K (U K P Q ((m' + 1) * k + 1)) (K.mul Q (K.mul W (U K P Q m'))), ?_⟩
      show U K P Q ((m' + 1) * k + m' + 1) = _
      rw [U_add, hW]
      generalize U K P Q ((m' + 1) * k + 1) = a; generalize U K P Q (m' + 1) = b; generalize U K P Q m' = c; lib_ring

/-- **V_m ∣ V_{m(2k+1)}.** -/
theorem V_dvd (m : Nat) : ∀ k, ∃ W, V K P Q (m * (2 * k + 1)) = K.mul (V K P Q m) W
  | 0 => ⟨K.one, by show V K P Q (0 + m) = _; rw [Nat.zero_add]; generalize V K P Q m = v; lib_ring⟩
  | k + 1 => by
    obtain ⟨W, hW⟩ := V_dvd m k
    refine ⟨sub K (V K P Q (m * (2 * k + 1) + m)) (K.mul (pw K Q m) W), ?_⟩
    have e := V_mul K P Q (m * (2 * k + 1)) m
    show V K P Q (m * (2 * k + 1) + m + m) = _
    have e' : V K P Q (m * (2 * k + 1) + m + m)
        = sub K (K.mul (V K P Q (m * (2 * k + 1) + m)) (V K P Q m)) (K.mul (pw K Q m) (V K P Q (m * (2 * k + 1)))) := by
      rw [e]; generalize V K P Q (m * (2 * k + 1) + m + m) = x; generalize V K P Q (m * (2 * k + 1)) = y; generalize pw K Q m = q; lib_ring
    rw [e', hW]
    generalize V K P Q (m * (2 * k + 1) + m) = a; generalize V K P Q m = b; generalize pw K Q m = q; lib_ring

/-- **Discriminant:** V_n² − (P² − 4Q)U_n² = 4Qⁿ. -/
theorem disc (n : Nat) : sub K (K.mul (V K P Q n) (V K P Q n))
      (K.mul (sub K (K.mul P P) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) Q)) (K.mul (U K P Q n) (U K P Q n)))
    = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (pw K Q n) := by
  rw [← cassini K P Q n, V_U, rec_U K P Q n]
  generalize U K P Q (n + 1) = a; generalize U K P Q n = b; lib_ring

/-- **Odd doubling:** V_{2n+1} = V_{n+1}V_n − PQⁿ. -/
theorem V_odd (n : Nat) : V K P Q (n + n + 1) = sub K (K.mul (V K P Q (n + 1)) (V K P Q n)) (K.mul P (pw K Q n)) := by
  have e := V_mul K P Q 1 n
  rw [Nat.add_comm 1 n] at e
  have h1 : n + 1 + n = n + n + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 n]; rfl
  rw [h1] at e
  rw [e]; show _ = sub K (K.add (V K P Q (n + n + 1)) (K.mul (pw K Q n) P)) _
  generalize V K P Q (n + n + 1) = x; generalize pw K Q n = q; lib_ring

end LibLucasDiv

#print axioms LibLucasDiv.U_dvd
#print axioms LibLucasDiv.V_dvd
#print axioms LibLucasDiv.disc
#print axioms LibLucasDiv.V_odd
