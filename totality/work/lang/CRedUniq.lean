/-
  lang/CRedUniq — T51 / G4 (b1) at all n, (sw4) uniqueness of the residue c: **if 0 ≤ a, b < m and a − b = m w then
  a = b**, and the same for residues c = (i, j), c′ = (i′, j′) ∈ [0, m)² of O = ℤ[θ] with c′ − c = m W.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc11
import lib.IntRing

namespace CRedUniq

theorem ge_m (m b k : Nat) : m ≤ b + m * (k + 1) :=
  Nat.le_trans (Nat.le_add_left m (m * k)) (Nat.le_add_left (m * (k + 1)) b)

theorem not_lt (a m : Nat) (h1 : a < m) (h2 : m ≤ a) : False :=
  Nat.lt_irrefl a (Nat.lt_of_lt_of_le h1 h2)

/-- **0 ≤ a, b < m and a − b = m w ⇒ a = b.** -/
theorem red_uniq (m a b : Nat) (ha : a < m) (hb : b < m) (w : Int)
    (h : Int.ofNat a - Int.ofNat b = Int.ofNat m * w) : a = b := by
  cases w with
  | ofNat k =>
    cases k with
    | zero =>
      have h0 : Int.ofNat a - Int.ofNat b = 0 := h.trans (show Int.ofNat m * Int.ofNat 0 = 0 from rfl)
      apply Int.ofNat.inj
      calc Int.ofNat a = (Int.ofNat a - Int.ofNat b) + Int.ofNat b := by lib_int
        _ = 0 + Int.ofNat b := congrArg (fun t => t + Int.ofNat b) h0
        _ = Int.ofNat b := by lib_int
    | succ k =>
      have e : Int.ofNat a = Int.ofNat (b + m * (k + 1)) :=
        calc Int.ofNat a = (Int.ofNat a - Int.ofNat b) + Int.ofNat b := by lib_int
          _ = Int.ofNat m * Int.ofNat (k + 1) + Int.ofNat b := congrArg (fun t => t + Int.ofNat b) h
          _ = Int.ofNat b + Int.ofNat m * Int.ofNat (k + 1) := by lib_int
          _ = Int.ofNat (b + m * (k + 1)) := rfl
      have e' := Int.ofNat.inj e
      exact (not_lt a m ha (Nat.le_trans (ge_m m b k) (Nat.le_of_eq e'.symm))).elim
  | negSucc k =>
    have h' : Int.ofNat a - Int.ofNat b = -Int.ofNat (m * (k + 1)) := h
    have e : Int.ofNat b = Int.ofNat (a + m * (k + 1)) :=
      calc Int.ofNat b = Int.ofNat a - (Int.ofNat a - Int.ofNat b) := by lib_int
        _ = Int.ofNat a - -Int.ofNat (m * (k + 1)) := congrArg (fun t => Int.ofNat a - t) h'
        _ = Int.ofNat a + Int.ofNat (m * (k + 1)) := by lib_int
        _ = Int.ofNat (a + m * (k + 1)) := rfl
    have e' := Int.ofNat.inj e
    exact (not_lt b m hb (Nat.le_trans (ge_m m a k) (Nat.le_of_eq e'.symm))).elim

/-- **Residues c = (i, j), c′ = (i′, j′) ∈ [0, m)² with c′ − c = m W in O are equal.** -/
theorem pair_uniq (m i j i' j' : Nat) (hi : i < m) (hj : j < m) (hi' : i' < m) (hj' : j' < m) (W : Int × Int)
    (h : ((Int.ofNat i' + -Int.ofNat i), (Int.ofNat j' + -Int.ofNat j))
      = (Int.ofNat m * W.1 - 3 * (0 * W.2), Int.ofNat m * W.2 + 0 * W.1 + 0 * W.2)) :
    i' = i ∧ j' = j := by
  have h1 : Int.ofNat i' - Int.ofNat i = Int.ofNat m * W.1 :=
    calc Int.ofNat i' - Int.ofNat i = Int.ofNat i' + -Int.ofNat i := by lib_int
      _ = Int.ofNat m * W.1 - 3 * (0 * W.2) := congrArg Prod.fst h
      _ = Int.ofNat m * W.1 := by lib_int
  have h2 : Int.ofNat j' - Int.ofNat j = Int.ofNat m * W.2 :=
    calc Int.ofNat j' - Int.ofNat j = Int.ofNat j' + -Int.ofNat j := by lib_int
      _ = Int.ofNat m * W.2 + 0 * W.1 + 0 * W.2 := congrArg Prod.snd h
      _ = Int.ofNat m * W.2 := by lib_int
  exact ⟨red_uniq m i' i hi' hi W.1 h1, red_uniq m j' j hj' hj W.2 h2⟩

end CRedUniq

#print axioms CRedUniq.ge_m
#print axioms CRedUniq.not_lt
#print axioms CRedUniq.red_uniq
#print axioms CRedUniq.pair_uniq
