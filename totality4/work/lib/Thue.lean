/-
  lib/Thue.lean — T46 shared library (G1520b): Thue's lemma over ℤ.

    idv_of_md       A ≡ B (mod P)  ⇒  P ∣ A − B   (Int)
    natAbs_sub_le   i, i' ≤ s ⇒ |i − i'| ≤ s
    int_eq_of_sub   x − y = 0 ⇒ x = y
    thue            P > 0, any t:  ∃ (a, b) ≠ (0, 0), |a|, |b| ≤ ⌊√P⌋, P ∣ a − t·b
  (Pigeonhole on (i, j) ↦ i − t·j mod P over [0, ⌊√P⌋]², (⌊√P⌋ + 1)² > P.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiF

namespace LibThue
open LibMod LibGcd LibNormPiA

theorem idv_of_md {P A B : Nat} (h : md P A = md P B) : IDv (P : Int) ((A : Int) - (B : Int)) := by
  have sA := spec P A
  have sB := spec P B
  generalize dv P A = qa at sA
  generalize dv P B = qb at sB
  rw [h] at sA
  generalize md P B = r at sA sB
  refine ⟨(qa : Int) - (qb : Int), ?_⟩
  rw [sA, sB]
  show (P : Int) * (qa : Int) + (r : Int) - ((P : Int) * (qb : Int) + (r : Int)) = _
  lib_int

theorem natAbs_sub_le {i i' s : Nat} (hi : i ≤ s) (hi' : i' ≤ s) : ((i : Int) - (i' : Int)).natAbs ≤ s := by
  cases Nat.lt_or_ge i i' with
  | inl hlt =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    have e : (i : Int) - (i' : Int) = -(d : Int) := by
      rw [hd]; show (i : Int) - ((d : Int) + (i : Int)) = _; lib_int
    rw [e, LibNormPiF.natAbs_neg']
    exact Nat.le_trans (by rw [hd]; exact Nat.le_add_right d i) hi'
  | inr hge =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add hge
    have e : (i : Int) - (i' : Int) = (d : Int) := by
      rw [hd]; show ((d : Int) + (i' : Int)) - (i' : Int) = _; lib_int
    rw [e]
    exact Nat.le_trans (by rw [hd]; exact Nat.le_add_right d i') hi

theorem int_eq_of_sub {x y : Int} (h : x - y = 0) : x = y := by
  have e : x = (x - y) + y := by lib_int
  rw [h] at e; rw [e]; lib_int

theorem thue (P t : Nat) (hP : 0 < P) :
    ∃ a b : Int, (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ LibISqrt.isqrt P ∧ b.natAbs ≤ LibISqrt.isqrt P
      ∧ IDv (P : Int) (a - (t : Int) * b) := by
  have hs := LibISqrt.isqrt_spec P
  generalize LibISqrt.isqrt P = s at hs ⊢
  have hL : 0 < s + 1 := Nat.zero_lt_succ s
  obtain ⟨k, k', hk, hk', hkk, hfe⟩ := LibPigeonhole.collide ((s + 1) * (s + 1)) P
    (fun k => md P (dv (s + 1) k + t * (P - 1) * md (s + 1) k)) (fun k _ => md_lt hP _) hs.2
  have di := LibIntBox.dv_lt hk
  have di' := LibIntBox.dv_lt hk'
  have mj := md_lt hL k
  have mj' := md_lt hL k'
  generalize hi : dv (s + 1) k = i at di hfe
  generalize hi' : dv (s + 1) k' = i' at di' hfe
  generalize hj : md (s + 1) k = j at mj hfe
  generalize hj' : md (s + 1) k' = j' at mj' hfe
  have hD := idv_of_md hfe
  obtain ⟨q, hq⟩ := LibHeckeRel.ex_add hP
  have hPq : P - 1 = q := by rw [hq]; exact LibR2Quad.sub_of_add q 1
  rw [hPq] at hD
  refine ⟨(i : Int) - (i' : Int), (j : Int) - (j' : Int), ?_, natAbs_sub_le (Nat.le_of_lt_succ di) (Nat.le_of_lt_succ di'),
    natAbs_sub_le (Nat.le_of_lt_succ mj) (Nat.le_of_lt_succ mj'), ?_⟩
  · cases e1 : LibIntBox.ieq ((i : Int) - (i' : Int)) 0
    · exact Or.inl (fun h => by rw [h, LibIntBox.ieq_self] at e1; exact Bool.noConfusion e1)
    · cases e2 : LibIntBox.ieq ((j : Int) - (j' : Int)) 0
      · exact Or.inr (fun h => by rw [h, LibIntBox.ieq_self] at e2; exact Bool.noConfusion e2)
      · exfalso
        have ii : i = i' := Int.ofNat.inj (int_eq_of_sub (LibIntBox.eq_of_ieq e1))
        have jj : j = j' := Int.ofNat.inj (int_eq_of_sub (LibIntBox.eq_of_ieq e2))
        have sk := spec (s + 1) k
        have sk' := spec (s + 1) k'
        rw [hi, hj] at sk
        rw [hi', hj', ← ii, ← jj] at sk'
        exact hkk (sk.trans sk'.symm)
  · refine LibNormPiC.idv_eq (idv_lin hD (LibNormPiC.idv_self (P : Int)) 1 (-((t : Int) * ((j : Int) - (j' : Int))))) ?_
    have hPI : (P : Int) = (q : Int) + 1 := by rw [hq]; rfl
    show _ = 1 * (((i + t * q * j : Nat) : Int) - ((i' + t * q * j' : Nat) : Int)) + _
    show _ = 1 * (((i : Int) + (t : Int) * (q : Int) * (j : Int)) - ((i' : Int) + (t : Int) * (q : Int) * (j' : Int))) + _
    rw [hPI]; lib_int

end LibThue

#print axioms LibThue.idv_of_md
#print axioms LibThue.natAbs_sub_le
#print axioms LibThue.int_eq_of_sub
#print axioms LibThue.thue
