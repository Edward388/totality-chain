/-
  lib/TriE5.lean — T46 shared library, cycle 658 (G467a): block cases of q4 in a block upper-triangular matrix.

  M (n+1+m)², lower-left block 0 (n+1 ≤ i, j < n+1 ⇒ M i j = 0), C = shf (n+1) M:
    tq4_mid1  q4(t, r, s, n+u) = M_{n+u+1,n+u+1} · q(t, r, s)
    tq4_mid2  q4(t, r, n+s, n+u) = m2(C; s, u) · (M_{t+1,0}M_{r+1,r+1} − M_{t+1,r+1}M_{r+1,0})
    tq4_hi3   q4(t, n+r, n+s, n+u) = M_{t+1,0} · m3(C; r, s, u)
    tq4_low   r < s < u ⇒ q4(n+t, r, s, u) = 0
  Lean 4 core only, no axioms.
-/
import lib.E5Minors

namespace LibTriE5
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE4Rec LibPermRows LibPermRows4 LibE5Rec LibE2Minors LibE3Minors LibTriE2

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R) (hz : ∀ i j, n + 1 ≤ i → j < n + 1 → M i j = K.zero)

include hz in
theorem tq4_mid1 (t r s u : Nat) (hr : r < n) (hs : s < n) :
    q4 K M t r s (n + u) = K.mul (M (n + u + 1) (n + u + 1)) (q K M t r s) := by
  unfold q4 d4 q d3; dsimp only
  (try rw [hz (n + u + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_pos n)])
  (try rw [hz (n + u + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_lt_succ hr)])
  (try rw [hz (n + u + 1) (s + 1) (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_lt_succ hs)])
  generalize M (n + u + 1) (n + u + 1) = z; lib_ring

include hz in
theorem tq4_mid2 (t r s u : Nat) (hr : r < n) :
    q4 K M t r (n + s) (n + u)
      = K.mul (m2 K (shf (n + 1) M) s u) (K.add (K.mul (M (t + 1) 0) (M (r + 1) (r + 1))) (K.neg (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)))) := by
  unfold q4 d4 m2 shf d3; dsimp only
  rw [show n + 1 + s = n + s + 1 from Nat.succ_add n s, show n + 1 + u = n + u + 1 from Nat.succ_add n u]
  (try rw [hz (n + s + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_pos n)])
  (try rw [hz (n + s + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_lt_succ hr)])
  (try rw [hz (n + u + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_pos n)])
  (try rw [hz (n + u + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_lt_succ hr)])
  lib_ring

include hz in
theorem tq4_hi3 (t r s u : Nat) :
    q4 K M t (n + r) (n + s) (n + u) = K.mul (M (t + 1) 0) (m3 K (shf (n + 1) M) r s u) := by
  unfold q4 d4 m3 shf d3; dsimp only
  rw [show n + 1 + r = n + r + 1 from Nat.succ_add n r, show n + 1 + s = n + s + 1 from Nat.succ_add n s, show n + 1 + u = n + u + 1 from Nat.succ_add n u]
  (try rw [hz (n + r + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n r)) (Nat.succ_pos n)])
  (try rw [hz (n + s + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s)) (Nat.succ_pos n)])
  (try rw [hz (n + u + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u)) (Nat.succ_pos n)])
  lib_ring

include hz in
theorem tq4_low (t r s u : Nat) (hrs : r < s) (hsu : s < u) : q4 K M (n + t) r s u = K.zero := by
  cases Nat.lt_or_ge u n with
  | inl hu =>
    have hs : s < n := Nat.lt_trans hsu hu
    have hr : r < n := Nat.lt_trans hrs hs
    unfold q4 d4 d3; dsimp only
    (try rw [hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)])
    (try rw [hz (n + t + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hr)])
    (try rw [hz (n + t + 1) (s + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hs)])
    (try rw [hz (n + t + 1) (u + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hu)])
    lib_ring
  | inr hu =>
    obtain ⟨u', rfl⟩ := LibNatSub.le_ex hu
    cases Nat.lt_or_ge s n with
    | inl hs =>
      have hr : r < n := Nat.lt_trans hrs hs
      unfold q4 d4 d3; dsimp only
      (try rw [hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)])
      (try rw [hz (n + t + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hr)])
      (try rw [hz (n + t + 1) (s + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hs)])
      (try rw [hz (n + u' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_pos n)])
      (try rw [hz (n + u' + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_lt_succ hr)])
      (try rw [hz (n + u' + 1) (s + 1) (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_lt_succ hs)])
      lib_ring
    | inr hs =>
      obtain ⟨s', rfl⟩ := LibNatSub.le_ex hs
      cases Nat.lt_or_ge r n with
      | inl hr =>
        unfold q4 d4 d3; dsimp only
        (try rw [hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)])
        (try rw [hz (n + t + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_lt_succ hr)])
        (try rw [hz (n + s' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s')) (Nat.succ_pos n)])
        (try rw [hz (n + s' + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n s')) (Nat.succ_lt_succ hr)])
        (try rw [hz (n + u' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_pos n)])
        (try rw [hz (n + u' + 1) (r + 1) (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_lt_succ hr)])
        lib_ring
      | inr hr =>
        obtain ⟨r', rfl⟩ := LibNatSub.le_ex hr
        unfold q4 d4 d3; dsimp only
        (try rw [hz (n + t + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n t)) (Nat.succ_pos n)])
        (try rw [hz (n + r' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n r')) (Nat.succ_pos n)])
        (try rw [hz (n + s' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n s')) (Nat.succ_pos n)])
        (try rw [hz (n + u' + 1) 0 (Nat.succ_le_succ (Nat.le_add_right n u')) (Nat.succ_pos n)])
        lib_ring

end LibTriE5

#print axioms LibTriE5.tq4_mid1
#print axioms LibTriE5.tq4_mid2
#print axioms LibTriE5.tq4_hi3
#print axioms LibTriE5.tq4_low
