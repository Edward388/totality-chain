/-
  lib/RecPoly.lean — T46 shared library (G1531b): linear recursions given by a characteristic polynomial, and their multiples.

    ssum f n           Σ_{i<n} f i
    cut n c            the coefficients c 0 … c n (zero above n)
    RecP n c Y         Σ_{i ≤ n} c_i · Y(r + i) = 0 for every r          (characteristic polynomial Σ c_i x^i)
    mulLin a n c       coefficients of (x − a)·Σ_{i≤n} c_i x^i  (degree n + 1)
    recP_mulLin        RecP n c Y ⇒ RecP (n+1) (mulLin a n c) Y
    mulQuad A B n c    coefficients of (x² − Ax + B)·Σ c_i x^i  (= mulLin twice, written directly)
    recP_mulQuad       RecP n c Y ⇒ RecP (n+2) (mulQuad A B n c) Y
    quadC, recP_of_rec Y ∈ Rec(S, T) ⇒ RecP 2 (quadC S T) Y         (x² − Sx + T)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sym4Rec

namespace LibRecPoly
open DetChain LibRing LibLucasSeq

variable {R : Type} (K : CRing R)

def ssum (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ssum f n) (f n)

theorem ssum_add (f g : Nat → R) : ∀ n, ssum K (fun i => K.add (f i) (g i)) n = K.add (ssum K f n) (ssum K g n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (ssum K (fun i => K.add (f i) (g i)) n) (K.add (f n) (g n)) = K.add (K.add (ssum K f n) (f n)) (K.add (ssum K g n) (g n))
    rw [ssum_add f g n]; lib_ring

theorem ssum_smul (a : R) (f : Nat → R) : ∀ n, ssum K (fun i => K.mul a (f i)) n = K.mul a (ssum K f n)
  | 0 => by show K.zero = K.mul a K.zero; lib_ring
  | n + 1 => by
    show K.add (ssum K (fun i => K.mul a (f i)) n) (K.mul a (f n)) = K.mul a (K.add (ssum K f n) (f n))
    rw [ssum_smul a f n]; lib_ring

theorem ssum_shift (f : Nat → R) : ∀ n, ssum K f (n + 1) = K.add (f 0) (ssum K (fun i => f (i + 1)) n)
  | 0 => by show K.add K.zero (f 0) = K.add (f 0) K.zero; lib_ring
  | n + 1 => by
    show K.add (ssum K f (n + 1)) (f (n + 1)) = K.add (f 0) (K.add (ssum K (fun i => f (i + 1)) n) (f (n + 1)))
    rw [ssum_shift f n]; lib_ring

theorem ssum_congr (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → ssum K f n = ssum K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (ssum K f n) (f n) = K.add (ssum K g n) (g n)
    rw [ssum_congr f g n (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

def cut (n : Nat) (c : Nat → R) (i : Nat) : R := cond (Nat.ble i n) (c i) K.zero

theorem cut_le {n i : Nat} (c : Nat → R) (h : i ≤ n) : cut K n c i = c i := by
  unfold cut; rw [Nat.ble_eq_true_of_le h]; rfl

theorem cut_gt {n i : Nat} (c : Nat → R) (h : n < i) : cut K n c i = K.zero := by
  unfold cut
  cases e : Nat.ble i n
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt h)

def RecP (n : Nat) (c : Nat → R) (Y : Nat → R) : Prop :=
  ∀ r, ssum K (fun i => K.mul (c i) (Y (r + i))) (n + 1) = K.zero

def mulLin (a : R) (n : Nat) (c : Nat → R) : Nat → R
  | 0 => K.neg (K.mul a (cut K n c 0))
  | i + 1 => K.add (cut K n c i) (K.neg (K.mul a (cut K n c (i + 1))))

theorem recP_mulLin (a : R) (n : Nat) (c : Nat → R) (Y : Nat → R) (h : RecP K n c Y) :
    RecP K (n + 1) (mulLin K a n c) Y := fun r => by
  -- Σ_{i ≤ n+1} c'_i Y(r+i) = Σ_{i ≤ n} c_i Y(r+1+i) − a Σ_{i ≤ n+1} cut_i Y(r+i)
  have split : ssum K (fun i => K.mul (mulLin K a n c i) (Y (r + i))) (n + 1 + 1)
      = K.add (ssum K (fun i => K.mul (cut K n c i) (Y (r + 1 + i))) (n + 1))
          (K.neg (K.mul a (ssum K (fun i => K.mul (cut K n c i) (Y (r + i))) (n + 1 + 1)))) := by
    rw [ssum_shift K _ (n + 1)]
    have e1 : ssum K (fun i => K.mul (mulLin K a n c (i + 1)) (Y (r + (i + 1)))) (n + 1)
        = K.add (ssum K (fun i => K.mul (cut K n c i) (Y (r + 1 + i))) (n + 1))
            (ssum K (fun i => K.mul (K.neg a) (K.mul (cut K n c (i + 1)) (Y (r + (i + 1))))) (n + 1)) := by
      rw [← ssum_add]
      apply ssum_congr; intro i _
      show K.mul (K.add (cut K n c i) (K.neg (K.mul a (cut K n c (i + 1))))) (Y (r + (i + 1))) = _
      rw [show r + (i + 1) = r + 1 + i by lib_nat]; lib_ring
    rw [e1, ssum_smul, ssum_shift K (fun i => K.mul (cut K n c i) (Y (r + i))) (n + 1)]
    show K.add (K.mul (K.neg (K.mul a (cut K n c 0))) (Y (r + 0))) (K.add _ (K.mul (K.neg a) _)) = _
    lib_ring
  have last : ssum K (fun i => K.mul (cut K n c i) (Y (r + i))) (n + 1 + 1)
      = ssum K (fun i => K.mul (c i) (Y (r + i))) (n + 1) := by
    show K.add (ssum K (fun i => K.mul (cut K n c i) (Y (r + i))) (n + 1)) (K.mul (cut K n c (n + 1)) (Y (r + (n + 1)))) = _
    rw [cut_gt K c (Nat.lt_succ_self n),
      ssum_congr K _ (fun i => K.mul (c i) (Y (r + i))) (n + 1) (fun i hi => by rw [cut_le K c (Nat.le_of_lt_succ hi)])]
    lib_ring
  have first : ssum K (fun i => K.mul (cut K n c i) (Y (r + 1 + i))) (n + 1)
      = ssum K (fun i => K.mul (c i) (Y (r + 1 + i))) (n + 1) :=
    ssum_congr K _ _ (n + 1) (fun i hi => by rw [cut_le K c (Nat.le_of_lt_succ hi)])
  show ssum K (fun i => K.mul (mulLin K a n c i) (Y (r + i))) (n + 1 + 1) = K.zero
  rw [split, last, first, h (r + 1), h r]; lib_ring

def quadC (S T : R) : Nat → R
  | 0 => T
  | 1 => K.neg S
  | _ + 2 => K.one

theorem recP_of_rec (S T : R) (Y : Nat → R) (hY : Rec K S T Y) : RecP K 2 (quadC K S T) Y := fun r => by
  show K.add (K.add (K.add K.zero (K.mul T (Y (r + 0)))) (K.mul (K.neg S) (Y (r + 1)))) (K.mul K.one (Y (r + 2))) = K.zero
  rw [hY r]; show K.add (K.add (K.add K.zero (K.mul T (Y r))) _) _ = _; lib_ring

theorem recP_congr {n : Nat} (c d : Nat → R) (Y : Nat → R) (hcd : ∀ i, i ≤ n → c i = d i) (h : RecP K n c Y) :
    RecP K n d Y := fun r => by
  rw [← h r]
  exact ssum_congr K _ _ (n + 1) (fun i hi => by rw [hcd i (Nat.le_of_lt_succ hi)])

theorem recP_lift {n : Nat} (c : Nat → R) (Y : Nat → R) (h : RecP K n c Y) : RecP K (n + 1) (cut K n c) Y := fun r => by
  show K.add (ssum K (fun i => K.mul (cut K n c i) (Y (r + i))) (n + 1)) (K.mul (cut K n c (n + 1)) (Y (r + (n + 1)))) = K.zero
  rw [cut_gt K c (Nat.lt_succ_self n),
    ssum_congr K _ (fun i => K.mul (c i) (Y (r + i))) (n + 1) (fun i hi => by rw [cut_le K c (Nat.le_of_lt_succ hi)]), h r]
  lib_ring

theorem recP_add {n : Nat} (c d : Nat → R) (Y : Nat → R) (hc : RecP K n c Y) (hd : RecP K n d Y) :
    RecP K n (fun i => K.add (c i) (d i)) Y := fun r => by
  have e := ssum_add K (fun i => K.mul (c i) (Y (r + i))) (fun i => K.mul (d i) (Y (r + i))) (n + 1)
  rw [hc r, hd r] at e
  rw [← show K.add K.zero K.zero = K.zero by lib_ring, ← e]
  exact ssum_congr K _ _ (n + 1) (fun i _ => by dsimp only; lib_ring)

theorem recP_smul {n : Nat} (s : R) (c : Nat → R) (Y : Nat → R) (hc : RecP K n c Y) :
    RecP K n (fun i => K.mul s (c i)) Y := fun r => by
  have e := ssum_smul K s (fun i => K.mul (c i) (Y (r + i))) (n + 1)
  rw [hc r] at e
  rw [← show K.mul s K.zero = K.zero by lib_ring, ← e]
  exact ssum_congr K _ _ (n + 1) (fun i _ => by dsimp only; lib_ring)

/-- (x² − Ax + B)·c = x·((x − A)·c) + B·c, with x·d = (x − 0)·d. -/
def mulQuad (A B : R) (n : Nat) (c : Nat → R) : Nat → R :=
  fun i => K.add (mulLin K K.zero (n + 1) (mulLin K A n c) i) (K.mul B (cut K (n + 1) (cut K n c) i))

theorem recP_mulQuad (A B : R) (n : Nat) (c : Nat → R) (Y : Nat → R) (h : RecP K n c Y) :
    RecP K (n + 2) (mulQuad K A B n c) Y :=
  recP_add K _ _ Y (recP_mulLin K K.zero (n + 1) _ Y (recP_mulLin K A n c Y h))
    (recP_smul K B _ Y (recP_lift K _ Y (recP_lift K c Y h)))

end LibRecPoly

#print axioms LibRecPoly.ssum_add
#print axioms LibRecPoly.ssum_smul
#print axioms LibRecPoly.ssum_shift
#print axioms LibRecPoly.ssum_congr
#print axioms LibRecPoly.cut_le
#print axioms LibRecPoly.cut_gt
#print axioms LibRecPoly.recP_mulLin
#print axioms LibRecPoly.recP_of_rec
#print axioms LibRecPoly.recP_congr
#print axioms LibRecPoly.recP_lift
#print axioms LibRecPoly.recP_add
#print axioms LibRecPoly.recP_smul
#print axioms LibRecPoly.recP_mulQuad
